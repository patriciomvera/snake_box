import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1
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
private def s30612 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3162467) (lf 101162049732664) (lf 57349)) (node (lf 1400995) (lf 85767544733724) (lf 1400995) (lf 1400995)) (node (lf 62127843385361) (lf 138546787287116) (lf 62127843385361) (lf 62127843385361)) (node (lf 1135043461982863588) (lf 6789167505832317108232) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 5033271307) (lf 131956429054064) (lf 5033271307) (lf 5033271307)) (node (lf 8929061900174174208146) (lf 15033909306) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 9224371956933029675162) (lf 74773166686216) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 16980599029) (lf 6789167508031340363788) (lf 16980599029) (lf 16980599029))) (node (node (lf 10805715085) (lf 8043744265628499492880) (lf 10805715085) (lf 10805715085)) (node (lf 1531963) (lf 123157382332460) (lf 1531963) (lf 1531963)) (node (lf 2007269) (lf 1004411579695415334) (lf 2007269) (lf 2007269)) (node (lf 3318163) (lf 6789203541226405904404) (lf 3318163) (lf 3318163))) (node (node (lf 14698373275) (lf 1135017065582231576) (lf 14698373275) (lf 14698373275)) (node (lf 1035945575865450695) (lf 1080987067951743028) (lf 1035945575865450695) (lf 1035945575865450695)) (node (lf 138554573168868) (lf 1062972121162809418) (lf 138554573168868) (lf 138554573168868)) (node (lf 3391803) (lf 1062940778773151782) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1335443) (lf 3375473) (lf 8707773038774536716358) (lf 1335443)) (node (lf 1035927981061849222) (lf 9298140883638609985564) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 119861130453138) (lf 8043744299713359953998) (lf 119861130453138) (lf 119861130453138)) (node (lf 16577880247) (lf 8117396129536604045320) (lf 16577880247) (lf 16577880247))) (node (node (lf 24740957921293) (lf 702640712344371216) (lf 24740957921293) (lf 24740957921293)) (node (lf 134702591025331) (lf 13422461000) (lf 134702591025331) (lf 134702591025331)) (node (lf 12839492372788972978204) (lf 860278797688422412) (lf 12839492372788972978204) (lf 12839492372788972978204)) (node (lf 1056887) (lf 7305739392490930634764) (lf 1056887) (lf 1056887))) (node (node (lf 14161436819) (lf 1080949679992307736) (lf 14161436819) (lf 14161436819)) (node (lf 12953493661) (lf 123158724673580) (lf 12953493661) (lf 12953493661)) (node (lf 62129454227529) (lf 1004423674591936554) (lf 62129454227529) (lf 62129454227529)) (node (lf 3522833) (lf 8707754996888236507156) (lf 3522833) (lf 3522833))) (node (node (lf 10805813397) (lf 123159664312344) (lf 10805813397) (lf 10805813397)) (node (lf 58829174317131) (lf 900825483691229248) (lf 58829174317131) (lf 58829174317131)) (node (lf 8855513644349823500462) (lf 134155384815696) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 3342663) (lf 8707755008982864412714) (lf 3342663) (lf 3342663)))) (node (node (node (lf 2617319431) (lf 3539321) (lf 111057654382666) (lf 2617319431)) (node (lf 7315234829) (lf 109962840309806) (lf 7315234829) (lf 7315234829)) (node (lf 14430134471) (lf 136354475212884) (lf 14430134471) (lf 14430134471)) (node (lf 17249018101) (lf 74773770665992) (lf 17249018101) (lf 17249018101))) (node (node (lf 85771370446980) (lf 79169937834000) (lf 85771370446980) (lf 85771370446980)) (node (lf 101717107859607) (lf 119860592590926) (lf 101717107859607) (lf 101717107859607)) (node (lf 1827031) (lf 1062926485121916940) (lf 1827031) (lf 1827031)) (node (lf 2056383) (lf 8117477196528920117260) (lf 2056383) (lf 2056383))) (node (node (lf 98966516703364) (lf 16643981336) (lf 98966516703364) (lf 98966516703364)) (node (lf 1564847) (lf 123159664312364) (lf 1564847) (lf 1564847)) (node (lf 16846266603) (lf 101161445752888) (lf 16846266603) (lf 16846266603)) (node (lf 3408159) (lf 8707854076080038838292) (lf 3408159) (lf 3408159))) (node (node (lf 188431) (lf 113260167282716) (lf 188431) (lf 188431)) (node (lf 59929625469003) (lf 981894675969966152) (lf 59929625469003) (lf 59929625469003)) (node (lf 7852679219) (lf 134155384815720) (lf 7852679219) (lf 7852679219)) (node (lf 3244369) (lf 1098971775352242218) (lf 3244369) (lf 3244369)))) (node (node (node (lf 40133852209159) (lf 15033720856) (lf 120953259130960) (lf 40133852209159)) (node (lf 16174817455) (lf 131953475846196) (lf 16174817455) (lf 16174817455)) (node (lf 16644751560) (lf 122608834625599) (lf 16644751560) (lf 16644751560)) (node (lf 16846315707) (lf 6789068428839538032652) (lf 16846315707) (lf 16846315707))) (node (node (lf 11745222791) (lf 1008916277358034960) (lf 11745222791) (lf 11745222791)) (node (lf 35737953558553) (lf 15034171482) (lf 35737953558553) (lf 35737953558553)) (node (lf 1876131) (lf 990873288258060308) (lf 1876131) (lf 1876131)) (node (lf 17249050849) (lf 1098955282677825548) (lf 17249050849) (lf 17249050849))) (node (node (lf 10330428900450345598996) (lf 864791188308672536) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 1638532) (lf 9150449850652492824628) (lf 1638532) (lf 1638532)) (node (lf 68727060930605) (lf 1004423676470984774) (lf 68727060930605) (lf 68727060930605)) (node (lf 3457325) (lf 7453376409769309945894) (lf 3457325) (lf 3457325))) (node (node (lf 8191210140627507527822) (lf 1008905283046899740) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 113813078204559) (lf 9298122893429356281928) (lf 113813078204559) (lf 113813078204559)) (node (lf 66528306044981) (lf 6124985639985762959368) (lf 66528306044981) (lf 66528306044981)) (node (lf 3408215) (lf 1062947375842721842) (lf 3408215) (lf 3408215))))) (node (node (node (node (lf 90119) (lf 3178857) (lf 945857083797553208) (lf 90119)) (node (lf 160535408902148) (lf 7896134290838605381660) (lf 160535408902148) (lf 160535408902148)) (node (lf 12396716465226540187664) (lf 1117010363385823308) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 1135041812513980596) (lf 8117333079141820743688) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 10403029131) (lf 810727101253746704) (lf 10403029131) (lf 10403029131)) (node (lf 31339638579221) (lf 109964048269376) (lf 31339638579221) (lf 31339638579221)) (node (lf 51133398294605) (lf 990866690986729480) (lf 51133398294605) (lf 51133398294605)) (node (lf 141304224719085) (lf 7748398199865981878284) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 3422724115) (lf 1135030261064368144) (lf 3422724115) (lf 3422724115)) (node (lf 12550824091) (lf 963870381587218476) (lf 12550824091) (lf 12550824091)) (node (lf 7047274567) (lf 122606687223846) (lf 7047274567) (lf 7047274567)) (node (lf 3293449) (lf 8707664924895688933396) (lf 3293449) (lf 3293449))) (node (node (lf 51129237020685) (lf 119852807847960) (lf 51129237020685) (lf 51129237020685)) (node (lf 1035945575865442438) (lf 1008911881861595190) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 7449960527) (lf 115455096930384) (lf 7449960527) (lf 7449960527)) (node (lf 3375425) (lf 801734197529428010) (lf 3375425) (lf 3375425)))) (node (node (node (lf 1409359877) (lf 3482023) (lf 108858631127110) (lf 1409359877)) (node (lf 10994736874783114616842) (lf 12214255660) (lf 10994736874783114616842) (lf 10994736874783114616842)) (node (lf 64327672045651) (lf 1008926177123582030) (lf 64327672045651) (lf 64327672045651)) (node (lf 9150697582724241866934) (lf 891787498379329544) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 80999653353768227677749252) (lf 9664036880) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 12416622741) (lf 136352864600136) (lf 12416622741) (lf 12416622741)) (node (lf 139103322218653) (lf 1004411577950584844) (lf 139103322218653) (lf 139103322218653)) (node (lf 1007711) (lf 8117396131735627300876) (lf 1007711) (lf 1007711))) (node (node (lf 46731190542357) (lf 12080021528) (lf 46731190542357) (lf 46731190542357)) (node (lf 105565599989916) (lf 117653516156972) (lf 105565599989916) (lf 105565599989916)) (node (lf 13282160193960349040712) (lf 1004411580500721714) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3375385) (lf 8117477200926966628372) (lf 3375385) (lf 3375385))) (node (node (lf 121506572181645) (lf 123159932780568) (lf 121506572181645) (lf 121506572181645)) (node (lf 99740291179273090748661770) (lf 1116998268757835840) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 62129722695761) (lf 1062964968028889170) (lf 62129722695761) (lf 62129722695761)) (node (lf 3342667) (lf 9002920928561263624234) (lf 3342667) (lf 3342667)))) (node (node (node (lf 4765048839) (lf 3391869) (lf 945866979402203210) (lf 4765048839)) (node (lf 11142328850567594819598) (lf 131953073193006) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 14430036119) (lf 9150566962934502342742) (lf 14430036119) (lf 14430036119)) (node (lf 8389615731) (lf 945830695518486536) (lf 8389615731) (lf 8389615731))) (node (node (lf 3154255887) (lf 7084360451406527102992) (lf 3154255887) (lf 3154255887)) (node (lf 135801968418983) (lf 138552290541646) (lf 135801968418983) (lf 135801968418983)) (node (lf 1153045214564941984) (lf 1004393986301149204) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 1958111) (lf 990868890010124300) (lf 1958111) (lf 1958111))) (node (node (lf 5838659591) (lf 109955994976280) (lf 5838659591) (lf 5838659591)) (node (lf 11806492703664705568800) (lf 131956428636204) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 16040943787) (lf 105015709335608) (lf 16040943787) (lf 16040943787)) (node (lf 3178789) (lf 6789167522324991524902) (lf 3178789) (lf 3178789))) (node (node (lf 1319067) (lf 15033663516) (lf 1319067) (lf 1319067)) (node (lf 51132727140365) (lf 1135017065582264392) (lf 51132727140365) (lf 51132727140365)) (node (lf 16443662547) (lf 6124949611188743929864) (lf 16443662547) (lf 16443662547)) (node (lf 3162451) (lf 9002839868166017318962) (lf 3162451) (lf 3162451)))) (node (node (node (lf 9740205143286557491204) (lf 12215148598) (lf 134148204068944) (lf 9740205143286557491204)) (node (lf 16107700398) (lf 109963377180726) (lf 16107700398) (lf 16107700398)) (node (lf 51133398278219) (lf 630578720997998600) (lf 51133398278219) (lf 51133398278219)) (node (lf 9298289549712696230074) (lf 7748299120674179547148) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 1187857) (lf 1116971880478769168) (lf 1187857) (lf 1187857)) (node (lf 66524816023605) (lf 16644833400) (lf 66524816023605) (lf 66524816023605)) (node (lf 1925283) (lf 1062930883168428052) (lf 1925283) (lf 1925283)) (node (lf 17249018049) (lf 7453232284685629177876) (lf 17249018049) (lf 17249018049))) (node (node (lf 1269787) (lf 123157516566552) (lf 1269787) (lf 1269787)) (node (lf 1630279) (lf 1080962874132234292) (lf 1630279) (lf 1630279)) (node (lf 110016824881924623630630956) (lf 1062972120894373958) (lf 110016824881924623630630956) (lf 110016824881924623630630956)) (node (lf 3522863) (lf 8707755006783841157158) (lf 3522863) (lf 3522863))) (node (node (lf 4362346525) (lf 9150404801462079504412) (lf 4362346525) (lf 4362346525)) (node (lf 999912930287337614) (lf 9298239987019668127816) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 112434676557187077582389300) (lf 7305577260705321746440) (lf 112434676557187077582389300) (lf 112434676557187077582389300)) (node (lf 3539287) (lf 1098976173398753330) (lf 3539287) (lf 3539287))))) (node (node (node (node (lf 1106053) (lf 3309929) (lf 9003002001051137835064) (lf 1106053)) (node (lf 30239724199943) (lf 123155771981852) (lf 30239724199943) (lf 30239724199943)) (node (lf 63227757748243) (lf 1135026961187029068) (lf 63227757748243) (lf 63227757748243)) (node (lf 8121147479) (lf 6789203534629336137736) (lf 8121147479) (lf 8121147479))) (node (node (lf 13624270987) (lf 927820693310210064) (lf 13624270987) (lf 13624270987)) (node (lf 64324987412501) (lf 117660629778496) (lf 64324987412501) (lf 64324987412501)) (node (lf 51133398229021) (lf 122604674154504) (lf 51133398229021) (lf 51133398229021)) (node (lf 17249050861) (lf 6789203536828359393292) (lf 17249050861) (lf 17249050861))) (node (node (lf 10134659219) (lf 85764859985944) (lf 10134659219) (lf 10134659219)) (node (lf 102816351084699) (lf 105558217064492) (lf 102816351084699) (lf 102816351084699)) (node (lf 16040911015) (lf 1004423674323501094) (lf 16040911015) (lf 16040911015)) (node (lf 3260685) (lf 828743700665794580) (lf 3260685) (lf 3260685))) (node (node (lf 10478164982626875817996) (lf 963883575726948376) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 57729259986953) (lf 1008919578443104310) (lf 57729259986953) (lf 57729259986953)) (node (lf 16175194343) (lf 12818645072) (lf 16175194343) (lf 16175194343)) (node (lf 3506497) (lf 828755795293700138) (lf 3506497) (lf 3506497)))) (node (node (node (lf 172037) (lf 3277173) (lf 945864780378947654) (lf 172037)) (node (lf 837765199679471754) (lf 13825065004) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 1531287651155091538) (lf 9298239990318203011150) (lf 1531287651155091538) (lf 1531287651155091538)) (node (lf 70926621122665) (lf 9002902895471056437256) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 81000834017453136196747268) (lf 9664299024) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 1499191) (lf 14362001484) (lf 1499191) (lf 1499191)) (node (lf 138553297944732) (lf 76972189941772) (lf 138553297944732) (lf 138553297944732)) (node (lf 2105595) (lf 891789697402585100) (lf 2105595) (lf 2105595))) (node (node (lf 83417800140907063963435012) (lf 13422362648) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 138551351476380) (lf 138546787221548) (lf 138551351476380) (lf 138551351476380)) (node (lf 1925227) (lf 1062947375842844722) (lf 1925227) (lf 1925227)) (node (lf 3522841) (lf 945837291111841812) (lf 3522841) (lf 3522841))) (node (node (lf 270363) (lf 10469343260) (lf 270363) (lf 270363)) (node (lf 128657491869899) (lf 963875879145603136) (lf 128657491869899) (lf 128657491869899)) (node (lf 13577380161132323242064) (lf 122610311299164) (lf 13577380161132323242064) (lf 13577380161132323242064)) (node (lf 3359055) (lf 1098971775352045610) (lf 3359055) (lf 3359055)))) (node (node (node (lf 13355786375) (lf 3539325) (lf 8707854105766852788298) (lf 13355786375)) (node (lf 16040452267) (lf 105565196386356) (lf 16040452267) (lf 16040452267)) (node (lf 9076798001593970114710) (lf 9298276023513268551766) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 8255266907) (lf 8707854069482969071624) (lf 8255266907) (lf 8255266907))) (node (node (lf 5301723143) (lf 7084369458605781860368) (lf 5301723143) (lf 5301723143)) (node (lf 9076653869361651925158) (lf 16107044948) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 876647) (lf 1004411578487455764) (lf 876647) (lf 876647)) (node (lf 8658067577) (lf 8117513225325939146764) (lf 8658067577) (lf 8658067577))) (node (node (lf 12282159239) (lf 15032746008) (lf 12282159239) (lf 12282159239)) (node (lf 2105537) (lf 123156979941422) (lf 2105537) (lf 2105537)) (node (lf 9224444023324234301610) (lf 1098979471933562936) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3309861) (lf 8707628905994274553894) (lf 3309861) (lf 3309861))) (node (node (lf 1826977) (lf 810733698323677212) (lf 1826977) (lf 1826977)) (node (lf 12249124504285601153036) (lf 1008919579651063880) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 16846315731) (lf 7305541231908302716936) (lf 16846315731) (lf 16846315731)) (node (lf 3293523) (lf 8707755013380910923826) (lf 3293523) (lf 3293523)))) (node (node (node (lf 79174032212100) (lf 688195) (lf 1062964968028962898) (lf 79174032212100)) (node (lf 1466419) (lf 136351656640566) (lf 1466419) (lf 1466419)) (node (lf 121510733439179) (lf 666607518017028104) (lf 121510733439179) (lf 121510733439179)) (node (lf 68727329366109) (lf 9002677717688710758412) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 10035172900632860393480) (lf 8043708236831480463376) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 136901614297269) (lf 138555109113976) (lf 136901614297269) (lf 136901614297269)) (node (lf 7315726437) (lf 1099000914557960212) (lf 7315726437) (lf 7315726437)) (node (lf 9482761497348356702400) (lf 9002758786880050085908) (lf 9482761497348356702400) (lf 9482761497348356702400))) (node (node (lf 3959644171) (lf 927847081589604376) (lf 3959644171) (lf 3959644171)) (node (lf 98531217821735768226848834) (lf 8043708256622689763380) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 110016824881924623227781164) (lf 122609103142986) (lf 110016824881924623227781164) (lf 110016824881924623227781164)) (node (lf 3309875) (lf 9002920926362240368678) (lf 3309875) (lf 3309875))) (node (node (lf 10805813393) (lf 9150449837458353291292) (lf 10805813393) (lf 10805813393)) (node (lf 62127843434573) (lf 123159127375948) (lf 62127843434573) (lf 62127843434573)) (node (lf 112434676557187076642734132) (lf 8117233999950018412552) (lf 112434676557187076642734132) (lf 112434676557187076642734132)) (node (lf 3178845) (lf 891813888269008952) (lf 3178845) (lf 3178845))))) (node (node (node (node (lf 1138823) (lf 3244397) (lf 909835981749305414) (lf 1138823)) (node (lf 127005338427527) (lf 1008923974744850460) (lf 127005338427527) (lf 127005338427527)) (node (lf 102158438020455122562727954) (lf 1135039055815114828) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16712130791) (lf 7305739390291907379208) (lf 16712130791) (lf 16712130791))) (node (node (lf 7453250302387237781643) (lf 1080943082922508304) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 7852171285) (lf 136352327729216) (lf 7852171285) (lf 7852171285)) (node (lf 68725718556701) (lf 1099000913752653832) (lf 68725718556701) (lf 68725718556701)) (node (lf 16980549853) (lf 8117369110137863028748) (lf 16980549853) (lf 16980549853))) (node (node (lf 12013723795) (lf 900805692213133336) (lf 12013723795) (lf 12013723795)) (node (lf 16980123835) (lf 109956263641132) (lf 16980123835) (lf 16980123835)) (node (lf 1108016365720617126) (lf 1098983323579875366) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3408145) (lf 8707691946493453205524) (lf 3408145) (lf 3408145))) (node (node (lf 121506572230805) (lf 1117005965339246616) (lf 121506572230805) (lf 121506572230805)) (node (lf 13490512009) (lf 1117015865104990262) (lf 13490512009) (lf 13490512009)) (node (lf 16040943791) (lf 129749620613200) (lf 16040943791) (lf 16040943791)) (node (lf 3211591) (lf 7453376411968333201450) (lf 3211591) (lf 3211591)))) (node (node (node (lf 10000375941) (lf 3375481) (lf 1098987168515031110) (lf 10000375941)) (node (lf 8633913991695749628042) (lf 16107044908) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 1761367) (lf 1117010363385823316) (lf 1761367) (lf 1761367)) (node (lf 13872528070710125199416) (lf 8707773004689676255240) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 702640716170477700) (lf 131951059927056) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 93696104730989123407757334) (lf 16643981388) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 778327) (lf 990868890211549196) (lf 778327) (lf 778327)) (node (lf 2105535) (lf 8707754992490189996044) (lf 2105535) (lf 2105535))) (node (node (lf 85771907383428) (lf 14362001432) (lf 85771907383428) (lf 85771907383428)) (node (lf 516143) (lf 119852807913516) (lf 516143) (lf 516143)) (node (lf 7449960491) (lf 1098976173398679602) (lf 7449960491) (lf 7449960491)) (node (lf 3473693) (lf 1098959680724140052) (lf 3473693) (lf 3473693))) (node (node (lf 221207) (lf 102265050841116) (lf 221207) (lf 221207)) (node (lf 1053962173398212746) (lf 1117015865776078912) (lf 1053962173398212746) (lf 1053962173398212746)) (node (lf 17248952557) (lf 1099000919389798492) (lf 17248952557) (lf 17248952557)) (node (lf 3490127) (lf 990885383489945642) (lf 3490127) (lf 3490127)))) (node (node (node (lf 13355901063) (lf 3441023) (lf 990907372917112912) (lf 13355901063)) (node (lf 131403384971431) (lf 12080283700) (lf 131403384971431) (lf 131403384971431)) (node (lf 16711950537) (lf 1135039062526099568) (lf 16711950537) (lf 16711950537)) (node (lf 16980599019) (lf 9003074032256896827400) (lf 16980599019) (lf 16980599019))) (node (node (lf 11745239183) (lf 9150449830861283524624) (lf 11745239183) (lf 11745239183)) (node (lf 1515577) (lf 15034138710) (lf 1515577) (lf 1515577)) (node (lf 13060808272824844976194) (lf 81370236452884) (lf 13060808272824844976194) (lf 13060808272824844976194)) (node (lf 8658034753) (lf 990868890815528972) (lf 8658034753) (lf 8658034753))) (node (node (lf 13745439023113) (lf 98961147199512) (lf 13745439023113) (lf 13745439023113)) (node (lf 614467) (lf 7379562419573154644020) (lf 614467) (lf 614467)) (node (lf 62129722712109) (lf 122608834707526) (lf 62129722712109) (lf 62129722712109)) (node (lf 3309863) (lf 7305739406784581795878) (lf 3309863) (lf 3309863))) (node (node (lf 1826971) (lf 7084360458003596869660) (lf 1826971) (lf 1826971)) (node (lf 61028197556239) (lf 981894675970031688) (lf 61028197556239) (lf 61028197556239)) (node (lf 68727597867123) (lf 8117197971152999383048) (lf 68727597867123) (lf 68727597867123)) (node (lf 3424597) (lf 9002920932959310135346) (lf 3424597) (lf 3424597)))) (node (node (node (lf 109960827576452) (lf 123158725419080) (lf 1098999263142936668) (lf 109960827576452)) (node (lf 133603213615283) (lf 12482871354) (lf 133603213615283) (lf 133603213615283)) (node (lf 121510733373595) (lf 860288693024784392) (lf 121510733373595) (lf 121510733373595)) (node (lf 14020102025499227553884) (lf 7748380185467472363532) (lf 14020102025499227553884) (lf 14020102025499227553884))) (node (node (lf 10035389081661512712200) (lf 123154966675472) (lf 10035389081661512712200) (lf 10035389081661512712200)) (node (lf 1116998273120780468) (lf 98961147199532) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 893029) (lf 1004400584578973734) (lf 893029) (lf 893029)) (node (lf 3219847) (lf 8117333085738890510356) (lf 3219847) (lf 3219847))) (node (node (lf 12550643867) (lf 927851479636181016) (lf 12550643867) (lf 12550643867)) (node (lf 118211393167559) (lf 1080962874132299828) (lf 118211393167559) (lf 118211393167559)) (node (lf 1135039063399416036) (lf 111063493050442) (lf 1135039063399416036) (lf 1135039063399416036)) (node (lf 3424567) (lf 1062940778772955174) (lf 3424567) (lf 3424567))) (node (node (lf 15100813457) (lf 8043681221830785957916) (lf 15100813457) (lf 15100813457)) (node (lf 62127843434513) (lf 117653516222540) (lf 62127843434513) (lf 62127843434513)) (node (lf 139104933028069) (lf 6789149491433807593480) (lf 139104933028069) (lf 139104933028069)) (node (lf 3293533) (lf 909828286778523704) (lf 3293533) (lf 3293533)))))) (node (node (node (node (node (lf 90117) (lf 3195235) (lf 1062950674377605176) (lf 90117)) (node (lf 1466531) (lf 963856087936237596) (lf 1466531) (lf 1466531)) (node (lf 12396716465226540220488) (lf 981902372551442508) (lf 12396716465226540220488) (lf 12396716465226540220488)) (node (lf 9298276040563618513076) (lf 7305676339897124077576) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 5033287691) (lf 702640708586242064) (lf 5033287691) (lf 5033287691)) (node (lf 8929061901273685835922) (lf 131953878499386) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 9224371956933029609626) (lf 122604673957896) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 139105067180253) (lf 7305676342096147333132) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 10805715081) (lf 1008923973939544080) (lf 10805715081) (lf 10805715081)) (node (lf 11585104751532957909018) (lf 1080962874132037676) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 1892455) (lf 909832139229970470) (lf 1892455) (lf 1892455)) (node (lf 3326211) (lf 7305712375291212873748) (lf 3326211) (lf 3326211))) (node (node (lf 1286173) (lf 113254932774936) (lf 1286173) (lf 1286173)) (node (lf 963883583378350214) (lf 9298239976024551850036) (lf 963883583378350214) (lf 963883583378350214)) (node (lf 1957999) (lf 1098989367538212938) (lf 1957999) (lf 1957999)) (node (lf 3473723) (lf 1098969576328986662) (lf 3473723) (lf 3473723)))) (node (node (node (lf 729663413244969092) (lf 3408241) (lf 9002920943954426413126) (lf 729663413244969092)) (node (lf 8486322024707295297670) (lf 1080987066341130268) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 133055269986450) (lf 1008923978100293710) (lf 133055269986450) (lf 133055269986450)) (node (lf 16577781975) (lf 828737105206640648) (lf 16577781975) (lf 16577781975))) (node (node (lf 42333143965709) (lf 7895909104260166680592) (lf 42333143965709) (lf 42333143965709)) (node (lf 12148170901) (lf 119860189937736) (lf 12148170901) (lf 12148170901)) (node (lf 139103322218715) (lf 1004393985764278284) (lf 139103322218715) (lf 139103322218715)) (node (lf 1056879) (lf 7453313345080875483148) (lf 1056879) (lf 1056879))) (node (node (lf 1220629) (lf 1116978477548142616) (lf 1220629) (lf 1220629)) (node (lf 16980123829) (lf 1080973869248479276) (lf 16980123829) (lf 16980123829)) (node (lf 66528037642313) (lf 93465468461098) (lf 66528037642313) (lf 66528037642313)) (node (lf 3178773) (lf 9002902902068126203924) (lf 3178773) (lf 3178773))) (node (node (lf 10805813389) (lf 1080981565829988376) (lf 10805813389) (lf 10805813389)) (node (lf 50032947060747) (lf 7600959383852160712768) (lf 50032947060747) (lf 50032947060747)) (node (lf 1974385) (lf 1004423677276291154) (lf 1974385) (lf 1974385)) (node (lf 3162443) (lf 909820588586516522) (lf 3162443) (lf 3162443)))) (node (node (node (lf 4764803079) (lf 3187075) (lf 1062960569982255178) (lf 4764803079)) (node (lf 1351139264859291660) (lf 11677564974) (lf 1351139264859291660) (lf 1351139264859291660)) (node (lf 16577650899) (lf 138553498501204) (lf 16577650899) (lf 16577650899)) (node (lf 16712114361) (lf 1062924286098538504) (lf 16712114361) (lf 16712114361))) (node (node (lf 85771571798148) (lf 79170474704912) (lf 85771571798148) (lf 85771571798148)) (node (lf 135802102669479) (lf 15034073166) (lf 135802102669479) (lf 135802102669479)) (node (lf 1827023) (lf 1098955282677751820) (lf 1827023) (lf 1827023)) (node (lf 2023663) (lf 909804097522712588) (lf 2023663) (lf 2023663))) (node (node (lf 1237015) (lf 16912449560) (lf 1237015) (lf 1237015)) (node (lf 1581121) (lf 1117010363385823276) (lf 1581121) (lf 1581121)) (node (lf 15906726091) (lf 122607895183416) (lf 15906726091) (lf 15906726091)) (node (lf 3473695) (lf 1062930883168501780) (lf 3473695) (lf 3473695))) (node (node (lf 778263) (lf 10469670940) (lf 778263) (lf 778263)) (node (lf 51132458688525) (lf 123158724706376) (lf 51132458688525) (lf 51132458688525)) (node (lf 7718199347) (lf 1099008059235991647) (lf 7718199347) (lf 7718199347)) (node (lf 3260753) (lf 9003074050948594499626) (lf 3260753) (lf 3260753)))) (node (node (node (lf 40133852274697) (lf 123156242333724) (lf 1062970465587003472) (lf 40133852274697)) (node (lf 16174669969) (lf 136351522422836) (lf 16174669969) (lf 16174669969)) (node (lf 136354475983048) (lf 115461539487826) (lf 136354475983048) (lf 136354475983048)) (node (lf 16846250203) (lf 7305577262904345001996) (lf 16846250203) (lf 16846250203))) (node (node (lf 13892706439) (lf 9150485859658302554128) (lf 13892706439) (lf 13892706439)) (node (lf 66524816023607) (lf 131956025983066) (lf 66524816023607) (lf 66524816023607)) (node (lf 1925351) (lf 1004423673115541524) (lf 1925351) (lf 1925351)) (node (lf 17249050817) (lf 9003074034455920082956) (lf 17249050817) (lf 17249050817))) (node (node (lf 10330428896601853558792) (lf 900819985864507416) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 15302459524) (lf 900818886621462580) (lf 15302459524) (lf 15302459524)) (node (lf 62129722466349) (lf 108858631249990) (lf 62129722466349) (lf 62129722466349)) (node (lf 3359023) (lf 891803991053746214) (lf 3359023) (lf 3359023))) (node (node (lf 1318945) (lf 8855247889082935050268) (lf 1318945) (lf 1318945)) (node (lf 131405532717199) (lf 9298140907827865796680) (lf 131405532717199) (lf 131405532717199)) (node (lf 66528305913909) (lf 6272559592575707807752) (lf 66528305913909) (lf 66528305913909)) (node (lf 3424599) (lf 1098976173398556722) (lf 3424599) (lf 3424599))))) (node (node (node (node (lf 155655) (lf 3211625) (lf 8707809059874974351416) (lf 155655)) (node (lf 160535408967684) (lf 1008919576698273820) (lf 160535408967684) (lf 160535408967684)) (node (lf 1728595) (lf 1135024762163740748) (lf 1728595) (lf 1728595)) (node (lf 1135043461982748852) (lf 765686710423339016) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 11476770955) (lf 819734300642705424) (lf 11476770955) (lf 11476770955)) (node (lf 64325255864371) (lf 12885524544) (lf 64325255864371) (lf 64325255864371)) (node (lf 68725718605909) (lf 990866691188293640) (lf 68725718605909) (lf 68725718605909)) (node (lf 141304224719069) (lf 8117333081340843999244) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 5570207763) (lf 9150666003643397701648) (lf 5570207763) (lf 5570207763)) (node (lf 16845856947) (lf 1116992771199516716) (lf 16845856947) (lf 16845856947)) (node (lf 7047274535) (lf 945860936248999974) (lf 7047274535) (lf 7047274535)) (node (lf 3326217) (lf 9002812830075578630164) (lf 3326217) (lf 3326217))) (node (node (lf 10477894764999764770828) (lf 15033008152) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 1646665) (lf 9150449851752004452406) (lf 1646665) (lf 1646665)) (node (lf 7449927727) (lf 122609640030288) (lf 7449927727) (lf 7449927727)) (node (lf 3408193) (lf 9002812842170206535722) (lf 3408193) (lf 3408193)))) (node (node (node (lf 73733) (lf 3506545) (lf 1062958370958999622) (lf 73733)) (node (lf 10994736881380184383498) (lf 12885426220) (lf 10994736881380184383498) (lf 10994736881380184383498)) (node (lf 51132995624981) (lf 1117015866715603022) (lf 51132995624981) (lf 51132995624981)) (node (lf 2039929) (lf 7748524298456525225992) (lf 2039929) (lf 2039929))) (node (node (lf 81000833945388945089052676) (lf 98965710602256) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 16443187381) (lf 138551887888456) (lf 16443187381) (lf 16443187381)) (node (lf 138553499295962) (lf 909804096918732812) (lf 138553499295962) (lf 138553499295962)) (node (lf 974959) (lf 828739304229896204) (lf 974959) (lf 974959))) (node (node (lf 29138736029701) (lf 12214255640) (lf 29138736029701) (lf 29138736029701)) (node (lf 138551351525556) (lf 119852807847980) (lf 138551351525556) (lf 138551351525556)) (node (lf 13282196222757368004680) (lf 909824987639660594) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 3408153) (lf 909808495569223700) (lf 3408153) (lf 3408153))) (node (node (lf 14832345237) (lf 131956428636184) (lf 14832345237) (lf 14832345237)) (node (lf 99740291233316286277107722) (lf 7896134310629814681664) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 70926084153425) (lf 1062972121699680338) (lf 70926084153425) (lf 70926084153425)) (node (lf 3391821) (lf 990885382684540970) (lf 3391821) (lf 3391821)))) (node (node (node (lf 9597689991) (lf 3416479) (lf 8707809069770579001418) (lf 9597689991)) (node (lf 91277957943849737030778894) (lf 136351119769646) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 135804116164807) (lf 9298140915524447191126) (lf 135804116164807) (lf 135804116164807)) (node (lf 8389615723) (lf 8707809033486695284744) (lf 8389615723) (lf 8389615723))) (node (node (lf 5301739535) (lf 7379508356586416799760) (lf 5301739535) (lf 5301739535)) (node (lf 135801968418967) (lf 14362001492) (lf 135801968418967) (lf 135801968418967)) (node (lf 843877) (lf 1004396185324437524) (lf 843877) (lf 843877)) (node (lf 1958079) (lf 76972793921548) (lf 1958079) (lf 1958079))) (node (node (lf 5838921751) (lf 5100634136) (lf 5838921751) (lf 5838921751)) (node (lf 1441222253865320480) (lf 138553498501164) (lf 1441222253865320480) (lf 1441222253865320480)) (node (lf 16846250187) (lf 122607895380024) (lf 16846250187) (lf 16846250187)) (node (lf 3195173) (lf 7305676356389798494246) (lf 3195173) (lf 3195173))) (node (node (lf 1319063) (lf 131951865233436) (lf 1319063) (lf 1319063)) (node (lf 59928820162573) (lf 927851480038883400) (lf 59928820162573) (lf 59928820162573)) (node (lf 16443662515) (lf 6272523563778688778248) (lf 16443662515) (lf 16443662515)) (node (lf 3195219) (lf 7453376416366379712562) (lf 3195219) (lf 3195219)))) (node (node (node (lf 9740205143287027277830) (lf 12886237248) (lf 1099008059235991632) (lf 9740205143287027277830)) (node (lf 16107552912) (lf 12214435894) (lf 16107552912) (lf 16107552912)) (node (lf 67626072694859) (lf 1004379691844468744) (lf 67626072694859) (lf 67626072694859)) (node (lf 2072701) (lf 8117234002149041668108) (lf 2072701) (lf 2072701))) (node (node (lf 9346855575561) (lf 1134986279256686608) (lf 9346855575561) (lf 9346855575561)) (node (lf 66524279119897) (lf 16913268860) (lf 66524279119897) (lf 66524279119897)) (node (lf 1990819) (lf 1062972117538930708) (lf 1990819) (lf 1990819)) (node (lf 17248952545) (lf 747678907372978196) (lf 17248952545) (lf 17248952545))) (node (node (lf 1946378251) (lf 1116992771199516696) (lf 1946378251) (lf 1946378251)) (node (lf 47834058006599) (lf 1135006070465986612) (lf 47834058006599) (lf 47834058006599)) (node (lf 110016382146554406048989228) (lf 1098987168514957382) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (node (lf 3162419) (lf 9002902911963730853926) (lf 3162419) (lf 3162419))) (node (node (lf 2214797329) (lf 7896044218846057807900) (lf 2214797329) (lf 2214797329)) (node (lf 1071978770998050958) (lf 9298276015816687157320) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 112434676557187077582258228) (lf 7453151213295266594824) (lf 112434676557187077582258228) (lf 112434676557187077582258228)) (node (lf 3359067) (lf 9003074055346641010738) (lf 3359067) (lf 3359067))))) (node (node (node (node (lf 1138821) (lf 3342697) (lf 1062950674377801784) (lf 1138821)) (node (lf 1324114368627269638) (lf 1080949679992766492) (lf 1324114368627269638) (lf 1324114368627269638)) (node (lf 102158438020456222141603906) (lf 131956428636236) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 8121147447) (lf 801715505831755784) (lf 8121147447) (lf 8121147447))) (node (node (lf 11476885643) (lf 79170474541072) (lf 11476885643) (lf 11476885643)) (node (lf 3825639445) (lf 119859653066816) (lf 3825639445) (lf 3825639445)) (node (lf 68725718605853) (lf 1062924286098661384) (lf 68725718605853) (lf 68725718605853)) (node (lf 17249050845) (lf 7305712370893166362636) (lf 17249050845) (lf 17249050845))) (node (node (lf 10403094675) (lf 810733698323546136) (lf 10403094675) (lf 10403094675)) (node (lf 9224227823600260169882) (lf 927847081589604396) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 16577781959) (lf 105014501376038) (lf 16577781959) (lf 16577781959)) (node (lf 3293453) (lf 7748461254658811691028) (lf 3293453) (lf 3293453))) (node (node (lf 10478164980977407000588) (lf 981897974504865816) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 57729796874249) (lf 9150512902146787754038) (lf 57729796874249) (lf 57729796874249)) (node (lf 16175194319) (lf 6980100176) (lf 16175194319) (lf 16175194319)) (node (lf 3522881) (lf 828755796904312874) (lf 3522881) (lf 3522881)))) (node (node (node (lf 9463472261) (lf 3309941) (lf 8707809067571555745862) (lf 9463472261)) (node (lf 1053944579064422562) (lf 688172) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 1531274456545771540) (lf 981902372551442516) (lf 1531274456545771540) (lf 1531274456545771540)) (node (lf 66528306077753) (lf 909801896888844296) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 81000834017453136398098436) (lf 113259361976336) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 31339772796967) (lf 14630469708) (lf 31339772796967) (lf 31339772796967)) (node (lf 138553499295900) (lf 122604942393356) (lf 138553499295900) (lf 138553499295900)) (node (lf 2105591) (lf 7748524300655548481548) (lf 2105591) (lf 2105591))) (node (node (lf 83418980840614172431630340) (lf 622616) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 532543) (lf 113255335444524) (lf 532543) (lf 532543)) (node (lf 8255283307) (lf 1062972119552196658) (lf 8255283307) (lf 8255283307)) (node (lf 3375389) (lf 990873288056635412) (lf 3375389) (lf 3375389))) (node (node (lf 270359) (lf 95667980976156) (lf 270359) (lf 270359)) (node (lf 119860593516682) (lf 123158187900992) (lf 119860593516682) (lf 119860593516682)) (node (lf 13577380161132323209296) (lf 1062970465587028060) (lf 13577380161132323209296) (lf 13577380161132323209296)) (node (lf 3408207) (lf 945849387216158762) (lf 3408207) (lf 3408207)))) (node (node (node (lf 11208351879) (lf 3359103) (lf 1062960569982451786) (lf 11208351879)) (node (lf 11745419407) (lf 109963242962996) (lf 11745419407) (lf 11745419407)) (node (lf 15101255881) (lf 1080987070501879898) (lf 15101255881) (lf 15101255881)) (node (lf 8255266875) (lf 9003001974662858768392) (lf 8255266875) (lf 8255266875))) (node (node (lf 5301985295) (lf 9150404794865009737744) (lf 5301985295) (lf 5301985295)) (node (lf 9076653869361651925142) (lf 16643981396) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 942183) (lf 909808494965243924) (lf 942183) (lf 942183)) (node (lf 8658067569) (lf 945832894541742092) (lf 8658067569) (lf 8658067569))) (node (node (lf 14429642887) (lf 136347495268376) (lf 14429642887) (lf 14429642887)) (node (lf 17248559289) (lf 6863008549512073887796) (lf 17248559289) (lf 17248559289)) (node (lf 1941613) (lf 909835982755938374) (lf 1941613) (lf 1941613)) (node (lf 3326245) (lf 9002776811174164250662) (lf 3326245) (lf 3326245))) (node (node (lf 1269911) (lf 85767007600668) (lf 1269911) (lf 1269911)) (node (lf 12249124504285802504204) (lf 9150512912042392404040) (lf 12249124504285802504204) (lf 12249124504285802504204)) (node (lf 16846315699) (lf 7453115184498247565320) (lf 16846315699) (lf 16846315699)) (node (lf 3342675) (lf 9002902918560800620594) (lf 3342675) (lf 3342675)))) (node (node (node (lf 900799099506311300) (lf 1835171) (lf 1098993765584797778) (lf 900799099506311300)) (node (lf 11289920813158069854226) (lf 138550679928886) (lf 11289920813158069854226) (lf 11289920813158069854226)) (node (lf 138003542139091) (lf 1004384089891045384) (lf 138003542139091) (lf 138003542139091)) (node (lf 114852675792889672658419804) (lf 6272640659568023879692) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 10035389073414974177288) (lf 1008919575892967440) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 136902151184567) (lf 123156979630124) (lf 136902151184567) (lf 136902151184567)) (node (lf 7852597349) (lf 860280998456541222) (lf 7852597349) (lf 7852597349)) (node (lf 3162371) (lf 6789167512429386874900) (lf 3162371) (lf 3162371))) (node (node (lf 6107389979) (lf 123158187737112) (lf 6107389979) (lf 6107389979)) (node (lf 98530627489893313900199942) (lf 1008919578308886580) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 139104396091627) (lf 1004418179181199434) (lf 139104396091627) (lf 139104396091627)) (node (lf 3326259) (lf 945847186716491814) (lf 3326259) (lf 3326259))) (node (node (lf 12953329821) (lf 900805692481929244) (lf 12953329821) (lf 12953329821)) (node (lf 44535523155985) (lf 1080977167783411788) (lf 44535523155985) (lf 44535523155985)) (node (lf 139104933028083) (lf 666607518621007880) (lf 139104933028083) (lf 139104933028083)) (node (lf 3195229) (lf 8707755016679445807160) (lf 3195229) (lf 3195229))))) (node (node (node (node (lf 1204359) (lf 3260781) (lf 7748542346939895201862) (lf 1204359)) (node (lf 819750800901554310) (lf 8855401011470265925660) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 102158438020456222074355730) (lf 963883575726997582) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 16712130775) (lf 7453313342881852227592) (lf 16712130775) (lf 16712130775))) (node (node (lf 1155085) (lf 1116971880478343184) (lf 1155085) (lf 1155085)) (node (lf 11363716797751741530132) (lf 138551351017536) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 68725718491165) (lf 860268902083624972) (lf 68725718491165) (lf 68725718491165)) (node (lf 16980484317) (lf 801717706465624076) (lf 16980484317) (lf 16980484317))) (node (node (lf 14161207443) (lf 85767007469592) (lf 14161207443) (lf 14161207443)) (node (lf 12550840477) (lf 927851479636181036) (lf 12550840477) (lf 12550840477)) (node (lf 66528037642343) (lf 1099000915765919782) (lf 66528037642343) (lf 66528037642343)) (node (lf 3440913) (lf 9002839851673342902292) (lf 3440913) (lf 3440913))) (node (node (lf 10537361549) (lf 117653516222488) (lf 10537361549) (lf 10537361549)) (node (lf 1646729) (lf 1008911882130030650) (lf 1646729) (lf 1646729)) (node (lf 16040911055) (lf 129757338239056) (lf 16040911055) (lf 16040911055)) (node (lf 3227975) (lf 891806190077001770) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1155205) (lf 3424633) (lf 9003074066341757288518) (lf 1155205)) (node (lf 3020251149) (lf 16643981356) (lf 3020251149) (lf 3020251149)) (node (lf 12617996332616565440534) (lf 123159932780628) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 16712130805) (lf 9002920909869565952008) (lf 16712130805) (lf 16712130805))) (node (node (lf 702640716170477700) (lf 136349106503696) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 101717107957927) (lf 16912449612) (lf 101717107957927) (lf 101717107957927)) (node (lf 778319) (lf 1004423672578670604) (lf 778319) (lf 778319)) (node (lf 2056439) (lf 9002902897670079692812) (lf 2056439) (lf 2056439))) (node (node (lf 98966516703378) (lf 14630469656) (lf 98966516703378) (lf 98966516703378)) (node (lf 1581247) (lf 15033073708) (lf 1581247) (lf 1581247)) (node (lf 8255266859) (lf 1099000916571226162) (lf 8255266859) (lf 8255266859)) (node (lf 3490077) (lf 945837292588253204) (lf 3490077) (lf 3490077))) (node (node (lf 221199) (lf 105563585773596) (lf 221199) (lf 221199)) (node (lf 51132727140427) (lf 927851479636213832) (lf 51132727140427) (lf 51132727140427)) (node (lf 140753663541484) (lf 129749620686943) (lf 140753663541484) (lf 140753663541484)) (node (lf 3539279) (lf 8707854088174666743850) (lf 3539279) (lf 3539279)))) (node (node (node (lf 13356032135) (lf 3506559) (lf 115455700910160) (lf 13356032135)) (node (lf 131403384971407) (lf 117659824472116) (lf 131403384971407) (lf 131403384971407)) (node (lf 136354475983048) (lf 122606687084582) (lf 136354475983048) (lf 136354475983048)) (node (lf 16980599003) (lf 6124985642184786214924) (lf 16980599003) (lf 16980599003))) (node (node (lf 13892722831) (lf 900799095412162576) (lf 13892722831) (lf 13892722831)) (node (lf 35737953558581) (lf 131955757547606) (lf 35737953558581) (lf 35737953558581)) (node (lf 1892581) (lf 122605479264276) (lf 1892581) (lf 1892581)) (node (lf 8657969217) (lf 8707854071681992327180) (lf 8657969217) (lf 8657969217))) (node (node (lf 18143619751945) (lf 123157382332440) (lf 18143619751945) (lf 18143619751945)) (node (lf 680003) (lf 864790089602433076) (lf 680003) (lf 680003)) (node (lf 68726792478765) (lf 945864779774967878) (lf 68726792478765) (lf 68726792478765)) (node (lf 3162411) (lf 828753596270444582) (lf 3162411) (lf 3162411))) (node (node (lf 1237135) (lf 7379508363183486566428) (lf 1237135) (lf 1237135)) (node (lf 100949364644900102929465358) (lf 123158724771912) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 66528306159701) (lf 630578721601978376) (lf 66528306159701) (lf 66528306159701)) (node (lf 3490133) (lf 945853783786258482) (lf 3490133) (lf 3490133)))) (node (node (node (lf 1138699) (lf 1135017068199903304) (lf 9003074078436385194076) (lf 1138699)) (node (lf 6863008549520194945170) (lf 113262180548666) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 138003407855819) (lf 891787499385962504) (lf 138003407855819) (lf 138003407855819)) (node (lf 14020088513050675347548) (lf 747674510937079820) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 9731956877) (lf 1080943082922999824) (lf 9731956877) (lf 9731956877)) (node (lf 136351858475188) (lf 927840484519739436) (lf 136351858475188) (lf 136351858475188)) (node (lf 958565) (lf 860288695038050342) (lf 958565) (lf 958565)) (node (lf 3227907) (lf 765693307493105684) (lf 3227907) (lf 3227907))) (node (node (lf 14698127515) (lf 109956800512024) (lf 14698127515) (lf 14698127515)) (node (lf 127007486189767) (lf 1135006070466052148) (lf 127007486189767) (lf 127007486189767)) (node (lf 131957302051044) (lf 111057654505546) (lf 131957302051044) (lf 131957302051044)) (node (lf 3506487) (lf 1098969576328790054) (lf 3506487) (lf 3506487))) (node (node (lf 15101075617) (lf 8855337961075482624028) (lf 15101075617) (lf 15101075617)) (node (lf 62127843418185) (lf 119852807913548) (lf 62127843418185) (lf 62127843418185)) (node (lf 139104933028021) (lf 747672310303211528) (lf 139104933028021) (lf 139104933028021)) (node (lf 3342685) (lf 8707773031077955321912) (lf 3342685) (lf 3342685)))))) (node (node (node (node (node (lf 155653) (lf 3228003) (lf 1098979471933440056) (lf 155653)) (node (lf 160532187676676) (lf 123155771916316) (lf 160532187676676) (lf 160532187676676)) (node (lf 12396576851988690042896) (lf 123159664312396) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 1135043461982863540) (lf 7453250292487068925960) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 5033517067) (lf 9663873040) (lf 5033517067) (lf 5033517067)) (node (lf 1482805) (lf 136351925076026) (lf 1482805) (lf 1482805)) (node (lf 9224371956382669815962) (lf 945830694914506760) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 16980599021) (lf 7453250294686092181516) (lf 16980599021) (lf 16980599021))) (node (node (lf 720655664502898824) (lf 1008926172962832400) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 11585104751532957843482) (lf 1135006070465789996) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 7449944167) (lf 1004413778718703654) (lf 7449944167) (lf 7449944167)) (node (lf 3178761) (lf 801722102901522452) (lf 3178761) (lf 3178761))) (node (node (lf 15944730714125) (lf 5637767192) (lf 15944730714125) (lf 15944730714125)) (node (lf 1035941177416278150) (lf 864791189114060854) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 7584211023) (lf 1099000918181838922) (lf 7584211023) (lf 7584211023)) (node (lf 3506491) (lf 9003074048749571244070) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1089541) (lf 3441009) (lf 945864778902536262) (lf 1089541)) (node (lf 1400875) (lf 11677319212) (lf 1400875) (lf 1400875)) (node (lf 133055538421906) (lf 9150548944137946316878) (lf 133055538421906) (lf 133055538421906)) (node (lf 16577781943) (lf 8707691939896383438856) (lf 16577781943) (lf 16577781943))) (node (node (lf 42334217707533) (lf 8043483056850111528976) (lf 42334217707533) (lf 42334217707533)) (node (lf 16443154611) (lf 15034024008) (lf 16443154611) (lf 16443154611)) (node (lf 123709890977949) (lf 801717705861644300) (lf 123709890977949) (lf 123709890977949)) (node (lf 1056863) (lf 828739302619283468) (lf 1056863) (lf 1056863))) (node (node (lf 46732801122323) (lf 360472) (lf 46732801122323) (lf 46732801122323)) (node (lf 16980123805) (lf 1135017065582231596) (lf 16980123805) (lf 16980123805)) (node (lf 108807751488355205487820872) (lf 122606955855914) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 3277077) (lf 909808493958610964) (lf 3277077) (lf 3277077))) (node (node (lf 14832378013) (lf 1117010363385823256) (lf 14832378013) (lf 14832378013)) (node (lf 58829174300683) (lf 963875879145537600) (lf 58829174300683) (lf 58829174300683)) (node (lf 62129856946281) (lf 115455701016658) (lf 62129856946281) (lf 62129856946281)) (node (lf 3195211) (lf 909820590197129258) (lf 3195211) (lf 3195211)))) (node (node (node (lf 4764852231) (lf 3219847) (lf 1098989367538090058) (lf 4764852231)) (node (lf 1433647) (lf 113261375242286) (lf 1433647) (lf 1433647)) (node (lf 14430134423) (lf 1008926177660452950) (lf 14430134423) (lf 14430134423)) (node (lf 17249018041) (lf 1098953083654373384) (lf 17249018041) (lf 17249018041))) (node (node (lf 1171471) (lf 123154966347792) (lf 1171471) (lf 1171471)) (node (lf 135802102669463) (lf 131955220676686) (lf 135802102669463) (lf 135802102669463)) (node (lf 17248821469) (lf 1099000914021089292) (lf 17248821469) (lf 17248821469)) (node (lf 2023647) (lf 9002920912068589207564) (lf 2023647) (lf 2023647))) (node (node (lf 3691192343) (lf 98959536521240) (lf 3691192343) (lf 3691192343)) (node (lf 1441187619047669792) (lf 123159932780588) (lf 1441187619047669792) (lf 1441187619047669792)) (node (lf 15906726059) (lf 1004418177973239864) (lf 15906726059) (lf 15906726059)) (node (lf 3490079) (lf 1098959680724336660) (lf 3490079) (lf 3490079))) (node (node (lf 516111) (lf 117658213859356) (lf 516111) (lf 516111)) (node (lf 59928551710733) (lf 1080973869248512072) (lf 59928551710733) (lf 59928551710733)) (node (lf 16577896691) (lf 1099008066416705644) (lf 16577896691) (lf 16577896691)) (node (lf 3293521) (lf 828760193340211250) (lf 3293521) (lf 3293521)))) (node (node (node (lf 9739988966106397196292) (lf 1335340) (lf 1098999263142838352) (lf 9739988966106397196292)) (node (lf 16174817425) (lf 138550545711156) (lf 16174817425) (lf 16174817425)) (node (lf 16644833480) (lf 122610311200831) (lf 16644833480) (lf 16644833480)) (node (lf 16846250171) (lf 7453151215494289850380) (lf 16846250171) (lf 16846250171))) (node (node (lf 13892968591) (lf 79170474967056) (lf 13892968591) (lf 13892968591)) (node (lf 66524279136281) (lf 136354072559706) (lf 66524279136281) (lf 66524279136281)) (node (lf 1990887) (lf 81370840555540) (lf 1990887) (lf 1990887)) (node (lf 17249018097) (lf 6789149498030877360148) (lf 17249018097) (lf 17249018097))) (node (node (lf 10330428900450345598984) (lf 100060658843672) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 15302459524) (lf 98961684267060) (lf 15302459524) (lf 15302459524)) (node (lf 68726792233005) (lf 122608834904134) (lf 68726792233005) (lf 68726792233005)) (node (lf 3457327) (lf 7748524314949199642662) (lf 3457327) (lf 3457327))) (node (node (lf 2214830105) (lf 7084369465202851627036) (lf 2214830105) (lf 2214830105)) (node (lf 131405532684431) (lf 1080987069293920328) (lf 131405532684431) (lf 131405532684431)) (node (lf 68727329169461) (lf 6567707497755597504520) (lf 68727329169461) (lf 68727329169461)) (node (lf 3473751) (lf 8707809056576439468082) (lf 3473751) (lf 3473751))))) (node (node (node (node (lf 155659) (lf 3228009) (lf 990893080071340088) (lf 155659)) (node (lf 1315106070263595012) (lf 8855364982673246896156) (lf 1315106070263595012) (lf 1315106070263595012)) (node (lf 50033618231379) (lf 123159932780620) (lf 50033618231379) (lf 50033618231379)) (node (lf 2023543) (lf 8707628889501600137224) (lf 2023543) (lf 2023543))) (node (node (lf 13624254603) (lf 864770297587499024) (lf 13624254603) (lf 13624254603)) (node (lf 3557187605) (lf 113262583201856) (lf 3557187605) (lf 3557187605)) (node (lf 51133398294557) (lf 1004423672310235144) (lf 51133398294557) (lf 51133398294557)) (node (lf 17249050869) (lf 765688909446594572) (lf 17249050869) (lf 17249050869))) (node (node (lf 5570256915) (lf 9298239956233342550032) (lf 5570256915) (lf 5570256915)) (node (lf 12550758555) (lf 102259682132012) (lf 12550758555) (lf 12550758555)) (node (lf 6912794663) (lf 1004418176765280294) (lf 6912794663) (lf 6912794663)) (node (lf 3178765) (lf 7305739396888977145876) (lf 3178765) (lf 3178765))) (node (node (lf 85837127537679366701088780) (lf 131948912148504) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 57729796874311) (lf 7896107283534492270646) (lf 57729796874311) (lf 57729796874311)) (node (lf 7449731119) (lf 120952655151184) (lf 7449731119) (lf 7449731119)) (node (lf 3440961) (lf 7305739408983605051434) (lf 3440961) (lf 3440961)))) (node (node (node (lf 1409392645) (lf 3539313) (lf 1098987168514834502) (lf 1409392645)) (node (lf 102816082649227) (lf 13422362668) (lf 102816082649227) (lf 102816082649227)) (node (lf 64327135158293) (lf 1135030265225117774) (lf 64327135158293) (lf 64327135158293)) (node (lf 66528440393833) (lf 8117459179931387346952) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 81000834017446539126980612) (lf 102264245534736) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 16443154581) (lf 13825065036) (lf 16443154581) (lf 16443154581)) (node (lf 123160135155868) (lf 1004413776973873164) (lf 123160135155868) (lf 123160135155868)) (node (lf 974943) (lf 8707691942095406694412) (lf 974943) (lf 974943))) (node (node (lf 46732801155093) (lf 12482723864) (lf 46732801155093) (lf 46732801155093)) (node (lf 138551351525532) (lf 15033008172) (lf 138551351525532) (lf 138551351525532)) (node (lf 13282196226605860044872) (lf 1004423675128807474) (lf 13282196226605860044872) (lf 13282196226605860044872)) (node (lf 3424537) (lf 8707773011286746021908) (lf 3424537) (lf 3424537))) (node (node (lf 14832345229) (lf 136354475212824) (lf 14832345229) (lf 14832345229)) (node (lf 99740291233317385788735498) (lf 1008919579114192960) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 13577380161132323242088) (lf 1099000918718709842) (lf 13577380161132323242088) (lf 13577380161132323242088)) (node (lf 3490125) (lf 93465468338218) (lf 3490125) (lf 3490125)))) (node (node (node (lf 10134560903) (lf 3441021) (lf 9002956974950468698186) (lf 10134560903)) (node (lf 11745452199) (lf 100067638165556) (lf 11745452199) (lf 11745452199)) (node (lf 135804116164759) (lf 1080987070233444438) (lf 135804116164759) (lf 135804116164759)) (node (lf 8389615707) (lf 9002956938666584981512) (lf 8389615707) (lf 8389615707))) (node (node (lf 5301723147) (lf 810727102864588816) (lf 5301723147) (lf 5301723147)) (node (lf 135801968320663) (lf 14630469716) (lf 135801968320663) (lf 135801968320663)) (node (lf 876645) (lf 1004400583371014164) (lf 876645) (lf 876645)) (node (lf 9445859000902036996286) (lf 1062926485121794060) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 12282159251) (lf 113254932512792) (lf 12282159251) (lf 12282159251)) (node (lf 1581241) (lf 6715425586424339398702) (lf 1581241) (lf 1581241)) (node (lf 16846250155) (lf 1062972119954849848) (lf 16846250155) (lf 16846250155)) (node (lf 3227941) (lf 7453250308979743342630) (lf 3227941) (lf 3227941))) (node (node (lf 1319055) (lf 136349911810076) (lf 1319055) (lf 1319055)) (node (lf 59929625468941) (lf 7896134315027861192776) (lf 59929625468941) (lf 59929625468941)) (node (lf 16577880275) (lf 6567671468958578475016) (lf 16577880275) (lf 16577880275)) (node (lf 3227987) (lf 891810588123512882) (lf 3227987) (lf 3227987)))) (node (node (node (lf 9740205143287027277828) (lf 13423108168) (lf 990907373722501202) (lf 9740205143287027277828)) (node (lf 131954281660560) (lf 15033876534) (lf 131954281660560) (lf 131954281660560)) (node (lf 104576584825608357357961242) (lf 666607515869544456) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 68727732084845) (lf 666609717644263436) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 18143082815497) (lf 927820693713305616) (lf 18143082815497) (lf 18143082815497)) (node (lf 66524816023577) (lf 136355548954736) (lf 66524816023577) (lf 66524816023577)) (node (lf 1089999768121016482) (lf 1098983322371915796) (lf 1089999768121016482) (lf 1089999768121016482)) (node (lf 17248952513) (lf 747678908983590932) (lf 17248952513) (lf 17248952513))) (node (node (lf 3959660571) (lf 123157785034776) (lf 3959660571) (lf 3959660571)) (node (lf 56630687948871) (lf 927840484922605620) (lf 56630687948871) (lf 56630687948871)) (node (lf 110016824881924623630434348) (lf 1099000917913403462) (lf 110016824881924623630434348) (lf 110016824881924623630434348)) (node (lf 3195187) (lf 7748542329347709157414) (lf 3195187) (lf 3195187))) (node (node (lf 4362346521) (lf 7896071240443822080028) (lf 4362346521) (lf 4362346521)) (node (lf 1071978770998018190) (lf 113255335444556) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 112434528969722038816768052) (lf 666607517010395144) (lf 112434528969722038816768052) (lf 112434528969722038816768052)) (node (lf 3391835) (lf 891813886658396216) (lf 3391835) (lf 3391835))))) (node (node (node (node (lf 1204357) (lf 3178861) (lf 1098979471933636664) (lf 1204357)) (node (lf 1324114369164140550) (lf 1134992876326518812) (lf 1324114369164140550) (lf 1324114369164140550)) (node (lf 102157552558725185994768402) (lf 138553498501196) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 7986667575) (lf 8707664918298619166728) (lf 7986667575) (lf 7986667575))) (node (node (lf 13624369291) (lf 963849490866044944) (lf 13624369291) (lf 13624369291)) (node (lf 7852204085) (lf 15033958464) (lf 7852204085) (lf 7852204085)) (node (lf 68725718556749) (lf 1062972116733624328) (lf 68725718556749) (lf 68725718556749)) (node (lf 139104664527069) (lf 801717704855011340) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 12013707411) (lf 819740897712504856) (lf 12013707411) (lf 12013707411)) (node (lf 12953542837) (lf 123158187737132) (lf 12953542837) (lf 12953542837)) (node (lf 16577781927) (lf 1062954526560845862) (lf 16577781927) (lf 16577781927)) (node (lf 3326221) (lf 8117396136133673811988) (lf 3326221) (lf 3326221))) (node (node (lf 10478164982626875768844) (lf 123159127375896) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 1646791) (lf 123157516812342) (lf 1646791) (lf 1646791)) (node (lf 16175194287) (lf 14966128720) (lf 16175194287) (lf 16175194287)) (node (lf 3547567) (lf 8707691958588081111082) (lf 3547567) (lf 3547567)))) (node (node (node (lf 10000343173) (lf 3342709) (lf 8707854103567829532742) (lf 10000343173)) (node (lf 1053937981793255562) (lf 14362001452) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 12544308438262509879316) (lf 123159664312404) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 13872528070710259515448) (lf 7748542312855034740744) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 86321394720907) (lf 9664364560) (lf 86321394720907) (lf 86321394720907)) (node (lf 65424633258023) (lf 1835084) (lf 65424633258023) (lf 65424633258023)) (node (lf 1826911) (lf 945832893937762316) (lf 1826911) (lf 1826911)) (node (lf 2105583) (lf 8117459182130410602508) (lf 2105583) (lf 2105583))) (node (node (lf 83418980840616371454885892) (lf 13825064984) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 516155) (lf 123159127375916) (lf 516155) (lf 516155)) (node (lf 7315742795) (lf 1098976173398417458) (lf 7315742795) (lf 7315742795)) (node (lf 3391773) (lf 81370840432660) (lf 3391773) (lf 3391773))) (node (node (lf 270351) (lf 98966515908636) (lf 270351) (lf 270351)) (node (lf 128656686538890) (lf 8043744292016778559552) (lf 128656686538890) (lf 128656686538890)) (node (lf 13577380161132188991568) (lf 1062972122370768988) (lf 13577380161132188991568) (lf 13577380161132188991568)) (node (lf 3440975) (lf 8707809052178392956970) (lf 3440975) (lf 3440975)))) (node (node (node (lf 13355835527) (lf 3383707) (lf 1098989367538286666) (lf 13355835527)) (node (lf 16040452263) (lf 12080218164) (lf 16040452263) (lf 16040452263)) (node (lf 16711950551) (lf 1117015867520909402) (lf 16711950551) (lf 16711950551)) (node (lf 8255135803) (lf 1062924286098735112) (lf 8255135803) (lf 8255135803))) (node (node (lf 9731956875) (lf 7600923328666862616592) (lf 9731956875) (lf 9731956875)) (node (lf 9076653869361651826838) (lf 16912449620) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 843843) (lf 1004413777510744084) (lf 843843) (lf 843843)) (node (lf 8658067521) (lf 8707809035685718540300) (lf 8658067521) (lf 8658067521))) (node (node (lf 14429905047) (lf 819754091852234776) (lf 14429905047) (lf 14429905047)) (node (lf 17248559265) (lf 7084369478396991160372) (lf 17248559265) (lf 17248559265)) (node (lf 68727060930667) (lf 1004413780866187334) (lf 68727060930667) (lf 68727060930667)) (node (lf 3162407) (lf 801731998506172454) (lf 3162407) (lf 3162407))) (node (node (lf 1269903) (lf 85767544471580) (lf 1269903) (lf 1269903)) (node (lf 1695823) (lf 9298086864632337252424) (lf 1695823) (lf 1695823)) (node (lf 16309182643) (lf 630578719991365640) (lf 16309182643) (lf 16309182643)) (node (lf 3375445) (lf 909824986633027634) (lf 3375445) (lf 3375445)))) (node (node (node (lf 109960357789828) (lf 16644333688) (lf 9003074072938827055186) (lf 109960357789828)) (node (lf 11289920815357093109778) (lf 105565599039546) (lf 11289920815357093109778) (lf 11289920815357093109778)) (node (lf 121510733439131) (lf 860278797419986952) (lf 121510733439131) (lf 121510733439131)) (node (lf 14020102025499227619436) (lf 7305658327697637818380) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 10035389081661512728588) (lf 9150512881256066826256) (lf 10035389081661512728588) (lf 10035389081661512728588)) (node (lf 136902151184565) (lf 819754091852234796) (lf 136902151184565) (lf 136902151184565)) (node (lf 860261) (lf 1004396186532397094) (lf 860261) (lf 860261)) (node (lf 3187075) (lf 7453250299084138692628) (lf 3187075) (lf 3187075))) (node (node (lf 10537361555) (lf 1116998268757737496) (lf 10537361555) (lf 10537361555)) (node (lf 98531217785703672605851654) (lf 981883680853753908) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 139104396091621) (lf 990902975072010314) (lf 139104396091621) (lf 139104396091621)) (node (lf 3424565) (lf 990883183661285414) (lf 3424565) (lf 3424565))) (node (node (lf 15100813469) (lf 7600959364060951412764) (lf 15100813469) (lf 15100813469)) (node (lf 62127843434569) (lf 1117005965339246668) (lf 62127843434569) (lf 62127843434569)) (node (lf 136905641320629) (lf 8707529810309797806088) (lf 136905641320629) (lf 136905641320629)) (node (lf 3244381) (lf 9002902921859335503928) (lf 3244381) (lf 3244381))))) (node (node (node (node (lf 1204363) (lf 3342701) (lf 8117477228414757322822) (lf 1204363)) (node (lf 1035927981531652258) (lf 9150548916650155622428) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 133605361377491) (lf 123159127425102) (lf 133605361377491) (lf 133605361377491)) (node (lf 16712130743) (lf 828737103596027912) (lf 16712130743) (lf 16712130743))) (node (node (lf 42332338626571) (lf 85771570872336) (lf 42332338626571) (lf 42332338626571)) (node (lf 12416622771) (lf 13422395464) (lf 12416622771) (lf 12416622771)) (node (lf 12839492372788973043788) (lf 666609717040283660) (lf 12839492372788973043788) (lf 12839492372788973043788)) (node (lf 9445872513900345131228) (lf 8707664920497642422284) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 12013756563) (lf 963856087935844376) (lf 12013756563) (lf 12013756563)) (node (lf 16980074677) (lf 109956800512044) (lf 16980074677) (lf 16980074677)) (node (lf 62129454243913) (lf 1004411579963850794) (lf 62129454243913) (lf 62129454243913)) (node (lf 3457297) (lf 891794095449096212) (lf 3457297) (lf 3457297))) (node (node (lf 121506572230797) (lf 15033073688) (lf 121506572230797) (lf 121506572230797)) (node (lf 1663051) (lf 1008919578711539770) (lf 1663051) (lf 1663051)) (node (lf 16040911023) (lf 134153237332048) (lf 16040911023) (lf 16040911023)) (node (lf 3260743) (lf 7748524317148222898218) (lf 3260743) (lf 3260743)))) (node (node (node (lf 1220741) (lf 3449251) (lf 945866977925791818) (lf 1220741)) (node (lf 7315234859) (lf 16912449580) (lf 7315234859) (lf 7315234859)) (node (lf 12618104422856248672278) (lf 1135026961187029076) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 136905775554745) (lf 945830694042075144) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 79174300680324) (lf 138548129792016) (lf 79174300680324) (lf 79174300680324)) (node (lf 101717107957911) (lf 13825114190) (lf 101717107957911) (lf 101717107957911)) (node (lf 1843423) (lf 76972794044428) (lf 1843423) (lf 1843423)) (node (lf 2056431) (lf 909804095912099852) (lf 2056431) (lf 2056431))) (node (node (lf 98966046916740) (lf 1835032) (lf 98966046916740) (lf 98966046916740)) (node (lf 1564859) (lf 131948912214060) (lf 1564859) (lf 1564859)) (node (lf 7181262891) (lf 1004411580903374904) (lf 7181262891) (lf 7181262891)) (node (lf 3522845) (lf 8707809040083765051412) (lf 3522845) (lf 3522845))) (node (node (lf 516123) (lf 109961632350236) (lf 516123) (lf 516123)) (node (lf 59928820162635) (lf 109956800544840) (lf 59928820162635) (lf 59928820162635)) (node (lf 1990771) (lf 129757338239080) (lf 1990771) (lf 1990771)) (node (lf 3178833) (lf 9003001993354556440618) (lf 3178833) (lf 3178833)))) (node (node (node (lf 1122313) (lf 3539327) (lf 1062964968028782672) (lf 1122313)) (node (lf 8781505959233624260750) (lf 119858847760436) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 15034138824) (lf 105015306608690) (lf 15034138824) (lf 15034138824)) (node (lf 16980598971) (lf 6272559594774731063308) (lf 16980598971) (lf 16980598971))) (node (node (lf 11745222795) (lf 900799095949033488) (lf 11745222795) (lf 11745222795)) (node (lf 31339772813337) (lf 136353804124246) (lf 31339772813337) (lf 31339772813337)) (node (lf 1925349) (lf 945837291984273428) (lf 1925349) (lf 1925349)) (node (lf 17249050873) (lf 9003001976861882023948) (lf 17249050873) (lf 17249050873))) (node (node (lf 31337759285257) (lf 1080962874132037656) (lf 31337759285257) (lf 31337759285257)) (node (lf 15369576581) (lf 7600923348458071916596) (lf 15369576581) (lf 15369576581)) (node (lf 62129722662957) (lf 1004418178912763974) (lf 62129722662957) (lf 62129722662957)) (node (lf 3309867) (lf 8707691956389057855526) (lf 3309867) (lf 3309867))) (node (node (lf 1564815) (lf 810733699934355484) (lf 1564815) (lf 1564815)) (node (lf 100949364644900102929432590) (lf 1080973869248577608) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 68727597867093) (lf 8707493781512778776584) (lf 68727597867093) (lf 68727597867093)) (node (lf 3539285) (lf 990889780731052082) (lf 3539285) (lf 3539285)))) (node (node (node (lf 1812045835) (lf 15033720908) (lf 1099008059235991656) (lf 1812045835)) (node (lf 8929061901273753084066) (lf 12482936890) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 9224371956933029675210) (lf 1004411577682149384) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 14020102025498824900700) (lf 8707610877302113878028) (lf 14020102025498824900700) (lf 14020102025498824900700))) (node (node (lf 9731956873) (lf 1116971880478834704) (lf 9731956873) (lf 9731956873)) (node (lf 136352328261814) (lf 98961684070444) (lf 136352328261814) (lf 136352328261814)) (node (lf 16443613413) (lf 1004403883113906214) (lf 16443613413) (lf 16443613413)) (node (lf 3285391) (lf 8707628896098669903892) (lf 3285391) (lf 3285391))) (node (node (lf 14698111123) (lf 963880277192015896) (lf 14698111123) (lf 14698111123)) (node (lf 127008023109831) (lf 8043744285419708792884) (lf 127008023109831) (lf 127008023109831)) (node (lf 138554573168874) (lf 122609103339594) (lf 138554573168874) (lf 138554573168874)) (node (lf 3211577) (lf 945847188192903206) (lf 3211577) (lf 3211577))) (node (node (lf 1008911880453062800) (lf 9298059818845317169180) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 44535388905489) (lf 15033073740) (lf 44535388905489) (lf 44535388905489)) (node (lf 136905641205941) (lf 747672311913824264) (lf 136905641205941) (lf 136905641205941)) (node (lf 3318163) (lf 945857082321141816) (lf 3318163) (lf 3318163)))))) (node (node (node (node (node (lf 548869) (lf 3342691) (lf 8117513249515194957880) (lf 548869)) (node (lf 160535408967724) (lf 1080949679992700956) (lf 160535408967724) (lf 160535408967724)) (node (lf 101553901283135817486237712) (lf 1080981565829988428) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 1117027414004498612) (lf 765686708812726280) (lf 1117027414004498612) (lf 1117027414004498612))) (node (node (lf 9597722763) (lf 79167790186512) (lf 9597722763) (lf 9597722763)) (node (lf 3825639475) (lf 138550948364346) (lf 3825639475) (lf 3825639475)) (node (lf 1810525) (lf 1004418174752014344) (lf 1810525) (lf 1810525)) (node (lf 16980599005) (lf 765688907835981836) (lf 16980599005) (lf 16980599005))) (node (node (lf 1204243) (lf 1080987065535823888) (lf 1204243) (lf 1204243)) (node (lf 12550824107) (lf 864791188308672556) (lf 12550824107) (lf 12550824107)) (node (lf 7986815079) (lf 105014501179430) (lf 7986815079) (lf 7986815079)) (node (lf 3211529) (lf 801722104512135188) (lf 3211529) (lf 3211529))) (node (node (lf 18143888187405) (lf 117653516156952) (lf 18143888187405) (lf 18143888187405)) (node (lf 1035945575462789254) (lf 7600923349557583544374) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 7584210991) (lf 115454224498751) (lf 7584210991) (lf 7584210991)) (node (lf 3350935) (lf 7453286339975785627690) (lf 3350935) (lf 3350935)))) (node (node (node (lf 872488965) (lf 3457393) (lf 990900775847329862) (lf 872488965)) (node (lf 32438747504683) (lf 12080021548) (lf 32438747504683) (lf 32438747504683)) (node (lf 1089990970954113170) (lf 9298122896727891165262) (lf 1089990970954113170) (lf 1089990970954113170)) (node (lf 16577650871) (lf 9002839845076273135624) (lf 16577650871) (lf 16577650871))) (node (node (lf 42334217805837) (lf 1008892088101863440) (lf 42334217805837) (lf 42334217805837)) (node (lf 134702322573461) (lf 131954818023496) (lf 134702322573461) (lf 134702322573461)) (node (lf 139103053766813) (lf 891789698409218060) (lf 139103053766813) (lf 139103053766813)) (node (lf 1007727) (lf 7748461250260765179916) (lf 1007727) (lf 1007727))) (node (node (lf 29139004497941) (lf 11677319192) (lf 29139004497941) (lf 29139004497941)) (node (lf 16980025501) (lf 5637767212) (lf 16980025501) (lf 16980025501)) (node (lf 13282196226605860044900) (lf 1062942977796333610) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3293461) (lf 7748542319452104507412) (lf 3293461) (lf 3293461))) (node (node (lf 10537312397) (lf 1135024762163740696) (lf 10537312397) (lf 10537312397)) (node (lf 99740291233317385855918146) (lf 123158187835456) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 70926084186217) (lf 122609640210514) (lf 70926084186217) (lf 70926084186217)) (node (lf 3293515) (lf 8707773023381373927466) (lf 3293515) (lf 3293515)))) (node (node (node (lf 4764917767) (lf 3375485) (lf 8117513259410799607882) (lf 4764917767)) (node (lf 11142328850567594852366) (lf 11677630510) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 16577650887) (lf 8855419057754612645974) (lf 16577650887) (lf 16577650887)) (node (lf 1153058410315284664) (lf 8117513223126915891208) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 1140973579) (lf 1116971880478507024) (lf 1140973579) (lf 1140973579)) (node (lf 100617327796375) (lf 136353267253326) (lf 100617327796375) (lf 100617327796375)) (node (lf 15101304993) (lf 860278798225293332) (lf 15101304993) (lf 15101304993)) (node (lf 2023615) (lf 945832893065330700) (lf 2023615) (lf 2023615))) (node (node (lf 5838675991) (lf 100059182366744) (lf 5838675991) (lf 5838675991)) (node (lf 1441222253865320504) (lf 1117012562409111596) (lf 1441222253865320504) (lf 1441222253865320504)) (node (lf 16040943819) (lf 1004423675531460664) (lf 16040943819) (lf 16040943819)) (node (lf 3522847) (lf 9003074038853966594068) (lf 3522847) (lf 3522847))) (node (node (lf 86441664369572614215221262) (lf 119857237147676) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 59929625501773) (lf 1117002666804346952) (lf 59929625501773) (lf 59929625501773)) (node (lf 16846332147) (lf 5460866824533992112136) (lf 16846332147) (lf 16846332147)) (node (lf 3342673) (lf 8707691962986127622194) (lf 3342673) (lf 3342673)))) (node (node (node (lf 9740205138888510980100) (lf 12080930868) (lf 129749620686928) (lf 9740205138888510980100)) (node (lf 12886327440) (lf 105565330604086) (lf 12886327440) (lf 12886327440)) (node (lf 1794139) (lf 12818645087) (lf 1794139) (lf 1794139)) (node (lf 16846119099) (lf 666609716033650700) (lf 16846119099) (lf 16846119099))) (node (node (lf 7600842263877932630150) (lf 123154966609936) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 35737953542169) (lf 16107962480) (lf 35737953542169) (lf 35737953542169)) (node (lf 1990891) (lf 122605479460884) (lf 1990891) (lf 1990891)) (node (lf 17249018081) (lf 7305658332095684329492) (lf 17249018081) (lf 17249018081))) (node (node (lf 10330428900450345582600) (lf 927841584031383576) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 1867908) (lf 123157382529076) (lf 1867908) (lf 1867908)) (node (lf 110016824881924623630630988) (lf 1062958370959122502) (lf 110016824881924623630630988) (lf 110016824881924623630630988)) (node (lf 3506479) (lf 891803992664358950) (lf 3506479) (lf 3506479))) (node (node (lf 2214830097) (lf 7896026204447548293148) (lf 2214830097) (lf 2214830097)) (node (lf 1071978770998051014) (lf 9150666034429723279432) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 112434676557187077582389332) (lf 6789068426640514777096) (lf 112434676557187077582389332) (lf 112434676557187077582389332)) (node (lf 3490135) (lf 1062947375842918450) (lf 3490135) (lf 3490135))))) (node (node (node (node (lf 9518817189505810874372) (lf 3260777) (lf 8707854095871248138296) (lf 9518817189505810874372)) (node (lf 1368103) (lf 981870486714220572) (lf 1368103) (lf 1368103)) (node (lf 63227757764691) (lf 1080983764853276748) (lf 63227757764691) (lf 63227757764691)) (node (lf 8121147495) (lf 9002776794681489833992) (lf 8121147495) (lf 8121147495))) (node (node (lf 11476787339) (lf 79169937670160) (lf 11476787339) (lf 11476787339)) (node (lf 7852171315) (lf 12885590080) (lf 7852171315) (lf 7852171315)) (node (lf 68725718605901) (lf 74773770788872) (lf 68725718605901) (lf 68725718605901)) (node (lf 141304224653533) (lf 9002776796880513089548) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 5570453523) (lf 10469212184) (lf 5570453523) (lf 5570453523)) (node (lf 16845856939) (lf 900825483422728236) (lf 16845856939) (lf 16845856939)) (node (lf 16040911047) (lf 990896932522786854) (lf 16040911047) (lf 16040911047)) (node (lf 3244301) (lf 7453313349478921994260) (lf 3244301) (lf 3244301))) (node (node (lf 10478164982626875818004) (lf 136347495530520) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 44535120453641) (lf 1116992771199696950) (lf 44535120453641) (lf 44535120453641)) (node (lf 16175194347) (lf 122610311200848) (lf 16175194347) (lf 16175194347)) (node (lf 3473729) (lf 7453313361573549899818) (lf 3473729) (lf 3473729)))) (node (node (node (lf 106501) (lf 3178869) (lf 8117513257211776352326) (lf 106501)) (node (lf 129204361715851) (lf 622636) (lf 129204361715851) (lf 129204361715851)) (node (lf 64327672045589) (lf 9150666037728258162766) (lf 64327672045589) (lf 64327672045589)) (node (lf 66528440295481) (lf 8707754990291166740488) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 81000834017453136398098442) (lf 109960827043856) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 1098979476296319124) (lf 688204) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 1135030266232520860) (lf 76971183169548) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 115457138689183988937637950) (lf 9002839847275296391180) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 46732801187861) (lf 12885426200) (lf 46732801187861) (lf 46732801187861)) (node (lf 138550948823196) (lf 136347495530540) (lf 138550948823196) (lf 138550948823196)) (node (lf 13282196226605860028488) (lf 122607492726834) (lf 13282196226605860028488) (lf 13282196226605860028488)) (node (lf 3490073) (lf 9002920916466635718676) (lf 3490073) (lf 3490073))) (node (node (lf 8117288054694580748428) (lf 138553498501144) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 129207314800843) (lf 9150512907644345892928) (lf 129207314800843) (lf 129207314800843)) (node (lf 13577312605488510992464) (lf 120953259155548) (lf 13577312605488510992464) (lf 13577312605488510992464)) (node (lf 3539277) (lf 1062942977796210730) (lf 3539277) (lf 3539277)))) (node (node (node (lf 11208302727) (lf 3506557) (lf 990902975675990090) (lf 11208302727)) (node (lf 11745452175) (lf 102266661453876) (lf 11745452175) (lf 11745452175)) (node (lf 135804116066455) (lf 9150666042126304673878) (lf 135804116066455) (lf 135804116066455)) (node (lf 8389615675) (lf 990866691792273416) (lf 8389615675) (lf 8389615675))) (node (node (lf 3154239495) (lf 810727103401459728) (lf 3154239495) (lf 3154239495)) (node (lf 7010591510958326464662) (lf 1835092) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 942181) (lf 891794096455729172) (lf 942181) (lf 942181)) (node (lf 2105473) (lf 1098955282677628940) (lf 2105473) (lf 2105473))) (node (node (lf 14429642899) (lf 5637505048) (lf 14429642899) (lf 14429642899)) (node (lf 1581217) (lf 1008911881324724270) (lf 1581217) (lf 1581217)) (node (lf 15772246187) (lf 1098983324787834936) (lf 15772246187) (lf 15772246187)) (node (lf 3260709) (lf 765703203097755686) (lf 3260709) (lf 3260709))) (node (node (lf 1564833) (lf 138548935098396) (lf 1564833) (lf 1564833)) (node (lf 100344827939109294114947084) (lf 8043708267617806041160) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16577880243) (lf 6789032397843495747592) (lf 16577880243) (lf 16577880243)) (node (lf 3277139) (lf 8117459203021131530290) (lf 3277139) (lf 3277139)))) (node (node (node (lf 110510650499205) (lf 1335372) (lf 8707854110164899299410) (lf 110510650499205)) (node (lf 16107700368) (lf 131953610063926) (lf 16107700368) (lf 16107700368)) (node (lf 104576584825608357357895706) (lf 860268901815189512) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 70926889558125) (lf 8707529812508821061644) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 44531361882121) (lf 7896134284241535614992) (lf 44531361882121) (lf 44531361882121)) (node (lf 11511308769138242387992) (lf 138554572243056) (lf 11511308769138242387992) (lf 11511308769138242387992)) (node (lf 1876069) (lf 1098959680724262932) (lf 1876069) (lf 1876069)) (node (lf 17248821441) (lf 8707610881700160389140) (lf 17248821441) (lf 17248821441))) (node (node (lf 6107144219) (lf 105558217064472) (lf 6107144219) (lf 6107144219)) (node (lf 47834057990151) (lf 7896134304032744914996) (lf 47834057990151) (lf 47834057990151)) (node (lf 110016824868412175078228012) (lf 111057050402890) (lf 110016824868412175078228012) (lf 110016824868412175078228012)) (node (lf 3227955) (lf 909818391173873702) (lf 3227955) (lf 3227955))) (node (node (lf 4362346513) (lf 1008911880116764700) (lf 4362346513) (lf 4362346513)) (node (lf 44535523156041) (lf 963883575726948428) (lf 44535523156041) (lf 44535523156041)) (node (lf 112434676543674628493180980) (lf 7748299118475156291592) (lf 112434676543674628493180980) (lf 112434676543674628493180980)) (node (lf 3490139) (lf 7748524324844804292664) (lf 3490139) (lf 3490139))))) (node (node (node (node (lf 1335429) (lf 3195245) (lf 9003074058645175894072) (lf 1335429)) (node (lf 127005875364007) (lf 8043744272225569259548) (lf 127005875364007) (lf 127005875364007)) (node (lf 102158438002440724053245970) (lf 1117024657037197388) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16712130803) (lf 9002812823478508863496) (lf 16712130803) (lf 16712130803))) (node (node (lf 13624500363) (lf 123154966183952) (lf 13624500363) (lf 13624500363)) (node (lf 64325255864341) (lf 131954281152576) (lf 64325255864341) (lf 64325255864341)) (node (lf 51132995575837) (lf 1098953083654496264) (lf 51132995575837) (lf 51132995575837)) (node (lf 16980549869) (lf 7748434228663000907788) (lf 16980549869) (lf 16980549869))) (node (node (lf 14161191059) (lf 864776894657298456) (lf 14161191059) (lf 14161191059)) (node (lf 12953542813) (lf 1116998268757737516) (lf 12953542813) (lf 12953542813)) (node (lf 15503777959) (lf 1062972118746890278) (lf 15503777959) (lf 15503777959)) (node (lf 3375377) (lf 828743702276407316) (lf 3375377) (lf 3375377))) (node (node (lf 10537361557) (lf 1080977167783411736) (lf 10537361557) (lf 10537361557)) (node (lf 13490512009) (lf 9298122883533751631926) (lf 13490512009) (lf 13490512009)) (node (lf 16040943823) (lf 129749620490303) (lf 16040943823) (lf 16040943823)) (node (lf 3162439) (lf 9002839863767970807850) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1122437) (lf 3252619) (lf 1062958370959196230) (lf 1122437)) (node (lf 1053944578863022218) (lf 1835052) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 1531287651155091476) (lf 1080981565829988436) (lf 1531287651155091476) (lf 1531287651155091476)) (node (lf 13872528070710259417144) (lf 909801898499457032) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 86321394720901) (lf 15033565200) (lf 86321394720901) (lf 86321394720901)) (node (lf 93696104730989123407855638) (lf 16107044940) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 778331) (lf 1004418175020449804) (lf 778331) (lf 778331)) (node (lf 2105567) (lf 891789699013197836) (lf 2105567) (lf 2105567))) (node (node (lf 810733704834072708) (lf 688152) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 516151) (lf 1117005965339246636) (lf 516151) (lf 516151)) (node (lf 7315742763) (lf 1098983324385181746) (lf 7315742763) (lf 7315742763)) (node (lf 3440925) (lf 1062930883168305172) (lf 3440925) (lf 3440925))) (node (node (lf 778273) (lf 100066027552796) (lf 778273) (lf 778273)) (node (lf 128657491845258) (lf 9298122889031309770816) (lf 128657491845258) (lf 128657491845258)) (node (lf 16175194349) (lf 1098999263142862940) (lf 16175194349) (lf 16175194349)) (node (lf 3457359) (lf 9002956957358282653738) (lf 3457359) (lf 3457359)))) (node (node (node (lf 11208417415) (lf 3408255) (lf 9003074068540780544074) (lf 11208417415)) (node (lf 96218744414351) (lf 113261777895476) (lf 96218744414351) (lf 96218744414351)) (node (lf 16711868617) (lf 1135030266030424154) (lf 16711868617) (lf 16711868617)) (node (lf 16980599027) (lf 1098953083654569992) (lf 16980599027) (lf 16980599027))) (node (node (lf 9731956871) (lf 864770298930003984) (lf 9731956871) (lf 9731956871)) (node (lf 9076653868811560468630) (lf 119861129461846) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 942187) (lf 105013293219860) (lf 942187) (lf 942187)) (node (lf 8658034801) (lf 9002956940865608237068) (lf 8658034801) (lf 8658034801))) (node (node (lf 963870385950048390) (lf 864790088797028376) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 581699) (lf 9150404814656219037748) (lf 581699) (lf 581699)) (node (lf 62129722712141) (lf 108858027147334) (lf 62129722712141) (lf 62129722712141)) (node (lf 3211559) (lf 9002812839971183280166) (lf 3211559) (lf 3211559))) (node (node (lf 1564827) (lf 1008901984511967260) (lf 1564827) (lf 1564827)) (node (lf 44535523139655) (lf 963880277192114248) (lf 44535523139655) (lf 44535523139655)) (node (lf 2007157) (lf 7748263089678137262088) (lf 2007157) (lf 2007157)) (node (lf 3391829) (lf 909824988243640370) (lf 3391829) (lf 3391829)))) (node (node (node (lf 109960827576454) (lf 963875884313002048) (lf 1062970465587101788) (lf 109960827576454)) (node (lf 102816619602099) (lf 109963645616186) (lf 102816619602099) (lf 102816619602099)) (node (lf 138003542139083) (lf 1004393985495842824) (lf 138003542139083) (lf 138003542139083)) (node (lf 14020102025499227619420) (lf 747674509326467084) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 10035389081661512728584) (lf 963849490866536464) (lf 10035389081661512728584) (lf 10035389081661512728584)) (node (lf 105565532897460) (lf 900818886352863276) (lf 105565532897460) (lf 105565532897460)) (node (lf 7852630117) (lf 860285396503117862) (lf 7852630117) (lf 7852630117)) (node (lf 3195139) (lf 765693305882492948) (lf 3195139) (lf 3195139))) (node (node (lf 10537361547) (lf 109956263641112) (lf 10537361547) (lf 10537361547)) (node (lf 98531217821732469624815622) (lf 123157382594612) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1135039063399416036) (lf 1004423676739420234) (lf 1135039063399416036) (lf 1135039063399416036)) (node (lf 3359031) (lf 91266445082662) (lf 3359031) (lf 3359031))) (node (node (lf 12953329809) (lf 900805693018800156) (lf 12953329809) (lf 12953329809)) (node (lf 44535523123217) (lf 1135020364117164108) (lf 44535523123217) (lf 44535523123217)) (node (lf 139104664576181) (lf 9002677715489687502856) (lf 139104664576181) (lf 139104664576181)) (node (lf 3277149) (lf 909828285167910968) (lf 3277149) (lf 3277149))))) (node (node (node (node (lf 1335435) (lf 3285391) (lf 909835983359918150) (lf 1335435)) (node (lf 1035923583015338118) (lf 9298122869240100470812) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 133055538446547) (lf 1080977167783460942) (lf 133055538446547) (lf 133055538446547)) (node (lf 16577880279) (lf 7748461248061741924360) (lf 16577880279) (lf 16577880279))) (node (node (lf 42333143932939) (lf 6641530507245635469328) (lf 42333143932939) (lf 42333143932939)) (node (lf 101716973740181) (lf 113263120072776) (lf 101716973740181) (lf 101716973740181)) (node (lf 12839352759550854397980) (lf 1004384090159480844) (lf 12839352759550854397980) (lf 12839352759550854397980)) (node (lf 1056891) (lf 9002812825677532119052) (lf 1056891) (lf 1056891))) (node (node (lf 14161240211) (lf 123155771523096) (lf 14161240211) (lf 14161240211)) (node (lf 16980074653) (lf 963880277192015916) (lf 16980074653) (lf 16980074653)) (node (lf 66528037642341) (lf 909832139498405930) (lf 66528037642341) (lf 66528037642341)) (node (lf 3490065) (lf 891794097059708948) (lf 3490065) (lf 3490065))) (node (node (lf 14832345243) (lf 981902372551442456) (lf 14832345243) (lf 14832345243)) (node (lf 50033081294923) (lf 123157785247802) (lf 50033081294923) (lf 50033081294923)) (node (lf 16040714415) (lf 134148203995216) (lf 16040714415) (lf 16040714415)) (node (lf 3293511) (lf 891806191687614506) (lf 3293511) (lf 3293511)))) (node (node (node (lf 1105927) (lf 3506553) (lf 990902974870585418) (lf 1105927)) (node (lf 59926403964941) (lf 98967723868206) (lf 59926403964941) (lf 59926403964941)) (node (lf 12618104422856248573974) (lf 131956428636244) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 16712130745) (lf 990866690986868744) (lf 16712130745) (lf 16712130745))) (node (node (lf 85771571798154) (lf 864770297587662864) (lf 85771571798154) (lf 85771571798154)) (node (lf 135802102669491) (lf 117661569302606) (lf 135802102669491) (lf 135802102669491)) (node (lf 1827035) (lf 122604942589964) (lf 1827035) (lf 1827035)) (node (lf 2056415) (lf 7748542315054057996300) (lf 2056415) (lf 2056415))) (node (node (lf 810733704834072708) (lf 16107044888) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 1564855) (lf 138546787287084) (lf 1564855) (lf 1564855)) (node (lf 16040960235) (lf 1004413779926663224) (lf 16040960235) (lf 16040960235)) (node (lf 3359007) (lf 990873288862040084) (lf 3359007) (lf 3359007))) (node (node (lf 778267) (lf 10469605404) (lf 778267) (lf 778267)) (node (lf 44535388921869) (lf 963880277192048712) (lf 44535388921869) (lf 44535388921869)) (node (lf 7852679251) (lf 134148204068959) (lf 7852679251) (lf 7852679251)) (node (lf 3211601) (lf 1062942977796407338) (lf 3211601) (lf 3211601)))) (node (node (node (lf 13745036271623) (lf 123156242235408) (lf 1098993765584617552) (lf 13745036271623)) (node (lf 12953444497) (lf 15033860148) (lf 12953444497) (lf 12953444497)) (node (lf 16644833494) (lf 105015709261880) (lf 16644833494) (lf 16644833494)) (node (lf 16846315739) (lf 6567707499954620760076) (lf 16846315739) (lf 16846315739))) (node (node (lf 13892706443) (lf 8043681215233716191248) (lf 13892706443) (lf 13892706443)) (node (lf 66524279136309) (lf 138552827412566) (lf 66524279136309) (lf 66524279136309)) (node (lf 1990885) (lf 1004418175557320724) (lf 1990885) (lf 1990885)) (node (lf 17249050865) (lf 1062926485121990668) (lf 17249050865) (lf 17249050865))) (node (node (lf 10330320810210796666888) (lf 1116991671687872536) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 1867976) (lf 1008911881727377460) (lf 1867976) (lf 1867976)) (node (lf 68727060930637) (lf 990900776048754758) (lf 68727060930637) (lf 68727060930637)) (node (lf 3326251) (lf 9002839861568947552294) (lf 3326251) (lf 3326251))) (node (node (lf 1826959) (lf 810733700471226396) (lf 1826959) (lf 1826959)) (node (lf 131405532717255) (lf 1135017065582329928) (lf 131405532717255) (lf 131405532717255)) (node (lf 68727597867061) (lf 9002641686692668473352) (lf 68727597867061) (lf 68727597867061)) (node (lf 3359063) (lf 97863514849330) (lf 3359063) (lf 3359063)))) (node (node (node (lf 2885787659) (lf 15033720916) (lf 2885787659) (lf 2885787659)) (node (lf 8929043885775664726162) (lf 119859250413626) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 8191345281055680184474) (lf 1004413776705437704) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 139105067245805) (lf 9002758782482003574796) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 9731940489) (lf 1134986279256752144) (lf 9731940489) (lf 9731940489)) (node (lf 136352328261812) (lf 981883680853491756) (lf 136352328261812) (lf 136352328261812)) (node (lf 1941733) (lf 891817740720455718) (lf 1941733) (lf 1941733)) (node (lf 3293443) (lf 9002776801278559600660) (lf 3293443) (lf 3293443))) (node (node (lf 14698111115) (lf 1117002666804314136) (lf 14698111115) (lf 14698111115)) (node (lf 118211393151111) (lf 1008926175378751540) (lf 118211393151111) (lf 118211393151111)) (node (lf 138554371817700) (lf 1062960569982378058) (lf 138554371817700) (lf 138554371817700)) (node (lf 3359035) (lf 8707809049979369701414) (lf 3359035) (lf 3359035))) (node (node (lf 1368227) (lf 927827290380402716) (lf 1368227) (lf 1368227)) (node (lf 62127843418129) (lf 131948912214092) (lf 62127843418129) (lf 62127843418129)) (node (lf 139104664461493) (lf 8707610875103090622472) (lf 139104664461493) (lf 139104664461493)) (node (lf 3514795) (lf 990893079265935416) (lf 3514795) (lf 3514795)))))))
set_option maxRecDepth 524288 in
private def p30612 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1bca3e4c8430f911abe42e86ae90a7215c357480790b61aba402c8590d5d200e42986ae89b3201426c4801900613623a3c80109b11d1640384d8838f1d140e347438e86071a39fc747038d1c0e39f81c6801f1c0c00746ff8dfe003a37dc6fb001d1bde37b800e8de71bcc007517b807a0d9a181c33506050c1619a830488db12dc236443d897210f221dc4b9087510fe25c843e87bb12ec1ee508b87f6422a1d5c35907550e9e1ac83a688330d6c20c5171840245ea8a8c4bf22e1050625f8140a28707fc8a842198a7a450a070c0e10431447e2ea911ea1b313e486c50ff86ae43fa863c03b218d25d6253897484bb0d0412e4231840208c211ac201046908ce100823288fb12fc23e43e989860fa21f3c4c307cd0fb626183ec85a30cfc16842d5867e0b5216bc33f05ad0c4e19e8312844307fc110421d83fe0872111c1ff044508de1008236a123023c848427b840609ea13fc20304fd086e0ff821a88a3130422842cf867e0b3a169c33f05a50a0e101828284fb080c13e428184060a0211cc2010471121625f8484890312fc240447f897e11fa241c4bf0905132625e84c896ab08045aa510584064412865c33f219545fe01e9096a2fb06ac09d472d907a1cb210fc517043d1d063a081c68fcf1ffc3f34779907a1de28bdc24f011e08d28bcc727106545de28a8646a2eb13fc1b351738ae615d4276517182fe05028b7c05b0a2e0e228b6c0e101ba008a8b5ca8912620b84534516983d205b40c7516782da12e48b2840d0fd61fb442a884b0e661f840c781b308791cf63ca873ca2cb05cc32a840d08d9458e01b836488b7130425e845aa2c316442c784ec907720f441d515fa2be24bc171892aa2bf0bb41728a66a2bb013c01a8070a2b7093411951598baa45628abd1571281456609084228ebf1e1c3af515795320b845385155822e10928a9c4c1097a117a8a8c04f0441453e25f84c1083d453628a85110d992d1e5a1840d168d452e08b8422a2931424021852b228f01a48a2c8110e131ff43844b61806a01d25abc2d502a201d25aac54f012e08da4afc59d0b3213b24abc07f045525564b0895512ae2d541768b5692af0b841728b6092ab25844af895505c6255a8a1c085045545060858031053210b4861913fa17e04ca393c7fd0e4d44f634c8604a27744ec217842b1c9944ee723842d1ca525ae28b896a84331b0435e821904b90fae25e80db07d544e637784c8a26f161c19c80c9048d44d62c385610b6144ce36a8348a26301fc86f512f89f214dc03f90d9045244b63ad8748a257196436e86cca253130c2608388a24f097404880e50769449604282288ed7210c3b55123a24615842b18c14a2472cb42af8b4aa243036c082511f8242109a15bc337056d087e0ff805b04aa087a88ec08d0765446e0bd817707654466260814f004605d40f0476390aa1d8a88bc1cf03ba041239ac84b0e69196632c86578cae13b288ac5470b4102fe05f80c38026030a889c1ff043d444604683b492d707fc4b5510f8a960ed41d8801f0cbe13b2886c1bb01e9442e0b7846ea157130c07290aaa21302341db4665867a19942c786cca20f12fc19e86670d9944162ea812104fd440e2e284ed0c32181a880c4f5041543fe286804906ed43f610490fb80ce43e63a58707908a1c1a87bc0ff00e143d608a90eea1e7060c23390f18cd612c2877c039034e04da876c1ad018143ae07480bca1cb0e4c1e590e4a1d3082426690e790321d323efc7df10aa1ca2872c0ef21c716a420350e18ce20f342b750df804e0f2c07780aca1bb19c421785eea1b70e5c1b050d9805e090410650d78a6a15aa86ac537047e15aa869c30d03c1206641b8818a1a3091407485a304d5433e40a856aa19b1d4410450cb8c4e055416950c988e210923d1c7a310861d22863c4df06cd4316216810b0269430e27d82990419430609a90bf8e9e1c9640f87248e1b1e8c421870ca17b00ec1b150bb83120f3405950b98e5e1ffc41f4571866e051430982b90c6e15b63bb88551071050632d84808277050400a813a80f3022c05c407780f2004403b4007877a001a266c571099a15b285bd0ad026d42d62a78097076942ce2688528800b001485450b18116093411a50af826e00748568101017142b6089811103c142862958755a1421d52855c59f07d5423e02c80228ebb080c153908e800f001c001875ca153170413950a789860faa3cfc7fd0f3d1e5e42187a28deb1bd43cb50a58a16084a851c7972143210c404475b90861d6a84fc7990f491f3e1a682fe8dfb1bf43e7509d800e0004405c50906e91be637c880a8f331be43cc475d8a6a0ea23abc757108a1db2380c7010eb9426e2b787a31086205284cc8450ead425e28083668f4f045409f47018e021e9a84ac34d0651424e42187548e3b142c2954581822e04fa0a9c8290e39053e0a78153004515f62c084dd0af92e2e0a8814d004525d632d817b090125ae02d8220838b07140dd864f060a19e43bf8855108d0d2e199834a8c17028407846058c16137c302496192d625d417582df12c125d64b58b8b05ba25d24b5c2e905b60b9c4b5509183fe095c118508f822a172c13f508d82ee05ec1db508b87ea2fc2844c3fd07de23ca843c3fb07e22f42842c05300ae0782841c03b06cd420601c813ea0ff00ac018802f1b8d) (ReplayFast.packedGroup 6 0x14dc9308cf28ad320642b4526b88e212c258bc33d06824962585cb1705c22c2a934c33d0682477a933c13322f217b2932c5cb04f9498e03f80b0a4c30cf41a085310a6a08e404b8d02a4bf190c17c50818352420292ec38b00da03bc683525b867a0cec1955259811608c292bc133217e440292ac62b05f1494e2688526a4a30e442848043066d493e0188133249b42fc105524b8882452a924c5c3021e105a923c11702792d362808af58736458a3ddcb4d19ee1eec57a523f841a48f62f68b53903e1d3a5a6c33f067648f457ac33f068248fc5a6833d16a62bd41138cf3046608c42a2808b248b34541208ca0a47f0cfc19d82f7247d490e2e085eca47f48fc19d8cfb248324a41708a50a47f1eec67b833f067648f614382f719f51eee19e833f04fa1eec2e58cc7053234628dec1ef2379173e2e985cea477193c33c52399e220a6480252378146079c0c852358a0242f2919c6eb230547a606991e8a46301a4917d0f90415423e0f0811b211d48b60c08667090148ae06a80d7004546368c68348a453027c0b58190860705b43278302907b07ec41e5227844e0c12912c1470c2210f2911c7530e890ae617281450c260ae2910c52315e1487e0aa845097cf184431a4b09828a051c584411b823e046c0f047d5921e029c492473183da1b541738348886b10d43ea87dd0fd61cc423681b902bd2f4e36a864d091e47620bcc33d02f20782471c8e3243e2f9c1fc8bd2a43f0fdc2008c2e91c7242c47a83f511c548762cf80e507d946c611391b0a43706848565219807a04f28c5d18b048544362a282349043200c410471f83ce1c7c39d910c8e871d0c07a51cfa39e05f413d52178082085290ac06302c9473e88291cf04f9484e2a68236a423193433c51b7a36e06528e7c5d309011eee08a827a838b089c0e247b5a39e1ed239fc73f0f75483e42881908f0b1cec3c251b382da193c8d98190a41b214433b520b83ea4782904c03b22e9481e01b8360a40b1cb43c68348a407144c1c35201806a04f28ffc4dd09ce181a8fec585019645268a483da831b04a40c651fb8f0e11ba8fcc34b032247de39d8790a3031b848c051f5873a42aa88cc0b7223105d60ba817700451c8639087aea3e717248a551f183c20b1c12e474382a61d0a3d9c7ed0f65208641085b0a3df140430351ed8e2a20723d8c7b107b547ae30f86cca3d316341ed45cf8b9e1b32123c58d048d479e29591e58df21d2a8f1c5c10e8d45268a480f4860b05b43278304a3c31bac26451df8a8a08ca8eec50106c9476e36a91d9869619e48ebc8310f1547560f780a52379474e1138304a3a320148e7c7e3087d473603180f6a39700ec1b051bb8db646ea38dc72d0e3547260dd91bca38f19541cf846ea38b0d248b38164a3872e2c16a51c18cce12128dfc15301e946f61a5918d01e946ee8cb91b9905a16c28dbc7370e5a05828dac7350e8146ce33c88518e7a2142743c2411d0d46c60b98655060944ce0c8913301e946be0279112a21b44340c851ad89fe0d7a8d5c14702c946a636a834aa34f05ec24151a58b0a0f6a8d1c517070d46860ea8104a33f1934237519d8f0e213a8cdc24121b2456e873856e90b3193c42c8587044e20843b1877f22b6091a0e2c64f0cf207144238763048d46660c08667090516d6094818e8b5f16d435185aea24b449433c519783d2465636d834aa327129426451918cf21a9c2d8518f8b2a16ea8c6c71f0f2146062549180a3171d843c7518982da06428c3c08d0181461632d8482905b1e4c416518383f213228c0c1f50991459e3978790a2cb06b4264515b83760c128abc40d08d945263d88716a2730d3419851358b1a0922899c1530e7144c6326846ca25f20c433c475f8ebe1d12025c04b009a0782892c4870991442e07a85b10e4220b287ec59307d943862c985baa1bb05ac37950c38242175414050bb906219f2857c039215d42c6246916696af0cfc5ab485d8722452242dc02b21f92166369913490af00b485d457185ca15c242ac4f721b9212e27b90e08c17079c3054849896e4592422c1ff22b5210e8af9156907b12f489c4837866644ca414c241225d202e29e91248fff08fc89847fd896e442a3f7c35710151e5601890c2875b080485842478672091a1bbc35907590dc61ab8370866f0d5c1bb42b9866e0ae2124c33904910ea61ac83a884970ce4125434986660d221a3c333068d0d161998344882f0d6c20b437386ae0dca1bac35706e9104e1ad841288370d6c20d441586b61052237c4b708dd0f6e25d83da8e7f1e5439f47938f2a1e4a3b4c7950ed11cc63ca87308e431e5439041c78ffe071a3edc7ff0fb51cee3ff873a8f5b1ffc3d647b98ffe1ee23c3c7ff0fdd1c7e3ff871e8e5f1ffc397400f8f0e003a3a9c7870ea51c563c387148e171e1c38547738f0e1dca37fc7fd0dfd1fe63fe87f88f8b1ff43e247138ffa1c4a3e8c7fd0fa1209e41488268f6f20a43db476590521d923b0c8290ec11f6641e87d88eeb20f43ba47e3907a1f8a418c84b10911fb642587ec8faf212c3eb47ab90961eaa3c0c84b0f01200e42a88028e07215438147eb90aa1faa3d8c8550f611dfe42a877e8eef21543bb481f903e20c23fbc81f0fed1fd641b87f48f8320dc3e0470f906e1c3a3dfc8450f7d1df6422877c8e8f210c3a346f39086)) (q (ReplayFast.packedGroup 6 0x427e2848391213d255e29b823f12ad4bfe14e827ea5fb142c90b4d038fa61d4c880406180c2340c6ef52f98a120e44295512d872616a42944d0395420e4c76740618216137c27784db004a00541ad8d031cb231d480b912d1fd60184142827f05020ac415d83071f0a3f0c285804100fe085484c86f680c33964030820aa25b042c01280110b860a3410587490ea21d2c37a87c90e121be420b8439070e40ec95b906a9a0709045194ca184820a141468e1705020c04183912d1c1d1f461e5839317790e8e1e283a8813f0e443f740618ea21c9c099809f00c22a8204fc09f155d003e26f84dd09de136c012801500220d6c97e810b001e41f47708e570482105486c87d1074510560128015050a0a3414992f91fd2405415d82811f060c1c0208fc1194208221d1c10b004a004c00890d90ea21c9c099815d202a0e8c21c8417082a170c2338fe9076e0a7482a83c516c90e8e1c3903925fe41a2007c4dd09de136c012801300220e8c72a8edf0532340c2df810b004a004c0088417083210e42338387076e40dc82980430102003a1d1c5bf0216137427784db2612376c14c930b001e4c3420b84190872119c1c383b71d6e3b0c1d18bbd071e3b2a986c2991a054c2e08580431d6e0e1c21c84171a07340c3e9400f853216fc085835b0de6003c41787d326094c262df810b04820a643ca93078e921d3c3e4881f260b105c2f6930388724c063158460a5fb3d0c7a28df31cda3bec97e8439070e3c7c79a92ff87960e3c5de4efb84820a141478f0705020c041838efb225b14dc104912d12ad4bf612085bf21b21d243a887c90e26105c00692fba1be3cd289fd13f21b14be6142828d04fe3fa290fc627243d426e0408535078a426c1d452f7803a030297ad2ed04154bce84c874aa5e311c48aa52ef89f61704105827325db1dac3a452eb8c864ba61558604a5cf0aac321913ca5cb07a48fc524da49a04d2971c10f0b861062683cd07100d4b8627e8608a5bf150c2bf52dd8cd615ba96dc79310814b6636c92d78c6a21043c98348a5ab1b641a452d3822e04e2968c69925994b3e26e84e70c014b361568604a59711041c352c9802a007405e52c7803202f2962c015003a02ea961c69b0afd4b06020815d00c94afe26f84e70afd4af61208208a57711a41d552b98e921d443a586f50e121be495bc3930a12010c294806707f20dd295ad0e70ad5427e021909ea5670e4494a52af8a1216a495752b18726437c077800900cd4abe1c68528a55b019c8a28528a5570f5c1d4509f87ae0dd2003c3d7000e427c84e52a98a1214a2953c5c908454a9614a820a960f0b941768b06a547138c2bf4b1784662c5c11852a18e124a523dbc7b70fc94a7e08786f2a53b13f430084e70aed4a6e26d84e30af54a660a38be7217342e40b0529789fa1a543005241a482293294ac04300d14a4e018815d2461180e2738602994301fc650529180224a3e00d813ca51b4794293528b8aae1d1a944c04302ba01a2943c07f01594a163a292838ea608228a4c5090722010c3a487510e961bd438486f90fde01a4033852903d6032c2d29148a5030cf41a08cc78a9e025c11c46c18d820cfc1a08cc709b6087293fc7d1082d49f6015828f220149ee1de856aa4f34794294527780220d8a930c53d0751345668a8b8ea4af00541b34d198e92082a68ac2e105ca2ea2663ccc70d811bf637e879c9a2713d48f391009a1f43e41044d078976034c0e3488b91160b8c446409f8e921d443798727013e04d23e8c7d10ea1331e19f834106ce004410d4ca18dfe1d425e8d08917a20fcc4704c7580620a4c0ae9256962f138c00c82228f77150c88446c198ea331c58b8d0f007a341c36083c722ea3452360cc75198e00f41b38c75198e45fc6838b170d821b2c35c84ff1a2616ec68a869d0b52306458b8d0f18ea331c3dd86711941340e3a9820a99430ab468c4b179a0e31d466386cb03ba00f48bd917509ba0d8468a8b1707960ef46508d0322220e541f64b179a0e31d4663803d22ea345468985a924c245ec2778b170f760a1493ac56b103a1d4c1034d0b8e921d443a687970e2620641d480ad07f215aa67fc62b08c933ee0408cf78ea21c4c0584cf38a120dc263acd0719ee33ec68c8c7509fe345493084dd085e343c58b8cf31a261d3440c842d1a1613ec2d4856b07960ef46508d0308e2442263accf719f634642178d0f19e61d44384803121062bd46508c7506be0e2c1ca8cff1a0e49be021925d81de019a67dd26f00621eec1428cfb24ba343c28092770ea21c9c09881892106328292ec50119e61d443848cfb006249cc57a8ca118ea49741af4cfb8f760aac67d5271810202c267dccfb02ba2d3463a4cf3962e00c43dd828524f2083258bc33d06762c5c679823d04763454650869b035a0cb267bc0310f760a1493a8d1909f6082c93a8d1919ee13ec93780310f760a143a8874f0e4e207c9385275a4de00c43dd8285169a31d493b87510e4e04cc0ae9274a4ef00c493b927989ea344a93bc7bb050a082a93ac2ab19f549c609a85ef0cd649c2939c501210549a63bd872f02c149163a785e9903e17a258bcb1724d24912938c183067a0cec196526d8b92180267bc5c124da33da937c10b0212342c67b833d067e04842ea8282a4db0cf419f85bd0b7e0a0c0908d0aa4c3) (ReplayFast.packedGroup 6 0x3c04f842d021a105472c8ddf1942090486c874d1032367426b8e45079616a42b54d9da1b21d2c37c874d10321d243e48241021639140308e3b076e119c20d8439070e4abc71844158022004c00a8025013e10b408684151dc610b427784dd1b3a08243a586f909b63b14269912d1d9d3b166ce82090e921bd43a887090e961be47778ebb070e10e43a688190f92042c20d8467076e3b140308ece9ddf4adc7674d9d821608f4747823706020c1c7778e9e882b00440098015004a027c216810d09ba13bc20a8efb04121d44384871320d60e4c077806d00ce00246ce4efb82160094009823b1f8608dc18083071fd63bbe2e1828d25ea09d26cec12900be02a220ac01100260054012809f085a043427784db048208243a4874b0dea1be420a8d9d0a120e4402192f926060cda6cec025048208243a688190ea21f143a48797002236748119045070a0f2c1c980ef0b520f542034d9d80c20e8c81683d507091d7e1e580ef0165105601284ef048208243a688190ea21f1438987090e4e1d243e486f5085a10ac26e84db002600441db83b507aa4c2420a80ef1df612fc2338241021641946ce902d08f20e1c1f084390892106c0f084d7098e1d7c09882931ddd1d7e0c180a325ba12ca20ac4dd00260ed41ea83b7097e042c216842b09b6009400884150ebe3bec0988065030601043609065205a11e423b838707c20f7c224844703c21b34263869309653bee26d815d1ddf12fc8328d9d205a401423c8477070e0f841ef8449088e078436684c71ddd1d7e096812f00ca0024054441587960e4c871410d8216137c26e84ef09b60d6c83e8ee11cae090420a810c83fb02041e280ac821b004486c87490f92424c085802500260d6c0868f8300821bcc03f80811f8241541db846703fa091410984d30a1a106c81c8439070d07f60098234821b00448898245049a20a47e0409f89be1374277809f1e863d146f98e6d1df6090486c87490ea21c2438981fd1e560edc2338e6d0f9216fc26d875f1e6901f61ad810d00fa1bca3e8c46506aa1b94366475f81de437c004800d00ce106c1c78439070e3c7a0fec08125f5027e1ad809f1bea37dc6e382410b7e1d7c86c874d0e96206437c81fd0b5237b20fec4ef03fa0e861e58dec83fb13342b585dd24a5027e26f84dd09de136c04f83a10fa207f47978241076a08241ea87510f8a439479c41fd89ba13bc26d81fc9ddf191423241fd848208243a887090e2607f49588f249bc312ac0bd84b299af12ac259817b090907f612082090ea21c4c3a487c90dea16fc1db83b508ce0f5498481fd0012002c86f841b08720e1c78e41fd848208243a486f507aa4c2423387510e121f242df81fd083610e41c38f1d072649720fec24104121d2437a83d526121d443898429001a437c0fe8f1c86ab119430d845c83fb090410487510e26437c25f838707c20f7c66b8f3308f211dc224844703c21b342638de101d20d540fe81a5096507f626384a703f93786054818309661b7423247d19e8e3cb42df87d1076e0ed43a4875108ce0f5437a87c90e124c24790838708723cdc20d839301de002c03343a186b602041d08f470b7e1f443a4876b1bc2134429e8efd22923c24147810f04ea1bcc18080410472093477751499e8e1f443a586f90e92424c8a492fd05620c1c14151499e8e4524987852aa2933bbc3198f1905764bfa6f0c7d10e921e5c2df808106b61d1c2848f21070a0f5498983a88fa31f4493e8f089937093411a43a1878a14d4040824104121d243a8874d0f2e1c4c40c83ab21be02c42b784670916060c33584b11e65027e26e84ef09b60d6c7378e710b7e0e8421487490ea21d343a58e6b0dea1c2440c86f9013e398c28492b70e8e14d48a4409fa12649fc64f8c9b070a0e1c224809f1cca0edc23c83e103c2399c26383930b5233fc297409f9cce018629a85a924f5003e26e84ef09b6009400a801300220d6c00780611bc2027c7378e710b7e0e843a486f50f2e1f249838e650a6a1d1c2848e63070a0e1c1ea8439082e00341d483bd1ccd4c1e1db83b508ce0f54209930908720e1c731527f847a397411a8245049a396c72fc50b0082084a1d0c4df09de49f410491011cbe08f4142851d1cb9027e26f84dd09de136c1ad809f1e8e16fc93f8f210722010c5de83a10e0a1d2403380a504110e8628486f50e8e4c241d083d5076a3cb293fc5bf070e10e493f8f090fa24c443a48f2d0f924c1c1db527f8b7e043c93f927ca6234c44989c3bf1e6d4c465de930f87263cda3e8c209220208ec1428efd0a3b0c1c140409f89ba13bc26d87d11e720904104874d10321d241ad85bf013e4c3c29a83c50e8e15ac28e8bbca61f1f44792409f8b7e090410487490f921bd43e883b7076a119c1ea84190826002c21c8387013e3c72986c28f1e09155e2ab85288747020429a83a2a60f119c2094de189be1374277835b1bea37dc6e382410b7e1d7c86c87490ea21d3c3ad87c90e26207c2f785ed0cd619c43198df11bce37846f292e308ce0edc2588deb030602041e280b09bc30a741408301060e255c6f1475f89be13bc142828f052a37946f3827f05020aec18083071bc2378c28585370ebe255a030c025260e0182985c66b030612c2681c2991a054c1e2df810b09de0a64983820aa61314241c8804306e9))) (q (q (ReplayFast.packedGroup 6 0x49fc6d892a31b821afc35b84bd241236f434e867118854ac695884bd09820e6c22e52b1992232fc95181df03a2365408280ef097a23e2951cdc1098212fc9518ce7085a369c8a792ab8842137c92b52a39b82077c25e84c103a243c46d384291b62117493f8395073632fc6ca81051aca324407788f107ae03446be48f1898212fc26188ef081a23c2692cd2f1a494a1602286f2a4ff12f425f81ad09593c7e26084c31e3d49ee26d92a2a3b303bc1eb88f0a393026c0e881d9097e048c0c481af08d210ac507517989fe45ea8a4c015084134be25f84c3012e153c1dc49a98d3212ba4d0c66b095d26264c4866b135212f425f84aa931345244d489a1097a130425f84ad095645e44c48985081a369c8a7915921e217246978ce71b820a441938958a2f312f425f84ad1b7a03446be83c5035a32fa068c4bf09860ecc1d8801309ba0d9a066c0cd01a21bca8a4c9a90d3612f44d749a9a29236c425e84bf23b226a2195c3070655452625e89af1b624524673917923920a34697925d1b4e10ac49b525d898212fc88f5149a2f204ec92e8d2f034e32fc8bc84bd23920a3c6e08697229236f292ed17924a7045490c51a1822a04f28bcd1a11b62494c142866b053a1a5c1548d2f1b82339c08485c1085e13ec018813322f217ba929c6bf0d6e47e6155869ca34336c48fc91a1064e12f425f891f135212344ce51a1a34237046a584bd052a256a8fccdb1097a47e425e84bf135146866d884bd097e46848e4925324ba247c4d48493135d497625e84c10bf6117a929d1a1239236c425e84bf064e26a425e91f9935e4766245899ca39312f44ad51a19a9612f414291a105260a1c6738d2f034e172c08a8cbf05020c1c692823b12a1468e2e58608a3430a146a582930276339a8a4c24112a1091e0698246a27f0f0c0c48a029e3f0e6478f49a1897a13044d0512f9a1e01b2407c81f101d43c626084bf21e143ce2e4914ea1e3045c21050e98d3606ac25750e58532082a871c62b22a5328e654916f1945433625f84c32183150c1d85023897a12fc34d84aa9e3f01441c14e2d89360ffc05181e70da647248fc4de58c22051c36c82ed06921e3439687e31076059421f83910c6d342e36a864d23b1340e02d91a2991307248d04c6f860208da636c04904252cfe04083c3257521561208794906708ec7064725851e0a646f24723810214d4685466d8a8a1c92307c7132199162e1838b5488d7430486c41878ce243a20a4c09f006e00f41af81491bee061c1ca8de887b31b0c2dd4187806e00f40c380251bda37cc6fa836d848210520c3c037007a027c1af8187085237c41b683d91bc50db601e8037072a37a46f985090b7e13ec012835b04764a1401b803d085237c404f85312585061e01b803d004a005400881871bc608ec1b68b27007a00dc04f857f1bda1a6c1e48df086db01fc11d853109c6139c2a085430a7e37ac3918df10d360db42358b3e86db37ac2df84fb0816119c242818106da1d24106828510650db61ad87970f921d1c1bb841307aa0db421c83891bd111ae6f885530b7e13ec6368c7106b62ce4235866d041a1d243a7875b0e8e207c11485ed0b161b44307912f10a519b634d8c7318de0a1414782951bca379c13f82bf0afa19b4366483385020a3c6f247238816121c3914187806e00f404f8013081615140c38deb076e15141ec922d046d1c961838236830f00dc01e809f073a102c792868507b211f40c38df087b31a6c792414987b2052442a472388fa061e23483c317f5052621685bf0216027c01b8025053213ec6818149218a1c8c39287270f921d3c41984190f2a17bc11d866b0afe15142a18e0908d238120a4cd0309f60a6421685bf0aa6042c04f835f006e0094009835b030e06140c48c8b19123c7c7928e09047601fc3ca87490e9e1f24379881f082e10640a485ef0bda19343688679109e0e540e380451c593c962a2857e9e3f062427d82990cd617bc41a87530f2a08ec0538e0916ca3bee2a2831d046d340e0128d029ddf15142bd4d039a060a6427d820a9d8b09348864d0389f60a6421685bf0216340a42ac3d9013e0d7c01b80250816395c42a913b072a38c47228ec51b3a1d243cb92c30a6215142a18e0f1c7601fc1df92aa9d8b08ec96185451c1d215601b83d9013e004c42a4e538e9208226cec4f50411215672288551c8a15142a18e0f1c7608ec1df8b2690ab215459383c92586394a42ac23b258615fc7078e53046e06241e4831f14011ca62a183b487b300dc012801307b23672336c6930dd612aa1ecc42d0b7e042c14c84fb07b2395486c87490ea21d3c3e48727103e106486288550bde119c0c190f11c9d0f6627d8299085a16fc08583d90cda39443948d038e921d443a787c90e4e207c20c90c521e617ba394c29922011c0e11a866f89c6444a336c299085a16fc0858189218a1c8c39287c90e9e10643ca846708d208ec71c8e0d08df153c1db43d989f60a6421685bf0216436489f8d030e921d443a7841708321e5c393881f0972051c23390c510aa17bc2f68183030e0614335866f0cda18cc316816509621ca464487eb10061c0c23783d90745367604f835f006e009472c8e57048239141ca8e31082b13c4957810da3ca082204fc03b006e00f401280150026004426d84ef09ba137c28084ff06ba) (ReplayFast.packedGroup 6 0x1424285807109b2328c14390f51a51316e62d850318fa04cc14285090a16318468d86430a02181c2e5828d1a51318614c813298b704cc14285090a1601c426c90bd194504ce284850b0a0612f42608c7d1a02116c63b813300e2328c904802b08be36c4664862b1b4d116e1cd80371af904ce284850b1aba346c2818c7d1a02116c62d85070a0a132c26984c1096a12fc014820b0e921d443a7876b0f921c9c40f8c6102661b146ac84208267042c2168417026610642f685ef028e18c432691d09b830bc422f4d5da1ee116a6acc01b0441318615882bb1a5204241394c5b8982130c630916f18b52d4e5a9820a9a1b20642b34cf980e249cc6514ca99a5245bc67c445b8a16142426a84bd0982116c63b8dc1212a057422e83951ab20e541c5850b0a1231dc01484cb24e6082c654875101de1c2403646c58982130c686916f1ab9116e1cd86b70d8a2d34323845a98fb13042618395070131de26084c318fa45bc63b509599aa37026d3c38b0a12132c105874b0df214bc2d483951ab134f626c811500e2328c14290ee99fb0d3417b44d58982130c69e916f19f9076625f87bb09b200e40ec92bb19aa135404586bf834e030226ac9891a3613cc26c84c109861afc8b784d51aaa34a468e83590b8214f43a2875324fa03fc63e46bf9312346c2798d051a0233e467a83590b8214f43a2875324fa3c7c63b44d589e61304261916f1aaa34a468e83590b8214f43a2875324fa457463e41d9a576335426c8071131212fc28184d50a16142468d8ca30f76369c0ec8d0119f244a401f805118ee00ac93e87490ea21c2403380e90d7e33d404286f3021e43c468646bf8072069c03c41d9a5061afc0ec83130552069c84a4ca38982130c65152c3a1261c1295dc4d9053f0a7c92952a3811608d2941c545075948c687a8d2ca1ef190c8a950bd834e04ea675c70b0f4133568bf84d8999701049184c9f809e00cc87b48df89fe42f226cc071193e13649048cea89b301c464f84d9251e335226cd2a3131213d40388c9f19b6332c46f8cf125060d6426c8819077a16a42b3867124fe338a958c4bf098602341dc4ccb8a6a14dc66a8d2f19954a8e0389273193d4a3e25f84c322394a0e26084bf0b7e170466f911f199948f60d38330a40b0b9c8ecd20502c143a600e8013027101c606880709ca716a461f45e78ce2179a69fc5bf0bd9332626084c30a1614248ec4c078082216a4d4c4dd22f5268627a928291e7043c13a46f787ae36f2038c6f711e63324603807113520f1429a8081005e262427889a125792d1e2788da11a3601841eb8815902a1e5c1d149a1897a12fc3a8874d0e2626824d4c02f00e226a48788d73131213c45a38d3383560aa409d4b479b0a16fc4c486b709821b1425f8d3f0c8e18cc14a8209168e48f24d0c819016215bc0c189a080e300bc6998c951b0201c44c484f51ca64a8c04083590de6041c90c4d339b0200d4038928f006a339e1cd807480e302041ac90f11b56262414290e9053e34cc0178ce7021e1d243a886f30e2600fc9518c95006a01c407480ad077e366a951c4c10986010c02091d99ad245bc68b50e9855a370635b86c50c8e454a6a6c2d31085301e66486f711e609048788dab131200bc25e84bf035626a46e285bf095e19ac09d84f3050a0aa46a68c070c6649124d4c1ab097a12fc4d44007871a001a664c8f30dee12f425f90e8980f0a1488048f98a8a08da479ccd511f223ca5a2c34d04dd23e666d83bf07ae12f42618bf091e7335404d81df097a07446688f1f18e6336c08280ef077e239a478c4c10986229693b83828def229467186f719a9237e26084c30a161424664916f19a11bde4c486f719be11a404d81df03a212fc66d88f111e6334478f8c73020a0e4c46f48f3897e130c1c683d7179d23c666d809b03be074425f84c3072a0e6c6688c73020a476237bc08106b2130425f914f0842139426f810700362bd48948c7319a2336c01383d700861bdc3cc9308914b229404d81df097a07442618c0721e223e46d883950736041447988a5180e23e46d88b45085223c26d8c4bd09821172478cda10136077c0e88395073635b40828c9907ae03bc4784b45914a301c5a288f891bf03bc46f48f9a1e235cc6c284290d7e1adc6b883c911f213fc34e8d810ce2300247ccd710136077c25e81d115ea23e26d3c4c10986142c2848d0522de355239fc73f07b5365601a8d7d809e01d268dc4c10986346c8b78d6c981f323478f8d60980f35dc8bc90f11b46262436486b7098212fc6da83c51b1e16ec2d48c0f180e10345ff4d659a2245bc6b048a5a2fe2292692c5450af12d1623484bf159923e608288f918fd23ce6c58c871aba03bc1eb88f2914b43cc04d81df03a2076425f8ce319aa06bc66f8469168a34945a68c7319b6041407788a49a4b335467190f319be11a404d80a103be12f40e884bf120a140457a8104968b11a425e84bf1689339e27a802f041932fe2e58115054e0a02648c0ef07ae23c447649899b6214048798da706b62624673803d055a0d9409e813b0716041c0d38cbf1afa324401383951b2a3594077804300ce1c14379808100fe349247cc0ef11f135f65a68db09a9712f425f8699095526266d88989097a13045a6845f1922190c0ae8d4a9a4b34946be4dbd809214341ba4db1a562)) (q (ReplayFast.packedGroup 6 0x78298ec61305ca18da98dc4950cf944be015912ea63304740f0531581b64c5285dd0bb0f154c5e1fa8b34a62b02240468c8708920fa2989c02b1ad20e4402190faa623055416a530f805600bc6ee530d9c86419c1c8902aa60f022c70345698ad21d32636c50d18d94a1e08e92928f47046c2124725805e183c9434003805e183c00146398e4a37dc1468e1683671e8c1d541b1860e0aba0c9c193036206520b3c639107e1cbc0b1c1670366058a981c1b9031d4bfe18d80c0a5f7015c110451d854a14728e2c1ed238947ee04491faa5eb294c498812713794bbe2b0856317914b760c08312a5b7016c88951c980ae472295ec5610ac62aea95dc50b1cbe1d563aa8528a56307b4957c34925b618da224c05908920e1a949c30905011de6396877910760adc0b082910c694a263828066a50708d493ac013003201d2926c2eb144d47ee0cd80b8a3a31d643cf90fea3930b0411051c78112066c060494785c6251a8c9ca31232628b28dbc30d046d464e1b58a34a2df0b945144b05960a157c57c5165822a09fa8aeca2914760b94492514f835a02fa4ead14500cd02ce0f291b6815f04b44ea40038166000c057425984b21682896c08b017943963bb90e4a253046413f512794722adc2b28aeea1ef01441c250f1826a003405850ef821242a2872c8390c6926b636a89aca1c713e493a446b805e11aa391c3bd0e450db6017836c8bcf13dc2f3508989e244b2783c28f25dd1d7e013875e9e070a4c9494e5383ea45926e2c341224d36ae01792bc881f00c42074d5989fa35626c5c4f1255d35ce0b991c69a5308fc6944d69805636726aec1f5232535560f491a89a8b036c87e4975897e25d26a1c5090a163d8a69ec03b230d34a603f85370451346e23883b696c301441cc8b608543172c1508606856f184c15b4d17894a482a684c17b090134166828393071a38aa682d031071e3922680c059070533e60e981cb035d0ee62a383b899eb143c1c24c1380aa0782473d08911ce0fdc5f849079826241c1fd88e6982710041fe8c1299ab07c406b81e09053381c6ea88291c853326664828d05323f8a664d30d1e7132de65b828f051a3c8a65bcf0305323f4a654cca91fd20a647834ca9851e0a347a24ca38b9e0a02643c4c301b607823fac1ed02c11f363fa87cc98ef165c2764c5b8ac21b4c2d84bf38b9618025a3c08b046d26b6247864d24222f4c42781b123f523c60f49188902b0b8c17089ac8e0f0ef41eb8bf28d6f43346da83cb1b1d10c6018924c8843076436486b7097a10c41c88cd500c210842a985bb1ca6425487b8d4288433354218806103b20e442808b4d0842366c84a8d430c861a5c974442180c207640ef81d12106041438383d701a210846564707897a130c60e44d5855a42f2218c501169a10c4038908318d510c68798b4d190e14041b3803b18d6352c0688c8d239231fa210c0ef1169103e149820a874b0aac3e743378c860bea092c3f1158501860ec812509be453c2808c5b09fe49fc0688061085a0cda092caf502490cde6c28cc51b8a09045a3406189ea32dc6b98d8b1b560f5c40a8060824b076426084bf09aa420c0929257084104960928c87085a352c64c4125824641fc06880430722121c1ab813309ea23c494a885d0e0a1c2c383862b0dea204c3a59309066e14a410586110dae0a1414c8293024a18d4379883f0fb610c42078747074a44f46c248f189ea04cc096820b0e961be4871852a89ab23c462d84d50856321c6c584f500560e440218c7700d2057487b8d4498ef1c1438586f510264c2495783d71b5643346b944d598b604cc25e84bf1b4632346c784f50722010c26a87050e161bd44099309066e14a420683f11819135687b84d498b7316c6dc842d1b45316e217842b1b5923c626084bf0986447c8798421229e007427383b911e210bc64c8d3b1b0a368427a802b051a0f5c452820a91e336e46468d8f1aee34b41eb927d114b4c24362c79f0ea113566a38c8d00524a220ecc8a509b2076487886c483b322940388ca3195231dc01584f502660d6c67c8d1b0b7e076468084d50e8e1d24105927d1a7a316a26ac531256233246aa41d999f2346c2df835b114a13640388ca3007213d409984c1097e130c8b78d090f7634140ec87470a6214f467a808b046e13fc2bf831f018107660388ca3195231dc01584f50e92082c14a84d509fe07641c588f09a1333e468d85bf06b622940388ca309ea04cc68b8d290e8e20246844d298a6214d49588d0499f3229467c4d09995231dc27a81331a2e44b46844d1d872a36c2452cca918ee00ac26084c31a523474362842d0856346c6ae83950a0222926aecd4b1ac134766ae84c1097e447c8798421229e316c68d80150036139414792ef22520ac468090c7044645d46518245049a35a44148d1c9a5335746548c77005613d4872820b0e9e207c63a84d521ee346c69490e30bd9357608581091aba1b142ea8c5aa1cb0a641498d1b21ee135284ac4f5052631d400592929b4f49e41054d5d898212fc083810b084e1b126acc6970af10186120806099533c7c6544d29898212fc2df85c10d8a447c62d4cc98a7a0eb468e4ca988b6340263ec03121c931be21685ec98c31dac3a382750a6231ba62dc4c1098632a2099c1330a12142c2818c7d18b613541498133050a) (ReplayFast.packedGroup 6 0x1af434e9111063a2d1c19184df09de472c1c5866b050a03a4843919d27ee108c2518b391dce3ba47758eed1be637a46f687071bd53bb6018842d16a72d4c9fc4eeb9c8a395c71d87071c613ba67158e3d1c921c1c71a4ee79c5e390c6fa8e591c9638e41eb842d15792ce69f28f6d16723b9c7768eeb0e0e3ba259ccf6506b63dac0858f6727f23dc459c8f529ecf00ac41788350de61d4c02191011ecd3db68aa90fa9ed73e147b2842d1ef63dac7b887071f053d967b98f7d1eca1c1c7b64f859f0a10b47bf536f80724dba843c2fd210d3d267ae823d1e912ce611e8b38a33b1b0c9f882af262246729fec5c10bdd4fee16a8842a7ef4fdc22f52f7802a4bda9fcc5bf0bdd4fde17893cea7eb2a7455383f1153d4fce8458ae692d325a45e153f185fa0a7465b46558db20ce432a53ef8b2e44249dd53ed87ea2ab29f5c25523370c8c1344dcb825202ca4b3c23d1b95157617189668ab315742ac919b047a372c9f4d3e3047a39ca9f3c23b1f7d20ce4198ddca7cb010487d53a18a924e829f1c04127bd4f8627a90faa7bf13e487dc02b21f6082a98cc3df2229455602180411ed123468aa88d126314de6120915a8bab1754468533d89f2082a98cc699055d3d3e11e8f4ea3f308f47004f63808601047b147078b521c1a843d19d055d2e1e98c9378941b1af435a91f8940f2c6c1f88b1893ff281c1fd83f513fd281e50383ef14192c1e0b692e492a70b945c34947960e251c4a94ffb9d5a0efc7fd49e98482404a48ac2e526791e0e48a89e88ecb1e0c3b28246922b0bb448a4b99802e007c0604969a10e2f9240ac81517320bb44b453dd83da07a448c53db89ea1c924b2c2e305da25929ecc1091e0d4f5e36d85b0a7ab1eac41153d38ec609229e8c1e5031916b636d85aca79f1ad436185fb0c8d1c9611d8724a68f072c0ed8104a63307b40f4891e9ae7123c6b946798c9e05b49a3867893d327a41708922a33b4c641414b99902a2e626b9c6d51ae6467491d53cd890a12aa9e5c4b10991430e861921ea793012410a45b5893216d261ec55f24750656093819491b3126c24884971879234e36891b291a30484212489b89461a72446c8d111362364175888c91370b9c174889a91a3298c46482ed1111222e469888b05da0b9446848d391b2226c17088d2a78f07242644d0f9a1e01a29e2c017003e02ea479c5c111e54d5635e86c326a94f0e8f282068497034c1254915922e0b8c48a52938d961b2436182d703c24a4c98cc6cb0d92046498c53c18db60d229dfc50f07114ef62e5827ea777036c1f453b987e2282a9dbc6d9255d4ed60158f06a5631b6495842398a9208e29d9c50f07012e360a3814517194de64b981e513dd47660a391d8832b4de48fb8194a763151c1da536b83d24daa32ac6130ca94ebe044808703c102e601d80b8a1a71b2c364939526b2434a9d6c0110026039a9d5c11d061209ea991c05507090dae308836b264610fa9d4c54904694e9e04981e0a74b247c097895aa747004400c80c0a7430c74119539f80724e76060801d027109e613c92dca7170b949c5539b8db20bb49c95399895248ca9cbc0bf1d994e562a48232a72704a424b8afea7231f9c3c8538f8252123457f5369828e18441759368a17342e431b504387e20e7c821538b8da24e2a4eec56316ca04a44ee538d8ac2158c5b5538b83ca04a42ee933ca71304a452c4779828a184c3bc5081822a42029bcc1e906914c0e27284e70b41195625d8d730caa4de257fc1e526060d2257dcafb073e2bfa59ccb33164e0e7c59c5387825207b424c883726071e343c8872d0e764c0a99ec1450c264cf29c2c2e714c54e0e16982d102a2444a9c0c12926794dfe29f8578a6fb07fc10182d0a6f715249515303a60605829bcc7ed10a54dde29f857aa6eb00ac87d8d6898ef166c63b53738da2177431a53718d961b249b7d0ad02714db617391d8a6d7125c36b85dd0abe19f48eb8348a3b307b48ec5369825a178c99e51d9824e4762585c03902712c1e5838b0aa6cf146c3a35365833a03020b3c12d02cd253e2918a3882cf178c0b34911815e25144a7812f12214d8e2e48606a6c30aac89e535f814e23c29aec64f0bba19da9adc5e30bbe2b529acc08f04694d5e2118484a6ab12140e98450a6a704b44e15351955e04b452a534d82964d321eec0d302960f729a3c851031d42ee36881ed21764d1a8e2c14723894d3e2f28a62a69b0fbc1ee534b8bbe177452c53498f021d029a3c2ed106d1f6e24a812d0bca19ec21b87db109d48be053922e87bb0dac30a83dc8e57125409685e50e5605829a2c10b08614c6e36885dd26354d0e053812926714d0624a83d28e5710dc3eb872aa67f04a40c944a7894e469a99ed0b90c694cee1838232a673159424d819310a219f299bc3911d954cd600e801b01cd32de0aa82d68c7332a465b83910c7142c60a5843c94271a6c41e49e3a162284c4f150b1824e04a45bc4a13825a284a4e8c613025242c2057d335015e274299ac12702522bf2179c2f30c8d4cce0219251266333ac033532f9d9618cc76747b586320c8c14043dd8f6a0f72996c145056d4cae241847d02fa108a994d1670fe94c9e308843ea64b128c241532383820f72990c83723ae4842917c127032501969178064a63f142468949d58086275495443118622)))) (q (q (q (ReplayFast.packedGroup 6 0x5843ef843c8c2f186430b84eca42b0d240e0878d0e5a48528c6c58507f216c207bc1ef01ed1c36308863683fb07f438683a281ef463407b47f5828e184436c83490f1a1cb43f1883b0fea48942168634a64f051c993526181ca167c93090aaa42b07ac90a535f8dba1a729a6c379243916ce35585b280db1b7c2dd406b80da000403551b9a3722a82996c38127664c9628986cca62313741b252c1a6b64b0296dc4ff06c94b065318ad30bca2bc2930cb5504b9015602a8382904b07bc1a5436b8b0a1b5c29185b3104a20ac3f1836aa17f00c410590bf02610dae3dc836aa3e3172420f4faf8b0a3eba8f4c05100e546e6569852315a1465601e8360a10f152c1d849058d7a1ac42dd4767a3022412123c24723d21ee43b34421884226227d7c6db23720d1a7c1c1bb07b53d965708aeb09262722743c029258109662a482589b57196c9924ca185ca4cb213cc66104f12ece0159100974f13e46d544a78cb6129a5cfc62726212e6e28b92da969f00bc650473f89761cfa59cc34123e12c262cf859304d1035e06b83dd240d29d634b82ae941b0f2c1de8ea293ff3a9411d8f9093f706a49cf49ef847a3e7a4ebce871f5e08ec76649d18a8e0ec24dbd3e71dbd26ce0288cf492db07b42d648d187f62b9a416c03722e91f6627f91628fab05948b383448e0f013c77446558d7a1b0c22881d3090115664ff89fa87bb0e6c06b412595ce049455a41e393922b3c2468ae081af1c1c2ac85930b221b0c0f180d7279e0f740fc9233094604149a3932308c211441af84df11a10f7606b81e31f05035e0f187070ab216dc2ca85930caa07e49cc9347020a0c7413280c501ae3ba41ee46c99a0a416c81283911c790f7650684a3090e0b642c18b3905fa11541ee87d514ce2a345458a89269a2a421eec3dd138226fc1f789bc8cab0c9c1918b8705b215642db8a0d063a272454a84870d91078e19385590d861c1c0f193cf04ca4d1c2ca85930b061f640fc923308a6128c082831d090e031406b8ee905aa195442187d514ce2a644978a75151e2a444e88a928fab421c19981e9068a1e4439d878703223d9425d81c7232a029c58487d48cab271c4e689b3137627044db89b90caa26fa3ecd3cf13922a549308ace83c7156438382650b6e165416c8a0d2742121c18e81e305fa116419382a913922e1c4b686c9868a1e4439d8a37156a4d7c54041e38e0e156464485950b6e4e8418e8a0d090e0b6413286cb0d924d1c2c9858305e22ce4107821f1dd2035c66a82a9020a078c0fc882d08161f644eb496d97662c544b98b4f173604a41138efd048239723ecc7d917662c545d38973169e2e6c0538129044e39723ecc3450f1a1e443ec873b13de10cc094896d131527be5cf8b3a92db25449af896c93af275c4f74faf9d0e3eba4ebc3451416275c3c480d327a52ce63618b38a4c32ba455a939b12790f764e289bd136627041ee89b693f727d44fd83f113e546760fc9120a32b24cc0a38ab0a10f05bc0b68a7e9ecb2af45608a7b10922afa288c511043916b62d693c09bd72a2455482ed126120b617e921f08bd096628882588ab31c1c19191950ab117ee11e8f928ab328dc19182690b3e17ec55293f3210e1c1c74385590646421c7b245599bd60bd438391951bd60bd441687070cd60a1407493eb04d2421c51b8ae70b3e15649f98e87847a3a1a416c3231059466e27a8391008643ea416c5fb0e0e09a42cf80d9020a07e40f88583105945560948afe92cb2ae44b28a8a9b9728ac49282ed147517ee2fd83230e0e03a49f58269210e036408281f907160a1451b8dcb12cd17ee19185fb210f094413445fb864609a406c85fb0e0e04140fc8a368bf717ec7b2c7071ec24fac7a986c30e0e0c8c9e790869ea73ab411d8f949b9709049f449678482259a2fdc70727d61b0c2fd84591b9517ee38393eb1ec203a46f582f504d209441c5866b050a28dc57385fb0ab3158c2ac45fb8bf60e2c1428833072a45547a990fa9b974d1c1918dca905b3d9455245ad905a16b28cac1f904d2454606c8104a10f4d1c9fd4f719ee246527c2caed152e0bb449f4f83a79e11927bec38d1c153d969f98f649bcb07b46f24f71905a4f5a7b6c4ff0af53dae04292609ecf45443944f6593922b9c8dd8a949ec313fc9bb4f5389ea13ec776cee104763f025cfcb9f17fa4d7c5084deba3361c1c9f593470d86097c6e5c2fd16730a7416b47078e0e3d9407d810104ca49cc7b386cb0d9200ec35e86b50d3a471c0f08b39279e050c19392f7090e0c7469e91cb0b260e2c04d866b050a03a41ca8367218e4e7c277919d08463bb46e58deb1dcd3bb67a98f611dcf24cc55c82ed15152ce60a1832725ee4e8c8e58b390d7a1ad415482d9064e00ec34e92f72746121c69e8f672396164c1c5809b0cd60a1407486c327e24efc1b390c709de108c7b08dcb9b9637ae7738deb077a391471e8eed1bd937ae71d8deb1dda38d27b0cdcb1ea743ec7a98f6d1ec6010c1de8f609b9726fc5578dcb12653d9e01d85951dd2006419380c09ecb16dc3834f53a7ca4f8c27d8eeb89ea41f2383c70721053ba628891129bd3142c689470789fe0c8c07d810127d609a42cf803b23960e5419380c100f61b2c36491c703c24bdc9d191cb26e21c1c9e78b3988ae0bc40ab47078bfe0c9c97b84dd0d6a) (ReplayFast.packedGroup 6 0x369404f8360874f0e2c1b09207002a323c211838f0882358a1b8c393071a0e2c26d837106c2481c0088c7b259632121b8c09f07160d82058cc9701621f0c27783710bbe1efc2d483a70f8e2ecc93e82850532205c652c1ad1a79205e695908119a51f1e2ef85a9074e0dc401d84bb0e921d4437a87c519e61024074940b0f8e354a3dfc5a9074e205c01d84bb1aea02343df87510f8a43ac20447bf97660a64a018ce0874f12ec1de83a708061e963df87a4902f16a425d83c70ce2100c3df87c5102e2044598c56709a242223e1cc970f8602c23fcc5930fe71b942dd47c386e21f0c2ef47c7872a0d823e1c5a909761f0c679879b0f82100c20483c701d21d7c8a78c8a8f871d7c63d83952395177e27f83710f8e1f0c3a486f50bbe472a3e3d1cb09fe503c24e401b803604e23e1c7c3034e33a23e1c2991766324c3afc0ff0ad70e6c03b449d89720e6c1ca8c931ace00ac999437189fe137c277849d0ad616a43af87c7096e0dc45e184a517810dc666081831b660dc425b87490ea21bd43fc8cf3093e359c217842919d2492c6d44371805e0dc41428299051e33a4698811505020c1c693823b04111d7e2b585a909fe330424e84bb072a359c67987a10f361d4c3e0875f080a03bc1cd8c928ebf0f246528db28ad7127427f84ef09761d7c65584030f7a1bd4679856b0976100c3e187f703062cc41ae8cb50fe532ae65583cb078e1fcc65c8cb5853206ac64e4cab897633041e48db3194a1d243a886f50f8a33cc2048d6701de0e5c6494ca586e20a640d58ce88ebf13fc3af87c709ba0f2c1e383bd197232ac1b08013013e346c65a47c789fe33041e483bf1b6635fc3e38360966312dc1ae8cb90ce212823afc4bb280d127627f84df093a1d7c00a803d006e027c64e8c69196a0a642118bb30e921bd46798441194d1d7e660875f06c21fce1cd8c6900564cf43a487f18dea33cc1ca8ca68ebf0a6464e8285051e04fc08a8ca4893b13fc277835d093a0f241df8db31afe1f1c3af8371050a0a641478ce90f4e34c23afc4ef06ba127427f83c91b660efc6bf875f0f8f13fc26e8013013e346c6d4475f86c213fc3a486f50bbf33cc2b5c3951acd127627f84ef06ba12ec24e87490ea21bd43e28cf3080a359c07480ef192600dc1cb91e8893b13bc1ae84ff06e20a1414c828f19d21d7c69843ab87c24c8a1b8c02f22010d7625d85a90796090420187c70f7e1f143a98817102243642b584cd09a2177c29240b1992e0eac65e83711b5e13bc27f80b11b760f2c24e803d06ba33942178bbc893b0f2c24e8da509760d843f887510f8a1014077839b191d1fc686c8855050a1604672437189de13fc0588dbb06e21fc23afc03d0f4d0dc601784ff1b7609041e584ef09761d243a8874d0e461bd43e487c5103235ec20280ef191e00dc1b084ff1b7613bc25d84b709720e5c6b1837106e61344269800b0ade106c335926b1b4902c60178dbb04820f2c25d84b903061fcc6d78b310e921d4437a871301621d7c0048c8f06e600dc86d8d62966321540d58ce48fe7060c0178241097612dc338909b094235ec3fd871524c6348c5aa831f16611fc686c8855050a04ec67243ab807613fc6dd8c97096e505c0c19419035a36bc33887f3094201ec04687f11af61e5c1d547f3897612dc33884a10fe61efc8758404a8330f1c0d68daea82f00ec27f8dbb097612dc060807b011a35ec29a83bd06ee1e943df940f080950560d582a30275503e07480bea2b714dc8ad54038072500a362c6c519e550366e18bbd08a62ff2a05c08d0179500614c8bb29b8712e45fc4dbf80724b1409c4d6b806a4b4a677c69b0af9104e25b84b90b7e104a3e6c2992679127625b84b90b7e10a424e87cd0825127625b867108521272661c01b0845325ea008c9719de0d7c27f8dc30796472c6614c979aa2325c6df8cef072a502c6b587a1281a010c38583670076330c07793faa81b13bc27f93f71b85360e2a18d1a9aa30e6c9034cef9b7e503464b839b281a325c01b940f1aa250046c18cef09764b6c6e185a909e2100c3e38753081d50366df940109765034a009414a81f50046df940f282b1ef437a8cf31ad612ec25c8a9d155a0de455843a7897612dc29a83a6a81b100c20285a901de5032a09c39511bd5046033870b0f8d33ce25d84b919e5503ea0084bb080610142d180e916895006a079401192d503e1c59206a81b370c9048cc29b07360c25d91791b8646541c58dbf0b52100c3de86f5281712e41cd8395192e49446b554098dea4942a03cbc517762f0ca02c6eb21c136de02183729b0750146db8d82a80b0ef4a034db7a80a36dc66154058796501a6dbc08d280a06a46db83c7280f45e46e15405807a0302a01c1a7230d50061c98dbea7ff170c13943ab8a6a0eaa9fdc02700cd4fae3a493eaa7ef1e8437a875327d720246b4856325512f465e88bc2a7d3128c41e53e7867e1874366446f812e11ba9e7c05b279d4f8e30d8646a7af1bac2c984c9039a0fb2842d0850445234e0f388d2a7a722ac0318928a79f145c1c25213861e484a91bc5cf04f90c160b683050f0a48da91fc4fb247d4d3e2ee934ea74317442e686cca737187c36685d108a14dc614c8430a26b171c2e286cc96e3079c050819096df034c89a47df898212fc2618b6f16e210345b646198252)) (q (ReplayFast.packedGroup 6 0xd9a2b8c0b1107215c42e4883f8a0231da41cc65b0162074c2228699090112760588501093a36ea32ac7cb0eee02c42ef845706f2181490e83e921fa0fb45a68501210618042e486550ae212cc9a3832104d913ae27084eb0c011fc645b83ff15cd1f2e05887bf88a6198a3cdc2a5219516d624c920d0b690f7628083dc8eef12dc3bb85de8333066409c477788a62b823b3c3790cc714041af45df86be100e28080b082fb05f401143dd8ece13b21aec1d507c212120c6c1f12241059609480a3193902c625d84b709720594201818d188a30a485580b108820f9c9dd859304d502c60b28403097612dc0c68c29097231142ef835d0162325c33187bf1b4a10b41ee466387ce0fa4361840983b611420c6c1650cc60634204839507ce0fa435e81d509091026331816508120f9c0b2866308124eec20180b10b261ddc20e8c771102217c1ff887c8eef12e462684b92776240c1ff8c048ecf005c1b247238e464362397c1812381198e25d84030e5e2fc22efc403096e30ec20184bb183a02c40b284030cc61d9c43f85de8ecf164c05881650806198c3b38bdb187e0fec5fe4767897612dc60e887f18760de42ef9355083a31da331c403097230d2201c0b1080611641af44038f360d7464b84b70972198c6248403133e17742f18c4b16fa460450b81290ece0bb41918bb48cc71e6c0b28c970972197c39786628cbf1b8432f472f82ca0d740588367007632f41df8d7a8cc7302460585dd17f1197e25193c71b55177e1f390a708820df40ea8413890a0ec632f866309d90dce2c990a682cb0dcc3cd835d01620ec40b2835d1b5e02c464b83c917fa0d9c217803d19c90dce0b284b906e630141ae80b11b5e0f241d8d08319790dce25c837308262f5c0b284131b860dcc25c83fb0bbe460c1d845df89721bac61b441386e605941ae80b10826325a1b9c165107a0d7464b84b908b20dcc5d28dc31812261c17688390ecd0dce22c8165107a1fc41ae80b1192e12dc25c83730dd61b842ef88390e5e31246278c51075e12542af85771b651cbe25c85dd134e1ddc5db45df8d5a06dc25c8c3917621f2c4cd437388b2059441e835d0d5a06dc35284b906e630e45d8872f13350dce0b284590fe20d740588c9710720dcc26481f5230620f425b84b90bba20fc4cf8895134e24741d780a30cb61a7424b85df197120fe25c876705da2a4241cc42f1b5d1fc60b2835d0d5a12ec0db84b917de308c41e8bab0f8e30944c887cb85da4eda3e3c4b90976308c373845923062f341fe88ee8eef0bb43b3c6ad036e070c35290b88e5f0bb495746fd81b60fb2209cdaf085e0f766728211807a0d920b2c35d0162325c0c6816508e208421b9c4b915b908461cd8da5072a358c1c584bb0972323c108804308261bf41b94165831a05941ae8c97097612dc25a84b9180630846228403098e1164624899f0bba178c6258b7d2302285c094872f188e0ffc48080db07ba0fb41cc919d18ce4dbc672472f82ca12e425b8c97031a100c62284591892178c5be85dd18960e5425c84b70976308490e8d450646099a1d8cbd707fa23da0c6c0b106bd05960588c97031a05941d883b7002602441b184b708a6115c1bc90fd187612b460684ab18aa0fb462985e307fe1d9c06b8b7e8ae31b0c1ef845082cb11c41ae80b1192e08440b24291802e008409c4211a2f636942168ce482cb11c43cd80b1172212ec60e835d0162325c0db81c30d4a3104232838b06f2267490f921d172a2d442b8931d05ca084441f88390e5e1ddc0b08165056e0a448418cbd09f603bc87d479b81621fc20c6c0b10a96150c2a3879b08e20ebc0c687f1097630720c6c7c7192e1f2c1e5848701621fc40c68b9188ae0d7a0c6c35d192e12ec25a81bf036e070c3528c2b0bba30b44ba8a0b132a04a40c687370e5a20ec0b0931d05da2e445d6833f0c4e1b8c36647f188a60d7a3e5c4bb17e2128c22a8bed17ee17745fa479b8a861e6c3e3c35d1b751e6e1ae80b1096e420c1af8453197a0f2c6064799849a2e6a1aec35d081302c41ca835e874f0f1c1e58367007632e21aec0b106ba0e341c98af518f50d7664b83a709e602c41ae917b15ea420c2044403896e12e461943a7874e1f1c0588c970f320d9c8d6920922f22bd4012839508121f2c216842f0805102664e8c69194e1b14a004403a35a0e54058836700262bd48bc9209192e102420144058f821e6a201d17901622bd41b38025235a0e543e58c9709760a642018cf3190a500407787510f8a1012201c4bb0f421e6c3a987c11766100c6498c8a8f9712e46388ccf01de4cca204c7cb077e33cc3d0879b0ea61f042048ce119ba360c66947998162325c3f883670026009401d803d006e50348d683950f32104c3e58cf30f421e6c38587530f82102464e926f18e1102625d94010f2a322c63480a50812324e2d18cee8f97357c6538d5b077e360c6a947998fa61f2c3a9879919e63214a008cce8fe302c41b38c97007600f401b8c93281a0f2463494010e921fc48d64c93993a0f24a064c8586be0e5463d4817879233023e3c3a7016212761af908315ea127466080ef19251f0e2db86cc8f7f12ec25b84b9188a0de461445df897612dc25c857b0afe460405f923308a6128c61087bb0b260faa1d3c0b106e30e2c1af40b181620dc41c584df074e) (ReplayFast.packedGroup 6 0x135625485971b6a090465d8b4d251e35dc27c83d70b6a135467145b5991a010c8798da30a023c0c6a382ab0c861f7c150828d1a59165e25490f31b460d6c9048cbb005e08ec6908d2f0a8a35646bb85a313121084038808109ea04cc29484351012177c37944a99b7212a4690823d047636d465d8597050a0a64147923119c5165e69084bf0f7635dc29e83591b72112c27d88df0736323401585b4895336e46978d770952165c65d8241010236d42a28299006210d422584fb1a3234bc6bb83590ed61bcc2de88451a22177e0248041181d16f6180830704ea34b22cbcdb909520a6421a8d2f1aee0d6422584fb011616f469685df0b2e31822efc299006213ec68c45bd81160a640188d2f1aee0d6422584fb060e08dc29885b58b2e1d1c68c4597826626222bbc4fb16a512a66718071197611b604580390d7d10d608581090869112e2e085bf086b34b492e8da28837042c21684038b7e10621eec4f51ad2479497c43a793c624fa0bfc17f15161b5436c844b156a2aec55c8a9d155e1154201417f955e2ad40bf8abb083610d455c86d7156e0e9c1ee8a9c886b2ad40bf8abb155e115422c8a9d0807100c20dd181137d05fe3698ab704ca22c40bf81eb126505fe55a83a7153a2abc458841b1562100c4df8321155e29542f283a7153a2ad434f81cb02fe121c2528ab3126610349a880630869106e3688ab908aa2ad21d3cab508362ac42258a8b08b22ae441e8aaf0da20e9c55d84a9137d112e36c8ab508b22ae220dc45315690e9e1d38ab3156a116455c93e90da22aea201cab1074e2acc36781cb0992128c55d86d30daa2adc54583dd84c224cc521812903ca050c13288b100c60324517815f0e36182a1d3c143091a05bc1bec6a10d3e103421e846d037f1fb43f0417f8d9e13220b2c3410b3a1b32058c4bb0162059425b8ac081630e9c1ee837d02ca02c40bf81f5230235740bd85710c0a1ac4241860109ba444415681ae82ff0e9c1be80b102fe1b8432d84c9039212042e4850106ce198c00a8453084505fe1be81650162175c35484bb037e06dc35284b902fd0f761be8165097612e422a87c717dd0e9e1be81650162175c35484bb037e06dc35284b9094a128c0bfc66308a6306c61389910b6a28220bec17f02f90df60b284bb15850d7690786768693241c225416587ba2ad405881650c820d241be868b06b9073e232845f06f2073a1bec165069202c42809083074e1804344837c87bb059437086e7069202c41aec4030c010d260b2841b0dde1b9c1ee835d0691127633b91d725a90d2625c84b718922ed41a480b10bae1ab40db86a525ad106e1ee84b702ca1acc35a80b10b9212e462281cf06f2190423243dd82ca1ac435a80b10b920f7424081d507da10261ca866287bb0594058835d07ba190422f43dd898a05921aec1650162172435a86b30ece073e20483ec82cb05940e78ace8523049c5bb41dd89fa15da0e7c7cb02ca12e456541c38716198a0b2c0b1096e12e40b2829106ba0f748c081c3142e165c25193e9230627b4451891d07fe0bb450d859303ba073a0e1c16505220d7405885d708361af424e84c9107a07240e184810b92108c010883e83871ab425b81b703861a9425c83492702267a24ec3dd0d3202c220dc3dd01621a640b2829106ba18ac26481cd07da0e542304349896e12e45da82ed133d073e1ee835d02ca02c425b84b509720d245da88770946197c0e783af0992171427681cd0a260fb21a4c6ad05221a9405885d70c6a21043c981b706910f76148862b02ca02c425a84b90c0a100c30085c70b8a106c1ee86cd06760cfc5db8b9705c619521eec4b9083605941ae84b71896357450f8c0b08060a4431580b10c0a164c9bf89a702520ab41ee441b81620a4431584030c0217142e485c70b7a2fcc302828506ba05942eb86ad0d5212dc35284b90bbe357424e8597092a1efc2c9937f1436157c3398da91a622134087883b0836247431a87d305ca1dcc9ff47bf9aba1ab425a86a509721b34883833b067e27ac4f689e726ba0b8c3bbc84d10764dca24ec0b1052218ac20186010b8a17242e385bd17e6181414284b7096a12e424e86cd0d82318c62e810f08361f4c3b98273056619561558c5e893b0a44315816508c219542c9840326fe02c40b285d70d5206fc0db86a50b6a0e2c25c89a30abe127232ac1650162175c35481bf036e1a9425c85b5130d177e0b284b709722b5a2cbc4b9140515c62e385c91a110f760588ce9079649cc64e437d902e36ca148c29106bb059425c8ad88523059405882910bbd06561738194852312dc25c8459189226946ae8c09143a125c09482910946132467081c923e60502148c4b9143a26942eb86a518a24d0c5a141cf8cb6128c36681cf099105960b2877683bb13f42dd416581621efc2b883dd06fa110c1ee857106fa0d741f383af0c46186c0ee84b5016244d406d84030c0213b44ba887d10be21844318291278a0592225cbc311c20ffc5f2435d8d76112c1ae437d81b607740ed84b50d9a19541be83790b2e100c1d8465588a211ec1f3459790fa21e41fe885e87cb140430043dd8d8615c40ed83e508a202c42e485970b36036c32a845307b9195655a8593080631dc44083ff10bd15c62b884570bbd15c632a87cb0eee11941bc83e907da15c441cc01709c2))) (q (q (ReplayFast.packedGroup 6 0x2d4636c8b50978709445a143ad8a260eb2184c11d0611103e27a840e976f022c90940b1816233625dac0b119012ec60588d92975b02c46c64bab816235025d2c0b119612e760588d98972f02c46b74b95816236225c8c0b11b3d2df60588d5696e320e48b64b4f89ea2d3a3bcc2df0ef1059e175816696a7029c99c4969a7e625a237ed3ef0df91e0e1a1878296a30bb48ec419583da06525a1c54921a52b5e17692b095830e449994a6781b6429a528c7a308bd290e831823d1f55287e1e083cd1d79287606b832890931b9c26441bf837e21223d9c39f0f65286e36985610ce919f62cc825c8cf719f434f867a942f110468149ed8a9a4a8a4f5c24d04d1279e31d86410d9926ce28584f50a5501ce01b8072935b417c2e18fe2934f121423f865b096522461ff83f11121261e8fc8e248c2b18544c349a58d2a15fa4d1d3e308b920ce4b388328efb1df43a5499f8c3a0b524cdc0c9236a2dc2400c64b0c9220020dcc40d087a06e489847778eee4c6a337c16f092219ba23ec47d0392264635884c8924312ec490498f83da4f024c5c6d905da45524c3c40d2161251e2b091da8adb154c8ed42b797ce15b415b47b98f721e1c1f8839f1f06467a490c58d1a0d24767cb823b1d5d240e30e82d08edb0acc2da876d2132228a480c10b217d020e041928491df13e429a92230419238601584f9256a0822451c50d27911ff616182208f6746943d987fc8d1f164c1f3447b8d9a11ec2ab46838d1e1a0c36648958d0a49ea440c593136521fe17382dd14cd21f629f85410d9921e61758a5090ef0ffc1f888b290c717243044311858e0c42430c9e3124204bc4ae460389ba180a42fc5c90849210604780910aa1205e2f985f909d91ffe57682eb14c11fd69a889328fbf06ac09f40ad810202b23e5c3f315851f1e06d80d507691ede2c993be813f0d8404f835e86e7036c1b943db8c22051c1fc858501960f6c3db843c8f7f28b4454806312491e8e3138cb68823010c1ad86f50de6104492847818a9611dc1db4773812e153c11a4557a7421092235c477210d003e0078557079611aa2abc77306ae003c1e583c5079a0e2c7ee8f051faa45ec8bf84ef09be3f8c7ef92f10a123f6c12085bf0736384c6b493eb0e961d1c37c85568ee70f2c007846b072a3f32235d1951e09003e1e583c5079a003c00a801d06ce1374235840b0f4511ae007801506ce14041b081070ee6048c1e583951fbe33247e687c704824c4c051846a801f1e043b9805d02460f2c1e283cd0aa6026c3ef87bf0f960d7c3318361001e3f6a3e5c3cd078a0f2c3b987810f7e00b43e547df8f021dcc1e583c5079a1efc3e3c773005a0f2c3e3835f0f973f7c1ca8fdb1f9a09046b4835b0216010c9898749013a1bca3e3c5011fc610b47ed47bf884611043df8fdd21923f5a3dfc7bf07223f3c8648fca8f7f13c421184390f7e43243e347bf89e21efc7e547c79f9e1efe9fb92508f774a843a847818ee6139c26f836706be004c3c047a39fba3f5468d8fda8f030f2c1e28fdf1faa09046b483b5072a1d241ea8fcd0ef71bd49844773879635447094767850a4b02391d0c321951c6e26e84e70c111c3e26091ea8dff173c141466f814e4b922cdc5bf0216499a1f5c25322250eb6227838886130c2414141b583f202341f586cb0b364c5207cc24d0cde0eb2079c0f3036a03e22d9c6d70f1a1e3c41d88270b6618da37dc9ab13160fc44ca46bf8daa05bc24992e48d6f121c41e46ad8da630f2345c4db09ca182233bc0e527421e8a32ac231011e4e9a210c4f9084118d69a58a648c1729541758ab88bbf06ac41e45bd8b7a4e144c745bd85d20bb44ac45b5821e4ffa2cbc10f25da4ffa26ac10f1e0d12d63198eba895307b43fa444b89d213842bf407180e228aa21acab90a462ada210c02f04821c8a1b7c39f13590d9630e82d283b30acc526418589f24ad45d341358a1614a2038c343128d018629b856e808f01fc37940459b1e26241b280451ac23c7c64681d909ea12f42618393008e301c1fc83ff17e10116022928f1aee0d9425e84c31b1e0f5c59a4047808a4a3c6bb8365026614a440488130dea1d4c1048d690002323478f8d610fde0f5c6c740458952323465d8f1f1ac201146bb90cd1b6a2e9c3a586f91312362c6c74045808a13d44c44045997602042548c8d1e3e35841ab802f06ca08243a88071086a1bfc0248047084201146dc404780c22622022c44b06ca00bc104874f103e1d4439387490f921d6c040835718ca12f425a84c3086a0a6437f924f026a17bc91f8049008e01140f281850e82071c3c0877b05723c1c696830324ba08646d18d21082e0c1c1b78b9c88431d4478f8d6106ae01c421a86ff00921082254ccbb095236e427d84d51aee0d9401782090ea21c4c6978d21219a36d43ff8d8e89ab12a46dc84fb197602041ac84d5005e0d9410487490de610d403844a98952135626084c30082010c6b244a9997612a435b8d77077e363a254ccbb09aa35dc6978d2100fe14048798da306b612a40838435021e165c67144d599760d6404084a9086a13522cbcd2d007a32fc2e582a7027e0c7c30444a9805e0d9437d870f095113560388cba895302b40778d8e86cb0d9425489891b1e0e4c5a68c8c86cb363c25485010b2e36d41208cbb007613546b0839506c9) (ReplayFast.packedGroup 6 0xb5c68ec29d05fd333e6678f189a331b746284d118b2a20e41a086e50c2e1b32683cc4b044133de0f388b699e30b0c3664ce98a82198633084ec8e1f1c3c31184ec97734b0c0344b89837248424b9cb8912e62ee2672c4ff1e49338e40b885699c341ac3199066971f317c08dc11b08451a4e34986cc970b2e3c1728b8499bf18541c24cdd9c3a40041c88fec99b73c54808842d200d3366312862109d9335611e8e0a99a705f42414cd1a59202f40ab8c608a97152c3664ccf851a3f1a666c6290d99332e00e8156998f04b40b14cc5851e3a52653cc4d0342065c6534cc1861a078265fc6850d221b32334c63f0c8a1b322e9c5d30cd125ce1728972889f01642274cbd811e039a32bc6570afd2036686880c9977185c32347fda65e3a92341c87d0d0615fa28ac5150ff9173e10786c10b9e0b2443e84ec9973382c3198e0e996302341da80c109c6446c6584cb781124d9265ac4451967269c2564cb1841e1b040f08b8b18a505d61108175171607823dec6bb0d62191a26bc4070f7a1bd43cb84d70e8d32b61c889d49957168c9544405880a101a474c8e911ca17744754ca782ae07824d2c4fd13491f0608593708edf1f043b74c498c2e3122651c03b01793276020850b2559227e63080bc9113040407d81e090c714044314883993a227c444812f1105227e094812d113d327644988cf024e228264cc4f509f23b7a64bc6590d392ebe5d78750992b05f42404baf805a1c9c38990f0840b33dc1024b93975e0b845c94c938dd6118a63ec4fb18f932463388576991b48b4663460f805e183c056c02f015906ce29a81b299170a647934c858b9e09fa641cc831d7208ec7d04c83847a09047414c8199020a4c1438f0499033c441468fc4889f113c9014b8f85c20bb45c74c7fa456041263dcd511c9d31ce2168e4480f70e5450b4035806a26241548ba90046060c03d80aa98e3177424c867a96e32dc412e4c6b849a1dca616c28b18592fa602b805303c11c76279871c978b0fc459a45c9a3e6172422b8606975300d45d44b2581260782179c61d05e52c8e5e28b231632157c5924bc5a5de2f142b28be898d30ed41d9854b09011c6e27e92e10e3617142e387c30af12fd627c8206808b01145fa4615808a18523e1c0450f85279e02289e698cf011491b487d808a21f223dc04508f5155e02285568d0701143414311808a0c4232ac0450ca91bfe02286fe82cb01140b24c65808a4e6a631c0451945318602293ae98bf01149d04c5d808a44d262ac0452659314e022908498a301149f34c4f808a33523e8c0450fa1173e02285ce989b011490d4179808a05e208dc04502352ce60228b38809701140254c4b808a4532624c0452255199602286649753011485b4989808a42b23e3c045215d1b3602286cc83c301140f0435d82da193c1ae454f871e0f5c0219411080d14760228bf5070914360228b550ee6153c04b82010076442469e912d216a1f1c916818103e2423c90e43a989a20ea226bc4d709a60ea4004837483a3172c28e40459aa20112099c50d0e8d034685186f6808b011401581d1131204cc8a98c4b1b61011662481d118d6034463f8045192a108464140459752408c0224c4b871618ac6894c49975249fc0224c478e961be495442758b8609d226cc34d05f9130e0158d12898303bc8cd44bf8056332a25ec62b0f9d077e272860683a30a145d4804522fa074414c84d883a312f4260845d188e2ea402280d11b0a49fc6628c4d097e077c0e884c30736312c62481051921313668e8c4719a20a646b64c4b988e326414c8c729893336c62382991b41311e5d48d4b00893116015804100d11f7e08a87de98830a8c87a4c3d847a0182616c2b30b6930ae192826e897f12fc2608c2b223e30b466f4c3989f60a3c9fe4c378a46273261ac0cb0b0a15848854c338062344a611c013003a04f2602c1ed18092ea661184bd156925be9a491d28b7b16f45d4896f05d62d6a616c2991b5930ae6158cf1051e3332615c299051a34ea614c4e709be15ea612c6970af9308e61280d118460f0c1dd92091965308e6118d71079248246564c2780224b1a612c0d11847308c1e383c11ae1308e6c083bb1b3515b62b685ba909b0d841af801109b60e1233bc59f09860d0433b479b8946460a3c3c2ab0f3506e64278787109a1f8c0dc4c2187e23eba3e1c5b90f85306e771823b1f8517f62fe85f509d9304e1328842981f068c03c42a7822a0a9c09e459b852e05742cd4785a44e1e148c44c0b9d5e0a3c7484c0985323c025fccd690e921d2c84986f925fa0ac45fc4c05828e4812601c00f22b62e9a5fcd2550a5514b60a281470a591d961138765244d2fd602c8c128f63028c38f4717814246f2351c0cb03de02948ea839f01ea1a8c3d8871697e3038c0114bef8daa15949904be5973642ac9e7458d87f222da125c7630b1a092a3dcc48f0b0a1ee25edc6d30abe4842391c723279e2e7a42bc6c30d6a191a425c12d05ce051c99483448b63158c1e993d50b6114be01e92468a5b474445144cb8a5e132c29646158a1e4c920dfc1bf0c291c4642b86710e221c5440f881d0bde135c42540218042005c09e47c5847a090473947718ee21f142034bd79ea208ec73e47d583da1f525e8c7a305f9287e1e38a1e8f9b00c43e64bcd89ea4a92473c8e717a1)) (q (ReplayFast.packedGroup 6 0x3ec074802b09ea32747b4803b0622471c4448d47058e2e2c1898dac86234a8c92c84e3062105e670780e902f2153c3b8896101d21dba4b0c03b01d2419c7df8d9f20a61e941dd91c71a2a41da3b8ce0f0ede010c70790130ee213bc84147719e0643ec7a182852479153e0bc8e0f01d2390c7068e550076153c4c38d9f1c721e941dd91c71a2a39422a7c4f52552202440986f50ea6103c6fa81a71a7a0cc471c828507ae42741054179820203ec100808b24b2153c3b8803b1b4a05e40604771a546138c92c808b1c1e03a401d8ce91086404c3b7c4f51b11153e92c92a309c6022c100810101f600ec4b08e2519d2210a09fc00701fe1b9435c86b31a8a099413185a3027e1dc43b78d990076040407d80e9047a13e40158f9f1f3632747a58cb11f320ef48e388891dce21d47c6413f8b46098c1328d450d661ac435c86df0dca1bac00380ff0ee21dbc074813f1b3e329411e84f91b1200ac7d2854f1f5932966cd8ca519a9367e01d91c7222222242748cb8994b1424278823d09ae0e7465283c71569135e1ab8e051b6614d41de84d69a9b08f47d64cb983a6355c05a80b71b4921d616082fc827f1dc43b7810101f603a409f486b93122c2a434c86b10ea4df41718868827f08f427c813f008636247c98d9f21f63f041428604827f13e411e8d9b130e382c954881300761d4c2078de3034e262409f8d3d055a36cc65c8ac68ee31dbc08080fb1a9a1dc26c4c02b13a935360458201020203ec01d89619b4a33023b8d2a309c6496404580e9062200ec67488430ee23d647f88e1909f221b60158c9c8623087418893828ee34a8c2719259011603a427c803b19d208743b892a910121bd4421886d00563c02436c77310da386c37b8df890db210c70e47718ee61dc4021896110d933a610093830622470a4b0c02b00864f7c4b0854f1ff121b6100900119824f7c5c589608ee31dcc1008e371c8233041de840517164bec6fe476f871600ec20393112545101e203823d1c063e7c1c98f9a880f08f4203838f07223eb2203cf7d1b35001e37286df04ca098c2d180e91b7621b46a680071f064d1c35c80e9080e40dc71784f5261e33a417e8fd105620bfc1d282852076373487d440781d2101c76f8f531bb9101e3b980e91d460bf415d82b105fe0a143b8919b20ce414c7f383bf07ae0aa415584071e861dbc83e4771850a390c71c8d891c2a0aa415583d71bea1dc472c476f8ede43ba751cdaf1ea6419c749d0531f020efc2024daf9c8636246d740079a9a21b413182650dbe1b946dd85a301d23c9c9a38dbb000e1ae407482411ba233a40158e9305fa0ac417f83a5050a3aec9ef8dcd80163c1a003cdbb05fa1ae400347718ee243ba003c241056203a417f8285000e010c9ef400785fe1dcc9a38dd51bb6374c1d28ce90552001c6ef8dcd27b2371a6a6c86d04c6099435986b90dbe1b946dd85a301d23a8c6a68f83936e320c7b5cf53106535360748f6b268e35327b5cff31c4a404c7a9c4f5261e2752751c86d04c6099435986b90dbe1b946dd85a301d23a8c793cc831d0320cc1208c991d013c1608a82a302793a0611e802b1d013a8e9a380e90ee63a8c6a6cce91a99153e1de854e99d30c1c67486549d4736146c182411d463a847558c99000e27526dcc39b1b71368e01b8f05198121b613186b91b76040c07e80371e3e33041cd86e50d6609944368d8f1afb35f46d14f1f806e3c160268ce69e0313c44ea4e9189b613943004e839cf610147614e8193aa3a326ddcdbb13ae393e641838d136e08f41208db49b7736ec7048e0fa61a383c81b83931c5d383e1c6838f1ca938261208e091c1e376c1c68dd09c1f0e4c1c78eb69c13364c99b8dd49b8736ec4eb89b7071a320a6ddc38b1b7349d411a84dd22c536d64eb8c83071a3a322cdc0290b3536ce70283d71c0536c663e8f368f4b0f5c20387a51ed536be6ff8e2f080a38e2658c1ff196136b605a832c9b570ef42024da99f520a6477a4ca59c0a32947044da597160bf2202c6f707ae1012668c331065a0a746684da3a4ea2e2c16b4da181fe38326cfc29527bd366e11e8e069b3308f47014d9384823ac26c7c2651b1b304c17e8d769b1337741df8e38941b28347fd4d859b9e09047124d839d4a360612090029aff24a449782e91281086e10e821b1af7136c93b4d779ea6090411e8e808cb315cc2ba86591a5535d634285410afd35c634286689a2b06b46ab40d181a24aa25c2cb851a2935be14982951e7135b666c82d28573051493482b89acf00f496d4d65812646da6b1c89d00c626f26b0c8bb00c62aa26afc30704fa139c5a34d578662355c1964ce983e20cb2330c1f1033602dc6278174857f33a433082bf062518de36b86369ab731743034d598ac246ca332c08b25fe4962330c33d0d9a19943304cc19982195230fc6df0c3e1b326abc29d0625354e05a911899bf153466f4cd18cce4b72665c1a319a1318663080c0857b0af413f43898032332a022c0450711187e30a83870c3e45ca66fc30f0465225662f8422870b337c44a8384889f113c1f081e085e71ba41794d4b808a0e1a6a3cbe9043535060f881ae8d271a1c3494d3ba656107a698c4f5217d34be2b986df1a5b15d43428d2b99b21b32693c6bb06160b4a50eca1d0659348e49989bf1a43049c52a42d785aa) (ReplayFast.packedGroup 6 0x117a26bcc5d0c01086e132800704364afc93d806f0b6e16e426b9233235a114c3148511035a445c27f86828a230cb488384b089af01bc17e8007043616e42db8c1301d2135c1c585110d82496c63c8d4900820a149f0451189fe35d4366851124f64afc31484ff05fa1804221917915d62b3c55a849519b5144693d92bf09fe35d436686290afe150c90486cd1912110c9e644d7a35a001a10dc265000e1a6c9198873000e1a1403782fd0d3648cc13185b70d2e304c2d180e904360e2c26b86c118f235246a7802b09f6327226bc0070d0a1a6c91985b70dbe15d42b987c30e1e117a231d1c719110f667728c9d1bcd086e00385750dbe118c46f836304364d1c88b80110aea15cc30f8c6507b213b2203cf9304763aaa202c03721b50f66311851880df001c1ec806f22e90f663ec800680a30cfc2dc85b70ae634b201ac33d03c1001e003803502f2014437290e10b76164401d91c702020e5428e4065805601921cbcc9321c105e635c86cb0b750146132805105fe0bf41cb80350622098c0038b9b27e20b5c02c87b70b761ac436f86eb10e632e2049c50b0eaa4bf2028c05107160e5c01a80ff0622098c0038b9b04ca168c074809302f2210c5cf82d500b21edc1ccc5bb0dd6117a0bcc9871e92404c01580d189ea3272049c263000e2e6c18882650126210c5cf82d51dce01642b287b70b761b7c54d8af105da250a049c03501fe098c0038b9b00a20e2c1cb85a301d2261c2fd84f110da3d22028d1cb006b001c01a86e50b7605e401a86e50b76438431580d104c6001c5cd85a301d201444eb89b710660e4c26588110e12024c0208bd6812700ac0334051a75200649df845719e900d61888263000e2e6c132803505fa0e641ec805101250f669a382d68733099401a82ff0622098c0038b9b27e100d61888263000e2e6c01a8b9f05aa4d1c02c80938f6e16ec375839908c500d60688263000e2e6c13285a301d236346098f5d1d5a360c80984f5005e00d4049839319390c4635983d881a3001c06886cb0b22164c188839712ce153c1ca89d707263224003851d03f22a921cbc26301a2164c00393a900320e5467a431181a2001c0bcc3971101034600385bb0dd603441ca8aa4827f0cb41988277062500d60038397006903461c585bb0dd61ae435887d08127099460982fd1b09012e01b8074806b001c131877306e643dc2719282800f098c2d180070b76164401a80ff01f604040258e0f012640dc71786cb01d200ac27a8c9d1ed207fc77480110032015c3308c60812700d407f804b1c1e001c2dd826326f6163c6a285a301d2444404980d10ede0344021906720a600ac3d283bb20ee06b49d18ee91f02019c67586f681a3390c72a8e3909ea1e941dd8e51035a4e8c77480d11bfd024e0748da10ede3efa025c0070b76098c01a81010d96024c00385bb04c600d49bd804b13de03fc6cc84070b4603a4278823d005632747a5404b8b46098c6a280070b76163c01a80ff00961b2c08080939dd22fa400891c680974dec20380e9009613c428491110ede03a46cd823d09ad012e9bd840701d235347a79111047a36ac7d24035806a012c70780070b76098c2d180e9012640dc75c8e2f1906009c27a93a9193a00647748f68812700d40258e0f000e16ec13185a301d2024c7748019275220cc7a989b68127383c0498f6b1c1e024c3b98f531b5d024e83389b70ee61dc2025c035000e16ec13185a301d238240258c8327520064774809309e2090473a886d1ba1024e1208eb68097168c1318265000e16ec01a8e0919124d1c36586bd01d2012c2888ee90022006462793a91066153c50e831304ee1e9c83f8f008097168c13180351c1203a402587731d01012e1208c990126012c09f8dab1b12374a09fcd891ba9024e7658179009b0ef4761404b9b12372201ac0070b76163c36582630b4603a408180fd0e0e024c6e1804b206e3ae48158f691906142c27a802f04021dcc9d4852920420064408881326760efc38987531fa2440414682871e4200d47f9404b84c6001c2dd80931b861c1c3618d4504ca168c3e689d7136e142409f862b0622012c0268285055230cc737404b8d860c4401b81030d9603a4202804d01ae0e6c93a80750772012c0bd8cd0809b03f4081839b009904fe04987cd136e098c00385bb1b861c1c2d1813f1932149209fc263000e16ec38380931b861f344db85a309ea08ec09f8f50880b10141df823b1f4d101611d8f51080a3e9a3e6c2631b711dc67498ede8a4b39f409fd2a91012424c45182b11b1d024e07e80070b761b2c08180931906098c6d1409384c6001c2dd87070b1e1b0c13285a3012618ac188813f0f9a275c2a782410a4a0aac15487708f9b098c9d4839b24e905e67418eca8127098c00385bb0e0e1b0c132809313ae05e417f82a90556153c1208771847a39747478d8b23ca1f322a7c23d04823a320bcc03702f1024e07e81030d964ea40498f1f03c101363618311006e01d417b8af5009a137c9494525847a13e41208e8d1ce6142429288092126228c15882f686232d3432341799aee210c1cd8b56827f0e2c11e8241250636d2003cd4504ca098c2d186b30d621ae436f86e5000e03fc09f8179062238bc81b8e0f01d200ac27a8c9d1ed221d4444803b238d0c460bc8ff310d238bc81b8e0f0202))))) (q (q (q (q (ReplayFast.packedGroup 6 0x151c1db497385ba29c24b3ca3b249a24924b0c6dd0c8d152e9818c5c8a8f151c2a54711885e1c424a4d3ed156d248653083f114ad23be5568ab707f222c2086c9b309ea043243ccd7f10f20bb49c2487990f22a6217bcd1905ed22061e583bd1d8121ce90e83b490db20543b943ef87f60fbc56248698d4e476a432c33f1a55212e3c086cc902b487485a47d989ea000a3eacc3713951636573858d15851f3663b83ec8f6f1af41f647a783ca04a424c86788f4b0b4431086008a1b4a04286459b885a166a351c3f30d451e8e2478bee8373122c0dc408386ae020a30cc1e50c311e6e9c68b048edf0e443b7477985d6331a3b8c4f918791d8e2478bda86d70fd41b5430589360c121d6c6e10f35016602c83ac88e311c426e83b7003a137c2124179841e05e23aac299169d1c3e0f3899a8def0ce44904619828e18620c2c24103091b3e2858c328d9735bc91c430986120aba360c2d326fa2e2a332cd6d03fe0b3a2f0c4e30032444a28ecad3151e0bb449b4511952a2ba4176893c893b1b4424e4477a6fa470a231c81512e50dce08e81e086df125c24d8c42868b47dc0c9430384e20c0a171ce3f02ba3cca132c70f0d99025604a83b284c72fa48894143816a02dc011412b871a38c2028c03b196d001e00382e3144e099451580510b4603a449281ed05ce0d143c687890ec6098c0a18a3b0db21de4095836e8287001c1328a2b05c6289c49282e703da0d143c4876304c601441b98143028a267c5144373944e0b9c0f683450f1a1cb4231816084c7001c1318373144904ae36c82e703da0d143c6883b0fc637946028be7264e1c348e2812b0bc22752231c12d14650dce1078b9b16de3514518436f946a2e7c51442e3800e24941b782e306e6001c1328051147611dc5178a2d14560bb42318a3688ef001c4328265006e1f641888d7c86e70dbc0038a3708a6001c51d826506e628aa213ccd90a310dce49282ed06e50b8e028836f1aa209940038427145628ec5168a29146e28bc1718463a3964674518884d07de3372213c36f1826099400386cb08a60dce5158a3b124a28d42548a3286df01443658459000e21943728347235a16ea1a3c58f0b2217f442b41798d82312a028c00704ca0dcc17f805108aa28da028c1790dbe0994003886506e633f4028836f0652197417f8c510b224384231838108ba1e6c23b8d5106c20d7c04f801509be109c1a3447792922c3c57b8b1f0e0e2c72231c00704ca11643aa437384ca05e436f800710ca035c231837305f9118e0bc80d70dbe16ec2318d512412445a231c5b71ae10dce02885ba86df05e40039399146d0d1e68283728627066c444424b8c2a352a0bcc34704ca05e417e833f05fe0c4c125826306de48cc0fc86eb08c2189c9f884630b2214421b7c24b02f211921a3c26502f20bfc17e83130496118431393f104c607c419f84630b2249ec1a385ba82f30c4c1b781790496099400386e50b7628dc91981f9239612c49a38bc319a10e661ac88ee82f30dbc189824b0dca001c2dd90e102f228dc22a8d5d06c20d7c04f801509be1094729800703e21644644851d06e634145164373a32640921b7c24b23590d1e37584648627092c90342d788ee12aa125c2650dee0bf419f82ff053a0dbc1cd82d9000e098c1ca89051a8a092c0f883730f46114c1078463162a312c36783470f121d8c5798b6f1669092e1ca8d4506de241413286f705fa0cfc17f829d07360b64003886504c6092c080803b0cca32e4630424b84ca0cb4482831104c6001c644934706260b5c112820f049607e43758b430b75092e5c38b15068a1e24579824b16690dce482826505fa0cfc17f800710ca098c0f8837301f602dc0cd8665197207821b9c311067e09941318c89268e313c16b8ee907310dbe27f857f0a860dcc7928d75257e16e42db855307361bdc13282ff05fa0a7419f86cd0c1a189c904845f06ce322491980150626121c9ab836e8eab2c544a88b4116022cec383c1ed10951bde22c86cb800e28da35cc1f9020919860be847e8c53074c04c8b8a8adb267c22f45258aea15cc2dc8617197619fc3e1440789fa135a003c265000d0f666448d40843713d4946910080df05143ea40078ada001c29284ff04361b9403785b71aea314493d8263043a168c88b86cd0cc246b430d8c89222e13fc2bf85431aea339495f80e9071611644f3917906ce00549ab8425095618a483f891d080e2b3c27983d9085e336a330c21b000e13fc6ba806f0b6e445c3344629927a2a541708a6c808b322488b9121008917ee4c481388a4b14942b6d209000d1496003869b24661a142ba857304361b9403785b7222e1b344398616889730345fe848d14090afe11d8faa84ef2ad456784971391086e10d833f00de001c2a98525246607e413186eb090e1a6c225927b257e118c27f8ce51aea15fc8b0868304ca48248ba92970a861834313919d268e322400a935704ee0afc1b7c6230ada18a41b7456d951624cc0f6856c84ef0b3c2fd862304ee0dbe54c8a9115262a3c3688b8884ef0dbc31482772696247485d8d7e8c5315b40f6893b126a35cc496456d8ada342c3278a7e86df2b1c1b78ae48c472bc44a18a9b15aa2b7c30fc2ed095117ee7738abb15722abc2ee891c88c7444c008846317d1149610d8007067e13fc6ba87c30c4e) (ReplayFast.packedGroup 6 0x320a5b3c34d04cd2a4e5b38a93170131861348c6098432b0c6108ae696ff2dfc5b348d191a22a92701c10501b2099a388c4f70e21253e51d894f145926de27f8eee834b15940d2454f8a9e26da548c20b267a2a426ffcd4d20cd2f165968bc516912dfe4f0849116fd321611e8e8e81e3070407844278aea15cc213833e98873b3c14c8e66867b0cf46424b4b892a2d2a61dcc43091e30ea6fecc6908fd04de0cb81369bf309a41324971881a2b920b2c62502c915762ae89709adf35bc5754de582f2088a6f1c39507d119ce3688672997b3a44936841293b32764531425784ae32f21bdc37b0f99315e085842b08612e4e88084f524f1254e384800b00d121f627a93c30a55077694e81dd0c8218ec43e4881a04e38fc1ee90608cb3122424a8c56867f0cfc32c454992a62e4a170c6d305c106660898198845f0f1c44040dd81ba08ba12dc54904b505d60ff81748b630fec2d84cb583a632d261ac1e72265300e27c8c028e1f0ce438746598dbe19622e7c2030b9d0b861fc8c3480df0b84037444f8d8e113a692d1df063234924a9c2ed12a5374e7358edd085a3b42102c02f040937365ed86cc94db2ba453682e51279230e05188c29b93028c5174485890a31926dccdb91659370e009910c84b7096c9ac4dbb98ce2dda6dcc8c507fe2d2238ec6330e3918862728621270535ce3598d729b6b16343654db3805e15da6d7ceb51db20f746ec47839116028c3c14da79e5e0efc73849d993b20bb44894d9f9baa052471e4c3183ce0ffc051910a97ef0f9c1f486b51b3d224644883ff07e630c2448cc1907f22fda447c891111d05de1c89026813305dc04c4c2f9b4e10bc2148f3080e7013c03940e3a1562e6c07148ed91f60fd447648f591ea0ffc1f98c2e91eb242c1f888f49b5b00c40178e669b57369c82c842d1e65369e79c905f08564192608c48d1821368e71e902507ba416a19ec33d04f5368637091828e4b03bc3924d9f839a132262cc45905fd212e262884a81c70fa41f380e31dd12fc62209158932b02443944897912e26541fc89aa8fe31fc455a490992120ffc62c40df81be2fc26ccc3730dfd363e7b390c09b1b115417f421f92d6087c43249df93be2d942488b748b6716cc4c74d89a7224c9a6c1d22115dd33f667e8499092e2aea67ec9cf092a26fa534ca69155626f467e89309443125424b8489144135fe24a849713f9319e6338b669afb05ec23f4a5194a20bf2633c48916fd09f613e930318cd229e51188a707f2282a6b9c6bb0d861b1c1324035806a09fa6b8d21d12d6319231ac7670c6a298a6a2c0410a1635126b7c499139122fe45f8ab48bdf15942f74b25811e2c926b6c24f0ee5353e2668d4ba1ce2fd2686cd0d0e99045608a8c628b3718cc279859a925b005444a48d391a624b2649cc93126512a65458a9d157224cc2298ab109522aba23dc44308f5332e34089e68a4b09a42924cbb833e12ca4f2c0bf017a0064665481b997626fc05088b0868f20e41a387f28bd317a440d47838f06279448b82e513e122fe1fe88b68c53076c3144887917e231c17688869a9303bc454492785a20e22182c943125a243c493830511091f2e3e58ab49a8b451c2944d4189f24ad41064d2d9c4e0a646f34d2b86ce00542ab4d1b98be107a4f7c295050e385a495c92b13dd34660088386830f13e40c342db85b649023e5c7cb116d34561e68ea49a0b3fdc80183c11ffd15a62b482089403022c876498d947228f42af8a2e8efb0f147fb42ef85de1df41054983931a223e44783f91305228650080a7014a2282500ca0101422392680c565128533f69c58aa884c705e413149e993d23aaa226c44d023533d61378ceb83f24542289d3cf0a25101e134840699d31bac8c74b7396e63f12672c6ed21c133561a88cdf0d9908be117825c8e7f161439f4513973e0e04680851305a9331e777937704b932ee05380a5113932e618d8b4699632ecc652d2f31cbd31962cf8c6499272ae41728a6a98f303bc4574c6581ca0972627c633098517860458ca2860b089c1824233849a099c18a82330bc208c2625c2210037004400d4c41862a097c92c4c3d84ce09bc06c825c986748741354c1d834e4e7a609c1f304dd2c5e1a8834f19be2c5c9ca90910d9a0b346604c0d86e60a0a2f8c1a7007300e46df813901f604044c445eb81160302267c5f1099e17aa3e3c0fb0f8d25ce18c8a4e925725cc4a082df125525ce175897297df405c14c828f1e3245947e3487f988235da16dc87f05b52f9e0458bdb84a24ea25c4cf91047a400a5b9c28f20092dbe63b8a66969f2d3c5294269867609a22d7c5610b5d2d5e71086711c492d3e49882dd14d12d0e1b9828096834af4893434198ee0f9a134c34104cf09a41334b1f96aa42aa58ec28d1fbd2c562dd90e127612c3e27a850b1b4d2c161f883ff11d92c061f88c1c95ef3b2c120906695e71b3c79b4a9387e22dca548c4fb20f929fe003857c923704bc096891a94e3099c8c7826e84d3001c1344a57821e00bc783448588de42aa0d2c0a70485067e0d2819f03c105f60be848494530ec42404a258346066c0f049ef94c629341728928925f12c441e437382320dca305c60b12650b6e49582db125d275627a91e7041126ce68d84e7219104769de85cb006b047408c803504f910d621a8a9c9337)) (q (ReplayFast.packedGroup 6 0x4684089811103e231347c38c87050e466c7cc8517072a4c8a04cc03d0a563d340ff8d1f193e013c08180fd1312008c04c81388c27466c7cc839517c90f6e207815d07b514ae29d8e051f463e94015804101d2142c27a839327ca019c14287050e16424c40992fd0a560ac431582df05f63e3a29dcfa51f46101407f8f991d0a0db44168fa68a730c3c7d243dba1f201aa187c3931f450ade01482990aed071e97c92a9261249441ed92948093012413540eb872613d402e803904d603a49f2828700922d9c48e40498a8a4d6408281f704cd00e60758f571fc63fa427a80491aa2385c0158393008200e474f80ef27f64dd464e8705047609042d190931f163fac72f84ff048a34941364039838e00e478541c781d63d5c6a88e1700823f8c7f4839309ea3c0c7e481c7050a142c1a68bf900920adc29492bb10120914849826d242e0ac417c86e5061e237c7f585bb047a4dec7c5430f9fd203ac7ab8fe31aa2385c0e384f50a160e4c15b8529007601047818fc9069a0a144049093242e0ac417c80491a6e115c4f242b79aa2385c0758f571fc63fa41c9802b008213d47818fc9069a01242d185a904da3fac12290a50eb2424c3cf870910124adca098fd2838f0e4c02084f51e06142c5d984bf09861d243a590930df2485c2948ca10c2616ac872414b8a863db2024cd511fd23f8c0e38fd3071a03ac7ab804901d2142c27a8e170056019c9f28c9d15821c1438585ab2126204c90b92f902960b7c15b41c79fd23f8c0e38037007a385c1c9830e838f3f8c7f481c70726101470b41c7838e1014187cf0b006203a40758f571fd2142c27a8e170082019c78187051f92424c7058212838f03a47f484f51fc603ac7ab8b611c2e00ac64e83950b524b6c7f540ed871e3c0a075cfe901da3f246a88e1709ea0c3c1268f8b048a03ac11e85371ad21d243ad8e8d04523a7c0048f9f00723c0c78540eb861e09347c58d511c2e03b47e480eb04763a7c01c8f0b055e0574149892881d70c3c1268f8b1aa2385c07684f5048a34e469a8d690e921d2c3ad86f910163f647cf8a2d038e289c15794031d3e3e3411484d10a5203ac1ca8fd2838f354470b830f049a3e2c1228d690e921d6c4058fd91f3e1d2c37c87510e1203b47e484f51a7234d41498f0b28063a7c7c6822909a214ec29c852b0a521b5c31782eb104203bc03540ed861e09347c580ed1d3e071c11e92091fd5071e0768d511c2e00ac27a830f049a3e2c1228d690e921d443a5875b0dea1c2437c880b038e3f4c62393130be24c2495b81eb23f9071e6a88e171f3e0e5451640ed9aa2385c27a830f049a3e2c12a82451a6e34e469a8f8d04763d2c3a4874b0eb61be474682291fd613447cf85290b4603ac2be8fd312d60b0c65f40eb9ad21d2437a802b09ea0d5c284804326260f742f8930924a203b407586d70b0a18440a381c71056201c8c68533001e1d1c3248e8e838f1f9c0e3807d0879311e27a8d690722311a2f8c4f50722010c687430f861e354470b430f9fd22e6c7e9830f1ad24c4c3a580e919550c3e13385f11d3e34dc11d8fa11f160c34187834f06a2098a655c6f919553e86120823b1fd6477c7c54cab9fd213d45cd8fd304d60e4465549618c3a25827cfc3931fc517c65b38fc91fd2327c70b84f51a6e2e6c7e9839100863c0c2f88f0a8073069c69b80389f2f0bc41b24f938e26437a746c245049a3a327c6c08100fe3f646358f8a9d1b34a47c54b8d81de2e32132c2651d193e0e36689e723fe440a7c0c063116115a627c85689a330d7c1b084db1a31325e27184dd23fe325a7becb471aca06ba7b5c97d03c1144e289921e99f700bc67d8f4a9ed313ec14a924504150a8632182a080c3498c8f680609187230c593444d889a07827b3c23b1f253d66882922d239d3d4e1c992ba81ef100407b4f5182de455a402c1ed0c220bb496c47ed880239022d9c2ed0b6503de0f580630db20bb490a80f6837b1844326840d244a1f843f187ed100a06f48984dcda4263732115c5370455397672e823d1cdd17b63a7881f0bda490c2df8fda9e9f0d3478d4d6f9ade2b3a4b7c335019225ba7a5c02f0411343e0158d0e9e93072424149f393fa3b8c4f94b419c8e05246ec421d8586087228acbe90a2926365a0898c9e4f019c8a292f89dc7126c24789f8941f123c46c8a0e96df15ec2a18b6e9cff41fc73f82411e8d39fe64c8ee31dc239fc5c68dde9e3f11648e54f019e3a3cd48cd8dec9dcf337c5e186cc8a1f143c98c412b9dce0e4c0954ee7a0720e3c72b4dab9c8a41a41c8902c985f30bc6d54b3da0d609047674b33967a0fc45994edda0c609047644b8d8b523272595c3911d61274e4e98b27091a2caa4bec4450235258e5c6897d0296258a761c50b04293b061208f789d772de45bd855f16c93a8e19282669d270c841334e8f89f24de45d34b4b96962cea746c615070d3a0e0f18e7291a3234455a4e819e1a3fd42168fee9cfb4d6c2ee8a649af70e0c6bd83808fab1f544de4e759b320aba58fcb1f1ae1203627885a9101a362a739d0611c7e466c8134e599ca240d48cd90769c7340ac721919b20cd38be11e8fb09c2b34f46f14e0d8a0208420efc4db03bd33c612a8cf09ae735cc2284a23a772288a705c24516cd11e623c80949c13340c12e8c6527652e062a788330722) (ReplayFast.packedGroup 6 0x9ec9d5827d0232321a076c04306e9037e02c83cb079a013406f902920c2416c1ca847106bd037e1e5809f072a40a202cc04d1d960f1c76c80591da602162388367002600544d94059810a39b476583c71db201647709097006e376c76584f908123adc02180ed25ce3aaa02cc0851cda00c476583c71db213e4026855305320164216846708de153c3ca87510e9e1c9c40f90c526164fe2042cecb078e3b64026803d22fe46548bd8ee1010a136c26e84711da63c1474d810f0356037c75b839b1a66376c755802b1e0e1db41588e7b21d2006c439822281bf0e548ca4099978a001c1f440918122037c1da404d80a20132042c285051e1f7c74d4051823601441de92730076364483491cb1aa2431c1c58395010a3cd40d48b0b0332044404c408586aa39048148043005613e41ac8f03200231f43a4875b0dea28047d6808504561bcc18081070212084c7ef8439050643fc15d8f7686ab28046a64229806231f492789530ea1046e02883bd07824182028c051208102be25983550d25014602683c7209e00ec0d68051273a3caa028c04d078e413c939905500a200ec6bc8361218e12cc2588453098e119c02c904908ea046c21181db013322249624059853213dc2df842d08361f4c3e48753105e17bc3ca4051877a0f1c82789fb077a3cac1e3904f00a208a404c8a6701d249cc82a84f71af203fc08088890d2638dc02c901f00860e3c14c80ed27ca3fe428a8f6e813349cc82a803b01ae06b409d8f2b053203040458099047a02bc4a24229877a0f1c8a7904e809b08a41e5804c84532cd4765401f803e08a2363c35b253d015e27c8056826f075409b448d891a3d4228ac6c70a291666370889a87d7014c1f5425780a6095a06ec59901b92fbe1428bee88f711ec44a4be58a02356a19dc33b19a92dbe0f88d5296c3114c65a4b49847a300a15cc2e505712c0637381f92795226e32d889a8b0300f42c0481b903626c46e488a893db2c0461f412b825636aa1c6c38d1fe20e3c711438d871a0e4c70c49a19ba62684019842b1dad2686214842f1cd123862148dee8f3f1b842298ccc8d2b13fc5b745e18da61a522b5d317169115161cd8aa521161e7a1eec4ff25bd0afe6ea823b1c0d0ade15f8ec8843f38bc8354213820e042c211905a83fb00ac0188dec836716a447040eb8a6a0ef41d181fd0f2e10048674081885a0ada019c0810066481c6fb408180660e6c6fb4057878a02045d381b30a6a0f141208cfb09263a3a024c9a10f5100ce7a2821f07ba3d1c109803302963cba019cf45009235a43a8871301d60f747a380571ce20e740198f3880933d1407583dd1e8e015c738805d042608ec77f824d00910dd6040802701de0dd494443dd80ae39c47a282411ad21d2c37c8f39042b0e4c027405780ae3d144f68f3880af3d1410a80eb00ae151210fc3931e71085651c821380963d1c0568df7000e084c73882411a923ce2109c0070426178477f42139e72012c7a38537015a37dc00385a3047a238445483f3146e5014518404b80964824738404b9e8a02b46fb85a301d63ce4077876f1e46145c02540ad800e15aa03ac0430056343c104885b07ba311c0f587490dae4a64a04405799da08f402b8efe80973d1402d807507160e4c0258df680eb01d411d87991dfd01d627a8f4b0ea21c4c03a803381363cbc6d38033015a03bc6fb407589fe07fc0818543029616e410f404f89ea16a41e590b3030900ce797839b009e038c03a8be5002600cc7918ec51ce20f5c77f823b163503ae7788f3901d6085410949ed8b5215169048f4684270e4c27a802b1ce2369c07783cb193a3d1c2d1814a81d700ac79c83931de2142c27a804100ba27b473880ef193a4f6c9ba80670b463bfc73f87050a8a424c1098245267603aa4f6cf39042b0e4c778850b09ea010467692091e8e16a48448f5310122044409824521261c243a98215188a2ecc6b482b1050a0b7411e8f1b1dfe3d3c17c937b13da19a25a0c28700712cae6ea8b2b1d952cd61e29040964b2d048368391205d0e861d08dc6875307540e681ae86eb1e5c37a804307ae0ea41ba40559a06319402a8e0894e7250c53982e515e11b0e35986bb0d863e0a560c26f04ce165412e48c5a1424bf21f4cb2d118a0fcc59a425b87ce096c1f441d79e3a10b4816413783a6075c6604113822604da288c007156a2a542888c20941b389c1478e1089ab0acc26a49a5800e2dba496c92114a9208600389b68efb2834801877d1d49202e374833b10ae0bcc73a479f800e2b9a385c70b26a626d2385c12727111ab618a8a848d2b161c2b081c48caf0c9c43c4649892a1ab2114c4ed12be037201fc009007e08a412291128c5f0e4c63c4613800e22ac0528a268a7f0e24592421d8d761acc0bc821c8a7718fc23040f98b7e31ba02bc24d01f2099c0298057069e330229cc695134a4afc93d853f252e14ae27e810313cd0bee17e832305f5116e49683668207150432b400b8016017c85f40998a76381429c80991f320e54081430f800e0492081c52b1e9a02645f28f988133040c14280430056026407480670e16204c7d284f5097a4be2081c0e923363e9204ccfa51f1e026477a852b1e9a03a422d8e05061e0f6a04ccf8f0a563d340748fa50132381408182850c25040e01e852b1e9a03a468f92190276))) (q (q (ReplayFast.packedGroup 6 0x441324209872a47720dbc23d1ad102c60158208805b00b401d9097042100b6108850106e200b201bc4a502f607d40d7402d90c60844058802d114a198c5d28bad031212ec25c8037036e114c50441b7974a2eb40c482110972114c89f8a03172e0f345ce840927ae052a01bc1890422140425d84b9141628641bc8b7d123e0d9c01b8bb51422160409687a10ea62ecc5d8402d914a00b45d28bad064e0c8424f81b70d4a12e4545834b0f1620c42508b9d04822cb458c84531651128610885d70d521a942a9857d0cea482c60a449f87860f345cb83dd173900b60c18ba5016200b410884bb169a2ed44528bad08122df45d887150f421e7463c87530fee35a40528211096e128424f866b08561fea452c211169a2ed4058840917622df427a80431e064b9c5d54863a2fe08423fdc86317291c566798c8f0b0312ec25c8db684232e441088ba500760d845d887150b0202c238ac4bb1aa20e545da8b7d114a50022c0c211183a2e92108cb9116062e742c08bad079a090410880b1085e1b160c4885505322eba108c6c5172a1c545be839504211c563628b950ce212ec3fd8bb1179a2ed22c0cb9116062e743628b95010a2e5c25d83a30f521d4c38a83c50d8a2e54017824110aa4364938858101611b166a88bb1013e2ed41c5839517061b145be4581850a060c2c047fb822e0f3425b8d6b2402060c14284a10ff643625e6c8a5170709046b44b6988ea254a581d1ad07162e441cd839517622ed45be8cf30f421d4c8bc940101611fee3a987fa948f46042be479b8f362c0c5b48565170526767128e1d0796373a20fd2ab083d1e0602690668e0b0f2c1de8ebe8d931aac8a483608d57027c36446a38c664a345e6466f957a2b3455788b5151e1a8c51946518d7a1e048534637a302181228dc24502c110663558636852326741488a1082c32b3c523893703da001c56886db146607e40b08aa108321e2c3c78831104e146c56a865107f62aba328c5610b5e316c8dc86a70dce449228dc00715a21b6c8c08aaf138619bc1d68acc883346a48cb8ad52302270a0b0ca47126e07b40038ad10db60ccc1a1845915a614749e0878d0f121cb43f1883b02c21c34643416188b21474569838b126e001c568887101d2146c28f8453159631bc25c8147264e489430885bf23560584021810b0052019c63c87050b0a1f243a388030ca210625d4cce317512f765c78bdc948f2a3c12f8a46990f114c5654c79a612010c9984c6f959624dc4028a8e8b4f169c81a4c6384aa09b2076cf0d1e2203b47874c5f84823972548d101152130267a182411cd9038600c921301c123b64768033051a00e2476c28f181114566fa85151bb908667798f151e26398410c8f0e82bf0e2c0af88ec91c344ec01988e11be11e7e4d0823b04821e7a3ddcbb300561eea3cfcefd1f7610ac7da466d8ffa1e7c336863313fe090418388f9200519b659e823b0cda3ec23cfcaf7047619b47d644078d2e101a134c2690f3d02be13480ae823709a408d4c0d84d23032361c2690d8517ee13485fa8a7f09a429f445b84d2116a226c2690899099613482648a7309a429c452b84d214aa58bc269162d31761348dcc8f8f09a43e34c5584d234aa629c2691dcd21ae134886a92fb09a44be4c4d84d233c2624c2691a5d279613489e483bb09a40ee484b84d2212a622c269197530861348d9888f709a423d411584d2045260fc2691995300e1348d1a913f09a444f4be584d22f92131c26904c522561348894968709a45a1499b84d2266a1b9c26906e5067e134819e96df09a45b74a2584d228922a3c2690a8d152e134854a97f309a465f44d784d2135a125c26904950c4e13483128d2709a43494be984d2329a1c2c26907092f761348d068cd309a43344bc584d2351a5d4c26918912e3e1348be88d0709a4341417584d205d2444c26911111c6e134871a967f09a45d4461584d218523e1c2690f85279e13489e68aaf09a42ab465584d2195237fc2690dfd2cd61348c62961709a462f4ac584d231724f6c26918a926ce1348c52933309a464347d184d21f424c4c2691899261613489888d9b09a436641e184d207824b4c269171d0e361c68cdc92a709a47b54949946a28e4518836b1475246e14a803291ff07ac8e648fb84aa099a473cfff20ca2204319906091cb25a400388e6918b17dc2ff84ec9187060c6908985123625623bcc73122ce1de2450d21d04cd096e90e877304b5085610a91e5174d211e120931287f309a41268cdf04ce0d3c1a8813704c50c0e91d8679108e048c3bf8303055d057e0af8c1f08022f2a0afc3f907ee2f72078c1e703261cdc39c872d02a603c40af489b8b7e10b4085930490e7272c0508a38905f228446189b08fbf23fc47d855f11c91ece24887b28fa7142c462479593da2ff2111c22327e904be49b890f025e24a207cc74f103e03e2108c21109be492a2aec299045115262a4855d133104c608481308ecb11049534701873636522f7c63325f117a6372918e8b4f3c840c48eb8843314f410c8701167d14560c48e5087df001c49f43e9878a435a1bac4f30b4e18c42f484cc86ab360c55541e983d24b5213ed04520d60f14767427b8722010c793413386ae04ca115c96923021562111c3ef1291084e9ca833a83532b1452489cb15de1d94541411b800e) (ReplayFast.packedGroup 6 0x3112024c24107461ea43a9804910aa3cea25cc7e7097103ae79880eb20bd0f8682c83cd1d8d0cfe1c980ef11b503ae12086c481bf0e5420491cb06be0d8404f884d232a354483f84db09de00440098449070e111c22080df01d60cfc2d483e1042a19ca1f0ced113420f1c5de433f81d60cfc6eb804f974e4794027433f8b52085476b8e6928020a643a58b0f0df239e429484d1067e08f43cc8e88867f438c2b483e10e0903ae7698e4904820cfa06fc39506c200441af84db070e11048ca8d51239641fc04f84090cfa0e5404f8d5106c200441af84db070e11042238449109a0f5400a801309be13bc8ca91cb20fe10241b4868101be3b4c724824101de1c9407580031f6641240c1877304a2212c34984b28d030f541c985a91bae37bc3aa8241079603ac6a78e3507c319ac1ef83e11096311233ec67d1da63cec8368e4920e6090407782990e2119f61c985a91bae19ce7238e4d04820f2c0c34657819617da17bc2f705fd18f614a8b408c2f3be411e8f408c2b260c447899707e62262309c03b2815165e0158e4288eb340449244718d921aac1b0835f08e211d400a84df26ad113e3e28bd6880b13e41208cfa86db1da42ba40ed9e2203460688e6124120344730803b0b2e0d82068cf1701a2379c4168f19080a0db478640d19e2e034410a8f1881a3184c1c980ef004e13fc0768f0f0ede03442a188391e1a3b944b5851719b2113a309c5a30b523c64076814b1e1d03b627a839301de0e741df872501da3bcc4108395115d16c634486cc8b2f3c4478c839b1bce3c5c2d482151cc200ec2cb83951e19165e623876f047a03a48968ef28a7b052c1ee82818b7208420a6c307168e022c6af84e70fee0a049438b43002a05344448c0e836714f411e83bd0365160614286050ece04ec019434589360d146aa456b8c7a12842f985f912bd157610c8d2c82eb15ac590405b8a2e016c0ba444f89fe052c08187c2867f03bc27c8f4b10b61d440048f92861b0fcc59b894d05da2c4a0b9c1730c2d0b6e18682d90d5e2584192832705b50c36192865682cb165436f806d02ca0cfa04bc50b0d4501568558055012e31745aa830d089d155e279855c8aa310a469f4513957a2a3456389350c3e2afa276c959128a158c4ae412f8e1604ba22ec34d053a2f4220dc4f918fa19c468643b9850e1db20e8c557112a110c0e843b1855e0c6c37f431f9d5203bc7ff42438062090a180ce450ce2390a13fc429085600ca121cc7d0ea21c9c3a487c9053215dc20d849321890866149891a84070b340f041d187621b320dcc2870b2e2fd2090c6a5166a00743fb837281e7460453280f314c2289c2b281b91156098451f80c90c2624a49058487094a296452e81bd14a611640908a62837b0ff447f8721268103ce8c08a65037222ac1ff855f144e029407987190f564d0452c40f3a30229942af81b911560ffc2d18929014a15f4079806314a61164531860514b239f483541b9800e29840dc918114ca289c4c686d304be28fc41e8587090e071418b8a4e837306f412f81b9147d06f61d68a5d04be28fc0038a61136a05bc2488a27014e158c49481e503221ce43b08243044e25ca0dcc00714c2161c51389b514ca126c0038a610da624a40538a590e1616c45a98a5308b24d3a0aac7350b010486326866b08a6296c52c8e7d0c2206e433941199446281200fc6990d1a007c8c1811908ca172c00f868d0d32460c08c830104060864340845d0c4e12844af8c7702aa001c1528643133e144c391817902420c7c2124119803e08642e582a5250e1a343408203037a222407d82c702321ed40e8826702ca19f440b91ee837b172c152827f03790ca612f832884ff007c18c839b268e1a3410c868104fe314432188fb133d0c7e88a9198860317e4232401f8d2e007a10cc21904ff0a942e591ee84330a94932831924be172c13f84ed0d2e0c1c2a88d77003a0c7c18086991eb244143ae868113ce24441dc82188aa30a94932831905b513b62e582a522524a1c34b88890f410ba62e582a50c0d007e15285cb003e06f60de82808577248c48b82e91225007e00f81bd802a425a00fc5cb054a09fc00f82a506320c1c28085cb250e1a643468681040606f415d826d02ca319435484ed18a215449b18c688577140415286990d1a1a042e5820322c2314464b8864837b0c640de401f8632140400f81bd85760b24163879c803f0c64280868d0d02172c101801f1006185431281bd0a31200e10185cb0a0213b4340868d003e0a9418c869904da45846288c96803f059400f47a18f420c643468a708f43172c15287a1258a0a023fdc17922250ee62e58203107e0ee23fbc24f04611e862e583270d5e47ba3cec5cb0406128416a916118c51d0e61e826504cd1d0607d8b6e8e2b20e48b0470fa12e005495346af8d0217cc2fc89e71d461aa641c895e8d4b09449ca41bda2c209b20d7c1d50d3206ba016c02d0379185e016896e8bff00b438745f7805a1d0a2c0c02d0e8115d601686ae897700b442944b9805a201a25bc02d1005128634686810d99127e2fb85ff18ed0de657d8af886e30e6c8ca4363971e0882132cc4d05f908462db82110aea20e42a18bf90c2e1a146fc869b04ca4f5c22f42658aea20e42a186851bf21a6c1da8d8f003a2252108c6850aea150c41c839506c6)) (q (ReplayFast.packedGroup 6 0x24142c994050fa1046648384550b32046408f85dd027e0ff41fd890a827f23a42008c16823f1f7c20083fd17fd046608c88e90802306208cc3fd07f62432080c01508461094009838b11ca0ed422a859901fe057c47185dd112224341fd88ea81ff0054212890519d24eb407f84c716d103fe7a491e081bf052c7b083e6816b11f423f407f8d6a1322026ce3f02ee418201ac04d20ed008e06880510076425c00881a700fe06b41a6875f2396008c01a8007016a1bf413382451072053c6d2841f08b205840928c2e806b03443af91cb0076014403f81db035a068c84b8011210600d426f897d01be482c5a240df869a037c4f2845705f9037e90f8dc08187014406180b5007601fc0ed81a3034e425c841803509be138418d82af17163032061c03b00a201fc0d39097225a4b24841803509be0c6c15780c305050346028803b034e068c03f81db2106354484b84dd09be138401a831b055e2d1c1b9828302a2050c061c1db06420abc1638ac081773ccc7ff90591c7e41842cd906480a300ec02880c30175014607f805081531b341858b34810f0494664823480a3014401d9097023d014601d85eb017e03fc080805123960304229883d0992368435891c727464bdc630813f02ad014614280c1004600440748e830046004437e911d020203ec003803b0bd6030408c86fb2412425c06881e310d61e5447081291df23d0479f81b31e5100d608f81a7023e008c84184dd2212138426f84ef241203048e5838b007600440cd81a300fe076c4a98de3006a014404380a920f60a647a040a981be0d4c0548b270132482c59940df80fe086466d8199069a02a462c80988153185c11e82991f79021e0cd81a300fe076c4a981832212021c1e380a911c209fc10c80eb0332037c645904c83332d1c0458bb7029a2f6c18b8b8b11da19a417c40eb84fe41cc2178f3a81bf14d40d98303101a17947db40a9878e44241a98bfb17da02a423483d7060640c2054c3c7164e08f46d44087810e02a406f8f2d0532415a06fc46907762fea043c27f01bd014684184dd221213bc904803b010e23840288c6704fe4604905879b01bf41d42178f3c80a300ac54887490e961bd437c80df14aa0ef40288d8b2039021e0c1910906a62d945ba8afd16da021c30b839f268a411a01ac07f221230bc1a98035259203ac15e808796ea2d946dd848f23022dea01ac07f03b6068c00380b502c22e2c122803519923a8c043411fa106137c90480c1004600ec00885eb01a204ec8e380bf25ee222407486fd023e30bc07589df1ce5047e003811f1b42078c04c8a930df604640938616823f001c198883d0249037e8289035213e41da068d08309be107c2128445258a047c44440c1804600ec00890972106482486381ad095a066425884c7018202fc01d80e9000e034463092f701d63c0471c891109da27744f140d189b600ec2f58c612746037a060c023035a12b426391cb08b2114c258803b033217ac84184dd09b6425c008914f0dfa318406093a30712034406fc0d701bd034600382c50d261684122825f02c221e417f80d110c2348c1f88512858b001c16282cb125a0e3e10c88ec870f38ec1eb8e3086a744b428d92a2860738ac80d81b31f39021e5b28b6d16f23aec8218b748047021c0d6802283531f2c34787f082fb0d4c378408d97fa24242af8c3e804702fc01d8087196e021c01d90972106066497b810101f6138486391cb1112254c0be8b8f004602344d3872f16c20eb40ab82c1058e0abc197417d810e040486380fb12a6222400380e9007617ac84184e12412425c24391cb0022461c9d18e15134e05f439783ad0d7a09741978b67050a263471c833f03520de44df8a79157624cc0bf81e506050de61f88ac914f61784522433f946228e41f88a2e833304e40cc8dbf0222222205ecab501132bac24a8ace810f02240bd803b0022420c90484df09c20cfc30980bd184e19848d38087120a304c4a9433f82f603ec08080b512a634243db8dfc811300ec5cc80bf01824e8c69e80fb0202022466986610ba2254a189c7cd1bf90af681f8a4306f108d65bf8e7281d7332415e86ca81bf001c1918c3d0442472416382ae815f0e441c78f34815740cc83883911c9502a683a8f3d20e2392c84a8299201610c408381091fca0a7415e407f8626068c44f4049809227cc2498491179101265e08ee317c500461ca91cb072a037c02480ab06c23544008801306be027c42691ad09b641c41c38447015201fc2c989050fa102a67258ed5233a417419f83bf20960f7c425407f81be102402480ab072a46b404f907520e2354472591951e7a50043a887131daa21341b0802501d63ed411d807f074603a40548183015e3224659859f0a1d03ae1ca84090092037c6a883610026027c8d6835f09ba465479e907520e2392ca008749212603ac11a43a386924172075c245049a397c7bf40ab872a46b41ca919501be012420480eb074641d405592071c9502ae27d8ed5005e3cf42178189053231f42188751001a1c4c82e80ef079202aa1d1c395013d03ae06f8049072a027c83740df872a110468c4049872a481c204839501be472c04f884d07aa0d7c26d836100220e1c220905f088e1124009919520fe3b1c024903d07560f7c075884b074503ae76383e1185e03ac82c43a38d26) (ReplayFast.packedGroup 6 0x2a645768ad303762bc44a081ed1572157c24a88691ee106ee54c80dd15da2ba48c089cd232e1e4439d8ab9092e250499f80a7147503d606e8aed01ea0eac55440f5837627345698941025203d406e81bb042625044e68ad302522a6457691970f221cec18e8a851572125c8b441bb9532037457686db15d246044a08af115a607b41a5878b106206ec18d8a850c922ae20ddcae915a6250454c8a630e0e114c56e415f9e7a16a479d4153881a2b7206ecae901ba27348c08af115722a6400388bb03de28ec2b28bd31a2e2b9206ec0dd147503d643c82ff02bd03760c1800711762a6457480a106122bc455c80bf15a6125c1a28941267e1cdc39987350fc61fac3c588250d3e1a8407a83f3158e114c56e8147091a10fc572836901b903d60f7849701424cfc39a878b104a1ce40a98ae91d9203d425181bb0382114c572837d15b90d1654c818315722b4c24b8007017e0c2457888bb01422ba455483fd1d92099c34d8ce88613001c45d8ab903de46a43c588310f221eb439d80a10d7e15941a2849b23b619ec38f922918fa192c1f987490f2e0ddc1e8421395e22a644e68aed06122aa44a0821307260eae1fd8ab8872735543c788270b5e28ea184caf1139a0e4c5748af1153227346aa87910e7625041cd81f915e22734569849906110e4e5768a99117638b455c4309a67e026c7014213939a2a645788aed155207b421a83fb0936157c43491ba837f24fc45c8063154d067e9e98a5282ff28845078a1481ff26fc1c98c11180103ae4df813b01d500661188655002600646739346805b2abc55a80ff126600b40558ab90dd6012c01184530b760c448c78ab10b1e187c54581fb145e275c1fc8bc318ba4cec49340ff9aa22ad43758011000e012c54e836106be1aac009940509be2c5407f402d800e00b40bf85930f9505fe02585bb0dda0044450802d000e1f2a016c00702022a7402586eb0b76163c2c88ce9280a24141888839000e02ac229802d03aa07340ed93ad266a0fac8f0836701220b5424384df26ae2ae44998aaf15622acc53586110c3e06fc20682e50c322a2c53c8317137d00b6229804b0dd616ec2c180ab042646049058d17090e067c55c893315762abc5588ab302fe00b2109c04b19d20c446a88023015626fc1338213069e0e1a109c3090c160c541098a2f05f624ca184c30901d90e1e01e85fa8613230c18a82131aee252c0948b2685f720cc6bb815d023d02ae055845915690b2e2718547082503ae46180ec81572ad43319195002211543739207013e0d8432388570f7a0054306861d0156121c238897712c62efc5de843d0fc21f5c2198129025a26fc1d88b62815711541b0801506be137c21186630dce191c30e87bd10ae027c9038023232a0b2c008862b00964d7c05582fb16322c941c380eb06120ec424089d281d725645b28b6b1342238424c80eb00c61f621c3c285067a18e2055d07520e2402c0559033052a4c7a17dc2411d4e3acc7698dd7134239a41c89094856f3b1c6d1824120b9052e5978b29164e052c58841b38b6e1f0c28c810281bb128c9eb404b8366037400391ad0b7216dc27f8281056e20b4011801122f20d9c203801300960d340d482d9071612a2025c68f000e28bc3e58aad15722abc22989331562187c54582611426443455d85dd009624740ae8386856f037400391ad09fe06cc140801108b206a20d9c0dd107216dc27f81b3056e15cc6ba8b671892344417d42b7836603748d685b709fe15fc2a0866905b20d341c584a9156906ce06e88390b7216dc27f917906ce005455781b30ae635d434d86971bf2225461741b381ba46b427f8367002a004c8419179107216e42db83dd0afe49ec2a081d10366279c20341b3955e28bc3658c2f14aa335c15784590cda2ae20a5c61f129502be0578f1c81bb03742be886f18521a540438ab715162ab4499858503da154c34d8f711b42049206ec86f09fe4a6c081814b0af615f44db826b04de42ac0d980dd198e328c0ea8a2f11de1a6c1928a130906112c15b40b9811602e200ec01d01162dc21d1c4fb09f241aa1cfc50105410e4e24c849317f50e2649182e713e10b4e76d823b1f75045635d8d2705a60a8c08a43738dde07ec8be84c886a718f45b9430b9a12006c64a430380563544165919522f24c3c0178dd507aa18ac1c58ddb0b520c0c37a909d072a3742181c38b1012132a165cd5120fd0b1e28085cb0e290a062a1857f050215ea162c51b04cd0af630e84768507229c094889684ff19c474740f981f231f2125cd152005046e15285cb003e182207ec2950c664c7a043c34d03ee284c19183250d2e021c07e8545167e1b2c52f4087869a0c8c18c8325142607dc12f81b30dc6046c043423589d213842bd411b869a030a043c6970d3603a46448105268e26548c28235023604ec0088086846b2e7c2b641b38dc606cc12f81f7064a1a140bc87fb04c646bc9d18c8883670d3434b832322f2284c6da8a5e834719fc2d84021855200820cdc0a3014a26c20ccc16f02aa4f420bbc4ff1349057e09d80ec82a319441254143804e13c41c98b8c827f065c0d081e0812b443c04a83b313a221040f0412b953a3e04499411f98be397411d8efc82330f2c02c41019aa200441c5866306c21aac1af91ad0256005426e84df1c1e108c21281010232)))) (q (q (q (ReplayFast.packedGroup 6 0x78c06286d906863e144e59393156d078e22c920703f20d0c78f8e02839707b46c492d4837b28e41fa8a3083030904642417f8eda00e20bbcb9f14d9059e27c8eea829f23448ce8222810f021c0038c24810f001c11a857d01ae1a6c6d08c29010e1b749f187bd029e13742a189a5265634ec0b381e322f2035c34d8da10736001c09280ba82cf001c2be869b073648248bc83d8829f035c003857d046a021c94d84ff1751021e0038c290afa1a6c6d081770aa6021c28840d7869a29fc34286911042001c0a780d70e8629fc0a780d70d0a19a20a7ca7f0d0a0bdc0038f60825723640bf40f187020e0c2728cc281cf0c8c49540e5829e2222064c49b0f6102fe1a7826c815b07ec377805580aa487200dc0ad003620f40d581fb000e453c37783170642460405f84590c6e031431a80330fea03cc0de8121019224dc492888506fa250a064c2eb025a247451940bf803620f40d58321000e198c05f812b0aba295205fc01b064203cc41e81ab03f6001c8a786ef062e1b2c2ae87bf017e048410c91ad01b902fe00380c90c5e32a200dc1fb0dde132400380bf0b46006c18c869b064604ec008818100da0394352812f023d006e0fd82610dde0d0c25880f1065e0a1424380070302059c874801b070e45e487080e68303001c40d4167800e02fc83f8011005a168c0b38011017e06047338e631cda04042848b9283030604755815d060a24920c0c4f522021d2c37c81811d420e34954418189ea0574177890f110a250c23a88d282cf001c2d18dc71baa373c6ed8dd10202142427a81ba81e307ec00380bf04c21bbc18a8667030204ec131907f103604bc6e380070b4603b47338e5b1cda040427a8b0f01260b746a240e59222371c7318c471cd90226050806301e101de03b8089064a01dc0449181159e01dc044918109122a54570865b02f625d4072800703e22b9c49e8a3704ce158c0f680d903c2072c0b386dd0d9a160c58481251ee1059e49e8a95018a187c2228ad881cb460449e82db094e25d432d826f04ce1b7c2ca832714be0bdc09680ed022e11ea044c16700ee0224072848703df482c13741678d6e02220a0c2eb0189039605e8487107a03940a08167092a0b120b3c83d000e0d54229862281cb121c03b81f101ca2124062414180ee07c4243884881cb121c41e80070c56039424a816115a224dc547851d0b0e157c4b640e5890e20f40038aef12862a6c0728adf0282114c555414187f616ca072c61115ad01de03b8cfd1386126c56a407780ee125c5678077092e124407280f7159903962488497090e2b341d689371072196c370845308b22b2c062814702ce2af441e865f09922a3c1d781c9039a1b649b6814103de296420588c5244a03943f48ad10f26465a0b3c459116a4fa41f980cb018a2a3c36c8717146501de4e489c30912271c03b845901ed01de4e189c9090e031403b89bd121e114c4e2883d0c3e26ea03bc9c9138612244e38077121d03de33191ad0b3101de4e1838b075a22746b183fd01ee272c40d80bf00ed03de06286d7186e03dc0b389bb064626d203bc0070716018c03b8dd486fb179405282191d5d0dee1cd837783f2380a1a5cc8d08dd0b4e169823d04823a2a1a2d06b208a0c24767433d906212ea0a1cf5f1c4e405c80a814320090ce625a8eb686130f142024087800e021a121c429048506be0e681ae85eb13cc2f742e1849a2c5a0f7c4db03dd0076009801c859300ec500408f811e1fda144c50126c504de0e481368383076c0e0426985ea202a11fc45904d1018611f8060842713ac65e41ef89ca0dea0e5c5cd089907060e5897c82e716e42db8b0b084a05cc44a40a9867a0b2405441bd806600e414488ec837749e42074199907213f493d857f0a564b3a0b9c47302a7110c3e140f5917e2a92072c6df04221a7206ec34d1aed03261a6863d1815016602c8ede818b2b4c4a08ab9147603745768563018a2aa41fd80c9139a029c24b83d302521ebc39e819281bb28ec06489cd000e22ec55c80a7018a2aa41fe80bf128201dc6b08dd481932ae40628aa914762ba406e918112822bc42b280e515da001c13088bb1496029406481bd15a5039651d8ab915d246045788565018a2aa42d1857d1aa2034e0088e0e818b2ae451d8ae901ba0314525826115da034c578856104be22ec0fd86ef014a0ffc2be80f5139a250456981eb05c22b1c072859f08a625a46ae8add12e2417207ac0d301ba031452582610afa097c45d8aed07fe28ec0528af10ac2060c9cb40d395d203749f48ae901ba2ae40628a4b04c22bb412f88bb07fe460405f8a3b0ac627340538ad303f61bbc57280d3158e19dc22981531d8d034e1ff858501961ecc34f8c30818b28ec57480dd067205cc45d883d0736114c4a0848715a62b740a3819915e246049f489cd15722b9405381e502de103407a93d1018a034c39b86b9158e1f8c37e83690875066655c8a3b15d203740b988bb107a121c0038aed0bc22a14369866b15a625040cc84a5139a04a45a98315269d066618b892e82e70ce451d8ae901ba03248688aed08a62b745698941157220f40a381eb014a121c07a8af10332273468b8ae50c9a0c5c0b98a84833328ec4a08ad301ba060c09485ff0b0205b43568a6281eb0374574883d090e46049f489cd03322b9206ec0dd01ea) (ReplayFast.packedGroup 6 0x21d451242db84ce069637681a4850315344f392ce84930db41244211855242f20d8c2411c8505260a483cb0792403a0a4cead078e3aa2081c293050e3c2206fc39501e102ee1ca8aa080bf035c0118011105a017c8d69175071600940818d9f0176012c29e83bf029238d205dcddf1b9e376c07e8dd080bf040c05d91790096004427f91ad00be0a04108405f802245e405d84ff06ce004c00b802301be06c4140805e8423021c51988a903a20ffc1f98a390d1e28c20e8d06920b610b479a41b189fe035c4db8f2511f23b145ed910d0a4a06c4213826112aa1a6c806405fa35a008c8bc80bb010e012c27f80d705de3bb4677869b1aea335c22c801b08a6017c06285dd0c45037e27f804b05020bb205dc2db020600ac8bc804b0022008c06b91ad0716021c0e885a301be084405d83ff07e231e205dc103105a45e406b8cef017508462d1857d0cd6035c10886cb205a40940eb85768423021c2d1857d01ae2c142c68e8108b2284c10841d189ea00ac0e88153060a03b47fa8fef1d023a843e08183105d0c16015821922021d2c37c84cb067218cc07783db0065074627a86cb22021d2c37c92a909963fb4319902c82a74aa4656880907e61dea081c4ff06ce005400b81d1060a4afc93d84230206054a182c1d109fe0d9c00b80150dbe15cc2db8c55112a196c6fc41d189fe0d9c00b80150afa4a6c7b0869103a10c061c887ba85df0bb476c900d1e7e3ee4836907902ba08ec8a042ed85da0f0c7698e6d04863b82176d0551e56090c82441d783ae4092173c55f1355038609d80e08577276415d82eb07110b76758902b078a406214dc81506950a567218241047a4c1c6ea4271a0062e24120808b1d4909969d28129025a2782131cd7308bd08760ea81cd1322120210bcf6300d1084647a861507e20ffc17688d483d32fcc3d241ada1ce0832093c7b91056463202fc12715aa168c5478937116a017c0d6806303d621c4569851d25aa1e343c987e31076321c36a83330e1a4c9c402861109e64aa428485d910121be437a874710021fbc2c48574824f168c54781ad00c624dc335918113861164569851d0db207a43c687e31076114c565870d264e20149128b51024d06ce14c8b0e8347440c0d1417d9ef641a46588e4481e311040784173998a3b3a097c64502f9035e06b826281c318d4097803281af0d3413286eb04ce035c855821107b9035e06b8265107205cc10b80e109fe14ec0d940e184ca035c3758173042e0e141c080e113d9085e22a845d1b1905ce13286eb0b6e087427f8d7482cb342c4fc40d7869a0994131817301ae05948f040d7839a099422c82fd04c61bac0b984ff01ae20e42db82671582085c081821c82e713fc777826508b205cc17f84ff06ce3c940098efa82e709846e1917482cb099406b9175002a004c02584ff08b20bf4375839508a620e416c85530b6e099c0b98683243a183435d82c30c4a1ca40b28ac103aa104c06286230eee19ba132c27104c508763668669043a09841324271852a168c138829b105a0b141428e3f20c22ecc27a874b0df20044026d061009a4aa481342db80ee012a162c07715690a6e3e785b709fe19a431f85410b6e2fe42bf42958b6e0a52070c0e116cd0a56162869b0b720f7427f82950d06150430d829a858b1a6c2dc84d907ba13fc14a86830a82189c14dc45b19ad0a5627f857e84e32d9c06b80f5072a48743e54263869a035c1374235800e291a113c08711bd03d607a800711a1088e09d888301d9078e9a68266837f0c0471f41ad9542018e45a8063126d06965ed85ba82c70a9489e400f9d2a003c7f041458d5e1c6a079c0f314a902260d6893f15a2022453781450166298416e81a5117207ac3958ab6811306b456880b314c2179449f812d034a22e40f58089152e1b5439882e70f1a1dd414d827102c6031417f936921962b6a0b1c1a515a224fc0d680b314c2022454b87310f1a1cb41738ae7025a11640df8162811306b4573808913960c5c541864f01662984335893f15a22adc4c687da816702cc19081e283cf1264050933e835b02cc57781ad03c7272c0448ae6835b0694615412789e64fe440792a881670694137408995a206b40628183034a22e443981e701122bbc36884990bba0d74541893f035a0c54093408995a206b40c181a5117221cc51c8ab700ee02245538453127e2b6c094814701660c8c3ff408980ee069404488b8835b069445c8a39156e2b4403b8459154e022649f81290111049e5308127030616020d2c1e3152e28e412f8a4907de06b44e581e504462bbc55b857d131a01dc05381a5062a1e1454141a580ee088c57781ad1396078c54b83ef14c20e9c91787390e761d8442781a50cf608941478295069a3f1c43f80ec835b078c54b8317150628e4111825f1492089c11a81ad0afa496455b898d00ee3eea11ac1e3152e0c5c5418a3904be29241138223069a0c8453081f700322adc2be898d00ee3e547dd81ab05263bf2111cae703c62a5c1918a6114720fbc8c0883d13962adc12f93e9090e2924571922f0e660c643bf91b11505078e56883ef06862b9c0f180c51f0a088c8c08aef046a298417f812d0ef203b402e81a706ed08d6111823506362a0a11acae703c60314111918115de17741f783431f0a07b4327849d00ee2ada111c3ef15ce)) (q (ReplayFast.packedGroup 6 0x163409cc83909fe284c37091ad26ee30a42bd929b1dde45e402f85390a8208fc09c84c90b9e0734560413980be04e4612413d9a86344a09cc83909fe16dc0cc80d714ea15cc0d140b5816a49b422a92a682673b7444041178146276a089c4fb02cd044658e8f3481f313cc2df835b0532500404080f90e9215549b3410f89e610b408585bf05325004040855701f21d243a586d102b218b43e486f90806105c294864d087e141425c410d80ba004416e80b1810a1aaa048d1ad010a390c1e28e3280fb40ac5cd8f7880f335448ce4075827603b4132829080cf08b462e40578c66031201cc53f18b9008618c831d05ed003e29180c4801b27d49c98bca8013153c419919b190500160878274800300048ca40039aca275a000c001000a45fc1549219020e04ec0d38c23072a34cc14f852f0e02035c16c838b007a048c0048e45205a41a40b3800300e9002606b800902e60a3c7ee800f1fc219c47478b490a62326c7c44009872a035c1c580091c7a06fc71f8dd5085236ca004c0d70746083c0158a910ea21d3c384881f001a010c004929521f63f7c830905b03d63c1c15c8550801b40ac813807d2049002601584bd263d00168bc800122fe0e541cd838b007a001414282a3183a00347229005205a41a40b3906b00723b3c59e800900562ecc8cd850910fa0b943a487510e9606e437a87090df2417c0e392d303060c22006d17f000a30741518285072a0e6c1c5803d0246003401089d71352015a030c1b11ba9015e64d8845063643a2010c3a3041e081c3a487510e961bd43b587090df2008443e87fd0c6600bc8018e1d1f8a3fb495993130b8207ac15c83990b6a071a010d0671c8240a47ef802b06ae17043a383990a6e41046358fac801b0e8c15182850a06134c0068021040e239c3a481ab0ed604e408380610a12015c7ef40618272041c7e6805784e60ac4625402195ee14246c9902a801b003457b89d70a1209343b9902b2032015c758400d89a20e8c14281ff040e1d243a5876b0df2018400681070272060c0d08321064e31fc0338021040a3b2c6ea82f51d61019e24381ef16950186269850305460a14030824b001e09cc1588c4b06420c9c03884591695018628184d105460a1401080610562312c0cb81a106422e3c4d9807104a6115c5f4406180c2390c9da8fe080c313e43388d4b0add0086801900504fe3a92004ce45205a0c048344005a2fe0e54002803d24a614bc09d921918464a448be81a102222624004845f107a460426486b30d82255431a90048013487c22886b30d76094c6f24005807a494c09d921902260684088836522f6136c1b14003967a087c0d387c700f1000601e8001000600147bb8f5b1ef614045a68e0d055a08241538dfb0716350c7aa828710ce130c361862b05a224aa002d195072a000c01e800520d240048148501055a1724153905b07723f7a002c39507360e2c00184f5000a3914816804100560024142817d21f643445874009a00a14bc929905f06a605fa002c3950736000c01e8501055a172415380051c7a387470983b91c510016280803d054e0ab42858003072a0e2c091802b000a002401089d5018a18ec320813b184642f462e814513ad008615684f5024618ac16f92cd0c0e3fb434b868d0b8a01d45c4827118b9002601582ad0a1613d41ca838b0fa6485c315875921264b3438487490d2e1a3410b8d9d17ca0bac5c4827117b5001601580410a1613d443384c3097e43ec58786c30dae07ac16889151499000e15480d7027648640c181a7131245fc0018d6d0689000e14f82a90a5e035c6a8917f1c8a3dec8358fb10a6e41a482f89ad09f2142c0db835b2445000600082a9007a0a7c699813b027a044c4c4803d027a041c09d81a7004214bc06b800320ba418c7f08ecd08520a3c01783051e0e18ac15882f9107a2dda001c4fb007a04f408381830a5e00147b9905b1b0e3f6c76390590b820a3c01783cd174e090433882051e0e1d2400181871d1e01841ba8009056a424c2d285330aea42943b49136800b308c297800500ce3d5473b8f75051e00bc03ec4291921019e2df803d06e246541b3801118d20e2c26e829b07c60edc4eb821d06161aec0e7862b06062204086842901623902002c1830bae35f4002830902e63b24234842916e900167ea903f051e10a450f8b648003000415192528003008c2eb80010a5e0d4c0028fdf1eaa3f1474a8fdb09e618cc285802f06b616fc6f48f690d46082c1c587491ace1d1c2aa8fe0800b175c1a9852f000a019c75240058a5e0a2c03e863314c6240c0028e7700cf00bc033919480fb3ddc765905b0566295a002c28b03b10006142807d000200bc7528e771d2a3b2c15980050eae3b0a03ec4fb050a082c3a586f900fa3f7c7aa8fc50e3a0e2c8ca407d850a00f48ca8067022e45ec26e84df09c213fc8a581c1173e115c22980c525a606ac190813f156a457c0488d0480cf13ec10587510e121d243b5838b07360bbc1ca8f63042e019c0f5807d02663ddc616905a8267350c627407d8b8213ec10587490ed6424c37a8f5b1fda3a947fe90011bd204cc6de8c6d0a5a23cc03e862d0c62194c37b430589f617b410542ef9c3a37ec70984d51c7902c627b85e7106a1d4c05842ed84a6095412680d713ae0d3401d8b4523f624142f4806d1aae) (ReplayFast.packedGroup 6 0x9a023c54907e6222a00ec6eb02fa4382005c00b008e013400e817d20ce084479a8dff17ce1fcc03684f9000e168c8a78613017241843c09041030614d420d9069010614049368c5720b501766d8906a809b01a4023c01d001605f457b8047003a002c0be83111bfe40045f3808b0fe60694421803b08ed011e00e800b02fa0fe46ff40298dbe009e003817d14e1007600e8027003628da013c26116cd0076133817d004d002e00e817d0016009e6748a36803b002c0328027000e08f4309801d049a49cc02e401d800e002c0328595003a328a005c001004605f401489d71aa2009c2d1807300160e8462380111e39002e0118005004e01cc1e685a302fa13d401489d71e961d3440c83e90e961be43a4875b005e354403d856900d6255c69483350c9e002c7198e3f010a38f41ad810b008e033c04f838b026a14a426585050a0e1b44124400b804605f401489d700e6168c623800b00220e2c0118005004e0f340be84f50052275c7a5874b0df235442d182dd01620132005c023001501ae011817d0052275c6a885a300d501ee0118005004e0f340be84f50052275c7a5874b0df235442d184d10a6e14a47038fab0716311c0864073804600140be84f50052275c7a5874d1032354401385a321aa01ae7038c4700223e6a02ec027000e168c000914f1dee3ec47d58fa30a6a0f0420d402982fa00a404582da801701a400540298ee6168c27a8027000a09047a5874d10320fa46a88e33188e004480c402782fa024c0be80271c8600a427a807b00d63de2013c02902fa009c801800707362d34039800119c21b2c5798f78805305f4013900309ea001c2d1838b00023cdc01880291c862d34039906b012e3de2014c17d00ba034a013c4f502fa168c6a88e430056028c707802900ca009c5cd8d9d1ef21d243a5850b21261be490b8527056218ac26c407d851a0a647f0839f20d500a60be80a300023cdc6a88e4309ea01f40148f78814705f46a88e4309ea028c7bc806b0125028e0be8d511c8601ec049c0011e6d01ee0be84f500f641ac00385a3012640ac62380431e06400c1768b66812705f41ca93cf246a50140138b2080f705f46cb85a318fa1d2c37c92a92056043c03d905c80fb01741c58e0f142e4174060923520c6090c835402982fa017401485a30a1601ac1c58e0f018248d4831906b0532090c10d905d0c56037c220839680d7142c0be80290b4606ec58780930366400c14282b1066e41aa013c17d000a090401380692005009e0be8af702fa35440308001000a090479b815d0526009c27a840f06021d44815872700d60284480813120ba2fc47f0406b800a09040be80011e6e0a4c6a8806102ba0c0420787510e120194743807c801700140be85a3001605746c08011188e3fb2005c005004e002c40888130e121d4c03580a51b39002e0be85a3099618ac27a80050016360405283da8017048c0028d0f225e028c005828505261b2c125913d063d020e0be811120d20b1c28087f305d101a65b3806582fa09840328ce90b2a01b40348005010628dc0628af70c662cf44eb824d0a0207a423140839b0228da034c59502fa01b46748065146e05f40628aeb159e4ba42ee8b3c80cb05f42f4405f82fa33a2002c0011cce017c2808b4d1d96375427a80111d622cac0218f031d4a0a8474a828d0212001202fcecb00be01a414292531885017e767806502e6017a034cecf1d96019402fc05f0002399a032c38b0002399c63e87490f920a6427d874f103e226c763806501061104034408398fa1d3c40f829909f6456474a9301248501961c580011cce31f43a487c9053213ec3a7881f11363b1c2178ec9010a46b475e8ecd06b214d403280699aa22caa032c07b088239dc8ac850b23c63a5202fcecf00d210b4763806500be3b32034cecf02fe44043a586f90e921bd427a80bb1d62051498f92a901ae3b346a88dd501f213d4114919b24a24c240ad9225019646fc3f2406582fe44043a484f5085e3b240428ebd06b214d40348eb100f639dc28580650d9d01a6880874909ea142498f80658bb61d1a002c17f22021d44384874909ea0174280808300ca3a941508e95020e01a487d815b02b203343b58caf000a1b1c0b880c70bed041e321838b1656477400a87651d8e10ac9b08ec880cb020c0bf91010e9213d402e815d1e0634c4032838b1656477400a87651d8e0d6c21586f3018e05ac61a4083834605fc2808ecb09ea440463a924f0e923a943e482a11d2a020c23392e3019b066476340838a023b2c63a8ea505423a5406b8ecd0c8605fc88087490f9213d49278159086207943a980cd1d7a0d6429a8083002a217c76392490b8610e43a284610a120e54758408386b23b2c65782091d62010c8cd808321ba17da066c17f1d960e740d091010e921bd40668ecb169a375492880111d61033621c8107019a068e5a68dd4834313d47654107820e042c9538ec6819b00c4105874b0df210e4280876b0dea32bc218924f03ca051c0ae8ea50c860a848f88ecb08c23a54763838b072a00141ad8eb102da4c2495480cd0e7d06660ae8ea50556190c144419782fa15f20bfc1231b5905f609f805f0b6e06620b3c0a3057505167528eb11d9603f476740af800202bc6f6413f8d2e017a09cc13f0afa04e41a4413f827e0e54619413f8afa))) (q (q (ReplayFast.packedGroup 6 0x1c3c3218641000637842558093006a425c00b801301a6008c2808af5002245fc30491a30d162b1420993b1018e063452f8c81019e24241e58119011a157c2b2812d0742311c7314093806a000c84b80170026034c011850115ea198c8bf80930c82115c22c86430e1e12ac6f080cd0c12468c3458ac508264ec4063818d12b6320448482e7019f040c66740cd8c761904280866308ae1c3c00184591bc2425c00b84ab0596190c31580350716009400980d30046004414285f5068e02d41a086fb0f024c7c16e40b5876a31dc03d40938006008c2808af50c0a012c26284d70642099c03fc59519e9012e00186050a0218042e392cf24da425c009801119ae0ed490e8e92806b24cc28080470006181401a831b259e425c00980d300462bd4331917f00fe0c8411b82fb0296114c59640358a02011c3028aaf090e425c00980d300462bd42eb89bf096612c42628933025210dc3ee873d25d2079455781290a0218042e2917f18ba063c17d827902da2c32001d097002e034c011850115ea45fc0018aaf008e49b49678bf31d2200d44df80931266012c094883d01da259433281d3145203fc7998f4100e237c2049c00300ff011c97440719e7e085473540478c8602aa01ac50122fe008c08d8cf9212e005c00980d3002249b430292cf25d20c6c1908d730cca052c11b8933170a35da001c03525d6000a01ac0d30046140457a8663006a116432180b5019e247a01ac07100fe425c00b801301a6008c2808af5002249b430292cf1d220a1401a83b71452074c02380de80e301fc06980230a022bd4008917f02663b7471f9061204e18ac2f886050556024a01ac035045e40d476d84c11ca1011e331845925d200440ea81c909921ad41f691e10046140457a8c8903a601fc331845917e64b3c41e80d3016a033433286150f060012001c0d30046140457a80110cc645fc1ec83a919f2046c07381f5107a11640f092cf211a19945fb877d008e000c03840e78a0245fc0118cf907522bd41ec80d3212e005c00980110cc6037c31d864108ae1c3c078862b1336039c0d48132816b034c84b80170026008c2808af50022198c8bf809300fe0ea467c80b501be115c38780e701e305ec2b8831281cf196461d40df8a0249b49678262816b14048bf802315ea034c049807f023633e41d490970026198c0fa883d08b200dc0f092cf076e3594332877d05f601c203fd097002e005400980110cc614046b7812b08b202d493692cf1d220ed410e8a2907da072403f40d382fa0772049c093019a0b8c1e58f4102ba3942025c4b30a0245fc02589bf0cc62bd40118aaf1ade0e2c04981291e663d040278f3e819f033c1b780aa819f070c25980ab019a45fc06780d305c60f2c04940d3815645fc25980cd019e3404055917f09660334067862b002222041e58dae819f14548318f411db641dc07783da819b05247ff40c78dca2c5205dc5a90e9a1d2c40c86f9166102c631980a38302306a04bc28d1a9d024e7358ea902ba3762048c499267d022e71285a91c45020e1ca921c80fb25440948b3a80e700ac6a88007029d01860a18eae807f0c3c015c0230056035c6a88005005e00fc0d889d715ee09041fc84f51d82000479b806104161d248498e0b1cbd018606b807c807f35440158b6719d628da015cd51000207f4015807301a2001401f8083002201840ae8931124a090411d8e0f10423eb47cd85230a422172030c011000a3544720840f0e92424c03080770cc638fc1b080911b3d018603080730a42354471480e927b6381c41083f904b606c46fd8a310c1e091c63640839aa207f40088f3509ea35446f680e9015e3c74498827b05d6466a01fc00501d20e2c043839500c200fc79b8f35108e3c7201fc06101d2057449283db15ed00ae6a88e1d01d200fc1c5808720064004278802b01162e241fc8f5b27ca0004142814d190100ae01f808720064004278838b1aa238740748c07005500fe8d69001007e2e24801827117b6022c03985611aa238740748001018248d4076850d200a1b2c0408a6723363ff40788fec807f35445168011071900ae7ad8083012618ac6a88e1d01d24c4c0158d9d09ea216c7f689d50e92145c268875b000e27ac01f8f908127354470e80e90125020e7ad8d511c3a03a4041809384be2e6c9898fec8107001c51c80c5145624942d98007129e099c12280c5146e24942298a350c3e058203dc2d713cd01be7558f67104227a2030cd510126025c0378e1d0526028c14a806100f600ec1fc80b10106294c15e8c411bd502c604b80a300f60fe46fd80731c861584018806f1c3a0a4c99e874921260e547208e29027a31b4451862b048a0ac413380e714e5028e018806f1c3a0a4c5168925144e0e547208e29263e03f4315916f1c8a372c28082a504be0c8c3108600812f021c4108227057e28b2037c34d00de024e0008dec80df099c41c80d71c86001c0378e45074a15ac4c6406f81ae390c039829918fa1d3c40f806f0ac2018403d82c91c7e10bc2678c390c563474709406f98fa1d243b5829914562494513829d1c26042403790a8810728b40398b4f010645aa045c0051b0220844ff408384be0c541918a4114ee2164555407b9b36390a039c007011101b60be813880d70e3c4f3860280d30c1c090406582fa1fca026c6eb0036) (ReplayFast.packedGroup 6 0x36004834d001a0aac0108330801b35449a38009007e0a740248f9705520d340108c89002e035c015800716ce0cb4122812f0c7e019c6ab8cd11ae21af461e896b001a115c7b28161095e300c169805311c226c403e8070809301241fc804a80a7002414280d71aa203a472c404b80120d34010801701ae334451b8f65095e0b4a024c009007e0d3414e801714a100fe004913900430084024800916ce2d54855803e809300245b3802106520aac15480d9048a0d3450e825d00920bf4161869302c2002406b804b05a6047c21780a28097005c51b404980122d9c06c8021069a287412e832905560aa4122801701ae1b741788b1f12d6003422b863f0cd21a4c32d816118061e7c51b400d8012035c0158007001a01cc0ba40218012197418c82670042167c01fc017007d01165b38008802f00241a68016801b001c0068088806f354470140178046005a012c5a90231005e1bd8d5123960dda006c00d000e005c5918036802f009400b800d154a002416c802b17922604022898f00f206d43c8873b00922fac5ef898110f6187c5f0804b02f602dc072404b813627f46bf933e8093026c4c081f90dce21246ae8bdf090e4cfc4fe4037804a005c55281f900120d34015803707e2012437388491aba012c03c80db036a194458486688097002416c802b000e25e45e593870ab10126015803707e22a946a88049233a2a7a024c025154a07e423080491aba12940bd86b1090203ec20e89528093026c01b801727ba014c024804b12f5014e24d849513ed012e00482d912324dac4bf404980120b649e087910e76001c8ed86a70b5a1f5404891b8806f2a9400b8025009200245e382d91266263c3c6883b03da00dc20c85ac806f00dc024c93300120b643738d5d155e4e1c4df4037800e10d2012c0170db60ccc0068aa503f2002416c802b004a011401b804912662f045dd81ed131e19342c287890f1616b425b8831140e251c50d84870c5a21245e34049805600340128045002e002416c83f112f22f3c0f687a3163501165ea83f1179100de0068007164500960068007006e2c8c0124037954a0034022800900f21bf41b4809b002e0b6443d898117c62fac4c781cb0f222f8439d837f0e8201244fe816f27a22f7a012c037004a2f042458aae808b01e437e81b501b607e4373845510922c040ce8150806f0094247849517b100965528009069a01e437e81b50136036c00b81f9004a00dc05b805b090a099a01bd3dd02c9009635f8aa2802f00241a68a88801b2a94006802300f1003655283ad00120d3416c802b000e08ac00683f112662e845578bc10db64e3a006caa5230200241a682d9177625e45d186db001900266a880090056001c06893471912005c0fb89990249005e01b80870716002401289c9146e034400380891aa203a454a91970f221cec55a80a700ee158c7568edf002e064a01bc009000e23440154025804a0024015800701b60492012c1f11aa2008c0824019a61e082a004c01903f2354400380d1233a1ae467593471912380c02980d507d62e6c5e2883d0dde3ba438187fb09b6138c33281150d0e349c2e98579006e0cbc142802b1aa2001c0748009067d00660258d5101a24d1c16a86b323060b3c675919d00de021c22c8045004a07e401580071c0603140b1941500c20c5400c833f0162153a030c0c51aa2259c03480a305f6178c494404580962e7c01281f91aa203a40378459010e03449a382cf05aa4564359862523060114062941502c603b40308e81085a178c804919b1c3d01be0258d5100de472c9a3406f973e267c230404b80fe35440688ceb0d724674025802503f2001c04480c51c0620f4377808d012601bc043869b046a003c53440939aa2380c06a9347005603a46bb8d8513d208048b8823118a616a428f800f09ba139c18a86c31eba2fbc9f2408d8056001c19f407f9aa20344675919d009600ac003892b01124574421883d06460c542438379192501ce727802a8097116478f8072804b009403f808d03f2354402580231c05012e00380890056354441e8aa101820fd4025408d800e022422c80c502c224dc519851d0dae0bac2c3883d14b2121c191831515aa071453e407f800e022403f8459018a24dc519851d05d6158452c832315a901fe01180728097467455e4025804a28cc49b812302c2091400380890056099c41e85df06e6121c4fd89c306460c5403781e515aa29f42d485ab0cf100960768007011200ac6a88025233a2af41f88aae804b026c519893702c20914003808904ce20f43778e53090e270c38581e506460c5456a8a7d0da6356200bc3db1bb9000e3318003002e12cc22c92cf09620044280802510da3594109402580064b9c2808663002e12cc22c84c509ae180430284b1006a008c57a8279065a006c012825f0b3e02cc40d88770009009600d854b233a09aa00bc0350006425c00980d30046140457a866322fe024c00b8459006e131430292cf06360edc26b8025000e33a4005940504724b9c190877d05f60c3444340258006005c26285010cc611640118af50c0a135c300832100fe09b40c6854a802f00d400186630716425c01280170026034c280801109563784025862b0c76190422b86430e1e0b2c04682850bea0d1c2fe80b50a060d040928d130f010236331804b08ae)) (q (ReplayFast.packedGroup 6 0x8409f866b06ce00bc0e881d71b3e044c1ab8043008a0f145c1801d04821d243a8874b26ea1bd438486f9013a104405b40459e6e41ac040905c805f0d9c009813f00ca00fc0118005005200848ff83b70d3204fc0149181107a00bc17f877c807f00a437084a30b3213240ef85010512072407840159aa20e2c1af83610022137c00a809901ee109200fc02123020224036801f07f600fa00fc06d00ca00848c0801f007f0354002401f811200a48c083ff00fa014c02484530dae02c403f803f180a0bac00f804480cb00a48c0813b027e034c2cc845508b2354404f8011083e026404492f501f5008603281fb004200a40329181027626fc46181fb0b7a0bfc0764065815e116401491810dc213246918487019a0b641a68933155e46044df8a8b13162bfc36d8064815f00a48c08d231aa22a7400880db015d033e302934f20f5033630580ea8187009c06880bb1079016e04480c108020fd402d405d9ef201746529066801f2aac2b080888017003c044400980160022060c00b27e902260058088817f002c07240b9801602fa055c00b1471025e00583a68127002c4a4409180162632046c00b0199022e00580c0810f002c490408580160962038c00b012101960058c1680bf002c043404d8016023200ec2410a1213c45c18c4725161d2200cce0d1345002e005804d0032007407a404d801601340058b6700be031a026c04d018d013e56283e48077033c5c782031bc900d627a8d77014620cc641863310b900c61208dda805f059c049402d8bba41f2004ca39037a281a003ce1d000e389406c8e230b520024018803b1b0a00b451c40098012001c7128e230b5200d471080d908da373c6c2802f009e061c1c58e0d1c4d00c600480071c4a388c2d4803501b203b4038866b16ae389c01881851b9e2edc05c8be713ce0a0465c86048063001c01a807116ae389c0188e251c46156c20a806480e300240038e251c4616a406c80710a6a386c2c580df1c22361404b4071800e389471185a909e203642b3881d0ea631f44068e2700cb082470c400980e2373c0048c1d01d9002600389871c4a380429b80d9006200242808e230b5235041468a391c220b1c03282e8801300c409180071c4a13e4700803501b2389c2ae8b57001101c60038e251c0214dc06c8e230b52061201ac07101b21a6401a40718046021401e808b050a4684038408b9b9e00bc0038d851c4a389c27b80d9041a022c3a68819005a02ac55784cd0bba305a042c0c31b9e03b471380d9000e38942ae84211c36021470f842d155d03660038e25077a267406f8e1a80ef045c03b4079811a2d7c03c80d916b2002c1fb801d16b9036603c801916ba002c1f98b5a80a3157c24783ce808f01440cd80048053011c191802881a7307c2f985f90d521c5404340218dba0082068c00b011902ee0be8cee816f0e440e340958a86025204cc38b0d5501c64f78a0c80b30e4463c401b8036021a023c3230119009e0cb802702fa011c05b8004808f05f4046832501a5009e028832502fa0232010c0270119007e1a680e6803305f467294050ff2078c22f400d8006140457a80db0cc6008c8bf86990032007c1e58241013226fc027800d18f606246f9400d84820f2c077800c803f00640018699003e45fc011850115ea41fc06d8011000e011c07780591e8641dc7f381890041011e00c80030d32140457a800722fe39446fa83c9155e011c2158e4a80b303bc02c8fd1206a3c842d3802187920a344df8327004101663b78c7907e201c200cc003003e45fc011850115ea41fc0088007193201647378eb91dbe377474e828d2572006202cc00700463264001869922fe140457a907f01b6004405d83c700b2009475a81531bb102ee00380231932000c34c801f0cd6140457a801122fe036406880fd1db202ec6ec40d9a0fe398c736880d082a14d408f886d1cc90346557800700463264001801f0cd6140457a842b008e3b4c74b8dd7051a02ee05d8bb2808f2abc0239097002a000c3318289254e110c155832708a6128401680d901f10266001839522fe46040d780d121fa026207ece99051a39aa07dc15f1e6101b68c08050800f001c03640f9800e0a0a078c839145103a6003819e80c7001c03140e7800e088a072c007185502fe00380be8173001c05c40df800e184a06dc0070201036641c849e81ab001c41740d3800e206a068c0071b71033e0038256819b001c47a40c7800e1f2a060c00711dd02de00387f0816b20e431440b3800e33da058c0071105029e00388768137001c3df4093800e2232048c00716890236003826e810f001c135407f800e224a03ec007119d01e600388c880ef001c4654073800e22a2038c007116101be00388c680c3001c456405b800e22ca029c00711b9012e00388b48093001c47e4045800e235a01fc00711ed00de00388b68057001c4424021800e233200bc0071179003646080078056008c00381f1006d002611e81ad0ee1001e00b8277005600240038089001a026c00b8a95127a272457586db032a2c1c52f831d1501002600b866b1ade00241a68017170e008411280070112003404d800905b219ac54a8a372246462c41b4021804200ae12f8044804319ac006809b002e002416c8b87152a272441b87910e7623c40c88a8102d205bc57086671aad) (q (ReplayFast.packedGroup 6 0x54492401385b20e2c00a804d003645bc3c380ad0125001e008838b240e0aac003401180060e2c90380110f9e001a008c38b002a259a007c38b08c9000e1c5801501350006041804d107a0034007845308b228cc0cb8023073628bc1ca8003000211e401480c5147a177413e4001809a07ec122800d0026005c0148091000201740084017849a094c12a8b8f03c2005c110815709b6495a00bc1e1016a2ce4160803d0081004e026883d0dde07ec436846b0026094c12a8bdd03c20b343664013945e0134055800d002e004c4e840178dde11ac00b8a2f03f602ac006825d1b8a076c26e8095002712944d88a3d002601ca00bc4e30b3a05e46e2400f8012003a009c6d307fe157c01040118186390a004c04d01120064004805f002200dc56c80b3002e0284575893d028e0c640098a81018e2b0c19a816d0cad005e2b08037004a2ad2004c009005e007c00b80890ac200740138025155e31c442881e6804f1b4402587a7062a018200bc01f03ca00340088009003a2b5456f8129028e003400b80a100be0c540098a8715920cd40b6818b0196055200cc019000a004400480c513862714004800d139e017c30886d10bba022400e8561062a26e400983350c9e270433a85850679006600489c88023002422989c908a624f42298acf08a604a4008800900660d34076807500560d3c18a8d77011e0e1a008c45308ae004416c81768013002400ac00f00bd00261908317002a1a941a881f3024200241a680bf00321534035801506420c5c04789892431006618b8321002a0d440f9834d046e308c090800900220e3c7be913d08ae18ec4818038802b00541908009069a008c01980dd004e028c14b9253023d005602f8317069a008c0198245001e004c1c5839b0a9e005402480c713ad00560198011089e20cc83f82fb0029004e0089260801f01341a692070032004c007803f006600ac4f4803b009200340188089002600fc3158033002211840318b9f14e615840164019803200ec00683510026003c01f862b0066008c2a78251009d00661a783510026003c01f80330022010401a821900120c5490380890046153c00c8031049e09445aa815d18422e7c855893906d624d201ac013001e00fc019802313d1003e552804300e2004c315824500660044006800f240e419c72185971ef2400c00a815d19c200d41568f368087013400880c101ea3194855921d0dde07ec5aa8055088e019a01fc62b001500ee67f80138026013200cc0331811004e009834d018a1ba4002801880270d3c1a680c50dd200ec009804100d20c1c0478268802700ec06286e90c7647740098c5c8077031400280f5007500c601980311ca900ee0198042805f001406240278c7a35da008c011005e0fe4011803f007600440268005004d00ee01d802305b2035c02f824d007d00ee011803b008e0fe40224049855a00340028604808b45fc051403b804600ec02280470146172c15292870022013402f81fb04aa094c59c811c808f00bc008404580220034119830705c20caa01dc04100220034026805f000a1bbc12a804e804f015c2a7401180761e6400880268077004401d8027804e038c0634027804e010e01189d68077093412d8cdf026e099c05c808506a200ec19d4041855e0e3c004401180460044020803318d6354402192cd25a2003416282d2808701341a6803305f6007a020c04d000a0044069805f04aa00cc635807b01be0b4c00280d3017900d60a080088023037c0268c6b002200cc1a8834f014600fc2a7863305b2017c12a8253130a00d414280c505e645dc019854f12d6450c6418b81106614242614035807e0024054863c802335440198c6b0a9e00fc16c907f05f6004401a403f81ba0132019c027005f00340cb401f803e24ca015d0bd06424e7a014c089014e022a00fc01f011100961ff86d30043126c064882b109e464200fc02b07fe011c026801f004200344a14021803e02fc4d7401f804224942b18025127a19ac0cb862b094a0c84335801f126d0096492802b005200bc0128934805f00a401086d7124a158c0158993231a208c49b8831263500a649d892500be00ac05283ff0ec6213c3d691f500a1008601080c4804b1b4c2b1812680430134002893c803b0014006801c803f12540674009803e297c00480f300f1007e52f800d001201e4002801d8c0a0382004c3430099001622c8455000a000402f80ad00b500161a681fb0dde115441e91cb0176017c02a8d7b000a017c12292070c76477428080130236317400e809b001232044144005869a07ec3778455107a017c02a8d7b240e472c05d801f0d96001404d91931c510016002920713ae06c412780e9062a09a200fc1fb0dde115402f805500b5007617d8b811261005672f8041177100360108d51027e00a48c08065003e0054011800d0022007409d907f07e20ffc01280b11bea3c8402c8f42803b04ec04b80ab0066047c12d80870bc6023200ac0150052460409d8065004204fc0118005007e00742ea8289083e33242298076803b008c0028029230204ec6a8907f0022005400f8021027e19ac017850103a2075c024801d18e637b200ec357008601145c1801d04821d24208809d26e901261ab8005056e417471e905f0bb60072017c023000a00a48c0813b1aa241fc0088015003e) (ReplayFast.packedGroup 2 0x40038a368003000c000805e8007000c00a8a36800701340028003002a28b2003c0090029000e001838b002a481c003800b01561fb40374007807e0e2c90380071cae003c00680150022177451e4011871600545194007801e004400380130716)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30612 : (runProg 6 (evenMask 217) (s30612,get4 s30612 0) p30612).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.H3 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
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
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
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
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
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
  have Z733 := (m.upC 14 0 [12, 30] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z738 := (m.upC 14 0 [6, 30] (by decide))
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
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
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
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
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
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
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
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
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
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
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
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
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
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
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
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2516 := (m.upC 48 0 [50, 32] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2529 := (m.upC 48 1 [49, 16] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2536 := (m.upC 48 1 [52, 16] (by decide))
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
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
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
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
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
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
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2980 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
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
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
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
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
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
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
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
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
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
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [19, 41] [32] 0 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4586 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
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
  have Z5298 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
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
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5903 := (m.poolC false [24] [30, 46] 1 0 (by decide))
  have Z5907 := (m.poolC false [27] [30, 46] 1 0 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5931 := (m.poolC false [40] [30, 46] 1 0 (by decide))
  have Z5938 := (m.poolC false [45] [30, 46] 0 1 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5957 := (m.poolC false [3, 9] [30] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6013 := (m.poolC false [3, 45] [30] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6073 := (m.poolC false [5, 39] [30] 0 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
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
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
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
  have Z6258 := (m.poolC false [18, 34] [30] 1 0 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6339 := (m.poolC false [20, 51] [46] 0 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6419 := (m.poolC false [24, 36] [46] 0 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6443 := (m.poolC false [24, 53] [46] 0 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6445 := (m.poolC false [24, 57] [30] 0 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6447 := (m.poolC false [24, 57] [46] 0 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6491 := (m.poolC false [27, 57] [46] 0 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6629 := (m.poolC false [39, 40] [30] 0 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6645 := (m.poolC false [39, 53] [30] 0 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6650 := (m.poolC false [39, 57] [30] 1 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 24, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [18, 39, 40] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [24, 34, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [24, 36, 39] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [27, 34, 40] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 45] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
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
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h18 h20 h48 h76 h84 h86 h88 h94 h98 h102 h104 h106 h108 h116
  have u18 := posOk (f:=f) (i:=18) ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mpr h18)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u82 := (R u18 Z864 18)
  have u24 := (R u88 Z1182 88)
  have u30 := (R u94 Z1500 94)
  have u34 := (R u98 Z1712 98)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u17 := (R u49 (R u18 (R u1 Z821 1) 18) 49)
  have u97 := (R u113 (R u98 (R u65 Z1695 65) 98) 113)
  have good : Claims4 f s30612 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3765,(R (R Z7670 u104 104) u116 116),(R u1 Z3 1)⟩,⟨(R u113 (R u65 Z856 65) 113),(R (R Z5158 u102 102) u106 106),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z2049,(R (R Z5801 u102 102) u106 106),Z2049,Z2049⟩,⟨(R Z3012 u106 106),Z6781,(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨(R u1 Z201 1),(R Z4710 u48 48),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1286,(R (R (R Z5254 u20 20) u48 48) u84 84),Z1286,Z1286⟩,⟨Z2344,(R Z6003 u104 104),Z2344,Z2344⟩,⟨(R u94 Z3210 94),Z6934,(R u94 Z3210 94),(R u94 Z3210 94)⟩⟩,⟨⟨(R u88 Z393 88),Z4889,(R u88 Z393 88),(R u88 Z393 88)⟩,⟨Z1447,(R (R Z5336 u48 48) u86 86),Z1447,Z1447⟩,⟨(R u113 (R u98 Z2575 98) 113),Z6260,(R u113 (R u98 Z2575 98) 113),(R u113 (R u98 Z2575 98) 113)⟩,⟨Z3326,Z7095,Z3326,Z3326⟩⟩,⟨⟨(R u79 Z660 79),(R Z5020 u76 76),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R Z1812 u97 97),(R Z5581 u48 48),(R Z1812 u97 97),(R Z1812 u97 97)⟩,⟨(R (R Z2805 u86 86) u102 102),Z6624,(R (R Z2805 u86 86) u102 102),(R (R Z2805 u86 86) u102 102)⟩,⟨Z3591,(R Z7395 u116 116),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3826,Z7774,(R u65 Z31 65)⟩,⟨(R Z967 u84 84),Z5186,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R (R Z2131 u97 97) u106 106),Z5823,(R (R Z2131 u97 97) u106 106),(R (R Z2131 u97 97) u106 106)⟩,⟨(R u127 Z3057 127),Z6825,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z261,(R Z4761 u106 106),Z261,Z261⟩,⟨Z1318,(R (R (R Z5270 u20 20) u84 84) u106 106),Z1318,Z1318⟩,⟨(R Z2372 u48 48),Z6038,(R Z2372 u48 48),(R Z2372 u48 48)⟩,⟨(R u63 Z3233 63),Z6973,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u65 Z452 65),(R Z4918 u76 76),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u94 Z1538 94),(R (R Z5378 u48 48) u86 86),(R u94 Z1538 94),(R u94 Z1538 94)⟩,⟨Z2659,Z6336,Z2659,Z2659⟩,⟨Z3399,Z7143,Z3399,Z3399⟩⟩,⟨⟨(R u94 Z709 94),(R (R Z5043 u48 48) u76 76),(R u94 Z709 94),(R u94 Z709 94)⟩,⟨Z1874,(R Z5708 u102 102),Z1874,Z1874⟩,⟨Z2855,(R Z6652 u104 104),Z2855,Z2855⟩,⟨Z3651,Z7459,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3864,(R (R Z7800 u104 104) u116 116),(R u1 Z91 1)⟩,⟨(R u18 Z1095 18),(R (R Z5212 u20 20) u84 84),(R u18 Z1095 18),(R u18 Z1095 18)⟩,⟨(R u108 Z2217 108),(R (R Z5848 u48 48) u106 106),(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R u108 Z3109 108),(R (R Z6866 u104 104) u116 116),(R u108 Z3109 108),(R u108 Z3109 108)⟩⟩,⟨⟨(R (R Z298 u86 86) u102 102),(R (R Z4790 u86 86) u102 102),(R (R Z298 u86 86) u102 102),(R (R Z298 u86 86) u102 102)⟩,⟨Z1375,(R (R Z5287 u20 20) u84 84),Z1375,Z1375⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6095,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3256 127),Z7012,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R (R Z511 u76 76) u106 106),(R (R (R Z4935 u20 20) u76 76) u84 84),(R (R Z511 u76 76) u106 106),(R (R Z511 u76 76) u106 106)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R Z5404 u48 48) u86 86),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2731 113),(R Z6467 u104 104),(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3462,Z7168,Z3462,Z3462⟩⟩,⟨⟨(R u15 Z735 15),(R (R Z5065 u20 20) u84 84),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1932,(R Z5756 u102 102),Z1932,Z1932⟩,⟨(R u49 Z2921 49),(R Z6708 u116 116),(R u49 Z2921 49),(R u49 Z2921 49)⟩,⟨Z3691,(R Z7487 u116 116),Z3691,Z3691⟩⟩⟩,⟨⟨⟨Z150,(R (R Z4106 u48 48) u76 76),(R (R Z7827 u104 104) u116 116),Z150⟩,⟨(R u88 Z1217 88),(R (R Z5232 u20 20) u84 84),(R u88 Z1217 88),(R u88 Z1217 88)⟩,⟨(R u108 (R (R Z2292 u76 76) u106 106) 108),Z5918,(R u108 (R (R Z2292 u76 76) u106 106) 108),(R u108 (R (R Z2292 u76 76) u106 106) 108)⟩,⟨(R u127 Z3163 127),Z6889,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u79 Z343 79),(R Z4864 u48 48),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1400,(R (R (R Z5303 u20 20) u48 48) u84 84),Z1400,Z1400⟩,⟨(R u113 Z2529 113),Z6155,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u127 Z3293 127),(R Z7035 u116 116),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R Z588 u44 44),(R Z4980 u76 76),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R (R (R u98 (R Z1760 u97 97) 98) u102 102) u106 106),Z5540,(R (R (R u98 (R Z1760 u97 97) 98) u102 102) u106 106),(R (R (R u98 (R Z1760 u97 97) 98) u102 102) u106 106)⟩,⟨Z2768,Z6588,Z2768,Z2768⟩,⟨Z3531,Z7362,Z3531,Z3531⟩⟩,⟨⟨(R u79 Z757 79),(R Z5111 u48 48),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z2016,Z5778,Z2016,Z2016⟩,⟨Z2980,Z6732,Z2980,Z2980⟩,⟨Z3718,(R Z7616 u104 104),Z3718,Z3718⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3793,(R Z7675 u116 116),(R u1 Z8 1)⟩,⟨(R (R u18 (R Z887 u17 17) 18) u20 20),Z5166,(R (R u18 (R Z887 u17 17) 18) u20 20),(R (R u18 (R Z887 u17 17) 18) u20 20)⟩,⟨(R Z2055 u48 48),(R Z5805 u102 102),(R Z2055 u48 48),(R Z2055 u48 48)⟩,⟨(R Z3016 u106 106),Z6789,(R Z3016 u106 106),(R Z3016 u106 106)⟩⟩,⟨⟨(R u65 Z225 65),(R Z4737 u76 76),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1291,(R (R Z5258 u20 20) u84 84),Z1291,Z1291⟩,⟨Z2353,Z6013,Z2353,Z2353⟩,⟨Z3214,Z6940,Z3214,Z3214⟩⟩,⟨⟨(R u1 Z414 1),(R Z4900 u48 48),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u94 Z1479 94),(R Z5346 u86 86),(R u94 Z1479 94),(R u94 Z1479 94)⟩,⟨(R u49 Z2597 49),(R Z6268 u104 104),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3357,Z7105,Z3357,Z3357⟩⟩,⟨⟨Z689,(R (R Z5024 u76 76) u102 102),Z689,Z689⟩,⟨(R Z1817 u97 97),(R Z5604 u48 48),(R Z1817 u97 97),(R Z1817 u97 97)⟩,⟨(R u63 Z2820 63),(R Z6631 u104 104),(R u63 Z2820 63),(R u63 Z2820 63)⟩,⟨Z3614,(R Z7416 u104 104),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3830,(R (R Z7779 u104 104) u116 116),(R u1 Z37 1)⟩,⟨(R Z1046 u17 17),(R (R (R Z5195 u20 20) u84 84) u86 86),(R Z1046 u17 17),(R Z1046 u17 17)⟩,⟨Z2142,(R Z5828 u48 48),Z2142,Z2142⟩,⟨Z3068,(R Z6849 u104 104),Z3068,Z3068⟩⟩,⟨⟨Z268,(R (R (R Z4768 u20 20) u84 84) u86 86),Z268,Z268⟩,⟨(R u94 Z1326 94),(R (R Z5275 u20 20) u84 84),(R u94 Z1326 94),(R u94 Z1326 94)⟩,⟨Z2390,Z6068,Z2390,Z2390⟩,⟨(R u63 Z3239 63),Z6978,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨Z472,(R (R (R Z4923 u20 20) u76 76) u84 84),Z472,Z472⟩,⟨(R u94 (R Z1547 u86 86) 94),(R (R Z5384 u86 86) u102 102),(R u94 (R Z1547 u86 86) 94),(R u94 (R Z1547 u86 86) 94)⟩,⟨(R Z2670 u20 20),Z6416,(R Z2670 u20 20),(R Z2670 u20 20)⟩,⟨Z3432,Z7148,Z3432,Z3432⟩⟩,⟨⟨Z715,(R (R Z5047 u48 48) u76 76),Z715,Z715⟩,⟨Z1894,(R Z5723 u102 102),Z1894,Z1894⟩,⟨Z2871,Z6667,Z2871,Z2871⟩,⟨Z3670,Z7467,Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3874,(R Z7805 u116 116),(R u1 Z104 1)⟩,⟨(R Z1154 u24 24),(R (R Z5219 u20 20) u84 84),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R u108 Z2224 108),Z5855,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R u63 Z3125 63),(R Z6871 u116 116),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u15 Z308 15),Z4815,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1382,(R (R Z5291 u20 20) u84 84),Z1382,Z1382⟩,⟨(R Z2504 u104 104),Z6108,(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨(R u127 Z3260 127),(R Z7018 u104 104),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u15 Z530 15),(R (R Z4942 u76 76) u86 86),(R u15 Z530 15),(R u15 Z530 15)⟩,⟨(R Z1629 u30 30),(R (R Z5412 u48 48) u86 86),(R Z1629 u30 30),(R Z1629 u30 30)⟩,⟨(R u113 Z2739 113),(R Z6482 u116 116),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3488,Z7295,Z3488,Z3488⟩⟩,⟨⟨(R u79 Z742 79),(R (R (R Z5069 u20 20) u48 48) u84 84),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1939,(R Z5760 u102 102),Z1939,Z1939⟩,⟨(R u113 Z2946 113),Z6715,(R u113 Z2946 113),(R u113 Z2946 113)⟩,⟨Z3697,Z7577,Z3697,Z3697⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),(R (R Z4202 u20 20) u84 84),(R (R Z7831 u104 104) u116 116),(R Z165 u20 20)⟩,⟨(R u88 (R (R Z1230 u84 84) u86 86) 88),(R (R Z5237 u20 20) u84 84),(R u88 (R (R Z1230 u84 84) u86 86) 88),(R u88 (R (R Z1230 u84 84) u86 86) 88)⟩,⟨Z2300,Z5955,Z2300,Z2300⟩,⟨Z3175,Z6895,Z3175,Z3175⟩⟩,⟨⟨Z353,(R Z4874 u102 102),Z353,Z353⟩,⟨Z1407,(R (R (R Z5308 u20 20) u48 48) u84 84),Z1407,Z1407⟩,⟨(R u113 Z2536 113),Z6163,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R u127 Z3297 127),Z7060,(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨Z618,(R (R Z4987 u48 48) u76 76),Z618,Z618⟩,⟨Z1765,(R Z5556 u102 102),Z1765,Z1765⟩,⟨Z2775,Z6596,Z2775,Z2775⟩,⟨Z3543,Z7368,Z3543,Z3543⟩⟩,⟨⟨(R u15 Z761 15),Z5125,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R Z2025 u104 104),Z5787,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨Z2987,Z6739,Z2987,Z2987⟩,⟨Z3724,(R Z7631 u116 116),Z3724,Z3724⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3799,Z7684,(R u65 Z19 65)⟩,⟨Z934,(R (R Z5174 u48 48) u106 106),Z934,Z934⟩,⟨Z2099,(R Z5810 u102 102),Z2099,Z2099⟩,⟨(R u63 Z3024 63),Z6806,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u65 Z233 65),(R Z4743 u76 76),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1298,(R (R Z5262 u20 20) u84 84),Z1298,Z1298⟩,⟨Z2357,(R Z6020 u116 116),Z2357,Z2357⟩,⟨(R u94 Z3218 94),Z6959,(R u94 Z3218 94),(R u94 Z3218 94)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4905 u76 76) u86 86),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1490,(R (R Z5364 u86 86) u102 102),Z1490,Z1490⟩,⟨(R u113 Z2633 113),Z6280,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3376,(R Z7111 u104 104),Z3376,Z3376⟩⟩,⟨⟨(R Z695 u30 30),(R Z5030 u76 76),(R Z695 u30 30),(R Z695 u30 30)⟩,⟨Z1828,(R Z5628 u48 48),Z1828,Z1828⟩,⟨(R u127 Z2837 127),(R (R Z6642 u104 104) u116 116),(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3618,(R Z7427 u104 104),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z43 1) 18),Z3847,(R Z7784 u116 116),(R u18 (R u1 Z43 1) 18)⟩,⟨(R Z1070 u86 86),(R (R (R Z5200 u20 20) u84 84) u86 86),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R (R Z2157 u34 34) u44 44),Z5836,(R (R Z2157 u34 34) u44 44),(R (R Z2157 u34 34) u44 44)⟩,⟨Z3082,Z6855,Z3082,Z3082⟩⟩,⟨⟨Z272,(R (R (R Z4775 u20 20) u84 84) u102 102),Z272,Z272⟩,⟨Z1341,(R (R (R Z5279 u20 20) u84 84) u102 102),Z1341,Z1341⟩,⟨(R (R Z2399 u102 102) u106 106),(R Z6075 u104 104),(R (R Z2399 u102 102) u106 106),(R (R Z2399 u102 102) u106 106)⟩,⟨(R u127 Z3248 127),(R Z7002 u104 104),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z480,(R (R (R Z4927 u20 20) u76 76) u84 84),Z480,Z480⟩,⟨(R u94 (R Z1552 u86 86) 94),(R (R Z5389 u86 86) u102 102),(R u94 (R Z1552 u86 86) 94),(R u94 (R Z1552 u86 86) 94)⟩,⟨Z2700,Z6443,Z2700,Z2700⟩,⟨Z3439,(R Z7152 u104 104),Z3439,Z3439⟩⟩,⟨⟨(R u15 Z726 15),(R (R (R Z5057 u20 20) u84 84) u86 86),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R (R Z1918 u97 97) u102 102),(R Z5732 u106 106),(R (R Z1918 u97 97) u102 102),(R (R Z1918 u97 97) u102 102)⟩,⟨(R Z2883 u24 24),(R Z6692 u116 116),(R Z2883 u24 24),(R Z2883 u24 24)⟩,⟨Z3680,(R Z7473 u104 104),Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3879,Z7813,(R u65 Z118 65)⟩,⟨(R u88 Z1159 88),(R (R Z5224 u20 20) u84 84),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨Z2241,Z5862,Z2241,Z2241⟩,⟨(R u63 Z3138 63),Z6879,(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩,⟨⟨(R u15 Z318 15),Z4827,(R u15 Z318 15),(R u15 Z318 15)⟩,⟨Z1389,(R (R (R Z5295 u20 20) u84 84) u106 106),Z1389,Z1389⟩,⟨(R u49 Z2514 49),Z6136,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u63 Z3265 63),Z7023,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u79 Z555 79),(R (R (R Z4948 u48 48) u76 76) u86 86),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u94 (R u88 Z1647 88) 94),(R (R Z5490 u48 48) u106 106),(R u94 (R u88 Z1647 88) 94),(R u94 (R u88 Z1647 88) 94)⟩,⟨Z2750,Z6491,Z2750,Z2750⟩,⟨Z3495,Z7305,Z3495,Z3495⟩⟩,⟨⟨(R u79 Z746 79),(R Z5074 u86 86),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R Z1949 u34 34),(R Z5764 u48 48),(R Z1949 u34 34),(R Z1949 u34 34)⟩,⟨(R u113 Z2955 113),Z6722,(R u113 Z2955 113),(R u113 Z2955 113)⟩,⟨Z3704,Z7603,Z3704,Z3704⟩⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R (R (R Z4227 u20 20) u84 84) u106 106),(R Z7840 u116 116),(R (R Z188 u76 76) u84 84)⟩,⟨Z1235,(R (R Z5245 u20 20) u84 84),Z1235,Z1235⟩,⟨Z2326,Z5959,Z2326,Z2326⟩,⟨Z3194,Z6900,Z3194,Z3194⟩⟩,⟨⟨(R Z374 u24 24),Z4878,(R Z374 u24 24),(R Z374 u24 24)⟩,⟨Z1424,(R (R Z5312 u20 20) u84 84),Z1424,Z1424⟩,⟨(R u49 Z2542 49),Z6168,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3316,Z7067,Z3316,Z3316⟩⟩,⟨⟨(R u15 Z632 15),(R Z5004 u76 76),(R u15 Z632 15),(R u15 Z632 15)⟩,⟨Z1786,Z5561,Z1786,Z1786⟩,⟨Z2779,(R Z6604 u104 104),Z2779,Z2779⟩,⟨Z3560,Z7376,Z3560,Z3560⟩⟩,⟨⟨(R u79 Z786 79),Z5146,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z2033,(R (R Z5792 u48 48) u102 102),Z2033,Z2033⟩,⟨Z2991,Z6744,Z2991,Z2991⟩,⟨Z3742,(R Z7657 u116 116),Z3742,Z3742⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3813,(R Z7769 u104 104),(R u65 Z24 65)⟩,⟨Z962,(R Z5179 u48 48),Z962,Z962⟩,⟨Z2108,(R Z5815 u102 102),Z2108,Z2108⟩,⟨(R u127 Z3049 127),Z6820,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z244,(R Z4748 u76 76),Z244,Z244⟩,⟨(R u18 Z1308 18),(R (R Z5266 u20 20) u84 84),(R u18 Z1308 18),(R u18 Z1308 18)⟩,⟨Z2367,Z6028,Z2367,Z2367⟩,⟨(R u94 Z3222 94),Z6967,(R u94 Z3222 94),(R u94 Z3222 94)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4911 u76 76),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u94 Z1530 94),(R (R Z5373 u86 86) u102 102),(R u94 Z1530 94),(R u94 Z1530 94)⟩,⟨(R Z2645 u116 116),Z6290,(R Z2645 u116 116),(R Z2645 u116 116)⟩,⟨Z3393,Z7116,Z3393,Z3393⟩⟩,⟨⟨Z704,(R Z5034 u76 76),Z704,Z704⟩,⟨(R u108 Z1853 108),(R Z5648 u48 48),(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R u127 Z2847 127),(R Z6647 u104 104),(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3644,Z7453,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3858,(R Z7795 u116 116),(R u65 Z66 65)⟩,⟨Z1075,(R (R (R Z5205 u20 20) u84 84) u86 86),Z1075,Z1075⟩,⟨Z2189,(R Z5841 u106 106),Z2189,Z2189⟩,⟨(R Z3097 u44 44),Z6861,(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨(R Z294 u86 86),(R (R Z4781 u20 20) u84 84),(R Z294 u86 86),(R Z294 u86 86)⟩,⟨Z1366,(R (R (R Z5283 u20 20) u84 84) u102 102),Z1366,Z1366⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6087,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3252 127),Z7007,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R (R Z507 u76 76) u106 106),(R (R (R Z4931 u20 20) u76 76) u84 84),(R (R Z507 u76 76) u106 106),(R (R Z507 u76 76) u106 106)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z5398 u86 86) u106 106),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2713 49),Z6447,(R u49 Z2713 49),(R u49 Z2713 49)⟩,⟨Z3455,(R Z7157 u104 104),Z3455,Z3455⟩⟩,⟨⟨(R u15 Z731 15),(R (R Z5061 u20 20) u84 84),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R Z1923 u97 97),(R Z5748 u48 48),(R Z1923 u97 97),(R Z1923 u97 97)⟩,⟨(R u88 Z2900 88),Z6700,(R u88 Z2900 88),(R u88 Z2900 88)⟩,⟨Z3686,(R Z7483 u116 116),Z3686,Z3686⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3883,(R Z7819 u104 104),(R u65 Z129 65)⟩,⟨Z1168,(R (R (R Z5228 u20 20) u84 84) u106 106),Z1168,Z1168⟩,⟨(R u108 Z2285 108),(R Z5870 u48 48),(R u108 Z2285 108),(R u108 Z2285 108)⟩,⟨(R u127 Z3152 127),Z6883,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u79 Z334 79),Z4857,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1394,(R (R (R Z5299 u20 20) u48 48) u84 84),Z1394,Z1394⟩,⟨(R u49 (R Z2524 u17 17) 49),(R Z6143 u104 104),(R u49 (R Z2524 u17 17) 49),(R u49 (R Z2524 u17 17) 49)⟩,⟨(R u63 Z3271 63),(R Z7031 u116 116),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨Z567,(R (R Z4970 u76 76) u102 102),Z567,Z567⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5532,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2757,(R Z6576 u104 104),Z2757,Z2757⟩,⟨Z3505,Z7334,Z3505,Z3505⟩⟩,⟨⟨(R u79 Z750 79),Z5104,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1993,(R Z5769 u106 106),Z1993,Z1993⟩,⟨Z2966,Z6727,Z2966,Z2966⟩,⟨Z3710,Z7611,Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u84 84),(R Z4574 u48 48),(R Z7850 u116 116),(R (R Z193 u76 76) u84 84)⟩,⟨Z1268,(R (R (R Z5249 u20 20) u84 84) u102 102),Z1268,Z1268⟩,⟨Z2330,Z5982,Z2330,Z2330⟩,⟨(R Z3201 u30 30),Z6926,(R Z3201 u30 30),(R Z3201 u30 30)⟩⟩,⟨⟨(R Z379 u24 24),(R (R Z4885 u48 48) u106 106),(R Z379 u24 24),(R Z379 u24 24)⟩,⟨(R Z1443 u76 76),(R (R Z5331 u86 86) u102 102),(R Z1443 u76 76),(R Z1443 u76 76)⟩,⟨(R u49 (R u18 Z2548 18) 49),Z6244,(R u49 (R u18 Z2548 18) 49),(R u49 (R u18 Z2548 18) 49)⟩,⟨Z3320,Z7078,Z3320,Z3320⟩⟩,⟨⟨(R u79 Z647 79),(R Z5013 u76 76),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1796,(R Z5569 u106 106),Z1796,Z1796⟩,⟨(R Z2801 u86 86),(R Z6618 u116 116),(R Z2801 u86 86),(R Z2801 u86 86)⟩,⟨Z3575,(R Z7381 u104 104),Z3575,Z3575⟩⟩,⟨⟨(R u79 Z793 79),Z5152,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z2040,(R (R Z5796 u102 102) u106 106),Z2040,Z2040⟩,⟨Z3002,Z6767,Z3002,Z3002⟩,⟨Z3747,(R Z7664 u116 116),Z3747,Z3747⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3767,(R Z7671 u104 104),(R u1 Z4 1)⟩,⟨(R u113 (R u65 Z857 65) 113),(R Z5159 u102 102),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R Z2051 u48 48),(R Z5802 u102 102),(R Z2051 u48 48),(R Z2051 u48 48)⟩,⟨Z3013,Z6784,Z3013,Z3013⟩⟩,⟨⟨(R u1 Z207 1),(R Z4733 u76 76),(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1287,(R (R Z5255 u20 20) u84 84),Z1287,Z1287⟩,⟨Z2345,(R Z6004 u104 104),Z2345,Z2345⟩,⟨Z3211,Z6937,Z3211,Z3211⟩⟩,⟨⟨(R u88 Z396 88),(R Z4890 u48 48),(R u88 Z396 88),(R u88 Z396 88)⟩,⟨(R Z1470 u30 30),(R Z5337 u86 86),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2594,Z6262,Z2594,Z2594⟩,⟨Z3327,Z7098,Z3327,Z3327⟩⟩,⟨⟨Z671,(R (R Z5021 u76 76) u102 102),Z671,Z671⟩,⟨(R Z1813 u97 97),Z5585,(R Z1813 u97 97),(R Z1813 u97 97)⟩,⟨Z2806,Z6627,Z2806,Z2806⟩,⟨Z3594,(R Z7396 u116 116),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u97 97),Z3827,Z7775,(R (R u65 Z34 65) u97 97)⟩,⟨Z969,(R Z5187 u48 48),Z969,Z969⟩,⟨(R (R Z2133 u97 97) u106 106),(R Z5824 u48 48),(R (R Z2133 u97 97) u106 106),(R (R Z2133 u97 97) u106 106)⟩,⟨(R u127 Z3061 127),(R Z6826 u116 116),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z262,Z4762,Z262,Z262⟩,⟨(R u94 Z1320 94),(R (R Z5272 u20 20) u84 84),(R u94 Z1320 94),(R u94 Z1320 94)⟩,⟨Z2377,Z6040,Z2377,Z2377⟩,⟨(R u63 Z3234 63),Z6974,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z459,(R Z4919 u76 76),Z459,Z459⟩,⟨(R u94 Z1539 94),(R Z5379 u86 86),(R u94 Z1539 94),(R u94 Z1539 94)⟩,⟨Z2664,(R Z6339 u116 116),Z2664,Z2664⟩,⟨Z3412,Z7144,Z3412,Z3412⟩⟩,⟨⟨(R u94 Z711 94),(R Z5044 u76 76),(R u94 Z711 94),(R u94 Z711 94)⟩,⟨Z1880,Z5709,Z1880,Z1880⟩,⟨Z2859,Z6660,Z2859,Z2859⟩,⟨Z3661,(R Z7461 u104 104),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3866,(R Z7801 u104 104),(R u1 Z92 1)⟩,⟨(R (R Z1100 u24 24) u30 30),(R (R (R Z5213 u20 20) u84 84) u102 102),(R (R Z1100 u24 24) u30 30),(R (R Z1100 u24 24) u30 30)⟩,⟨(R u108 Z2218 108),(R (R Z5849 u48 48) u106 106),(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨(R u108 Z3113 108),(R Z6867 u104 104),(R u108 Z3113 108),(R u108 Z3113 108)⟩⟩,⟨⟨(R (R Z299 u86 86) u102 102),(R (R Z4792 u86 86) u106 106),(R (R Z299 u86 86) u102 102),(R (R Z299 u86 86) u102 102)⟩,⟨Z1376,(R (R (R Z5288 u20 20) u48 48) u84 84),Z1376,Z1376⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6099,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3257 127),(R Z7013 u116 116),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z512,(R (R (R Z4936 u20 20) u76 76) u84 84),Z512,Z512⟩,⟨Z1606,(R Z5406 u86 86),Z1606,Z1606⟩,⟨(R u113 Z2732 113),(R Z6468 u104 104),(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3464,(R Z7170 u116 116),Z3464,Z3464⟩⟩,⟨⟨(R u15 Z737 15),(R (R (R Z5066 u20 20) u84 84) u106 106),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨Z1933,(R (R Z5757 u48 48) u102 102),Z1933,Z1933⟩,⟨(R u49 Z2932 49),Z6711,(R u49 Z2932 49),(R u49 Z2932 49)⟩,⟨Z3692,Z7488,Z3692,Z3692⟩⟩⟩,⟨⟨⟨Z159,(R Z4174 u48 48),(R Z7828 u104 104),Z159⟩,⟨(R u88 Z1218 88),(R (R Z5233 u20 20) u84 84),(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨(R u108 (R Z2293 u76 76) 108),Z5931,(R u108 (R Z2293 u76 76) 108),(R u108 (R Z2293 u76 76) 108)⟩,⟨(R u127 Z3164 127),Z6892,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u79 Z344 79),Z4866,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1401,(R (R Z5304 u20 20) u84 84),Z1401,Z1401⟩,⟨(R u113 Z2530 113),Z6156,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u127 Z3294 127),Z7036,(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R Z589 u44 44),(R Z4981 u76 76),(R Z589 u44 44),(R Z589 u44 44)⟩,⟨(R (R u98 (R Z1761 u97 97) 98) u102 102),(R Z5542 u102 102),(R (R u98 (R Z1761 u97 97) 98) u102 102),(R (R u98 (R Z1761 u97 97) 98) u102 102)⟩,⟨Z2769,(R Z6591 u116 116),Z2769,Z2769⟩,⟨Z3536,(R Z7363 u104 104),Z3536,Z3536⟩⟩,⟨⟨Z758,Z5112,Z758,Z758⟩,⟨Z2019,Z5782,Z2019,Z2019⟩,⟨Z2981,Z6733,Z2981,Z2981⟩,⟨Z3719,(R Z7617 u104 104),Z3719,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3794,Z7676,(R u1 Z9 1)⟩,⟨(R (R u18 (R Z888 u17 17) 18) u20 20),(R Z5168 u48 48),(R (R u18 (R Z888 u17 17) 18) u20 20),(R (R u18 (R Z888 u17 17) 18) u20 20)⟩,⟨Z2083,(R Z5806 u102 102),Z2083,Z2083⟩,⟨(R Z3017 u106 106),(R Z6790 u116 116),(R Z3017 u106 106),(R Z3017 u106 106)⟩⟩,⟨⟨(R u65 Z226 65),(R Z4738 u76 76),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1292,(R (R (R Z5259 u20 20) u84 84) u102 102),Z1292,Z1292⟩,⟨Z2354,Z6015,Z2354,Z2354⟩,⟨Z3215,Z6942,Z3215,Z3215⟩⟩,⟨⟨(R u1 Z415 1),Z4901,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u94 Z1480 94),(R Z5350 u86 86),(R u94 Z1480 94),(R u94 Z1480 94)⟩,⟨(R u49 Z2598 49),Z6270,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3359,Z7106,Z3359,Z3359⟩⟩,⟨⟨(R Z692 u30 30),(R (R (R Z5025 u48 48) u76 76) u102 102),(R Z692 u30 30),(R Z692 u30 30)⟩,⟨Z1818,Z5606,Z1818,Z1818⟩,⟨(R u63 Z2824 63),(R Z6632 u104 104),(R u63 Z2824 63),(R u63 Z2824 63)⟩,⟨Z3615,Z7422,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z38 1) 18),Z3831,(R Z7780 u104 104),(R u18 (R u1 Z38 1) 18)⟩,⟨(R Z1048 u17 17),(R (R (R Z5197 u20 20) u84 84) u86 86),(R Z1048 u17 17),(R Z1048 u17 17)⟩,⟨Z2143,(R Z5833 u48 48),Z2143,Z2143⟩,⟨Z3071,Z6850,Z3071,Z3071⟩⟩,⟨⟨Z269,(R (R Z4770 u20 20) u84 84),Z269,Z269⟩,⟨(R u94 Z1327 94),(R (R Z5276 u20 20) u84 84),(R u94 Z1327 94),(R u94 Z1327 94)⟩,⟨(R (R Z2395 u102 102) u106 106),Z6071,(R (R Z2395 u102 102) u106 106),(R (R Z2395 u102 102) u106 106)⟩,⟨(R u63 Z3241 63),(R Z6979 u116 116),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z473,(R (R (R Z4924 u20 20) u76 76) u84 84),Z473,Z473⟩,⟨(R u94 (R Z1548 u86 86) 94),(R (R Z5385 u86 86) u102 102),(R u94 (R Z1548 u86 86) 94),(R u94 (R Z1548 u86 86) 94)⟩,⟨(R Z2671 u20 20),Z6419,(R Z2671 u20 20),(R Z2671 u20 20)⟩,⟨Z3433,(R Z7149 u116 116),Z3433,Z3433⟩⟩,⟨⟨(R u94 Z716 94),(R (R Z5051 u48 48) u76 76),(R u94 Z716 94),(R u94 Z716 94)⟩,⟨Z1896,Z5726,Z1896,Z1896⟩,⟨Z2876,Z6668,Z2876,Z2876⟩,⟨Z3672,(R Z7470 u104 104),Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3875,Z7806,(R u65 Z115 65)⟩,⟨Z1155,(R (R Z5220 u20 20) u84 84),Z1155,Z1155⟩,⟨Z2229,Z5856,Z2229,Z2229⟩,⟨(R u63 Z3126 63),Z6872,(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R u15 Z309 15),Z4816,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1383,(R (R (R Z5292 u20 20) u84 84) u106 106),Z1383,Z1383⟩,⟨(R u49 Z2509 49),Z6112,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3261 127),(R (R Z7019 u104 104) u116 116),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u15 Z531 15),(R (R (R Z4943 u76 76) u86 86) u102 102),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R (R Z1630 u24 24) u30 30),(R (R Z5414 u48 48) u86 86),(R (R Z1630 u24 24) u30 30),(R (R Z1630 u24 24) u30 30)⟩,⟨(R u113 Z2743 113),(R Z6484 u116 116),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3489,Z7298,Z3489,Z3489⟩⟩,⟨⟨(R u79 Z743 79),(R (R Z5070 u20 20) u84 84),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1940,(R Z5761 u106 106),Z1940,Z1940⟩,⟨(R u113 Z2947 113),Z6716,(R u113 Z2947 113),(R u113 Z2947 113)⟩,⟨Z3699,Z7597,Z3699,Z3699⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),(R (R Z4210 u20 20) u84 84),(R Z7832 u104 104),(R Z166 u20 20)⟩,⟨(R u88 (R (R Z1231 u84 84) u86 86) 88),(R (R (R Z5238 u20 20) u84 84) u102 102),(R u88 (R (R Z1231 u84 84) u86 86) 88),(R u88 (R (R Z1231 u84 84) u86 86) 88)⟩,⟨Z2312,Z5956,Z2312,Z2312⟩,⟨Z3177,Z6897,Z3177,Z3177⟩⟩,⟨⟨Z354,(R Z4875 u102 102),Z354,Z354⟩,⟨Z1410,(R (R (R Z5309 u20 20) u48 48) u84 84),Z1410,Z1410⟩,⟨(R u113 Z2538 113),Z6164,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨(R u127 Z3298 127),(R Z7061 u104 104),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R u15 Z620 15),(R Z4989 u76 76),(R u15 Z620 15),(R u15 Z620 15)⟩,⟨Z1770,(R Z5558 u102 102),Z1770,Z1770⟩,⟨Z2776,Z6599,Z2776,Z2776⟩,⟨Z3553,Z7369,Z3553,Z3553⟩⟩,⟨⟨(R u15 Z763 15),Z5132,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R Z2027 u104 104),Z5788,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨Z2988,Z6740,Z2988,Z2988⟩,⟨Z3733,Z7632,Z3733,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3800,(R Z7685 u116 116),(R u65 Z20 65)⟩,⟨(R (R Z940 u17 17) u20 20),(R Z5175 u106 106),(R (R Z940 u17 17) u20 20),(R (R Z940 u17 17) u20 20)⟩,⟨Z2104,(R (R Z5811 u48 48) u102 102),Z2104,Z2104⟩,⟨(R u63 Z3025 63),(R Z6811 u104 104),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u65 Z237 65),(R (R Z4744 u76 76) u106 106),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u18 Z1302 18),(R (R Z5263 u20 20) u84 84),(R u18 Z1302 18),(R u18 Z1302 18)⟩,⟨Z2358,Z6023,Z2358,Z2358⟩,⟨(R u94 Z3219 94),Z6962,(R u94 Z3219 94),(R u94 Z3219 94)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4907 u76 76),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1499,(R Z5365 u86 86),Z1499,Z1499⟩,⟨(R u113 Z2634 113),(R Z6282 u116 116),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3378,Z7112,Z3378,Z3378⟩⟩,⟨⟨(R Z696 u30 30),(R Z5031 u76 76),(R Z696 u30 30),(R Z696 u30 30)⟩,⟨Z1837,Z5630,Z1837,Z1837⟩,⟨(R u127 Z2840 127),(R (R Z6643 u104 104) u116 116),(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3619,(R Z7431 u116 116),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3848,Z7785,(R u65 Z62 65)⟩,⟨(R Z1071 u86 86),(R (R (R (R Z5201 u20 20) u84 84) u86 86) u106 106),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨(R (R Z2158 u34 34) u44 44),(R Z5838 u106 106),(R (R Z2158 u34 34) u44 44),(R (R Z2158 u34 34) u44 44)⟩,⟨Z3086,(R Z6856 u104 104),Z3086,Z3086⟩⟩,⟨⟨Z273,(R (R Z4776 u20 20) u84 84),Z273,Z273⟩,⟨Z1343,(R (R (R Z5280 u20 20) u84 84) u102 102),Z1343,Z1343⟩,⟨(R (R Z2400 u102 102) u106 106),(R Z6076 u104 104),(R (R Z2400 u102 102) u106 106),(R (R Z2400 u102 102) u106 106)⟩,⟨(R u127 Z3249 127),Z7003,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z483,(R (R (R (R Z4928 u20 20) u76 76) u84 84) u102 102),Z483,Z483⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R Z5390 u86 86) u106 106),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2705 49),Z6444,(R u49 Z2705 49),(R u49 Z2705 49)⟩,⟨Z3451,(R Z7154 u104 104),Z3451,Z3451⟩⟩,⟨⟨(R u15 Z727 15),(R (R Z5058 u20 20) u84 84),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R (R Z1919 u97 97) u102 102),(R (R Z5734 u48 48) u106 106),(R (R Z1919 u97 97) u102 102),(R (R Z1919 u97 97) u102 102)⟩,⟨(R Z2884 u24 24),Z6695,(R Z2884 u24 24),(R Z2884 u24 24)⟩,⟨Z3682,(R Z7476 u116 116),Z3682,Z3682⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3880,(R Z7815 u116 116),(R u65 Z126 65)⟩,⟨(R u88 Z1161 88),(R (R Z5225 u20 20) u84 84),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨(R u108 Z2273 108),(R Z5863 u48 48),(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨(R u63 Z3139 63),Z6880,(R u63 Z3139 63),(R u63 Z3139 63)⟩⟩,⟨⟨(R u15 Z320 15),Z4836,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1390,(R (R (R Z5296 u20 20) u84 84) u106 106),Z1390,Z1390⟩,⟨(R u49 Z2515 49),Z6139,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u63 Z3266 63),(R Z7024 u116 116),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u79 Z556 79),(R (R Z4950 u76 76) u86 86),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u88 Z1650 88),Z5509,(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨Z2753,Z6571,Z2753,Z2753⟩,⟨Z3496,Z7306,Z3496,Z3496⟩⟩,⟨⟨(R u79 Z747 79),(R (R Z5079 u86 86) u102 102),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R Z1950 u34 34),Z5766,(R Z1950 u34 34),(R Z1950 u34 34)⟩,⟨(R u113 Z2956 113),Z6723,(R u113 Z2956 113),(R u113 Z2956 113)⟩,⟨Z3706,Z7604,Z3706,Z3706⟩⟩⟩,⟨⟨⟨(R Z190 u84 84),(R (R (R Z4238 u20 20) u48 48) u84 84),(R Z7841 u116 116),(R Z190 u84 84)⟩,⟨(R Z1259 u17 17),(R (R Z5246 u20 20) u84 84),(R Z1259 u17 17),(R Z1259 u17 17)⟩,⟨Z2327,Z5960,Z2327,Z2327⟩,⟨Z3198,Z6917,Z3198,Z3198⟩⟩,⟨⟨(R Z376 u24 24),(R Z4879 u48 48),(R Z376 u24 24),(R Z376 u24 24)⟩,⟨Z1427,(R (R Z5323 u48 48) u86 86),Z1427,Z1427⟩,⟨(R u49 Z2543 49),Z6234,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3317,Z7070,Z3317,Z3317⟩⟩,⟨⟨(R u15 Z634 15),(R (R Z5008 u48 48) u76 76),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1787,(R Z5562 u48 48),Z1787,Z1787⟩,⟨Z2781,Z6608,Z2781,Z2781⟩,⟨Z3561,(R Z7377 u104 104),Z3561,Z3561⟩⟩,⟨⟨(R u79 Z787 79),(R Z5148 u102 102),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z2034,(R Z5793 u102 102),Z2034,Z2034⟩,⟨Z2992,(R Z6745 u116 116),Z2992,Z2992⟩,⟨Z3743,Z7658,Z3743,Z3743⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3814,Z7770,(R u65 Z25 65)⟩,⟨(R Z964 u84 84),Z5180,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z2109,(R Z5817 u106 106),Z2109,Z2109⟩,⟨(R u127 Z3050 127),Z6821,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z247,(R Z4749 u76 76),Z247,Z247⟩,⟨(R Z1311 u30 30),(R (R Z5267 u20 20) u84 84),(R Z1311 u30 30),(R Z1311 u30 30)⟩,⟨Z2368,Z6030,Z2368,Z2368⟩,⟨(R u94 Z3223 94),(R Z6968 u116 116),(R u94 Z3223 94),(R u94 Z3223 94)⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4912 u76 76) u102 102),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u94 Z1532 94),(R Z5374 u86 86),(R u94 Z1532 94),(R u94 Z1532 94)⟩,⟨Z2652,Z6292,Z2652,Z2652⟩,⟨Z3394,Z7117,Z3394,Z3394⟩⟩,⟨⟨(R u94 Z705 94),(R (R Z5036 u76 76) u106 106),(R u94 Z705 94),(R u94 Z705 94)⟩,⟨(R u108 (R u98 Z1859 98) 108),(R Z5659 u48 48),(R u108 (R u98 Z1859 98) 108),(R u108 (R u98 Z1859 98) 108)⟩,⟨(R u127 Z2849 127),(R Z6648 u104 104),(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3645,(R Z7454 u104 104),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),Z3860,Z7796,(R u98 (R u65 Z68 65) 98)⟩,⟨(R u18 Z1082 18),(R (R (R Z5206 u20 20) u84 84) u86 86),(R u18 Z1082 18),(R u18 Z1082 18)⟩,⟨(R Z2211 u44 44),(R (R Z5843 u48 48) u106 106),(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨(R u108 Z3100 108),Z6862,(R u108 Z3100 108),(R u108 Z3100 108)⟩⟩,⟨⟨(R Z295 u102 102),(R (R Z4782 u20 20) u84 84),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨Z1369,(R (R (R Z5284 u20 20) u84 84) u102 102),Z1369,Z1369⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6088,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3253 127),Z7008,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R (R Z508 u76 76) u106 106),(R (R (R Z4932 u20 20) u76 76) u84 84),(R (R Z508 u76 76) u106 106),(R (R Z508 u76 76) u106 106)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R (R (R Z5399 u48 48) u86 86) u106 106),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u49 Z2718 49),Z6448,(R u49 Z2718 49),(R u49 Z2718 49)⟩,⟨Z3456,(R Z7160 u116 116),Z3456,Z3456⟩⟩,⟨⟨(R u15 Z732 15),(R (R Z5062 u20 20) u84 84),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1926,(R Z5753 u102 102),Z1926,Z1926⟩,⟨(R (R Z2906 u104 104) u116 116),(R Z6703 u116 116),(R (R Z2906 u104 104) u116 116),(R (R Z2906 u104 104) u116 116)⟩,⟨Z3688,Z7484,Z3688,Z3688⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3885,(R (R Z7820 u104 104) u116 116),(R u65 Z130 65)⟩,⟨Z1171,(R (R Z5229 u20 20) u84 84),Z1171,Z1171⟩,⟨(R u108 (R Z2289 u106 106) 108),Z5890,(R u108 (R Z2289 u106 106) 108),(R u108 (R Z2289 u106 106) 108)⟩,⟨(R u127 Z3153 127),Z6885,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u79 Z335 79),(R Z4859 u102 102),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1395,(R (R Z5300 u20 20) u84 84),Z1395,Z1395⟩,⟨(R u113 Z2525 113),(R Z6144 u104 104),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u63 Z3273 63),Z7032,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨Z576,(R (R Z4975 u48 48) u76 76),Z576,Z576⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5533 u102 102),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2762,Z6579,Z2762,Z2762⟩,⟨Z3517,(R Z7336 u104 104),Z3517,Z3517⟩⟩,⟨⟨(R u79 Z751 79),Z5105,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z2001,(R (R Z5770 u48 48) u106 106),Z2001,Z2001⟩,⟨Z2968,(R Z6728 u116 116),Z2968,Z2968⟩,⟨Z3713,(R Z7612 u104 104),Z3713,Z3713⟩⟩⟩,⟨⟨⟨Z194,Z4586,Z7851,Z194⟩,⟨Z1282,(R (R Z5250 u20 20) u84 84),Z1282,Z1282⟩,⟨Z2338,Z5995,Z2338,Z2338⟩,⟨(R Z3202 u30 30),(R Z6929 u116 116),(R Z3202 u30 30),(R Z3202 u30 30)⟩⟩,⟨⟨(R u88 Z382 88),(R Z4886 u106 106),(R u88 Z382 88),(R u88 Z382 88)⟩,⟨(R (R Z1444 u76 76) u84 84),(R Z5332 u86 86),(R (R Z1444 u76 76) u84 84),(R (R Z1444 u76 76) u84 84)⟩,⟨(R u49 (R u18 Z2550 18) 49),Z6246,(R u49 (R u18 Z2550 18) 49),(R u49 (R u18 Z2550 18) 49)⟩,⟨Z3321,(R Z7079 u116 116),Z3321,Z3321⟩⟩,⟨⟨(R u79 Z648 79),(R (R Z5014 u76 76) u106 106),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1797,(R Z5571 u106 106),Z1797,Z1797⟩,⟨(R (R Z2802 u86 86) u102 102),(R Z6619 u116 116),(R (R Z2802 u86 86) u102 102),(R (R Z2802 u86 86) u102 102)⟩,⟨Z3578,(R Z7382 u104 104),Z3578,Z3578⟩⟩,⟨⟨(R u79 Z794 79),Z5154,(R u79 Z794 79),(R u79 Z794 79)⟩,⟨Z2042,(R (R Z5797 u102 102) u106 106),Z2042,Z2042⟩,⟨Z3004,(R Z6772 u104 104),Z3004,Z3004⟩,⟨Z3749,Z7665,Z3749,Z3749⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3769,(R Z7672 u104 104),(R u1 Z5 1)⟩,⟨(R (R u18 (R Z885 u17 17) 18) u20 20),(R (R Z5161 u48 48) u102 102),(R (R u18 (R Z885 u17 17) 18) u20 20),(R (R u18 (R Z885 u17 17) 18) u20 20)⟩,⟨(R Z2052 u48 48),(R (R Z5803 u48 48) u102 102),(R Z2052 u48 48),(R Z2052 u48 48)⟩,⟨(R Z3014 u106 106),Z6785,(R Z3014 u106 106),(R Z3014 u106 106)⟩⟩,⟨⟨(R u1 Z213 1),(R (R (R Z4734 u20 20) u76 76) u84 84),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1288,(R (R Z5256 u20 20) u84 84),Z1288,Z1288⟩,⟨Z2347,Z6007,Z2347,Z2347⟩,⟨(R u94 Z3212 94),Z6938,(R u94 Z3212 94),(R u94 Z3212 94)⟩⟩,⟨⟨(R Z401 u104 104),(R Z4894 u48 48),(R Z401 u104 104),(R Z401 u104 104)⟩,⟨(R Z1471 u30 30),(R Z5339 u86 86),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u49 Z2595 49),Z6264,(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3351,(R Z7100 u104 104),Z3351,Z3351⟩⟩,⟨⟨Z676,(R (R (R Z5022 u76 76) u102 102) u106 106),Z676,Z676⟩,⟨(R Z1814 u97 97),(R Z5599 u102 102),(R Z1814 u97 97),(R Z1814 u97 97)⟩,⟨(R u63 Z2814 63),Z6628,(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3595,Z7397,Z3595,Z3595⟩⟩⟩,⟨⟨⟨Z35,Z3828,(R Z7776 u104 104),Z35⟩,⟨Z1023,(R (R (R Z5193 u20 20) u84 84) u86 86),Z1023,Z1023⟩,⟨(R (R Z2134 u97 97) u106 106),Z5826,(R (R Z2134 u97 97) u106 106),(R (R Z2134 u97 97) u106 106)⟩,⟨(R u127 Z3062 127),Z6827,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z263,Z4763,Z263,Z263⟩,⟨(R u94 Z1321 94),(R (R (R Z5273 u20 20) u48 48) u84 84),(R u94 Z1321 94),(R u94 Z1321 94)⟩,⟨Z2378,Z6051,Z2378,Z2378⟩,⟨(R u63 Z3235 63),(R Z6975 u104 104),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨Z469,(R (R (R (R Z4921 u20 20) u76 76) u84 84) u86 86),Z469,Z469⟩,⟨(R u94 Z1542 94),(R Z5381 u86 86),(R u94 Z1542 94),(R u94 Z1542 94)⟩,⟨Z2668,(R Z6340 u116 116),Z2668,Z2668⟩,⟨Z3417,(R Z7145 u104 104),Z3417,Z3417⟩⟩,⟨⟨(R u94 Z713 94),(R Z5045 u76 76),(R u94 Z713 94),(R u94 Z713 94)⟩,⟨Z1887,(R Z5719 u102 102),Z1887,Z1887⟩,⟨Z2860,(R Z6663 u116 116),Z2860,Z2860⟩,⟨Z3663,(R Z7465 u116 116),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3868,(R Z7802 u104 104),(R u1 Z101 1)⟩,⟨Z1129,(R (R Z5214 u20 20) u84 84),Z1129,Z1129⟩,⟨(R u108 Z2219 108),(R Z5853 u48 48),(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨(R u108 Z3116 108),(R Z6868 u104 104),(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨Z300,(R (R Z4795 u48 48) u86 86),Z300,Z300⟩,⟨Z1377,(R (R Z5289 u20 20) u84 84),Z1377,Z1377⟩,⟨(R u108 Z2492 108),Z6100,(R u108 Z2492 108),(R u108 Z2492 108)⟩,⟨(R u127 Z3258 127),Z7015,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u15 Z518 15),(R (R Z4938 u76 76) u86 86),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R (R Z1627 u24 24) u30 30),(R (R Z5408 u48 48) u86 86),(R (R Z1627 u24 24) u30 30),(R (R Z1627 u24 24) u30 30)⟩,⟨(R u113 Z2733 113),Z6472,(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3465,(R Z7171 u116 116),Z3465,Z3465⟩⟩,⟨⟨(R u15 Z738 15),(R (R Z5067 u20 20) u84 84),(R u15 Z738 15),(R u15 Z738 15)⟩,⟨Z1934,(R Z5758 u102 102),Z1934,Z1934⟩,⟨(R u113 Z2940 113),Z6712,(R u113 Z2940 113),(R u113 Z2940 113)⟩,⟨Z3694,(R Z7571 u104 104),Z3694,Z3694⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),(R (R (R Z4190 u20 20) u84 84) u86 86),(R Z7829 u104 104),(R Z162 u20 20)⟩,⟨(R u88 Z1228 88),(R (R Z5234 u20 20) u84 84),(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨(R u108 (R (R Z2294 u76 76) u106 106) 108),Z5938,(R u108 (R (R Z2294 u76 76) u106 106) 108),(R u108 (R (R Z2294 u76 76) u106 106) 108)⟩,⟨(R u127 Z3165 127),Z6893,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u79 Z346 79),(R (R Z4869 u102 102) u106 106),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1404,(R (R Z5305 u20 20) u84 84),Z1404,Z1404⟩,⟨(R u113 Z2531 113),(R Z6159 u116 116),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u127 Z3295 127),Z7056,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R Z590 u44 44),(R (R Z4982 u76 76) u102 102),(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R (R u98 (R Z1762 u97 97) 98) u106 106),(R (R Z5552 u102 102) u106 106),(R (R u98 (R Z1762 u97 97) 98) u106 106),(R (R u98 (R Z1762 u97 97) 98) u106 106)⟩,⟨Z2773,(R Z6592 u116 116),Z2773,Z2773⟩,⟨Z3540,Z7364,Z3540,Z3540⟩⟩,⟨⟨(R u15 Z759 15),Z5116,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z2022,(R Z5783 u48 48),Z2022,Z2022⟩,⟨Z2984,Z6735,Z2984,Z2984⟩,⟨Z3721,Z7621,Z3721,Z3721⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3795,(R Z7682 u116 116),(R u1 Z12 1)⟩,⟨(R u18 (R Z889 u17 17) 18),Z5169,(R u18 (R Z889 u17 17) 18),(R u18 (R Z889 u17 17) 18)⟩,⟨Z2084,(R (R Z5807 u48 48) u102 102),Z2084,Z2084⟩,⟨Z3018,Z6791,Z3018,Z3018⟩⟩,⟨⟨(R u65 Z227 65),(R Z4740 u76 76),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u18 Z1296 18),(R (R Z5260 u20 20) u84 84),(R u18 Z1296 18),(R u18 Z1296 18)⟩,⟨Z2355,Z6016,Z2355,Z2355⟩,⟨(R u94 Z3216 94),(R Z6943 u116 116),(R u94 Z3216 94),(R u94 Z3216 94)⟩⟩,⟨⟨(R u1 Z424 1),Z4902,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R u94 Z1481 94),(R (R Z5354 u86 86) u102 102),(R u94 Z1481 94),(R u94 Z1481 94)⟩,⟨(R u49 Z2610 49),Z6272,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3372,Z7109,Z3372,Z3372⟩⟩,⟨⟨Z693,(R (R Z5026 u76 76) u102 102),Z693,Z693⟩,⟨Z1824,Z5611,Z1824,Z1824⟩,⟨(R u63 Z2826 63),(R Z6639 u104 104),(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3616,Z7425,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3832,(R Z7781 u104 104),(R u1 Z40 1)⟩,⟨Z1063,(R (R (R Z5198 u20 20) u84 84) u86 86),Z1063,Z1063⟩,⟨Z2146,(R Z5834 u48 48),Z2146,Z2146⟩,⟨Z3073,Z6852,Z3073,Z3073⟩⟩,⟨⟨Z270,(R (R Z4772 u20 20) u84 84),Z270,Z270⟩,⟨(R u94 Z1333 94),(R (R (R Z5277 u20 20) u84 84) u102 102),(R u94 Z1333 94),(R u94 Z1333 94)⟩,⟨(R (R Z2396 u102 102) u106 106),Z6072,(R (R Z2396 u102 102) u106 106),(R (R Z2396 u102 102) u106 106)⟩,⟨(R u63 Z3242 63),Z6980,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨Z475,(R (R (R Z4925 u20 20) u76 76) u84 84),Z475,Z475⟩,⟨(R u94 (R Z1550 u86 86) 94),(R (R (R Z5386 u48 48) u86 86) u102 102),(R u94 (R Z1550 u86 86) 94),(R u94 (R Z1550 u86 86) 94)⟩,⟨(R Z2672 u20 20),Z6436,(R Z2672 u20 20),(R Z2672 u20 20)⟩,⟨Z3434,Z7150,Z3434,Z3434⟩⟩,⟨⟨(R u94 Z717 94),(R (R Z5052 u48 48) u76 76),(R u94 Z717 94),(R u94 Z717 94)⟩,⟨Z1897,(R Z5728 u48 48),Z1897,Z1897⟩,⟨(R Z2881 u24 24),Z6672,(R Z2881 u24 24),(R Z2881 u24 24)⟩,⟨Z3677,(R (R Z7471 u104 104) u116 116),Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3876,Z7807,(R u65 Z116 65)⟩,⟨(R u88 Z1156 88),(R (R Z5222 u20 20) u84 84),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨Z2231,(R Z5857 u48 48),Z2231,Z2231⟩,⟨(R u63 Z3127 63),Z6873,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u15 Z315 15),(R Z4817 u102 102),(R u15 Z315 15),(R u15 Z315 15)⟩,⟨Z1387,(R (R (R Z5293 u20 20) u84 84) u106 106),Z1387,Z1387⟩,⟨(R u49 Z2510 49),Z6120,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u127 Z3263 127),(R Z7020 u104 104),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u79 Z550 79),(R (R Z4944 u76 76) u86 86),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u94 (R u88 Z1643 88) 94),Z5418,(R u94 (R u88 Z1643 88) 94),(R u94 (R u88 Z1643 88) 94)⟩,⟨(R u113 Z2744 113),Z6488,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3491,Z7299,Z3491,Z3491⟩⟩,⟨⟨(R u79 Z744 79),(R (R Z5071 u20 20) u84 84),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1944,Z5762,Z1944,Z1944⟩,⟨(R u113 Z2952 113),Z6718,(R u113 Z2952 113),(R u113 Z2952 113)⟩,⟨Z3701,(R Z7598 u104 104),Z3701,Z3701⟩⟩⟩,⟨⟨⟨(R Z167 u20 20),(R (R Z4214 u20 20) u84 84),(R Z7837 u116 116),(R Z167 u20 20)⟩,⟨(R u88 (R Z1232 u86 86) 88),(R (R (R Z5243 u20 20) u48 48) u84 84),(R u88 (R Z1232 u86 86) 88),(R u88 (R Z1232 u86 86) 88)⟩,⟨Z2318,Z5957,Z2318,Z2318⟩,⟨Z3182,(R Z6898 u116 116),Z3182,Z3182⟩⟩,⟨⟨Z364,(R Z4876 u106 106),Z364,Z364⟩,⟨Z1413,(R (R Z5310 u20 20) u84 84),Z1413,Z1413⟩,⟨(R u113 (R Z2540 u97 97) 113),Z6166,(R u113 (R Z2540 u97 97) 113),(R u113 (R Z2540 u97 97) 113)⟩,⟨(R u127 Z3299 127),(R Z7065 u116 116),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨(R u15 Z621 15),(R (R Z4998 u48 48) u76 76),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1782,(R Z5559 u106 106),Z1782,Z1782⟩,⟨Z2777,Z6600,Z2777,Z2777⟩,⟨Z3555,Z7371,Z3555,Z3555⟩⟩,⟨⟨(R u15 Z764 15),Z5142,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R Z2028 u104 104),(R (R Z5789 u102 102) u106 106),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨Z2989,(R Z6741 u104 104),Z2989,Z2989⟩,⟨Z3735,(R Z7653 u104 104),Z3735,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3810,(R Z7686 u116 116),(R u65 Z21 65)⟩,⟨(R (R Z941 u17 17) u20 20),(R Z5177 u106 106),(R (R Z941 u17 17) u20 20),(R (R Z941 u17 17) u20 20)⟩,⟨Z2105,(R (R Z5813 u48 48) u102 102),Z2105,Z2105⟩,⟨(R u63 Z3037 63),Z6816,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u65 Z238 65),(R Z4745 u76 76),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u18 Z1303 18),(R (R (R Z5264 u20 20) u48 48) u84 84),(R u18 Z1303 18),(R u18 Z1303 18)⟩,⟨Z2365,Z6024,Z2365,Z2365⟩,⟨Z3220,(R Z6964 u104 104),Z3220,Z3220⟩⟩,⟨⟨(R u65 Z440 65),(R Z4908 u76 76),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u94 Z1527 94),(R (R Z5369 u48 48) u86 86),(R u94 Z1527 94),(R u94 Z1527 94)⟩,⟨(R u113 Z2635 113),Z6286,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3380,Z7114,Z3380,Z3380⟩⟩,⟨⟨(R Z697 u30 30),(R (R Z5032 u48 48) u76 76),(R Z697 u30 30),(R Z697 u30 30)⟩,⟨(R u108 (R u98 Z1846 98) 108),(R (R Z5634 u48 48) u106 106),(R u108 (R u98 Z1846 98) 108),(R u108 (R u98 Z1846 98) 108)⟩,⟨(R u127 Z2841 127),(R (R Z6644 u104 104) u116 116),(R u127 Z2841 127),(R u127 Z2841 127)⟩,⟨Z3620,Z7432,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3849,Z7792,(R u65 Z63 65)⟩,⟨(R Z1072 u86 86),(R (R (R Z5202 u20 20) u84 84) u86 86),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R Z2159 u44 44),(R (R Z5839 u48 48) u106 106),(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R Z3094 u44 44),Z6857,(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨Z275,(R (R (R Z4777 u20 20) u84 84) u106 106),Z275,Z275⟩,⟨Z1356,(R (R (R (R Z5281 u20 20) u48 48) u84 84) u102 102),Z1356,Z1356⟩,⟨Z2401,Z6079,Z2401,Z2401⟩,⟨(R u127 Z3250 127),Z7005,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z484,(R (R (R Z4929 u20 20) u76 76) u84 84),Z484,Z484⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z5393 u48 48) u86 86),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2706 49),Z6445,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3452,(R (R Z7155 u104 104) u116 116),Z3452,Z3452⟩⟩,⟨⟨(R u15 Z728 15),(R (R Z5059 u20 20) u84 84),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R (R Z1920 u97 97) u102 102),Z5738,(R (R Z1920 u97 97) u102 102),(R (R Z1920 u97 97) u102 102)⟩,⟨(R Z2885 u24 24),Z6696,(R Z2885 u24 24),(R Z2885 u24 24)⟩,⟨Z3683,Z7477,Z3683,Z3683⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3881,(R Z7816 u116 116),(R u65 Z127 65)⟩,⟨(R u88 Z1162 88),(R (R (R Z5226 u20 20) u84 84) u102 102),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨(R u108 Z2274 108),(R Z5864 u48 48),(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨(R u63 Z3140 63),(R Z6881 u116 116),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u79 Z328 79),Z4851,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1392,(R (R (R Z5297 u20 20) u84 84) u106 106),Z1392,Z1392⟩,⟨(R u49 Z2516 49),Z6140,(R u49 Z2516 49),(R u49 Z2516 49)⟩,⟨(R u63 Z3268 63),Z7025,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u79 Z557 79),(R Z4966 u76 76),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u88 Z1652 88),Z5510,(R u88 Z1652 88),(R u88 Z1652 88)⟩,⟨Z2755,Z6572,Z2755,Z2755⟩,⟨Z3498,(R Z7325 u104 104),Z3498,Z3498⟩⟩,⟨⟨(R u79 Z748 79),(R (R Z5081 u86 86) u106 106),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1977,Z5767,Z1977,Z1977⟩,⟨(R u113 Z2958 113),(R Z6724 u104 104),(R u113 Z2958 113),(R u113 Z2958 113)⟩,⟨Z3707,(R Z7605 u104 104),Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),(R (R Z4246 u20 20) u84 84),Z7842,(R (R Z191 u76 76) u84 84)⟩,⟨(R Z1260 u17 17),(R (R Z5247 u20 20) u84 84),(R Z1260 u17 17),(R Z1260 u17 17)⟩,⟨Z2328,Z5966,Z2328,Z2328⟩,⟨(R Z3199 u30 30),Z6923,(R Z3199 u30 30),(R Z3199 u30 30)⟩⟩,⟨⟨(R Z377 u24 24),Z4881,(R Z377 u24 24),(R Z377 u24 24)⟩,⟨Z1433,(R Z5327 u86 86),Z1433,Z1433⟩,⟨(R u49 (R u18 Z2545 18) 49),Z6236,(R u49 (R u18 Z2545 18) 49),(R u49 (R u18 Z2545 18) 49)⟩,⟨Z3318,Z7074,Z3318,Z3318⟩⟩,⟨⟨(R u79 Z645 79),(R Z5010 u76 76),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1788,(R Z5567 u106 106),Z1788,Z1788⟩,⟨Z2790,Z6615,Z2790,Z2790⟩,⟨Z3566,(R Z7379 u104 104),Z3566,Z3566⟩⟩,⟨⟨(R u79 Z788 79),Z5149,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z2036,(R Z5794 u102 102),Z2036,Z2036⟩,⟨Z2995,Z6746,Z2995,Z2995⟩,⟨Z3745,Z7659,Z3745,Z3745⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3817,Z7772,(R u65 Z28 65)⟩,⟨(R Z965 u84 84),Z5181,(R Z965 u84 84),(R Z965 u84 84)⟩,⟨Z2121,(R (R Z5819 u48 48) u106 106),Z2121,Z2121⟩,⟨(R u127 Z3051 127),(R Z6822 u104 104),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z251,(R (R Z4751 u20 20) u84 84),Z251,Z251⟩,⟨(R u94 Z1315 94),(R (R (R Z5268 u20 20) u84 84) u102 102),(R u94 Z1315 94),(R u94 Z1315 94)⟩,⟨(R Z2369 u48 48),Z6031,(R Z2369 u48 48),(R Z2369 u48 48)⟩,⟨Z3224,Z6969,Z3224,Z3224⟩⟩,⟨⟨(R u65 Z449 65),(R Z4915 u76 76),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u94 Z1533 94),(R (R Z5375 u86 86) u106 106),(R u94 Z1533 94),(R u94 Z1533 94)⟩,⟨Z2653,Z6316,Z2653,Z2653⟩,⟨Z3395,(R Z7138 u104 104),Z3395,Z3395⟩⟩,⟨⟨Z706,(R (R (R Z5038 u48 48) u76 76) u106 106),Z706,Z706⟩,⟨Z1871,(R Z5683 u48 48),Z1871,Z1871⟩,⟨(R u127 Z2850 127),(R Z6650 u104 104),(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3647,Z7455,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z70 65) 98),Z3861,(R Z7797 u104 104),(R u98 (R u65 Z70 65) 98)⟩,⟨(R u18 Z1083 18),(R (R (R Z5207 u20 20) u84 84) u86 86),(R u18 Z1083 18),(R u18 Z1083 18)⟩,⟨(R Z2212 u44 44),(R Z5846 u106 106),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3101,(R Z6863 u104 104),Z3101,Z3101⟩⟩,⟨⟨(R (R Z296 u86 86) u102 102),(R (R Z4783 u20 20) u84 84),(R (R Z296 u86 86) u102 102),(R (R Z296 u86 86) u102 102)⟩,⟨Z1370,(R (R (R Z5285 u20 20) u84 84) u106 106),Z1370,Z1370⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z6091 u116 116),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u127 Z3254 127),(R Z7009 u104 104),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R (R Z509 u76 76) u106 106),(R (R (R (R Z4933 u20 20) u48 48) u76 76) u84 84),(R (R Z509 u76 76) u106 106),(R (R Z509 u76 76) u106 106)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z5400 u86 86) u106 106),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2719 49),Z6460,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3458,Z7161,Z3458,Z3458⟩⟩,⟨⟨(R u15 Z733 15),(R (R Z5063 u20 20) u84 84),(R u15 Z733 15),(R u15 Z733 15)⟩,⟨Z1927,(R (R Z5754 u102 102) u106 106),Z1927,Z1927⟩,⟨Z2912,(R Z6704 u116 116),Z2912,Z2912⟩,⟨Z3689,Z7485,Z3689,Z3689⟩⟩⟩,⟨⟨⟨Z141,Z3886,(R Z7821 u104 104),Z141⟩,⟨Z1181,(R (R Z5230 u20 20) u84 84),Z1181,Z1181⟩,⟨(R u108 (R (R Z2290 u76 76) u106 106) 108),Z5903,(R u108 (R (R Z2290 u76 76) u106 106) 108),(R u108 (R (R Z2290 u76 76) u106 106) 108)⟩,⟨(R u127 Z3154 127),Z6886,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u79 Z340 79),(R Z4861 u106 106),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1397,(R (R Z5301 u20 20) u84 84),Z1397,Z1397⟩,⟨(R u113 Z2526 113),Z6147,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u127 Z3291 127),Z7033,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨Z579,(R Z4976 u76 76),Z579,Z579⟩,⟨(R u98 Z1754 98),Z5534,(R u98 Z1754 98),(R u98 Z1754 98)⟩,⟨Z2766,Z6580,Z2766,Z2766⟩,⟨Z3524,Z7341,Z3524,Z3524⟩⟩,⟨⟨(R u79 Z754 79),(R Z5106 u102 102),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z2002,(R Z5771 u106 106),Z2002,Z2002⟩,⟨Z2977,Z6729,Z2977,Z2977⟩,⟨Z3715,(R Z7614 u104 104),Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u1 Z199 1),(R (R Z4606 u48 48) u102 102),(R Z7852 u116 116),(R u1 Z199 1)⟩,⟨Z1283,(R (R (R Z5251 u20 20) u84 84) u106 106),Z1283,Z1283⟩,⟨Z2342,Z5996,Z2342,Z2342⟩,⟨(R Z3203 u30 30),Z6930,(R Z3203 u30 30),(R Z3203 u30 30)⟩⟩,⟨⟨(R u88 Z385 88),(R Z4887 u106 106),(R u88 Z385 88),(R u88 Z385 88)⟩,⟨(R (R Z1445 u76 76) u84 84),(R (R Z5333 u86 86) u106 106),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨(R u113 Z2572 113),Z6248,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3324,Z7080,Z3324,Z3324⟩⟩,⟨⟨(R u79 Z657 79),(R Z5015 u76 76),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1808,Z5572,Z1808,Z1808⟩,⟨(R (R Z2803 u86 86) u102 102),(R Z6620 u116 116),(R (R Z2803 u86 86) u102 102),(R (R Z2803 u86 86) u102 102)⟩,⟨Z3582,(R Z7385 u116 116),Z3582,Z3582⟩⟩,⟨⟨(R Z810 u76 76),Z5156,(R Z810 u76 76),(R Z810 u76 76)⟩,⟨Z2043,(R (R (R Z5798 u48 48) u102 102) u106 106),Z2043,Z2043⟩,⟨Z3006,(R Z6776 u116 116),Z3006,Z3006⟩,⟨Z3756,(R Z7667 u104 104),Z3756,Z3756⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3774,Z7674,(R u1 Z7 1)⟩,⟨(R (R u18 (R Z886 u17 17) 18) u20 20),(R Z5162 u102 102),(R (R u18 (R Z886 u17 17) 18) u20 20),(R (R u18 (R Z886 u17 17) 18) u20 20)⟩,⟨Z2053,(R Z5804 u102 102),Z2053,Z2053⟩,⟨(R Z3015 u106 106),(R Z6786 u104 104),(R Z3015 u106 106),(R Z3015 u106 106)⟩⟩,⟨⟨(R u65 Z221 65),(R (R Z4735 u76 76) u86 86),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u18 Z1290 18),(R (R Z5257 u20 20) u84 84),(R u18 Z1290 18),(R u18 Z1290 18)⟩,⟨Z2348,Z6008,Z2348,Z2348⟩,⟨(R u94 Z3213 94),(R Z6939 u104 104),(R u94 Z3213 94),(R u94 Z3213 94)⟩⟩,⟨⟨Z406,(R Z4898 u48 48),Z406,Z406⟩,⟨(R u94 Z1478 94),(R Z5341 u86 86),(R u94 Z1478 94),(R u94 Z1478 94)⟩,⟨(R u49 Z2596 49),(R Z6266 u104 104),(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3352,(R Z7104 u116 116),Z3352,Z3352⟩⟩,⟨⟨Z682,(R (R Z5023 u76 76) u102 102),Z682,Z682⟩,⟨(R Z1815 u97 97),Z5600,(R Z1815 u97 97),(R Z1815 u97 97)⟩,⟨(R u63 Z2815 63),(R Z6629 u104 104),(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3613,Z7415,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3829,(R Z7778 u104 104),(R u1 Z36 1)⟩,⟨Z1025,(R (R (R Z5194 u20 20) u84 84) u86 86),Z1025,Z1025⟩,⟨(R Z2135 u97 97),Z5827,(R Z2135 u97 97),(R Z2135 u97 97)⟩,⟨(R u127 Z3063 127),Z6828,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z267,(R Z4764 u48 48),Z267,Z267⟩,⟨Z1324,(R (R Z5274 u20 20) u84 84),Z1324,Z1324⟩,⟨Z2384,Z6067,Z2384,Z2384⟩,⟨(R u63 Z3238 63),Z6976,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z471,(R (R (R Z4922 u20 20) u76 76) u84 84),Z471,Z471⟩,⟨(R u94 Z1545 94),(R (R (R Z5383 u86 86) u102 102) u106 106),(R u94 Z1545 94),(R u94 Z1545 94)⟩,⟨(R Z2669 u20 20),Z6343,(R Z2669 u20 20),(R Z2669 u20 20)⟩,⟨Z3418,Z7146,Z3418,Z3418⟩⟩,⟨⟨(R u94 Z714 94),(R Z5046 u76 76),(R u94 Z714 94),(R u94 Z714 94)⟩,⟨Z1892,(R (R Z5721 u48 48) u102 102),Z1892,Z1892⟩,⟨Z2870,(R Z6664 u116 116),Z2870,Z2870⟩,⟨Z3668,Z7466,Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3873,Z7804,(R u1 Z103 1)⟩,⟨(R Z1153 u24 24),(R (R (R Z5215 u20 20) u84 84) u106 106),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R u108 Z2223 108),Z5854,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R Z3119 u116 116),Z6870,(R Z3119 u116 116),(R Z3119 u116 116)⟩⟩,⟨⟨(R u15 Z302 15),(R Z4797 u86 86),(R u15 Z302 15),(R u15 Z302 15)⟩,⟨Z1381,(R (R Z5290 u20 20) u84 84),Z1381,Z1381⟩,⟨(R u108 Z2493 108),Z6106,(R u108 Z2493 108),(R u108 Z2493 108)⟩,⟨(R u127 Z3259 127),(R Z7016 u104 104),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u15 Z519 15),(R (R Z4939 u76 76) u86 86),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R (R Z1628 u24 24) u30 30),(R Z5410 u86 86),(R (R Z1628 u24 24) u30 30),(R (R Z1628 u24 24) u30 30)⟩,⟨(R u113 Z2738 113),Z6480,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3467,Z7172,Z3467,Z3467⟩⟩,⟨⟨(R u15 Z741 15),(R (R Z5068 u20 20) u84 84),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1938,(R Z5759 u102 102),Z1938,Z1938⟩,⟨(R u113 Z2943 113),Z6713,(R u113 Z2943 113),(R u113 Z2943 113)⟩,⟨Z3696,Z7576,Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),(R (R Z4198 u20 20) u84 84),(R (R Z7830 u104 104) u116 116),(R Z164 u20 20)⟩,⟨(R u88 (R (R Z1229 u84 84) u86 86) 88),(R (R Z5236 u20 20) u84 84),(R u88 (R (R Z1229 u84 84) u86 86) 88),(R u88 (R (R Z1229 u84 84) u86 86) 88)⟩,⟨Z2295,(R Z5943 u116 116),Z2295,Z2295⟩,⟨(R u127 Z3166 127),(R Z6894 u104 104),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z349,(R (R Z4872 u48 48) u102 102),Z349,Z349⟩,⟨Z1406,(R (R (R Z5307 u20 20) u48 48) u84 84),Z1406,Z1406⟩,⟨(R u113 Z2534 113),(R Z6160 u116 116),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u127 Z3296 127),Z7059,(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨(R Z591 u44 44),(R Z4983 u76 76),(R Z591 u44 44),(R Z591 u44 44)⟩,⟨(R (R (R u98 (R Z1763 u97 97) 98) u102 102) u106 106),(R (R Z5555 u48 48) u102 102),(R (R (R u98 (R Z1763 u97 97) 98) u102 102) u106 106),(R (R (R u98 (R Z1763 u97 97) 98) u102 102) u106 106)⟩,⟨Z2774,Z6595,Z2774,Z2774⟩,⟨Z3542,(R Z7367 u116 116),Z3542,Z3542⟩⟩,⟨⟨(R u15 Z760 15),Z5121,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R Z2024 u104 104),Z5786,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨Z2986,Z6736,Z2986,Z2986⟩,⟨Z3722,(R Z7630 u116 116),Z3722,Z3722⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u17 17),Z3797,Z7683,(R (R u1 Z18 1) u17 17)⟩,⟨Z917,(R Z5173 u106 106),Z917,Z917⟩,⟨Z2086,(R Z5808 u102 102),Z2086,Z2086⟩,⟨(R u63 Z3023 63),Z6792,(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z4742 u76 76) u102 102),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u18 Z1297 18),(R (R (R Z5261 u20 20) u84 84) u106 106),(R u18 Z1297 18),(R u18 Z1297 18)⟩,⟨Z2356,(R Z6019 u116 116),Z2356,Z2356⟩,⟨Z3217,Z6945,Z3217,Z3217⟩⟩,⟨⟨(R u1 Z426 1),(R (R (R Z4904 u20 20) u76 76) u84 84),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u94 Z1482 94),(R Z5363 u86 86),(R u94 Z1482 94),(R u94 Z1482 94)⟩,⟨(R u113 Z2632 113),Z6278,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3375,Z7110,Z3375,Z3375⟩⟩,⟨⟨(R Z694 u30 30),(R (R Z5027 u76 76) u102 102),(R Z694 u30 30),(R Z694 u30 30)⟩,⟨Z1825,(R Z5623 u102 102),Z1825,Z1825⟩,⟨(R u127 Z2834 127),(R Z6640 u104 104),(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3617,Z7426,Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z41 1) 18),Z3842,Z7783,(R u18 (R u1 Z41 1) 18)⟩,⟨Z1065,(R (R (R (R Z5199 u20 20) u84 84) u86 86) u102 102),Z1065,Z1065⟩,⟨Z2155,Z5835,Z2155,Z2155⟩,⟨Z3080,Z6854,Z3080,Z3080⟩⟩,⟨⟨Z271,(R (R Z4774 u20 20) u84 84),Z271,Z271⟩,⟨(R Z1338 u82 82),(R (R (R (R Z5278 u20 20) u84 84) u102 102) u106 106),(R Z1338 u82 82),(R Z1338 u82 82)⟩,⟨(R Z2397 u106 106),(R Z6073 u104 104),(R Z2397 u106 106),(R Z2397 u106 106)⟩,⟨(R u63 Z3247 63),Z6981,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z478,(R (R (R Z4926 u20 20) u76 76) u84 84),Z478,Z478⟩,⟨(R u94 (R Z1551 u86 86) 94),(R (R Z5388 u86 86) u102 102),(R u94 (R Z1551 u86 86) 94),(R u94 (R Z1551 u86 86) 94)⟩,⟨(R Z2673 u20 20),(R Z6440 u116 116),(R Z2673 u20 20),(R Z2673 u20 20)⟩,⟨Z3437,Z7151,Z3437,Z3437⟩⟩,⟨⟨Z719,(R (R Z5053 u48 48) u76 76),Z719,Z719⟩,⟨Z1911,Z5730,Z1911,Z1911⟩,⟨(R Z2882 u24 24),(R Z6691 u116 116),(R Z2882 u24 24),(R Z2882 u24 24)⟩,⟨Z3679,(R Z7472 u104 104),Z3679,Z3679⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3878,(R Z7812 u116 116),(R u65 Z117 65)⟩,⟨(R u88 Z1158 88),(R (R Z5223 u20 20) u84 84),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z2235,Z5860,Z2235,Z2235⟩,⟨(R u63 Z3128 63),(R Z6878 u116 116),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u15 Z317 15),(R Z4819 u106 106),(R u15 Z317 15),(R u15 Z317 15)⟩,⟨Z1388,(R (R (R (R Z5294 u20 20) u48 48) u84 84) u106 106),Z1388,Z1388⟩,⟨(R u49 Z2511 49),Z6135,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3264,(R Z7021 u104 104),Z3264,Z3264⟩⟩,⟨⟨(R u79 Z551 79),(R (R (R Z4945 u76 76) u86 86) u106 106),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u94 (R u88 Z1646 88) 94),(R Z5460 u48 48),(R u94 (R u88 Z1646 88) 94),(R u94 (R u88 Z1646 88) 94)⟩,⟨(R u113 Z2745 113),Z6490,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3493,(R Z7304 u116 116),Z3493,Z3493⟩⟩,⟨⟨(R u79 Z745 79),(R (R Z5072 u20 20) u84 84),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1948,Z5763,Z1948,Z1948⟩,⟨(R u113 Z2953 113),Z6719,(R u113 Z2953 113),(R u113 Z2953 113)⟩,⟨Z3703,Z7601,Z3703,Z3703⟩⟩⟩,⟨⟨⟨Z180,(R (R (R Z4218 u20 20) u84 84) u102 102),Z7838,Z180⟩,⟨(R u88 (R (R Z1234 u84 84) u86 86) 88),(R (R Z5244 u20 20) u84 84),(R u88 (R (R Z1234 u84 84) u86 86) 88),(R u88 (R (R Z1234 u84 84) u86 86) 88)⟩,⟨Z2319,Z5958,Z2319,Z2319⟩,⟨Z3188,Z6899,Z3188,Z3188⟩⟩,⟨⟨Z366,Z4877,Z366,Z366⟩,⟨(R Z1420 u20 20),(R (R Z5311 u20 20) u84 84),(R Z1420 u20 20),(R Z1420 u20 20)⟩,⟨Z2541,Z6167,Z2541,Z2541⟩,⟨(R u127 Z3300 127),Z7066,(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨(R u15 Z622 15),(R (R Z5003 u76 76) u102 102),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1783,Z5560,Z1783,Z1783⟩,⟨Z2778,(R Z6603 u104 104),Z2778,Z2778⟩,⟨Z3557,(R Z7374 u116 116),Z3557,Z3557⟩⟩,⟨⟨(R u15 Z766 15),(R Z5144 u48 48),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z2031,(R Z5790 u102 102),Z2031,Z2031⟩,⟨Z2990,Z6742,Z2990,Z2990⟩,⟨Z3739,Z7654,Z3739,Z3739⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3811,Z7687,(R u65 Z22 65)⟩,⟨Z961,Z5178,Z961,Z961⟩,⟨Z2107,(R Z5814 u102 102),Z2107,Z2107⟩,⟨(R u127 Z3045 127),Z6817,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z4747 u48 48) u76 76),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1304,(R (R Z5265 u20 20) u84 84),Z1304,Z1304⟩,⟨Z2366,Z6027,Z2366,Z2366⟩,⟨(R u94 Z3221 94),Z6965,(R u94 Z3221 94),(R u94 Z3221 94)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4910 u76 76),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u94 Z1529 94),(R Z5371 u86 86),(R u94 Z1529 94),(R u94 Z1529 94)⟩,⟨(R u113 Z2636 113),Z6288,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3392,(R Z7115 u116 116),Z3392,Z3392⟩⟩,⟨⟨(R u94 Z703 94),(R Z5033 u76 76),(R u94 Z703 94),(R u94 Z703 94)⟩,⟨(R u98 Z1848 98),Z5642,(R u98 Z1848 98),(R u98 Z1848 98)⟩,⟨(R u127 Z2846 127),(R Z6645 u104 104),(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3642,Z7433,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z65 65) 98),Z3854,(R Z7794 u116 116),(R u98 (R u65 Z65 65) 98)⟩,⟨(R Z1074 u86 86),(R (R (R (R Z5204 u20 20) u48 48) u84 84) u86 86),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R (R Z2162 u34 34) u44 44),(R Z5840 u106 106),(R (R Z2162 u34 34) u44 44),(R (R Z2162 u34 34) u44 44)⟩,⟨(R Z3096 u44 44),(R Z6860 u116 116),(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨Z284,(R (R (R Z4780 u20 20) u48 48) u84 84),Z284,Z284⟩,⟨Z1364,(R (R (R Z5282 u20 20) u84 84) u102 102),Z1364,Z1364⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6080,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3251 127),(R Z7006 u116 116),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R Z506 u76 76),(R (R (R (R Z4930 u20 20) u76 76) u84 84) u106 106),(R Z506 u76 76),(R Z506 u76 76)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5395 u86 86),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2707 49),Z6446,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3454,(R Z7156 u104 104),Z3454,Z3454⟩⟩,⟨⟨(R u15 Z730 15),(R (R Z5060 u20 20) u84 84),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R (R Z1922 u97 97) u102 102),Z5742,(R (R Z1922 u97 97) u102 102),(R (R Z1922 u97 97) u102 102)⟩,⟨(R u88 Z2889 88),Z6699,(R u88 Z2889 88),(R u88 Z2889 88)⟩,⟨Z3684,Z7478,Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3882,Z7817,(R u65 Z128 65)⟩,⟨Z1167,(R (R Z5227 u20 20) u84 84),Z1167,Z1167⟩,⟨(R u108 Z2276 108),(R Z5865 u48 48),(R u108 Z2276 108),(R u108 Z2276 108)⟩,⟨(R u127 Z3151 127),(R Z6882 u116 116),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u79 Z331 79),(R Z4852 u106 106),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1393,(R (R Z5298 u20 20) u84 84),Z1393,Z1393⟩,⟨(R u49 Z2518 49),(R Z6142 u104 104),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u63 Z3269 63),Z7026,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R Z562 u76 76),(R Z4968 u76 76),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5519,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2756,(R Z6575 u104 104),Z2756,Z2756⟩,⟨Z3500,Z7331,Z3500,Z3500⟩⟩,⟨⟨(R u79 Z749 79),(R Z5098 u48 48),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1978,(R Z5768 u106 106),Z1978,Z1978⟩,⟨Z2965,Z6725,Z2965,Z2965⟩,⟨Z3708,(R Z7609 u116 116),Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u84 84),Z4530,(R Z7849 u116 116),(R (R Z192 u76 76) u84 84)⟩,⟨Z1262,(R (R Z5248 u20 20) u84 84),Z1262,Z1262⟩,⟨Z2329,Z5968,Z2329,Z2329⟩,⟨(R Z3200 u30 30),(R Z6925 u104 104),(R Z3200 u30 30),(R Z3200 u30 30)⟩⟩,⟨⟨(R Z378 u24 24),(R Z4883 u106 106),(R Z378 u24 24),(R Z378 u24 24)⟩,⟨(R (R Z1441 u76 76) u84 84),(R Z5330 u86 86),(R (R Z1441 u76 76) u84 84),(R (R Z1441 u76 76) u84 84)⟩,⟨(R u49 Z2546 49),Z6242,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3319,(R Z7075 u104 104),Z3319,Z3319⟩⟩,⟨⟨(R u79 Z646 79),(R (R Z5012 u76 76) u102 102),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1789,(R (R Z5568 u48 48) u106 106),Z1789,Z1789⟩,⟨(R Z2800 u102 102),Z6616,(R Z2800 u102 102),(R Z2800 u102 102)⟩,⟨Z3572,(R (R Z7380 u104 104) u116 116),Z3572,Z3572⟩⟩,⟨⟨(R u79 Z792 79),(R Z5150 u106 106),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z2037,(R Z5795 u102 102),Z2037,Z2037⟩,⟨Z2998,Z6747,Z2998,Z2998⟩,⟨Z3746,(R Z7660 u104 104),Z3746,Z3746⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3823,(R Z7773 u116 116),(R u65 Z29 65)⟩,⟨(R Z966 u84 84),Z5182,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R (R Z2130 u97 97) u106 106),(R Z5820 u106 106),(R (R Z2130 u97 97) u106 106),(R (R Z2130 u97 97) u106 106)⟩,⟨(R u127 Z3056 127),Z6823,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z256,Z4754,Z256,Z256⟩,⟨Z1317,(R (R Z5269 u20 20) u84 84),Z1317,Z1317⟩,⟨(R Z2370 u48 48),Z6032,(R Z2370 u48 48),(R Z2370 u48 48)⟩,⟨(R u63 Z3232 63),Z6970,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u65 Z450 65),(R (R Z4917 u48 48) u76 76),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u94 Z1536 94),(R Z5376 u86 86),(R u94 Z1536 94),(R u94 Z1536 94)⟩,⟨Z2658,Z6318,Z2658,Z2658⟩,⟨Z3397,(R Z7142 u116 116),Z3397,Z3397⟩⟩,⟨⟨(R u94 Z707 94),(R Z5042 u76 76),(R u94 Z707 94),(R u94 Z707 94)⟩,⟨Z1873,(R (R Z5689 u48 48) u106 106),Z1873,Z1873⟩,⟨(R u127 Z2852 127),(R Z6651 u104 104),(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3649,(R Z7458 u116 116),Z3649,Z3649⟩⟩⟩,⟨⟨⟨Z88,Z3863,(R Z7799 u104 104),Z88⟩,⟨Z1086,(R (R Z5208 u20 20) u84 84),Z1086,Z1086⟩,⟨(R Z2214 u44 44),(R (R Z5847 u48 48) u106 106),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u108 Z3107 108),(R Z6865 u104 104),(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨(R (R Z297 u86 86) u102 102),(R Z4788 u86 86),(R (R Z297 u86 86) u102 102),(R (R Z297 u86 86) u102 102)⟩,⟨Z1371,(R (R Z5286 u20 20) u84 84),Z1371,Z1371⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6092 u116 116),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3255 127),Z7010,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R Z510 u106 106),(R (R (R Z4934 u20 20) u76 76) u84 84),(R Z510 u106 106),(R Z510 u106 106)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z5402 u86 86) u106 106),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2727 113),Z6464,(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3460,(R Z7167 u116 116),Z3460,Z3460⟩⟩,⟨⟨(R u15 Z734 15),(R (R (R Z5064 u20 20) u84 84) u102 102),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z1928,(R Z5755 u102 102),Z1928,Z1928⟩,⟨(R u49 Z2920 49),(R Z6707 u116 116),(R u49 Z2920 49),(R u49 Z2920 49)⟩,⟨Z3690,(R Z7486 u116 116),Z3690,Z3690⟩⟩⟩,⟨⟨⟨Z146,(R Z4034 u48 48),(R Z7822 u104 104),Z146⟩,⟨(R u88 Z1216 88),(R (R (R Z5231 u20 20) u48 48) u84 84),(R u88 Z1216 88),(R u88 Z1216 88)⟩,⟨(R u108 (R (R Z2291 u76 76) u106 106) 108),Z5907,(R u108 (R (R Z2291 u76 76) u106 106) 108),(R u108 (R (R Z2291 u76 76) u106 106) 108)⟩,⟨(R u127 Z3162 127),Z6888,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u79 Z341 79),Z4863,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1398,(R (R Z5302 u20 20) u84 84),Z1398,Z1398⟩,⟨(R u113 Z2527 113),Z6148,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u127 Z3292 127),(R Z7034 u116 116),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R Z587 u44 44),(R Z4977 u76 76),(R Z587 u44 44),(R Z587 u44 44)⟩,⟨(R (R (R u98 (R Z1759 u97 97) 98) u102 102) u106 106),(R Z5538 u48 48),(R (R (R u98 (R Z1759 u97 97) 98) u102 102) u106 106),(R (R (R u98 (R Z1759 u97 97) 98) u102 102) u106 106)⟩,⟨Z2767,Z6587,Z2767,Z2767⟩,⟨Z3525,Z7342,Z3525,Z3525⟩⟩,⟨⟨(R u79 Z755 79),(R Z5108 u106 106),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z2015,(R Z5773 u106 106),Z2015,Z2015⟩,⟨Z2978,Z6730,Z2978,Z2978⟩,⟨Z3716,(R (R Z7615 u104 104) u116 116),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),(R (R Z4658 u48 48) u106 106),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1285,(R (R Z5253 u20 20) u84 84),Z1285,Z1285⟩,⟨Z2343,Z6000,Z2343,Z2343⟩,⟨Z3208,Z6931,Z3208,Z3208⟩⟩,⟨⟨(R u88 Z391 88),(R Z4888 u106 106),(R u88 Z391 88),(R u88 Z391 88)⟩,⟨(R (R Z1446 u76 76) u84 84),(R Z5335 u86 86),(R (R Z1446 u76 76) u84 84),(R (R Z1446 u76 76) u84 84)⟩,⟨(R u113 (R u98 Z2573 98) 113),Z6258,(R u113 (R u98 Z2573 98) 113),(R u113 (R u98 Z2573 98) 113)⟩,⟨Z3325,Z7081,Z3325,Z3325⟩⟩,⟨⟨(R u79 Z659 79),(R Z5019 u76 76),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1809,(R Z5577 u48 48),Z1809,Z1809⟩,⟨(R (R Z2804 u86 86) u102 102),Z6623,(R (R Z2804 u86 86) u102 102),(R (R Z2804 u86 86) u102 102)⟩,⟨Z3589,Z7386,Z3589,Z3589⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z5157 u102 102),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z2046,(R (R Z5799 u102 102) u106 106),Z2046,Z2046⟩,⟨Z3009,Z6777,Z3009,Z3009⟩,⟨Z3763,(R Z7669 u104 104),Z3763,Z3763⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30612 ok30612)
