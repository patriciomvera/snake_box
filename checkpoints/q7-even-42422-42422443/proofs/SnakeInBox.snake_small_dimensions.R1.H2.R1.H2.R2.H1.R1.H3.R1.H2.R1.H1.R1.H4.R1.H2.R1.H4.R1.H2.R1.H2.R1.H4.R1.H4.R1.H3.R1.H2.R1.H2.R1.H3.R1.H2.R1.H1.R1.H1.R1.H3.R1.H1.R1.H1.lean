import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1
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
private def s37176 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3457359) (lf 990900775847247920) (lf 57349)) (node (lf 1466531) (lf 7600842263873569800208) (lf 1466531) (lf 1466531)) (node (lf 15637979273) (lf 1135020364117213262) (lf 15637979273) (lf 15637979273)) (node (lf 16980484325) (lf 1098953083654209544) (lf 16980484325) (lf 16980484325))) (node (node (lf 11342585993) (lf 3408255) (lf 9002920942854914785348) (lf 11342585993)) (node (lf 1433647) (lf 100061195714584) (lf 1433647) (lf 1433647)) (node (lf 102158438002440724053245970) (lf 1062924286098661384) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 9150697582724241866934) (lf 945837291111579668) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 3422773267) (lf 878307491728326696) (lf 3422773267) (lf 3422773267)) (node (lf 135802102669491) (lf 1134992876326518812) (lf 135802102669491) (lf 135802102669491)) (node (lf 121510733439179) (lf 14966997074) (lf 121510733439179) (lf 121510733439179)) (node (lf 141304224719069) (lf 120957688315946) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 51131384569877) (lf 117660831105108) (lf 51131384569877) (lf 51131384569877)) (node (lf 8389140541) (lf 963865983540953134) (lf 8389140541) (lf 8389140541)) (node (lf 7852597349) (lf 1004418179181199434) (lf 7852597349) (lf 7852597349)) (node (lf 3473689) (lf 129756465823826) (lf 3473689) (lf 3473689)))) (node (node (node (lf 1335435) (lf 3539287) (lf 1044953867785797680) (lf 1335435)) (node (lf 8486322021408760414342) (lf 1008911879311458320) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 15772377291) (lf 123159664312404) (lf 15772377291) (lf 15772377291)) (node (lf 62129454063665) (lf 101164465455116) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 1155085) (lf 107212048302096) (lf 9002956974950468698186) (lf 1155085)) (node (lf 35737416622121) (lf 117653516222488) (lf 35737416622121) (lf 35737416622121)) (node (lf 64327672045651) (lf 972854491702034444) (lf 64327672045651) (lf 64327672045651)) (node (lf 136905775325369) (lf 7453367392674450538516) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 46731190542357) (lf 963865988708352046) (lf 46731190542357) (lf 46731190542357)) (node (lf 31339772715033) (lf 1008906383363850280) (lf 31339772715033) (lf 31339772715033)) (node (lf 15101305051) (lf 122606687223846) (lf 15101305051) (lf 15101305051)) (node (lf 115457138689183988937637950) (lf 16375513136) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 8117288054694580748428) (lf 1117010368419266646) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 96716463925156082222497824) (lf 864791191529979958) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 7986798631) (lf 1004421478253002834) (lf 7986798631) (lf 7986798631)) (node (lf 3227943) (lf 972868784883105830) (lf 3227943) (lf 3227943)))) (node (node (node (lf 13221601413) (lf 3211625) (lf 945857082320977976) (lf 13221601413)) (node (lf 128105521160359) (lf 1008923973939544080) (lf 128105521160359) (lf 128105521160359)) (node (lf 129757137682628) (lf 123159664525398) (lf 129757137682628) (lf 129757137682628)) (node (lf 16846315699) (lf 945832893065068556) (lf 16846315699) (lf 16846315699))) (node (node (lf 5301985295) (lf 119859854393368) (lf 5301985295) (lf 5301985295)) (node (lf 3959873587) (lf 1135043453861691416) (lf 3959873587) (lf 3959873587)) (node (lf 1761367) (lf 972858889748545556) (lf 1761367) (lf 1761367)) (node (lf 9445854496202495295672) (lf 1062930883168305172) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 14429642899) (lf 1135014320695902262) (lf 14429642899) (lf 14429642899)) (node (lf 105565532897448) (lf 9150512894450206359592) (lf 105565532897448) (lf 105565532897448)) (node (lf 1827035) (lf 134153237332016) (lf 1827035) (lf 1827035)) (node (lf 2105473) (lf 134152767569976) (lf 2105473) (lf 2105473))) (node (node (lf 1319063) (lf 136350381572208) (lf 1319063) (lf 1319063)) (node (lf 1630403) (lf 981886979388637242) (lf 1630403) (lf 1630403)) (node (lf 66528037642281) (lf 1062972122370768988) (lf 66528037642281) (lf 66528037642281)) (node (lf 3424567) (lf 97860561813552) (lf 3424567) (lf 3424567)))) (node (node (node (lf 13356032135) (lf 3408249) (lf 1098986069003108412) (lf 13356032135)) (node (lf 1053944579064422562) (lf 85769423388696) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 1071978770998051014) (lf 1004379691844468744) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 136355885498596) (lf 115458653700116) (lf 136355885498596) (lf 136355885498596))) (node (node (lf 44531361882121) (lf 85767544397852) (lf 44531361882121) (lf 44531361882121)) (node (lf 7852154901) (lf 7600923335263932383260) (lf 7852154901) (lf 7852154901)) (node (lf 66526426882073) (lf 1564732) (lf 66526426882073) (lf 66526426882073)) (node (lf 2072701) (lf 11140726822) (lf 2072701) (lf 2072701))) (node (node (lf 3959660571) (lf 981891934036115520) (lf 3959660571) (lf 3959660571)) (node (lf 1126004372998078618) (lf 1135030262674980904) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1990885) (lf 990899676537126980) (lf 1990885) (lf 1990885)) (node (lf 3219847) (lf 129755526299716) (lf 3219847) (lf 3219847))) (node (node (lf 2214830097) (lf 7084252365015470014480) (lf 2214830097) (lf 2214830097)) (node (lf 12027736550504384708614) (lf 1008923977160769600) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 8255266859) (lf 111059801817096) (lf 8255266859) (lf 8255266859)) (node (lf 3178821) (lf 108856349261872) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 90119) (lf 3244369) (lf 972888576092618800) (lf 90119)) (node (lf 88859811120682653817520134) (lf 783705507516235792) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 127556637982856) (lf 9150548944137946316878) (lf 127556637982856) (lf 127556637982856)) (node (lf 7584210991) (lf 8117513223126915891208) (lf 7584210991) (lf 7584210991))) (node (node (lf 2885902347) (lf 107215269134371) (lf 8560235113882099269700) (lf 2885902347)) (node (lf 96218744414351) (lf 102260219002904) (lf 96218744414351) (lf 96218744414351)) (node (lf 133605092909203) (lf 9396019212) (lf 133605092909203) (lf 133605092909203)) (node (lf 66528306077753) (lf 1062930883168043028) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 10403094675) (lf 123158389915688) (lf 10403094675) (lf 10403094675)) (node (lf 9076653869361651925158) (lf 123155772211228) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 8191345281055680184474) (lf 14765514844) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 1153060609606975724) (lf 11945787440) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 85837127663781805736280084) (lf 15033983060) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 8389107741) (lf 1116988373153251374) (lf 8389107741) (lf 8389107741)) (node (lf 7852564549) (lf 1004423676739420234) (lf 7852564549) (lf 7852564549)) (node (lf 3375389) (lf 129756868477016) (lf 3375389) (lf 3375389)))) (node (node (node (lf 7158066364012550996100) (lf 3277145) (lf 1062970465587003440) (lf 7158066364012550996100)) (node (lf 26940786663433) (lf 7896134284241535614992) (lf 26940786663433) (lf 26940786663433)) (node (lf 129207314768011) (lf 119854284357716) (lf 129207314768011) (lf 129207314768011)) (node (lf 1990771) (lf 111060070252556) (lf 1990771) (lf 1990771))) (node (node (lf 86321394720907) (lf 89620666875928) (lf 1098993765584617552) (lf 86321394720907)) (node (lf 62125695688721) (lf 136347495596056) (lf 62125695688721) (lf 62125695688721)) (node (lf 64327135158293) (lf 1044912086343999500) (lf 64327135158293) (lf 64327135158293)) (node (lf 136905641238745) (lf 8117450179329202356244) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 85771907383428) (lf 1116988376039227438) (lf 85771907383428) (lf 85771907383428)) (node (lf 8120705081) (lf 837761895305265192) (lf 8120705081) (lf 8120705081)) (node (lf 14832853149) (lf 990885382885965866) (lf 14832853149) (lf 14832853149)) (node (lf 2105567) (lf 118759201898546) (lf 2105567) (lf 2105567))) (node (node (lf 990879889489035404) (lf 119857707090010) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 96718788228421268019740704) (lf 100063075008566) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 15638257863) (lf 1062964968028889170) (lf 15638257863) (lf 15638257863)) (node (lf 3391789) (lf 882796791798988838) (lf 3391789) (lf 3391789)))) (node (node (node (lf 1543577607) (lf 3244397) (lf 1098979471933276216) (lf 1543577607)) (node (lf 127555698237606) (lf 123154966904848) (lf 127555698237606) (lf 127555698237606)) (node (lf 129757137633420) (lf 1135024762163953750) (lf 129757137633420) (lf 129757137633420)) (node (lf 68727597867123) (lf 972854491232043020) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 13892722831) (lf 13087146008) (lf 13892722831) (lf 13892722831)) (node (lf 133602945163411) (lf 756690506821730332) (lf 133602945163411) (lf 133602945163411)) (node (lf 119311441748167) (lf 12819152934) (lf 119311441748167) (lf 119311441748167)) (node (lf 8389615675) (lf 8560235087493820203028) (lf 8389615675) (lf 8389615675))) (node (node (lf 48929945346069) (lf 102265520816186) (lf 48929945346069) (lf 48929945346069)) (node (lf 136352328261800) (lf 92366493614120) (lf 136352328261800) (lf 136352328261800)) (node (lf 1013431976714764448) (lf 107764957872188) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 8658034801) (lf 655420) (lf 8658034801) (lf 8658034801))) (node (node (lf 1269911) (lf 1135043458626453624) (lf 1269911) (lf 1269911)) (node (lf 1459221260487139394) (lf 123157785477178) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 13282196226605860044840) (lf 6789032397843495747592) (lf 13282196226605860044840) (lf 13282196226605860044840)) (node (lf 3359035) (lf 101159096746032) (lf 3359035) (lf 3359035)))) (node (node (node (lf 13745036271621) (lf 3539321) (lf 129749620490300) (lf 13745036271621)) (node (lf 4094042155) (lf 927833887449874456) (lf 4094042155) (lf 4094042155)) (node (lf 8781650092016033906830) (lf 74773166424072) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 8121147479) (lf 129752305074196) (lf 8121147479) (lf 8121147479))) (node (node (lf 82209907429036952849072136) (lf 981891931620196380) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 7852236821) (lf 9150449837458353291292) (lf 7852236821) (lf 7852236821)) (node (lf 15101272279) (lf 13154115652) (lf 15101272279) (lf 15101272279)) (node (lf 68727329366077) (lf 127554489745446) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 10537361555) (lf 107215269527616) (lf 10537361555) (lf 10537361555)) (node (lf 4362575931) (lf 819750795330633774) (lf 4362575931) (lf 4362575931)) (node (lf 1990887) (lf 1099000917779185732) (lf 1990887) (lf 1990887)) (node (lf 3350935) (lf 120959567364166) (lf 3350935) (lf 3350935))) (node (node (lf 4362346513) (lf 702640714223419408) (lf 4362346513) (lf 4362346513)) (node (lf 15503909063) (lf 981890279399964736) (lf 15503909063) (lf 15503909063)) (node (lf 15906726091) (lf 129751499767816) (lf 15906726091) (lf 15906726091)) (node (lf 3293509) (lf 118753161871408) (lf 3293509) (lf 3293509))))) (node (node (node (node (lf 1138821) (lf 3162451) (lf 118753162035248) (lf 1138821)) (node (lf 100616656707719) (lf 819734304535265296) (lf 100616656707719) (lf 100616656707719)) (node (lf 12175328519692063694914) (lf 9150566958536455831630) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 16040911055) (lf 666609713886167052) (lf 16040911055) (lf 16040911055))) (node (node (lf 10403029131) (lf 878294295977984016) (lf 9003002007648207601732) (lf 10403029131)) (node (lf 1071961176664260774) (lf 105560632983576) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 1089988771729391762) (lf 76972189777932) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 113643749955258445950943288) (lf 7453313349478921994260) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 14161207443) (lf 1135014319756378152) (lf 14161207443) (lf 14161207443)) (node (lf 1515577) (lf 1134992876326748188) (lf 1515577) (lf 1515577)) (node (lf 1810525) (lf 15570108511) (lf 1810525) (lf 1810525)) (node (lf 1153060609204256988) (lf 13288128560) (lf 1153060609204256988) (lf 1153060609204256988))) (node (node (lf 86322065875085) (lf 136352529055828) (lf 86322065875085) (lf 86322065875085)) (node (lf 516151) (lf 1008926174976098350) (lf 516151) (lf 516151)) (node (lf 16443613413) (lf 1098989367538040895) (lf 16443613413) (lf 16443613413)) (node (lf 3522845) (lf 134155183489116) (lf 3522845) (lf 3522845)))) (node (node (node (lf 4630585349) (lf 3539291) (lf 1099008059235991600) (lf 4630585349)) (node (lf 57727112241161) (lf 9298086833846011674640) (lf 57727112241161) (lf 57727112241161)) (node (lf 13624713357) (lf 138553498501204) (lf 13624713357) (lf 13624713357)) (node (lf 7718199347) (lf 120955675049996) (lf 7718199347) (lf 7718199347))) (node (node (lf 9731940485) (lf 107214597963800) (lf 1098999263142838352) (lf 9731940485)) (node (lf 4362477585) (lf 117655261069336) (lf 4362477585) (lf 4362477585)) (node (lf 64327403610181) (lf 9932890132) (lf 64327403610181) (lf 64327403610181)) (node (lf 141303956185273) (lf 8117459186528457113620) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 85771907383428) (lf 878307492667850806) (lf 85771907383428) (lf 85771907383428)) (node (lf 35737953443865) (lf 864783493069537320) (lf 35737953443865) (lf 35737953443865)) (node (lf 139103322218653) (lf 108858027065392) (lf 139103322218653) (lf 139103322218653)) (node (lf 2056415) (lf 12348522552) (lf 2056415) (lf 2056415))) (node (node (lf 778273) (lf 15033303075) (lf 778273) (lf 778273)) (node (lf 140750441922720) (lf 123157517041718) (lf 140750441922720) (lf 140750441922720)) (node (lf 16577781959) (lf 990910671653404760) (lf 16577781959) (lf 16577781959)) (node (lf 3457327) (lf 93463857463338) (lf 3457327) (lf 3457327)))) (node (node (node (lf 9597689991) (lf 3457393) (lf 1044936275599687736) (lf 9597689991)) (node (lf 127555698237576) (lf 1134986279256981520) (lf 127555698237576) (lf 127555698237576)) (node (lf 61028331806791) (lf 1135030266030424154) (lf 61028331806791) (lf 61028331806791)) (node (lf 68727329300565) (lf 9003001976861882023948) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 13892706439) (lf 878294296783290396) (lf 13892706439) (lf 13892706439)) (node (lf 1089971177395601554) (lf 783712104586002460) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 9076798002144061571270) (lf 1564720) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 16980599003) (lf 9003001981259928535060) (lf 16980599003) (lf 16980599003))) (node (node (lf 48932092846089) (lf 123158390063162) (lf 48932092846089) (lf 48932092846089)) (node (lf 67623924883483) (lf 963862686750916648) (lf 67623924883483) (lf 67623924883483)) (node (lf 843877) (lf 129749620613180) (lf 843877) (lf 843877)) (node (lf 17249050849) (lf 15570108476) (lf 17249050849) (lf 17249050849))) (node (node (lf 1237135) (lf 819734300642705424) (lf 1237135) (lf 1237135)) (node (lf 11953940565910645915652) (lf 927847083871420480) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 15638257833) (lf 8117233999950018412552) (lf 15638257833) (lf 15638257833)) (node (lf 3350935) (lf 101160438923312) (lf 3350935) (lf 3350935)))) (node (node (node (lf 9740061028098951421958) (lf 3391869) (lf 990910671452045372) (lf 9740061028098951421958)) (node (lf 7315365931) (lf 123156576927768) (lf 7315365931) (lf 7315365931)) (node (lf 1513271052884099088) (lf 1004413776705437704) (lf 1513271052884099088) (lf 1513271052884099088)) (node (lf 16712130791) (lf 7231871355800711905300) (lf 16712130791) (lf 16712130791))) (node (node (lf 720655664502898824) (lf 107212853608476) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 1499191) (lf 8043708243428550230044) (lf 1499191) (lf 1499191)) (node (lf 136354476007638) (lf 14966898758) (lf 136354476007638) (lf 136354476007638)) (node (lf 114852675792889672658419772) (lf 101166478721066) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 12550627475) (lf 113260637093966) (lf 12550627475) (lf 12550627475)) (node (lf 8389107771) (lf 8043645202929371578414) (lf 8389107771) (lf 8389107771)) (node (lf 1925315) (lf 972886377539240006) (lf 1925315) (lf 1925315)) (node (lf 3326217) (lf 129755928952906) (lf 3326217) (lf 3326217))) (node (node (lf 12953329809) (lf 7600815242275805528080) (lf 12953329809) (lf 12953329809)) (node (lf 14564253893) (lf 1116998268758130752) (lf 14564253893) (lf 14564253893)) (node (lf 16846250187) (lf 882780298319101960) (lf 16846250187) (lf 16846250187)) (node (lf 3227975) (lf 134148203708464) (lf 3227975) (lf 3227975))))) (node (node (node (node (lf 1138823) (lf 3359063) (lf 990907372917112880) (lf 1138823)) (node (lf 127005338427527) (lf 7600923328666862616592) (lf 127005338427527) (lf 127005338427527)) (node (lf 99740291233317385788735498) (lf 1135030265225117774) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 62129856946281) (lf 91268860657676) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 11476885643) (lf 107212048072720) (lf 9002956972751445442630) (lf 11476885643)) (node (lf 3288719401) (lf 963883575726948376) (lf 3288719401) (lf 3288719401)) (node (lf 48933972369477) (lf 1004413776973873164) (lf 48933972369477) (lf 48933972369477)) (node (lf 136905775554777) (lf 909808493555843092) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 7748434236364146507923) (lf 878307492130979886) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 8120639543) (lf 783718701655769128) (lf 8120639543) (lf 8120639543)) (node (lf 68725718556701) (lf 15839518828) (lf 68725718556701) (lf 68725718556701)) (node (lf 1007727) (lf 14496235568) (lf 1007727) (lf 1007727))) (node (node (lf 121506840682645) (lf 981902379597906006) (lf 121506840682645) (lf 121506840682645)) (node (lf 1564855) (lf 1135002771931398190) (lf 1564855) (lf 1564855)) (node (lf 1892455) (lf 122610311200848) (lf 1892455) (lf 1892455)) (node (lf 3490079) (lf 828753594659766310) (lf 3490079) (lf 3490079)))) (node (node (node (lf 9463472261) (lf 3162467) (lf 7969885250431186681906) (lf 9463472261)) (node (lf 57728185999369) (lf 79172354080784) (lf 57728185999369) (lf 57728185999369)) (node (lf 15906611397) (lf 1008926177660452950) (lf 15906611397) (lf 15906611397)) (node (lf 16443662515) (lf 765688905688498188) (lf 16443662515) (lf 16443662515))) (node (node (lf 1171471) (lf 10939432984) (lf 9003002015344788996178) (lf 1171471)) (node (lf 62125695639569) (lf 136354475212824) (lf 62125695639569) (lf 62125695639569)) (node (lf 51132995510293) (lf 891794096455729172) (lf 51132995510293) (lf 51132995510293)) (node (lf 9445854497302812360888) (lf 9002920916466635718676) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 3691192343) (lf 123158390030390) (lf 3691192343) (lf 3691192343)) (node (lf 106115288719529) (lf 9298023796645367906344) (lf 106115288719529) (lf 106115288719529)) (node (lf 778331) (lf 120952655151152) (lf 778331) (lf 778331)) (node (lf 2023615) (lf 118759604551736) (lf 2023615) (lf 2023615))) (node (node (lf 778263) (lf 136354475565176) (lf 778263) (lf 778263)) (node (lf 581699) (lf 1008911882130030650) (lf 581699) (lf 581699)) (node (lf 1908841) (lf 1062972122102333528) (lf 1908841) (lf 1908841)) (node (lf 3162419) (lf 828755793951522858) (lf 3162419) (lf 3162419)))) (node (node (node (lf 11208351879) (lf 3277173) (lf 9002956965054864048184) (lf 11208351879)) (node (lf 102816082649227) (lf 864776894657298456) (lf 102816082649227) (lf 102816082649227)) (node (lf 131405532717255) (lf 1135043453861691504) (lf 131405532717255) (lf 131405532717255)) (node (lf 139104933028069) (lf 101165002326036) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 26939175854093) (lf 837759151358033948) (lf 26939175854093) (lf 26939175854093)) (node (lf 3825623061) (lf 7084387479601361141788) (lf 3825623061) (lf 3825623061)) (node (lf 9076798001593970114710) (lf 14966734898) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16846250203) (lf 11140464678) (lf 16846250203) (lf 16846250203))) (node (node (lf 84628054252196339615170568) (lf 1135014320964337722) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 138001260109995) (lf 981877085260431400) (lf 138001260109995) (lf 138001260109995)) (node (lf 942187) (lf 945863680263340100) (lf 942187) (lf 942187)) (node (lf 17248821441) (lf 115461874925636) (lf 17248821441) (lf 17248821441))) (node (node (lf 1826959) (lf 79172353589264) (lf 1826959) (lf 1826959)) (node (lf 56630687948871) (lf 105560633147456) (lf 56630687948871) (lf 56630687948871)) (node (lf 16712016041) (lf 97865662087176) (lf 16712016041) (lf 16712016041)) (node (lf 3473729) (lf 1044936275599491120) (lf 3473729) (lf 3473729)))) (node (node (node (lf 11342520455) (lf 3506557) (lf 1099005860212703292) (lf 11342520455)) (node (lf 7315267597) (lf 864786790262095896) (lf 7315267597) (lf 7315267597)) (node (lf 50033618231379) (lf 972852292678778888) (lf 50033618231379) (lf 50033618231379)) (node (lf 16577880247) (lf 81367887380500) (lf 16577880247) (lf 16577880247))) (node (node (lf 87970662154376) (lf 783718705078321192) (lf 87970662154376) (lf 87970662154376)) (node (lf 93696104730989123407855638) (lf 963856087936303132) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 67626072694859) (lf 1564752) (lf 67626072694859) (lf 67626072694859)) (node (lf 114852675792886373586534460) (lf 111062083518506) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 14698373275) (lf 123159128072270) (lf 14698373275) (lf 14698373275)) (node (lf 532541) (lf 9298023799943902789678) (lf 532541) (lf 532541)) (node (lf 1597603) (lf 1098987168514752575) (lf 1597603) (lf 1597603)) (node (lf 3522833) (lf 16375513168) (lf 3522833) (lf 3522833))) (node (node (lf 319523) (lf 756683909751963664) (lf 319523) (lf 319523)) (node (lf 14564253833) (lf 981897974504915022) (lf 14564253833) (lf 14564253833)) (node (lf 8389501035) (lf 1062924286098276360) (lf 8389501035) (lf 8389501035)) (node (lf 3162443) (lf 990899676335603760) (lf 3162443) (lf 3162443)))))) (node (node (node (node (node (lf 90117) (lf 3490127) (lf 1044943972181000240) (lf 90117)) (node (lf 1368103) (lf 783705505637187600) (lf 1368103) (lf 1368103)) (node (lf 15638143113) (lf 8043744299713359953998) (lf 15638143113) (lf 15638143113)) (node (lf 138554371817700) (lf 882780299124572168) (lf 138554371817700) (lf 138554371817700))) (node (node (lf 756683911430455428) (lf 3473791) (lf 1098986069003206724) (lf 756683911430455428)) (node (lf 26941189349415) (lf 123157516566552) (lf 26941189349415) (lf 26941189349415)) (node (lf 102158438020455122562727954) (lf 1062972116733624328) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 2039929) (lf 972858889278455828) (lf 2039929) (lf 2039929))) (node (node (lf 5570256915) (lf 107213658685480) (lf 5570256915) (lf 5570256915)) (node (lf 101717107859607) (lf 8043744272225569259548) (lf 101717107859607) (lf 101717107859607)) (node (lf 138003542139091) (lf 14497079384) (lf 138003542139091) (lf 138003542139091)) (node (lf 141304224653533) (lf 127554758180906) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 51131384569869) (lf 119857706909780) (lf 51131384569869) (lf 51131384569869)) (node (lf 68723839311901) (lf 981880382318870574) (lf 68723839311901) (lf 68723839311901)) (node (lf 7047258181) (lf 972888576562495562) (lf 7047258181) (lf 7047258181)) (node (lf 3490073) (lf 134154512400466) (lf 3490073) (lf 3490073)))) (node (node (node (lf 1597579) (lf 3178841) (lf 1062968266563715120) (lf 1597579)) (node (lf 8486322024707295297670) (lf 864770300809052176) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 14698504331) (lf 117655261069396) (lf 14698504331) (lf 14698504331)) (node (lf 111225898279995991999184944) (lf 9395732492) (lf 111225898279995991999184944) (lf 111225898279995991999184944))) (node (node (lf 1946296333) (lf 1116982327450206224) (lf 9002983996548232970314) (lf 1946296333)) (node (lf 62125695688745) (lf 119852807913496) (lf 62125695688745) (lf 62125695688745)) (node (lf 51132995624981) (lf 1004421473555382284) (lf 51132995624981) (lf 51132995624981)) (node (lf 141303956283625) (lf 882786896194338836) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 1677893637) (lf 123156980588590) (lf 1677893637) (lf 1677893637)) (node (lf 66524279136281) (lf 819747498674798632) (lf 66524279136281) (lf 66524279136281)) (node (lf 139103322218715) (lf 1044926379995160614) (lf 139103322218715) (lf 139103322218715)) (node (lf 2105595) (lf 101167015591986) (lf 2105595) (lf 2105595))) (node (node (lf 990879889489084564) (lf 1135024766928781398) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 96718788228421268288241712) (lf 9150449851752004452406) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 6912794663) (lf 990907373118521426) (lf 6912794663) (lf 6912794663)) (node (lf 3309863) (lf 1044926379994775590) (lf 3309863) (lf 3309863)))) (node (node (node (lf 13221666949) (lf 3228009) (lf 990893079265771576) (lf 13221666949)) (node (lf 128104447402121) (lf 963849492611383312) (lf 128104447402121) (lf 128104447402121)) (node (lf 120959836651660) (lf 1117015867252473942) (lf 120959836651660) (lf 120959836651660)) (node (lf 16309182643) (lf 990868890009862156) (lf 16309182643) (lf 16309182643))) (node (node (lf 9731956875) (lf 15033720856) (lf 9731956875) (lf 9731956875)) (node (lf 92487031319406406267060242) (lf 7084306414808068325404) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 48934106587207) (lf 990873288258060308) (lf 48934106587207) (lf 48934106587207)) (node (lf 2056315) (lf 1098959680724140052) (lf 2056315) (lf 2056315))) (node (node (lf 12282159239) (lf 864793393975787578) (lf 12282159239) (lf 12282159239)) (node (lf 136352328261814) (lf 963862685006069800) (lf 136352328261814) (lf 136352328261814)) (node (lf 1827031) (lf 882806688410271800) (lf 1827031) (lf 1827031)) (node (lf 8658067577) (lf 13153894460) (lf 8658067577) (lf 8658067577))) (node (node (lf 1319055) (lf 136352529055856) (lf 1319055) (lf 1319055)) (node (lf 1663171) (lf 123157785247802) (lf 1663171) (lf 1663171)) (node (lf 13282196226605860044900) (lf 1062977062656868447) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3473719) (lf 97861903990832) (lf 3473719) (lf 3473719)))) (node (node (node (lf 7305658333200028598407) (lf 3424633) (lf 1062958370958917692) (lf 7305658333200028598407)) (node (lf 1053937981793255562) (lf 1116978477548142616) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 999912930287337614) (lf 12818907144) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 138554908754148) (lf 118757188632596) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 44533509398541) (lf 85767544659996) (lf 44533509398541) (lf 44533509398541)) (node (lf 4094107669) (lf 864776895999770652) (lf 4094107669) (lf 4094107669)) (node (lf 66526426865689) (lf 778300) (lf 66526426865689) (lf 66526426865689)) (node (lf 68727732084845) (lf 115459861659686) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 6107144219) (lf 123158188548160) (lf 6107144219) (lf 6107144219)) (node (lf 1126004372998013082) (lf 1116985074618597416) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 1876163) (lf 1044942872669577284) (lf 1876163) (lf 1876163)) (node (lf 3227907) (lf 134153572876356) (lf 3227907) (lf 3227907))) (node (node (lf 4362346525) (lf 7600761199080276983824) (lf 4362346525) (lf 4362346525)) (node (lf 14430101703) (lf 963875880890449984) (lf 14430101703) (lf 14430101703)) (node (lf 7181262891) (lf 118756383326216) (lf 7181262891) (lf 7181262891)) (node (lf 3195205) (lf 111055640952880) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 155655) (lf 3260753) (lf 990902974870536240) (lf 155655)) (node (lf 100617059377319) (lf 9150368766067990708240) (lf 100617059377319) (lf 100617059377319)) (node (lf 127557845958792) (lf 9298122896727891165262) (lf 127557845958792) (lf 127557845958792)) (node (lf 7449731119) (lf 9002956938666584981512) (lf 7449731119) (lf 7449731119))) (node (node (lf 5033385995) (lf 734172510832263184) (lf 9002956971651933814852) (lf 5033385995)) (node (lf 131403384971431) (lf 927847081589604376) (lf 131403384971431) (lf 131403384971431)) (node (lf 133605361344659) (lf 14966423564) (lf 133605361344659) (lf 133605361344659)) (node (lf 66528305946681) (lf 1098959680723877908) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 12013707411) (lf 92369916395560) (lf 12013707411) (lf 12013707411)) (node (lf 9076653869361651925142) (lf 1117015863360159772) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 9224371956933029675162) (lf 14764728412) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 1153060609606975708) (lf 12348489776) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 85837127663781805736280076) (lf 7516880931) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 8389107741) (lf 1135002771931168814) (lf 8389107741) (lf 8389107741)) (node (lf 15906709733) (lf 1044946171204460618) (lf 15906709733) (lf 15906709733)) (node (lf 3391773) (lf 134154915053656) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1089541) (lf 3359067) (lf 1098999263142838320) (lf 1089541)) (node (lf 57727649128487) (lf 8043708236831480463376) (lf 57727649128487) (lf 57727649128487)) (node (lf 8634058124478159274122) (lf 1117012562409111636) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 7986913395) (lf 9395896332) (lf 7986913395) (lf 7986913395))) (node (node (lf 9731940491) (lf 107212852920344) (lf 1044953867785797712) (lf 9731940491)) (node (lf 4362477609) (lf 138546787287064) (lf 4362477609) (lf 4362477609)) (node (lf 51133264076869) (lf 1062926485121916940) (lf 51133264076869) (lf 51133264076869)) (node (lf 136905641238713) (lf 8560172037099036901396) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 85771907383428) (lf 1135002774548742190) (lf 85771907383428) (lf 85771907383428)) (node (lf 3825541145) (lf 1008908582387138600) (lf 3825541145) (lf 3825541145)) (node (lf 139103053766813) (lf 105015708942384) (lf 139103053766813) (lf 139103053766813)) (node (lf 2105535) (lf 120958225186866) (lf 2105535) (lf 2105535))) (node (node (lf 270363) (lf 119859854573658) (lf 270363) (lf 270363)) (node (lf 106115624272032) (lf 1116992771199762486) (lf 106115624272032) (lf 106115624272032)) (node (lf 15638257831) (lf 1062972121699680338) (lf 15638257831) (lf 15638257831)) (node (lf 3457325) (lf 7969876236634862157862) (lf 3457325) (lf 3457325)))) (node (node (node (lf 2617319431) (lf 3285391) (lf 7748515317645549535288) (lf 2617319431)) (node (lf 127554691580040) (lf 1117015862554853392) (lf 127554691580040) (lf 127554691580040)) (node (lf 1695823) (lf 9298276023513268551766) (lf 1695823) (lf 1695823)) (node (lf 68727597867093) (lf 8117513225325939146764) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 11745222795) (lf 136350381572120) (lf 11745222795) (lf 11745222795)) (node (lf 133603213598867) (lf 9150341751067296202780) (lf 133603213598867) (lf 133603213598867)) (node (lf 119311441748119) (lf 14966636582) (lf 119311441748119) (lf 119311441748119)) (node (lf 8255135803) (lf 9002956945263654748180) (lf 8255135803) (lf 8255135803))) (node (node (lf 31337759285257) (lf 107214866645050) (lf 31337759285257) (lf 31337759285257)) (node (lf 33539064487979) (lf 1116985074618368040) (lf 33539064487979) (lf 33539064487979)) (node (lf 9445746397716005191840) (lf 107758515421244) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 8658034753) (lf 14093533244) (lf 8658034753) (lf 8658034753))) (node (node (lf 1269903) (lf 702640708586242064) (lf 1269903) (lf 1269903)) (node (lf 1459212463387459588) (lf 7896134310629814681664) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 13282196226605860028456) (lf 81372987424776) (lf 13282196226605860028456) (lf 13282196226605860028456)) (node (lf 3391803) (lf 882806686598234160) (lf 3391803) (lf 3391803)))) (node (node (node (lf 22541666230281) (lf 3187075) (lf 134148203872316) (lf 22541666230281)) (node (lf 3288686605) (lf 92364614205464) (lf 3288686605) (lf 3288686605)) (node (lf 62127843434513) (lf 882780300131205128) (lf 62127843434513) (lf 62127843434513)) (node (lf 8121147447) (lf 134150351650836) (lf 8121147447) (lf 8121147447))) (node (node (lf 79724190736521) (lf 123156242333724) (lf 79724190736521) (lf 79724190736521)) (node (lf 1387172460931514418) (lf 9298023790048298139676) (lf 1387172460931514418) (lf 1387172460931514418)) (node (lf 136904298930391) (lf 14966882372) (lf 136904298930391) (lf 136904298930391)) (node (lf 68727329235005) (lf 129753513033766) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 10537361547) (lf 1116999922857476160) (lf 10537361547) (lf 10537361547)) (node (lf 68723839311931) (lf 7600923345159537033262) (lf 68723839311931) (lf 68723839311931)) (node (lf 1892547) (lf 909835982755938374) (lf 1892547) (lf 1892547)) (node (lf 3178761) (lf 129755660517446) (lf 3178761) (lf 3178761))) (node (node (lf 10805813393) (lf 6420223621556246741008) (lf 10805813393) (lf 10805813393)) (node (lf 14430036103) (lf 123158188130368) (lf 14430036103) (lf 14430036103)) (node (lf 15906726059) (lf 134149546344456) (lf 15906726059) (lf 15906726059)) (node (lf 3342661) (lf 120952453562416) (lf 3342661) (lf 3342661))))) (node (node (node (node (lf 1204357) (lf 3195219) (lf 127550328799280) (lf 1204357)) (node (lf 127005875314855) (lf 9150404794865009737744) (lf 127005875314855) (lf 127005875314855)) (node (lf 12175256455500754599946) (lf 9298140911126400680014) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 16040911023) (lf 7748299120674179547148) (lf 16040911023) (lf 16040911023))) (node (node (lf 11476770955) (lf 837759150552727568) (lf 9003056050843736145988) (lf 11476770955)) (node (lf 1071961176664260750) (lf 1116998268757737496) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 1089990970752647314) (lf 882782499154460684) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 113643749955258445950812216) (lf 8707691946493453205524) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 12013756563) (lf 819750800632234030) (lf 12013756563) (lf 12013756563)) (node (lf 4362543159) (lf 7084333443002902364200) (lf 4362543159) (lf 4362543159)) (node (lf 68725718605909) (lf 15571083368) (lf 68725718605909) (lf 68725718605909)) (node (lf 1056891) (lf 13556596784) (lf 1056891) (lf 1056891))) (node (node (lf 121506572230805) (lf 138546787287075) (lf 121506572230805) (lf 121506572230805)) (node (lf 516143) (lf 981880383795314734) (lf 516143) (lf 516143)) (node (lf 15906676933) (lf 1099000918181838922) (lf 15906676933) (lf 15906676933)) (node (lf 3359007) (lf 129757942218856) (lf 3359007) (lf 3359007)))) (node (node (node (lf 1409392645) (lf 3277149) (lf 828760191998033970) (lf 1409392645)) (node (lf 31339370061833) (lf 963849490866536464) (lf 31339370061833) (lf 31339370061833)) (node (lf 15906611403) (lf 136347495825492) (lf 15906611403) (lf 15906611403)) (node (lf 16577896691) (lf 127552744914956) (lf 16577896691) (lf 16577896691))) (node (node (lf 10537279629) (lf 107214866432024) (lf 8117540285406610391122) (lf 10537279629)) (node (lf 7583834161) (lf 1135024762163740696) (lf 7583834161) (lf 7583834161)) (node (lf 48933972254741) (lf 14966489108) (lf 48933972254741) (lf 48933972254741)) (node (lf 141303956054201) (lf 9002902902068126203924) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 10470203524) (lf 927848737836482614) (lf 10470203524) (lf 10470203524)) (node (lf 66524816023593) (lf 1008911880922071080) (lf 66524816023593) (lf 66524816023593)) (node (lf 16980353181) (lf 12818448432) (lf 16980353181) (lf 16980353181)) (node (lf 2056383) (lf 107764488110136) (lf 2056383) (lf 2056383))) (node (node (lf 221207) (lf 15033720944) (lf 221207) (lf 221207)) (node (lf 1153027620231119008) (lf 1117015865104990262) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 16577781927) (lf 1004423677678944344) (lf 16577781927) (lf 16577781927)) (node (lf 3506479) (lf 972870983906361386) (lf 3506479) (lf 3506479)))) (node (node (node (lf 10134560903) (lf 3482023) (lf 1062950674377605176) (lf 10134560903)) (node (lf 1400875) (lf 9298275985030361579536) (lf 1400875) (lf 1400875)) (node (lf 61028197556295) (lf 136354475212912) (lf 61028197556295) (lf 61028197556295)) (node (lf 8389566549) (lf 93468420816916) (lf 8389566549) (lf 8389566549))) (node (node (lf 13892968591) (lf 783715955829489692) (lf 13892968591) (lf 13892968591)) (node (lf 1089973376418857106) (lf 7084369465202851627036) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 8191327264458147414166) (lf 778288) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 16980598971) (lf 8707908119275567382548) (lf 16980598971) (lf 16980598971))) (node (node (lf 84626873552489231146975240) (lf 102265521045562) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 94905178124558541550665754) (lf 9150548923247225389096) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 876645) (lf 891820484734795844) (lf 876645) (lf 876645)) (node (lf 17249050817) (lf 15838576700) (lf 17249050817) (lf 17249050817))) (node (node (lf 1564823) (lf 864770297587499024) (lf 1564823) (lf 1564823)) (node (lf 1876165) (lf 9150512907644345892928) (lf 1876165) (lf 1876165)) (node (lf 16712016101) (lf 91268592222216) (lf 16712016101) (lf 16712016101)) (node (lf 3375425) (lf 945857082320945200) (lf 3375425) (lf 3375425)))) (node (node (node (lf 9740061028098951421956) (lf 3416479) (lf 1098997064119550012) (lf 9740061028098951421956)) (node (lf 7315218445) (lf 92366493253656) (lf 7315218445) (lf 7315218445)) (node (lf 1513271052884099088) (lf 122604673957896) (lf 1513271052884099088) (lf 1513271052884099088)) (node (lf 16712130775) (lf 7969741118750436147220) (lf 16712130775) (lf 16712130775))) (node (node (lf 79724123619464) (lf 1116982328255512604) (lf 79724123619464) (lf 79724123619464)) (node (lf 30239992635415) (lf 1008919576698273820) (lf 30239992635415) (lf 30239992635415)) (node (lf 1794139) (lf 13557555274) (lf 1794139) (lf 1794139)) (node (lf 114852675792889672658288700) (lf 11408998442) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 14698111123) (lf 113262784577614) (lf 14698111123) (lf 14698111123)) (node (lf 4094124061) (lf 1008911881324724270) (lf 4094124061) (lf 4094124061)) (node (lf 1925283) (lf 990900776048754758) (lf 1925283) (lf 1925283)) (node (lf 3326221) (lf 14496235600) (lf 3326221) (lf 3326221))) (node (node (lf 15100813457) (lf 756683907872915472) (lf 15100813457) (lf 15100813457)) (node (lf 15637995717) (lf 1135012667536048192) (lf 15637995717) (lf 15637995717)) (node (lf 16846250155) (lf 74772159791112) (lf 16846250155) (lf 16846250155)) (node (lf 3260743) (lf 107757508788272) (lf 3260743) (lf 3260743))))) (node (node (node (node (lf 1204359) (lf 3424599) (lf 1062964968028782640) (lf 1204359)) (node (lf 6715398561535624495238) (lf 864770298930003984) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 14698537163) (lf 1135020364117442638) (lf 14698537163) (lf 14698537163)) (node (lf 62129722695761) (lf 93467883945996) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 13624369291) (lf 123156242235408) (lf 9003002008747719229510) (lf 13624369291)) (node (lf 4362477615) (lf 981897974504865816) (lf 4362477615) (lf 4362477615)) (node (lf 64327403610195) (lf 122604942393356) (lf 64327403610195) (lf 64327403610195)) (node (lf 136905775554745) (lf 972858889278554132) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 1220629) (lf 95663149137955) (lf 1220629) (lf 1220629)) (node (lf 35737953558569) (lf 7084369471799921393704) (lf 35737953558569) (lf 35737953558569)) (node (lf 1567320846287716436) (lf 16376127604) (lf 1567320846287716436) (lf 1567320846287716436)) (node (lf 1007711) (lf 14764703792) (lf 1007711) (lf 1007711))) (node (node (lf 121506840682637) (lf 123159664943190) (lf 121506840682637) (lf 121506840682637)) (node (lf 1564847) (lf 7600923349557583544374) (lf 1564847) (lf 1564847)) (node (lf 7986815079) (lf 129757338239056) (lf 7986815079) (lf 7986815079)) (node (lf 3522847) (lf 91263492030502) (lf 3522847) (lf 3522847)))) (node (node (node (lf 10000343173) (lf 3195235) (lf 8560262125584258891826) (lf 10000343173)) (node (lf 10920724719606218145800) (lf 1116971880478834704) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 14832672909) (lf 981902374027870294) (lf 14832672909) (lf 14832672909)) (node (lf 16577880275) (lf 828739301008605196) (lf 16577880275) (lf 16577880275))) (node (node (lf 3154255887) (lf 13086916632) (lf 9003056058540317540434) (lf 3154255887)) (node (lf 62126769446929) (lf 138553498501144) (lf 62126769446929) (lf 62126769446929)) (node (lf 64327672045589) (lf 909808494965243924) (lf 64327672045589) (lf 64327672045589)) (node (lf 9445854497302812229816) (lf 945837291111841812) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 5838675991) (lf 100066497790006) (lf 5838675991) (lf 5838675991)) (node (lf 136902151184567) (lf 927833887852838952) (lf 136902151184567) (lf 136902151184567)) (node (lf 778327) (lf 127556167467056) (lf 778327) (lf 778327)) (node (lf 1958111) (lf 120958627840056) (lf 1958111) (lf 1958111))) (node (node (lf 516111) (lf 136354475827320) (lf 516111) (lf 516111)) (node (lf 614467) (lf 864793390553235514) (lf 614467) (lf 614467)) (node (lf 66528037642343) (lf 1099000919121363032) (lf 66528037642343) (lf 66528037642343)) (node (lf 3375413) (lf 8707691958588081111082) (lf 3375413) (lf 3375413)))) (node (node (node (lf 13355835527) (lf 3309941) (lf 9003002001051137835064) (lf 13355835527)) (node (lf 129204361715851) (lf 927827290380009496) (lf 129204361715851) (lf 129204361715851)) (node (lf 113813078204559) (lf 105013293342740) (lf 113813078204559) (lf 113813078204559)) (node (lf 1135043461982863588) (lf 9932603412) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 44531361898509) (lf 864780749122306076) (lf 44531361898509) (lf 44531361898509)) (node (lf 7852204083) (lf 837755298235498524) (lf 7852204083) (lf 7852204083)) (node (lf 1777753) (lf 12819300408) (lf 1777753) (lf 1777753)) (node (lf 16846250171) (lf 101166210285606) (lf 16846250171) (lf 16846250171))) (node (node (lf 84628054252200188107210760) (lf 927848738507571264) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 138001260109979) (lf 9150566937645734903848) (lf 138001260109979) (lf 138001260109979)) (node (lf 106994141370981130044981282) (lf 1004418178778546244) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 1157563659344150720) (lf 118760409858116) (lf 1157563659344150720) (lf 1157563659344150720))) (node (node (lf 8191210140627507527822) (lf 1116971880478343184) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 12027736550504854511682) (lf 1116998268757901376) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 1117020816129425576) (lf 101164197019656) (lf 1117020816129425576) (lf 1117020816129425576)) (node (lf 3506497) (lf 1062950674377408560) (lf 3506497) (lf 3506497)))) (node (node (node (lf 92918464454789) (lf 3539325) (lf 8117459212916736180292) (lf 92918464454789)) (node (lf 7315365901) (lf 95663149137944) (lf 7315365901) (lf 7315365901)) (node (lf 63227757764691) (lf 990866691188293640) (lf 63227757764691) (lf 63227757764691)) (node (lf 16577781975) (lf 882786895388868628) (lf 16577781975) (lf 16577781975))) (node (node (lf 1204243) (lf 819747502097350696) (lf 1204243) (lf 1204243)) (node (lf 93696104730989123407757334) (lf 123155771981852) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 67626072694811) (lf 1826896) (lf 67626072694811) (lf 67626072694811)) (node (lf 139105067245805) (lf 11409162282) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 1286173) (lf 123159128334414) (lf 1286173) (lf 1286173)) (node (lf 4362575901) (lf 927837186387722286) (lf 4362575901) (lf 4362575901)) (node (lf 8929278100447367282850) (lf 1099000917913403462) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3375385) (lf 118761349382226) (lf 3375385) (lf 3375385))) (node (node (lf 417827) (lf 9150341744470226436112) (lf 417827) (lf 417827)) (node (lf 15637995657) (lf 123159127425102) (lf 15637995657) (lf 15637995657)) (node (lf 8389533805) (lf 1098953083654111240) (lf 8389533805) (lf 8389533805)) (node (lf 3195211) (lf 1098986069003108400) (lf 3195211) (lf 3195211)))))) (node (node (node (node (node (lf 286725) (lf 3178833) (lf 1062958370958917680) (lf 286725)) (node (lf 30239724216359) (lf 7895990169053459496976) (lf 30239724216359) (lf 30239724216359)) (node (lf 127557845958852) (lf 1008923978100293710) (lf 127557845958852) (lf 127557845958852)) (node (lf 1957999) (lf 945830694042075144) (lf 1957999) (lf 1957999))) (node (node (lf 1138699) (lf 3506559) (lf 7969939303522319876164) (lf 1138699)) (node (lf 91277957943850287122169870) (lf 100063074762776) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 133605361377491) (lf 666609717040283660) (lf 133605361377491) (lf 133605361377491)) (node (lf 66528440393833) (lf 990873288056373268) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 5570453523) (lf 963877533915988008) (lf 5570453523) (lf 5570453523)) (node (lf 135802102669479) (lf 1008923974744850460) (lf 135802102669479) (lf 135802102669479)) (node (lf 138003542139083) (lf 14496292952) (lf 138003542139083) (lf 138003542139083)) (node (lf 139104664527069) (lf 129753781469226) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 85835946946058649289785356) (lf 119859854393428) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 499741) (lf 123156979941422) (lf 499741) (lf 499741)) (node (lf 7852630117) (lf 1004421477716131914) (lf 7852630117) (lf 7852630117)) (node (lf 3522841) (lf 120960775323736) (lf 3522841) (lf 3522841)))) (node (node (node (lf 1335443) (lf 3211609) (lf 1098997064119550000) (lf 1335443)) (node (lf 1384489) (lf 9150449830861283524624) (lf 1384489) (lf 1384489)) (node (lf 15772246155) (lf 1135024762163740756) (lf 15772246155) (lf 15772246155)) (node (lf 111225898279995991998988336) (lf 107761535320076) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 1946263557) (lf 1116999919636250640) (lf 9003002010946742485066) (lf 1946263557)) (node (lf 35737416622097) (lf 15033073688) (lf 35737416622097) (lf 35737416622097)) (node (lf 64327135158341) (lf 990868890211549196) (lf 64327135158341) (lf 64327135158341)) (node (lf 141303956283609) (lf 7748515297854340235284) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 5704458261) (lf 123158389964846) (lf 5704458261) (lf 5704458261)) (node (lf 4362543145) (lf 9150404808059149271080) (lf 4362543145) (lf 4362543145)) (node (lf 123709890977949) (lf 882810541734133802) (lf 123709890977949) (lf 123709890977949)) (node (lf 2105591) (lf 11945869362) (lf 2105591) (lf 2105591))) (node (node (lf 990879889489084556) (lf 123159933378650) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 96718788228421268288241696) (lf 1008919578443104310) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 16040927463) (lf 1004423677276291154) (lf 16040927463) (lf 16040927463)) (node (lf 3326247) (lf 1062940778772693030) (lf 3326247) (lf 3326247)))) (node (node (node (lf 882786900221427845) (lf 3309929) (lf 1044936275599523896) (lf 882786900221427845)) (node (lf 128105521160329) (lf 9298122862643030704144) (lf 128105521160329) (lf 128105521160329)) (node (lf 129755929673868) (lf 1135030265761988694) (lf 129755929673868) (lf 129755929673868)) (node (lf 9224480056519836713138) (lf 1044912086343614476) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 9731956871) (lf 15033983000) (lf 9731956871) (lf 9731956871)) (node (lf 102816619585683) (lf 756690504942682140) (lf 102816619585683) (lf 102816619585683)) (node (lf 103367511432038939215151126) (lf 1044916484390510612) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 8389615723) (lf 7969939277134040809492) (lf 8389615723) (lf 8389615723))) (node (node (lf 14429642887) (lf 878307492936286266) (lf 14429642887) (lf 14429642887)) (node (lf 136351858475176) (lf 981877083783987240) (lf 136351858475176) (lf 136351858475176)) (node (lf 1827023) (lf 909828286174543928) (lf 1827023) (lf 1827023)) (node (lf 8658067569) (lf 13288128572) (lf 8658067569) (lf 8658067569))) (node (node (lf 1564833) (lf 138549404860528) (lf 1564833) (lf 1564833)) (node (lf 1728707) (lf 8043744288718243676218) (lf 1728707) (lf 1728707)) (node (lf 13282160193960349040680) (lf 76974940848136) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3506487) (lf 972875381952888880) (lf 3506487) (lf 3506487)))) (node (node (node (lf 1122313) (lf 3449251) (lf 1062960569982206012) (lf 1122313)) (node (lf 1053944578863022218) (lf 819747494782369816) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 1071978770998050958) (lf 9127583752) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 138555110105316) (lf 120956211920916) (lf 138555110105316) (lf 138555110105316))) (node (node (lf 44533509398537) (lf 107212853379100) (lf 44533509398537) (lf 44533509398537)) (node (lf 7852236857) (lf 1008911880116764700) (lf 7852236857) (lf 7852236857)) (node (lf 1549304248486510676) (lf 1826876) (lf 1549304248486510676) (lf 1549304248486510676)) (node (lf 70926889558125) (lf 118758396592166) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 6107389979) (lf 123158390112320) (lf 6107389979) (lf 6107389979)) (node (lf 9224227823600260169882) (lf 1134999473396514856) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1876131) (lf 1062957277017636932) (lf 1876131) (lf 1876131)) (node (lf 3285391) (lf 115462009143366) (lf 3285391) (lf 3285391))) (node (node (lf 2214797329) (lf 702640712344371216) (lf 2214797329) (lf 2214797329)) (node (lf 15503843527) (lf 9298122889031309770816) (lf 15503843527) (lf 15503843527)) (node (lf 16040960235) (lf 120955406614536) (lf 16040960235) (lf 16040960235)) (node (lf 3227973) (lf 5369200688) (lf 3227973) (lf 3227973))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3293521) (lf 1044946171204288560) (lf 77978150488493595035746308)) (node (lf 96218610196615) (lf 7084369458605781860368) (lf 96218610196615) (lf 96218610196615)) (node (lf 127557845942408) (lf 1008926177123582030) (lf 127557845942408) (lf 127557845942408)) (node (lf 16040943823) (lf 9003001974662858768392) (lf 16040943823) (lf 16040943823))) (node (node (lf 5033517067) (lf 878287698908119056) (lf 8117540277710028996676) (lf 5033517067)) (node (lf 131403384971407) (lf 105558753935384) (lf 131403384971407) (lf 131403384971407)) (node (lf 1089990970954113218) (lf 76972189679628) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 66527500640313) (lf 6789203541226405904404) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 14161191059) (lf 107213658914856) (lf 14161191059) (lf 14161191059)) (node (lf 9076653869361651826838) (lf 1135030261869674524) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 9224371956933029609626) (lf 14967079004) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 1153060609606910172) (lf 491568) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 85837127663780156267462668) (lf 10939662420) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 532543) (lf 1008923975952810030) (lf 532543) (lf 532543)) (node (lf 16443580645) (lf 1062960569982378058) (lf 16443580645) (lf 16443580645)) (node (lf 3440925) (lf 127558113624156) (lf 3440925) (lf 3440925)))) (node (node (node (lf 872488965) (lf 3391835) (lf 1062977062656868400) (lf 872488965)) (node (lf 31338833174537) (lf 1008919575892967440) (lf 31338833174537) (lf 31338833174537)) (node (lf 14832722117) (lf 15033303124) (lf 14832722117) (lf 14832722117)) (node (lf 8255348851) (lf 115458116829196) (lf 8255348851) (lf 8255348851))) (node (node (lf 10537246859) (lf 107213658325016) (lf 1062968266563715152) (lf 10537246859)) (node (lf 3288670225) (lf 981902372551442456) (lf 3288670225) (lf 3288670225)) (node (lf 64327672078421) (lf 1062972117002059788) (lf 64327672078421) (lf 64327672078421)) (node (lf 136905641107641) (lf 9002893894868871446548) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 10470203538) (lf 1135014320159031342) (lf 10470203538) (lf 10470203538)) (node (lf 8120639529) (lf 837761897184313384) (lf 8120639529) (lf 8120639529)) (node (lf 16980386013) (lf 107764957872176) (lf 16980386013) (lf 16980386013)) (node (lf 2056439) (lf 129754318340146) (lf 2056439) (lf 2056439))) (node (node (lf 270359) (lf 1117012567442522202) (lf 270359) (lf 270359)) (node (lf 140750441922744) (lf 1008923976489680950) (lf 140750441922744) (lf 140750441922744)) (node (lf 16040911047) (lf 1098993765584617535) (lf 16040911047) (lf 16040911047)) (node (lf 3359023) (lf 828755793683021866) (lf 3359023) (lf 3359023)))) (node (node (node (lf 4764803079) (lf 3375473) (lf 8117450199120411656248) (lf 4764803079)) (node (lf 1044936279962468488) (lf 1135030261064368144) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 44535523139655) (lf 123159932960858) (lf 44535523139655) (lf 44535523139655)) (node (lf 8389599349) (lf 9002956940865608237068) (lf 8389599349) (lf 8389599349))) (node (node (lf 13892706443) (lf 136352529055768) (lf 13892706443) (lf 13892706443)) (node (lf 837769598262853778) (lf 7084333436405832597532) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 135804116164807) (lf 12819185706) (lf 135804116164807) (lf 135804116164807)) (node (lf 16980599027) (lf 8117540251321749930004) (lf 16980599027) (lf 16980599027))) (node (node (lf 48929945329673) (lf 981891933633462330) (lf 48929945329673) (lf 48929945329673)) (node (lf 32439015923739) (lf 1134999473396285480) (lf 32439015923739) (lf 32439015923739)) (node (lf 1153045214564941984) (lf 14965932092) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 8657969217) (lf 14496235580) (lf 8657969217) (lf 8657969217))) (node (node (lf 1564827) (lf 756683904919994384) (lf 1564827) (lf 1564827)) (node (lf 1459221259480481796) (lf 8043708263219759530048) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 16712016103) (lf 666607514862911496) (lf 16712016103) (lf 16712016103)) (node (lf 3440955) (lf 891813885987192880) (lf 3440955) (lf 3440955)))) (node (node (node (lf 9740061023700435124228) (lf 3219847) (lf 972892974139195452) (lf 9740061023700435124228)) (node (lf 7315267627) (lf 963862685005709336) (lf 7315267627) (lf 7315267627)) (node (lf 184725470322766) (lf 891787499385962504) (lf 184725470322766) (lf 184725470322766)) (node (lf 7986667575) (lf 747678905225494548) (lf 7986667575) (lf 7986667575))) (node (node (lf 88520417976457) (lf 123158389817372) (lf 88520417976457) (lf 88520417976457)) (node (lf 11363716799950966112276) (lf 927827290783072284) (lf 11363716799950966112276) (lf 11363716799950966112276)) (node (lf 16711885015) (lf 13289119814) (lf 16711885015) (lf 16711885015)) (node (lf 68726792364093) (lf 134151559610406) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 12550643867) (lf 1135012670153392192) (lf 12550643867) (lf 12550643867)) (node (lf 499771) (lf 864786791604420654) (lf 499771) (lf 499771)) (node (lf 1892515) (lf 945864779774967878) (lf 1892515) (lf 1892515)) (node (lf 3211529) (lf 118760812511306) (lf 3211529) (lf 3211529))) (node (node (lf 12953329821) (lf 6715371526736136437776) (lf 12953329821) (lf 12953329821)) (node (lf 127008023109831) (lf 1117015865776078912) (lf 127008023109831) (lf 127008023109831)) (node (lf 16040943819) (lf 747672308155727880) (lf 16040943819) (lf 16040943819)) (node (lf 3162439) (lf 127550328635440) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 1335429) (lf 3277139) (lf 134148203872304) (lf 1335429)) (node (lf 100617059360903) (lf 7084387473004291375120) (lf 100617059360903) (lf 100617059360903)) (node (lf 12175328513094792527882) (lf 123159127654478) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 16040714415) (lf 7969660049559096819724) (lf 16040714415) (lf 16040714415))) (node (node (lf 13624254603) (lf 864780748316999696) (lf 9002920943954426413126) (lf 13624254603)) (node (lf 1071961176664227982) (lf 1135012667535654936) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 8929206034056095482002) (lf 891789698409218060) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 113643749955258445145505848) (lf 882786895388966932) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 14161240211) (lf 837765199141748782) (lf 14161240211) (lf 14161240211)) (node (lf 3825655849) (lf 783718699776720936) (lf 3825655849) (lf 3825655849)) (node (lf 51133398294557) (lf 15839256684) (lf 51133398294557) (lf 51133398294557)) (node (lf 1056863) (lf 655408) (lf 1056863) (lf 1056863))) (node (node (lf 121506572230797) (lf 138546787287107) (lf 121506572230797) (lf 121506572230797)) (node (lf 1581247) (lf 123156980170798) (lf 1581247) (lf 1581247)) (node (lf 16443547845) (lf 122609640030288) (lf 16443547845) (lf 16443547845)) (node (lf 3408159) (lf 134155988795496) (lf 3408159) (lf 3408159)))) (node (node (node (lf 4630618117) (lf 3318163) (lf 7969822200036403380274) (lf 4630618117)) (node (lf 57728186064937) (lf 981863889644453904) (lf 57728186064937) (lf 57728186064937)) (node (lf 14832722061) (lf 138546787516500) (lf 14832722061) (lf 14832722061)) (node (lf 16846332147) (lf 129751768203276) (lf 16846332147) (lf 16846332147))) (node (node (lf 10537246853) (lf 107215269134360) (lf 9002984000946279481426) (lf 10537246853)) (node (lf 7583703057) (lf 123159932780568) (lf 7583703057) (lf 7583703057)) (node (lf 64327403610133) (lf 828743701672427540) (lf 64327403610133) (lf 64327403610133)) (node (lf 136904835801273) (lf 7748542319452104507412) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 1237015) (lf 107214598209590) (lf 1237015) (lf 1237015)) (node (lf 66524816023577) (lf 864783494948585512) (lf 66524816023577) (lf 66524816023577)) (node (lf 1135030266232520860) (lf 6375997488) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 2023663) (lf 12348686392) (lf 2023663) (lf 2023663))) (node (node (lf 221199) (lf 15033303107) (lf 221199) (lf 221199)) (node (lf 1597507) (lf 1116992771199991862) (lf 1597507) (lf 1597507)) (node (lf 15503777959) (lf 1044953867785855064) (lf 15503777959) (lf 15503777959)) (node (lf 3244337) (lf 1044928579018031146) (lf 3244337) (lf 3244337)))) (node (node (node (lf 11208302727) (lf 3506545) (lf 7969939296925250109496) (lf 11208302727)) (node (lf 3959808043) (lf 756690501989793816) (lf 3959808043) (lf 3959808043)) (node (lf 100949364644900102929465414) (lf 138553498501232) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 112434676557187077582389332) (lf 9932505108) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 7600842263877932630150) (lf 819744752848519196) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 8929061901273685835922) (lf 819740899725983772) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 9076798002144061571222) (lf 1826864) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16846315739) (lf 9003056024455457079316) (lf 16846315739) (lf 16846315739))) (node (node (lf 84628054144109948558278664) (lf 1116994973108994106) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 94905178124558541550600218) (lf 9298122875837170237480) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 876647) (lf 909834883244310596) (lf 876647) (lf 876647)) (node (lf 17249018081) (lf 16375513148) (lf 17249018081) (lf 17249018081))) (node (node (lf 1826967) (lf 79170474541072) (lf 1826967) (lf 1826967)) (node (lf 1613957) (lf 9298086860234290741312) (lf 1613957) (lf 1613957)) (node (lf 136904835899561) (lf 93467615510536) (lf 136904835899561) (lf 136904835899561)) (node (lf 3408193) (lf 972878680487821360) (lf 3408193) (lf 3408193)))) (node (node (node (lf 92918464454791) (lf 3441021) (lf 1044956066809086012) (lf 92918464454791)) (node (lf 4094042125) (lf 1116985074618007576) (lf 4094042125) (lf 4094042125)) (node (lf 184725470322704) (lf 945830694914506760) (lf 184725470322704) (lf 184725470322704)) (node (lf 16712130743) (lf 765693304540315668) (lf 16712130743) (lf 16712130743))) (node (node (lf 87970662170764) (lf 1116999920441557020) (lf 87970662170764) (lf 87970662170764)) (node (lf 65424633258023) (lf 927827292662120476) (lf 65424633258023) (lf 65424633258023)) (node (lf 51133398278219) (lf 13556768842) (lf 51133398278219) (lf 51133398278219)) (node (lf 114852675792889672121417788) (lf 107763548586026) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 12550627467) (lf 963883583041880142) (lf 12550627467) (lf 12550627467)) (node (lf 8389107771) (lf 864786793483468846) (lf 8389107771) (lf 8389107771)) (node (lf 1990851) (lf 1044943972181205062) (lf 1990851) (lf 1990851)) (node (lf 3457297) (lf 15570108496) (lf 3457297) (lf 3457297))) (node (node (lf 15101075617) (lf 7895963147455695224848) (lf 15101075617) (lf 15101075617)) (node (lf 13356277897) (lf 9298276011418640646208) (lf 13356277897) (lf 13356277897)) (node (lf 15772246187) (lf 990866690986606600) (lf 15772246187) (lf 15772246187)) (node (lf 3293511) (lf 945863679390810160) (lf 3293511) (lf 3293511))))) (node (node (node (node (lf 1597575) (lf 3473751) (lf 1098993765584617520) (lf 1597575)) (node (lf 8486322024707362447522) (lf 7896071233846752313360) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 15772278987) (lf 9298276019115222040654) (lf 15772278987) (lf 15772278987)) (node (lf 62129722695729) (lf 9395634188) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 13624500363) (lf 123158389719056) (lf 1098989367538090058) (lf 13624500363)) (node (lf 3288719377) (lf 123159127375896) (lf 3288719377) (lf 3288719377)) (node (lf 48933972369429) (lf 945832893937762316) (lf 48933972369429) (lf 48933972369429)) (node (lf 136905775456473) (lf 1098959680723976212) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 15944596496403) (lf 95663149309998) (lf 15944596496403) (lf 15944596496403)) (node (lf 35737953558553) (lf 7600878305864728363048) (lf 35737953558553) (lf 35737953558553)) (node (lf 1567303803656110108) (lf 16375513183) (lf 1567303803656110108) (lf 1567303803656110108)) (node (lf 974959) (lf 15570108464) (lf 974959) (lf 974959))) (node (node (lf 121506572181645) (lf 123159665205334) (lf 121506572181645) (lf 121506572181645)) (node (lf 1581121) (lf 864791189650931766) (lf 1581121) (lf 1581121)) (node (lf 7047274567) (lf 134155384815696) (lf 7047274567) (lf 7047274567)) (node (lf 3162407) (lf 891803990382477350) (lf 3162407) (lf 3162407)))) (node (node (node (lf 13221568645) (lf 3309923) (lf 882806686598266936) (lf 13221568645)) (node (lf 10920940896786848227336) (lf 1134986279256752144) (lf 10920940896786848227336) (lf 10920940896786848227336)) (node (lf 15906414733) (lf 9150566962934502342742) (lf 15906414733) (lf 15906414733)) (node (lf 16577880243) (lf 76969840869388) (lf 16577880243) (lf 16577880243))) (node (node (lf 5301739535) (lf 117658683621400) (lf 9003002018643323879512) (lf 5301739535)) (node (lf 91882494649641645491159056) (lf 136347495825432) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 64327135043605) (lf 945837291984273428) (lf 64327135043605) (lf 64327135043605)) (node (lf 9187586568371679461560) (lf 990873288056635412) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 5838921751) (lf 107214598438966) (lf 5838921751) (lf 5838921751)) (node (lf 136901614297257) (lf 1008919577503580200) (lf 136901614297257) (lf 136901614297257)) (node (lf 778319) (lf 127550328922160) (lf 778319) (lf 778319)) (node (lf 1958079) (lf 127555697705016) (lf 1958079) (lf 1958079))) (node (node (lf 86441664369572614215221262) (lf 138553498820732) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 680003) (lf 9298023806540972556346) (lf 680003) (lf 680003)) (node (lf 66527500754985) (lf 1044956066809110620) (lf 66527500754985) (lf 66527500754985)) (node (lf 3424565) (lf 1062942977796046890) (lf 3424565) (lf 3424565)))) (node (node (node (lf 11208417415) (lf 3252619) (lf 8707908139066776682552) (lf 11208417415)) (node (lf 129205167022219) (lf 85767544340504) (lf 129205167022219) (lf 129205167022219)) (node (lf 131405532717199) (lf 127556167467103) (lf 131405532717199) (lf 131405532717199)) (node (lf 1135043461982863588) (lf 107762072190996) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 26939175854089) (lf 878307490923020316) (lf 26939175854089) (lf 26939175854089)) (node (lf 4094058517) (lf 837755300114546716) (lf 4094058517) (lf 4094058517)) (node (lf 66526426882133) (lf 14966784056) (lf 66526426882133) (lf 66526426882133)) (node (lf 16846119099) (lf 11140562982) (lf 16846119099) (lf 16846119099))) (node (node (lf 84628054252200188107194376) (lf 107215269298240) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 855786745484361882) (lf 123156577517608) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1892581) (lf 972885278027612228) (lf 1892581) (lf 1892581)) (node (lf 3187075) (lf 120959433146436) (lf 3187075) (lf 3187075))) (node (node (lf 1318945) (lf 1134986279256260624) (lf 1318945) (lf 1318945)) (node (lf 12027664488512300269574) (lf 1135012667535818816) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 1925227) (lf 9127297032) (lf 1925227) (lf 1925227)) (node (lf 3522881) (lf 1098979471933243440) (lf 3522881) (lf 3522881)))) (node (node (node (lf 9731907717) (lf 3359103) (lf 9002902928456405270596) (lf 9731907717)) (node (lf 11068532865974057385996) (lf 95665028186136) (lf 11068532865974057385996) (lf 11068532865974057385996)) (node (lf 47834460741651) (lf 1004423672310235144) (lf 47834460741651) (lf 47834460741651)) (node (lf 16577781943) (lf 891794094777827348) (lf 16577781943) (lf 16577781943))) (node (node (lf 1812111379) (lf 878301994170105896) (lf 1812111379) (lf 1812111379)) (node (lf 101717107957927) (lf 85769423847452) (lf 101717107957927) (lf 101717107957927)) (node (lf 104576584825608357357961242) (lf 14094426194) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 139105067180253) (lf 115460130095146) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 33537050976269) (lf 113257214492707) (lf 33537050976269) (lf 33537050976269)) (node (lf 8389140541) (lf 1008919577906233390) (lf 8389140541) (lf 8389140541)) (node (lf 1876069) (lf 122609103142986) (lf 1876069) (lf 1876069)) (node (lf 3408153) (lf 120960372670546) (lf 3408153) (lf 3408153))) (node (node (lf 1368227) (lf 9297915697060171284496) (lf 1368227) (lf 1368227)) (node (lf 15638143173) (lf 113257214541902) (lf 15638143173) (lf 15638143173)) (node (lf 13429788193594314408036) (lf 828737102253850632) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3244363) (lf 945864778902454320) (lf 3244363) (lf 3244363)))))) (node (node (node (node (node (lf 548869) (lf 3211601) (lf 1098987168514752560) (lf 548869)) (node (lf 88859811084653856798556166) (lf 1008901983706660880) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 118760544960648) (lf 963883577471844430) (lf 118760544960648) (lf 118760544960648)) (node (lf 7584211023) (lf 990866690986868744) (lf 7584211023) (lf 7584211023))) (node (node (lf 5033271307) (lf 3539327) (lf 8117513256112264724548) (lf 5033271307)) (node (lf 91277957943850287122137102) (lf 1116992771199516696) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 120410953375891) (lf 12818939916) (lf 120410953375891) (lf 120410953375891)) (node (lf 66528306077785) (lf 1044916484390125588) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 10134659219) (lf 123156577935400) (lf 10134659219) (lf 10134659219)) (node (lf 7010591510958326464662) (lf 1008926173768138780) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 9224371956933029675210) (lf 14967046232) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 9445872513900345131228) (lf 134151828045866) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 85837127537679366701088780) (lf 15033720916) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 1024061) (lf 95665028497454) (lf 1024061) (lf 1024061)) (node (lf 7315693637) (lf 990902975072010314) (lf 7315693637) (lf 7315693637)) (node (lf 3244315) (lf 127557845188696) (lf 3244315) (lf 3244315)))) (node (node (node (lf 1597587) (lf 3227993) (lf 1044956066809086000) (lf 1597587)) (node (lf 31339370061863) (lf 9298023783451228373008) (lf 31339370061863) (lf 31339370061863)) (node (lf 129207314800843) (lf 123159932780628) (lf 129207314800843) (lf 129207314800843)) (node (lf 111225898279995991730552880) (lf 108861046964236) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 9887580933094851559428) (lf 1135014318145765392) (lf 990907372917112912) (lf 9887580933094851559428)) (node (lf 62126769446959) (lf 7516880920) (lf 62126769446959) (lf 62126769446959)) (node (lf 46734814781461) (lf 1004423672578670604) (lf 46734814781461) (lf 46734814781461)) (node (lf 141303956283577) (lf 7969876226739257507860) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 5704491029) (lf 95668451278894) (lf 5704491029) (lf 5704491029)) (node (lf 4362543129) (lf 9297978760649094119464) (lf 4362543129) (lf 4362543129)) (node (lf 16980353243) (lf 972870984376451114) (lf 16980353243) (lf 16980353243)) (node (lf 2105583) (lf 11946033202) (lf 2105583) (lf 2105583))) (node (node (lf 990878240020267148) (lf 123159933640794) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 96718788228421268288176160) (lf 123157516812342) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 16577798375) (lf 1044950569250971730) (lf 16577798375) (lf 16577798375)) (node (lf 3424553) (lf 7969795171841569341478) (lf 3424553) (lf 3424553)))) (node (node (node (lf 1105927) (lf 3195245) (lf 1062950674377441336) (lf 1105927)) (node (lf 101166412513416) (lf 1008926172962832400) (lf 101166412513416) (lf 101166412513416)) (node (lf 129757137682572) (lf 1117010363386036310) (lf 129757137682572) (lf 129757137682572)) (node (lf 2007157) (lf 1098955282677366796) (lf 2007157) (lf 2007157))) (node (node (lf 11745239183) (lf 10939662360) (lf 11745239183) (lf 11745239183)) (node (lf 133603213631667) (lf 1008898685977034780) (lf 133603213631667) (lf 133603213631667)) (node (lf 103367511432038939215052822) (lf 1062930883168428052) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 8389615707) (lf 8117513229723985657876) (lf 8389615707) (lf 8389615707))) (node (node (lf 14429905047) (lf 927848738104918074) (lf 14429905047) (lf 14429905047)) (node (lf 1116998273120780456) (lf 123156577288232) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 1153045214564942040) (lf 1044936275599810616) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 8658067521) (lf 13556596796) (lf 8658067521) (lf 8658067521))) (node (node (lf 1826977) (lf 138551552344176) (lf 1826977) (lf 1826977)) (node (lf 1613893) (lf 1008923976758116410) (lf 1613893) (lf 1613893)) (node (lf 13282196222757368004648) (lf 630578717843881992) (lf 13282196222757368004648) (lf 13282196222757368004648)) (node (lf 3522871) (lf 1044932977064558640) (lf 3522871) (lf 3522871)))) (node (node (node (lf 13745036271623) (lf 3506553) (lf 120952453726268) (lf 13745036271623)) (node (lf 8633913991695749628042) (lf 864783491727163416) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 1071978770998018190) (lf 14966390792) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 2023543) (lf 127553281785876) (lf 2023543) (lf 2023543))) (node (node (lf 82209907429036952849072140) (lf 963877533110681628) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 7852204053) (lf 864776897878818844) (lf 7852204053) (lf 7852204053)) (node (lf 1549287205854937112) (lf 13154902084) (lf 1549287205854937112) (lf 1549287205854937112)) (node (lf 68727329366109) (lf 120957419880486) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 85232590957988797898440714) (lf 105564055928896) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 4362575931) (lf 9298275998224501112872) (lf 4362575931) (lf 4362575931)) (node (lf 1925351) (lf 1062957271447494724) (lf 1925351) (lf 1925351)) (node (lf 3293443) (lf 118760544075846) (lf 3293443) (lf 3293443))) (node (node (lf 4362346521) (lf 1008892088101863440) (lf 4362346521) (lf 4362346521)) (node (lf 13893165191) (lf 1008926176184057920) (lf 13893165191) (lf 13893165191)) (node (lf 16846266603) (lf 127552476479496) (lf 16846266603) (lf 16846266603)) (node (lf 3260741) (lf 115454224334896) (lf 3260741) (lf 3260741))))) (node (node (node (node (lf 1106053) (lf 3342673) (lf 1098989367538040880) (lf 1106053)) (node (lf 127005338443943) (lf 1008906381753237520) (lf 127005338443943) (lf 127005338443943)) (node (lf 1663051) (lf 981897975981359182) (lf 1663051) (lf 1663051)) (node (lf 16040943791) (lf 81373255860236) (lf 16040943791) (lf 16040943791))) (node (node (lf 9597722763) (lf 756694357259911184) (lf 9002983993249698086980) (lf 9597722763)) (node (lf 855780147877691534) (lf 123158187737112) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 981902380672499858) (lf 828739303625916428) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 113643749955258445950943320) (lf 7305739396888977145876) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 12013723795) (lf 1116999921246863400) (lf 12013723795) (lf 12013723795)) (node (lf 9076653868811560468630) (lf 1116978477548830748) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 9224371956382669815962) (lf 15570821224) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 1139548161054703836) (lf 13153894448) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 85837127663781805736230924) (lf 13087146068) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 516155) (lf 963865985285799982) (lf 516155) (lf 516155)) (node (lf 15638241477) (lf 1062972121162809418) (lf 15638241477) (lf 15638241477)) (node (lf 3490077) (lf 129757136912476) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1409359877) (lf 3490139) (lf 1099005860212703280) (lf 1409359877)) (node (lf 57728185999399) (lf 927820695592353808) (lf 57728185999399) (lf 57728185999399)) (node (lf 15906463941) (lf 136354475212884) (lf 15906463941) (lf 15906463941)) (node (lf 7852679251) (lf 118756651761676) (lf 7852679251) (lf 7852679251))) (node (node (lf 86321394720901) (lf 95668450738200) (lf 1098997064119550032) (lf 86321394720901)) (node (lf 7583703081) (lf 123159664312344) (lf 7583703081) (lf 7583703081)) (node (lf 51133264076821) (lf 12819005460) (lf 51133264076821) (lf 51133264076821)) (node (lf 141303956185305) (lf 7748524305053594992660) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 10000416900) (lf 837769597188259894) (lf 10000416900) (lf 10000416900)) (node (lf 8120639513) (lf 7600923341861002149928) (lf 8120639513) (lf 8120639513)) (node (lf 15101304989) (lf 107758515421232) (lf 15101304989) (lf 15101304989)) (node (lf 2056431) (lf 134152364916786) (lf 2056431) (lf 2056431))) (node (node (lf 270351) (lf 1135026965952036954) (lf 270351) (lf 270351)) (node (lf 1153027620231119008) (lf 1008926175512969270) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 16040911015) (lf 1099000918718709842) (lf 16040911015) (lf 16040911015)) (node (lf 3408175) (lf 93462515286058) (lf 3408175) (lf 3408175)))) (node (node (node (lf 4765048839) (lf 3441009) (lf 9002893914660080746552) (lf 4765048839)) (node (lf 1044936279962468488) (lf 1116971880479064080) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 61028331806795) (lf 1117015867520909402) (lf 61028331806795) (lf 61028331806795)) (node (lf 8121131093) (lf 8117540246923703418892) (lf 8121131093) (lf 8121131093))) (node (node (lf 11745222791) (lf 138551552344088) (lf 11745222791) (lf 11745222791)) (node (lf 1089973376620322978) (lf 783712102706954268) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 118211661586583) (lf 11409285162) (lf 118211661586583) (lf 118211661586583)) (node (lf 16980599019) (lf 8560280123490093989908) (lf 16980599019) (lf 16980599019))) (node (node (lf 48932092846101) (lf 123157785894970) (lf 48932092846101) (lf 48932092846101)) (node (lf 67623924949035) (lf 1008923975550156840) (lf 67623924949035) (lf 67623924949035)) (node (lf 1153045214564909216) (lf 122609640030268) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 17249050873) (lf 14764703804) (lf 17249050873) (lf 17249050873))) (node (node (lf 1826971) (lf 783705503086870544) (lf 1826971) (lf 1826971)) (node (lf 11953940565910645915652) (lf 1008919579114192960) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 136904835915945) (lf 7748299118475156291592) (lf 136904835915945) (lf 136904835915945)) (node (lf 3506491) (lf 909828284765110320) (lf 3506491) (lf 3506491)))) (node (node (node (lf 9740061028098481635332) (lf 3375485) (lf 1098993765584617532) (lf 9740061028098481635332)) (node (lf 4093992973) (lf 981877083783626776) (lf 4093992973) (lf 4093992973)) (node (lf 184723389923344) (lf 909801897895477256) (lf 184723389923344) (lf 184723389923344)) (node (lf 16712130803) (lf 747678906030800916) (lf 16712130803) (lf 16712130803))) (node (node (lf 720655664502898824) (lf 89620667564060) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 1387172460931514388) (lf 7896134290838605381660) (lf 1387172460931514388) (lf 1387172460931514388)) (node (lf 16711950553) (lf 13288333382) (lf 16711950553) (lf 16711950553)) (node (lf 114852675792889672658419804) (lf 11408900138) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 14698127515) (lf 1135014321366990912) (lf 14698127515) (lf 14698127515)) (node (lf 4094124061) (lf 7896071250339426730030) (lf 4094124061) (lf 4094124061)) (node (lf 1990891) (lf 1004418178912763974) (lf 1990891) (lf 1990891)) (node (lf 3293449) (lf 127556905664586) (lf 3293449) (lf 3293449))) (node (node (lf 15100813469) (lf 7084306408210998558736) (lf 15100813469) (lf 15100813469)) (node (lf 8486466157489704943750) (lf 1135030264285593664) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16040943787) (lf 828737101985349640) (lf 16040943787) (lf 16040943787)) (node (lf 3211591) (lf 129749620326448) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 1597573) (lf 3424597) (lf 972892974139195440) (lf 1597573)) (node (lf 127005875364007) (lf 837748703044780048) (lf 127005875364007) (lf 127005875364007)) (node (lf 12175328519691862294538) (lf 1117015866715603022) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 1076488969238724782) (lf 8117234002149041668108) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 11476787339) (lf 878307490117713936) (lf 1098987168514834502) (lf 11476787339)) (node (lf 8781505959233624260750) (lf 113255335444504) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 51133264076883) (lf 909804096918732812) (lf 51133264076883) (lf 51133264076883)) (node (lf 136905775554793) (lf 891794094777925652) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 14161436819) (lf 864786796906020910) (lf 14161436819) (lf 14161436819)) (node (lf 3825655833) (lf 1008901985317273640) (lf 3825655833) (lf 3825655833)) (node (lf 68725718605853) (lf 15838576735) (lf 68725718605853) (lf 68725718605853)) (node (lf 1007735) (lf 14093533232) (lf 1007735) (lf 1007735))) (node (node (lf 88521223348365) (lf 138551552344148) (lf 88521223348365) (lf 88521223348365)) (node (lf 1564859) (lf 1116988373153480750) (lf 1564859) (lf 1564859)) (node (lf 1099008067021611204) (lf 122610042732624) (lf 1099008067021611204) (lf 1099008067021611204)) (node (lf 3440927) (lf 134156257230956) (lf 3440927) (lf 3440927)))) (node (node (node (lf 4630683653) (lf 3514795) (lf 7969876243231931924530) (lf 4630683653)) (node (lf 57727649128457) (lf 123154966675472) (lf 57727649128457) (lf 57727649128457)) (node (lf 15906463885) (lf 1135043453861691476) (lf 15906463885) (lf 15906463885)) (node (lf 16443662547) (lf 134149814779916) (lf 16443662547) (lf 16443662547))) (node (node (lf 702640716170477700) (lf 113262784528408) (lf 8560280157574954451026) (lf 702640716170477700)) (node (lf 62126769446953) (lf 15033303064) (lf 62126769446953) (lf 62126769446953)) (node (lf 64327672045637) (lf 882786897200971796) (lf 64327672045637) (lf 64327672045637)) (node (lf 9445854497302812360920) (lf 8117477200926966628372) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 1677910023) (lf 123157517459510) (lf 1677910023) (lf 1677910023)) (node (lf 66524279021593) (lf 9150449844055423057960) (lf 66524279021593) (lf 66524279021593)) (node (lf 1826911) (lf 118753631862832) (lf 1826911) (lf 1826911)) (node (lf 2023647) (lf 115461069619256) (lf 2023647) (lf 2023647))) (node (node (lf 778267) (lf 15033983088) (lf 778267) (lf 778267)) (node (lf 565315) (lf 864793388674187322) (lf 565315) (lf 565315)) (node (lf 9076870068535266164902) (lf 1062968266563772504) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3326257) (lf 1098971775351783466) (lf 3326257) (lf 3326257)))) (node (node (node (lf 13355786375) (lf 3539313) (lf 8117513249515194957880) (lf 13355786375)) (node (lf 3154468875) (lf 819740897712504856) (lf 3154468875) (lf 3154468875)) (node (lf 100949364644900102929465358) (lf 1135043460572610680) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 139104933028083) (lf 97866467393556) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 1187857) (lf 878301993364799516) (lf 1187857) (lf 1187857)) (node (lf 4094107699) (lf 9150404801462079504412) (lf 4094107699) (lf 4094107699)) (node (lf 9076798002144061472918) (lf 12819251250) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 16846315707) (lf 93469628776486) (lf 16846315707) (lf 16846315707))) (node (node (lf 84628054252200188107210772) (lf 1135009371618508858) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 102816351084699) (lf 1008926174573445160) (lf 102816351084699) (lf 102816351084699)) (node (lf 942183) (lf 122608700489796) (lf 942183) (lf 942183)) (node (lf 17249018049) (lf 108864805060676) (lf 17249018049) (lf 17249018049))) (node (node (lf 1564815) (lf 123154966183952) (lf 1564815) (lf 1564815)) (node (lf 1630279) (lf 123158187900992) (lf 1630279) (lf 1630279)) (node (lf 15638241449) (lf 9127198728) (lf 15638241449) (lf 15638241449)) (node (lf 3440961) (lf 990893079265738800) (lf 3440961) (lf 3440961)))) (node (node (node (lf 9731907719) (lf 3473789) (lf 1062977062656868412) (lf 9731907719)) (node (lf 7315365937) (lf 1134999473395925016) (lf 7315365937) (lf 7315365937)) (node (lf 1728595) (lf 1004418174752014344) (lf 1728595) (lf 1728595)) (node (lf 16577880279) (lf 828743699055116308) (lf 16577880279) (lf 16577880279))) (node (node (lf 87970662170760) (lf 1135014318951071772) (lf 87970662170760) (lf 87970662170760)) (node (lf 93696104730989123407855654) (lf 9150512887853136592924) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 51133398278171) (lf 14966931530) (lf 51133398278171) (lf 51133398278171)) (node (lf 114852565098911132447113276) (lf 108863060230186) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 14698111115) (lf 981897981551394894) (lf 14698111115) (lf 14698111115)) (node (lf 68723570860061) (lf 9150449847353957941294) (lf 68723570860061) (lf 68723570860061)) (node (lf 1990819) (lf 1062958370959122502) (lf 1990819) (lf 1990819)) (node (lf 3490065) (lf 15838576720) (lf 3490065) (lf 3490065))) (node (node (lf 1008911880453062800) (lf 1008898685171728400) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 15638143175) (lf 963883575726997582) (lf 15638143175) (lf 15638143175)) (node (lf 1941613) (lf 1044909887320358920) (lf 1941613) (lf 1941613)) (node (lf 3342663) (lf 972885277557686320) (lf 3342663) (lf 3342663))))) (node (node (node (node (lf 1204363) (lf 3490135) (lf 990910671452045360) (lf 1204363)) (node (lf 8486285992611741450374) (lf 8043645186436697161744) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 13893197963) (lf 981902372551442516) (lf 13893197963) (lf 13893197963)) (node (lf 62129722499121) (lf 97865930522636) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 7453250302387237781643) (lf 89619862257680) (lf 8117513259410799607882) (lf 7453250302387237781643)) (node (lf 7583703087) (lf 1135020364117164056) (lf 7583703087) (lf 7583703087)) (node (lf 51132995625029) (lf 1004418175020449804) (lf 51132995625029) (lf 51132995625029)) (node (lf 136905775456441) (lf 7305793440084505690132) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 1946361877) (lf 107214061338670) (lf 1946361877) (lf 1946361877)) (node (lf 66524816023607) (lf 819747496795750440) (lf 66524816023607) (lf 66524816023607)) (node (lf 1567320846287667228) (lf 16376389748) (lf 1567320846287667228) (lf 1567320846287667228)) (node (lf 974943) (lf 15838576688) (lf 974943) (lf 974943))) (node (node (lf 720662262378037388) (lf 117660831318102) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 35738222010417) (lf 1008911881861595190) (lf 35738222010417) (lf 35738222010417)) (node (lf 7047274535) (lf 972892974609006674) (lf 7047274535) (lf 7047274535)) (node (lf 3211559) (lf 91264834207782) (lf 3211559) (lf 3211559)))) (node (node (node (lf 10000375941) (lf 3178857) (lf 891813885987225656) (lf 10000375941)) (node (lf 101716168335497) (lf 8043744265628499492880) (lf 101716168335497) (lf 101716168335497)) (node (lf 15906611341) (lf 9298140915524447191126) (lf 15906611341) (lf 15906611341)) (node (lf 16846315731) (lf 882782497342357516) (lf 16846315731) (lf 16846315731))) (node (node (lf 3154239495) (lf 117660831105048) (lf 8707908156658962727000) (lf 3154239495)) (node (lf 1466419) (lf 138546787516440) (lf 1466419) (lf 1466419)) (node (lf 102762974726248130400632852) (lf 1004418175557320724) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 9445854497302006923448) (lf 1044916484390387732) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 12282159251) (lf 1116999922186387510) (lf 12282159251) (lf 12282159251)) (node (lf 136902151184553) (lf 927833889731887144) (lf 136902151184553) (lf 136902151184553)) (node (lf 1843423) (lf 129749620613168) (lf 1843423) (lf 1843423)) (node (lf 9445859000902036996286) (lf 129754720993336) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 1319067) (lf 138553499082876) (lf 1319067) (lf 1319067)) (node (lf 1614019) (lf 1008919578711539770) (lf 1614019) (lf 1614019)) (node (lf 66528037642341) (lf 1062970465587028060) (lf 66528037642341) (lf 66528037642341)) (node (lf 3359031) (lf 828760191729549360) (lf 3359031) (lf 3359031)))) (node (node (node (lf 13355901063) (lf 3375481) (lf 972885277557686332) (lf 13355901063)) (node (lf 837765199679471754) (lf 123155771523096) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 131405532684431) (lf 630578720997998600) (lf 131405532684431) (lf 131405532684431)) (node (lf 138555110105330) (lf 9932767252) (lf 138555110105330) (lf 138555110105330))) (node (node (lf 26939175837705) (lf 927848736091652124) (lf 26939175837705) (lf 26939175837705)) (node (lf 7852236851) (lf 9297996768450533867548) (lf 7852236851) (lf 7852236851)) (node (lf 48934106603545) (lf 516156) (lf 48934106603545) (lf 48934106603545)) (node (lf 9298289549712696230074) (lf 107763280150566) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 1269787) (lf 963877535526600768) (lf 1269787) (lf 1269787)) (node (lf 1126004372998078634) (lf 1117015864165466152) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 1925349) (lf 1004421477313478724) (lf 1925349) (lf 1925349)) (node (lf 3195139) (lf 127556503011396) (lf 3195139) (lf 3195139))) (node (node (lf 2214830105) (lf 6198808649475800924176) (lf 2214830105) (lf 2214830105)) (node (lf 12027736546106338197510) (lf 8043744292016778559552) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 7315742795) (lf 107761266884616) (lf 7315742795) (lf 7315742795)) (node (lf 3547567) (lf 107756703416368) (lf 3547567) (lf 3547567)))) (node (node (node (lf 11342520453) (lf 3383707) (lf 8117477227315245695044) (lf 11342520453)) (node (lf 1351139265865973772) (lf 864791188308672536) (lf 1351139265865973772) (lf 1351139265865973772)) (node (lf 102158438020456222141603906) (lf 1044909887320743944) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 16577650871) (lf 909808493555744788) (lf 16577650871) (lf 16577650871))) (node (node (lf 5570207763) (lf 864783498371137576) (lf 5570207763) (lf 5570207763)) (node (lf 101717107957911) (lf 1116978477548601372) (lf 101717107957911) (lf 101717107957911)) (node (lf 104576584825608357357895706) (lf 14093639762) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 141304224719085) (lf 118758665027626) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 51129237020685) (lf 1135020368882270286) (lf 51129237020685) (lf 51129237020685)) (node (lf 4362575901) (lf 927837188266770478) (lf 4362575901) (lf 4362575901)) (node (lf 7315726437) (lf 945866978798223434) (lf 7315726437) (lf 7315726437)) (node (lf 3424537) (lf 127557442535506) (lf 3424537) (lf 3424537))) (node (node (lf 1400995) (lf 7084333429808762830864) (lf 1400995) (lf 1400995)) (node (lf 14564237449) (lf 1117005965339295822) (lf 14564237449) (lf 14564237449)) (node (lf 16980484331) (lf 8707691939896383438856) (lf 16980484331) (lf 16980484331)) (node (lf 3260747) (lf 972886377069330480) (lf 3260747) (lf 3260747)))))))
set_option maxRecDepth 524288 in
private def p37176 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xeae1ca83aa8a9714fc2a5450f8a82143a285c5410a1514262a085088a1b150428645498a7e15222a3c53f0a8d153629f854ca35b0f048e75197878a465a8bdc1ff22f515e62bc91aca3c707b48b051178a86445a893c201224d446e1cc911aa21707f488551e18b1a19728efc0b322c5477607b8059043d1dfe432877e8527086c11085af05251e563ca81bca3b715a432e47a790ca1e9a8ecc04302511f163e2881f906e207a3e0c8650f81475e0b6819e90b71fa442d51d5825a474e0f683b0a3a301648e6821ea39f01842da83eea39b033c0658028879f0edc1e74fab855a0abc5114e738da214ac3854491878a1242738ce711f5612f47394e71896a12c473851cb8952421a844c4bd095242223c8c7df0f2147260c4827b030d471e15882b313f105960b286cb08f213f28e2c6d306bd462e8c58f591cba128c7ae51c389c61374557486390ca218a8e0cbd917c611e45f451bf8b56176a8dec0550076020a8ddced12122129c85c51b98e4a1cb438344918c8612428dbc5430cf60fa426b51b58a8643a48cc867b09ad46ce74e906f094e41828d8cffb1d16129c80e4491822e1242452c90f119a01ac45251af878617d42bd51ad8ad600741104361872e0d828d5c055010546a60868492a34f005c00e8082a34b46548cc51a3807604ac8d0c01b0105467e24e84a71a0e0ffc6754f5ba33e127c24b8f5aa33f3dec2558f58a33b150c29f84f0a3371c9c2f2870ca333015411051978a82150c24651958b6616bc39f519385522dda8c8c27704f638728c7c3c5021a12428c6c6d306c1462e8c58e61093e39928c5c4b9094e3df21d7c753075d46261e284908edf211441a876ea30f401c807844d202941f683e9081089a420a8c2c1fd0b5608728c1c0bb050d46060f5853322f90d8e1cb8362a2ff0e5c3698362a2fb05b40d2517b8bea027413251798e861934379429587360a528bbc39503da0eaa8bac5830b8d45ce14891718c26183c2bd43cb876e0f2a6e4cdc91bde038471d4dc981c603946e4516f8e5a1c8c35f516d8e8a1bca705c3970c6a18e41af47e9906a1fa2704ce090976128c7054e099c1212a4706516b8abe158436f50e98b6a43a2399c58b0b56450210cc7330e5e086414b5129872a1d6489451698eb215328b3c75903ea0ec28b2c60907260aa405d8284a2c7031c07a51618ea60ec28afc747074945760f883b0a2b70edc2c383cca2b345043a7873ea2af0f042a2854307dd45560f9913ca2a71d642a747b98d3e1ac439f40f990d61ee2079c0f9038603ca2a7c53f03ea153a8a8c0c901e1453e1148ede892b045c24a42f987220be28a6c6c10fc5452e01883cca2670f0402d80d307dd34861e08545226634828a4c2fd21d1451e01490ed05920c2a8a2c54321de00a40b481da8f5b21fc3d65143838a075c078478b90e61e2a8a0c6cf0d9a15ea89fc1f1227b031c07b421f83fa087a874c1fd21d10ece1ca875706760eca89dc395076544e62c686ab0bb544de1e081f101ee016c06483eea26b07c407c51058a8a034c882446587820a54232913380c20fba898c1f101ed44be01f90fd005144b6365816506a544ae2a083970dba1cfa894c1f50765449e321811705a1449606381f101dd448e319857b035319c433041a7834e06fc0d4476d8b46013c1f046c190da1db235ec6c10e4a1af2890c81910fe1dea88fc75d0fc1447605b8191032e076a424c85d1091446e33f814706151fe63fc886b0fc144660ce812a87a3162401b84bd07a1445e33f814709a9445634b86a30e7d444e0ad869522231e0c41b8866a21f070c0e082950e6a0c32099c6d10a1504b609980130259443604980b68d5f14fc2a7469d8d3a1abc39f510b8b560904181805d0441442687e8128a20f15ec30b86350e7d43f6084810703b51e7687e879ca20b1854232510387360a4a388c5450c2a11a2387c70f0e461c4286ec20121b943d6003800321e91e962a284648ed31da43d251018f461fd641a87f48fdb21ac3fc475d8eba1fb287fc0050002167c10350fd90d620fa87dc43d1eed20563f787fa8ecb1d9440a50f9800e0004420c59d07bd1d863b08840a1ef171c2ab86548fdf1d843f750f58bbe10523cfc86d0f3d0a3e1cd828ea1e721ac3ce50f1821a04c23bac8530ee943be0a08145005143b60a1813f00510ec61ca83b0a1d71b440b7850aa1d3018411050e78a82106c2324ba383da0ec20ddc1bb036a1b241aa86f50f9221fc43743a7871a0e9a332c10b05a101ee03a807b0051197e33285610cbd2c965d1832906260c945924ba3a1ce2e8c18a8b36a1cf0c641968b1a950f2a1c873832f063229fa873ca8717460c5c5494a8786520c4c1938a86a1cb387478f82731ddd438e0fe828904bd43867c48f1904f238ba5dcc37906da2ee286fc36d176d4176310861f20b94376085863905a1436e0e081c9034943560e181cb0349416625b849f20b1434617e834285b7434486a82db1ea9434686882e505ae3cba86ccf0b05ca3c8286bc72b0e4605b41b042db85b63c9286ad0d11e61434e08580290aea0b4a868cf4105be3c8a83bd0770c3e186c7f650779fde188483b50cf80b201740ed50cd854e0aec50550cb807e04c2864c49909563b1a863c3b709660f2a862c27b04ee09c471c50c38aee15d403c807f0051430613882771ddd) (ReplayFast.packedGroup 6 0x5cc0ed52b98e461c9c95bc50d256b072c3d252b3867244ec958c7250e4e4a8a957d22f03154ab63bf8786801b012c2cf800ca55700fc88652a9a45e1bca953c03f016d4a960e5850ca547082c14a81d1061947a606991e8a543171c94fc7610fc54a761f18466a487490c1d45267872e499a8b4c03b22d200a294dc3e308c1417e8398e9b097a417a94cc03b252f45a404152958836110a949c1cb01ed4a463bf87d707514a3e2fa87a4a51b163433052158da24852945c55f0ade1982944c26304be17d4919528787c61012942d17b0881061e0908186a50710fc2a65281874e062c93fc78f0fb549f62dc8065081149ee10a82c5005145160579144a4f305a40b58028a4ef05c40ed527583e24582939c16f034949c60b6917ea4df1654330526d8e4a1cb4386526b84aa3eba934c6770e7d499e36b83610c7b18f439f52658c160a12931c1ed22f949862f98266a4bf0e0c3a383a6a4bb04cc893918ca4b71cbc1b1525982c21b241aa52578bd6098292ac74724a70e9c37a925190b21f52298c7510a61493e29781ef10b949360b79214a497103c22b52498ea214b48f85247851e0a543078264a42714b43a89212a44b150c9125245874a490e8f6815aa48343b4186523f8dba143a91ec081227d48ee0908156a46f1b5c91b5239818a03da91bc17105960d9291ac259051d48ce0bc850c8f2b1e2c3ca523188561112917c79110f548b604080f2a457032407b522980aa087a913c0f5086e1e92912c67f0e7d488e2d5821ea44304ec0ad453183de14c42a6521f8a5a153290ec16f0a19486e3038456a433072c07844ff82c6145c36384fea42f1f4443c521588361432909c1f50a99484605981eb23f9483e20d9104a41b0324905c0b301e906ee36486f5037621bc3d68284a30707bc8c1520982f21b74286520787c6118a902c1210311480e1f184670e6a135a900c1e323ff1d341d351fd819203d28fdc39b0a8a441439f841d0c6615ea8fcc0c7220511561eb8454a3ef014404147758eea03a28fac8510c4d47ce368850c90af1f7442b51f183e615328f7c78b0ef947b63c187daa3d7058c363847909f947a630a9102850f182c14351e78b5646623bcc0e90ef2189a8f2c7650fcd474636384fca36b216441d51a584623c728c1c52f0a991e5e3f48796a2e707b489d516980a2014c0ed400d801a1e5a8afc58b0bb5453e0de88388ef31de442b514b807202dc8a3c019010544762c591bea21f0f8c26b50f79e1e162479050d3894a39ea863c1170c860b4a7d5c00f003604c2690c8590df111961cd8464910f00fc88e48858732451a441c58121ed0a4e0fe829291030e6c8b9487f83fa469243ec1fd23a121ce0fe91b490e3453c787486d8402434a435c2ab1f55059629c816490cb0e4c8c1485d8a7e45a2399c1fd0e65214e1c6915e9083150c6904837876e452a41ac1c5221d20be1dc884087530e341d4428587260a1220cc3bb08310f6e1dc83da87c30ee41f042fb87220bea104c1f90411081e0fc8206850f0e4c14344158776105217bc39105ed0b0e0fd82c2874b0e341d243a3871a0e8a1d0c38d07410f361db83cc8fbf00dc86343c9876e0f22240c3bd09010f761dc83dc87bf0ee41ef447f877a11fa27fc53909fd115e29e84568f271f7c3c947dd8fbe1f723e3c7df0f8d1e163ef87848ef31f7c3bc41bd906e06f23c7c8370f1d200e41b88028fa320dc4174777906e1dda3c1c8370f051ede3e887b68ee71f443b947718fa21dc2006c8350019203641a880c90a3214c428480190a620023d8c8530f611eae42987aa902f219440b47bd90ca1ef240dc865103521664398870905b21cc41647cb90e61f2a3d4c8730f511e6e43f879a8ecf21fc3b3482b90fe20aa40cc87f10311f2643f87c88f7f21fc3df484b90962162419c84b106520a6425882882cf21740b3480990ba20223fec85d0ff91ed642e87b4904b21b4412480790da201a3ccc86b0f31204643588108e43220c390483d910e1c8241dc8810e4120e644287208f3721f4390455b9076156a3ccc8390ab51e5e41e855a837b1e640de47938f3606f23c3c79703791d9e3c981bc82cf1e1c0b3400d8ece00323b1c76300191d7e3af800c86a70e3c1a94355871e0d5227ec53909f9131629d84c4898f14ec26344558a7a1152209c3bb0825105e1dd841688230eec2084483877a120a864c4b3219147161cb91c48267150409943af872a0eba8cdc72f233546660fe9198a35f07fc8d7518d872e46328c0c0b3230146a61e291a8a29316d48a451cf83e2458a10cc0cf04311256321849487a30edc1e8512d871e44b23b6c3b90ed943ae29590ea85230e6c148429787360a5a234c54508d1097e0ff825e84c707fc131426183fe0982283c5410a0d10ae1e1842a8ccb080433244638a8a118a230c54508c1119e2a2846686130e64184430d87320c32187c399061d12361e2848c86cb0e5c1b2435f872e0d7a1aec39706b908860fe8220843b07f410e422383fa088a132c1ff04c9438e04b90e2859b080416642d184020b42247c3c5091d086e0fe821a89b3150c26c44d78a86135a26ac54309a90c1e1cc830686170e641854ba3872e2e8a16ac20105a90b3e10082ce85a70804169426783fe099a1f7c3c107dd124e1e2849289a3150c26844d38a86134a1d6c3950759)) (q (ReplayFast.packedGroup 6 0x81a96cc5ab25b137666ec82e11b954ee634384e4a76f1b4428353b5846e3c829d8c08727614ece2ce804d07bd4ec62ef84149993167466452d985fa08823cfc59f25b11d7e3cf875ea75b0bf4168409b813602741b1530f8cfe4c3a3dac3ef00ae10323d0c7b50f414e9e28091a8a73f0e949caccaf0d254e3e2c686370d521982940c1e325014e16082863109054d7e9bc8838a6b31c1487ac5910cc501be0a6806e9a3716449ac4cfd8d5a197a673c74b0d26335e1d48caf8fba21a2643ccaf19ae4e3c6578ce7190e43d46708cdb19ae0e641ca82df1a364d7c6818cfd270a0b041b38b9ca70b339c67082df1a364d7c6818cfd27094e2e8ba88450fd20f229c2cce1072e0e541bc8bb699fb00fc24c84ab19f944663a583a89a1304348654cfd99fa34240869118a30b157c9c850f5a716335a67cc403049132be1cb8399259e0b3c31c8d1b195e0ba46704cc9809a3322679c59d0c361712666c59d199933b6036876f0b8920863c98821263d333631085c4999311341ef4b7f887a102240ac0870829001e0038c87270a09e4668447b889a43d440a90f8800f001c5bf8001230a33249b98d0f19da4e8c673939526de3332003d38516fe000c8c28cc926e60e641cd934900aa08941118d0f19da16640038ce7086233e467985df089a4eb420a87fd1085001e664934919a24e148c28d0f0c3a15fc1cc839b00aa088c2cc856926e633b41128b7f000e00040028037195e171441f88450ec21d743f483e1079213048c78cfd08f6127c2ad8d090bbe10d4679538596fe461466493731a1e33b468a859d270a4ec421b93a30b0633cc67c9349089a089466890f90c421d7441f85c4a70b2dfc68a8cc926e633b48c28d0f0e7a075c0e28c87006a4e7c6734b7fa70a4e9c5bf93b199ce10f468a4b7f99a21cf48c293a7270a33249b981d707360e546878ced19ce1874218846719f233cc2268b7f05362f429d7c29d05622dd2360c6c100d94eb62bf85c50c3a186c69953ab8b3a17129d3d3a7190e34549d5827319994eae9b78cc8a753113451753a7a70a461466493730e7a075c0e28d0f19da339c643939f885e119c67c8cf3089a334407a862101c628ba9cac431087a33e46798d150bbe1134046882f2713205420a5385878e46146649385273e343c1e687e30ec24e529c2c3c7230a33249b9939f1a1e33b46688c63009a08dc41b87eb0ee201b40728cf8a30b33241cc839b230a09049c48cdb270a32ba9d2c63723114e261cc8cc9073616ac9c453a38062318a9d0c6370af54e1616c938519ad4dbe1cb8399073609849b7825ea73f343c2c18ce6a73b0e5c1cc810b05a94e6e09d930d273344440ab539785760aa45b65395a6e633b42ce9349044a33442e2862119f14e4e2c887050cb54e462b7865ca71f32bc16e8ce0a71b18dc8c7538b85ae33829c4c223270f003c00d812ea70b0e5c1cc839b27070b3c16685690036088a9c0c81f10714dfe2f18414a6fb1384520537b87320e541a053798a7a03040de53778fde1d7a9bac9d1063e274a9b9c39907364dc62da806104454dbe2b3801904454db62ce83daa6d702342f18416a6d310ec0d153678c6e196a9b2c39707364d5a9b1c3970736495a9b0c639059d4d7e1cc83950d5a0d0a9aec19d21954d6e382865ea6b318dc3828662a6af024c12f53558b3a01341f053538b3a45d29a8c4c9231d4d3e318810509014d3601d9327821a04ba3e2c3ff0d7d19b6336813d264e1f14263534b8c6e46a29a4c39907364d1e02a821aa63f138498f534586fa214a9a1c38f0d921e6a9a0c1ff03fa0a4299fc48909b118f6320863ca67b1b2437a533b816607ac0d253398b72102299bc1790dba142a99ac7550d754cce06180c500514cc63aa932aa43f1d4490f532f83ea2172996c67d061d4cae0f7854aa65307cc35753278cda04f417d532583e24c8e19f931aa6430a549238727174549661c5825524b14c7e09d866909891f363e087cca63b29dc2fd8a72a6371d5c89d53199bb63cf411b8f0aa25f024c0ff912ea62f145c28a8c30a62b38cc13c8f1ca627388413c8f0a9c2b13842718c20830706040c18e14a62317ec37c530f828e1362986c6690d254c2e2b38264a61305a40cf5307822a04440ed53058d8e144c8b6530383ce0df43a3832707494c061cb816d03b54bfe0b68362a5fb05bc210850ca5f7082c14b528f84c6183494752f9816603ca97bcc53149611ac60b52f58c2a034c233485b8b120f3442d8654a5e70fd41f9824aa58704f496152f187ea0fcc12852efa59e0b6a976c355074e1f2c3ea52eb81264b9a950d2a107994ba604080f6a5cf17ac13152e584c6025c04980f4a5c714cc38652e182da463296fc313142549be31c926ea5bb18e4330528983d245943a687ad0fa60ea23c3d2bf02f24a241b14185819e085414a40dd807202da06cc161071e078406e818501b2037c3c3877f02a503763c687890efe1d9c06e8152a5b7164432e52d980960822962c61525894b5e14781d1061d4b563299030a5a7047c0ef8188a5a31b1c37a512d858244b2967c10b05994b360a384d68f8f1f1c41e41bb84aa06ea965d1cd05294b261e283c30a114b1e1608fc0a58b034c14a52c38cda0be2960d10522f647a295fc42302ee143295cc41b25714af632981271da147be8f78184a577) (q (ReplayFast.packedGroup 6 0x24c656826305163b7411591c716ca2b2428b923316b12b0e59c838b158551a6145821f0032098aa33c22b1dc151967bb82771e91471e05991c723a62cd4a31c2b513dd11968998464a543160c950539b89c24e6a93dc20124f522162ba8884a8af19dca2b5461806a0f3298ad3151f254c463a293108f0f1b743c352bd8a324af243fd34910fd223e14e888ea8131694a044d8fa386363a679c57f19e54de61c99378a5130aec94451eb8a2a47aa9fac14327e933de1bf8cf68f3f08c43cf533f8cee4cfa97ec52925f9497e0f1925ea42b149c90a524d8a52493242ec1f110b943ae2a090eaa8bf06fc0e580f4911f0a64447545d8b0620daa2dd319046a379aa2cd24704bd515e2bb857521de00a41f584d6a8ab107c0668462a59b19fc96654538b4a169c39f42f98cd60be2a28c093011e440aa27c43d01e5512e0b7850aa88707bc2a4542b88561102a0ec5ed085550262f2858b0af5501e2948492a8031cf439a8543028a135c9fbc05b03b54fd6108830ca7c3019498c92bb846608e478e519f9cc60b747944dc1825e06826dcc59f040d36ce31e82d29b57151406481da9b4b079c0ab48bf83fa0f042da9140917b22f445f857a9b3714ec6214d9994c6049457f4d979b2e049c08f8a8c9b2f29640928ae29b1f2ae426f8c429b130b04176460d8c1a15ea6c2c52108364ae42a681bf0386143439787a499ef0acc9004cd583ea1d642a54cad81260992653c74f0d6d328e2a092ba993707cc07a4c99863e0c7455c4c7d85c23362630cc61195a31f4a0c8ca298fb32b49e38cd519ee332c6568c7d2832329c2168c9927ee326a67bcccb19ee125c261944299ef32b49e38cd5a832327a656cc7d278e332c21d8cad0862150c2a2843d19aa36646d28d891b82186c2268c078986301a66ac53f0a8a3354a158cf71b02512c6ca4cf78a86130c24b84f51846186c6be4cd599aa14fc2a08dab1b2a186c6264cd58a8615042618497183d32b663e843b08624f1c6308ccb0a8215146c28db31b4213d421e8db91b2e186c2268c0e990700ec0974c7d98c2332c1eb85b9080931c631c93ac98c33354675853f18e2467c6308cfb18e7186c6164c6198e231841ff93c719f6467c08d8ccb03b2071c0e78c7301e231f42268c83085a06842178cad27c23702641c53f27ea326263ec53f0a8a2fea639c5410a8a10ec218843d1b82363ca15940898e3332c9e3853f0a8215142dc9419254631c46cd8cad087610c46e08d8f28565002638d41918c2501c67d857f199633cc41f875d27661134645843119ed31861ff93c7199615042a28c772832318421e843b0862320c63e8c7118e6186c22684f5181d501e66a9407047250746754cd599aa5064645544785c63392a03d19d19b93356a2385b919aa501c9518d18a80f335468c80371996160c8cf83cf0fc220443f680ff280e10fc6865407886e33dc27a84830ab2501c2084cd5a33a513c66e823519a9513e665944f0b060f243f1876119e633eaa27d19f093e32cc01f8cdd1a1a0674672813105ae042c66c544d833a04b29f0c17f27c1512e30d844d182951262268bfaa88714fc2a18c20a33f467ca218ceb097a347aa21d443288f4f1c6805443a33e129c675519fa8860ffc8cf8d071a0212d49e38d1ea887332c0ec81c70a8a511c21d842d087203c46338c8b19ee3464a218cfaa88f511c68684a31a01511e9e38d0d0976347aa22c4af09463682a21c0e1089a186c5174ccb8a861514665540d82165032a20c6ad09e150fe3f2943d909217f2a1dc23f233150de879876aa81b00fc09753858a861514a0652a39966506468993c91a02322c21b843d087e33dc6758d0d0b06127c1e487e110224e1466c93e7254650dc39881cf25d60d8aa1cc09304c550de86e82fd0e76076414a52a3996643749f382012832322c01f8d130e761cc40ea8729038e073c39b8cdd061a339489d83630bd6024c1318cd524f64a8c11a839f12014676356919ca86b0bf416754338f6a1012a18c327285f055ca16d1ed074950ae6c784f51b552f0627a8bc0a53f145c6135175a53e45d2a14c64f1869509e00f8130a84b007c008812ea84711e45fd542185fa086aa0fc10b025150761ff8c66a8370ffc222541999aa09d46725417889a4fc29fdd3fb0fc550561fa8cf0a82700ec8d0812ea823167c0258231040d503e2f58264a81b167c2ce8ccb999646b4678540b8c724d62a04c44d17f1501e2268cfaa80b0f5c20454038bd6180aa00c44d18194ffe2268a2ca7fb028c523538589ea4e129fdc7610b854fe608582d2a7c71d949f153f78986113429f85430a8a30129fac0e1146d4fce2618c20a7e3013c2d183dea32f150c2a0848f232e006c2b49156a7df1d8c3fe93b0a7db015c8ab53eb8a7e30c29f4c09d0bea10aa9f3c10b27cb18e416953e38fce0f2a9f0c0e113c94f7e00c80b6a7bb212c32a53db8a6604b28fac2bb23e94f6692886f0a7af14fc55253d5808604ba9e9c10b025d4f461d88342a79f297c55a8517157549960609264a79b150c55053cb904a1f8a8fac74d0c0e07a423591f507510e8e3a683a2a3eb47d43ec53c98a8615049e253c78c6e465a9e2c10d091d12561e28494a7871b740bc8362a4a71d1c3639252a78307f412453bfa53e171290cc1bf24314ef63aa91f0a6fb4df452553bb809e) (ReplayFast.packedGroup 6 0x5284a2d91c717d6546e159951aaa3f0724187551d82720be2a8dd4a128b6471c15794a116655466286850702e64622a8bc409081a13a48d65515823e47baa89c64f2365544633484c6a3df077c8f78156aa1f148c28654a1a942168430a858b0496164c2c887270e6a543c2c5824b04160d0c128550f8d6e102427691aca943414c8e394a1053e0acc5b9550d870a2b9aa85d50b053e0acc53c550b95220a6c53e5509a9064eaaa83c0b121d954161ce8342aa070f8c30b52ada55a055aa16c1e7023e0deca168158aa0343b418594ff8226076a690cd210fa91b8e371879aa9fb05e40b88492a9f7056c8888692a9f3051c18654f7a0ee41a2a7ac72f0e4e1c329ddc5a3277553ce0e084d6a9e3070435754ef83c60e0c42954e9905a1f523c6c163255e4b420c7c72722b906360c681ab031d057632687450f1a1e3c431887922f21be438b94e882b305740d68158a9db06cc0c454eb8e4e474aa74c61d0d21277e15782b513bd539e8d69133051d5396287853493a3274415a8bb4a917458ca4554e3813a1112a70c2b3056a286aa6fd4c929bb0acc15a8a24a9b705c403d4b1b862e2c6aa6cc09d0855535e11a82271dd136e68798db8a9ab1d2c9224a13972e0a7452749d194260cbc18c89d09427284c18b89daa9a70cbc5b14bb5976a0cbc18c8a84976b2ed418b8abca75f0ad415789f2a0bb3de41738e5ea0a74ebc15982b5053e27fa828d05d20a6187482854d1a99e0aac19b8a90a99f29cc19a8b34a99b017411054cb94e62cd418e8b22a95f08cc1138dd2a8ff51fc15582af17e1529ea5394ae8f4336e43d082bca917522c07a524583ce4912a60d4c11ec1532652782b117e1531e863830ea98b014c26c546394e62d8c2708b509413282415a829f055e27aaa2dd45b10d60acca3154c39eee09e471554c184da3bd258ccb19291b0acc14f82af16252c66a468b3505362c62a5fc061043d52f66e9822b1bcd52ee3568348a9734534039549380ba524aa5bcde304523b92a5ac14d13b152ce7c4826d1dfd52c61058342a95f3c141358e34a95b193c51c548f8196523aa55cb49055a28e2a54c59f28221e742e254a784f209b470d4dd99bb237aaa52c4ef0685528e7bb826d1df550a61d28caf0d29115e6298123956e138c61640fd8c9a50a2045c64d0e8602f429e81e50d26219c42f8783100606f49a1879b02ae056c22b80fd01161b1c08f812300ce059e0b387629413528c4fc82991411528e14e82ad16314af65848c2d257a3152a50cbeb05362e52a48c77f1b494ebe9d78a2305362822a46c2ab05322dd2a2dd49110d627e2856c4e3146d3b063b5806c9d7f3b0475f50ab8e5e1c9ca464ed3a15618748564ec18c42187c7694ebf9d82187475f53e1a7c2516aa4fc7430c9a1a4aa4ec66b0272453aa4dcf8704563b92a4cc05500a60c3a9efc00f27bd525e1708f26a92b1e8c3fa876ca9270c0c110547da8fa187ca49547da8fa3e4aa49c61d1ee9471e0f9855f0aba45548e3548f81260a3aa46c52d0e0d03be0e880eea917032430b54838ede01b2a3bc1f1227548ce2af855d227e471e91586168bab007c05b45a18abe1cbc393923328ee16841d6827704da51b47a88f311de6163404987091eaa098c1458edd044e471ca41948b0baa521aa45c27704da3bcc2af946d0126098c1458edd044e18542c68f550e5e1c9c3848b65167e1b9c7a784351e8e3d242268f450ba60fdca3f868b1e99520e39383ad166a1754a4151c784ee523266fc20b061916862d0858d0f2f09dc7a845a184ee1cbc393870906223d447aa946d0bae1682372c031291518ae0bc850e8b4309b4779855f0126098c1458edd0e4e523c2d083b123a607c406e8ddd045227e42fcc0e51e911686393948f0b422d941558bf28b431c9ca47826d1de6157c049826305163b740fc861504f2163c7a183b719c6337c2be86050bf21b9437386e31e9e10d47a394930556471c56481e3074a1f6c3e9878f0f36063c31585a10f2e0f42a49cb3517a208a46ee8f49089a0fec7a2549185620ab459a548f85660ad42fd82af13fa457459c548d8c3e3d22a45c06d229a20daa3bd23328ee16347c95477a46651dc2eb8f92a913031c14754778e5e1c9c3848f5328ee51b439382af238e2b0aa43c329064e2af2a42c7e928b9520e5f9864d17e152063268329209151fe5b182b3166d51f63108f76a8d30a2c30b5437a86e01b2a32c1eb033d48ce2b0855f0afa1cbc39394650c4248cc112946928da09dc1368ef30126098c140861505163b7487f8f430b2a10ec21887091eaa3d3c7a386e7186a306c25684bb094211347a68e5b1e964d447a25469844a18842af857d1ea609a4a368f050126098c140828b1dd643fc1e98f60a1ff167c87f5233a8ca51f413b86210abe15f4a36826d1de651a40498edd04c6167c115828124663d0c87fc5c5107e211487987e921fe0f32919d46d087610c4919547d8c421c9c7a9826928da3c14a348eeb0456471c1c28ac8a8f751e41558bf307162b9aa3ccb6507022cd2a3bc387070a0de458891d317e551d689384d4a8e700d49dfd3bf079951c6341865ea8df167c2e2546da8da09dc13a8e34a8db388c13c8f52a8d3157c2ae9468a8d70e2c5644ac385660ad456183b103e227f41c589dea4671cbc393870d1e9e3d4c30e826d1de6)))) (q (q (ReplayFast.packedGroup 6 0x55424fac1df09c60484325957e8a9f1c9c8ae854e93a3077c91d454fa9d6153c41a89d122ce27d2507c6c7236927d63a482b5141e279c0ef90ad027219acaa88a3693bf1c9c8c1454f855e549c2a784e3275d153e393918322520c443a482b5055e277c0ef854f13ea19a409d9551275d153e39384e90a9d411e09d94d49f77411c13b82691f75411e7dc826d208d563e1368ef2ab1b05c41b0558ba6263cfaac4c72f0e4e1c2421f870aaa9b031c07b80f303825532ac3c9d9055a29caac2c8b5064624c244ac895113e0ac44b3489585660ad444a54aba95625a415888a0a9570acc15a8896921b52ac4b482ab121952ae15782b31201224644882b512194b5e0ff81fd04024b5a4fec9df20f126d64da82af056a27f29d7d3af2955560e079843d081956060b18766a9db15a42b78616a45f148428548538242079c1c1851910a61f5c3ed877f0f1e53b28bcc189245e45e2abfc1390cd627aaabec1c109a955ee31c918caaf30c2c1848143043d55de0ba8262aaeb074407b557383a203d29cac335260619349ca5571837e0ec2971c72f0e4e4b8aab7c4ef265155b62f28602aad707f41008308aad317bca1c54eda9da055aab3c53b23d61b1c416c82d107555962d285daaac702041285561867251da306c6110c19557e09c83230cd65542aaec7430c961a4aaa7c1472a9e4c3aaadc52f23e1556639e873b2211555e19386c0aaab07d49915111a2223692aa9c08122a91b060f386c0aaa3049432789eaaa9f190c18746c1823e0deca17455b805e1b042ad554d84160c3ca4482c71959552e040820b028e522418782c7195a03caaa4c3c507821342aa3c43f01e555161fb824aa56708041e286430af520d619c92b3041620d2aa1c5210a0d55061748f8aaa7f07fc0fe9488aa7b43bc26b553b8c6e1982a9cd1e3025954de277915296ef2ddc5bc553582de124aa99c5270a1954be327864d1699548626b952109a154ae04b8262aa53143c0e484d8aa471b1c0b186f32a2f48bc0c44b7796ee192c5b6524582764912a33c64d0ca62e22a02c065280934863a1930306fa19346905283a8ce3dd28eed22923b948ce11b82291dd12c4ea8b824a93ff51b4a1c8f0493df273c14d89d28a5714ac90e49eba7321a4a3c1c78313d60aac14c89fe93d71e0c4f5829b13dd1e0e15682b1053a2c4a2d0c147061d1316a948b5c81171c9c262915d01161e0c26285a10b16164439389d9055a29cc9418abd156e460c5308aa7025a193c0938e6a8f0713143c1952303e248caa91c2b5098a022ca56d16713ad491ea4792468f071e0c04582af056a273283cd52b159126d65b282ad14a1022e0459167098926c608f812515f91df6393873520f1054e72f86211ccd022e3c1808b246a521a045d5230c2a52b43c184c50b42162c2c885f714923054a948bb103ca14f45ae8139062e4a0c62987c71612022c08f838501ca054c3008c5502461df23e3c66b07221c9c3028ba323c62f2462a82c10d921d0c3e382f8811752b4a918bb10b4216442c584c50f0654a45ae928318a619ac18b81390722292430a8c15136a26c4302860118aa048c0455523898a1c9c1d885a10b22162c2629535250652b43c181dd03da0ad44e88a4b141e548c3c185a10b22162c2629283215a292aa91c13913ce0e1408f85f702ae1df43008a4ca95b1e0c2628727295a282419c83aca95b16842c8858b098a54cc3c1952f2a6e54d45ae95230f0613140f6952b0b4216441568385295a3d52a9bc33904160922a9ac783055e549aa99c7270e6a54c619d86b8aa5f1314a96c727076154ae15689e8aa530ab45245527856a27da919c081246547be0b091eea92f3de4a4b8e5e8f07063c262477d8c9a1d0c3be878310b2219c37887170d25548e1568a4eaa3738841358ef0a90f292414e8b94a85b015c23152838e4e1cd419f86b894170a7c15a8a0aa46b0ad414f8a06a41752549dd4d99823e3662835c2ab152113162628b1928b6031c2d087272a3641aa8e3c1eb241541ae8e384c520d6548a8e3c4c528b62c64063906b0b421c9ca8d8bea898b41ac8e38081098a27641588a90898b471c040906b0b42162c2c887270e6a131435b84ef17d32fa45f544c5a38e020483580650e4e532426282b1290e48d48c189e92506138c51c52838e9650b291ac08117d30ac452444c5a0d6471c04094c90b421c9c5f5918315ce13142718bd8898b020451190530c2a2f442c5928300f201942c9855d0e4e131479c823f17d22e8491a83ef08092fa60f280bd0a7a0e4409c815b0ef61d9c0b18be92a4b14842a3523580fe01e42b285630e4e1cd40a39117061e1abc08b90c7038648d2262c1e500ca1cbc39384e917c604ec334815b0ef620642628477238214842a681bf0a15528613a8e2ea5070c44191824904162e82890d12102b541ae159906b28b62c6406385a10e4e0abca8d8b32a0d70acc8355235a46a00a2835d4a10b42162c2c887270e6a41ac83cc4ef0d6d41ae94194a10b42162c2c88727056a53743008a27230627841c5906b0c42289c3269078a0d7289c326906aa50752842d0855f0aba1c9c9418617018e546aa90c1410925546e64d843f23e14a0e0f9872701924a0c07a54a185660ad4a508a209b83007c0b58dc0a94302048e3d4a128b6471ca90951b2942548e1558b5caa43) (ReplayFast.packedGroup 6 0x28965129375141b0cd41918a0c944b4b7c5124b6f837e153250ec1ef0d5d28165b78a1d14092dbe5b782a9054a2f8a5b7cb6f05762e3a5f8ca0314360a9c51c4a1d943a0a9c5214b97a15642dc5f882a5172d42de8669192a157293c8668a24a14f44ec0e0830c94af1cbc39a9528863f296418f8a56a0f3561418f88b0a08f25ac18e893e9da70d0c1244ecf8e7a1cec08794fe9d7f05d4a6d4ebd83e647f26ccc30b047e0c3a1d2c74b07492f260968118977713242044b998b5a0fba5c9c63905a12de6064846296ef292c5dd836f15cd2dd63a5942896e303140314b139da6188430f90be84cf17bc13340ef838203ba587c64f0c9a2aaa56fd3f511092b76aa4953c959b0d9c1bd837d15bd2b0e0e095748d8304ec3604a798b0e1b9252fc37d2901292e1bd836715b9048e39e872f0e761c9c0914a1f8e7a1cec047c091011e076a4f7c041016d219e007801101a920762f7826290030b049614123a32a088a06cc12301b21c9c433915d2a151f1e0938a5e82ab06fc949412382aa0a6c09187c717d6063c43347c793de055414d812310ce1c9c3e388012ab62faa400cbf3070e20745f847c7824620043e38c5290031c9c400955b10cd20060918801161e047c5254a15828e4acc18749f59e9209a477d49efa492219a4ecc4e317ad207632f8d97025a193474e454f8646153a0aac86701b2048c40e8ad10e4e556c0aa481d8246036440e8b9910ce49240aa481d824603645c3838b024603645cb874303be219c393851910a604843258b752a4620745c9852123e1273e0e0957290a70cd4429486790ce273c14e829f13b1273e06c8867139e0ad453e49e193de0a741588a7890cf0364091905310ce284a4efd5810ef5214e271885290f3047c0ef87430c9a55fa433d167103b1f1c09180d924ea521a40cc6c70a2e058c8bc47c782aa0a6409180d90e4e521c5ae81f12ac22ec440087c70a7a483460a4801824648ea22ac0a1243106261e29337135d055609180d91729048e06c812302aa4924159829f01b22dcc0aa80d924ea048a0aac189053e03641598727024605545bc91f12ab614442908b6d16ee2b345b881df0716048498281632a2d06268b3815581b20a7c1598b73031e048e82991672469036606c812302aa2a4455b82b105562764aa98a7282ab048c06c82af05660ad45338a8f2aa6274a091c18908aa492422a815501b2022c6298beb05562d7404083350e9654fc4db91710c1e1cd4616812303ce031c07b954d03d62ec4584813906fe0484a1744558312055406c94c908aa2fa2315c81f0fb51156197872708aa0ac43a58a3909c6079c296918313d2151c1bf812109d20e9452187d70276524222ac32f0e4e288c0f28bd909c614b48c1921f15ce151c0df812109d22f8c09d81570ef6206498f8477026647020c4c0d908aa20040c4872701b2055422a88010c560aac19a93292aa6136c274915528f22d4403290468c572fcc5f886050e4e1cbc30a874317a214f40f980c72652554c5ec84db09d203d42a694d10c962f8c21a8669261a219c42f881f26864c7c5dd84770c564702400c4550e4e460c4004817827619a4271832f2aa120060aa80d92476532222ac15501b2183c045873518a626dc4d98c5517d61d0c8b8838105620aac19a81e714922d741d287d710c61d0c61681230c965574986866b1882552c5d8415582aa1154924808b08aa54fc15980d912ca45c45f682af1666183c39a8bd709c61d2406380812a9a03dc5cf81dd2abd115606c82b3056a537451081550e4e11548c189e088ab0acc15a8a1b09c6022c44a94ab22e21d24a2d873503be048422a90ab065e191c31c957f2736283450e820b0b41115615982b528b6022c44a94ab22e20cbc30a852d143604840ef84e30e921c9c22a85470b7213a450e8669027612fe9cc869488ab1c9c296854709d2287490f81bf1436048450c84550c4212fc50f851508f23b3c9e290b6897f487c0df852d0e5e04cc95f850d091610bc8618b1288ab287450d812108aa287c28a84791d7a4f1485344558e5e181409992bf0a1a11dc245840f085e4c7c861881d0812200422a415585660abc06c872702aa12fcaad8b3303d6031c97444bf81b20acc15a815513be28820c4d55328fd055604580d9055e0acc25f81550312554c59c418981b2022cab684bf055e0acc0aa85fb0e4e0624aa98ac28313554cab294f682ab54fc307873517da2b944b28b3317de2f5c0ef91710716138c090864b0a324c4443a88790efe1e3c0c481b302ae055419180652a9a2e7a25fc2b505660364a6e8a21144e2784a7081df0716138c090864b0a324c4443a8879102e1e3c25f818908ee05840b18a15143e148499b40d98e4e457406c89f522ce2ada4fac0d9056a52b206cc0d913ea459c6294a4b98b230cc32991b493eb53ac52589f501b236640969249011655b4aa995651d7d292e06c82af16be48f44fac2b501b2459c52540d9a9d603623e3c72703da44ec18881390f8d03660c780d88a9f1d0c4fa40d98a9e41e441a959124260cbc30786130c2a022c3978727136e2c244d98c1514922ec48b8811f070a14f409c80d917920ec40df918d256618e43858709185a04b421c9512ab23153c91dc9b101fa46d283cc54f098a07d490f9079023e26d432691b5825a197c73550ad89c6)) (q (ReplayFast.packedGroup 6 0x15f429e853b0002011c02b8c5d07921f843f3875d0fda204441983dd2bce11fcaec8d6d1ad635cc9d395e898bb000402b80471a2214f429d84b7097a1294afa8c5d0fc157d68ad8d0b196233fc01a8d091911000600095e9007657d2afcc4b1096e36c46cf93a71b0557d62eb8082abd3344429e8cb107a21f8c403846d0c3e334aaecc5392bd1479625291e49a2357d4688400181ae000402380570a7a14ec237880518bb1d741ee8cee8003035c2b0853d0a7657e425884bd094a31742378805100e1d743f1915b00020f746778cb119fe4d446824c5d81ae15f429e8c5d2bb20f32afcc0d70afa57ca8f2c3cf23ca11faafbcdbf195610d46c6447f8a7214ec317847e98bb3174afac58b1a2d57ce29e846f2b760f2262ec037006a00ac2b285630a6e31746548cc501da03ac87e80ab005157c60768daaabdf038c69755ed812a00a2af5c093005157a6373851aabcf14f429c85df082157960368771101d4db629e853b26d9578e04384128a3b05fc28e55e18c3611b2aefc10d005145e61df83d322f157762748c02abb701341ee55d9ab7611baaebc7530759105e2ef8416abab00b4036555187e65542ae9c6570cb21832ae8c3990cea1cfa867d0cf0445526ea4d8f18ab9f19ec26b55cd8c7a0b3aae5d5cb132e193c4e455cb8ca619344c855c980d63762ae3c63f0c761cfaae2c6770e7e18fc26c4f5989423d62ae1c4a51ef95706355928cab7f16ac11055bd88ea56ee40487e4ab7318d4319873ea16f07a43a590b7075156de0f0838b0146062a377c6c70a261bbaadac381074d56ce1b081190dba1b5c246428781820a1aad8c6710cde15eaad7c60708d61892ad6c66909c21a52ad5c6732b530f8cad3d10f2b4b074423355a385764b7aad0c13b0cd21d2c1d487d70efe206c4318da5263e12a4349551182761384a88559f8eae51da8f6d1ed25bd56762e685d32281566e1f192f4ab33195c65340738ce6135a038c073000201c2acbc75509de151aacac4d715ba02b486d4bf1a04a40ac2558ffa854b0a945f855939e16564678e822f1db156162f4842aaa9b16c439f552faa5e5532ac0d3410052473402a8294aa9b2d2c3298b66852f07f414b53918b224e4430154e187860efc2b885630c061102849c6370919286e50d82b12125286ea708a1aa1bf0de486f54e1856628e2849d4e117b13b5676a9092a92314bca215481aa9a5244a405517aa2e3fe481584bd1d09531e25c8ff4a5db15742b386028f5f3fe480c84a71d090d560f0838b01461e320dac5e70c0506be0a392cd222e52fca6341ab85360da412a874d0c1206ac14281af036a4bb20d5c7af0f5a1f2c3e98355035647fa630cc611a2555de3aa86aeaaeb162c2b385e70f72176aab9c0b3110d5426026861d0afe08dca84555f8782557aab7c33106362a0aa14c28b28fd0a861509428a1cb529c87254698bde51a2684c19d1a11543e368950eaa3b0c8ca8e554f8cfe553aab0c7552add14ae368852aa9f319fca7c54bf8b6a52fa99fc141267d4bf636c92fca3f718548fd54c580ae5312aafc5ad0af5556e91d868b0d1a40ba461c9b9118613844cd5559a18a3d4aaa8c42d16f15536a4084b109663a2aa7bc7a70fad26ae4cf89ab08f2263a862d0c529ee388a50aca15222d16962d28616aa970f8c966553da2f6110aa94c03b2ab152b60ad91ed074151fe02a94c8a17738641378ed69dab42ec2538ed4a2c7458ca6451b1a36252b473551b1894a12f473050d3a8fe434c8d85517aa2e3a2c25b8e7aaa2f12ec25c8ffaa9e70ccc55c52338b5e08725cad4f325bd2dce09c813b17590a865b982a1056e2e528d2d233234950a6a148b32a5274a4c96f551389be2d3aa83cd8f168d540e98784f0a8d316bca3454f784e609ec77954f390ae188a949c85725254dfe046937ea9bb127425790b8a9b712d4256849b1d8d52f67838ef5094a3bf2a1bce1d1caa05fc78d5411a82200b40259436a46748cca5e4de78b123e526e9d4db1bce374c1178ddaa9b7536c11c822d1dd1536e76d82311e7953462c385831f2553262d7821ea973133c28754ad894e3e0aa55c61b1bf1524681284bd1d0552067fd8ff7096a39ea8d2cdd7234a3b62a3fd1b1095212f47fa54799bba3d441188edc9cbb3d6472e84a91ec550be23c81211d752dce5f582a316e550a65ae82a7162d4e6e145881ca733398c0a58f38a72f20dc01894b89d9f080476753758b121b925f1c64317c5430639a954921821342986d0791e1943062429170a0f3430478f4a638bde185a18fc31f14c527665f689d9151d0c7e19a831e9933079c4614bb399322ecc19a8a82a08f41e482353059d8e129475452df8e9a0ea2722ce450d12391a83cd079066a5612949c74d0c49434e8698e8097632ec418e8ab6a4773f5481086892049188e3a68622a46b106c23151c38e9a188c42b91fe9c2b38548e18aa4a41b02aca835205a38a55dc8c64ad787820efc2034a6395ae0c745314bb399322eca823d04711990d4e2d6950285f30be40d98352a3fb32bca4f51c1a18e4c3a104c04f041146d617e8250a327146490246c189c21b028bcd1b70af545761f184d8a19b0dbc1b88aea90330e2440c50bf8c9a1d0c0f48329268a42de657930ca1570aa45c242a5a72e2f641528b869d9f3b3c0144be3822e124a5c7d4f30d5d) (q (ReplayFast.packedGroup 6 0x2024236440f9a3a011c30d853d1a0a11b440588291a7e12b46858d1d0b02011c30d8d050a7a11b440388470d0e203442285c30aaa0f44af085fd0dd2352c2168cf487a3186c2c08cd32bc2344440288070eba1f8c9b683d10792456c41b84b7094a00d4afc95f5086a3192023cd1d0b02208c0238d671a2236dc23984b7097a12946df8cc71b52146c2648d7726da1d743b287e11b1a0f3401a840e8a37043424785011a121112239c5811ace34446db853b07921f843ae881126da11fc6bb8da9099210646b693ca883314e429d8c1e808f208c023847319d210dc21f8cf50a7a34742c087f907921f9c41987e10fda000429c84110832177460186031a521b8428d47f98b0212dc25e84a51b0e330c6d1876526da35cc9a8856f07f2300c63d8d29106e1fe420c47658a7a14e469c404788e6208c68e85810a7a14e402384430ff61d9441387ff26da1fc43ae87fd0fc20f3400180350826325a413cd1d0b02129441384db07ae132468e8581094a209c25e8001145257ec64293a7021a15bc24785270c0528a668e84bd000257a465d8603021a149c2474827993a57ec6bf47fb9046011c23988270ecb324c6aa8c5d0ff61fbc4038ca918d60fe43b24827808e11cc68e858107921f843ae936d0ffe57f41e487e3100e1f843f683f92c0d1ffe64a95fb1ad5011e23988231a3a160429e87ff008e0f243f087e30eba201c9b6846d0c4234c429e8d1d0b020f243f1880708da1884646853d0b020f243f1880708da1884af980e107f231a2023cd1d104611cc3ff85b90a7a14ec6498d2f1aa60fe46358ca9100a204423f8d59099233fc02347ff88661ffc6b084a11ab212ec65b810d192614f429d95ef08de20143ae936d1aa613249a8848f0ad2106c1fc8a29180a07cc078805b07dd1ffe2c084b7194a00d41e687e10fc61d74403936d2c120fe46b944739046347441387ff086611cc62f8d5d096e36c262fc5811a2212b46b047ff8b02110c62f8d111926355462e87ff0ff620a43f788071a7e4db465484b50936354c6358cb71ab200ec87885290a5e579a413c581087e10dc4138d1119d1209e2c085b90a7a14e46ae8d831b6212dc02383c924121f843f6841308320214a078d2688e7208c68e858108e6357465095f301c634da239c8231a3a16046888d3f192611cc4134c5f9aba3284afd8d829047208c640843d085e317c6508d8318ba1fec3f78807195231e41fa93b898bf31b4402875d0fda31bc62e8c5e98df0ffc29d8cab18dd31b61ff95f70ff61fbc62f8ca907e24db46364c5f87fe14ec62f935507e23252afbc3ff2bed58266528ca918f557deafb96079952317463755f78a7a317c23780e5191932ae9aa83f11ad532a629e95f6980714f429c853b195a50e49049105180613a46064c81904636dc29e83ff19020fc46bb936d0fe22024654846e9047347429e88232c0e12b46df843b085a32ac6c68c5d0ff61fbc403936d08de35dc07083f51901581e4118d1d0a7a34fc4138809191211b2411c43d087210bc68e853d104612b46528d8718ba1fec3f7880726da11bc6b980e107ea31ea411cd1d0a7a34fc41188270eba1fb4404936d08de11b43108c8d18ba03846b583f518dd58163aa8546ac07330c25a8db0998312b425d8cc0ac0317a42bd55ff90121fc2afbc0e108dd103e20795f6abfb14f43f1880708da188464655fb806a31743fc83ccabd312c425e84a52bd157e664a8c5f07f23282afacc971b0e35fc6848cbaabd315bc2f48d7f1ad6360c9a88cba9a5f4db43f88473901234bc29e862101c611ca20cc53d0a7202342f18418abcf14f429c853b18720f8c60655e38ea24ca2af0c53d2bce11b4aedc8070ff54ee69b68d709a7f14ec9dc4c898c4234fa000c3d30001105e3f68416800300046744765a6da354a000cd1d00021d9464453cb8a7a14ec2208cff88362fda669c53d2bc1322629e857d18ca1f8c403846d0c42334a632c3c9096e342a3b2c0011a3a15842be8765006a34448f283cd0fc21d743f6936d18ba33fc6778cf51a0a1404264848c8ecb34742be8c65094a11fc3b287e707913196644843f18c934e63f8875d0ffa1f8420980030799319668e8001191214442b0857d0a7a14ec69c936d1a22319425e83d10fc6201c236861b1b5236dc6bb84c9091a35b62908c209a2314ec258868707924f2c2724c658ac215f429e8c6507921f8c4038d109a7315f429e85390fe21d7440487fd0fc211b41e6861b0006104cafb4c658ac214f46328d1188da186c6d48cc71b6e4d446bb4c658ac215f429e8539100a201c3f687e3079a000c20995db2bf210d46bf93511ad5317629e85392bc5000668e800118ba162c6b68d3918ca1f8c40387e10fda14f468895e708de0384644843519e9576e21a8cbaabb3067495353a7993a321464a9351194135b62be883718c934e63f388331a72320463d84b72bb134e63f0875d0ac215f429e853b0062479469c84b1096e12f46d88da319864d44aed8d729a731f9c419857d1a225764af980e51a7132a60728d3e98bb15f463f8c5d1b7a12dcaf980e51a7931762be803123ca369c2b085972352331425e80468b2f14f429c85011b1620dc3f087ed2bce104c6e18087087e32a2000cd1d1a2217dc0008596808f14f429c853b17f2307c61383e309d21012000cd110ac2) (ReplayFast.packedGroup 6 0x103e29e840f17f5323e0b98028881f1fe4328853d12f625e429d8c050222165c02380011a3a103c6da840b09360fac1f484291b4d103e00087f90862194429e897b12f214ec60281110b2e103c2428c7f190310842bd4c7f8a7614f460291b70b9a17440778a9d182e2cf451684e300d631e2207c00102221fe41f9853d12f625e429d8c050b2e1344210840e8853121c24285010af610a401480431982580a3fcc53d0222165c68e8bfb0ff2317e62f84b1095a126c6b085011ab1317e6ae84a5096e367c2808db0945314f43298bfa8ff314f468e8bfb0ff214ec29e8c05022228a44bc897b0b2e1944203840d0b5200042428c810af5295e59e85d9182d28a629e8d1d0002165c0888651081a101c2d4853b180a2fec4bc897b0daa141c28781c909aa19cc60b864b19523062328cd1d0002011c2cb811118fe14f44bd89790a76301429b8bfb0eca0fec601865109a6134451481c90382074c0a0840f0a1e10a48b4476594ae36d2328c53b0a7a30140888bfb1a3a0004023859718fe25e429b92cd080a2e94601876500fe00ec01c8a9d167a479c6608e710642580c102850116fa32a41cd90c11832192c3288c170f7235146a195fb191d1d9668e8001022214f45fd80470b2e31fc2028c030a7630149668ba5090a25ec4bc8c95039243bc54e876518be1434214857b0b9a305c655c323097d300e29e897b12f21b4436a8c190b9a300a3b2c53b0a7a30145fd8c951a3a011c2cb811118fe101496684870a0232a460c864b0ca2305c2e685d9299a14a429e8a9d17f6165c68e853b15e604ac0908e71196e32ec65c87650ed932a62938110992b347400080470b2e044463f84050a7614f4602897b12f2135c039840f182e192c60c8c818842149c2ff844098ff14f4200803d1b6a2fec25684b5093636f46628da70a5243c2601c64b182d28fe306846108ce109c0e895cf0af50f460e5845b0a1d04462cb853d0a7214ec08883d118723034af3898389a613440e8873508cd0f462cb85390a7631fc1e88a3f187d0f4663f81110b2e011c68e898318062e441f183d0972355dc339957c9307260c2cb811109aa0704abb84d118fe34741f18b909307165c29e85390e4a1cd435781c313061e945fc49838b2e044439286af0382134c1e0867b0ce619dc63f80011a3a14e45c88983104d31fe2cb8c6c897f138c25f41118b2e14e429d811118fe32046368c3e9903165c088853b0a7231fc51fcd1d0f161d5461e864b183d1e2e8a9853b0a722f7c9948a1d147e2c0c1c18c810f161f5492f82bb1875320629c853b155a06dc0d89193183d31fe2cb8111008e347429e853918060f8c5fc8c7f0ca6304a63fc597022231b63a8852d0a8d300e8a9853d0a72300c0e081c303de135c039873508ce2fe45e68c1115362bc409084e318d9300eabb86af0e4a1c9c3a884d72b4a2e4629e853907a22fe252bc4b11ac5044629c8c270b2e000468e85390a7a3034af392f5172214ec61c92cd175e26941e2945514ae074408890ef028a119c24983d50246101c861803b16ae08147384a57ab9e443c39a867708c2209e20e857a8b2f347429c853b1806295c2cb8827187128a65148d59097a32f2514c4a5192926e623084630e6a1fee0e884d88b2f1fec0238d1d1902165c514846108c61cbc0e5850e8b2f32043fd859708c21fec64085971926149c4dc459794ae011c68e83f707e20fe46b18c7f0b1212dc2cb8dbc9373320452b8c030002347429d89b9194b194c62249b9878a1214276860d1372192c4de4c978a4e324a64ac4a9196d324e23084630e5e4a92646c5070a121cbc95a4c8582f248fa640cc0314ae347429d853d180a13b43278c1698df149c2834a5798061fec0008c6f0a7a14e45fd8987184e26241f18c5d14ae12143064c6f980614ec6104c6b9b0a302a601c4ef09d2347429c853b180630f43278418980713a43fd8d1d18d6361429e853b180531ae3a88c6a87a314f429c83d098d7148c5b7950e98bb11843d284c907da072c36a850e8db3295c23046d58daa1b642bd47fb8a7a14ec62e841b18d630143fd84ef18111fee3fd8047190236f462e841b0a7631ac29e8c05265e2f2c26d8d1d18de2fda640cc5d083614ec635853d0ff630149978bcb09b6011c68e8c8118120ff45fb8a9918be31b2640c53b0a7a13bc6024c6f8a7614f425d8a9918db0cd425f4c6b98d6317420d853d09d213b460b4c6b98ba106c68e853d09d2193c5fd4c5f897a12ec6b04c5d8ff631742748c5e897f1c7c0d881b90e2a12fa62fc53918be309a634c43701e5317e29c8c5f189e193c68e4c658192119a62fc7fb09da317629d853918724cbc5ef84db008e347462e8c3d083214e429d8c390e3e06e438a864b187e14c45568b0302420cd4888869498bb14e429d84ef18711fee68e85390a761fec62e8c390a5a307c61f864b09de30f262ec53d0a76148420d8c0498072fdc604864b181528a61f883f907ee31fc6b18da7006216248f248478e3e06c40dc871522251fee3fd8d1d0a7213a4613882789da193c627482386221ffe191911b175d1fee68e853d0a42149c20d8bfb0ff3194c60c45a7802a0094095451b8022509a207c5a70cee15ea1e8cc110c96304a023c51b081e0fc468e804707a233a228dc0470c3614f423688050eba4db467744738fe2))))) (q (q (q (ReplayFast.packedGroup 6 0x36d4349862119ad117602380010c6e1c9c3928418884f0f440008637008e1c9c39285390a7630e420cc3e307d90f460008637008e1c9c391841b08c20f443d243ed8ff6119a023c00108ba0fb431b804707c626e2023c419008e14e420d8c2687db117420c80471046109c1f6898708be183420d8c5c88bf10640238813104630b420d80010b22165428886470e3606dc0d885290a4e111457d8c3101420e2432843ed88ba00041f685950b1a4a1a1f6c45d1046109c20c80470a6e261c1f64427878a0f0c1e086d887db18341f68a3f0daa15ec21387a503ae117c39f48238832011c29c8c26902714e40238419184e11743f7c41b07c6324a3c5c33b22e5166636a857b084e143222ec4190a76011c6104419883213a435781c10386480a20cc0471b0a1062023c0470b321fbc298878b0fde1664296804708ba16643f788131045209629c853b17be0cd45564823a65e14e40dc87150a7636145ef95571559204e29c853b09b6138c2a3852315591fe66448dc28fdf0004a38845c8f1714e429d8d8516051d9631a863728951946957916c8b33117434180010cbe14e429d80471872000429385390a7630e4368841b2a3218dc64644cd82f21b741b0445d88ba011c29d8aaf008e11746cd85390a7630e400084cd160a04943288c4521d64e3462d85988ca314ec22e80470002366c2668b050a7230e43288371178e1b7492646518dc214ec22e80470002366c2668b050a7230e432886630c6a4932328c0010a7616442c68c411aa2169e30f861b1a79133629d84cd17c20e54090817b0c8e1c6c0db81b10e2a04b42cc84291889166629d899b133a14e461c85370da2574cae8873f175a1a6c18b8cb4899b04840bd853b1336267429c8c390e3614dc0db81b10e2a133462286d12ba604b41938c5b196a1a6c39f445d808e14e429d845d0a8e36143c5852d187d13363238429871210a222ec5390a7613bc6c28c3c87bb0e0c2144047808e070c0e8845d07ba133429c8c4f0a5719cc276910e87bb1c540dc81b10a721c7c000845d0a560f8c2cb80010e3e14e40d881b90e2a2ad41ee86832a764c3a2cbc6470b2a1634202840909b6019455a832f29f514ae02381c3099b13a43574485875232bc348445f8e5a13341e8445d88ba106c94d445d808e074439a845f09ae13b439a804703a2117c26c8487000218dc1e2845d1926034406681cb27264854242865b005216542c6844500721022023c04707c648d2272cbb117d512162b285770cb510a628c92a92325011e9038485008e136c00086470e3e14e40d881b90e2a0f0c27484ed07c610a44d28c4f156a119c5f1860d0b2a16342048065104653ea242c04700021c7c29c81b103721c5431b842989d213b41f18ab5189e4c3c1eecbaf064642b2023c001008e4a741ee8637081f0f8c4c143dd8e6a0f8ca9042a38786209a088c3c30b225802023d0e70e5e011c0e4841b2972118a023c735221d00062cb8111054654941ee82a30222165c02380011a3a14f439287232a92103c27294430a9206fc0e0850d0a1646dc26b848507d614ac62f842907e6169c514452b92e23202272c1110a420a8a23fc7270e4a56a21f6c5690ada0fb451f43dd8546044429e853b07ba11fc3aa8d85181111fe2cb82a32a4a04421eec2a30222165c68e853d0a760f7423f864b09ca151c35785230386439c60544e59a3a11fc32582a3022214f429d875118d511fe29e853b17ee103e1518d8502210f7615181110b2e1c9ca9242a38222165c0238d1d0a760f74207847f0eca13941f182a30c9e310a151c3e30a76310462f9105171a17645a782a3290214ec3298c450a5604b2272c3dd1a3a165c088840f08fe317c29d846108c61cd40e8910f192e329223fc3dd0a76139423f83dd0b2e14ec328447f87ba04442cb80010a760f142cc83dd0a761392207c3dd0222165c000853b081e11fc27283bf0a7616666108485130e28fa23fc53b0b2e0f74023840f1a3a11fc2cc83f30ca3260c61045998a76102c272c3e3184111fe29e853b07ea100497a8db51aea369c23f88130fde20941ed876d09ca1664691868b245208fc6a3440f8b2e011c68e840f0ca2100464a440f9a3a00042cb811107ba106c20780470ff228a41f9846108c61cd40e880cd01a2443c1ee83bf0222000429d899b0c1a122c1ea8028945336d425a8cc48ff3106c1df853b008604343fc8c9307c60f9c4cd80290daa4afa3fcc10d008614a409846519a3a165c08883dd0836011c29d8c8d08761944514849b1b4e1fe463a4a2987ba165c023853b1b6a31e43fcc3f32aa203844c18a408ca3327424d8ca0881f0f7408883e50c22106c23043dd8222165c0008d1d0a7a14ec60286510ff2103c5fd8cb707ba300c8db8c7f039210ec28643dd8ff232dc1f9853d0002011c2cb81110a7630144bc897b0ca2103c5fd8d1d0a721b5465484850af617745148d7118f20f746c14a298a7a044468e865117f612b465e8a2918f532f629e8001008e165c088853b180a25e44bd87f9081e2fec68e84ad0daa32a4242857b0bba32dc1f98539197a361c6b983dd809a0f743f887fd082132f60888d1d145314f42938a29183132de29e80470b2e04443fc840f17f634746da8d8b095a36f421c85271b8630642fd95e09953143c0e484d307e632566da849b1b4d) (ReplayFast.packedGroup 6 0x6e438a853b0a424cbc27484ef17ee2f2c6048a99066a0e9c4f58aef023607bc0b781a28357021400081d3036e14841b585950a92151c0df875526ce06aa0dbc001010a011c38d853d0a7206dc0d8871504e22fe48a98bcd0c8e14b429783dd1825074e0429153008e0004323871b0a7a14e40db81b10e2a074c5e6827107a2304c5fc852f07bb2bc41ee8a9a87a314b404242718a7a011c29c808522a62f3400086470e3606c438a85492886151c0f98a9b15e21d543a88a2b1822303c60982bb066a0e0c1e883a883a7021400082710ac615942c8858d084e10a40df81c108ba151c0d587250e4614341f6848709ae112420683eb03a511762908084885310a40424427810a109c214c5210a91109e00082710b1a011c29e8085084e1034032915315c214ec57786470e3e06c40dc8715037e296c214911717220c7c57b94fb09c62bb2214c53b010a109c023853d15de121c290800104e216340428405081a015c2c885650ac6151c391850d03a611221f6c08506d6454c02380010c8e1c6c29e81b703621c5429d8bcb18162a641ee8bf687a3117c9ec4271810a109c1b59153008e000438d853d036e06c438a853b04e20f445e583ed15dd109e292944287db302c5fb864707ba2a621e8c0010c6618dc31a808509aa07249174271810a09c41b5c7510a46151a138c001010a196c3aa95248357142c39185468267148c0994085808e000429e83d10356021413883f7153a14f45fd8af302420dac35585d9167a04b41958cb484e314ec29e8047180a09c4276867303562bcc00086470e3606dc0d8871517f60fb4acc8c1908522a721f6c53d008e2fec29d8c0504e219cc04283e903562bcc1e8897b12f20004323871b0a6e06dc0d887150af62a74090812d18b633142148c1922b2179460a861b198d09c629d853d008e30140d58af307a2000438f81b103721c5460b8bfb04e219821b5c53d17f6305c29d8c050c8e1c7c0d881b90e2a0e9c188836b174a4b7488d42718c8e18e454e8271074d0866293865e82ef05dc64741d3807257b2042c0470a7a06ac579853b180a0004323871f036206e438a80850c6e18cc98784d117f62e9454e84ed182e0c8c1d34085808e06ac1e8800103a6086429e853b180a2fec9668ba515e6191c38f81b103721c5454e808506d6305c1d3c12109c627aa042c53d0a7630149668ba5153a0dac57989790a723034339807302822fec09091d9197232d4355840b198a00f49b68add0fe2021421187fd082632ea1b5c31106460c741d38c17179e19cc3ab86be843314ec29e82191809074e023853d07a214ec602800104320f44023853d0a7230344bd897903562bcc202836b0daa101c032853b180a4b345d285b900022a741d381d30ce6305c42384e317f5074e29e8a9d0b722bcc29d8c050a6e135c0e081d103a62fec09084bf182e1aac88a952919690e9e191832114ad0dae29e853b180a4b345d285b90b9a2a7460b8bfb024232aa138c3110646446c5d241ab808e14f429c8c0d0a520004023853d0a72303429d8c0507a206ac4bc897b0eca4bf42bd867b07aa0fa4aca8765043313b433041ab84320004023853d0a7230341e8897b12f214ec6028537089206ac5df86dd072e1d9497e857b0cf6198c37f873f22e21e1a0d5c53b0a7a011c6028979000214e4606876507a225ec97e857b0cf617dc0b7871b0a6e069499d81c503da28b45e7827118321bfc368873f182a45c40d58b7c84e30004323871b03621c541b586f1192221ec07187dd074d086602382190bee110429d853d180a25e429c8c0d12f64bf405680b521de14dc13886dd266e121c5fd83ed1a1633a425c8cb087db0e5c05a80ad2ae64734a9592fe84e345ec667827119c5086629e804712f2000429c8c0d0eca0f444bd92fd0af614f405a80ad0a72303497e816f12f625e429d8c051a2e10dc90e85092412121c5df82650052333c10c825516f90f4600085911a2e00042c685a7008e14f460a404788ba011c23f842707da0f4402387230002191c38d81b703621c5429d8651257249343808b050cb63114610875717c20f74557465188ba0fb402380010b2a16442c6840d0e4e1c8c20d924d0f4a111406480cd01b911761f6804700021a9495c87010cbd109e6c283ed808e0fb43ac842708ba194427488248ca3011c1f68759084e117423f88248b2f2f8c88b448583e20eaa1f6c04708ba109c29c853b18720c44393872507c60fb455a8be30ffd109e22e868307a2011c39380010c8e1c7c29c81b103721c5429d842718720f8c23f846709b62ad4064869329f6291c2cb886901ca196c3ee83a90ea62f9a213c45d0a76011c29c842718761d645ef845f000212142c8858d0ff11216023875108ba1a0c1e8865b0001117e00086470e3e06c438a861b0c3e121222ec04708ba14e429d8c390eaa30f222ec427008e1c9c0008539189e1a94ad54427808e13a423f441983e615221e8c0470e4e1c9400086470c7218dc1e884270eaa1d443ac845d09b6106438f853903621c5429d8c3f17be30f43288825273d117602384270eb21d443aa83d108ba117a328c5390a760e0c1b58b0321ae2f1222fc53b0a7230ec61e8bdf187e0004323871f0e2a2ab4412845f0b721a4443487dd2605117e29d853908be138c60f445f8002191c38f81b10e2a)) (q (ReplayFast.packedGroup 6 0x3bac3b0946e94b720941fa83f9082e0f2430ecf6104ee3d0a20bc7e30fca1d8442485c50b9615542cf86831dca3bac34385fd1dda1b8432f4003904a263452d85830c3a188454d8279155a0f24412898d14b6187454d82790b06188454c84ab000638c477389db21fe0a0c780400394b62a6425884b30932187454d8825131a160c3108279155a456c0018aaf1c3238dc7168e0f0b3e1eac9a585c51c5213cc20b883e955f296c54c84b31536276c136935d1ca52ab63f1876104da17142cf8e1913b63b5a54dc98d0c3a188452d8583104a3bac2cf85c5108a1fa4a308e3513b63c1414190fe8c3b263452d8f770b06209430e8ee10b3e171442287e904da3bec4ed94611c552a661fd83f91626263452d8f890b0620941fc82791dca38bc87f828313b63bfa546c5b10ce60fba544c9db29c5296e1fa8f6107ea09e4a6083f51c4a276e0ff8057078200e4af5498d87f63e4c02b83c104da4c547818039153120961fa83f907f60894412949b2506276c52b8a5b15122a344c64a99812607fc014498d8c3e0fec02b83c1131a4ebc03e802901564c5254bc3ef0ace10aa546c01307f60fd44ed9283104a295ca6883f92936296c54483c90fc6201c30f822500ae020c06b8474951312642598f7f269a399a52dc22b07f6209452b82771db9295e7c9822b1dd528fe33a830e93d719cc26a482587ea0fe41fd88252936276c24c84ab096227ac1158f7f1f1a346c7ca49eb9dda3b8c68d8ee6904b27ac11583fb044a28fc4128f0304d23d42412c03907f6343c6898057078207fc97580930fb200a40b8882502e228ac14a918d01160b2c8b84a3f93d608ac1fd8a2d9c6609d47a84a2b852a022cab649eb87f60fd44ed8ee90b060f243f1880707f64a0c774862113d520960e180c7253220948864a29990a14d24f5c2ad08e9209e2f5882693bf03b404149db9dbe08ac7af499b845638ca4c3c1c3052925c61e083e9028225c24c1c58321fd25c626a84890af522e6260848090f7160c2cf93be90ef3b6c1158f3c90eb3cdc11d8e5890d318dc0884851a2a62d72423c1351519209ea078261012e0a52412c43f0345208ea289580902708d47c347ffa18e446a3fdc4e102764484a8847f9aac2020a3eec0c705291f662f58cac8f9b51b48c88f1e8b4319fc2d047c3a2ea51723dfc371058244b43e692c287db0fb48d6476f8ede171a3ddc5950cc51eae31b850109251e9e10582948f1b145c3c6478b8abe15bc3314765959a433456c471f8c6e198a38bc7db100611ac30380bd249602f423587db0fb21ddc42880e72b5e02842fb84468e2b150c9344701818e471a37acab90dea276c158916715250b5631e82d48deb2af4aa982af14e91156096951686ab051c33f911b061e082c1a4434ba1fa04ba17dd2e106c21b5c33142f79f5a3efc1a58fc8847700ecaef41ad895e12b4745418b8e8e058c28b9280826b04d45548757154a07d409ec4ef0d5d04d655281f5154e1d2409a89d50e2a2974997921f0a2214845558aa30bf60d5209ac13d155204d412981f10e2a0e540c580c72912440c0968aa70e4e036489d81ad14d60d142e082fd1caa3c74784869303670b8479041ad831607c409a8253018e440c393913b291208fc89f418ba4ea1c5452e838514f62a9c14f813d1552197c5878ff082bb4bb48af413d827a2a9c9928a6b0e2a29741c4813504a607c41ca85fb055e567c188833b1502062c43b87ab04fe02840ae8a7b018e5224892805505250576102815c83172a041888a6b055e17ec3a2871514ba0e243b2813504a607c41ca933d0dea4b4454487170d862a8c2a0817906ca0afc893871f190a29ec10282f70f861ec4143841b152d057615785fb10ea21bc43b87a70f5a1eac11d828704fe019454b80a122a104d60f88135076649d4554865f24ea2aac326815d14f607c455385fb053e40c47db85eb25c9057693a8aab026a07c441a83b31552197c3268a6b0e022a9a09ac135027b49d455541358eca2a9c3a28a8103e21c5452e8395117222ec1c585fb027a0abc14f8a6b14f64c940638aa901b219ac18c82710c9a0a54544820302ba1be443a87c105f606b40d9813503163afc22a47658eca1d64552413d83e204f43c3c75707611d9628891f115491d7e3268ff0827b2aa4370864d0cbe3c8209ac135027a4f340ed47158e2a2aa439dc75723a51c7e06394892206076c30994cc8e3715742b486628e2b1a0c8f18aab03da197c3268387154e3fc415a829f13aa477c53d4701855e3c82138c37104e11b663ab878a8d271cbc39d872728a644e2348c33b0ca319d435f45038a0612322d3cbe3261d05660ac81e7252115b639a947f061914de0f395a08a4b110cac28448897f160c6f3445f852a2c6222ec5670abe176a214c56b0ac6176a213c56d0aca176a14bc1ff052d0fb688b90e887bb4b34a5f94f887a30e6409f94ff074f19d4185436b8ebe081a17cc2f9072e0dac8bd936508890dae17c8d651a5a09b469242f99a5a35249b182691a490bae0f381e913ad09c618c82c10d92193413887bb05d509c63df87c905f1074e289816483734b840b6917d281a068a0dbc1c1227506c633984d08357277c0ab40858736184c39f404783e24ba2000c53d0002011c29c81ab010a14ecaee40018356136c04280470002191c38f853d0362) (q (ReplayFast.packedGroup 6 0x244a1d839b07ea4c1c07690e5150a17d42224003854221f41fc805700064b1414a87351732183c0458970898b001402b84c510eb00e404144c587f20fec002945b22a64c5431084c48f2f0ab45ae4005812208fc1fa83fb28fa133c00287971f250a861fd947d0541117e14f8b1922a62c5a150c09108be000c009882507f2015c150887501062d748a99561068d21d63fc83f922a60204a434813824a0a923fcc08120a50a86048845f00060c441fc83d700ca1bd4150808106720cf45028b9713c21fec0f381e514450a861fc809108be000c37a88250622015c1eb806514e62d4427282a10ff62d8a37ac5a10c63045c88b44e583ce214459a42a180260cec3fc82a088bf08fca5f4091949e117c040905307f6117c124820b012218c4828409188be0fec124820b0122293c543958b09ca1bd400f845f0102293c1fc843501ba510c5f444e58dea007c22f83fb0492082c272808101220fd4222844101ba14bc22b46f588be01fc048887d07ea015c1e08029239a036457b445f87f2117c1f186f507da43a488d8117297e0244527887d00ae0f04863945b00fa00a412c80d923f11bd622f8091149e0fec1fc8057104a000ca7c801301062c945c6905116c62af4556445f8122293c43e83fb07f2015c1e0845f104a000c1248013003e1bd492085b107de4b1458c46f5964a2e34828946288bf46b437a910508be52fa37ac091149e0fec1fc86f510ea2c4c79c8813299e2d8a43ad1ad0dea52fc8f4809d089621f41fd83f5099e015c1e08ab1131a41447998f3508da201c3f183c90fbe126443a498d846a0feca3e8f7507ea3d7c267846d100e1f8c54c898c956302441fd947d28c51bd604883fb08be082c272863120a21bd455a8ab109ba2a9a55ac4e109c6308a37acab50de918c60488a4f150d13960488a4f07f22a1c79c445f8102024452783f9172e278450284e1065e3ce2048c09108be02045278a1a88bf139431883fb07f20fd435e809100fe0204a3e845f040631849b98aef149e21f402b83c120a6082ca28802901ba49e4587874f169e0f8c0a08b7d090e2e84220819b03b60a2420b8fba97431e2c2154b4f8b6a46b4232920f086a424c8c54b0f8d7a080c63085b526e62bbc35f95b90ce646b4232920f086a12348c54b038eaa2872272d58b07f60fe4a3e845f149e2c0c3aa84e496071af41018c6115de45bcae8841689cb293c1fd8091010251f422f905304161392318c09100fe0fec1fc845f15de45bc43e8057078204b40979279003e0434085810716fa0e9c8d6937101a61e948f485f506c20992048ca4f1606117c87494bf07f60fe435e820318c22bbc02b8083018e47e404881eb07a218c2048c45f297e0fec1fc8aef00ae020c06386bd040631848b790e92ba21d54048445f87f609241fc8aef149e117c1fd8a4f0492000c00980570106031c58c4091812221f60fe8025000502461fc83fb15de024443e8b0f169e0fe41fd8aef0122293c22f4b8d9626532c79c4b7d828227aa5a7c3fb07f22bbc52783c1297e43a488185f528b6099403e927b21da0e9a587c3f907f62bbc048887d149e2c3c2da845e961f0fe41fd8aef0f4a293c22f805707de0fe41e090e907da446c08b8029160701f4a2d487d87ea0f04008801f000616d4a5f887d15ef5144a71910295e318dc2494aef8e6a1c9c35f409187f60fe435e8249040631842da9373149e02040fb93c122de0fd41e08aef01221d3c04a86bf084a1cd433a867308ca4dc2577c3fb049216d49e083f922de1af41e08aef0abe1e2c3a786bf0cea19cc9b891fb23592a66a3083c90fbe38cc24c8e67153234247bf44cfa9a23d842bf8f5e812b195c32c857a8123007c5788095011e024422085350a1e133c9d24af188921114211853495df0fec12485b52782020403f83f907ea015c1e0802915de15ecad8959915be2bc49b8920f15ed2bbe1e0805700fe0fec9e0802907f21af41248a4f01020fd432c8aef15e12bde29a80dd08912bc61e091ad0ce643bc26a84870a6a50aa577d16f07820f8c5778441220a14d49b8817321da143c24883a695df1af41018c6103ee116422d841b07a214d49b8844915c344348814a4f949e29f63ab83ac949f2bbc57083f922a60feca3e8a7d15e2293a53eca7d14912bc657783f922a60fec6298a7d849229f422b8f3894fb2ed4105829d065e29f2577cae100ae2bbc001801301052bbe1fc83fb21d22bbc348c7570d212bbe5708aef00722bc4ac38af729a6562a57bc32b2b152bc61fd947c95df015c0414ae187f2454c1ca83c100fa02040f894770e4a1c9c3948ae103fa52fc87480c7239e47e4a28950113b52b861fd882528fa2b360408b5c957b138c5a44ab5988e137c6194417882e0c5c1898a909537417c54d8e9509623a7254dc4b3096a4182542c3e3222e1124222850129b1296e983863193b603d230ec5350891105e542832717410ede75684ad1d5109e6131825f0be60d82002c003104a0fd41fc8a5b0c3a001413c9460800b187420b83cd006e2a6c0028f891cd212640868f80800b00dc00283b7093218c40868aaf84ee396a556c08114e518c6730944d1c590ede1db8ee51c5e398c2cf810d021617147bd8f29107e18c43cc85df086a3db254dca991cc63e140868f5a953312642558f7d021a399213cc2790fc6) (ReplayFast.packedGroup 6 0x15d42b191e303da4c8c32d8bbf004e005c3c8c12f0f220efc1e2918b056a263a3c8c3bf07860f14a8b900f2056407427a89848eef235c98788e68d1f1c8c1d84627855a2242263c7532ae2463223ec8ed0a3226221b5c8310f220daa1ecc6732a910ed61e083c50cd619a4498930f12bd03a601183bf002e0f0c05b844281cf225c07480e686d7464c45a40e9856a25a2073cbc7112e03a44b2806512022f344ad89690c0e11ac05e888905020ed41df83c117f22b5c20484db09de13a42dc88b512d625744af806700d21d2409d86690c4e213c42a881b10c61ddc40184c7263e56b434780e724360f6423e9047094a021c1b5820b1f5103a64b480e90e921d144b2896b12de18962778c6c81d32f344ad89690c0e225c23580bd0aea158c1df83c10c4a25bc4b28bf901d21ddc42a86270b721014277896b0cb6257432590148c4b225c4b48bcd12b6181c23580bd077e0f0c4b28bf90a5a03a43bb8855174a18925f4c67309d655225e3cbcd12b625a4303889708d602f41df83c105722fa45fb896f0e8a2f1c5fc80e90eee215499c8626978f08945e34bf797d2225c1128bc712d22f344ad846b17ee25925fcc1e511692fde29683bf078a380c7028e07093e25725f4c225234d2f9e1e183c50da231ba5e6c61517992f7e4a286c7190a25825e6c3c10786034c2344bcb839207040d14bc7912e22d40358900978b42cc84684a521792efe0b792c897630f041e186050c0e11a44b94baf87820f1409c813b17191c460698710975b435c8e94ba58bee11025cbc3bf0786110a5c6c935261e26025a7c12f03452c6e19d8675061607041d94b138c7e1232587c64b09c655fa57bd4a11e992b3687492c4957b0cdc1998a94956b2ad473582df1cad2ad616e82e91e5d2ac638186fd0e7d2ab621987a49513164450f499b83e20eca43bd5bb08e121467a8822b1db92096ae384928f2f535c43b445f93363862048c1f32aed000e0018b1900061e5c93a8a088007117c3cb874f0122000c1fc83fb00ae0f049628a8d194e56642c886fb104a49d41d880830386071c00a8085143d209600183f907f6117c02b8091258a516c0638a8905291e5e04888250f2e2144a2d4a99864e2c6a544c7350e4e17945778b990d6e16440a9834090a3000c0638a2a904b2c643cbc45f0122000c1fc83fb072a1d5c41288510f2d29861e083e9274227aa3cbca0925da28ac3cb913290a32144001482580062094428d2ed27d9209602b800303e2117c3ab882514c20e54272885094c31cd42d883ef0192489a428c00308be0fe43ab83fb05421ada412c00308be0e541fc875707f6150c3cbc6730d6e164430184e58bca179c39f445f8122209422f885109ca0fe48a98acc89cb0244412845f166a117c048882516c60fe44288a7309ca2d9400185f7159a34840f985110a9113961fc8091104a214422f807d0f2e01942728a15942a2c62272ca7309ca2d8c48583d7078207c43a9947701ea534c1a293330ff61bd45a8485188be024441283f910a2516a3cbc0570072020c04880eb15122c6422f8091104a0fe4428445f812229843cb845e9513036414a445f812220941fc845e950b03644c34a6181220fe45309153104a549a4c3c98707612986048948d142b516c3cbc0d90fb9054e1f4867f1429024604891bd07f20fec0a98a6128b6454c3cb4a61a8b6454c5244153856a0abc4e68153024a4eba52dc5910e3d293e1449277281d287e8b8857b0bd6440a4edcacb02422d2a4c6c9b1024e2982232c2c90c8902461e0805703fa4dcc2da915700fa020487494bf018e024412dd27903d6076c07a80a921d90246096809100060204874807d07f20fec02b825b08ca19d43ffc74f0d7d119602b83fb07f2000c03e80810122096ca5f90e90b6a455c0fe83c101b247e42328029281e05c493d918c88cb43a4a5f85b504b2027496084650ffe0fb212dd0e9297e07f41e0898d0d7a03648fc825b2236445c321811700520964169498da97e1314150c5910c05096e8fc85b522ae07f41e091ad08ca4b0404e843724f600a4876945f2b6502460018081297e131406390e900ae16d48ab937303fa0fe41fd83c12292524c1828091003e0a848fc940f02e2076c0f5825b025a56ca420c5010a69096e02b85b522ae0204a4994bf018e4dcc0488003003e0f041fd83f903fa43a418284c5054247e4a07817103b607ac07681f303e20fd412d44c58bca17ac8fc425b803e0f8c8749117090e561418281fd12e2164412d85350885096e6538348812302048748305297e01f402b85b522ae07f400183f907f60f04014825b054247e4a28809d08ca473c04842a18e4e0364045956d012a1ada048c3f9010243a488b94bf00ae16d4063915726e647e452d81f301222fac1578b3281230aac1598b5c800b0674a21400380ae001426294c30072020c26294a32986276c00282a1073602441fc80c701da000c10185b5292621040ed930702e221f696083ec898b0014150839b012221f41fd80570782131403e80c7000616d4a49898d0c2a4b043d291e9013a00a40b895f1239e3af498a862116ba28161558bea931b0a8426280c7000616d40488005292601f443e83f500ae0f044c68029151247e4a5380ed143d096e12d860f23f1263600283f905421314063800307da46b402b85b522ae)))) (q (q (ReplayFast.packedGroup 6 0x23d647a89ba9263113448849199d8612947514911877e0f0475984a51d3d243e1e083c3078a3ad475d844d1d5d23d647a916701cd23d6487852d139214844d686c711ea14444e1838303c617ec1599254921f0efc1e1844329c2242601180170a62492405b4905823e395246ec75328ed22360ef81e51119182e1e083c50cd2182a46bd51b1e1523361e183c50f364d0c36388dc90ab0f041e286690cd62152459c53b0a722662452c33529dd02f605e80bb1149225e1e183c5116520ee2e095ac8eef0f041e28933261e25d21b5c3c1078a04ec09c836a8c1719ac1b5454b87820f14334866b0eed0f66305935e874b136c1e083c51076134c0e083a52a921c942a583d9112d20ee1d284db0aea158c2b8856b107622f44ce88cd266226842718980919b20ec47385710ad6158c2ba88bd074a009c1df8017078a2604095812121923aa424b8ea490770e9426d883b2c0a235a41dc83b11761374466483b89be20ea481c4b11fe923c61c68393003a249246ec9a7116b32144a848b18c0e1824452c97b179a24921d2c3a511ae0e9447888dd09b624021d2c4db12060f641d28897116a23d244bc9bb118a138c4c443a58782136caa4873507860f1426981d103921cb428788a50cce0f6444b88b1118a200c4dd81df07820f0c23483910646269c4bd89b7137e14e40b186070d8e52743cd80c10fa60e9449248978a5a231444b8988920726744c084db0aea158c2b8856b117a138c4d08901aac2234247ec53311d923d629788f491e3138426e88ba91bb233426f899091af262426f88c491a30efc1e08407080a17648d348b589b6552439288b50a5e22aa45ac4e323062392458c4db2a921c941e083c529e2134a1d2c01d06fe0e92452c4db07820f141ec930f116224fc2718934912f136c1ec84e30a5a26ea427c16325a51bce36387470de520ee270899085630ac405192808ff752cc78c47cb839e1cfa3cbc2bf004e005c7a6812f233d1e4e33a83088ef305b41ae46d9a23e0f3a214c72d0e461aea1dac4f526d508262d1820886d7250498789a285731e5cac940e781ce25920ddcbe700460efc29980b30a49063e1e083c316f1039e0c780e7249225ba0c7c023002e063c05b896501ce14c44b7418f81ce25bc4b2852d172d061e1ba81ba81cf259407388dd0dc203a629794e081cf063c00e89190726039c4b583b50e86061c4b280e9057220ec3e59258857314e429e89611b0a256a074c0e903be22d2074c18f078a0f0c4a28c8512c2058c073896b0e860ed400e89190726061c29c883d01d21e4c15c895f2ace257215cc3c1078a4c3c49881391169063e1e183c50d922f7a0c3c01d12320f041e186050c1611844ad40e9803a24641e083c30176030444b8b7912b5039e4b28be912be2574074896101ce558444b40e98eaa14845b792c881cf058c0f091eb07160daa00ec0e901ce061c00e88dd12de0e245e6895b0ac615c41e083c312d2180c2fd906320ca1134834401da47a063c8b3801d018e0a542b5822113362f3421485630ae2180c2ba865d136e51f44dd83c1078625ec4df864d230d061e073927512ca492407340e98e02039e07380e9030e1b6415c87790a66158c297884f0aea15c430189b70cc60ad41df83c50ff622944cb819d21a522960f682b50ff6244499187cd2b963fc23fdc2b50bf64b544c447798a5e213c2ba853305e2009c16885750ac6198c00b8225004e469c462812f2b910ae642788f1179a237c235857505e2009c168801d0ad61de411088d105720c547e888d1002e009c2b588ab234e04a403591a5227237623bcc84f11e21de4188833f11ea22ac335874903ca04e485688e48ef344a447647758e921dd236cc1870db2039a3bac0bd08d6181c15c85c10ef11b6636c877511561fec8bb4305860a08823fdc5750ac622c419d88cf119a19741c387818c9a3d523bac6d923c622aa36cc6d923c6459c47646d9909e15d42b186d90d0619743ba864d0f0220d41c38ff1056a24f23c0c32f0d06469c3c088fd068a01ac6ed47818e8607941e083c5261e1e040358905102e240a3c0c64d070e38023bac32f03ca2f341e083c3078a25fc4a080bd261e20d44d191a7122204ec270806b055a056c3fd8de10f0211343ba46d98db220d446b893f112307b499146d9909e469c448806b114a1b6446848919122234448786d98db223f2448c2ad1bad061e0c388908f2b04e41c8879525a5230639a82909167230464288b2912305ec0118017016e158c2b88603077e0f0c222478d87161e320c3c17b01ce03a44278023002e14b405b80a3030e469c4db88c512120ad40358dc6830f028c2888bcd0aea009c41a82d1098e07844bd8951118a262429e80bd071e05844448795030d22261e083c5027204ec42ac939261e2672427d167113915e62fd933c81d3039c0748578906313bc66a4579a65e2272074c0e70af203a2401c9bb0e9226da3dfc27112711e460f6931a8c4f07b41d745798af2478c4018bbf03da15d4013801d0ac615ac00b862704420ecc32d87908c4f008c99081cb03da009c00b8b4e8af320c4188864723c6200c5df8027004615c41df801707820f14ae5875706762e8c097857904ca4c8414881d10e6a136431395171296261449a89970f7e2602418d1e303da44ec3ab95ca900707b48f193232b96) (ReplayFast.packedGroup 6 0xdae2ba85630cb6074c47a864b06ee13a41b543d987820f14987836b07820f14a814377874a3e2a074c0e9031215d42b1865b074a0ddc857897b07820f0c1e289b909e10dde07481d311ea192c4df40e983a623d41b580e908f90dae0e98189026223d4013801707860f141b5864b12b2268c4678c8501d226bc095942f11ed0dae0e981890aea158c32d8027077e005c1e290832152129c24f8919216214bc09541d3932e0f141e18131129632144c2853903a626220c4c189131206244cb800103a703a447283c5078604c44a58c85130a058c36388f50e861dec1d283bf078222ec5d781df03a625cc1b5891f003a0e0c19a8b7524fa53521b5c39307b1074e0ef8baf07820f0c5e68463123e02e41c98376831315d42b1865b11ea074c0c4844f08a2144427c836b094e152c29084fd089a11f42a787490e86271a2a7c13111ea0f041e1854f12ee266444b8b79111a205a2a7c5750ac615c42b583c1078611e44d1897511ce22f45bc888d0712548a27ec4a7004e005c1e084fc8a971144227813107860f142a744fd82563aca1b5c451089e04c41e183c50a9e23d41b58189078213e42ba85630cb60f1484c81d3089a113c228847d078a009c00b812b1d9600dc47a8743078242642268dad0a2204c4290860b0d8e152c27e882b10de1bbc8ad87e3100e11b430f901c8c1723a409088968a971d0c00083c10786058c36388df1156152c4738461263e18149c0436b878213e42ba85630cb60f1484c81d3089a113c09888f50786256447b8c85135e058c1b544f9889e23d432588f7078a0f0c0988959190a26bc0b18189097a1294013801706d604ac487436b91ee00041e083c308fa25fc4d18bcd16f2118c49688a701720e4c0f088cf06d62082228c44f031215d42b1865b004e0efc00b83c508a213e424f812b237513e60138017078a42e425c812b1d9511460138017078a12dc25284bd02563b1a227d4e12b9614bc0e985750ac6196c1d283c107860f1422790b52132113427889b912f5113e294852f0312074c2ba85630cb623d4253844f08a211e4305444f8a5e0efc1e083c3089a35e4759819d088a17dc4d3844f09f226fc00087430dde21bc42a879a83130624a7085292b9615d42b1865b077e0f14845818929c20f0c1e0907d08a211e4297860b92f60f041e183c513722672228c52f134d06260e985750ac6196c47a83bf07820f0c1e284510c161b2c3bb864b11ee062428a908720f611e422689a3137225fa3bbc3bf078a424484584f511d214640c446cb8aea158c32d813111ea0efc4ac894d0c96144c848460b8aea158c32d813111ea0efc1e083c3078a32146498959128e192c83e44518aea158c32d88f5004e0efc00b83c508a2422c32588f70256233c0908ea488a304c41e183c508a2153e45a853488a30efc2ba85630cb611441e183c120fa04c447a8027002e148423e860b08f223a4095854f112d182e1df8575004e158c2b8856b002e239c09588bd0a9f0484756447d87820f0c1e284c113721ddc4bf88df0a9e22da228c1d30aea158c32d813111ea009c00b83c107860f1432584a912b232144d78479134626e44bf812b1261074e2ba85630cb60efc1e181d32b9642020e9c5750ac6196c1e183c508fa572c850849f03a614a42ba85630cb60f141e195cb2142127c0e9847d0a5e15d42b1865b0786572c23e83c52142127c0e984a71d7206741e090951b220e9485183bf088a17dc00088f507820f0c1e284f1137226fc3a18855134e25ec2288a0f0ddd11f6013801707860f1423e84a5097a04ac75a447d8aea158c32d8027002e0f0c1e290a1094e04ac75c41d3877e0f0c1e2907f213e129485241bb84c649c20b2c72d0e1504c60dd81d301d211f447a816511ca192c2ba85630376196c01383bf002e0f1409883712365074e0b288ed0c162efc0e9460b8a52074e23e88f50f7e26241e083c5261e22cc47a847d0e861b241c7899d10aa269c0e987d1107222c44db447d8376059447b82b181d226fa0b2c1bb056226fc47a81bb056211f40b28749138d11f61e183c50d861b2caa189ae82cb23d41c781bb0562265c23e860b07820f0c1e2816512fe2f346c2892d138e26e445989af0c12200c4d1416583760ac44e3853d11ea0e3c0dd82b1132e11f430583a507820f14303883d10721e143e894e10a4226bc0b289a3261e2504467832306d6274223ec3c3078a144428a89af0f9e26fa158c17b07860f14158851108fa145c28c89850f9f4b2428381bf0e461532158c82d056222ea1bbc3c107860f144c48d85137211844598605229d0ac6416877b06ee23d43a186c902c20e3c3e7891f179a00744b988a5056214f43e988990f36031c5d8898e8f9f2ebc0ef816124b21f3c3c793792b6e25cc0c78898905b0efc1bb88f50c9615d42b181bb0cb60f14013817b002e04ac8d9481f8b822dd20ddcbe70375200e41681648f630cd40f395a28ef723d41e083c5126506ee0dd8721877e0f0c2968909088506ee4db89a710060e3c47a83c1078a14e43658855131222c441c8721103e1ec449a81bb12724c3c4ce8479263e23120ddc539100622c447a88550f3621343bd8989074a06ec4628323027227420ddc8fd11da25ec1df83c30376110444e85f7056a56ba49acbcd031e249444e825522c924ce334866b1719)) (q (ReplayFast.packedGroup 6 0x4041614623817207f40ff8f0d1de60a0c76e45798ffa4dfa229cc9912c50bd60948e5a853314644a442718cd2207a0dbc1b70aca15cc3018270836f06dc2b285730c0602e40ff890b05324c320dbc565036e07c42bb820103fe4c941d887230cba0d7c17a83710552114a1b8c5650ae6180c13889c4855302cc27e4271817207fc14f930c836f02e410085650ae607fc2bc81b70c4609c449d82a90ef224bc30185fb06ea09547de42a98c4609c42bc81b711aa1594010857303fe005430180b707165562138c2710aee08042b282db14fa1972138c579067e15942bb865d040200940ff801504e22ad4094877905e909c62bc8623067e15942bb865d04e202e41b882a9040207fc22987790ebe0804963895488a7009400a81291eaa1934479845311950dc61b88781114509c644f80b9017608040ff88c713820794138895300461de41ae89a911de057c29c851707121e520dbc20103fa0ce40db4623a2ce26f2305c1ed24e515e605c85650ae607fc4478603261915ae46c80a311250dc610081ff06e20e24449877911150e4605b84fc869f0db41c288d885eb0e1c1b68956858308040fe85a10f26230a14bc727038644ea05cc56b05820a5c4bc89b30c0e14f410081fd03fe54fc9a0828f113615e439a87270e5e02e40e581c325ae0d9449b894f05ea0ec44b142f5872208040fe81ff05761d340f48fc31f623e7c1a682f3869e0bcc17a914e8af315ac44d856b05820a5c23589788747188c42b83a28aeb0da41bf88d88ae325b41ba8942852f034c30a82968ad70b049a0872723060b04a9f81fd03fe0a3c0e18021002a487c05b85638aca15cc30181ff21c913f60ff8f0d08fb388c1358ef2858311f41608917124e0acc786447d85820de448b436f8da21c2a184c5170de50b06184891306de11f448a820105823c92184c8af06de13f423e89150aee08042b281fd03fe1684490830906220cec494866909c2158c495865d0d921d0ca4f886110b21bc4783826d1e41158e457820103fa16844908309067624a4270831102760dbc23e8915004a07fc00a91e311a604a408f8e531caa09ac8f74309840207f40dbc309060e1c940db454f8e8a17ec378436f88fa24541b783710ac624aa27ec4fd12561934494856b067e153a2b5c4fd12561934494847d122a08042b2857303fa1e4c48982c1124e180c2fd8f2c8a9f23e423e891504020cec48982c10a9e3c2227ec4fd0ac7478c46944fd915e13f4494817b08fa24541008025002a0cbc08f81291cb2395c1608e5512260ce447c854f855e249a27ec4fd1256189449144fd82f6009400a84fd115e04a423e89150402153c19d89130582047c72b454f840207f43c98913062e0b0408f8e8c8a971d142bc44fd8c9a24a227cc35d037e1a3c1af447d840207fc3bc91c51256234c1c48025002a22bc0948453823e396a011c1790045114637c87130ded113e2d5824323310f661b0835d0be650e21e2c16d0ef20d8c320872305a20ce48b943c38d321a9439f43c18aaa50fa1dfcf19093a3c5a1d2c5831e390dde74181ad1d090dae39a87270d6d06ee33885b6826312c424d908681cf12b42558497211502f628a851918a1009e0f181e11441008e10081ff0dba0d9200ec1e723da369200bc023118a008c013801d002e039c492829f07b1009e07383a50e9a0de40f38889286204944c44017874a005c7b94023804613bc48040178046005c48083a5002e008c1e083c311a22de44bd8f67089a3db200bc02309de005c073889d056a0f6200bc1bb004e005c462402783760f041e18b7912f5005e05e8023004e005c1e0812f13120494098890f089a3a3c3568910826302f401183bf07860f1475a8ea11d2212943568eb881cf0ddc1128131017a008c34183a50aea009c1df83c10bb20dac56b879705a240d481b903b20720cfc11f935301ce3f147d3883f0536013c6dc43d9802e009c09780bd00460efc1e288c51312434c09286ad1ced0dde1bb88a1004655844db437781ae469c1b58ad68263008c098833d0676243401181310676039c1e083c5261e02f41d288c9133e079c09d836b15ae01941bc94ac826304c41b5c02309de26da0ddc4ef004504c61d280bd0f2e40d42ba802705a60f041e2930f074a02f482a83c3190a26aa05ec0bd0262231401185d9077e0f042778404817b008c05e81bb09de469c56b41bb8262231205ec0bd02620c9445640bd862202f407341ab8146095471c418f8fda4dfa0c4c72f0e1504c61938311004629f407340e98cea0c3205ed59f00470dac0c480e911ea0e944c488f111122f9c4d3818f113a079405e8023065e06aa011c377003a04c40c4895101d2008c2b881bb11d90dde0c4818f113a0dac0f2888911ea21544c4874b066a42b20d5c5390355063e0c480e906d62224098895111ea0e948c088ed031e1d2caab418f831203a45f389a7026225448c088ed02c60dac4c4812103be063c4bd8539111223c41d2801d01ce24943a981f1018244ec18892ac86d7062446242b18c9e074e19490b6835704840d541898e4203a61b582b111ee03a40e981890aea158c32d8027077e005c467812b0242246448742b185620dae0e988f50c961d0c074853d031215d42b1865b074a0f041e1837707b20dac478885512722314191955d10be427484b84531199) (q (ReplayFast.packedGroup 6 0x151438388f52b0a10bc00f848f11e6236c6d7849f1ad1236e25088da91e3073c47b88f127d523de29f8541017a23dc2898b0c91ef150429f80bd160d23d60e788f311ea23dc47e88f991f2145448048f79b26128447b49018a7e15042a28c0c91fb113447e84a1092e127c6bd8dbb07e235a247bcd81279223da47ec8fd095a12dc47b93c91b4235bc1f88d5a91fb36bc8cb8d7a91f314fc2a28af291eb23d46ca93c91b3a23de25d8cb291eb12846ce48f38a221cc439488f10e164faa478c1cf0a7e2bec29f8541253d23a62ec865e91b712dc6ad48cb8d6a0d220e7c8cb1a9a236c0e7838711d1073e4658511038e073c0d193c91b29232e46d8511038e073c0d193c9267614fc4658d4f11e623c41c38c3091e714fc2a0838718a123c629f85450a2623be60c8a4d08d63152465c53f0a8615042a288cb181a508c60248cb91b6073c288933b0a7e23bc4658a3691df23a429f85410a26291c476c46b189923a629f85430a82311462884791861236e0e78511038e069439887290e1a10f421b81a3279214fc2a088db1afa355c6ca84f5093e309a46dc17b039e144499d81c703464f240d287310e521c3421e870b11da23a447888ef1abe127c46d48ef8a22071c0e781a30e621ca4385870d0a7e23a42a188ee91e34f2429f85431b4223be35484f091db144426d8cfb11b6125c2558d5a91b71ca429f8545185a236c475c46b17f523a6398872902364a8c38548e78b221982472ccb318fa347a46fc04b009a332a46dca372656279246cc4930c6e1b3438548d5872e14fc3a886d30b59234e29191f086670ccc2e083a291a342ec76e48cf8bfe180443748cd8022451a465c46b1859232601c9296918f29c45af84e3168d23162718c16918700dc1e5448181fe129c240489b9136050426948838d0e0f243f387e310961d8444148bd8b420d0a45dc4e1248922de3aa9182827b1d543d281c3027922d62c68662916743d435b88b18b16180a457ce151b1e30ba02fc05f27ed22b62e985cd0af522ae0bc86dd266e12441b048a982f24972453c09d0bea098a452cf5505c23c92451c0d10051228623589f6913f01340729483199922762c686370d56198244dc4d1259a19dc1684899a66e10d464248978e6a1c9c35c4895815603c22ccc637099216d403091ad212605dc2cc489380864c9a104d4950411172e2d581fd0b1a1a8c88a95b90be615ea2e4c5cb0aa21722037c02f00dd16b62d6954c911f44049dd488d865247f49a24017802e287a12dc01704b5222e00b8a88812b005c04a4889802e4b2a11dc0170475166600b85988dab005c36a4177802e05da442c0172289220600b927890f3005cace486f802e56c2430c0172481217e00b95d290bb005c7674857802e483242ac0171d7d183600b860c909b005ca04483d802e4cca41cc017225d20b600b91709047005c93d4821802e45a2401c01711011cce00b87328ffb005c8ac47d1802e448a3e7c01722811f2e00b91068f93005c87647bf802e43ba03dc01700f500a600b80288af7005c2bd47a19416284a3cbcefb04d638aa3cad45f013d1e4e00b807d104603d20d9c1b31e111e16290885c8f030c6c49b477b83ce52b21b8c37108891dde2858524839b07343e5475f840207f451f430987060c22098c4ad02611c860648aac8e2700d41e5418b8706062a349c73d0d251be627695aa8c471d2c31145718aee15c22a5c5770a95140e31f85028def1b44a9946f383d2568a377c4eb172119be33795988d97000469a46c1802e0a0405c91cc8d1f08ac3d0465b8622556a18fc39d063d188e19a86c08aeb077c8c945718cf22b7a2b5c31910f1158e3a393948a9719e444244fd896a53721c8d1e929cd0dc6224852908550d3e76c8f0b045a375a154cfe7093e3f7a010c0210c450a6ea2f933a836f03243d24023840a37b2010c0210046478c1bc820103fe008c8e2836d128500860108023249206dc1c842998a9a070418741b7840207fc01191c5069d0086010820103fe008c8e280b904aa253a010c20103fe008c8e28299004206dc4a14021840207fc01191c50172008400a8371016e224c2b5829d1c710a66011829924ea02e4154829b053e259a154c1ff05520dcc7d74371a4ea008a154c20103fe008c8e2834f017223bc14f81ff1f5d0a660108015016e23ac1b984fc836f08040ff8023238a02e414d85751f5d008e0db854b00460dc405c82a904aa0a6446c42a98ae207fc77941b78ae20aa405c856304aa07fc2b881b7112a3eba2b1c5650ae6180c05c81b70046250c14d81ff2619152e05c81b70046158c4a1829b0a9615c47f5852f129d158e0ff85710ac602e22a5c0230ae206dc05c81ff0a96236c46c829b24d5152e011857106e206dc05c865b128649643e4886f0a96259a32dc65b0ae23d3a32dc0b9053607fc9868571087e13f22b1c2551de5008e365820103fe0d7c391835d02da008c1b885630a2247c434788ea8ac708040ff835d02da158c05080b90cb60a6c1b8874702be0d7c361857125021bbc2fb930c8ddf49540f388a88d9708040ff835d02da15c41c8c021002a0e42347c5171349196e2b881fd0ac6196c76e857103fe3bcc05c81ff05064c3232dc20103fe0d740db81bf06be1c8c21f854d12c515c61b881b7040207fc1c0838b0ae21de446d4101869a) (ReplayFast.packedGroup 6 0x2802104c53f08060fec76e8f4d04123d124cec0751de609ac711826d1ea6262411389851ea2094421b8f47133a3d34829868d075a1d5c3d0499d87fe0fe47a18f451e92263e2c18ccd089a063c41f44698c7a15ea03ac98f08d201d42ec956280eb11a44c7848504d201d413a8e1b04ee3c144c2839f133a03640408efb13420fdc77b8c65086e3be42268b6b053e2f424d0cdd51dfe267e0a8950a933b11a4ab1898e88d311a44c749918b06113487c83cc931f2824112827504d201d470d82771e0a2614829912922ee0eac1d695d7037e07040e187250e461c9c3ab92ed087e10dc1b187a11df61e94780850d1df24f3c191898f132237540a58e531333146c953499187f614fc2018ef71dae3bfc104c4e10411263e781825104921a34344862100f2088c77f8f071b320fe49f38ef71ca611340c08af480eb263c242807525d648b458c498f80ea17ac9758275130a414c1d695d70eae180c3d0858b0b2238cc3448e3680eb01d44c4ca0908d3121458c40758f9a024c12f94390ace55a44c28277114e26244c8848500ea091c234803f131d11a613b8f710f9a0e7c4cb80c5042201842348f6b1eee11345e98b9b06462a2a4cbc0210052088c0b882c507b101d6049825f2872008401c807510aa26641ec49918f9a024ca1c825f131226140108991132e037401c816d07b201e44ccc25d150d265e4c887cd0126097ca1c856704ee34544c28021048e37a44cb89e1029639a4953803f03220f644a2825d1229265e3e6809304ee34540e081c3110e263a4c8c7cd012609dc4c29177254e263e1718e689313262453e905293131f344c285d9090a008412880ed01d601eca3e83d1082d2616798826904ee09d47788f3f25d638824c0c10b0051089e7988227046608d476e8ddd0a7e3d42376c6e70dda3fc24bfc05128591c7e2ca871e92f725ec0928127139525ee4ea811f13c925e67198e2b1c3a188423a497785ce3c824bac6d512ad0976162825d005125ce0bb850a83af07140eb80f492df1b54283496da6263f6a4adc8490fe11566872895b22f5120e2ac85dd090613cc215496b8f7e134a4b4c0ab0051259e212802892cb185c31e49618e721cac35d495f87720ef47fe495d8f2e3c524add33727d1256631e82d092af17c421549558daa14324a9cf0b05c639524a8c1710051253e0a58233272d253609f81189297058c3a2838b0a2e4b4490b91d082eb09640ba925b220525262c9801689cf12ac27349478c961464228494580ba01640ed4943822e190c9d6494180a601dc0288886927f13540a0812e927b00ec47c493b927624f476584b71d4924f624f84a11d5924ee9828ed092731b4c38549358132076a499c6752a6124c60f691d6925f076c44088f88e67162c39981b4925b19cc27686be925719fc0a381af0dea00a441e817503b5071e0e3892b02a2053472c492b9bb6053c6e541c7a732378a02fc1c700bd24a60e392969193071c46445cb838e172a2d6c1c70b590f0e0e383c2924f071cae64925838e293a272c1c709c920960e388249247071c558425b838e096a1a5c1c706951a760e3869c85ab071c16a4085838e02121e8c1c707a124860e395c4923f071c6d9408f838e023a48cc1c72b8d245e0e395b8922b071c8674913838e55d2488c1c72ba1243e0e394528c7b071c31e490d838e4c0241cc1c71071242e0e393069043071c4104909838e499a443c1c7110d24060e3919490ff071c43f47b9838e1ee23fec1c70ff923f60e391148f97071c3e548f9838e442247bc1c721f91cfe0e3873e83b7071c0ed48f586224aec9f08dd691bf29c4a898b4691b744149474813889a0134af284708edf071c0fe86fb0dfe17fc8ca857a8c7715a431d830f1b3248a236cc5550829150e2ac8557082a00241ef453f80aa090c91144958d52197a1e7c5610bb507562b48660838f075447a876f233a341c46d8cd90c7223dc40984951a02318468981c71a1a4d641e7849d0a7e150c9f99414879f34642bf8d01233a341c24e938519d61b6401b83cf27da1f8c2ae876125ba33ec341861b0b851b666808cf11a3233ac2a08587006e1b623b7cc670ede23d40ea853f0a865104683476f91ee344c47a8c610462236c0e38d0d19b2204c31c811b26b21dbc2bf8d188edf344c46f93850a7e150c659806f1c2a1dba47bc8f503aa236c355858d25ba336247acd1f19ca236c0e38d0d05d23364659810b28324d7464548f384824b62478c10b27a9125623b93c727921252472c01f04c907560ea8cdc91b7339416e8813838e34346599419289a322a39bc81313c107560ea88f084f700eca0f41d58622075408d88da83ab0c4439b81d511ca0c2c0e38d0d1966042ca058ce526ba346413d8c8a91cb0c4447288da91e3347c1728ce491cb437466c82d719c9236e66e944719651db605990528e630c5c5cf4729807604a2383c56724511506261876c892b15042a188e5092a34020ecc5d10af5073e2c6928d0ad2176a0e3c1d91966071c0e7853f27ae151608f8afa83b3073c09641c7838e128c0e7812d1965071e2a293c7039e071c6ad84b903b1071e2a293c7039e071c0ecc12d197d071e2a281cf11f24f1ca2283ff18ee36540e38c9f0862360422683f11add071e0ec853f038e02840bf80e101e2279a2a2c8f10a221cc439485430a82)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3dc42b7806f9bd23bac02580211eee2b0c0aa83d904aa3d8402083f307fa3dac5b88f89282e00a43fb810b0ee201bc734429d85063d4c1368ef302022c64005922d114e03e46ee807504823b7402585d901b2089406b8f49036e187c53c8f4307e60ff421d879708323052141c1011632002c91692eb01f209ac1348dd501ae01d44478b1904824bac76b804b044a00c403687710fd610fc37283cb1e02162424f8f07113a3bf2135c101001648b497580750482089406b80f91bba3b747798283133e08260258031040f01b43b5877121e61fac1038551106d0406005905301f201d450482250482176419c810128da082413482771bd23c1477594390126097c025856f04d63d847bb825581ca0952135c041221a07b45d6816d087619940d142558dca16249468f9684130404829916701f237747a98f4901ca187c5244101801628242ec80d900ea414c2e885d7048208948b3839501f200844ce837513ea04041348ed71baa012c07281290ea61f3c21f85ff0e16063e48b857a82530dd4301843d230a26849ba8f068203377476e8ef301ca0a0c50340f9801601d4122810104d209dc07c820903e249d41d886b108ba05744ff4101801601d412280f9041207c493a83b10d62057422e946d1ea650e4ac740f9801601d41228a0880932334973400b8092002ca36807528fa04040aa80f904d209dc7828de91f263ddc45394390126097c11b8f710ade0f64094824b163249d45b280b328d504a606b82fd053e19947b58e69005e204a07cc04902020554561800b28fa51b403a802119c23d446ee8f5301f209b477994390126097c2b383d9053e092c76e8b19131207c489b80b11e860ec402f825d07e21c94a3a4101801651f403a90531412092c19f833901b24dc407c826904ee3c146f48f771ed6229c0728f7108c24ea207cc00b1ea237747a98f491e8a039413695091de611ec4d240498412002ca36947d00920204076800307621c9c63280f904d209dc7828f771ed6229c0c78f7114ae1fe207cc003001651f4a368f531e9209b477988a7031e1e5c4288b3e8093002ca3e820922ce51b401c807500422824112823f067e0ce403c87a1009209a413b8f051f263bac7bb94390126097c886856f03da2eb4440829d0cca4da47b04049801651b47a88f531dba15fc13681f90b3e3bcc2e288a72872443441f88431e8e17742af856f23c621241dd865d0bfa1e643248f548017234413592eb025227d40aa800b03e249d41d892ed0e461d5c21b843f087a143420689a1081244dc2649391009209a47818f011e0e52f431086eb186901267a88f471e9e3d2c31084f5093e30a2005c26b25d627d400582691e06188409488d11632092c3b680b1087a02ac20480610b6a265c5bb400b91a22c641258f511bba08dc13592eb13ea188477980a10252035c03a83110eda10f420689a10812136c2c1803128ba4dc49cb86e508fa1f8417882fd001601242ab80f91e4a0404161951504aa2b42468c26b25d604a4010808101da01dc075807d000627d458c839524ea4bb4059843f087a02ac21b9229134200a447b88d104d23c0c7808ed71ca618840c0822b159123467a88ef31e8e3d14428898e8f2f3d1c2268f4488fb160c9df426b945a04a413580f286eb11f413482751c3509ae0408003130a07c493a83b125da1c8c39392290d12517c63280c325ce1e5c46883630c4208ac5968b3f16ca0dd47a48e231e8a09ac2268ef3134b229c7a349a19e8609a477a49898096167c11b80310b062622094d05300ea269409489a713520ce44d049a9a97e2dfa094c9a50252269e1258a08825304a413a82691c364b9c00c905300ea28244ce83390aba088a4d2d05322ce04a41348075134a4bac5048f031df6089411f8ed7111e0a763108983053a29224d2c27504d2386c973801f119a0ce44ce85610b220b4471b82df1c3d268e3438e36911f10f477a412980ea3d4409492eb1de6414c7a4862114120ce4447824b13434dc45bf499f887a3d0a447c225047e10dc76e8f470506260c7a183f51e8a223ca0b42618b0651ca094ce2304d63bcc2f5826125ce007c008807520a6282419c899d0ac216441688f551e4a2eb409482e11cb526762f5826125ce007c5049403067e0ce406c83950ea625642634989a952171414e94828ff3113459f468983e203d214fc2fd26e1089e025859f19d908263fc8b18831f00e402a820880eb01d40c7868913122674128922d25d63d4c6ee88a71e8e035c1138f490c3e0a7c1fb83fd1e8a3d0c0188812933b1a24242898581022c62344c18f00ea2614504868904a2175c2ec905322ee575ca01946d2872024c2b792a71cb61974173c2e71ea91a26504818f00fe1a242eb905322ee575c886940328d91a26504807900fe063c03a89851ea20924104946d20a60eb4aeb875728061e842c886891ea90826a1c80930ace265c12f418f93120824040825100ea377406b8ef304d6388c1368f53044e3d2414f83f71e8a013421b8f47089a063c1fe8f42831f00c4036818f0ed50a7e03a8ddd090a26144cf8f4c841301d4779826b1c4609b47a98989044e26144ce85d920a603643d0912922ee0eac1d695d7037e070c391843f087a10dc3d28f491e9e14347a18f47279e0c8c1048ddd01ca00c40a88f4d07ee3d142268813053e) (ReplayFast.packedGroup 6 0x543471140a780160024079808100064bd451680c7193651b413a8f490c42029c7a1842f0f2e3052053c00901e6020400182751e8a16747a486210016031c3448c9b140a0982004c0a704ea38aca36800906ea17ac00581051c4a10041f983fd1b8a389c97a80e51c56162c21786031c5231b49ff4105814e09d471581051b8a039401880a704ea002c14081291c32012c1148206825351b4004858b06ea17ac30180a704ea002c1cd802105120a2c2d587330eda037c14e8e37044a082c1208589272e3884aeb8a0d29bd041600480a704ea002c1fd84031c4e4bd405382751c5e38aca3680090b160dd42f5800b0c0604a408287e10fbe383c17a8e1905024eec90587a309821fd4a0b82351c510bd6a3680090b160dd42f58603044a21ac8f191a2820b029c13a8e1928da00242c583750bd6180c00582810eba43cca0b93bb1c52089408240df8736037a004c0a704ea38ac0048dc501ca38cc310946d001611b41e382f51c4a262470c446d9b8a38ac7198e27081210bc714844d2766117eaff847085eb002c05382751c5600246e280e51c661884a3683c71c4a0bd4225841590ee5172209c20313f2290c128820b062219b450843c784ea38ac0728e33046e188414083f11c5e10e47188979101e202c40687710f6e20cc4228071057a17241bf838109c6147a17ad1ad078e1034071c4e914910026053827501c6389c7198e2b0c4251b40058281001238942c182f51c32117c9dd879d19990026719859d1c560ffc717842f1c5211342368805101a1d743f68845105e0f6c00484c1098610542098e2d0aa613cc2e1909313450bd602a83750016029c13a8e3301c6389c97a8e2b28da0bd42c18021044a01fc666883f108a1d743f489911c520274ac2917b086600a40bc86dd266e0d84243849085eb1884a2d916716ba1884053827528da0ab4517844d1c5246f42198e0f034e38c40c089fc81c7029c13a837528da002c00182251c6638ac310828107ea389407189831c31038e1fc80031c6638ac31085eb00420a2414585b5041608fc1cd80df1c421af45da40df8b22222c1618602814f388c7a480e301be029c76e946d00160a0417a8ddd009608a410495d51e861dac1f9842f0eba3d143cb93f085eb51b406f83750016029c7a48edd258a0a041fd8f45009e168c17a93bb0f461fd423a42f5855e089471180e328da037c2c5800b014e4b141ba85eb0c0628bc3cb8105a2f610cc23d40df814e3b74428800b258a388ca368f510b3e0a047a4862101c609847a1899d28223772053c2f51bba029c3458f491c4600b406f946d06ea002c7a292f5009a0414036876b0ee21d743f687eb08ea15542a894611e8610bc7a38797102911d67a283e107be130411a8796820b3d1402683b91c4600b406f946d06ea17ac2c580210b5615ec005828b0736089415782331e62442c23a863d123224847928f4b046a07ec0828f470f2e021c23888090ec51a2e7a48e2305ea377401680df28da0dd4053800b05160a241f983f71e863d34345844b0f4a11bc2198f4e88df12ac23795bb07951a2e1fb8f4d28da0dd42f5858b004216ac2bd800b05160e6c8d687330c06177414e876d05860904a6f8f550d163cc223ac58b0d6246fa17ac0a70486000c22784031c463d24071800b25ea0dd4a3692cd046a1e5c4f882af145d08d604e958522f610cc45540a786ea002c1448e2328da17ac11a8ddd134a3d0c2c9802d01be3d4411b80211e92188421791051e8e021c4098f450b6a46b44a483d507e219dc7a6897108ea203c3b8877300e2029c0a6817b05e926966ee8f511e92160c06f86212b7a518211ace2328da002c11a8f431ea23d2431080e3085e44144cec3f51e9210bc3cb8a2e846b3d441ba946d0016388c7a485830502188407194610fd61f8c3db8761100e11c411a93ab0b920af47a28683073a000c105823f144a3cc211ac44b044a08d40018f310f2e2334ac2917b086605e436e850b12860d8242ec85d06c1265e1598bce931f510c9ff49858072090c8d5405d8126221c0cb805d107122268bb841684d7008401c80dd04d62222468c0930fb217ac1cd802100720154014817106c20b2c087857b124a083c4ef47a180421e8244ec0b10c0200a4165857a904702c421e882321d21022447c0930fb20a2c063839b004200e4076879302e224943e4810f299a463497647f981b21aacac447a194560a5430080d9105a195cac4476d90de1ff2141c2830ea60cfc54245dd8c0622fc2bd87530e2911eea2d82830ea6261c349893885871bfc48b429da8b6457c3dc95d685070eacaeb81c3145509ae08581a284ab0e6c06e945b03da2322094c5ab089e090ca2d915f0676575a080d1f9291203e604580d900eb55b42d7806f812a5622005c10101f2002c03a825503e20ec4358812928da09ac13482771e0a229ca1c809304be3dc42b7845d044a0904037426b825251b403a800b04aa04040f883b10d6203e46ee8f5304da3bcc45394390126097c7a3856f08ba089412083391dba012c6ee80d702aa3d241ec861f0cca29e472d8f43005e0fcc4098f44825301d40058255020207c41d886b124ea035c07c858b02ba09aca018225048209a46ea8ed7009604a212ac10101f2002c03a8b19044a09042ec922d05060a7413482771e0a229ca1c809304be)) (q (ReplayFast.packedGroup 6 0x4acc2eb945a81b30fdca5a8f88809f3ddc6f480e51f2651f4267840d046e227c26d80e308250106007808b014e0024005839b004237747a48f5301ca09b430f8ef30512443402e8e5b00820f4c218843b147244147a784bb095e28bc2518f551e9a1e5c2cc8f4a8083029c6ee800b073600240458f5304da3bcc144805d1cb600bc7a4861f01ca3d0cade915a801f022c053800900160a04007803f008202d406c826904ee3ddc7828de91cd23d84072804f0b56037c15982af00e23e241fb8f6b009a1b942c480f925ea15f47cb82070c6e46ba07ccf77220a3dc422689f113c62864120838b2bae28c2038c14d0fbe453403840df93d20dfc1c583731446294450b95d711e6131a027c2771eee03947c9947d046e51744f487eb06fe013a06ccddd1e923d0c72d8f5301ca161c30f894f13d23cc406c85ab048223cc89c88a481b33d246ee80e51e863d4406c823702424e5a045c0a70012002c1cd807528a210f404582890fb2040421b80b7220a10fc0b6805d034603e40f680df081210348d684c904690406004803f01f2004c04585eb00160a2403a843d014e008421b843f220a040406fc5eb00160a240048075087a0e6c010858b0b561ccca0180df053a1c2c1058753046a449c55a4235a316286a080c39b081210342da91ad01be13248c593af143609442ee8561275a2ad207cce5b1e92029c6ee80e50012002c03a843d1e86022c2f582890736008421f8f4f097203642c585ab0e66500c06f829d1eaa09042c4894f1e6103667a48ddd01ca3d443108a3881170024005807528a210f405389f52206268421b81cb0386022c05b86c1087e068c086850901f209a477c8dd51e02036477e40f99bba3d1c7a78f4b01b3039424f84f51469022e005800923d210f44d080a7007e022c1348dd501ca00fc72980b5087e3c040c084b913c9022e21b8ddd1de6396c045843f1e9d022e7a384b911861f843f387ed10524dfc1da87971e9646b426084c91e9a053427340758042022c06c85e500e9029e00480390016008407c948f014e031c03b9247005205c411d40a78012002c07c948f258a029c13b8269050201bc0808f771dd608d411282431ec209541fd8f6b241604142608f710bea45ec2158435115509567c9947d1305090e1fa84311ed63dc4082c44d020908ee0109247052a1cbc0458361059620b211ac0090016523c06e945b23c60e1c4da410180160024053826904ee03e4a47806f01ba0a0401084370bd61f6421e843f0f4205b40e181d1019e0a3412a826b0346089486b918d06c22eb411d890928061cb450d857d0b160c3c12483430d0622cc1fc8101046a4eec2d187a321e61fd441f82430b8e3dd2121d417199a3dba11acedf1dce127c77141019ed23d5c24f8f6480df00847828291011603642f2861300dd03e60538277001200e4005839b0042015408080c701da020400192f501f2024c44780291eee3dac48582071ee2113411582b3055e2cbc8b38b3c84572cfc1558bd124ea0e1c60d40f980160404053827704d200240108f0523f2131407c406f80de55b2080c055014e09dc004803900160e6c0108101221a0a241458881130a21d402e820f041608fc8bb822b28fa105c79f422b801244348bb800b004217ac21f80df034607bc094839f082e0ad451041299cb20ba47a04101814e09dc13480090072002c0108f0513ea04048d58f03041e082c11f86211de204a4a28888901b904a639a8727011603642f2956d012a1ae2053c009014e3d4c1368ef3012600e40058021025208ac06380ed00ee491c14a802902e21cbc42e422b82523b7400480a71ea609b477980931e92002c14080dd04563d4420083fb08063d0c7a28f4d0b0e08d411285d9048a4eec90591770f46537c3f484dd079108d600480dd00160e6ca2d932103da072c464422b8c3e15fc115859f0b8a260c41f8f4321e60fd49dd8f44825300240538f5304da3bcc0498f490c3e00e4005839b00420154144802902523d441fd8403089e261497a8f451e9a4b343e480ed1946242c9f48f4b0f2e301a094c009007200840538f5304da3bcc04980550052002c1448f490c3e0e6c2bf812901ae03b4040890b00063d2c97a8f45077a16741038f470f2e177c4be8471100a1d743f685430f31081e04985f522f6226421541298012029c7a9826d1de6024c02a800b1e92187c06e8875041608fc4448f30814f3d24004800b0502029c7a883fb1e8a10dc7a38797020a040476e4105a82e1fdc3f8876910124eec15682af08e104062c580090072002c01085ab0e660154227824311a246ac06384c523f2005c30180ab0ff2152a053c0a71e9218842dc828110a23b744c1899e814f008405384c50102223c08040a79e9200e48d5823f014e0eb41d591770e4e070c57040a7807246ac11f8f310416188420b404f8f6e0af2004d46d014e002400580c7139e03cc3448375010210041fd840315ee013c13a8e250b16031c2f580210c06041414a8a150e6a1c9c309882d012a1aec1a08e37061e12c416390de809f4bd40638f491e863d142c585eb0042180c37081051dba0a5450a804f0b46184c4168683012a11d43148f550fe6162425893dc820b0e6c14585ab0eda46fa053c00b001203cc0408a2d018e03d40f58689014e388c7158621020a0dfc1558ac8820b) (q (ReplayFast.packedGroup 6 0x24786473180121f34786471580123c2a384c00919a11b960048f188db700dc72a407b81da01ea364c3fd08851a3e0f289e68d1709ac1854679914e110a336c521246118c6135830e8c3f4b3445745f9a8ae25c499f45dd8db61b5c45645c98b16155a2e3c90f2271171603b92388b672cac3648b6080f703ac47b807a8b4709b4768459b8516091a2ccc5fb1295162639a87270d7515f6643890a8ae70b2c01445658c62446a2b1c86f0d6d155e27286028aab02a444245538b22500a2a8c7571259150e30085ff04d5147e2b985650c05139e4f683171399133e02f83ee8987047c40c44bd883e1e92240c9b1131a2a9a23dc757126511d6278840a88db092c9b88408882b07ac0d04413920224521ecd36f03860f621f0d51909190f66a95856712290f2e135873e877b0ef420443c786822bba1dec40d09da2e621dac74f12210eb64808220873f449c44d4375897224ea182c93b097a46ea17ac731151d0af62f386d70af50ad638a867b0af50ace2b78264855b0ab45eb42af946e137c52042ad951e137c5f040f9973e03e45f642aba58246b214ec095112d0a4691b83650dba1232141c90b231109de97a93e884eb2104222426d896612d4257909084d719f433c857a84d34df44eb426182ee143212ac74f050202e434d80850129090e2f8873e84771b4c07d42378d361a9c39f4235816200a2119c601020908ae340873e8413209c14841818bd615ea082c28101720e6c2f5828b00dd04061a180fb8d421acc39f40f986462a3a071c09701a9037e010885506c50366a1e8842814f21bc35c408b812601d61ec825e80e316cc182406f8eda180a036c74f0e11013e11088810f92076a025c1cb0386068a007c72d0e461ae2005c0f907020dfc580400980160024007804f087a10c40538281009637747a98edd1e8e3d24114861f020a3d141f98f510afe52a2025c43d050209dc6f48eeb1ee243ec025822901ca04147b583f31f26092ca3e868f13f20dfc05991551611013e007804f014e002c140806d04ee37747a18edd009608a42fc8a7880db3d846f48eeb045208240728f76809f003c053800b0502013c6ee8f431dba3d2407282290411013e004843f0016003c02785f7014e09a403785eb0fb21e840e581c3051a01b40d18071049617442c5940305064634959823480e3516c4fe898707161d4c4da406d8f42070c3ec804f291e00fc95386c10372042ca018bad0b16092ca2d404f818e1e82007c00b001e035c0538009016202cc0aa9155227e01b421e84310876441402783f300e209dc7a487970c3e3052038cf771ee23dac22689971829013e053947d00ea37747a48f511e8e3d3c11b807121e2013c01788131e8a0fc47a684af185901c67a78f4700e23d2a03ad47d04ee3e3c03a90f1009e060458440759f1e3dc47c080718a1213d4626406d8016003c053913f01ae01d404580d9009e01b46ee8f491ea63d0c30f8587129e3cc412088cb1e9a01c40a6906a80db002c053913f01ae09dc6f48f6100da3e24038814d05560abc548406d8016002413b80d7014e37a401880df1eee44fc8aa80b307ee3dac036822505560abc1158ae7089a060407140d9811601d4005800f014e44fc8aa8009015602cc05880d7004203646ee8f491ea63d0c018915b04da187c3f087e31de620444038471089603ec2038f4d00c246b401484c1021a042c7a58f2509324d3a07dc44b07ee1e5c878820681b309dc6f48f610062037c06c84071f1201848d68029098204340858f811e5a12649f1934e81b309dc1fb8f6b00da089411988cb1e7d01b602680310dca01b42a885890ed63e5c3ae86a907c21304278408b80ea003c06b80a728fa102420684cf01b2013c0458ddd1e923d0c7a88031106e08dc20a847d0fc2112c2ab8811235a130426484811e95022e03a80d9009e002400780ab004202c4053840900c200a407d84cf28fa002c89f81550166035c13b808b1eee37a47b08f93022e00c441b8237082a3e0423e87e10896129c2ab8811117246b206cc009001e02ac01080b1014e10240308029081a136c03a84cf28fa002c89f81550166035c140810b011637747a98f431ea200c441b823708fa1fac3f187e5272e15542cd87b70ec221242fe82bd0ac61722045c4cf014e002c14082771bd23d847c98837046e1fac3db80d9057a46345254075801e002c05380c7001202cc0aa8021098a01d488187d9011604b402e40f997ba0e2c57140d9a8f6089415e838106fe2c42045c7d901560e6c010858b0b561ccca01876d237e0d84106889c80bb10dc882913f02aa2b0c05580b10812103403091ad00521324276811910464344128404f955e39a2020c09300ba4a9a007c08b014e0024005839b001e010413482771eee3c146f48289221a039402e8e69009e10c421d91051ee23e3c06c83f307fa263c7b540d9805e3ddc0728f9328fa08dc51c8813095e3dac1f88f88809f029c045804104ee37a4005839b001209a47828289001e443402e8e69005e3ddc0728f61009e037c06c82af00e23e241fb8f6b009a1b9403685510ed61dc43ae87eb07be0f2c22684b901c73dc421a8f8e81bf3ddc225910525ea10d41fb8f8f08de3e2206cc5ab221a017473480e5012628bc06c8f6b089a3dc42fa917b085610d4103816d0dba2f2c0ed836103da) (ReplayFast.packedGroup 6 0x287cabb87550382151c68d87050dde04f434d834121ea15a431c87b511e60c3a50fd35b08851fa63be94810692196c78587f916951df63be87550d7a273448883408e073c54a0987e9080a23343814a19864a0cac4234a179cfa39fca0b8e6c8e07110c37e858b08861c2450a87030d2e1a8c3828556942b118497a881d04dd1c0ea408f1128923c4a37ec15d22be1bf43818a138e12243a3f4c4430fd228462c88705141f1e2c301497991420fb415c47e992f2015c041802b08862334507844b220a4b9c87b87e9079a1f843f68f1326fe3bba507c3fb0d7a015c041803b130a2a3435b8ca70eae4bb41a09433222e2814321940712fb1da478649799e2a110c9ad83fb12f225f4506c3e3141722bc78c497da5ee25f4450497987f652fc4bc9105133f196c97b497da9363c743438f2092f3015c041803b07f6110ca5f9149220a4bdc450889d1a3625f44cf8978940f0e6433a84e4940b06cc72a4a018ace131491449ff8e9e029a4fec74f0e150f2e1cc83ca93eb1d3c2b147df959a4bd20bece4f02fa3b322c3cfdb1c763f2c7e88fd91f9a161c30d87de92cf014c02a80e90572532a4a6c307129a259a439c03d00aa21cc04149f19e1e12cc2d149ed9fb63f4430d8fd893c70fec63249e1855a55bc46f49df956e137c62049d18ce601cc56e89cf1199273639687230d6d272e30d8f1e8283135c26881410f55272641e8688938f2334041805128b1191639a872f0c8a1832403c8a721c90f3e2b483ce8643127c85a431d94d22c7418e8b2e8637201c18d8b9d0642211a4e2d43715f5270e7e58e77094e3f4a4e0cf0f1e2e129c72a478192c61d7c3c08906827b1d5402b83fb15de1afc2a38a8d086604f2256cbf1095a3fdc25b901e90ab1d3c42a423d91be2f5c616823d05d653dc96f44ad896212b47fc49bfa936228480843bf877e39520d6c1ad06ee12d481549bd985a23ac51b49bb8ac2180a4dbc7a5151926d646f8f1880e31d3c02a8071233216d49a3887f0d6e4bd436986d10dfa0ffc221852522f6264446649af885e22ca4d6c8c71e3126ae45095072021196e32d923b1fb21a1c7ee49a9839625524d3c1110885269656e88af118522865ae88a11679268e3068466934320b414a40339c7e00cc73d499f8b82115a4cec0351c39265e46384570b824bda45dc74b117521ce4e7934710e6031c64d88ae93234d2402a9347018e0a4a4c7c4390a8d26362e08a3b08d62ffa4c4d0031f462624809476b8ed63f024c4cfb5011a40324c2c0132341260ea5f85b5072125f68128fc505c23a0a4bcd02f1d0e0b847e3461f87ea187a4b8c33b214d253e1a2894b8572231a020d36f008109760ff825c928300644a0476f8c021dba45dc33511750cce15b83328563137415849218e86248200bc021002d244e0f389129197091446543d985120f6244ac0c31129200e004907884ff0084401427d801209f20bac00904fd032e065817492731d4c49c48d38ea2234a4a4c07f00f224ce0108028902b080c40a492b94c201ca490c323161d0bee0b682fa92271374ad0490182e256ca0a9c153259906be33f81ae91ff179448948fb80123c72479d105297d23465d18a28833710cc4ba8776832b066c0ca88c891873ffc7d99011201202347d0489f8ff2227a45cd11b042e4aca06ac0d503b5168e0048e54876f12ac2d1426d917209b41db48b9a11a423c25d8ea691673c447898ed91e2a023477745419f4a40142a0901a8b4712c42d148ab915e3f52445d05d1e69130e0ef84c2911322241be888a914b0b7c795488f864a0cac54a47a1861655ac3e4468b8f42223a183c68b03fa0c1a3cac029107a1e521bac4a306ea422a44fcb4b16620cd4535489d87f20fb23d0c7a106620cdc5f6488f96662d7c19a8a7091170e245724889961a0dec5f74861aad62182442c32f17b521de1948327155103e65d980f885eb0bd41938313150521d608981da900f201c535431b86620c6c540486b91f60c4c47f485da33e3d3242bc7bf09a90c168dd8305239624ea15ac2b50e7d08a67858ddb04523b6a42ac86f0ac61bec39f4849928a087a057c0a9015e00a2422d4b71e31210e86c88419f9225dc73c483f804202522aac1450aa920de369940e905f245c9464829a97e1022413c6d10e7d18ee5f1863b0925208e09d924290330e64495422d800e336c1168c62902b001c48048138b4252fc98746f18e8e1bc4928930286e72edc1b98ae2901f3ebc7f28f9b1fc202347f1417782ee1422406c36302e225641af47f78dba1fda405c3990f9200a40ed8113061d20265388b33063a2c82403cb31063a2c7a267d21922864544267480591ea4c62077c85701dd14de5b38a7716722d345aa83350a6d1fe61958325065a2a4a3fbd1890a1d1dee09d877a8feb0e5c0ed47f390e237c23f5cfad1fa23e647e7808d1f991fa60048f0e8fcb295453b8a67031629ba3efd4610b3a4fea113c231044d1dce2ae91da88e321dc8ad441188e2576c208445f9f423ffc22f90088bc70024986445fa82e113422f408d8bc602342269389282d1d963b987648f6f11349d895db08e11e86a798a8e8f3b299c1948a748f2f446c543477386fe0e2c1b98bbc8ee32dfc079476b9fe20b8473c476986f20e141c38aea8ec7002478a426f80121ccc3b1826f1ddd1d8e0048e1c8e67)))) (q (q (ReplayFast.packedGroup 6 0x54c3e58b990ad2215487a45abaa2e395428e8f1a83bb17a4010867507324b142d5859103ba054ca19856921e916ae219836b194e0a540e581c3034222247864105804216d48a4810508b228140d9c1110d4e245a082c5b500420fb44348a0480e3079440b400f820a100c0048f15001e01c4188848503650f6e4bb8e548367003c0388311020a0fe40d98297a25222841968a7d25ed06ce231829708c101c678a810507fe111400780710d12473c061899680e304141ff84451e16003c0389167020a0fe400785ab114101c64c283db020a0ffc22186ad21ee320c007833b09de1d5c1fc8f0f133a0f343f0875d036601c47868a170dfb0ba479041b3a1ee3c3c1e687e10eba0e5437e8a170366449c46882cc8dfb21fc39785bd92b228121edc985119a0414a0983db07fe110c1fc84e90a4214b49ad848f21a61bf478e898d18662ff407e918687b704141ff844307f2003c278935b09820f6c2d5c46308c2070ca9643dba1ee4bdc78e8f0f0b8216f44ce83cd185a1f84327875d200e461c1ed446982160b6a07ac2df1e4d003e00481050806003ca0d8104814f434c2488a04801f04141ff85ab01ea1d3c23483111116225c00783b510fe17fc300959110d6029a234c0f50e4216ac2348105139e075c03b8c83025a042c78588b383d61a841a0830f22c6248c14d44699e161c8408283f90b56517ca3286ad1e1e267487b83cd0fc21d7478a8341140a0bf450b8f0d06f2365a07ac721139e16ac0828469062222cc2778c83025a042c0f583a701ea031c9a382b9101122ce45989078b22283a459c721020a16ac27784ed08d20c444e7887321a612441d388092b224bb48cc487394322d1a234c7210b561c541a08469020a00ec4e7875f0d42075c03b8c83025a042c12d830f018e1fde976922888d304142d584ef0e4216ac08284ed03ae1c5435986ad07f2273c1a086a108861fdc869850309220c3c234826e8fef075c35986a109ca180c2b0844300fa13b403b89cf0ebe1ab4a2f87f7003e21cc08c82fd058a503c86f880e90e7045c50247f7907a096c29a87f70f6b437c78647218b56041427783f90e421d3c3da887311171c14221487386223c5444b800f0d721184488867111424664ac847b5820a1ed43568f0a8f6b0414a098f1507f213bc2768985119a110c293848f21a628544de4721820a16ac27787210f6a296c78a8311282604141fc87f91142118c23092f503a215b440447f9938228623dac5ab020a13bc1fc94130e420c442768985112e3c5423088a11432434c8c4879d8ade26ea390c7210e291e568698b468e43261408285ab09da13bca0986ad0d660d0450383f9119a3c5430185612312434c4de86fd88c24bd4973947f116516ae09e83490e2904f63fc879d064e0cbc59b41058e62041409e8c9b0186031c4cb44c5876a0d02082c009020911a602a9429075b24441d64105820a1cc2102c0b90ebe1e044838937040a0d047cc410588d204142c9813d139e1bf41fa807316f2517c01084c529da55b421c86f7091a0a6c0969437077e2bea262c10507ea100437e813d03ae164c23484c5037601bc2f5826e898b07f4500947f10aa180a234c1050b2604f426281d70dfa1004010860303bb19bc4168854820b002478c84450dfa04f408281f10f0d04162d586fd0b9a04f4221858b0bee273c39080730b72041430285e5291607740f5956d0e0a0ab4096858929020c445ca8c2c820b04f44e786fd0b5616e42fb84530b9a162c0eb81050bfe1db2229c0b908a61e044b189b30c122e52082c6fd020a19d43ca4105820a04f42d586fd0b9a273c0eb84690f2b0d042d586fd027a162c39089cf00e6041430185eb13c21faa234c58b01d20c3c35888ff08d11dae01087fc8e430fec2d5c405088a110c37e813d28be16ac39092110e5e0dac3828d1b29c916ae09e86fd00ae041403e85ab0ed61ed42b381d708862e64491855d0c051dae22189cf13d6346c35e836b0d6e329c3ee8757068220640f5897c8b571cd40db8a8c820b1dac29f85ab0dfa174c222810504dd1dae202805503fa1bf409e89cf03ae43a4a5f85b500fa0fec33a80c7220a50cc26a825b0f2a07f40eb805500fa43a4a5f80c704b6273c1fd91050b6a50cc33a84d5133611142218d1b0d7a329c17e87690ed51e5608687288dfb002437e879513123c623cac6fd1e32187c43946fd888a110c37e813d0f2a1b94202888b239e015c03e88af03e2253c40cc81904021682445c34912951e56202805503fa04f487494bf0b6a01f48e791050f6a0d2444e856506aa00a43ca8259218d04f6004813c878f1d5c33a8970827b008409e8401007a020c02a897f12ba454ca09888b2aee1d540e2877d0b2a31b43c5866310de18e448b9499078d263e3aa898e9117454c1a482b918da197c32d89fb16c62d04235888a92bb257439849898802187c4a7495d827a0fd401e88cd130a1004041805500a225fc4ae8593007a020c02880550802233401089890c0619bc4d08997a5ce09ba4c4c03d010601541fa85eb135d25762c9802112ba4b9c4d09457115e526c4d5495d931225744cb86e4827b04f42224a258be617bc11b4a2386363c2a381c58b22a60f3c33083492902227c785413d827a10142c58703143f31b4377d40304dd04f6381915300ae0fec041803b0fd2) (ReplayFast.packedGroup 6 0x245c41f86df02222eb430e40fb930a2334000809b06761d5c1ca800f055e1ad435683ff01f6320c21581af185a00845028f1d12b20b3416891270c3653b430981790ac2066c78f42af8002026c19d941308421aac1fd84012902281409a8c2d224e226c78c88eb055d1086007800101361d5c19d9413130a008423283f5007a10bc21683d313a2120c2108563274a4c544e583bf1859120e247855888cb101402b8a8d0d6e2e4c212ce551e120b74786409b8012026c1fd8403068a4b34000840322a6282a0eed1390ea61bec487409b8002077404d814981921a2204dc09b07f2077497a8001001e052427b932e829326140ee809b07f20d14007841b09e2051c33f8148882b261401d872901060144a75846683bb00048b3809b07f20d14000800f03ba228403e84f10d12030c8e789cf0829077600781dd0002026c1a284f10d12030c8e7807d139e0fe420ac67f09b21054243811708561c1c2d04415804227220eec09b07f20ffc1a2800f130a13c497b81470cfe13640ee87ab0c6e239c22441dd9e3a1704616864f1e41026e000809b03b90d9e8a983e32a0e1b920eed1531359026e0009153068a077404d81dd0002096e8a98a0c83bb00048a98345001e0774202861f085e43820eed153068a015c0ee807d239e07c4a5f8819115e526a0eecf1925ee115c2e08f1c8137101497a803d0c3e526c02a947f18ca020a000c00906820d2400089cf0ebe01f403b809b0ba60fec33a825a8003026c1fd8341119610041a486ab0b720004188800f119a077420a92f52826520458a8b31169229ac4f986092512079c12990c51729026e004809a83bb000c466878325ea105204dc00106920d0433a8311001e019423289cf00ee01f43af809b2422107c295802903ba136c35683ff07f2319497a812d28fe0c3c08b82c521a62ca45988a6b16860d9c3bd41dd88ca273c1a4809b0a560004ab089b481370d24232956106820004007809b0d5a0ffc2768b4703ba007c2118c83091e434a0eec3ff0d5a1acc1d281af025a14a414d41af83ba545a04dc34908ca55840008341139e003c04d86a7035e007c2118f1911be2bc44f541af939e1d7cab0807d00ee003c01483a5136a121c4f5409b86820d2423289cf0ebe558403e80770002003c4e6836b084a00a404e91f9136a026c0d74425869211944e79561000226d403989eb07ea0434212446586920d04000800f119a261420a841b08ca1ab41ff84ef09da504c247879488cb0d2400784650eaa151c219873088cb003c1a483410002233420a8021073211943538483259a26d2241c45907ca0f8c48b811111be4382232c36b08ca1014233803d23ed119602b83f5010600ec212d481168d105645084ef0eaa151c29083a4800300241a480010ba60fec1a08675082a273c03b807d0ebe096e12d8c6525ea5154306853f00520b26164830e84b7003c1a48341139e1d7c03e80770b9a1aac35886750732119400f80c3084a027412d88ad09061ca417e8a0489070e64a448965061d11962e685d30cea00a41d28975084222b42458464882b000420083fb06921aac35888cb0b720d04188800f00ca261424192f519064b3420a854709ef10cc4034483801e0d241a08001119623344c286ab0d620c441d28c832a4a0fec96684010b72019420ad481047b08f478c4001801200021d2c957283a24420a4d2f50c761362000c349001e000427787550a8e10b41a4800109de0d043be87550a8e003c04889850f56445c46680210732101402b814908b20f9448b81110e6109d699d812c80030004007842f0e6104162178806806f007c1b84001801e0d241a08399000203ec01b89cf28be09d4082812d190607ac00f8dab06e1041635690f70d0600cc08240fb8bda17c407d4275869200043568341006e273c3af807d00ee19d41cc800f04ea04b4641825b0216031c18788b30fed09d6a2f8433082a07e6a8b89c483bb140486940378692000427683f90d5a1a0c1a0800f119a504c01990f7006e10cc082ca051e1e0bf408283cc836714042474037a1ee545c50282fd09223c3c78e895f079a1f847888f211caa3b6478b875d102216749f881f901fe18bc22584830f3100ce0198037006a3842000c00100fa273c202805706920d0433a800f0366320c085810d025a0c3c908889c83670d041a489cf0ebe517c202867503ba1a9c1d2844904ea0c3c0d986390d4e10141cc8029058a1bd40a4841b08b20f9420e8237107e45ac2bd42758892273c3af945f07324524a5f80c704b609d400f841f0f560fb213ac75f00520464280909307c609d44ab941d07690e963af8675073217a42c8892b074a0c3c31c81112abe16b442a81b4874b16d48d6811108b2245a0eec3490d060d0487b948103ba281417e8e1d1e1e1c4c082c7e30ec204120eed481086610544e241b3813a4392000c40500ae003c4668985010600ac01d80010e6105262028a97286614142d641059e3a272c2e1859f1db10006010840506920d041cc831108660414a4d8e1d1e1e0e941e687e710660774390844b0836116437c83e5091e0ab4864838d05d630b496f87d30366000206dc91702210006787949b21920e941e687e7106600042d58e551e363c5c552846f09ee052406d87668e43387421985e90042101433a83992b0a13cc2d585910d4e)) (q (ReplayFast.packedGroup 6 0x277c61641af9cf6127c740419b932252220a4d209218d04465c98639020b044c08787f5059d026e49688de806b4d4c2cf8f9c801f39dc7ee82e11f7d000e3a786b880031d8c0048001006a026c00191292ac204f2001c09b006a273c0eb80030002003c08891cf02090446200813d036601541ff83d315de1af48b783ad0e9e198c2b48639074e466206dc71f0a1500d6001803d07ea1004000800f01060ffc02a8051057210bc4b68f19006a44a44c488a115de119a01ac00300020fd4200803d0106015415c805100a60ffc09e896715de03a4233831d08d6139a001c003080600d203ec521277900d60048001006a01f40a48f0b14fa261406d83db2bae197a06dd1770e5101f60008035013612140008296806b002401a807d0006000404d813d03ae273ca2f8dab03d63af400783f925ea319409685ed0c2251fc44b856d057221ac20d84530336112203ec003006a026c03e80010892036c641812d003e042c29982db0f160dc206dc13d09de21cc27689cf00020f6c34c820510120c2c24889c080fb04f44e7945f03ae000400784ef09da10cc0d9807d053604b203ec1fd086621cc03e80772a2e164406d81af003e081440482170a960442102c32b064a2a3a0d9c421027906be01080c70052108c04e848f23f2522441682930c72253204dc0011e1500d6001898500020fe401a809b25ea00dc64184ed09de1a0c00781af0b0e106c24787f913822d1a0d7c98507f200dc64180210bd23c2c1ed80db033618440dd419b89160f6a06dd349245215a43b790f4806f04f438a4035a8b6000c000803509de10aa01ac001027a3f2c71d80351fb2160c1e687e710662334007941309ee39dcac2843309e63f5c25c851c80070024001800114fa0004001803701b60fec97a800f100e0f3c1fd8021109a119c0e183aa81b700dc001800f01b6066c34887df100d066e202800304b600da06dc003001e00dc202802107ca11641ca800103361d5c06d86bc8337101402b8003001e00dc22d8689010600ec1f1915300020d9c0cd8433115e407c7fb8e83097228620cdc40507c6454c455403780060004242800322a60e54000800f0042228401b94131086073c3ab8697035e22b431c8b1b1e16050618a832b150500de001915311422614000800f080a0ae415791bd08c9000e01b814100064bd458c41418336050401b89cf03ae517c6d581eb1d7a035c000800f074a06cc20e841b0892107c1fd85cd25ea114c29f8204883f112c202841f07ca1e04229c0950a69107e7e58e3b1fb63f6401a861b08e10e960a080370192273c9018ebd00020e920cdc14100fa01dc0eb89cf28be00dc6d581eb0002003c0cd800300423194202884d0e6a1c9c30883cf083e1aec43480290c722f220cdc00f0bd2050401b81d70896035c000819b0366164430183ed8b22195c01088ad0c1a21520d9c6bd0b12278a0cdc13d1faa3f2c4ce843308de3f5a01bc0090282273c0eb8001001e01dc03e819b2ac206ccac5844907da0fec2e985cd00e600dc3518697035e120c8704037801e06cc01b85f521c900de0a0819b000201f40d9958b08a604bc01b812c89071e042bd89e121ca02742a54453aac2520443943ed880a1af454687ff08a60fb421044538f56140400f8ba0836705040cd956100ee273c000800f0bee17a47858433036616e42c585cd090e114c2414487895a21ca0d9c4050d7a2a343ff81b3235a108615c80e9101106ce52d89ea8337000420a41418002066c04d842103660fec97a853f1e1604f48708141282655dc0e080e913e20c6a0a0c0010336026c21081b307f64bd48708f0b027a17342e98021001e1074224886f0af6504c4218639028255e44f041b38842066c04d89850002003c202805708b20f8c041803b036613dc8b786bd0eaa565c48887ab090d13de09e958a836711240d984f71e32237c19282ac89ef3f647ed89c318e510860cd80010842003c2f480210b16026c785813d0b9a120c04d83fb1e1604f44c288cd004225842c484670396070c41083da8843003c000819b0866026c20283e507c610842f48021074a1af4245c5910907025430143a5827a22aa0cdd45b130a2334000800f0336120ca098c6d082a1124abb87550cda14840e285ed0f160e942de4483800210ae4508f0b06560c944e98a9108d62a2a0cdc42b001e10cc0cd94130a8e1d54381419b801e2334219858b0bd200840008483082a173445688690c72066ca0981c9074e121e1df8a22890712b44398f0a885726144668001001e101402b8003010600ec2158465089231b4336878b0fd111964bc84490f56210a215c433055e10862a38755082b04f478542af804222844bc82b90b6a21a435e899e81f71d4c413409b80064bd43c1400181f600040f887870135090ea768916835f17b412140fb8002026ca9b8009130a000404d833b001e03ec22587df268e06bc35683ff07f213b420a841b091e434c09a803321ee281478782cd079a24c43f0875d15f6047c73e93f11cd906be000809b067603ec3ef9347130a003ca0981af0d560fec2e9840121ee281401982cd224e107478783cd0fc21d741578f190a82229c86242af886624e430141af8002026c19d80fb0fbe003c08294130002026c19d80fb130a00843ab8395001e101422c83e512b2107420d8a05046e) (q (ReplayFast.packedGroup 6 0x534749917302590c560a083150eae0c9218ac14114e2050418a874f064b1aec33988de862b050400485b916662d745b0837903ce4b7c2fd87d5172a216438c854f0ca62d1a0a0c1410dc908b630681b682831c5447a8715062a0cac541871506560504116839500120b041928627143204b458d8491077d0c9634b85d30eae0e542ab8ab7157600242084141845a1c5421485890eae24440a0422d8e2a23d41ee822d0e2a0c9418a832b14fe0b0415644118bf63c7a1eec58908521c540048325062a0cac53f83b5111e0e1c78642c18ba60b04a7c83dd2236159488b88b927ca183c2ee88fc88071a8c34b87fd122e22d21e8c0091fa90ede1db831726390ede59185fb164d0e96063952a86cf044c1b1431b9e9a0b947c5430b821e0b4a182c2d1224e2df2170c60d08c10ae61af836104b22542136c3b704d90a8e23c8598847b4bd4292419b8042096401487c91201065651989d509c228ea0b8d1b11cb903a62718a6c811b17ec968407389da01ca037c58b0b9a01ba041ce751cde3a5c0468e9880ef1bfc37d83ca80af18545cc405387ca0a8a028d1052359001e1b38fd880031c24010800700a20004200803900a6070407688cd010603741708009060a065402a80570d5603a421140578002014c0768051119a037445b803901060154182800700120b841fd8403038201cc20085b900ca520411e831101d20c6a029c00700a200041fd8403007255dc0b880570d461aac34b913b00a6107c00f810f07a22b742278009033601dc21b85e28337007ca2c85dd2b1901de3f589e11185014e003805100ae1a8c355913b0d2e00042008039119a020c06e8009060a06540298055061a108a02bc00102e200e40cd807700ae02ac014810f045f0024502419b800205c4003840300a2100401c88cd010603741708009060a014c48694810f6901460038001079e01440cd80ed119a0374004830503da4a341a488428337001c1e7928d0012000401c8007084e066c055805102e201dc014810f11ee28120cdc007000201441e783fb080600e44668985010603740048929032a014ca21816f0926134c5054171839603ac4644051872a0e6c1cc8b19068e0c2a003c001000e066c07687870012014209fc6751015015e07580ed07490146028819b000e558400080eb01da01dc09f8039057202ac49983d110123c2a028c19b000e000407580ed00ee04fc01c83410cea02ac010880a800f000401c808300a2015c466813f0336037445b82e128b605c41ff84110856250439e80071a7634ac6998467045d10ae00080390106014c07482e128b6233406e80a1190e0654211cf0b1e1e0c6c72a842189723c6a208c19b05c205c41a086ad000200e4041805105c2516c46680530732221c1edc3db1e190b8646680010e7603720b8c001119a03740cd8039116e020ca2d805700a601cc202843d1e3206cc3b189cb1e3904fe0cd80010072015404180ed0f0e00240cd800100720154041956101d603b49a481fd027e0ffc27683f905c24d1c4c8919925ea024c2ae85670ad200a41328283021e05c444c820701660eb4220918d0a690eb68c6940285c30b84000803900aa1082170c0010072015404180eb01da4d24356834105fa0b84502413f8336000401c80550106558407580ed269204fc20284110d7a2bbc8b78595075a1d3c211934713221e4ca01890b16fa3c644f089ed0365108e0cd80550822000401c8421810603ac07681fd07a225a2208c00100720154041819b027e0d042029561259a10f478c82ad03660de41bad0770ec504fe07580ed00aa4d2401c90e9297e0dd4181813f15de1e4a1bad4bf03fa023c0ed802902e2045443e419b80120dd40cd83ff0822454c000842101ae0fd4218843d131210aa0cdc00903fa10441ca8001084203b403b842322762374392844b268e46640cd855d0ad21974421444b800203ac0768039015600a408787a0884710441ca8001084203ac076807706ea0ffc1fa803908460d12208c009082110ae80890212046186c22f4411869210445928f0a88230d241858001084203ac076807706ea0ffc1fa8039259a02ac2a582830821108e0fe8303011e076c014811508234b3406b8431087610f420c88af202240848118fff2012405c80f861b0bbe113427a8410884300241ba842107fe454c00080390106014402a8053119a00841fa80dd03da474c218890d0e4a271c4d24421a8b60dd41ff8349000200e40418055119a037415c84312922231c4bf89be86eb108c1ba8421068a1212210c0090841108e1ba834508462334000917701b9108ea2d8421827a0dd41a28f0a882b169c27843db8dfa39521bac00906ea0f6c242841487b70dd41ed841486eb00241ba43a591ee24f401080ae86eb0084000834907b603ac07680770142459c1ba857d063a0e9220fc07706e90f6e00080390042233404180dd0f9201448b391d303da24343929499218e53141d2c8af09e23c621bac3750001066e07580ed073620e40cd4375807225a21b8c7bf09aa0fe426c410f821e21d21b3c61b1fb50c7688b83f9261d08be11788a086170e645928d2a860b00e40c8819712510b860fe8303125d0abe39c872b0d7d0a6e182893b09760dd214bc7550ca10a4e369890e84b729941898a66840b0cac54c41d78b22139437d86028367) (ReplayFast.packedGroup 6 0x12ec80f40d1a20a52fc06846df819a1b5e30687a4824711842318059024512d68688a04893b127425a906e8dab3b3485e84a921650e469e2816f072112fe25f8f630b023d7a2c1c58327151b1e1a185b3238213c2360c0cd08cd129e2538f16872f0e5c16646bf83fe12f49f446b98a3643c442b44bd8052033425e449b8936240a0ddc1bb0ed518be22b862f13b11a260e186ae8103020400046818ea247c227cc4f906c61b5c168423d87ee08f2336cc5908d63072331c1c30a9910462088a5c8a97152c1a2465d83821362328c4e30af9193632f847c8c8313c4aa783428c7f17741b045c78df61bfc2e3463b8062216a317c2eb25250b1e13582c72a3e4632315cf95276a37aa072c40d0812197c27883e30992228497b88ef0ada117c1c48ff11c0246cc0728a3688bf2bec58485c108bd052698781490829189e8d6824a8c3f22848d691a48c3b28dc5268513148d184e55389d50576211a1afc35f21a5183e29781a68beb04b454d45f19fea3fec2508ff880a3014420445d580ee0d1a2e9c7af0946531a2e5cf0d1e120b7c79045c384960cf49b845bd84861982068c46308c20344a644391a31e4f142b4895481ab251418180d484ff260c13f8569072116ce19e85aa82833fcc8098df302823e7a2d5c8bd09e10b2610582c88b53082c125421f84460cf410f419f8396070c0cf42c991820b222cec24b067a245224bc4971fe91666125834886b7509409787c902160c3a164c27f051e074416486c0839b0bfc180835b039a076a2c3c46b179d15f64eb8a9d08d62ada2b6c8ef0c9a4bda066c0cd1145159616391c48ac70ba49fc80f483131c9c0c441658e4a05922acc47109a914162828ddc8a9f12c442d40f581ea3d22247c48f222d152e27885a1091e4c3a284c509081915061f184f08a7f243c8af452ba59e199432092fe86b7076c1ad830a8a3b1f24187450f8992053a245c2cf045d11be2358bd486430c84245846e8a13457c2d484068a0b388c0708f48826318aca8840e781ce04c2237cf591ec50c867c895c31eb9039e0738321096e11ba190c0e70642423a279c72509e5140688b88ae86bf4f0c5f1835e82632f140989091093242e21afc35f06ba18fca7e44f782de142227acb0d0a262c1a279c72d0e6a0ad2247c48f17c5139e0d3917d27f1124e22184590a49123e9e190c68907120c7a7448b896e127c7c14487890e0b3ca768926890f0d8c40681cb29da0f72208c41115fd03d607a8f78890722947c8447d9e9a3e2c16f8f2888f32c244f3846b15e511c639687350e720ad2082c10505a111be250908488cb16b42bd42e99e923de41748e5e847308e47c6445f9daa422476484a51d55114e57d80a3146d0b562f9835911ca0b52227c24d0135112e36a850e86330c641948313175510d6004832c86332e7418c8bda885714645634427812e24d2211c0130ba9107e085891e879b2aa4194884686473fc47f786e71fd50c7e18f8ad314b20c8c57443c1870e0de459c43b787820edc54743c1865e0c9c5f643bf88b611021dbc32915710e8e1e683c108f90d3e0f089d6852f2d0c53584e11695053e48c848c8137026c1d1814f131e10341d1809b029e0084abb81c5069e09bc102c43f2c09053e0a7809b074620148948297076e0efc102958a877f10ecb0243b7881a053e1d1809b2c0a053c21d8730829f0e8c04d9561080e1cc41d1809b2aee07140e19605160644a438a800901420efc9ef85e30dca0edc29084350126053c46d87e5151a08a499a94690b9510462708af8880710ec20643dd821e0b421dfc7510a5a1c3436786d3195a178a1dbc5e325561cc21d1c09b225200da18dc31b1e710d3e2c585eb280621bc3a786bb03ae243c04a432da1b23c32195c0b112d108a61a794af04510c96a4287a2830b1cfc2d6868082a30614014414f82a2053c6e6431580d607943ba42ed87aa02c402242c1855652fa157c3810745096e47991ac838f0024ada417983ce4b7a06dc43108c1026e04d80db0e2a0cb41958ab881b7026c06d83d10136231a0a0c59f0f85036e5af832f14e1026e04d81c722de2bbc0a080db02f20ed41028627025a096c5358a55070a049c74d425b876a0f74102417981b6050418a81c70d7a0abc5778757122e1eec20640db80123f5404dc141038e026c06d825b0629026e3a7809a81b7050453882c1038e1af48b781410012191c5ae8b3316c217ec1bc81e725be1bc43ea85b30d8e21645ab931102f2144406d840c8583071c0a0825b8eae026a0e3c2ed0582340c2e685d30282071c10286752ad6096c35183250cae1ff404a884d076d0c96681855714e200241938b35077e2ce212dc2ed05820c6a102c20504b5071e0a083250c4e04b40e38a70864b050416082ed064a0c6a1dfc5fb20450c9668186970ba61d5c2ab85cd064a55ac20186972ad6340c2e987570aae2c6c31c88ad076f17bc3fd4325876e3e22176c3d10583050417682c1062b29c41938b3285831d5c1ca82ed02820c9446f82c114e20c5c59042ed862a191c00485b9028229c45ae83bf16660de40f392df0fae1ef42088b6111be2d1c09282ed057e446c5908d8916564b840968e768823079c1bc80090bf61bc438c8b94877f050453883bf07bb189c09681c6877f0e540a08b5d14e20c5435186970ba6155c5b085fb1bfe))))) (q (q (q (ReplayFast.packedGroup 6 0x4a4a0f82da857b500c01082bd06350b4621991050872020c976879d28661cac094866505b50af615e88af0252123c97742bd857a4bfa11ec5d1081216d4125421387ce1b02104c44307e211820e2d0e9234906661b48ada82d30624ab6414788f2146447740fb9c2e39442548e4a81cb0a5410481cb231903560048f20802f4bb43ce8016819f33e41234083819e459c0418169068a033c1ca802101ca10fc06a842309e219fc0a3860103121d4c07d870b11b21f3c1f4930e828f13c406a80e50846432c041914b087a10fc0ae840907c6132414d82e911de15b457d83891ea903560728437010605a41a280cf072a008405a80ad03da1f24278867f028e06449e9835b025e034406a89250ef2478c3ce87a30ac5051e27880b5087a10fc0d1816d11021f641f5854b223a01543f240e5810605a41a280cf072a00840a384f1025a19fc0cc80e50c0206243a980fb0e161f3c1f48415045d03960cc8147025a020c0b4834502ba03941f8842f0f2906660418169068a13c433f8147025a033c1ca84390332180429389232aca13c411782e905fa2f8c394831d11424bdc22f838528f1066621c815d01cb04b4174800101c9051e0418169068a033c1ca81ed09e2051c33f8199034e4354305942511ee4f540e2915d0a4907168d4879d0ea623620ccc67f028e14cc294879d033246a48ae87a30ec506660f6893126120b4c1174169819e45dc080c12d0251033e041834928b60cb2041c0cf22ce033c01081010b2610e421e83ff07e20ff42178169294a0e640cc80830bfe06240b2875107961f3c10985b68107500c0968769045e0ba437a90d1010506660f7860f21aa23dc9ea41698e0e04020a7c8810349040606784e900420404a52814f0a5a487c2ff8601031205943a8836f0a6207041e586d30d9a1f3c109932d05a6007c211823c829f033c2748101294a00840a7812d284a07bc29791830e4a05a401f93d306b6435c13d835882d345f4a07826e829f1e7406784e902025294010814f033210fc2119189053605a20ccc0cf09d20404a5281c508860084117849104de45ec04e82c5129201140cc41c58042033c2748101294a1e740a78521091a05c40b4c76914363c320a7c1ef0a5e460c3078bcb03461c9405a816902da22041698211061d0406080852d243e06243a8836f0a6207140a7812d0536286c42141018f3a04a409681ef0a5e040401f814988d204ba080c4e705b5033e0a480cf087210f41f893d5112613c409690db0212136498781a50e5a1cd439c81ed02021c1a067c149019e04b211ec5d10a4a0f94204823f0b6d064e1c2837906da2b62067c19323c6052411e8197015a064401f82d1032608f40a48197015a00fc2998189019e06e43ec40cfa4e20b6c3b592ef10da033c97d423d8326478c0c9853321aa06240a4823d068609bc3d38678847b14cc86d816505b6042c3b58cdf25de14ac4548259047a252412841938292064c09643598416414c78642d180420d0c1cc87c905a213c49e993270cfe1d7c2d942d18686082c9e985aa832705241ac80ad007e064c3ce802106ce0ce433280f509e24c9c3df82d107c61e8a1b3c197032200fc26d834327a64c9c3b3435983261e740a4826f06b20ce43329425175a503a1acc26f0bd622c40c9879d02920d0c1b3844322f60274453816d041613c42d9959b02160d646418bbb0eed0d9e29484f1284a46a4973831d0b510b4626c82cf8e4a474a13dc37906da0e1c5de4199a2f6027445393372b0a00a41f392f483271e740a482db021619949ce8193033209ec8658251088607e62f488b08333052416d879d0cca4e740c993f9021606643ad84f1190619fc2e48250833320d41e292eb24c5064e085812d09e204bc0c981990a521cac0a381db0e52219a0a4c1f908720fc421782cf03121c1c117814906860e543a98939124d0b3e0fc84f10b261e74ab681b528060f743838339045e0b441b382ce87bb1d6c3838343073248920fcc1f9072a04a419c83dd0fc206243a98939124e08ba3f2c1a7016a068c44083eb08111f863ce83dd03f204a419c87bb0f870e540f681a3039605b4185822e87bb13c40fc812906720f743ddc009026b08bc89390d3026a1eae4828afa87bb10fc21983950a66067c0f6879d240e0f74a4b87a391de15b43ccc009070e3fc20fcc79902520d0c0fc8437045e052486883f92a8907e600481a703f11e6600484f10f461e6478647a39e2a10fc2198533033e481c786838711dd1e661c2837915c91e561178149829213c2083c10709b11e4e1fc83f704a11e1e82c904e8f070df48244781a2f609ba3bec5eb240a495a3bdc241047e10323bac2d50e7d1dae829832c8a4717ac92b952b07ba4812089c2d1059e044c8bf436f8ea2148c1b7428d851a54aa16fc2df1e111d9e1cc82db08fa13c42d983550cfe051c3afd15d01a91cae10594f885cf20b4881412982520b9617282e71cb50b9617282e31cd504a60948f3088e31c94238472989e20f8c20a47219052374a38cc00110091c4e15e83628e0f0ff41ff8250891f123c88d47038ba2084c12644dd9e9a550473140e981d22d4c26f8a7481d3137407446fd87d2134237ac50512f5198e23084630e4e198a308c3e50c221182378c3990602139236fc643022e1b7a1bbc00b1e1906b60d68377204a) (ReplayFast.packedGroup 6 0x9140418404832b1df413740578bb210342768409067a092c2e193730556018402b823a80a3016c0ca85d90812103427686b30d5a0cf419f94a50496170c028937300c246b402b84330836143c00483210581065602d8021029216449c886ff06061dec0ca866125ba0b1e2b786370b4215640e093d0832b05249c886ff0042016c181840d080e4d6c2a383970b22198400486370ade1dec2fb8311068606541634397a7221bec37f83950672478c1cb8639115e0f06096885c872f21340c2430382924e4437f935b0b220c0c298932f0a9a198496e812d037e18dc004918d23161ed2181c14927221bec37f8591004213c433092dd0ade18cc31b839706860c0c1aa835307950e5e0a4859109e2198431b863327221bfc9ad800923c60be409683e31e2a26f423c87af070a0aa21b6c009096a092a155c24108120aac23642c79fee3fa480f9017058e127c86f43038c8213c41a1830309b10be61d8865d09e10b065eb81c586f23c320b8c3e305c10576510858717d501462368051049502de010802906da02da068c39712b1016e000815d00b61ac42e6869f0d56162c35a8683004205c437081c528b617fc2bd862901a20be46818d412746153a068c15d00b61ad4341858b0d561a7c3588171004221e40e2945b0b9a17fc2bd84070c521894370873f058212b41e089bd168e116406887f31bae18ec79043c1a02a3fcc31d8df28583057402d86b10d3e05c49ed815d00b60714a2d86ab21ee008435a869f0d6205c437085cd0b161a0ca40937b11fe15ec3148f0f07921f9c42586551e4107160ae802100b61aac34f86b102e221e431281c5025a14cc4fe41c5867607120b8c58b0aae0e541cd905319a10506272846480b7057402d86ad0002103202dc00102ba016c206840909da13bc1e08341028204b40b88b470a660f720b8d1a505824524970414182822d1c0b88491045d0f0602d953902ba0cec20684ef00b607168f187ba80b7000402d419b896e127c80e405b80b61024a2d83c08283066c8d2405b82ba103435991d502ba0cec20686b309de13b42048683038a0f94874805b0fbe2824a8b8b4680b74bb430f83ef0282016c5158a0887cb474c21f89f70a0a0e1456341c58812057419d81c487bb1d3c4fe8e7316260c821e0c3dd07823c321eed1a52292172a0aec00104b605242c8802107ba1174349815d0ba90f7612d83dd2a720d221eec4090292096c38285090b220d248b3866109e218dc1f180091e2a462c4de425ba72205220eec9bd1e29066e17e94bf00c2096c4c182c1033610dc02240858cfa02120aec39503ba057214bc8ef0c9626f2074c0e9052d0f662158b60878b0254437808484472054111439987e2118a019c0331fda167c7cd403380663fb49508fde87233fac833862120e9041e0979327020d0dc6a12932706e10e3e80c84a52055038e14480e286ef41cc83684a91d3508e611c8de4828f051c4de4299853216ca1b7c5d90d790db6440811886d304a49fc82da86cf214478641238e22048a102c4ef04090d6601089a084db12441364347866a244a179c67b0df9071e3a381c685d3072c1ec428d8bde0a32172c201130106060ff818080bb10f402e42d1871e0bca027c1fd009d0a462b085f8835700240d541878012061a136c1150521053e27a8afa8293020c0a48001029e10f4284414f81060084136859308720f5421782e522a6053c00486e50ec609bc457940305a2059488286b9035a26f2172c26d0b260524041800101360c442fb834728b6287c1b4426d81060524000850882d70d2404d414f872a07b41b34149829205ac21e859301aa020c2fb8a1f025a04a417484dd045e053c19c88af224e002444d81ad06d9053e09482e509ba0d0c0048194829305ac21e80d5034e020ca2183d50042224c097801b0216053c0f681490686445c1c841498292069a0b5c16b01aa020c2fb83590846432c136915302520ce43dd426d82520b9426e834304da286c0ca8c6d06ed0d660b580d5010617dca2180b506b2474c8f191770e4a1e7419c836f264e199449f8391915e11f21b7c5f7010603540b5835923c61e743e14359816a510c1ac8311068600241b4cf19032b22bcaa5836882d7020c0b5819522a610d419c812d0f75065606a8443010610d43bd81950a8e152439381c3052a229c1374195886a0d0c041877b02d6035422180210dca06541228405025a22bc13682e906db0f8c4de41958bd210342c582bd11620b1c3c0416b81aa110c2f4808321aa069c1b6839503da478c0d288f7116205ac0ca436d81aa436c86a8083288617dc21a83110dca22bc901800906d30da497b865113790da622b862f0c0e2fec4628a9c86cf43541a581a685a3495c49c9402857b162c0ec4213842612f20cac9490819054e90486d1257e503a09ac3910ac2463a06ac08302a610fc372800922a610e4112832d0ef60ce406a8533025a04d206ac00904de17ac87b80d511623c3c78e84b10d0e160c441859f070e3e6a0a9c43f0872020c15e834302a65244290852d025a1da426e822f0bea2f8c50d91171c7a1044051819482a70af41a1808308721dec16885ff0c02054c18ec8af0dc90b4615e834301061b943b180d5115e552c2b642bd81060c7408080830a664bb415e858b05a21daa1acc14902510c76a4881008637)) (q (ReplayFast.packedGroup 6 0x4694096805c88eb4bac07944118e020ad69758274849b02042a986ff0df60ad412685910bd607fc9b1890f0af602541e782c30c72166c3be42b58b22500c12692750dfe1bec35585910bd607fc9b185c7121e09042bd922d0c7218cc05580b10a3a0d0a126c591280607fc12680f325d61f640aa957b105909362c89403049a1bfc37d924926c617ac0ff82c30e7e0ad40c085b108e90d660638358849b07fc2c8874f0bd61bec1e28095102a0204975820504c6007c5c9824d067a1042126c24d082108ae3a884e90455061e3a281868a2726f447785130c3a23b4606435789fa1b52016c087005a03841ab8ec08a971a743dc809a8a57002474543df809a4ddc9aa435d80121c2431e8a048343072c0e181a086af1fb43ae804d089a1b641ef42838c6e0a0a0e6c7bf0531017e014805f0f7e50040e6432386460d741ab450f82ba0e0447744a5894a1e1c82d44a58a1e415c252904c8a1f4164250904a895742ac61644978956125c7fb44ab893e12ac80b450d833a1c3a284d26d29ea1ff227dc7250e5a1cd424744f58a1a46a2279c43d006513ae39e87270e6a1722273c0350921136626c84b90966407a26cce8309563a12109c0210426228204bc097051a045c3dc44d788c20a3423144cb8b26103225fc05704a112f693a8348820b18f408241878c1217ec0c344b589e61342258c591036a55b411b9390895319d400144a781661042247c73f07864a2c3e843cd879a21dc4424267905a099a1c7c6d30e19003e543800e833717c40cd838e89170924000446d84ca097c2b385ef07361ff2234c0210aaa436a232c2250e31117e35692dc839b135c26987250e5a14344124105839a0412203c25101350e561ca840688bb191c35e441583e20d46063841482cf0adc19883a882b7079c2708669066a339a034c0010135019e19a87490cd2138430480bb03ca0e4c09d853b0f624a243eb87db0fa61dfc40d81bd0f36056c98f808909f6040c1a8806700d2059a22cc5112b2d10ae2759152880f13a41f1847f0d12119a1cac3e30e4e1cd42748b8e86df0dbc04d4275a45a1042012c02503e20e541a581cb080e09d220ac00101ed104600080f2880f51340009134804b00fc01d80f2802b0054012812e880723fc45843d987b22d1a11fc23f00010bae39f8301124d01061448040852715ec1498cac856714cc0d34183887205a20a0c1cb028105fe299870e82db02cc0964057a45a02cc0968056822f17cc131405780ae176402b8117245a162c120843f087a05a40aa87dd25d61744159816d067249d43ce848a82db08bc863829b00121ed208bd22d00ae008412080ab016205fc2e88ac3030605b40f883b122621c9441e82eb080e44dc42b8117045d0bae1f984d7063905b605987330ed21c3c293816d09b9060e561815502fe02c4055802104820fdc5b88029030607c41d8913f0e4a13c426c81170116178a0c1c3430d8e0b142d5417f816207cc8b380f7227a0554175834282fb05fc0c1817c82ff3a6c724817f20e10f2e0f9922a82db136c1a1816d115d0db646a83c880af015c079416d8b2e1682048c08b02da4d5a02bc0b301220db41e5805686db0db404843cb887a10ec387436d849649d4868822e812308bc04881f106720ec489f913104960554391938305d20d8a048c22f06da1da41258ac3128643444f58091081a10f41ba81b309b90db61b686a10d660cf41178403082211b4125820d079618541de44118ed210f421d83752579100e1b6833d29490f9620180f287bb4bb4a0182b287971dd48fc43c989d20fba1cfc2fd0209026617f809903b50e5e37b92ed12a90dc60048e7886bf2eec278428389960a0a1aec6eb0dda40c21abd0290dd240aa1a7c5850afe40ba0e7c6a9039d063e2ca86a7144a063a190c5cd14c61ee2181c4a71e1d0be62d3911a85d700842f1883d01160b149ab40d98afe186c06c8cf2858f410482484a520790b060fe806100510ace0108712847308e479d41d58aba0752155c0210f9e27f204cc09906ae0acc185429988e2136211dc639022508163be940283bb1cb439181d6838b186437141bb8efe206c91094052a21029e17580a703ca28820a0c1d10232033206ac1df069d029e1758a8e80b721c46ef40338042016c0288245047e00cc05380d5028210141f489070bfe02520a0c59127224b7433086ff058d035605380090066016c028807f048a00840a4867306d61adc3aa86f906e252040ee40a78066016c028823f07f213b427480a7006613b404140a78b224e4496e86610dfe16ac319863705f100d6966839e8067016c028823f048a089406a8683067e00d400480a7040a2c0c0968c6d0ed200ca053c009014d04263848140814f3c640e282ac806b016c06a805100fe08fc12283f90d4213bc3568009006a3c5408480a7025a4c9c2998320821326f497a945525ce1804668826f2b1206ea01ac05b00a208fc06a833d067e13bc00486ad07f21a0c1228f0f0f3a12fc03f82251e2a08ec97a945512924b9c01a829927a604241ae827b1e190a661af848a806b0f243f188fb0ec200d42c1423b937a23bc329879881ab016c028823b07f20a6412d87510a8e1c1406a429980a208ec1fc831c8477016c028823f048a1014278823b0b224e4437f870525ba459c33094a50c660a6211dc05b00a2) (q (ReplayFast.packedGroup 6 0x238406082a702f21f5c3ed87d30efe206c3e088630f5a0a1c142813915aa030c270866902b604ecad6931f1b4a48843cd85810c5a4de4081802f0bc20224006413984a6030429e81390cd654749bc879b057e09640af86c306ca2b6a250c4e92651030e57d84a1044a030a250caf9040653e456292490102197c02b4447888e1744355858f07e6020c01087310bfe15ec319863709a20c72223c4bf0e61020e29687510106128438686cf0da632b48bd8446894314b43a8800f07fe151a041c52d0ea2128404181dd0bc51286386843d04dd0b4625082d129b614aa041d2490a5a1d4428485470c4a020a284c52d0e1d0116704852b008a3742250c2d10daa14ac2508ec48a0b04b41b842b58e120ad2087c709021d0a0e384828289f71c2427d405f8e12017a1a5c709069513f63848508891f1c2424744b18e1212c2201c709080512d638484b488d31c2423440578e12015a149c70905250bae38482ea81331c2404c41058e1204120c7c709031d1396384884889af1c243ba44cd8e12148a265c7090a7d12fe38485c6890f1c24243428b8e120a2a20fc709083d124e384882e82671c2409941858e120612185c70906151226384855687db1c241f641dd8e12077223fc7091449090e384824280df1c2403744758e122152209c709082508de384823685871c2416144278e121db2027c709009d104638485ac87871c241e143e78e12248a047c709011d0eee3848916875b1c2448a43a38e1223fa1cdc7090ff90e6638488fc86db1c243e5435d8e1223e21adc7090e7d076e38481da86af09440a7c8e9029d062e6148c3517b2062c57e414f892a026a05ec14f262e02f461343518d0a07121a6d1890e1253b448c43378e121dba190c82d23f10ba66fc814b1d110b5e384854a80f701ec00042c58102166a009c013058a1e82029c0530dad0ade112800123490a36384858b0d461a5c2e784e5012a155a13cd2f5114e135a12fc081289d0976021941e819f1c24067422785ae0b8c72b4167871a0e4c5b640fb808600fc22440c581462b22061cafd15fe2b142e08a5d066e1d2457181e7056e059c3eb88632b5a2be457d80c30d2a1c745ca84e915fa578c2fd8b0081872974562833715fa17043a481670fae218cad68af9056e079c26d93292bc611fc5808aed0c0e17ec5ca4097909a225a03ac709044e178c1d280c701d6032414680c3022e03ec04b80c70bc6030c06281cb00e9031606385e3074a030c174825f018a097204bc56f012e091a07dc7090abe159c2ed832101f5025e04b928d00ad0976058825c844f178c1d28567018e002407580c30386072c78a8f1f1e3a186c2bf8279044e0af48da82e8844f03ac6eb8f1d018a030c06b8ed9044e02c401782e51ca9021e1dd808727dd0bfe31b935085cf119c23c42d589924e92066c0cd08c508c6118887a85a30d5c27e84bb094642d213bd17b114e133413b42cd8a6213c2016c04d005903662ef80d8821f07240e081d1021e0bfc8bf82cc80f71c2403d41d98ade0762024c05d00910af61a891dc84cf07fc133416783ce059a099c72302650ae6040840c81c701640714291810222520fec2210ad207f42ae82e704350a2e2ce825081d303a429b4259869a0b42126c2250e4108ae2bf83a2802b00541ad42158b8609420ecc5770521054e293815283af008431f415184021b7a099c72f05a904ae01082b880ef164403b40fb8d3a026a067c42704c5027602190f080c7175c0ec400f8ea2033c9b1805d09de003c39681d70105003e296800f281e14c428d87d9265e01740c9850512f60dc2028c0fb00a214ac2518e4c80a3128425d8e12808b12846e7400fa43e0704296932f0ea2033c27781510c0214c49b1805d0bd607fc031842f00a210242d68181001e18049b1875102a2018c21784090b5a060421b809d243e07040df852d0a6204cc3bb849307ce18f40968119008a1afa031d21f038614b43a880cf09de0544300936300ba0934221839900c616f43854063819e14b402e8151049a110c1f883d5243e070c1cc81c10ea213bc298936303fe0964145812b0052018c10a9469102a1cfc115863306b90a2e067921f037e13bc300918d00ba0b2c3308082849b14c4975809313de4f7c882836d0811054629687510c02033c9b1805d09de487c1fe8033037e12fc369890f0a7e06040a886c925d6166c48441518c024d8c3a8852d07fa12fc369890f0302487c0e081bf265e0fdc27785310bd607fc453809d086e4bd43bb800f90d2190c0048307025a003a067cc6d0bd622c4067405d81020a2c93a828b0c0211d42f583a502a24d8c02e824d03fe0ad404d80f7037e091c106820f030248b43ec8093016215cc8c642b580ae0d020a8c28b01ee06fc07981ff0c02093497587d9012602c4ac483ad058a0542145c5eb11620174067c4cb2805017602e82b500c302048aa405d80120ad41cd824d0bd607fc13a809301022b0c02e8057019e1e4c128820d0b16176415e80b109e200a4244829880bb07fc15a839b082209d43ec8093087a02040aa86d30aa602c42aa828b0ab2102402e806105ca0eb22acc69d2239155615a8275049a1044ac487dc8aa71804208c4111e36153e21f82748823500c2c98511082212fe3ec953c882317ac45882b50736104412681ff010203cc25f808107b2) (ReplayFast.packedGroup 6 0x92412880550445012e00181430b221c1400680210096069c86d826f0bd6021431c90dd0216060403b826b27aa16bc019830c810b050c2f592e1284a0992025c00302861bec37f800d23c614c40258085032e06440ca8413087a0084019871504920a3407c4085810a06560018143001a008421e8543015a02d40198194837318e4212419590c215c419b4085800602149388009016f4d84212404b810a49c400181430e0a003402580850006050c2c8803f05920652025c59100422f2c0259103248e20b410680ad016a18dc31c80b6832b000c8f18195068607120cac5910df61bfc01085ff0789021600181430b221bec37f802123c64bac3ec85eb078a4b8431c81810526083c0428ed282d705ac0de4143832a14cc0a181b90126069a0dcc0ad21c9050e2f1814300124b8c00191e30a620994367928b08fe1d3c48882f51e15050e29992e30006478c938838f03721cc4049874f2516098c0a192b1038b2a1c38a41958a664b8c00191e3284a06540e2928b0bc6099413181430371071600180210e9e196434d838f08da178a0cac1950a661cc42f1819703724a120cad4250a660084298889300861c1c978896b0dca22bc3a785d9033249b43e2417f8db63c3a0b2c399092504fe938942525cd03960ca8730800704fc29980e5001a1c3c0b281490bb2000a0a1c1c329620a5209fc143027e0aca0a1c1bb02fd04fe0bf813f001a10e421e826f029227f4a128836827f003401940e5886a0394299818881cb478c1a4874f038a0d041da86d3083e05fc33a80e50382065c187826f032a085c11940e582fe18048f183490e9e07141a083b50da6107c0bf867507ce003401082ab03d20394187819503a2050c01f80ad027d07a610b81e389e60652027c289009d07161ed800d23c6516a0ddc00d09e506be2e981af0f5d066604d85d9080d063e24c8fe6815f043401f90f1004206440cb80af107a05140ed41798b221bfc2ff84110af505d60ee956d07864e420b5c0090d95057e1b8849d06ed056e3928a1c80c300240ad8a7b00c2057a0b3c12d018101860ad806114322c52030c0612aaa2e120afc32716d9056e5c2815b16da54dc030415b80c22e140058a0314f607941bc83a10fb6116453d815b159e0184277878f2c0a14844278b8282b722dc03040c3a97e0ada03ec4390065018653d807d001601845b68b89170a14c45c582a5292213a45c0946702b501f65c28acf00fa29ec0af8b8b170e01845b6800b14061bcc3eb81e9018616e45c4808318da136c27481bb1701057e5c3806116da002c50186f30faa21643e981e9054a059c5c4874907062e14061815f0e2e2dec1ca8d8517022e0c29d866902b6145c0e2925282bf002c5018b85070607a43a4852102f22e0c29c83510611030e5c3806116da002c50186f30fae218c5c4874923ea56b45bd8395170101f60308b6d06522e22030cb8714f62e140058a0317121d64894806116f60c5458a833916d2454c909918309b62e2c2b58ace80c31d645c492131b0a460c5c58b8309862b3a026c5451549002e026800b168e013400580611629002e026800d025a030c03e800b00121eac552400d81024be2005c74d010200241ce956101e6227c050800b2bc614c434088d309d20034288837f24024a043eb816310c630ac551883b183d03c603a80f6801702041ce80f30142558444f80090166003400581e302d6136c27480f1154209c455440f1a4021f543d487d710c6078c0788c370bf605d2078c74d0b8256b426d84e9103e309438e85fb066501f604080c300120e745538b8703ce0cc40638c2d03e6558403e80f118661f5c050874b1036218c92491c7031614848f884190e46136c2748c232b5a4c7c2dc8477037610c428341399362141205cc08105d901f61d081c706fe30d42988afc809b030c05c804d0332002409c807d02be09040c786ad0571063e105950482bf01f409c820f0b2a057c190882d0af6063c945415f8b2a01f409c820b041e0e740af91f9031e0d0a0afc6350ade01f409c820b073a1c9c30a946906860f1448385e2827301f4040824b0b1a1aac96e80c70fba1cbc916924702aa0d8203ec15f062204e4105807c8333030c026808100121c04096837900ae210209cc32706262a02046c37f0331022614e842680fb031c3ee82c5051d0136004804d01862e1c3a68a7b03ce02248ff8b850faa21649de807d249214445c1808d171502261bc80c2809b04e45c38225171202242df85bb00122e140618b870e9a29ec0f3833507521f5c48d891d01ae07cc9248b8b0bf60e040bc91f10a921c9c26d84e9170214ec0dd804d07e2181c6328b7a82f314442909253170501360f3833507521f5c40d877f0fa60e34270866902b604ec91095110f3619246d2804d0d8a156a044ca7b01862e2419a8b870e9a079c112800907521f5c43195ad170a0224924860717162e1c06180090bf60aba09cc139018629ec193800902bf0de47e44139818602041ce80b90482015c355928b0b1a4b741a18103958618c2061c1030186459c5c24103818607c4040913c81fb03f461940c396da1c04571812d1b2e03061c28370811302241ca8b3b2aa62dea044cb432aa62e02006d561010207cc00683cb15d90036006913d159d003657e86070a7a297457181e715fe1d2c19a838d11c6)))) (q (q (ReplayFast.packedGroup 6 0x2d7c09e80d70527484c5b340d781ae1b842fd8b5f027a1d64894800923062d2c0968a751596045c0908e88827b2cdc5af82930a6204f41a48b670cbe54bc3c14293966e2b2c1bd812d06e2276c53a428fa4be0e0c93f8574851b03c4079428789de015213ec37f014609f2142c4e900a909c604989ee84d7125c80c901f09323fe2131cc2d05762f5a12cc659078909563a788cf06b50926221844503d214d2109c12d03df000c3c541c58d321a9424441b9a34a084c78a41a789da0fba00ec13b0039068e192879e82bf11fc04a415b83de14bc0d1410ba97e48cc233403d807a3fa2066c461019a042c322403d9f921a347f64035880200f40968371006a10e40ad4035880208fc1b3803d006a0ffc1b8815b087a057a0cfc0090371057e040960502be0cfc24081c507221b9471e84af08a5057e0048fe91fd612bc5a3415b86ea1202039c4750c0500f611f8003007a01cc21e816d034d01ce01e8401006a0ffc58183f506ea056c5e5807303661b920adc40106ea00d41fa83ff02b500f62008003006a0ffc58183f5010210e41ba8001067e057c01e815ba69a056a0afc71f02b706c40d98f4c807b0dc41ed836b0e6e0a5421d819e806b0fd41ff8401007a056c0af93d3006a22bc93784dc82bf00f420083ff07ea056c010815f269a5094096896b046f22bc117c0030c99057e01e840107fe0fd40ad8021045e1654945953b096a22bc42e415b8102019402a915306860dd411f92cd02b60dc424080030cbe057c117415b825a056c00a415fa7a6139c1ed815f0c2630cc61188bb17b108ce23c81210af9088e1b88f3105b23c92110c00302590276001809c843b1654a9d4217825a000c67e420f8e0a0a349c841e3aa2e46a40cd41238c02008409181e3041e0b820f1d2f5024618e40f1420f885e00ca091d5d70bfe083432b8122841b18040d4c5ff004218342bd81a900b5048e97a90530e0a09e430086391c160834331846303a20c1c0918bb9101d083613c92f520a61bfc3828601085e10dc7058637000600cc106913b03263fac7e482a90799083631c803303820c1c1068a8711ad083601995d680b71bec02d416d82da00cc2c9940304de13cc0b6c16d04e9080e2ec84a8840317141e441fd88f20dfc0ae41e98a661c1408041c592f6365c15d8480837b10041fe809a822b0454a9a408d811a0dca0ddc1dd0dfe0eec0bc407d898a0d2202ac055037a01f42a38751022d01f60de807d00ab31b40de81bb00aa1af412d40558376015422780550376122a02acc6d0376101c02a879d038a1d5496d41c5854217a42c8956d0376151c35784890872070c9c889b7080906fe3a887050a8d06ee0dd81bd8a9e10620ddc1bb037a10e401985d900d106ee63681ba837b31b4acb81bb8f3a47840a441338b16094208bc0330872565c12d40d188d63002065c9bd09c64bda05bc0091ced016e37f835a8057332422685790fe100a632f952f025a14aa00dc0090eae08941d891d30386006c01482b700563eac28d8221261607f2015c0b707b500a600d8a7d00121aac7868f2107b64b3c16f401b8eae0ec40df802101a2006c2ee8362803708940048a7d01a2006c355875723a600a4015811680530024068813314fa1aac3ab91d30bde00a440e802b8a360f6a014ca7d01a21ad43ab83b1037e1cbc1b082250012006c78686ab03e2474c01080cb037600a44f787308053449c1128001108a3c84341805b093622b431482cb005200ac42d86e91e3d06ee2c5807d02d104ce53e86ab0eae474c7d583da822f00043ab82d7130e045a00dca7d0d3e1d5c1d881bf2b7e006400d84f92736135c0eb40d18eae0ec40df8225056e034410e821b0ace006400d826309f1034653e8225056e43a43ab83b1037e000400480cb0266088400d84f9273603440dd413394fa089415b90e90eae0ec40e18001001216bc40a9103026606ee20586ad0b950656001865e82272af453b8335167104464328203078d043e30085ff0111042602b824681930324063836c820b136473d84af1fed03b628e834081d713244b740dd8126037204cd2750132163432c80ec8133026407586390da650d41ac82d3003e49842f140ed8102037a075c195013218e438680812b82117c1f240dfa1a2166204cc099037e18e410086ff0df60174089836306020bf41758109109a49d413a80ed0221026693a8639040206ec04c86ff0df601740828487021e0c0417e86f102120d6c2d280df03b609d40758111849652ec20540df80ba072c18580f701be000204cc6390bc602641d2847f0cc1026604c811083770d64063839e832b1d3c96e410584021834064810483031074170404ba5ee0ca40ae403789b61402008c0111b81000e8f1804b000200dc04d8349000606043698195046d0606025800d23c6516c0c04195827e4b8a01bc00923c6000c02594bb006e04fc3a781810a660e3a0c0d1e30a622ee4786413f80061bec37f8705009600848f18181034e436c0ca834106920ed45038255012a4e1c09f94c927ce4cb20cac0030e0a06040d3804b0002164437d86ff0042026c24794250bca06541e28996832b012c8f180368303012c8f181bb006e012c00081bb0136000c2c886fb0dfe008432b86990d5210f4084840882871bec37f84ca810b06bc18c8fd705ee3f3c5e08fd280ef) (q (ReplayFast.packedGroup 6 0x4e443ce85f700bb31a402e40858102011c04d805b005e147c3ce92ed0c0617a412f8085004a0204204808d01d65462046c025010210fc290921906be112a042c0250102097c01786030bd2011c02d93910f3a17dcaa3805c80fb020414281f3099d017600480810886028405981e300160a0412680c301ad016e01780470102016c04d805d0b22071202ec047001a040202dc047010204cc04080250ee200bc28f879d0c0617a411680470102016c012806f0c4d016e483802f805e00843a785ff0c02011c012808113fe02240ee84110ee100be001804711ba0094042854f0d0213c4010802f00ba01f402d83f1025a0a6c1e6407d804213c402380b90f2d017603e802f0042011c2a7868109e217fc300805d223602e402d83f107d212942bd8565011a00247e440b9804a02041af80b917c501f62a78681004a020403e944f06bd01f6023854f0d0213c40178021004a020402d83f1094a002c14093711ba6093c5a3405b8bfe1804012808108120a6421e89ce805f011c2a7868109e217fc300802108e21304012808100ba016c09686610c6e18e4705819322360dc45439043208a37f482090331f7200bc25180ff03f6002c140825706a60a8c81f406f89da1af2023c07d018e01bc040804700ae00240129249227e09d421f843d081252fc22a82b7168d01f6040954700de18049248081008e015c012818904ea10f4204807d00121b4436688bf03c646945a340c7800601be040804700ae129c2a7806f00123c6a061cb49158a2d345358b450e92077c3c640b98b2610f42178439018501be28f80250102144403780b90812164c21e842f018748641cb40b980de02040238057004a017405c83d9018e44fc06140c780124f0c3b28f0c81734bb402a81f31b0a0802037c51125da020401280bd00aa07cc8f882750e4e10dc21e81b704021022023c0b90d5a01bc25880210e0a1a0404c86fb0dfe164401280810bfe097c204841102f206ec31984f101920d4c02382a681730094042c0812b0501be01280812b0612c4382868101320204356806f066e18dc1a4834509e244fc409406f896202043568021013216442ff810306890096010808500de1aac32f80b9013249d41a18085010217fc077802480df02140408057074622c4042808100ae02e41d1802100de562413a40b9897a021613a8085016602c418d408584ea10dc06388dd0042153c02e86ff00061bec5098165025a10f48cd884d0012025405c80ab079e18dc31c8e0b0ae24edc04240c78102162c063815507b9031e27588b1018e1e741b440c78bce15bc1cc92da815f05144e782910469014e02989a2815b13a4a4840a9811e17a404b88b1080a102401d8097006604a204bc42f011f118404785930305023e0108033011e025c0a4408f8ac21e740f48168811753a427f407b80120f6a027d1890922240201aca73166a2b244298b64804b09042eb8630800b022c39d8197007e01ec04580050d3e00fc0cb8035011e17349c38341002a087c02782bd0555001601a808b007e4f4c0128021032e0014338807b011e02a42da80ec81530004205407b83a20d2a002c0250116008401f8005015a4c9c4f5400580f6065c0c88035007e4f4c01280050152139415b88df08f902a6012807b01160dac0cb8191006a000406381db29260a5203dc197006a00040458025007e000c38d86ab0d364c9c1a59387068224fc00a821f0512260c2054035811600940ce8197007e4c9c1a59425025e2df405480030e361aac03d80af09e600d420283bf286500d601f93d30b2a00d417d827a815f022c0cb803f069602a4001871b0d560094993812f16fa02bc063d133081502be04581970152000c38d86ab03220a2a03dc0210322065c03d80c7051502a6a128021015201ec02b40a9804a022c01f9327025e2df40cb834b067a4f4c00281910622029c05480af137a11f406981b3055a0a9496f8ba718421f5c2ec87c1139a20041b08bc2815f02a4012808b007e4c9c0cb834b27a600140ce819101ce10f428680cd0bb22734a2580af01a608541b580da819b091401a89cd06c209ea054c03f27a603d2045c03f264e00fc9e98025000a022c1a18037045d022e0128005007e4f4c11b803f059e24fa012c025015213c40cb803f0696022c9e991830e4a1d6486b8343002a438c2f140a9833a064499d802501161ab4286803f27a600840ce88b7015210c41f883d3026a096406680091e2a02be28984828153022c0ce84410d6a00fc9e9819701520d2c9c380af07f209dc2f140af881208f422d81a68153065c045819d088222dc356850d0d6a00fc004800106463c5420488ef08b60d2a045c19d03224cec2794025842e00840ce8191032e00fc9e9808b053a02bc054807b03b6015c063802510260ad2045c191007e4f4c154808b055713cc2f142a989e613a40018217033a0024191959b11de3c52056c0ad0f7d0a9e1aa834284b304d427b40318062375a0ffc74f04b1057e0ff815e84070cf41014231806208c214ec1c10539076633b81d88027007c0094243848615ea151c3b907bd0a760e8846885070744141403b825a000c01d829d27a6241c16d429d87fe00ca149c79d25da269a09ece451c75035e5af813d05262d7c09e875901ae27ec2508b5316962d8c8c1878515960a8c5ad40d796c6) (ReplayFast.packedGroup 6 0x1824088812d15f60e74423811f004602dc50c8b47062e2e9c41a806101760e4c33a8c2102761d5c3d9816b02c2058c5e18c27002644ac2ec847b274a3214aeb85ed0e36106c30b4017803204b402c9537073a211c57d811f004602dc50c8017168d008e08f833f00462d1a02cc01913ca04b44bd80c0803354dc4488b470eae45cc19d80188047002401140538b121aec21482552371008e03580011b99002e0058afd02ce2a9c4d8800b8ec630b40018c3500462f640058a39154e22dc61980ad1846138485f402380ba008c448833f00be014a011d5370052002c51c8aa700d6002400089bd00be37bc19d8ba90fbe018402c802280bf0c448948c2c80bb01749098c2c80bb30d407e865f0f31014e0968481016d002e024805303d602cc005816f0a520692029cbd915fa0dfc09c8aa68017003400592491859002e6148afd02c62f641bf800b00122a9c0f38393131630d40c581c700ba145c05287db0fa6494c3c787ad04e64724932811d010e04dc05f816a809307c4012803381020a3200bc5d9067e1542008c7630066009421785930042012400b801100be10e41ea80770f3a06d4258816d07c20b444de80a9220a014c0a0829f25e501de02f8033004a164c0108049002e17fc042833d067e1764001866f13ea01dc09681f700121334046408b8246025a042c05f0022012418e405f80660fc426d8011004a10bc024801700be023c4de84f100120c4419e833f0afa029c0ae812506f20e843eb877f16e6055a02fc01100925102008c033004a10bc2c980210092022c008805f07e226e42be92f7137a04941ea864f010a197c27d8003020e030423c40858a5608840b6405f811600cc012842f0b260084024805f018e26f421c83d505a205b449f85ff08e1017e01284f30116445c00880330b26012432f8439000604b41a18009010900460458033004a10bc2c98021009213b45be81b113d60bcc1f181c9038207444de843907aa10f402f801106ba027c168815f2805022e0198025085e164c02480171126027419f808b096218dc00180c4811700cc04e84ed004a10e40248009085e031c04589bc813b00cc4498025085e012410e80c725ee26f4327852b024a15f2045c033035a027404540c787c6023a062c02102e21d8c2be81fd08f226f40908370811b0f6c212823b0961012601280330106045a015c05509de052200dc5eb019d005e00b805509de00cc21c932f0691005e00b87628033006c1a04017804a00cc004801707fa0fcc2018439097e025c4de80030119005e00b8025001200cc2c98021087a0f5421c826f00924b9c1028019003e508415b81b91142183431c8168802f0094019842f220a00ac21c80090b263c6c00b800303fa3c3200bd10500424bb400b89a90a2500ae01280090066164c21e842f220a228421c8069056e26f41ff83f11c3a3c6c015940301c651a4001815305ce14549fe402b8012375c47d8f131e2200ac77740c383261b4c3b440b981aa1a3a03bc6fb03fd016610d8059021501a6034807706760cfc0129153006610e4004801b1e2a22845a3808b000617fc1f6808d825a06b2045c16d096206b203bc06900ee18048a98033087a10e4001812d004a002478a80330dca22bc04281ad137a0f8c04b40859e2a000c01292dd286e131c07292c108f101de0349153004a00cc21c939102da00240d68f15137a30bc05483e31c2a1b92034c3ab00d207b4096406980d2070caeb8129006a16449c881dd002e1d5c348807680972134577404789b204147fc40358bb24e44010820f006a575c023804b010a21340048637035e0f3478540858bb24e4437f8492809717641109390808f17640129391006a575c1f983fd037e00240918f1500961c5201ac047006500a601a89f9169229cc0f28085024a022c591892101ae2d743aa802907120df456491d3166900a65ae808d166a00a4564852f011a2cd40428a731692022c5918b5d006a27e40f28125124220c406b408d810a29cc05c8b4881172d2453980850116023459a80b9864e194c09293030fae1ef4177408d96ba07d41d9803514e62d2404286530dc2197c4fc81e501ae1d0c40b8b5109c6022c5ae84e920e5022e1c3808596ca000c5648a73070a04e2014d21314e600a4909883116ca2d2428c838b02f600d44fc80c5024e06343c4882b0a422d648f5842b16a100a608f817b005100d601a8b3503e20004012828c806b2d241ce8b5d010a035c01a853116ca0d2432f8a5e806b2d7404280d7073a492401a4085969207cc3aa8a730a9a460c004921f0a422b245b28b5902c60a3a03ec1e70262446202ec08b24bd016ea558df6808f1aac1fe9391087a111a019c025006500be7f4818f1fbd00960128081005e011c128402f805e016c9c892ed008e0094040809b010a06d42c9840900ba10cc21f807d06be023429486dd01720a0420a800b0eca1a2c16340b98a2209345ae8b61162e061c595408d801a092202ec02f010a06d42c98081008e016c9c8879d004a17dc02e8025010200bc04281b50b261024023809b00b61c8c8f884f107d60d7c28f8c69088602c40bb40858102011c04d805b005e147c3ce92ed004a02142c984090a9e023405c8437016254641f58260817300940408409243201f41af850a811b153c0128081010a164c023802f00b6))) (q (ReplayFast.packedGroup 6 0x103c00d80691e2a00b4008826b185e008432d858b17ae00f457d80030f3a1d6c05484eb036a061424480370cce029c4468c30807b16e400580110bee009c67b837f0faa470c3d4860900c24b148f4911d04a6082c13e831900c60f42010cc2f00224e4400185ff006a2bec1c2803c80373c54016801b004209ac0094021802207a4219879d0096118450880c10d79006e0348011004207a4219879d220a012c37c87a5091a46240e181d10a52006c13687650e65008600880210d7a014c05480c187f60dba010c59103ba016415086370bd200841f0405f805a3c5202cc6570419011602c800300660e140938504800f001c02240218042017a025c021009500ae003802a8027001c00940538042014a05fc0210525023e003808e8153001c05440bd800e143a05dc00704e102e600381fc816f001c06e40b3800e2662058c02102f102be00389ee8083001c02040a7800e029a056c00702b902ae0038148814b001c2be409f804211c204ec0070845026e00388ee8133001c23c4097800e26f2013c007004d02560108868811700848bc408980422202041c00725ed0206003910c80ff00843df4077800e277203ac00713e501b60038a3c80c7001c1344059800e28da02bc00714a5012600389e88067001c4f34025800e2912006ca27000f003400340158cea0052003c12d000e02040248057004a07c489f9325067249d40aa806d0ee60eb2012c275000e0204024809d00ae0044019843b00c61a9c02c83750049018e00380810092027406f8033000e09d4040804900da0554561802100ae08741a1811904220caa019c00704ea0204024806d02aa2b0c05580b1013a015c01982b905821ab403180df0231018e00380810092015c04e82b90d5a01dc1af40598ed2030c3864049800e01241a48009009225f404081550012012478680070022064c02c8099231900ce0408408804b12042824007801a01d4019871500ee12141db8025000e008404086750bb2080c9fa865900fe02241cd806309fa0ef42f7843b21c901fe00380810e0501d6242871500ee0bd2019c0750ec601fc0198025025a0dc483b84808067001c04080f3016202ac2b8803323c210d203fc075000e121438a807701f217640128375082d01d6242876880671764003c0070102026c00c8434800f02040798025000e07c40194007804a020403a80f70ec601dc23280250162129c01480810012070402d800710121a2c1d3941f14e20ba40a5861b1d0d01de13a8081004a07cc078407386fe470a037d02d205e1b9c813405d9e3a3b6478f8f0f0c3621ea02cc05d0ed101462398cc8805b009401640458042098490e93de8077009401d40438bfe00d401086fb00061c140128123008a1024021807f00f21d8c02c8051050e15f423c89bd02420302028c025024601142ff80350086102403f80790ec607540284059a1e2146c4cc89730a49014601280210df6000c38286ff002215ec1218639025a0164095932f0326088a022c025005a1d8a01ac0210df61bfc01a8a13012a050a021c001081100b601680830022010c1fe81bd07e617640458050808700b4021808b07e200b4021808b07ea004404d8011005a010c978808a8087010c3938735005a020c008804507fe1f14028d2f70afa032c1e883352bae0572022c01104a22014450404380ee23c40168439087a10bc04180430f4a0024001943708f1010e03b802d0bfe10e421e842f010600842c981cb03a206848f98be300860fd41ff846109a601cc23c88af02f9010e2ff80210022010c2b482c3021e0522021c011004215ec30889bd0afa08cc05b804304a2057419888a08087070c00883ae805b00b4143825a805b241c2178593036a10e4016921d087a55b402287a50342010c9e98076808b26f447785130ca63e42016c43d087200b41f98096805b10e42c981b52ada10bc01680bd256e051a016c593085e10e421e807704ba55b40088f9107aa00b44de80c704121af44578f84805b10f421c879d0b2606d4ab6842f002200b4104815105a100b614b92f70d7a01bc1ff83f107c208cc02282391d6201440168eb6812f10bc00881bd0802025c4de88ef08f208942ec851925ee0a5c7288e0d213600b48524077802201dc04f8221120d027e00882da80ef088c11380b705ba3c8a036c07704950176061806c809b0174026409d8046015a046c10d0699021e12880d6810b17cc8c2847f07860d5c04d407781020424011824680a71d3c029406b800a04b2031c85f0735017609287c68047006402e80230d56163496e83c080bf15bc20e817080bb008435580190b1a4a3432f928b0fa218dc6368037115e0d0c26a81c122c1008e355819480331aa402e865f0b1a006401081cf07ee008c02f856f28aa4e3c1fe803500c6112407d92a7039a0b32031c6a900ba4f6c32f405f8302018a011c023039e00d42f14059a5ee11e42be811f065e02da011c023039e00d41fe8059088a024c00c95d900bb1aa42c6819f0cc1016601186a904324fa2011d38f07fa073c1fb80350882112413c82068033125492483f70d521634330928b09e215dc31b933f053207040574017802207a2009c01317ae0de40098a3704c63c32009d53700320e7442380b900b2005c096839d108e002c57d811f004602dc50c8317168e2e9c41a80610956) (q (ReplayFast.packedGroup 6 0xe40028015002e008c11f8025003e05fc010402580123c7c00685fb0dca115c37280170e6200e42f180b70002005404980091e3e00342fd833d036607641828424802f1cc42f180b70002002478f800d0bf61c548bb80170416105a00bd2c5008a3c5200ac0091e3e00342fd80050e62178c001804700821c548bb865f002a105a006c0050e62178c0498253000600240068039000202dc03c801705ca022402380910cbe00ac02081d70915005e398800d000208940048f1f002e10c41fa84011e263c5478880d911f5005e006800100120894002817f002e008c11f802180ba3c5200bc00912a63c32006c00500060034011814e801b005c001801d008e1c548bb846504a2044c0068a76802f002478f800311f6168c00b86e51bae05340258abe80370014398801f0b46178c00480030042006c2108f0e803700d431b80930036157c1328bbb008500862d1800906050016398800900f60014196401f80120ffc007c019001d007601f8730803700d431b936709da4e942818043003e099c1e140078076013c00340038012006c08d801d00a6006c001801d0a12013200ec0030012007402f85e301761cc200ec0090036046c212801d00063c2c7868f0f0022008c47d88030f9a02dc04e8dd7172631c417881a31db100761718f0c803708842d1400d801a000c62b8311001a000c3c8832717dd0036001800d249e2a5403b8009292213a455988b715820ac4555400d8006002492788b70a5e460c3a0949109d23c5400e8d85004a006c010800d17ca01c45ee402189b6079c19a81591046046c6248c250042017c1ff83fd00b5006e0018009249e22dca4884e918b22fd4625801b186d00960128065116e0024001949107fa00c432f832c804b22dc9278009000605ec297918329221d042748f15003a3614012802700162f744ca899300da30dc612803700ce0f5c97a8060804f000c01093c50cbe066a012c8b7249e00240018aab152a01dc56082b1156500860d790932a2d007601e8021004a007455f807708d62a7a012c06b001500865f9846f001900760f3833522320d1c0128c490e2e302a00dc125064e137c00e40178012003e0188465001e001c78f8f150052186c47d400f80620942003c011006600bc004880504a201640078007120e006a003c43f1e2a00b40088007225204fc3008027158a2d0c598862314d5003e01980172722003c13740178022001c8948033005e002478a880504a2012402c802d08123c8432580e9027e1d443008017001e066c010951704fe0232024c075113e3722018c0111e3e3c5402480511bae3c3c78e80310c3608c476c8055044a4524023842480ab3c74787804700223c7c30d822b0dc233f41ed4051881201260088f1f1e2a0fc402a86ad1bae014402b80e10142011c0088f1f1e221edc789842d286e197c001804880a30fc478a8dd71c3a3c74788843100c63c4c226805080af186c78e405580221cc40398f1d08763c5419680111e3e186c02a8dfb1bea011c6e684bb001501560348f15065a004478f861b00aa10ec218834f07e2002c02b807d00de400402384bb1cf901f68058047097639fa037c61b0bbe33244ad85fc80af403c31580d9200d0156034843b08623c5419680111e3e01bc30d805707e201540058653230e0144807407387fe01a2035c0d100d901a621d8f1500d206b400580631e3901a6035832c80c700b44e54059900a021a02bcdfb0dce37d202ad0070dce4002029c0111085013e00c801a808f0044023404b8c363c52023c731000b001401fc03f0102178a022c715014a0c9c19780ad0f22020a021d18f009d00f63368056806f0cd403e403583820a0a019c287000d00be1428006801f003c003402b8006084c32f82651f5e1cec13d401b8056001a009c055000f004c004800700360044196401b8b2205d2009c009000e00442fb805f03d2180400d8763008a0784051802f0016004c04b8c2f0066010c97a8279011e018421b8609035604f45e185b9127201cc5eb4033800e002402f801103d218043b1801b008a028c01780130a82025a017c0271c8638fc25c84b7093e38447238e4105fe010a013c003013a02cca8b81af05aa010a00dc0091e2a000c00d8ae500662bec300801103d2002402f800709b60264013802f0c8e010c02c83e31616074c582402f80be0044a8b819b004202cc01d84c909da0be418f8dc8804f000c20d92150fde4edc0b993a50043066ca8b93c501664a5200dc0112bad001e0048f15005a006c04b8069000e000c3ce80bd004214a40139481235200ba013c0030f3a4d62010c0030f3a4bb413584ad008e04540ee809509e9001e78a801b012e00b40108437087e027413584ad008e2bc40ee803f000d008678a801b012e0044010858b004e07a437740279e2a00b422184ad0bd200d40fc40219e2a01a404c8027017202b40168405004209ac25681dd0c6e02c405f4021802217dc28881e90136071c3ea8859128e114422e808280373c5401680110036008401b804b095a30bc32d858b007a1e7405481f9036a0f8c1f0403d8022006c010804b1e2a00b401b84ad185e196c2c585b900d2002c5eb85f7000617fc57d8027007a0dfc1f1809f23861814ad3404b8b224e4431b81a8806f006c00880368043006c0088021006f07a49c880aa8043) (ReplayFast.packedGroup 3 0x2400080110006004c00388428007000c483800180123c7c00685fb0e62178c0498001003a02bc2d180150dca002c2598f0e8003000400180050e62178c00794392ad20212007c00100123c7c00685fb000a178c3988003001e011c0208357045200a2007c731016a003c00080091e3e00342fd80050bc6024c00a86e508ae06cc0cc807f03b2008c23f808b0819005600080091e3e00342fd80050032006c005400f80020024002800f2921000600287310bc600e400080b700f2022400f801502b6005a00fc0b703de50e200bc001044a00242f18731016e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37176 : (runProg 6 (evenMask 217) (s37176,get4 s37176 0) p37176).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1.H1 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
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
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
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
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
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
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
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
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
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
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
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
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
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
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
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
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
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
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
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
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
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
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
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
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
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
  have Z2539 := (m.upC 48 1 [32, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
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
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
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
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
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
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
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
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2982 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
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
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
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
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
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
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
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
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3930 := (m.poolC true [31] [16, 32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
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
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4161 := (m.poolC true [13, 41] [16] 0 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4341 := (m.poolC true [22, 41] [16] 0 0 (by decide))
  have Z4343 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4637 := (m.poolC true [38, 55] [16] 0 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4661 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4669 := (m.poolC true [41, 61] [16] 0 0 (by decide))
  have Z4671 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4709 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4711 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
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
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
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
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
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
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [9] [30, 46] 1 0 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5975 := (m.poolC false [3, 23] [46] 0 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6047 := (m.poolC false [5, 23] [46] 0 0 (by decide))
  have Z6055 := (m.poolC false [5, 27] [46] 0 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6175 := (m.poolC false [17, 20] [46] 0 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6179 := (m.poolC false [17, 23] [46] 0 0 (by decide))
  have Z6180 := (m.poolC false [17, 23] [46] 0 1 (by decide))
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
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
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
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6331 := (m.poolC false [20, 43] [46] 0 0 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6367 := (m.poolC false [23, 34] [46] 0 0 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6383 := (m.poolC false [23, 43] [46] 0 0 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6463 := (m.poolC false [27, 36] [46] 0 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6508 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6597 := (m.poolC false [34, 57] [30] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6625 := (m.poolC false [36, 57] [30] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6669 := (m.poolC false [40, 57] [30] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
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
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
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
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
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
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [18, 24, 43] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [23, 24, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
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
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [23, 34, 40] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [23, 40, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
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
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [24, 34, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  intro h18 h22 h26 h48 h76 h82 h86 h88 h90 h94 h100 h102 h104 h106 h120
  have u18 := negOk (f:=f) (i:=18) (fun eq => h18 ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u36 := (R u100 Z1818 100)
  have u38 := (R u102 Z1924 102)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s37176 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3684,(R Z7535 u88 88),(R u1 Z3 1)⟩,⟨(R u113 (R u65 Z857 65) 113),Z4805,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u100 Z1860 100),(R Z5822 u106 106),(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨(R u102 Z2796 102),(R Z6838 u94 94),(R u102 Z2796 102),(R u102 Z2796 102)⟩⟩,⟨⟨(R u100 Z186 100),Z3882,Z7747,(R u100 Z186 100)⟩,⟨Z1129,(R (R Z4984 u76 76) u106 106),Z1129,Z1129⟩,⟨Z2107,Z6023,Z2107,Z2107⟩,⟨Z3068,(R Z7089 u88 88),Z3068,Z3068⟩⟩,⟨⟨(R u1 Z423 1),Z4212,(R u1 Z423 1),(R u1 Z423 1)⟩,⟨Z1371,(R Z5177 u106 106),Z1371,Z1371⟩,⟨Z2326,(R (R Z6212 u18 18) u82 82),Z2326,Z2326⟩,⟨Z3215,(R (R Z7198 u18 18) u82 82),Z3215,Z3215⟩⟩,⟨⟨Z690,(R Z4652 u106 106),Z690,Z690⟩,⟨(R u22 Z1515 22),(R Z5488 u106 106),(R u22 Z1515 22),(R u22 Z1515 22)⟩,⟨(R u49 Z2543 49),Z6608,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3436,(R (R Z7281 u18 18) u82 82),Z3436,Z3436⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3724,(R Z7558 u88 88),(R u65 Z29 65)⟩,⟨Z967,(R Z4855 u48 48),Z967,Z967⟩,⟨(R u102 Z1905 102),(R (R Z5839 u48 48) u106 106),(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨Z2878,(R (R Z6905 u18 18) u82 82),Z2878,Z2878⟩⟩,⟨⟨Z247,(R Z4040 u120 120),Z7807,Z247⟩,⟨Z1187,(R (R Z5036 u76 76) u106 106),Z1187,Z1187⟩,⟨Z2142,Z6083,Z2142,Z2142⟩,⟨Z3107,Z7129,Z3107,Z3107⟩⟩,⟨⟨Z472,Z4346,Z472,Z472⟩,⟨Z1402,(R Z5243 u48 48),Z1402,Z1402⟩,⟨(R u102 Z2376 102),(R Z6268 u104 104),(R u102 Z2376 102),(R u102 Z2376 102)⟩,⟨(R u63 Z3247 63),(R (R (R Z7214 u18 18) u82 82) u88 88),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z719,Z4688,Z719,Z719⟩,⟨Z1627,(R Z5605 u120 120),Z1627,Z1627⟩,⟨(R u49 Z2609 49),Z6656,(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3501,(R Z7315 u88 88),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3794,(R Z7637 u94 94),(R u65 Z68 65)⟩,⟨Z1005,(R Z4890 u48 48),Z1005,Z1005⟩,⟨(R (R u102 Z1971 102) u104 104),(R (R Z5857 u48 48) u120 120),(R (R u102 Z1971 102) u104 104),(R (R u102 Z1971 102) u104 104)⟩,⟨(R u113 Z2956 113),(R Z6953 u88 88),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u15 Z320 15),(R Z4104 u76 76),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R u26 Z1236 26),(R Z5056 u76 76),(R u26 Z1236 26),(R u26 Z1236 26)⟩,⟨Z2189,Z6151,Z2189,Z2189⟩,⟨Z3123,(R Z7156 u104 104),Z3123,Z3123⟩⟩,⟨⟨(R u79 Z551 79),Z4468,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R (R Z1441 u76 76) u90 90),Z5290,(R (R Z1441 u76 76) u90 90),(R (R Z1441 u76 76) u90 90)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6398 u88 88),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3264,(R (R Z7237 u18 18) u82 82),Z3264,Z3264⟩⟩,⟨⟨(R u79 Z743 79),(R Z4722 u120 120),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5688 u106 106),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2665,Z6696,Z2665,Z2665⟩,⟨Z3575,(R (R Z7490 u88 88) u94 94),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3859,(R Z7696 u94 94),(R u65 Z130 65)⟩,⟨(R Z1071 u86 86),(R (R Z4918 u76 76) u120 120),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨(R Z2024 u104 104),Z5956,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R (R Z3015 u90 90) u106 106),(R (R Z7047 u18 18) u82 82),(R (R Z3015 u90 90) u106 106),(R (R Z3015 u90 90) u106 106)⟩⟩,⟨⟨Z366,(R Z4161 u106 106),Z366,Z366⟩,⟨(R u26 Z1298 26),Z5140,(R u26 Z1298 26),(R u26 Z1298 26)⟩,⟨Z2252,(R (R (R Z6190 u18 18) u82 82) u94 94),Z2252,Z2252⟩,⟨Z3177,(R (R (R Z7181 u18 18) u82 82) u104 104),Z3177,Z3177⟩⟩,⟨⟨(R u15 Z621 15),Z4536,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R Z1496 u94 94),(R Z5309 u48 48),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u113 Z2527 113),Z6555,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3320,(R (R Z7255 u18 18) u82 82),Z3320,Z3320⟩⟩,⟨⟨(R u15 Z760 15),Z4757,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R Z1789 u36 36),(R Z5739 u48 48),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u49 Z2718 49),(R (R Z6756 u18 18) u82 82),(R u49 Z2718 49),(R u49 Z2718 49)⟩,⟨Z3632,(R (R Z7513 u88 88) u94 94),Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3691,(R Z7541 u88 88),(R u1 Z8 1)⟩,⟨Z941,(R Z4810 u120 120),Z941,Z941⟩,⟨(R (R u100 Z1867 100) u104 104),Z5826,(R (R u100 Z1867 100) u104 104),(R (R u100 Z1867 100) u104 104)⟩,⟨(R u63 Z2815 63),Z6870,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u1 Z211 1),Z3930,Z7756,(R u1 Z211 1)⟩,⟨Z1167,(R (R Z4995 u76 76) u106 106),Z1167,Z1167⟩,⟨Z2125,(R (R Z6035 u18 18) u82 82),Z2125,Z2125⟩,⟨Z3086,(R Z7093 u88 88),Z3086,Z3086⟩⟩,⟨⟨(R u65 Z437 65),(R Z4240 u48 48),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1389,(R (R Z5187 u48 48) u120 120),Z1389,Z1389⟩,⟨Z2343,(R (R Z6218 u18 18) u82 82),Z2343,Z2343⟩,⟨(R Z3225 u94 94),(R (R (R Z7202 u18 18) u82 82) u88 88),(R Z3225 u94 94),(R Z3225 u94 94)⟩⟩,⟨⟨Z694,(R (R Z4660 u48 48) u106 106),Z694,Z694⟩,⟨(R u26 Z1519 26),(R Z5492 u106 106),(R u26 Z1519 26),(R u26 Z1519 26)⟩,⟨(R u49 Z2549 49),Z6616,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3451,(R (R Z7285 u18 18) u82 82),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3729,(R Z7562 u88 88),(R u65 Z34 65)⟩,⟨Z976,Z4877,Z976,Z976⟩,⟨Z1917,(R (R Z5844 u106 106) u120 120),Z1917,Z1917⟩,⟨Z2912,(R (R Z6909 u18 18) u82 82),Z2912,Z2912⟩⟩,⟨⟨Z275,(R Z4050 u76 76),(R Z7822 u104 104),Z275⟩,⟨Z1192,(R (R Z5040 u76 76) u106 106),Z1192,Z1192⟩,⟨Z2146,Z6091,Z2146,Z2146⟩,⟨Z3111,Z7133,Z3111,Z3111⟩⟩,⟨⟨(R (R Z506 u76 76) u90 90),Z4362,(R (R Z506 u76 76) u90 90),(R (R Z506 u76 76) u90 90)⟩,⟨(R u26 Z1407 26),(R Z5251 u106 106),(R u26 Z1407 26),(R u26 Z1407 26)⟩,⟨(R u102 Z2383 102),Z6335,(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨(R u127 Z3251 127),(R (R Z7222 u18 18) u82 82),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R Z723 u94 94),(R Z4698 u120 120),(R Z723 u94 94),(R Z723 u94 94)⟩,⟨Z1631,(R (R Z5635 u106 106) u120 120),Z1631,Z1631⟩,⟨(R u113 Z2623 113),Z6667,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3528,(R Z7355 u104 104),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3813,(R Z7642 u94 94),(R u1 Z90 1)⟩,⟨(R (R Z1018 u82 82) u88 88),(R (R Z4898 u48 48) u120 120),(R (R Z1018 u82 82) u88 88),(R (R Z1018 u82 82) u88 88)⟩,⟨(R (R u102 Z1976 102) u104 104),(R Z5861 u120 120),(R (R u102 Z1976 102) u104 104),(R (R u102 Z1976 102) u104 104)⟩,⟨Z2966,(R Z6987 u94 94),Z2966,Z2966⟩⟩,⟨⟨(R u79 Z335 79),(R (R Z4112 u76 76) u120 120),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1277,(R Z5070 u120 120),Z1277,Z1277⟩,⟨Z2217,(R (R Z6170 u18 18) u82 82),Z2217,Z2217⟩,⟨(R u63 Z3128 63),Z7160,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z569,(R Z4486 u106 106),Z569,Z569⟩,⟨(R (R Z1446 u76 76) u90 90),(R (R Z5295 u106 106) u120 120),(R (R Z1446 u76 76) u90 90),(R (R Z1446 u76 76) u90 90)⟩,⟨(R Z2502 u104 104),(R Z6494 u94 94),(R Z2502 u104 104),(R Z2502 u104 104)⟩,⟨(R u63 Z3269 63),(R (R (R (R Z7241 u18 18) u82 82) u94 94) u104 104),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u79 Z747 79),Z4732,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R (R Z1733 u36 36) u38 38),(R (R Z5702 u48 48) u120 120),(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨(R Z2672 u36 36),Z6719,(R Z2672 u36 36),(R Z2672 u36 36)⟩,⟨Z3589,(R (R Z7501 u88 88) u94 94),Z3589,Z3589⟩⟩⟩,⟨⟨⟨Z152,Z3864,(R (R Z7716 u94 94) u104 104),Z152⟩,⟨(R u22 Z1078 22),(R Z4929 u76 76),(R u22 Z1078 22),(R u22 Z1078 22)⟩,⟨Z2029,(R Z5975 u88 88),Z2029,Z2029⟩,⟨(R u63 Z3024 63),(R (R Z7051 u18 18) u82 82),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z378,Z4172,Z378,Z378⟩,⟨(R u26 Z1307 26),Z5146,(R u26 Z1307 26),(R u26 Z1307 26)⟩,⟨(R u100 Z2273 100),(R (R Z6195 u18 18) u82 82),(R u100 Z2273 100),(R u100 Z2273 100)⟩,⟨Z3195,(R (R Z7185 u18 18) u82 82),Z3195,Z3195⟩⟩,⟨⟨(R u79 Z645 79),(R Z4544 u120 120),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u22 Z1502 22),(R Z5436 u106 106),(R u22 Z1502 22),(R u22 Z1502 22)⟩,⟨(R u113 Z2531 113),Z6568,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3328,(R (R Z7261 u18 18) u82 82),Z3328,Z3328⟩⟩,⟨⟨(R u15 Z766 15),(R Z4765 u120 120),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u100 Z1799 100),(R Z5744 u120 120),(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u113 Z2732 113),(R (R Z6762 u18 18) u82 82),(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3639,(R (R Z7517 u88 88) u94 94),Z3639,Z3639⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3697,(R (R Z7547 u88 88) u104 104),(R u65 Z20 65)⟩,⟨Z951,(R Z4835 u120 120),Z951,Z951⟩,⟨(R Z1892 u38 38),Z5830,(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u127 Z2849 127),(R Z6887 u88 88),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u65 Z225 65),Z3984,Z7765,(R u65 Z225 65)⟩,⟨(R Z1177 u88 88),(R (R Z5009 u76 76) u120 120),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R Z2133 u106 106),(R Z6059 u94 94),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨Z3093,Z7110,Z3093,Z3093⟩⟩,⟨⟨(R u65 Z447 65),Z4252,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1394,(R Z5191 u120 120),Z1394,Z1394⟩,⟨Z2348,(R (R Z6223 u18 18) u82 82),Z2348,Z2348⟩,⟨(R Z3229 u94 94),(R (R (R Z7206 u18 18) u82 82) u88 88),(R Z3229 u94 94),(R Z3229 u94 94)⟩⟩,⟨⟨Z702,(R Z4668 u106 106),Z702,Z702⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5499 u48 48),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2572 113),Z6625,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3458,(R (R Z7289 u18 18) u82 82),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3741,(R Z7566 u88 88),(R u1 Z39 1)⟩,⟨Z980,Z4882,Z980,Z980⟩,⟨(R u102 Z1957 102),(R (R Z5849 u48 48) u106 106),(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u49 Z2932 49),(R (R Z6913 u18 18) u82 82),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u102 Z286 102),(R Z4072 u76 76),(R Z7829 u104 104),(R u102 Z286 102)⟩,⟨(R u22 Z1196 22),(R (R Z5044 u76 76) u120 120),(R u22 Z1196 22),(R u22 Z1196 22)⟩,⟨Z2150,(R (R Z6103 u18 18) u82 82),Z2150,Z2150⟩,⟨Z3115,Z7141,Z3115,Z3115⟩⟩,⟨⟨(R (R Z510 u90 90) u106 106),Z4428,(R (R Z510 u90 90) u106 106),(R (R Z510 u90 90) u106 106)⟩,⟨Z1411,(R Z5261 u106 106),Z1411,Z1411⟩,⟨Z2390,(R Z6367 u88 88),Z2390,Z2390⟩,⟨(R u127 Z3255 127),(R (R (R Z7227 u18 18) u82 82) u94 94),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u15 Z730 15),(R (R Z4709 u48 48) u120 120),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R (R Z1656 u88 88) u94 94),(R (R Z5647 u48 48) u120 120),(R (R Z1656 u88 88) u94 94),(R (R Z1656 u88 88) u94 94)⟩,⟨(R u113 Z2634 113),Z6675,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3540,(R (R Z7404 u88 88) u104 104),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3829,(R Z7670 u104 104),(R u65 Z115 65)⟩,⟨(R (R Z1022 u82 82) u88 88),(R Z4902 u120 120),(R (R Z1022 u82 82) u88 88),(R (R Z1022 u82 82) u88 88)⟩,⟨Z1983,(R Z5865 u48 48),Z1983,Z1983⟩,⟨Z2982,Z7033,Z2982,Z2982⟩⟩,⟨⟨(R u79 Z344 79),Z4124,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R Z1285 u90 90),(R Z5099 u120 120),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2236,(R (R (R Z6178 u18 18) u82 82) u88 88),Z2236,Z2236⟩,⟨(R u127 Z3153 127),Z7169,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z585,(R Z4500 u48 48),Z585,Z585⟩,⟨Z1467,(R Z5300 u120 120),Z1467,Z1467⟩,⟨(R u49 Z2509 49),(R Z6527 u94 94),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3293 127),(R (R (R Z7245 u18 18) u82 82) u94 94),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u79 Z751 79),(R Z4738 u76 76),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R Z1737 u38 38),(R Z5729 u120 120),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u100 Z2683 100),Z6744,(R u100 Z2683 100),(R u100 Z2683 100)⟩,⟨Z3613,(R (R Z7505 u88 88) u104 104),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R Z166 u36 36),Z3874,(R Z7723 u94 94),(R Z166 u36 36)⟩,⟨(R u22 Z1085 22),(R (R Z4933 u48 48) u76 76),(R u22 Z1085 22),(R u22 Z1085 22)⟩,⟨(R (R Z2053 u36 36) u38 38),Z6000,(R (R Z2053 u36 36) u38 38),(R (R Z2053 u36 36) u38 38)⟩,⟨(R u127 Z3049 127),Z7058,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R Z401 u104 104),(R Z4180 u120 120),(R Z401 u104 104),(R Z401 u104 104)⟩,⟨Z1341,Z5167,Z1341,Z1341⟩,⟨(R (R Z2291 u76 76) u106 106),(R (R Z6200 u18 18) u82 82),(R (R Z2291 u76 76) u106 106),(R (R Z2291 u76 76) u106 106)⟩,⟨Z3199,(R (R Z7190 u18 18) u82 82),Z3199,Z3199⟩⟩,⟨⟨(R u79 Z656 79),(R Z4622 u106 106),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u26 Z1507 26),Z5459,(R u26 Z1507 26),(R u26 Z1507 26)⟩,⟨(R u113 Z2535 113),Z6583,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3359,(R (R Z7270 u18 18) u82 82),Z3359,Z3359⟩⟩,⟨⟨(R u79 Z792 79),Z4776,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R u100 Z1846 100),(R Z5750 u120 120),(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨(R u113 Z2743 113),(R Z6796 u88 88),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3645,(R (R Z7521 u88 88) u94 94),Z3645,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3716,(R Z7553 u88 88),(R u65 Z24 65)⟩,⟨Z962,Z4851,Z962,Z962⟩,⟨Z1897,(R Z5834 u48 48),Z1897,Z1897⟩,⟨Z2860,(R (R Z6901 u18 18) u82 82),Z2860,Z2860⟩⟩,⟨⟨(R u65 Z237 65),(R Z4024 u106 106),Z7786,(R u65 Z237 65)⟩,⟨(R u22 Z1183 22),(R Z5030 u76 76),(R u22 Z1183 22),(R u22 Z1183 22)⟩,⟨Z2138,Z6072,Z2138,Z2138⟩,⟨Z3100,(R Z7120 u94 94),Z3100,Z3100⟩⟩,⟨⟨Z455,Z4328,Z455,Z455⟩,⟨(R u26 Z1398 26),(R Z5219 u120 120),(R u26 Z1398 26),(R u26 Z1398 26)⟩,⟨Z2367,(R (R Z6228 u18 18) u82 82),Z2367,Z2367⟩,⟨(R u63 Z3238 63),(R (R (R Z7210 u18 18) u82 82) u88 88),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z710,Z4676,Z710,Z710⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5507 u120 120),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2594,(R Z6640 u104 104),Z2594,Z2594⟩,⟨Z3465,(R Z7308 u88 88),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3765,Z7600,(R u65 Z62 65)⟩,⟨Z990,(R (R Z4886 u106 106) u120 120),Z990,Z990⟩,⟨(R u102 Z1967 102),(R Z5853 u48 48),(R u102 Z1967 102),(R u102 Z1967 102)⟩,⟨(R u113 Z2947 113),(R Z6932 u88 88),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨Z300,(R (R Z4094 u76 76) u106 106),Z7839,Z300⟩,⟨Z1201,(R (R Z5052 u48 48) u76 76),Z1201,Z1201⟩,⟨Z2154,Z6135,Z2154,Z2154⟩,⟨Z3119,Z7151,Z3119,Z3119⟩⟩,⟨⟨(R u15 Z518 15),(R Z4456 u48 48),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1425,Z5267,Z1425,Z1425⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6387 u88 88),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3259 127),(R (R Z7233 u18 18) u82 82),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u15 Z737 15),(R Z4714 u48 48),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5659 u48 48),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2647,Z6684,Z2647,Z2647⟩,⟨Z3553,(R Z7423 u94 94),Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3847,Z7677,(R u65 Z126 65)⟩,⟨Z1063,(R Z4910 u76 76),Z1063,Z1063⟩,⟨Z2015,(R Z5872 u120 120),Z2015,Z2015⟩,⟨Z3002,(R (R Z7041 u18 18) u82 82),Z3002,Z3002⟩⟩,⟨⟨Z356,Z4142,Z356,Z356⟩,⟨(R u26 Z1291 26),Z5127,(R u26 Z1291 26),(R u26 Z1291 26)⟩,⟨Z2241,(R (R Z6184 u18 18) u82 82),Z2241,Z2241⟩,⟨(R u127 Z3164 127),(R (R (R Z7174 u18 18) u82 82) u88 88),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z589,Z4512,Z589,Z589⟩,⟨Z1491,(R Z5304 u120 120),Z1491,Z1491⟩,⟨(R u49 Z2518 49),Z6547,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u127 Z3300 127),(R (R Z7251 u18 18) u82 82),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨(R u79 Z755 79),(R (R Z4748 u76 76) u120 120),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1782,(R (R Z5735 u106 106) u120 120),Z1782,Z1782⟩,⟨(R u100 Z2693 100),(R (R Z6751 u18 18) u82 82),(R u100 Z2693 100),(R u100 Z2693 100)⟩,⟨Z3617,(R Z7509 u88 88),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u100 Z177 100),Z3878,(R Z7731 u94 94),(R u100 Z177 100)⟩,⟨(R u22 Z1092 22),(R Z4955 u76 76),(R u22 Z1092 22),(R u22 Z1092 22)⟩,⟨Z2084,Z6011,Z2084,Z2084⟩,⟨(R u127 Z3057 127),(R (R Z7084 u88 88) u94 94),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R (R Z405 u88 88) u104 104),Z4194,(R (R Z405 u88 88) u104 104),(R (R Z405 u88 88) u104 104)⟩,⟨Z1364,(R Z5172 u106 106),Z1364,Z1364⟩,⟨Z2312,(R (R (R Z6206 u18 18) u82 82) u104 104),Z2312,Z2312⟩,⟨Z3203,(R (R Z7194 u18 18) u82 82),Z3203,Z3203⟩⟩,⟨⟨(R u79 Z660 79),(R Z4634 u48 48),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u26 (R u22 Z1511 22) 26),Z5463,(R u26 (R u22 Z1511 22) 26),(R u26 (R u22 Z1511 22) 26)⟩,⟨(R u113 Z2539 113),Z6597,(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨Z3399,(R (R (R Z7277 u18 18) u82 82) u104 104),Z3399,Z3399⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z4781 u120 120),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u100 Z1853 100),(R Z5818 u106 106),(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨(R u22 Z2762 22),(R Z6804 u88 88),(R u22 Z2762 22),(R u22 Z2762 22)⟩,⟨Z3661,(R Z7527 u88 88),Z3661,Z3661⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3686,(R Z7536 u88 88),(R u1 Z4 1)⟩,⟨Z917,(R Z4806 u106 106),Z917,Z917⟩,⟨(R u100 Z1864 100),Z5823,(R u100 Z1864 100),(R u100 Z1864 100)⟩,⟨(R (R Z2801 u86 86) u120 120),(R Z6841 u104 104),(R (R Z2801 u86 86) u120 120),(R (R Z2801 u86 86) u120 120)⟩⟩,⟨⟨(R Z188 u76 76),Z3884,(R Z7753 u104 104),(R Z188 u76 76)⟩,⟨Z1130,(R (R Z4987 u48 48) u76 76),Z1130,Z1130⟩,⟨Z2108,Z6024,Z2108,Z2108⟩,⟨Z3071,(R Z7090 u88 88),Z3071,Z3071⟩⟩,⟨⟨(R u1 Z424 1),(R Z4228 u106 106),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1375,Z5178,Z1375,Z1375⟩,⟨Z2327,(R (R Z6214 u18 18) u82 82),Z2327,Z2327⟩,⟨Z3217,(R (R Z7199 u18 18) u82 82),Z3217,Z3217⟩⟩,⟨⟨Z691,(R Z4654 u106 106),Z691,Z691⟩,⟨Z1516,(R Z5489 u106 106),Z1516,Z1516⟩,⟨(R u49 Z2544 49),Z6611,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3437,(R (R Z7282 u18 18) u82 82),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3725,(R Z7559 u88 88),(R u65 Z30 65)⟩,⟨Z969,(R Z4856 u120 120),Z969,Z969⟩,⟨(R u102 Z1906 102),(R (R Z5840 u106 106) u120 120),(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨Z2881,(R (R (R Z6906 u18 18) u82 82) u94 94),Z2881,Z2881⟩⟩,⟨⟨(R u22 Z261 22),Z4042,Z7811,(R u22 Z261 22)⟩,⟨Z1189,(R (R Z5037 u76 76) u106 106),Z1189,Z1189⟩,⟨Z2143,Z6084,Z2143,Z2143⟩,⟨Z3108,(R Z7130 u104 104),Z3108,Z3108⟩⟩,⟨⟨(R u26 Z473 26),(R Z4354 u48 48),(R u26 Z473 26),(R u26 Z473 26)⟩,⟨Z1404,(R Z5244 u120 120),Z1404,Z1404⟩,⟨Z2377,Z6283,Z2377,Z2377⟩,⟨(R u127 Z3248 127),(R (R Z7215 u18 18) u82 82),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R Z720 u94 94),Z4692,(R Z720 u94 94),(R Z720 u94 94)⟩,⟨Z1628,Z5606,Z1628,Z1628⟩,⟨(R u49 Z2610 49),Z6659,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3505,(R Z7317 u88 88),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3795,(R Z7639 u94 94),(R u65 Z70 65)⟩,⟨Z1006,(R Z4891 u120 120),Z1006,Z1006⟩,⟨(R (R u102 Z1972 102) u104 104),(R Z5858 u48 48),(R (R u102 Z1972 102) u104 104),(R (R u102 Z1972 102) u104 104)⟩,⟨(R u113 Z2958 113),(R Z6955 u88 88),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u79 Z328 79),(R (R Z4106 u48 48) u76 76),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1261,Z5062,Z1261,Z1261⟩,⟨Z2191,Z6155,Z2191,Z2191⟩,⟨Z3124,(R Z7157 u104 104),Z3124,Z3124⟩⟩,⟨⟨(R u79 Z555 79),Z4470,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R (R Z1443 u76 76) u90 90),(R Z5292 u106 106),(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6455,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u63 Z3265 63),(R (R (R Z7238 u18 18) u82 82) u94 94),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u79 Z744 79),(R Z4724 u120 120),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5689 u48 48) u106 106),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R Z2668 u36 36),Z6703,(R Z2668 u36 36),(R Z2668 u36 36)⟩,⟨Z3577,(R (R Z7494 u88 88) u104 104),Z3577,Z3577⟩⟩⟩,⟨⟨⟨Z139,Z3860,(R Z7703 u94 94),Z139⟩,⟨(R Z1072 u86 86),(R Z4919 u76 76),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R Z2025 u104 104),(R (R Z5962 u18 18) u82 82),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R (R Z3016 u90 90) u106 106),(R (R Z7048 u18 18) u82 82),(R (R Z3016 u90 90) u106 106),(R (R Z3016 u90 90) u106 106)⟩⟩,⟨⟨Z369,(R Z4163 u106 106),Z369,Z369⟩,⟨(R u26 Z1300 26),(R Z5141 u106 106),(R u26 Z1300 26),(R u26 Z1300 26)⟩,⟨Z2258,(R (R (R Z6191 u18 18) u82 82) u94 94),Z2258,Z2258⟩,⟨Z3182,(R (R Z7182 u18 18) u82 82),Z3182,Z3182⟩⟩,⟨⟨(R u15 Z622 15),(R Z4538 u48 48),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R Z1497 u94 94),(R Z5310 u120 120),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u113 Z2528 113),Z6559,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3321,(R (R Z7256 u18 18) u82 82),Z3321,Z3321⟩⟩,⟨⟨(R u15 Z761 15),Z4760,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u100 Z1796 100),(R Z5740 u120 120),(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R u49 Z2719 49),(R (R Z6759 u18 18) u82 82),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3633,(R (R Z7514 u88 88) u94 94),Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3692,(R Z7542 u88 88),(R u1 Z9 1)⟩,⟨Z948,Z4811,Z948,Z948⟩,⟨(R (R u100 Z1869 100) u104 104),Z5827,(R (R u100 Z1869 100) u104 104),(R (R u100 Z1869 100) u104 104)⟩,⟨(R u63 Z2826 63),Z6873,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u1 Z212 1),Z3978,Z7758,(R u1 Z212 1)⟩,⟨Z1168,(R Z5004 u76 76),Z1168,Z1168⟩,⟨Z2128,(R (R Z6036 u18 18) u82 82),Z2128,Z2128⟩,⟨Z3087,(R Z7094 u88 88),Z3087,Z3087⟩⟩,⟨⟨(R u65 Z440 65),(R Z4242 u120 120),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1390,(R Z5188 u48 48),Z1390,Z1390⟩,⟨Z2344,(R (R Z6219 u18 18) u82 82),Z2344,Z2344⟩,⟨(R Z3226 u94 94),(R (R (R Z7203 u18 18) u82 82) u88 88),(R Z3226 u94 94),(R Z3226 u94 94)⟩⟩,⟨⟨Z695,(R (R Z4661 u106 106) u120 120),Z695,Z695⟩,⟨(R u22 Z1520 22),(R Z5493 u106 106),(R u22 Z1520 22),(R u22 Z1520 22)⟩,⟨(R u113 Z2568 113),Z6619,(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3452,(R (R Z7286 u18 18) u82 82),Z3452,Z3452⟩⟩⟩,⟨⟨⟨Z35,Z3733,(R Z7563 u88 88),Z35⟩,⟨Z977,Z4878,Z977,Z977⟩,⟨Z1923,(R Z5845 u106 106),Z1923,Z1923⟩,⟨(R u49 Z2914 49),(R (R (R Z6910 u18 18) u82 82) u104 104),(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨(R u102 Z277 102),(R Z4052 u76 76),(R Z7824 u104 104),(R u102 Z277 102)⟩,⟨(R u22 Z1193 22),(R (R Z5041 u76 76) u106 106),(R u22 Z1193 22),(R u22 Z1193 22)⟩,⟨Z2147,Z6095,Z2147,Z2147⟩,⟨Z3112,Z7134,Z3112,Z3112⟩⟩,⟨⟨(R (R Z507 u76 76) u106 106),Z4366,(R (R Z507 u76 76) u106 106),(R (R Z507 u76 76) u106 106)⟩,⟨(R u26 Z1408 26),(R Z5254 u48 48),(R u26 Z1408 26),(R u26 Z1408 26)⟩,⟨Z2384,(R Z6354 u88 88),Z2384,Z2384⟩,⟨(R u127 Z3252 127),(R (R Z7223 u18 18) u82 82),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u15 Z726 15),(R Z4700 u120 120),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R (R Z1653 u88 88) u94 94),(R Z5636 u106 106),(R (R Z1653 u88 88) u94 94),(R (R Z1653 u88 88) u94 94)⟩,⟨(R u113 Z2624 113),Z6668,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3531,Z7357,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3823,Z7646,(R u1 Z91 1)⟩,⟨(R (R Z1019 u82 82) u88 88),(R Z4899 u48 48),(R (R Z1019 u82 82) u88 88),(R (R Z1019 u82 82) u88 88)⟩,⟨Z1977,Z5862,Z1977,Z1977⟩,⟨Z2977,Z7023,Z2977,Z2977⟩⟩,⟨⟨(R u79 Z340 79),(R Z4114 u76 76),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1280,Z5071,Z1280,Z1280⟩,⟨Z2219,(R (R Z6172 u18 18) u82 82),Z2219,Z2219⟩,⟨(R u63 Z3140 63),Z7162,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z579,(R Z4488 u106 106),Z579,Z579⟩,⟨Z1452,(R Z5296 u106 106),Z1452,Z1452⟩,⟨Z2503,(R Z6495 u94 94),Z2503,Z2503⟩,⟨(R u63 Z3271 63),(R (R (R Z7242 u18 18) u82 82) u94 94),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u79 Z748 79),(R Z4733 u76 76),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R (R Z1734 u36 36) u38 38),Z5726,(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨(R Z2673 u36 36),(R (R Z6731 u18 18) u82 82),(R Z2673 u36 36),(R Z2673 u36 36)⟩,⟨Z3591,(R Z7502 u88 88),Z3591,Z3591⟩⟩⟩,⟨⟨⟨Z158,Z3866,(R (R Z7717 u94 94) u104 104),Z158⟩,⟨(R u22 Z1079 22),(R (R Z4930 u76 76) u106 106),(R u22 Z1079 22),(R u22 Z1079 22)⟩,⟨Z2040,Z5991,Z2040,Z2040⟩,⟨(R u63 Z3025 63),(R (R Z7052 u18 18) u82 82),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z380,(R Z4174 u48 48),Z380,Z380⟩,⟨(R u26 (R Z1310 u18 18) 26),Z5147,(R u26 (R Z1310 u18 18) 26),(R u26 (R Z1310 u18 18) 26)⟩,⟨Z2274,(R (R Z6196 u18 18) u82 82),Z2274,Z2274⟩,⟨Z3196,(R (R Z7186 u18 18) u82 82),Z3196,Z3196⟩⟩,⟨⟨(R u79 Z646 79),Z4548,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1504,Z5456,Z1504,Z1504⟩,⟨(R u113 Z2532 113),Z6571,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3351,(R (R Z7263 u18 18) u82 82),Z3351,Z3351⟩⟩,⟨⟨(R u79 Z786 79),Z4769,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u100 Z1800 100),(R (R Z5747 u48 48) u120 120),(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨(R u113 Z2733 113),(R (R Z6763 u18 18) u82 82),(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3641,(R (R Z7518 u88 88) u94 94),Z3641,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3699,(R (R Z7549 u88 88) u104 104),(R u65 Z21 65)⟩,⟨Z952,Z4836,Z952,Z952⟩,⟨(R Z1893 u38 38),Z5831,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u127 Z2850 127),Z6895,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u65 Z226 65),Z4002,Z7767,(R u65 Z226 65)⟩,⟨(R Z1179 u88 88),(R Z5010 u76 76),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R Z2134 u106 106),Z6063,(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨Z3094,Z7116,Z3094,Z3094⟩⟩,⟨⟨(R u65 Z449 65),Z4318,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u26 Z1395 26),Z5211,(R u26 Z1395 26),(R u26 Z1395 26)⟩,⟨Z2354,(R (R Z6224 u18 18) u82 82),Z2354,Z2354⟩,⟨(R u63 Z3232 63),(R (R (R Z7207 u18 18) u82 82) u88 88),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z704,(R Z4669 u106 106),Z704,Z704⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5500 u120 120),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2573 113),Z6628,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3460,(R (R Z7290 u18 18) u82 82),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3746,(R Z7567 u94 94),(R u1 Z40 1)⟩,⟨Z987,(R Z4883 u106 106),Z987,Z987⟩,⟨(R u102 Z1958 102),(R (R Z5850 u106 106) u120 120),(R u102 Z1958 102),(R u102 Z1958 102)⟩,⟨(R u113 Z2940 113),(R (R Z6914 u18 18) u82 82),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u102 Z288 102),(R Z4076 u76 76),Z7833,(R u102 Z288 102)⟩,⟨(R u22 Z1197 22),(R Z5046 u76 76),(R u22 Z1197 22),(R u22 Z1197 22)⟩,⟨Z2151,(R (R Z6104 u18 18) u82 82),Z2151,Z2151⟩,⟨Z3116,Z7144,Z3116,Z3116⟩⟩,⟨⟨(R (R (R Z511 u76 76) u90 90) u106 106),Z4440,(R (R (R Z511 u76 76) u90 90) u106 106),(R (R (R Z511 u76 76) u90 90) u106 106)⟩,⟨Z1412,(R Z5264 u48 48),Z1412,Z1412⟩,⟨(R u102 Z2394 102),(R (R Z6374 u88 88) u104 104),(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨(R u127 Z3256 127),(R (R Z7228 u18 18) u82 82),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u15 Z731 15),(R (R Z4710 u48 48) u120 120),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R Z1657 u88 88),(R Z5648 u48 48),(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u113 Z2635 113),Z6676,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3542,(R Z7406 u88 88),Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3830,(R Z7671 u104 104),(R u65 Z116 65)⟩,⟨Z1023,Z4903,Z1023,Z1023⟩,⟨Z1989,(R (R Z5869 u48 48) u120 120),Z1989,Z1989⟩,⟨(R u26 Z2984 26),(R (R Z7038 u18 18) u82 82),(R u26 Z2984 26),(R u26 Z2984 26)⟩⟩,⟨⟨(R u79 Z346 79),Z4130,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R Z1286 u90 90),Z5116,(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2237,(R (R (R Z6179 u18 18) u82 82) u88 88),Z2237,Z2237⟩,⟨(R u127 Z3154 127),Z7170,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z586,(R Z4502 u120 120),Z586,Z586⟩,⟨Z1470,Z5301,Z1470,Z1470⟩,⟨(R u49 Z2510 49),Z6535,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u127 Z3294 127),(R (R (R Z7246 u18 18) u82 82) u94 94),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R u79 Z752 79),(R Z4740 u76 76),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u102 (R u100 Z1750 100) 102),Z5730,(R u102 (R u100 Z1750 100) 102),(R u102 (R u100 Z1750 100) 102)⟩,⟨(R u100 Z2687 100),(R (R Z6748 u18 18) u82 82),(R u100 Z2687 100),(R u100 Z2687 100)⟩,⟨Z3614,(R Z7506 u88 88),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R Z167 u36 36),Z3875,(R Z7726 u94 94),(R Z167 u36 36)⟩,⟨(R u22 Z1086 22),(R (R Z4934 u76 76) u120 120),(R u22 Z1086 22),(R u22 Z1086 22)⟩,⟨(R (R Z2055 u36 36) u48 48),(R Z6004 u104 104),(R (R Z2055 u36 36) u48 48),(R (R Z2055 u36 36) u48 48)⟩,⟨(R u127 Z3050 127),Z7063,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),Z4182,(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨Z1355,(R Z5168 u48 48),Z1355,Z1355⟩,⟨Z2295,(R (R Z6202 u18 18) u82 82),Z2295,Z2295⟩,⟨Z3200,(R (R (R Z7191 u18 18) u82 82) u94 94),Z3200,Z3200⟩⟩,⟨⟨(R u79 Z657 79),(R Z4624 u106 106),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u22 Z1508 22),(R Z5460 u48 48),(R u22 Z1508 22),(R u22 Z1508 22)⟩,⟨(R u113 Z2536 113),Z6587,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3380,(R (R (R Z7273 u18 18) u82 82) u104 104),Z3380,Z3380⟩⟩,⟨⟨(R u79 Z793 79),(R Z4777 u106 106),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R u100 Z1847 100),(R Z5751 u120 120),(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨(R u113 Z2744 113),(R (R Z6799 u88 88) u104 104),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3647,(R (R Z7524 u88 88) u104 104),Z3647,Z3647⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3719,(R Z7555 u88 88),(R u65 Z25 65)⟩,⟨Z964,(R Z4852 u106 106),Z964,Z964⟩,⟨(R u102 Z1899 102),(R Z5836 u120 120),(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨Z2871,(R (R Z6902 u18 18) u82 82),Z2871,Z2871⟩⟩,⟨⟨(R u65 Z238 65),(R Z4034 u48 48),Z7793,(R u65 Z238 65)⟩,⟨(R u22 Z1184 22),(R Z5031 u76 76),(R u22 Z1184 22),(R u22 Z1184 22)⟩,⟨Z2139,(R Z6076 u104 104),Z2139,Z2139⟩,⟨Z3101,(R Z7123 u94 94),Z3101,Z3101⟩⟩,⟨⟨Z459,(R Z4341 u106 106),Z459,Z459⟩,⟨Z1399,Z5236,Z1399,Z1399⟩,⟨(R (R Z2369 u38 38) u48 48),(R (R Z6230 u18 18) u82 82),(R (R Z2369 u38 38) u48 48),(R (R Z2369 u38 38) u48 48)⟩,⟨(R u63 Z3239 63),(R (R (R Z7211 u18 18) u82 82) u88 88),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨Z712,(R Z4678 u48 48),Z712,Z712⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5600,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2596 49),(R Z6648 u104 104),(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3467,(R (R Z7309 u88 88) u94 94),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3767,Z7624,(R u65 Z63 65)⟩,⟨(R Z991 u18 18),(R Z4887 u106 106),(R Z991 u18 18),(R Z991 u18 18)⟩,⟨(R u102 Z1968 102),(R Z5854 u120 120),(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R u113 Z2952 113),(R Z6947 u88 88),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u15 Z308 15),(R (R Z4096 u76 76) u106 106),Z7841,(R u15 Z308 15)⟩,⟨Z1202,(R (R Z5053 u48 48) u76 76),Z1202,Z1202⟩,⟨Z2155,Z6139,Z2155,Z2155⟩,⟨Z3120,(R Z7152 u104 104),Z3120,Z3120⟩⟩,⟨⟨(R u15 Z519 15),(R Z4458 u120 120),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1427,(R Z5285 u106 106),Z1427,Z1427⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6390 u88 88),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3260 127),(R (R Z7234 u18 18) u82 82),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u15 Z738 15),(R Z4716 u48 48),(R u15 Z738 15),(R u15 Z738 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5660 u120 120),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2652,Z6688,Z2652,Z2652⟩,⟨Z3563,Z7432,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3848,Z7684,(R u65 Z127 65)⟩,⟨Z1065,(R Z4913 u76 76),Z1065,Z1065⟩,⟨Z2016,Z5883,Z2016,Z2016⟩,⟨(R Z3012 u106 106),(R (R (R Z7042 u18 18) u82 82) u94 94),(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨Z357,Z4146,Z357,Z357⟩,⟨(R u26 Z1292 26),(R Z5131 u106 106),(R u26 Z1292 26),(R u26 Z1292 26)⟩,⟨Z2242,(R (R Z6186 u18 18) u82 82),Z2242,Z2242⟩,⟨(R u127 Z3165 127),(R (R Z7176 u18 18) u82 82),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z590,Z4524,Z590,Z590⟩,⟨Z1492,Z5305,Z1492,Z1492⟩,⟨(R u49 Z2524 49),Z6548,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R Z3316 u120 120),(R (R Z7252 u18 18) u82 82),(R Z3316 u120 120),(R Z3316 u120 120)⟩⟩,⟨⟨(R u79 Z757 79),(R Z4749 u76 76),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R Z1786 u36 36),(R Z5736 u106 106),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R Z2695 u120 120),(R (R Z6752 u18 18) u82 82),(R Z2695 u120 120),(R Z2695 u120 120)⟩,⟨Z3618,(R Z7510 u88 88),Z3618,Z3618⟩⟩⟩,⟨⟨⟨Z179,Z3879,Z7737,Z179⟩,⟨(R u22 Z1096 22),(R (R Z4959 u76 76) u106 106),(R u22 Z1096 22),(R u22 Z1096 22)⟩,⟨Z2086,Z6015,Z2086,Z2086⟩,⟨(R u127 Z3061 127),(R Z7085 u88 88),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z406,Z4202,Z406,Z406⟩,⟨Z1366,(R (R Z5174 u48 48) u106 106),Z1366,Z1366⟩,⟨Z2314,(R (R (R Z6208 u18 18) u82 82) u104 104),Z2314,Z2314⟩,⟨Z3208,(R (R (R Z7195 u18 18) u82 82) u104 104),Z3208,Z3208⟩⟩,⟨⟨Z671,(R Z4636 u48 48),Z671,Z671⟩,⟨(R u26 Z1512 26),(R Z5481 u106 106),(R u26 Z1512 26),(R u26 Z1512 26)⟩,⟨(R u113 Z2540 113),Z6600,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3432,(R (R Z7278 u18 18) u82 82),Z3432,Z3432⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z4782,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u100 Z1854 100),(R (R Z5819 u48 48) u106 106),(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨(R u22 Z2768 22),(R Z6805 u88 88),(R u22 Z2768 22),(R u22 Z2768 22)⟩,⟨Z3663,(R Z7530 u88 88),Z3663,Z3663⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3689,(R Z7537 u88 88),(R u1 Z6 1)⟩,⟨Z922,Z4807,Z922,Z922⟩,⟨(R (R u100 Z1865 100) u104 104),(R Z5824 u48 48),(R (R u100 Z1865 100) u104 104),(R (R u100 Z1865 100) u104 104)⟩,⟨Z2806,(R Z6863 u104 104),Z2806,Z2806⟩⟩,⟨⟨Z194,Z3885,Z7754,Z194⟩,⟨Z1153,(R (R Z4988 u76 76) u120 120),Z1153,Z1153⟩,⟨Z2121,Z6031,Z2121,Z2121⟩,⟨Z3073,(R Z7091 u88 88),Z3073,Z3073⟩⟩,⟨⟨(R u1 Z426 1),Z4232,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1376,(R Z5179 u48 48),Z1376,Z1376⟩,⟨Z2329,(R (R Z6215 u18 18) u82 82),Z2329,Z2329⟩,⟨Z3220,(R (R Z7200 u18 18) u82 82),Z3220,Z3220⟩⟩,⟨⟨Z692,(R Z4656 u106 106),Z692,Z692⟩,⟨(R u26 (R u22 Z1517 22) 26),(R (R Z5490 u48 48) u106 106),(R u26 (R u22 Z1517 22) 26),(R u26 (R u22 Z1517 22) 26)⟩,⟨(R u49 Z2546 49),Z6612,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3439,(R (R Z7283 u18 18) u82 82),Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3726,(R Z7560 u88 88),(R u65 Z31 65)⟩,⟨Z970,Z4857,Z970,Z970⟩,⟨(R u102 Z1907 102),(R Z5842 u106 106),(R u102 Z1907 102),(R u102 Z1907 102)⟩,⟨Z2883,(R (R Z6907 u18 18) u82 82),Z2883,Z2883⟩⟩,⟨⟨(R u22 Z264 22),Z4044,Z7814,(R u22 Z264 22)⟩,⟨Z1190,(R (R (R Z5038 u48 48) u76 76) u106 106),Z1190,Z1190⟩,⟨Z2144,Z6087,Z2144,Z2144⟩,⟨Z3109,Z7131,Z3109,Z3109⟩⟩,⟨⟨(R u26 Z475 26),(R Z4356 u48 48),(R u26 Z475 26),(R u26 Z475 26)⟩,⟨(R u26 Z1405 26),Z5245,(R u26 Z1405 26),(R u26 Z1405 26)⟩,⟨Z2378,Z6310,Z2378,Z2378⟩,⟨(R u127 Z3249 127),(R (R (R Z7216 u18 18) u82 82) u94 94),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R Z721 u94 94),(R Z4694 u48 48),(R Z721 u94 94),(R Z721 u94 94)⟩,⟨Z1629,(R Z5628 u48 48),Z1629,Z1629⟩,⟨(R u113 Z2621 113),Z6660,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3506,(R Z7318 u88 88),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3799,(R Z7640 u94 94),(R Z87 u82 82)⟩,⟨Z1016,Z4893,Z1016,Z1016⟩,⟨(R (R u102 Z1973 102) u104 104),(R Z5859 u48 48),(R (R u102 Z1973 102) u104 104),(R (R u102 Z1973 102) u104 104)⟩,⟨Z2961,(R Z6956 u88 88),Z2961,Z2961⟩⟩,⟨⟨(R u79 Z331 79),(R (R Z4108 u48 48) u76 76),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1273,(R Z5066 u106 106),Z1273,Z1273⟩,⟨Z2212,Z6159,Z2212,Z2212⟩,⟨(R u63 Z3126 63),Z7158,(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R u79 Z556 79),Z4472,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R (R Z1444 u76 76) u90 90),(R Z5293 u106 106),(R (R Z1444 u76 76) u90 90),(R (R Z1444 u76 76) u90 90)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6463,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u63 Z3266 63),(R (R (R Z7239 u18 18) u82 82) u94 94),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u79 Z745 79),(R Z4726 u120 120),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5693,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R Z2670 u36 36),(R (R Z6714 u18 18) u82 82),(R Z2670 u36 36),(R Z2670 u36 36)⟩,⟨Z3578,(R Z7496 u88 88),Z3578,Z3578⟩⟩⟩,⟨⟨⟨Z141,Z3861,(R Z7710 u94 94),Z141⟩,⟨(R Z1074 u86 86),(R Z4924 u76 76),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R Z2027 u104 104),(R (R Z5963 u18 18) u82 82),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R (R Z3017 u90 90) u106 106),(R (R Z7049 u18 18) u82 82),(R (R Z3017 u90 90) u106 106),(R (R Z3017 u90 90) u106 106)⟩⟩,⟨⟨Z372,(R Z4164 u106 106),Z372,Z372⟩,⟨(R u26 Z1301 26),(R Z5144 u48 48),(R u26 Z1301 26),(R u26 Z1301 26)⟩,⟨(R (R Z2263 u36 36) u48 48),(R (R (R Z6192 u18 18) u82 82) u94 94),(R (R Z2263 u36 36) u48 48),(R (R Z2263 u36 36) u48 48)⟩,⟨Z3188,(R (R Z7183 u18 18) u82 82),Z3188,Z3188⟩⟩,⟨⟨(R u15 Z634 15),(R Z4540 u48 48),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1499,(R Z5311 u120 120),Z1499,Z1499⟩,⟨(R u113 Z2529 113),Z6562,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3324,(R (R Z7259 u18 18) u82 82),Z3324,Z3324⟩⟩,⟨⟨(R u15 Z763 15),(R Z4761 u106 106),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u100 Z1797 100),Z5742,(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R u113 Z2727 113),(R (R Z6760 u18 18) u82 82),(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3635,(R (R (R Z7515 u88 88) u94 94) u104 104),Z3635,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3694,(R Z7543 u88 88),(R u1 Z18 1)⟩,⟨Z949,Z4827,Z949,Z949⟩,⟨(R (R u100 Z1870 100) u104 104),(R Z5828 u48 48),(R (R u100 Z1870 100) u104 104),(R (R u100 Z1870 100) u104 104)⟩,⟨(R u127 Z2846 127),Z6880,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u1 Z213 1),Z3980,Z7759,(R u1 Z213 1)⟩,⟨Z1171,(R (R Z5005 u76 76) u106 106),Z1171,Z1171⟩,⟨(R Z2130 u106 106),(R Z6047 u88 88),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨Z3091,Z7095,Z3091,Z3091⟩⟩,⟨⟨(R u65 Z441 65),(R Z4244 u120 120),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1392,(R Z5189 u48 48),Z1392,Z1392⟩,⟨Z2345,(R (R Z6220 u18 18) u82 82),Z2345,Z2345⟩,⟨(R Z3227 u94 94),(R (R (R (R Z7204 u18 18) u82 82) u88 88) u94 94),(R Z3227 u94 94),(R Z3227 u94 94)⟩⟩,⟨⟨Z696,(R (R Z4662 u106 106) u120 120),Z696,Z696⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5495 u48 48),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2569 113),Z6623,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3454,(R (R Z7287 u18 18) u82 82),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3735,(R Z7564 u88 88),(R u1 Z36 1)⟩,⟨Z978,(R Z4879 u48 48),Z978,Z978⟩,⟨(R u102 Z1955 102),(R (R (R Z5847 u48 48) u106 106) u120 120),(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨(R u49 Z2917 49),(R (R Z6911 u18 18) u82 82),(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨(R u102 Z282 102),(R Z4056 u76 76),(R Z7825 u104 104),(R u102 Z282 102)⟩,⟨(R u22 Z1194 22),(R Z5042 u76 76),(R u22 Z1194 22),(R u22 Z1194 22)⟩,⟨Z2148,Z6096,Z2148,Z2148⟩,⟨Z3113,Z7136,Z3113,Z3113⟩⟩,⟨⟨(R (R (R Z508 u76 76) u90 90) u106 106),Z4368,(R (R (R Z508 u76 76) u90 90) u106 106),(R (R (R Z508 u76 76) u90 90) u106 106)⟩,⟨(R u26 Z1409 26),(R Z5255 u120 120),(R u26 Z1409 26),(R u26 Z1409 26)⟩,⟨(R u102 Z2388 102),(R Z6362 u88 88),(R u102 Z2388 102),(R u102 Z2388 102)⟩,⟨(R u127 Z3253 127),(R (R Z7225 u18 18) u82 82),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u15 Z727 15),Z4704,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R (R Z1654 u88 88) u94 94),(R Z5639 u48 48),(R (R Z1654 u88 88) u94 94),(R (R Z1654 u88 88) u94 94)⟩,⟨(R u113 Z2632 113),Z6669,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3536,(R Z7399 u88 88),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3826,Z7648,(R u1 Z92 1)⟩,⟨(R Z1020 u82 82),(R Z4900 u48 48),(R Z1020 u82 82),(R Z1020 u82 82)⟩,⟨Z1978,(R (R Z5863 u48 48) u120 120),Z1978,Z1978⟩,⟨(R u26 Z2978 26),Z7026,(R u26 Z2978 26),(R u26 Z2978 26)⟩⟩,⟨⟨(R u79 Z341 79),(R Z4116 u76 76),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R Z1282 u90 90),Z5091,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2229,(R (R Z6174 u18 18) u82 82),Z2229,Z2229⟩,⟨(R u127 Z3151 127),Z7163,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z580,Z4496,Z580,Z580⟩,⟨Z1464,(R Z5297 u106 106),Z1464,Z1464⟩,⟨(R Z2504 u104 104),(R (R Z6508 u94 94) u104 104),(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨(R u63 Z3273 63),(R (R (R Z7243 u18 18) u82 82) u94 94),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u79 Z749 79),(R Z4734 u76 76),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R (R Z1735 u36 36) u38 38),Z5727,(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R u100 Z2681 100),(R Z6734 u88 88),(R u100 Z2681 100),(R u100 Z2681 100)⟩,⟨Z3593,(R Z7503 u88 88),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3868,(R Z7718 u94 94),(R Z164 u36 36)⟩,⟨(R u22 Z1080 22),(R Z4931 u76 76),(R u22 Z1080 22),(R u22 Z1080 22)⟩,⟨(R (R (R Z2051 u36 36) u38 38) u48 48),Z5995,(R (R (R Z2051 u36 36) u38 38) u48 48),(R (R (R Z2051 u36 36) u38 38) u48 48)⟩,⟨(R u63 Z3037 63),(R Z7054 u88 88),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z390,(R Z4176 u48 48),Z390,Z390⟩,⟨(R u26 Z1311 26),(R Z5165 u106 106),(R u26 Z1311 26),(R u26 Z1311 26)⟩,⟨(R u100 Z2276 100),(R (R Z6198 u18 18) u82 82),(R u100 Z2276 100),(R u100 Z2276 100)⟩,⟨Z3197,(R (R Z7187 u18 18) u82 82),Z3197,Z3197⟩⟩,⟨⟨(R u79 Z647 79),Z4550,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u26 (R u22 Z1505 22) 26),(R Z5457 u106 106),(R u26 (R u22 Z1505 22) 26),(R u26 (R u22 Z1505 22) 26)⟩,⟨(R u113 Z2533 113),Z6579,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3352,(R (R Z7267 u18 18) u82 82),Z3352,Z3352⟩⟩,⟨⟨(R u79 Z787 79),Z4771,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z1808,(R Z5748 u48 48),Z1808,Z1808⟩,⟨(R u113 Z2738 113),(R Z6765 u88 88),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3642,(R (R Z7519 u88 88) u94 94),Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3703,(R (R Z7551 u88 88) u104 104),(R u65 Z22 65)⟩,⟨Z960,Z4838,Z960,Z960⟩,⟨(R Z1894 u38 38),(R (R Z5832 u48 48) u120 120),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u127 Z2852 127),Z6896,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u65 Z227 65),Z4006,Z7775,(R u65 Z227 65)⟩,⟨(R Z1180 u88 88),(R Z5011 u76 76),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2135,Z6067,Z2135,Z2135⟩,⟨Z3096,(R Z7118 u94 94),Z3096,Z3096⟩⟩,⟨⟨(R u65 Z450 65),Z4322,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u26 Z1396 26),(R Z5215 u106 106),(R u26 Z1396 26),(R u26 Z1396 26)⟩,⟨Z2355,(R (R Z6226 u18 18) u82 82),Z2355,Z2355⟩,⟨(R u63 Z3235 63),(R (R (R (R Z7208 u18 18) u82 82) u88 88) u104 104),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨Z706,(R Z4671 u106 106),Z706,Z706⟩,⟨(R u127 (R u79 Z1589 79) 127),(R (R Z5503 u48 48) u120 120),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2575 113),(R Z6632 u104 104),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3462,(R (R Z7291 u18 18) u82 82),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3756,Z7573,(R u1 Z42 1)⟩,⟨Z988,(R Z4884 u106 106),Z988,Z988⟩,⟨(R u102 Z1959 102),(R (R Z5851 u106 106) u120 120),(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨(R u113 Z2943 113),(R (R Z6915 u18 18) u82 82),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u102 Z291 102),(R Z4080 u76 76),Z7836,(R u102 Z291 102)⟩,⟨(R u22 Z1198 22),(R (R Z5047 u48 48) u76 76),(R u22 Z1198 22),(R u22 Z1198 22)⟩,⟨Z2152,Z6123,Z2152,Z2152⟩,⟨Z3117,Z7146,Z3117,Z3117⟩⟩,⟨⟨Z512,(R Z4444 u106 106),Z512,Z512⟩,⟨Z1413,(R Z5265 u120 120),Z1413,Z1413⟩,⟨(R Z2397 u106 106),(R (R Z6375 u88 88) u104 104),(R Z2397 u106 106),(R Z2397 u106 106)⟩,⟨(R u127 Z3257 127),(R (R (R Z7231 u18 18) u82 82) u104 104),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u15 Z732 15),(R (R Z4711 u48 48) u120 120),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1659,(R Z5650 u120 120),Z1659,Z1659⟩,⟨(R u113 Z2636 113),Z6679,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3547,(R Z7408 u88 88),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3831,Z7673,(R u65 Z117 65)⟩,⟨(R u22 Z1025 22),(R Z4904 u76 76),(R u22 Z1025 22),(R u22 Z1025 22)⟩,⟨Z1998,(R (R Z5870 u48 48) u120 120),Z1998,Z1998⟩,⟨Z2986,(R (R (R Z7039 u18 18) u82 82) u88 88),Z2986,Z2986⟩⟩,⟨⟨Z349,Z4138,Z349,Z349⟩,⟨Z1287,(R Z5120 u106 106),Z1287,Z1287⟩,⟨Z2238,(R (R (R Z6180 u18 18) u82 82) u88 88),Z2238,Z2238⟩,⟨(R u127 Z3162 127),Z7171,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z587,Z4506,Z587,Z587⟩,⟨Z1471,Z5302,Z1471,Z1471⟩,⟨(R u49 Z2514 49),Z6539,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u127 Z3296 127),(R (R (R Z7247 u18 18) u82 82) u94 94),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨(R u79 Z753 79),(R (R Z4744 u76 76) u106 106),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u102 (R u100 Z1751 100) 102),Z5731,(R u102 (R u100 Z1751 100) 102),(R u102 (R u100 Z1751 100) 102)⟩,⟨Z2688,(R (R Z6749 u18 18) u82 82),Z2688,Z2688⟩,⟨Z3615,(R Z7507 u88 88),Z3615,Z3615⟩⟩⟩,⟨⟨⟨Z173,Z3876,(R Z7727 u94 94),Z173⟩,⟨(R u22 Z1090 22),(R Z4935 u76 76),(R u22 Z1090 22),(R u22 Z1090 22)⟩,⟨(R (R (R Z2056 u36 36) u38 38) u48 48),Z6007,(R (R (R Z2056 u36 36) u38 38) u48 48),(R (R (R Z2056 u36 36) u38 38) u48 48)⟩,⟨(R u127 Z3051 127),(R Z7071 u94 94),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R (R Z403 u88 88) u104 104),Z4184,(R (R Z403 u88 88) u104 104),(R (R Z403 u88 88) u104 104)⟩,⟨Z1356,(R Z5169 u120 120),Z1356,Z1356⟩,⟨Z2300,(R (R Z6203 u18 18) u82 82),Z2300,Z2300⟩,⟨Z3201,(R (R Z7192 u18 18) u82 82),Z3201,Z3201⟩⟩,⟨⟨(R u79 Z658 79),Z4628,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u22 Z1509 22),(R Z5461 u120 120),(R u22 Z1509 22),(R u22 Z1509 22)⟩,⟨(R u113 Z2537 113),Z6591,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3395,(R (R (R Z7275 u18 18) u82 82) u104 104),Z3395,Z3395⟩⟩,⟨⟨(R u79 Z794 79),Z4778,(R u79 Z794 79),(R u79 Z794 79)⟩,⟨(R u100 Z1848 100),Z5752,(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R u113 Z2745 113),(R Z6802 u88 88),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3649,(R Z7525 u88 88),Z3649,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3721,(R Z7556 u88 88),(R u65 Z27 65)⟩,⟨Z965,Z4853,Z965,Z965⟩,⟨(R u102 Z1900 102),Z5837,(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨Z2872,(R (R (R Z6903 u18 18) u82 82) u88 88),Z2872,Z2872⟩⟩,⟨⟨(R u65 Z239 65),(R Z4036 u48 48),(R Z7802 u104 104),(R u65 Z239 65)⟩,⟨(R u22 Z1185 22),(R (R Z5032 u48 48) u76 76),(R u22 Z1185 22),(R u22 Z1185 22)⟩,⟨Z2140,Z6079,Z2140,Z2140⟩,⟨Z3105,(R Z7127 u94 94),Z3105,Z3105⟩⟩,⟨⟨Z460,(R Z4343 u106 106),Z460,Z460⟩,⟨Z1400,Z5239,Z1400,Z1400⟩,⟨(R (R Z2370 u38 38) u48 48),(R (R Z6231 u18 18) u82 82),(R (R Z2370 u38 38) u48 48),(R (R Z2370 u38 38) u48 48)⟩,⟨(R u63 Z3241 63),(R (R (R Z7212 u18 18) u82 82) u88 88),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z715,(R Z4680 u48 48),Z715,Z715⟩,⟨Z1606,(R Z5601 u106 106),Z1606,Z1606⟩,⟨(R u49 Z2597 49),(R Z6652 u104 104),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3498,(R Z7311 u88 88),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3773,(R Z7633 u94 94),(R u65 Z65 65)⟩,⟨(R Z996 u18 18),(R Z4888 u106 106),(R Z996 u18 18),(R Z996 u18 18)⟩,⟨(R u102 Z1969 102),Z5855,(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R u113 Z2953 113),(R (R Z6948 u88 88) u94 94),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u15 Z309 15),(R Z4098 u76 76),Z7845,(R u15 Z309 15)⟩,⟨Z1207,(R (R Z5054 u76 76) u120 120),Z1207,Z1207⟩,⟨Z2156,Z6147,Z2156,Z2156⟩,⟨Z3121,(R Z7154 u104 104),Z3121,Z3121⟩⟩,⟨⟨(R u15 Z531 15),(R Z4460 u120 120),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1429,(R Z5288 u48 48),Z1429,Z1429⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6391 u88 88),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3261 127),(R (R Z7235 u18 18) u82 82),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u15 Z741 15),(R Z4718 u48 48),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5662,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2656,Z6691,Z2656,Z2656⟩,⟨Z3566,(R Z7442 u94 94),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3854,Z7685,(R u65 Z128 65)⟩,⟨Z1069,(R (R Z4914 u76 76) u106 106),Z1069,Z1069⟩,⟨Z2019,Z5943,Z2019,Z2019⟩,⟨(R Z3013 u90 90),(R (R Z7043 u18 18) u82 82),(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨Z359,Z4148,Z359,Z359⟩,⟨(R u26 Z1294 26),(R Z5135 u120 120),(R u26 Z1294 26),(R u26 Z1294 26)⟩,⟨Z2245,(R (R Z6188 u18 18) u82 82),Z2245,Z2245⟩,⟨(R u127 Z3166 127),(R (R (R Z7177 u18 18) u82 82) u94 94),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z591,(R Z4528 u106 106),Z591,Z591⟩,⟨(R Z1494 u94 94),(R (R Z5307 u48 48) u120 120),(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨(R u113 Z2525 113),Z6551,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3318,(R (R Z7253 u18 18) u82 82),Z3318,Z3318⟩⟩,⟨⟨Z758,(R Z4750 u76 76),Z758,Z758⟩,⟨(R Z1787 u36 36),(R Z5737 u106 106),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2700,(R (R (R Z6753 u18 18) u82 82) u94 94),Z2700,Z2700⟩,⟨Z3619,(R Z7511 u88 88),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u100 Z180 100),Z3880,Z7740,(R u100 Z180 100)⟩,⟨(R u22 Z1100 22),(R (R Z4963 u76 76) u120 120),(R u22 Z1100 22),(R u22 Z1100 22)⟩,⟨Z2087,Z6016,Z2087,Z2087⟩,⟨(R u127 Z3062 127),(R Z7086 u88 88),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u1 Z411 1),Z4204,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1369,(R (R Z5175 u106 106) u120 120),Z1369,Z1369⟩,⟨Z2318,(R (R Z6210 u18 18) u82 82),Z2318,Z2318⟩,⟨Z3211,(R (R Z7196 u18 18) u82 82),Z3211,Z3211⟩⟩,⟨⟨Z688,(R Z4637 u120 120),Z688,Z688⟩,⟨(R u26 Z1513 26),(R Z5484 u48 48),(R u26 Z1513 26),(R u26 Z1513 26)⟩,⟨Z2541,(R Z6604 u104 104),Z2541,Z2541⟩,⟨Z3433,(R (R Z7279 u18 18) u82 82),Z3433,Z3433⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z4783,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u100 Z1858 100),(R (R Z5820 u106 106) u120 120),(R u100 Z1858 100),(R u100 Z1858 100)⟩,⟨(R Z2774 u38 38),(R Z6818 u94 94),(R Z2774 u38 38),(R Z2774 u38 38)⟩,⟨Z3665,(R Z7533 u88 88),Z3665,Z3665⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3690,(R Z7538 u88 88),(R u1 Z7 1)⟩,⟨Z940,(R Z4809 u48 48),Z940,Z940⟩,⟨(R (R u100 Z1866 100) u104 104),(R Z5825 u120 120),(R (R u100 Z1866 100) u104 104),(R (R u100 Z1866 100) u104 104)⟩,⟨(R u63 Z2814 63),(R Z6865 u104 104),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u1 Z201 1),Z3886,Z7755,(R u1 Z201 1)⟩,⟨Z1154,(R Z4989 u76 76),Z1154,Z1154⟩,⟨Z2122,(R (R Z6034 u18 18) u82 82),Z2122,Z2122⟩,⟨Z3085,(R Z7092 u88 88),Z3085,Z3085⟩⟩,⟨⟨(R u65 Z434 65),(R Z4238 u48 48),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1388,(R Z5183 u48 48),Z1388,Z1388⟩,⟨Z2342,(R (R Z6216 u18 18) u82 82),Z2342,Z2342⟩,⟨Z3224,(R (R Z7201 u18 18) u82 82),Z3224,Z3224⟩⟩,⟨⟨Z693,(R (R Z4658 u48 48) u106 106),Z693,Z693⟩,⟨(R u26 (R u22 Z1518 22) 26),(R (R Z5491 u106 106) u120 120),(R u26 (R u22 Z1518 22) 26),(R u26 (R u22 Z1518 22) 26)⟩,⟨(R u49 Z2547 49),Z6615,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3445,(R (R Z7284 u18 18) u82 82),Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3727,(R Z7561 u88 88),(R u65 Z32 65)⟩,⟨Z975,Z4858,Z975,Z975⟩,⟨Z1911,(R (R Z5843 u48 48) u106 106),Z1911,Z1911⟩,⟨Z2884,(R (R Z6908 u18 18) u82 82),Z2884,Z2884⟩⟩,⟨⟨(R Z269 u38 38),Z4048,(R Z7819 u104 104),(R Z269 u38 38)⟩,⟨Z1191,(R (R (R Z5039 u76 76) u106 106) u120 120),Z1191,Z1191⟩,⟨Z2145,Z6088,Z2145,Z2145⟩,⟨Z3110,Z7132,Z3110,Z3110⟩⟩,⟨⟨(R u26 Z478 26),(R Z4358 u120 120),(R u26 Z478 26),(R u26 Z478 26)⟩,⟨(R u26 Z1406 26),Z5246,(R u26 Z1406 26),(R u26 Z1406 26)⟩,⟨(R u102 Z2382 102),Z6331,(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨(R u127 Z3250 127),(R (R (R Z7220 u18 18) u82 82) u104 104),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R Z722 u94 94),(R Z4696 u48 48),(R Z722 u94 94),(R Z722 u94 94)⟩,⟨Z1630,(R (R Z5634 u48 48) u106 106),Z1630,Z1630⟩,⟨(R u113 Z2622 113),Z6663,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3510,Z7327,Z3510,Z3510⟩⟩⟩,⟨⟨⟨Z88,Z3811,(R Z7641 u94 94),Z88⟩,⟨(R (R Z1017 u82 82) u88 88),(R Z4894 u48 48),(R (R Z1017 u82 82) u88 88),(R (R Z1017 u82 82) u88 88)⟩,⟨(R (R u102 Z1974 102) u104 104),(R Z5860 u120 120),(R (R u102 Z1974 102) u104 104),(R (R u102 Z1974 102) u104 104)⟩,⟨Z2965,(R Z6958 u88 88),Z2965,Z2965⟩⟩,⟨⟨(R u79 Z334 79),(R (R Z4110 u76 76) u120 120),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1274,(R Z5069 u48 48),Z1274,Z1274⟩,⟨Z2214,Z6163,Z2214,Z2214⟩,⟨(R u63 Z3127 63),Z7159,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u79 Z557 79),Z4484,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R Z1445 u76 76),(R (R Z5294 u48 48) u106 106),(R Z1445 u76 76),(R Z1445 u76 76)⟩,⟨(R Z2501 u104 104),Z6483,(R Z2501 u104 104),(R Z2501 u104 104)⟩,⟨(R u63 Z3268 63),(R (R (R Z7240 u18 18) u82 82) u94 94),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u79 Z746 79),(R Z4728 u120 120),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1712,(R Z5694 u48 48),Z1712,Z1712⟩,⟨(R Z2671 u36 36),(R Z6717 u88 88),(R Z2671 u36 36),(R Z2671 u36 36)⟩,⟨Z3579,(R Z7498 u88 88),Z3579,Z3579⟩⟩⟩,⟨⟨⟨Z146,Z3863,(R (R Z7714 u94 94) u104 104),Z146⟩,⟨Z1075,(R Z4926 u76 76),Z1075,Z1075⟩,⟨(R Z2028 u104 104),(R (R Z5964 u18 18) u82 82),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨Z3018,(R (R Z7050 u18 18) u82 82),Z3018,Z3018⟩⟩,⟨⟨Z377,Z4168,Z377,Z377⟩,⟨(R u26 Z1304 26),(R Z5145 u120 120),(R u26 Z1304 26),(R u26 Z1304 26)⟩,⟨(R (R Z2264 u36 36) u48 48),(R (R Z6194 u18 18) u82 82),(R (R Z2264 u36 36) u48 48),(R (R Z2264 u36 36) u48 48)⟩,⟨Z3194,(R (R Z7184 u18 18) u82 82),Z3194,Z3194⟩⟩,⟨⟨Z643,(R Z4542 u120 120),Z643,Z643⟩,⟨(R u26 Z1501 26),Z5312,(R u26 Z1501 26),(R u26 Z1501 26)⟩,⟨(R u113 Z2530 113),Z6563,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3325,(R (R Z7260 u18 18) u82 82),Z3325,Z3325⟩⟩,⟨⟨(R u15 Z764 15),(R Z4764 u48 48),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R u100 Z1798 100),(R Z5743 u48 48),(R u100 Z1798 100),(R u100 Z1798 100)⟩,⟨(R u113 Z2731 113),(R (R Z6761 u18 18) u82 82),(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3637,(R (R Z7516 u88 88) u94 94),Z3637,Z3637⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3696,(R Z7545 u88 88),(R u65 Z19 65)⟩,⟨Z950,(R Z4834 u48 48),Z950,Z950⟩,⟨Z1871,(R Z5829 u120 120),Z1871,Z1871⟩,⟨(R u127 Z2847 127),(R (R Z6884 u18 18) u82 82),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u65 Z221 65),Z3982,Z7762,(R u65 Z221 65)⟩,⟨(R Z1176 u88 88),(R (R Z5008 u48 48) u76 76),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R Z2131 u106 106),Z6055,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨Z3092,Z7109,Z3092,Z3092⟩⟩,⟨⟨(R u65 Z446 65),Z4248,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1393,(R Z5190 u120 120),Z1393,Z1393⟩,⟨Z2347,(R (R Z6222 u18 18) u82 82),Z2347,Z2347⟩,⟨(R Z3228 u94 94),(R (R (R Z7205 u18 18) u82 82) u88 88),(R Z3228 u94 94),(R Z3228 u94 94)⟩⟩,⟨⟨Z697,(R (R Z4664 u106 106) u120 120),Z697,Z697⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5496 u120 120),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2570 113),Z6624,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3456,(R (R Z7288 u18 18) u82 82),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3739,(R Z7565 u88 88),(R u1 Z37 1)⟩,⟨Z979,(R Z4880 u120 120),Z979,Z979⟩,⟨(R u102 Z1956 102),(R (R Z5848 u48 48) u106 106),(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨(R u49 Z2920 49),(R (R Z6912 u18 18) u82 82),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨Z284,(R Z4062 u76 76),(R Z7826 u104 104),Z284⟩,⟨(R u22 Z1195 22),(R (R Z5043 u48 48) u76 76),(R u22 Z1195 22),(R u22 Z1195 22)⟩,⟨Z2149,(R (R Z6102 u18 18) u82 82),Z2149,Z2149⟩,⟨Z3114,Z7139,Z3114,Z3114⟩⟩,⟨⟨(R (R (R Z509 u76 76) u90 90) u106 106),Z4422,(R (R (R Z509 u76 76) u90 90) u106 106),(R (R (R Z509 u76 76) u90 90) u106 106)⟩,⟨(R u26 Z1410 26),Z5260,(R u26 Z1410 26),(R u26 Z1410 26)⟩,⟨(R u102 Z2389 102),(R Z6363 u88 88),(R u102 Z2389 102),(R u102 Z2389 102)⟩,⟨(R u127 Z3254 127),(R (R Z7226 u18 18) u82 82),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u15 Z728 15),Z4708,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R Z1655 u94 94),(R Z5643 u48 48),(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R u113 Z2633 113),Z6672,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3538,(R (R Z7400 u88 88) u94 94),Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3828,Z7651,(R u1 Z104 1)⟩,⟨(R Z1021 u88 88),(R Z4901 u120 120),(R Z1021 u88 88),(R Z1021 u88 88)⟩,⟨Z1980,(R Z5864 u48 48),Z1980,Z1980⟩,⟨(R u26 Z2981 26),Z7027,(R u26 Z2981 26),(R u26 Z2981 26)⟩⟩,⟨⟨(R u79 Z343 79),(R Z4120 u76 76),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R Z1283 u90 90),(R Z5095 u106 106),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2230,(R (R Z6175 u18 18) u82 82),Z2230,Z2230⟩,⟨(R u127 Z3152 127),Z7167,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z581,(R Z4498 u48 48),Z581,Z581⟩,⟨Z1465,(R Z5299 u48 48),Z1465,Z1465⟩,⟨(R Z2505 u104 104),(R Z6512 u94 94),(R Z2505 u104 104),(R Z2505 u104 104)⟩,⟨(R u127 Z3291 127),(R (R (R Z7244 u18 18) u82 82) u94 94),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u79 Z750 79),(R Z4736 u76 76),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R Z1736 u36 36),(R Z5728 u48 48),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨Z2682,Z6742,Z2682,Z2682⟩,⟨Z3595,(R Z7504 u88 88),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R Z165 u36 36),Z3873,(R Z7722 u94 94),(R Z165 u36 36)⟩,⟨(R u22 Z1084 22),(R Z4932 u76 76),(R u22 Z1084 22),(R u22 Z1084 22)⟩,⟨(R (R (R Z2052 u36 36) u38 38) u48 48),Z5999,(R (R (R Z2052 u36 36) u38 38) u48 48),(R (R (R Z2052 u36 36) u38 38) u48 48)⟩,⟨(R u127 Z3045 127),(R Z7057 u94 94),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R Z400 u88 88),(R Z4178 u120 120),(R Z400 u88 88),(R Z400 u88 88)⟩,⟨(R u26 (R Z1314 u18 18) 26),Z5166,(R u26 (R Z1314 u18 18) 26),(R u26 (R Z1314 u18 18) 26)⟩,⟨(R u100 Z2285 100),(R (R Z6199 u18 18) u82 82),(R u100 Z2285 100),(R u100 Z2285 100)⟩,⟨Z3198,(R (R (R Z7188 u18 18) u82 82) u88 88),Z3198,Z3198⟩⟩,⟨⟨(R u79 Z648 79),Z4552,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u26 Z1506 26),Z5458,(R u26 Z1506 26),(R u26 Z1506 26)⟩,⟨(R u113 Z2534 113),Z6580,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3357,(R (R Z7269 u18 18) u82 82),Z3357,Z3357⟩⟩,⟨⟨(R u79 Z788 79),Z4773,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1817,(R Z5749 u48 48),Z1817,Z1817⟩,⟨(R u113 Z2739 113),(R Z6794 u88 88),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3644,(R (R Z7520 u88 88) u94 94),Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3710,(R Z7552 u88 88),(R u65 Z23 65)⟩,⟨Z961,(R Z4846 u120 120),Z961,Z961⟩,⟨(R Z1896 u38 38),(R Z5833 u48 48),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R Z2855 u120 120),Z6897,(R Z2855 u120 120),(R Z2855 u120 120)⟩⟩,⟨⟨(R u65 Z232 65),Z4008,(R Z7781 u104 104),(R u65 Z232 65)⟩,⟨Z1181,(R (R Z5029 u76 76) u106 106),Z1181,Z1181⟩,⟨Z2137,Z6071,Z2137,Z2137⟩,⟨Z3099,(R Z7119 u94 94),Z3099,Z3099⟩⟩,⟨⟨(R u65 Z452 65),Z4326,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u26 Z1397 26),(R Z5218 u48 48),(R u26 Z1397 26),(R u26 Z1397 26)⟩,⟨Z2358,(R (R Z6227 u18 18) u82 82),Z2358,Z2358⟩,⟨(R u63 Z3237 63),(R (R (R Z7209 u18 18) u82 82) u88 88),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z708,(R Z4672 u106 106),Z708,Z708⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5506 u120 120),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R Z2593 u82 82),(R Z6636 u104 104),(R Z2593 u82 82),(R Z2593 u82 82)⟩,⟨Z3463,(R (R Z7292 u18 18) u82 82),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3763,Z7592,(R u1 Z44 1)⟩,⟨Z989,(R (R Z4885 u48 48) u106 106),Z989,Z989⟩,⟨(R u102 Z1960 102),(R Z5852 u106 106),(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨(R u113 Z2946 113),(R (R Z6916 u18 18) u82 82),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R Z294 u86 86),(R Z4092 u76 76),Z7837,(R Z294 u86 86)⟩,⟨Z1200,(R (R (R Z5051 u48 48) u76 76) u120 120),Z1200,Z1200⟩,⟨Z2153,Z6131,Z2153,Z2153⟩,⟨Z3118,Z7148,Z3118,Z3118⟩⟩,⟨⟨(R u15 Z517 15),(R Z4454 u48 48),(R u15 Z517 15),(R u15 Z517 15)⟩,⟨Z1414,Z5266,Z1414,Z1414⟩,⟨Z2401,(R Z6383 u88 88),Z2401,Z2401⟩,⟨(R u127 Z3258 127),(R (R Z7232 u18 18) u82 82),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u15 Z734 15),(R (R Z4712 u48 48) u120 120),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5656 u106 106),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2645,Z6683,Z2645,Z2645⟩,⟨Z3551,(R Z7410 u88 88),Z3551,Z3551⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3832,Z7674,(R u65 Z118 65)⟩,⟨(R u22 Z1026 22),(R Z4908 u76 76),(R u22 Z1026 22),(R u22 Z1026 22)⟩,⟨Z2001,(R Z5871 u48 48),Z2001,Z2001⟩,⟨Z2992,(R (R Z7040 u18 18) u82 82),Z2992,Z2992⟩⟩,⟨⟨Z353,Z4140,Z353,Z353⟩,⟨(R u26 Z1289 26),Z5125,(R u26 Z1289 26),(R u26 Z1289 26)⟩,⟨Z2240,(R (R Z6182 u18 18) u82 82),Z2240,Z2240⟩,⟨(R u127 Z3163 127),(R (R Z7173 u18 18) u82 82),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z588,Z4510,Z588,Z588⟩,⟨Z1490,(R Z5303 u48 48),Z1490,Z1490⟩,⟨(R u49 Z2515 49),(R Z6544 u104 104),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u127 Z3297 127),(R (R Z7248 u18 18) u82 82),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨(R u79 Z754 79),(R (R Z4747 u48 48) u76 76),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1765,(R (R Z5734 u48 48) u106 106),Z1765,Z1765⟩,⟨(R u100 Z2689 100),(R (R (R Z6750 u18 18) u82 82) u88 88),(R u100 Z2689 100),(R u100 Z2689 100)⟩,⟨Z3616,(R Z7508 u88 88),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u100 Z174 100),Z3877,(R Z7730 u94 94),(R u100 Z174 100)⟩,⟨(R u22 Z1091 22),(R Z4936 u76 76),(R u22 Z1091 22),(R u22 Z1091 22)⟩,⟨Z2083,Z6008,Z2083,Z2083⟩,⟨(R u127 Z3056 127),(R Z7083 u88 88),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R (R Z404 u88 88) u104 104),Z4188,(R (R Z404 u88 88) u104 104),(R (R Z404 u88 88) u104 104)⟩,⟨Z1363,Z5170,Z1363,Z1363⟩,⟨Z2302,(R (R Z6204 u18 18) u82 82),Z2302,Z2302⟩,⟨Z3202,(R (R Z7193 u18 18) u82 82),Z3202,Z3202⟩⟩,⟨⟨(R u79 Z659 79),Z4632,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1510,Z5462,Z1510,Z1510⟩,⟨(R u113 Z2538 113),Z6595,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3397,(R (R (R Z7276 u18 18) u82 82) u104 104),Z3397,Z3397⟩⟩,⟨⟨(R Z810 u76 76),(R Z4780 u48 48),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨(R u100 Z1852 100),(R Z5817 u106 106),(R u100 Z1852 100),(R u100 Z1852 100)⟩,⟨Z2753,(R Z6803 u88 88),Z2753,Z2753⟩,⟨Z3651,(R Z7526 u88 88),Z3651,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3722,(R Z7557 u88 88),(R u65 Z28 65)⟩,⟨Z966,Z4854,Z966,Z966⟩,⟨(R u102 Z1901 102),(R Z5838 u106 106),(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨Z2875,(R (R Z6904 u18 18) u82 82),Z2875,Z2875⟩⟩,⟨⟨Z244,(R Z4038 u120 120),Z7804,Z244⟩,⟨(R u22 Z1186 22),(R Z5035 u76 76),(R u22 Z1186 22),(R u22 Z1186 22)⟩,⟨Z2141,Z6080,Z2141,Z2141⟩,⟨Z3106,Z7128,Z3106,Z3106⟩⟩,⟨⟨(R u26 Z471 26),(R Z4344 u106 106),(R u26 Z471 26),(R u26 Z471 26)⟩,⟨Z1401,(R Z5240 u106 106),Z1401,Z1401⟩,⟨(R (R Z2374 u38 38) u48 48),(R (R Z6232 u18 18) u82 82),(R (R Z2374 u38 38) u48 48),(R (R Z2374 u38 38) u48 48)⟩,⟨(R u63 Z3242 63),(R (R (R Z7213 u18 18) u82 82) u88 88),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R Z718 u94 94),(R Z4684 u120 120),(R Z718 u94 94),(R Z718 u94 94)⟩,⟨Z1617,(R Z5604 u48 48),Z1617,Z1617⟩,⟨(R u49 Z2598 49),Z6655,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3500,(R (R Z7313 u88 88) u104 104),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3793,(R Z7634 u94 94),(R u65 Z66 65)⟩,⟨Z1004,Z4889,Z1004,Z1004⟩,⟨(R u102 Z1970 102),Z5856,(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨(R u113 Z2955 113),(R Z6949 u88 88),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u15 Z317 15),(R Z4100 u76 76),Z7846,(R u15 Z317 15)⟩,⟨Z1235,(R (R Z5055 u76 76) u120 120),Z1235,Z1235⟩,⟨Z2159,Z6148,Z2159,Z2159⟩,⟨Z3122,(R Z7155 u104 104),Z3122,Z3122⟩⟩,⟨⟨(R u79 Z550 79),Z4464,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1438,(R Z5289 u120 120),Z1438,Z1438⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z6395 u88 88),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u127 Z3263 127),(R (R Z7236 u18 18) u82 82),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u79 Z742 79),(R Z4720 u48 48),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5683 u48 48),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2658,Z6695,Z2658,Z2658⟩,⟨Z3572,(R Z7489 u88 88),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3858,(R Z7692 u94 94),(R u65 Z129 65)⟩,⟨(R Z1070 u86 86),(R (R Z4917 u48 48) u76 76),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z2022,Z5955,Z2022,Z2022⟩,⟨(R (R Z3014 u90 90) u106 106),(R (R (R Z7046 u18 18) u82 82) u104 104),(R (R Z3014 u90 90) u106 106),(R (R Z3014 u90 90) u106 106)⟩⟩,⟨⟨Z365,Z4160,Z365,Z365⟩,⟨(R u26 Z1295 26),Z5137,(R u26 Z1295 26),(R u26 Z1295 26)⟩,⟨Z2246,(R (R (R Z6189 u18 18) u82 82) u94 94),Z2246,Z2246⟩,⟨Z3175,(R (R Z7178 u18 18) u82 82),Z3175,Z3175⟩⟩,⟨⟨Z618,Z4532,Z618,Z618⟩,⟨(R Z1495 u94 94),(R Z5308 u48 48),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u113 Z2526 113),Z6552,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3319,(R (R Z7254 u18 18) u82 82),Z3319,Z3319⟩⟩,⟨⟨(R u15 Z759 15),Z4751,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R Z1788 u36 36),Z5738,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u49 Z2706 49),(R (R Z6754 u18 18) u82 82),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3620,(R (R Z7512 u88 88) u94 94),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u100 Z183 100),Z3881,Z7744,(R u100 Z183 100)⟩,⟨(R u22 (R Z1102 u18 18) 22),(R Z4980 u76 76),(R u22 (R Z1102 u18 18) 22),(R u22 (R Z1102 u18 18) 22)⟩,⟨Z2104,Z6019,Z2104,Z2104⟩,⟨(R u127 Z3063 127),(R Z7087 u88 88),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u1 Z415 1),Z4210,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1370,(R Z5176 u106 106),Z1370,Z1370⟩,⟨Z2319,(R (R Z6211 u18 18) u82 82),Z2319,Z2319⟩,⟨Z3214,(R (R Z7197 u18 18) u82 82),Z3214,Z3214⟩⟩,⟨⟨Z689,Z4648,Z689,Z689⟩,⟨(R u22 Z1514 22),(R Z5485 u120 120),(R u22 Z1514 22),(R u22 Z1514 22)⟩,⟨(R u49 Z2542 49),Z6607,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3434,(R (R Z7280 u18 18) u82 82),Z3434,Z3434⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z4802,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u100 Z1859 100),(R Z5821 u106 106),(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨(R u102 Z2787 102),Z6827,(R u102 Z2787 102),(R u102 Z2787 102)⟩,⟨Z3666,(R Z7534 u88 88),Z3666,Z3666⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37176 ok37176)
