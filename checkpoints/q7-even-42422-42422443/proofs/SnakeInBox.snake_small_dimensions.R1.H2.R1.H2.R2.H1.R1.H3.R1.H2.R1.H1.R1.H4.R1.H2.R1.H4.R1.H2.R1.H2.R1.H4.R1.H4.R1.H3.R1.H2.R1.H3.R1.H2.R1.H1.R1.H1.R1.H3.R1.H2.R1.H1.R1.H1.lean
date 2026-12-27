import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1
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
private def s24601 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 13086851096) (lf 57349) (lf 57349)) (node (lf 96218744414351) (lf 98959536390168) (lf 96218744414351) (lf 96218744414351)) (node (lf 138003542139083) (lf 837769591349788726) (lf 138003542139083) (lf 138003542139083)) (node (lf 16846315707) (lf 7748542315054057996300) (lf 16846315707) (lf 16846315707))) (node (node (lf 13624254603) (lf 878301994572759086) (lf 13624254603) (lf 13624254603)) (node (lf 66524279136281) (lf 136347495596056) (lf 66524279136281) (lf 66524279136281)) (node (lf 1990891) (lf 981902372954128470) (lf 1990891) (lf 1990891)) (node (lf 3227907) (lf 8707854076080038838292) (lf 3227907) (lf 3227907))) (node (node (lf 98966046916740) (lf 13087014988) (lf 98966046916740) (lf 98966046916740)) (node (lf 98531217821735768226848834) (lf 131948912214044) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 132507057873069) (lf 118760409915460) (lf 132507057873069) (lf 132507057873069)) (node (lf 3293509) (lf 13556842570) (lf 3293509) (lf 3293509))) (node (node (lf 999887088542466190) (lf 819749693805658128) (lf 999887088542466190) (lf 999887088542466190)) (node (lf 16107815112) (lf 1135001672419639340) (lf 16107815112) (lf 16107815112)) (node (lf 112434676557187077582389332) (lf 7305739390291907379208) (lf 112434676557187077582389332) (lf 112434676557187077582389332)) (node (lf 3252619) (lf 990899677141106756) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1597579) (lf 107214597963804) (lf 1597579) (lf 1597579)) (node (lf 133603213631667) (lf 94563100622872) (lf 133603213631667) (lf 133603213631667)) (node (lf 51133398294605) (lf 102261024522298) (lf 51133398294605) (lf 51133398294605)) (node (lf 139105067245805) (lf 91269397528596) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 81000834017453136196747268) (lf 1116999921649516590) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 102816351084699) (lf 963864884028997660) (lf 102816351084699) (lf 102816351084699)) (node (lf 134156258156740) (lf 1062924286098661384) (lf 134156258156740) (lf 134156258156740)) (node (lf 3178773) (lf 11408998442) (lf 3178773) (lf 3178773))) (node (node (lf 84626873552489231146975240) (lf 131948912214083) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 57729259986953) (lf 783720898799976492) (lf 57729259986953) (lf 57729259986953)) (node (lf 7449731119) (lf 1062972121162809418) (lf 7449731119) (lf 7449731119)) (node (lf 3408207) (lf 16375513192) (lf 3408207) (lf 3408207))) (node (node (lf 6912663591) (lf 95663954444304) (lf 6912663591) (lf 6912663591)) (node (lf 102158438020455122562727954) (lf 9150485876150976970798) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 1135043461982748852) (lf 8707773004689676255240) (lf 1135043461982748852) (lf 1135043461982748852)) (node (lf 3441023) (lf 990910679370924114) (lf 3441023) (lf 3441023)))) (node (node (node (lf 13221666949) (lf 136350381572124) (lf 13221666949) (lf 13221666949)) (node (lf 64325524299797) (lf 981880382318559256) (lf 64325524299797) (lf 64325524299797)) (node (lf 105181121531399715726983244) (lf 1135020364117164108) (lf 105181121531399715726983244) (lf 105181121531399715726983244)) (node (lf 1007735) (lf 972868788909555732) (lf 1007735) (lf 1007735))) (node (node (lf 10035172900632860393480) (lf 107214598144054) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 68723570810925) (lf 98961684070428) (lf 68723570810925) (lf 68723570810925)) (node (lf 66528037642313) (lf 118757188689940) (lf 66528037642313) (lf 66528037642313)) (node (lf 3440927) (lf 134152364916786) (lf 3440927) (lf 3440927))) (node (node (lf 981886983751221386) (lf 138549404860512) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 99740291179273090748661770) (lf 7379517379178834346028) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1657395039200723048) (lf 7453115184498247565320) (lf 1657395039200723048) (lf 1657395039200723048)) (node (lf 3178845) (lf 8707746009480191049784) (lf 3178845) (lf 3178845))) (node (node (lf 90068884532266470469812234) (lf 1080963973643681808) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 12544308438262509879316) (lf 1135002771931267118) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 2039929) (lf 972858892767887372) (lf 2039929) (lf 2039929)) (lf 107214597963792))) (node (node (node (lf 1140924421) (lf 94563637493795) (lf 1140924421) (lf 1140924421)) (node (lf 101717107859607) (lf 100062001020952) (lf 101717107859607) (lf 101717107859607)) (node (lf 12987084341976450695200) (lf 1135043453861691468) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 8658067577) (lf 972885281584218132) (lf 8658067577) (lf 8658067577))) (node (node (lf 14161207443) (lf 981891933633462330) (lf 14161207443) (lf 14161207443)) (node (lf 1630403) (lf 109957605818396) (lf 1630403) (lf 1630403)) (node (lf 15772246187) (lf 16375513183) (lf 15772246187) (lf 15772246187)) (node (lf 3277107) (lf 16375513148) (lf 3277107) (lf 3277107))) (node (node (lf 778273) (lf 6442647568) (lf 778273) (lf 778273)) (node (lf 51132458639373) (lf 94564443062316) (lf 51132458639373) (lf 51132458639373)) (node (lf 16846332147) (lf 97865662087176) (lf 16846332147) (lf 16846332147)) (node (lf 3342691) (lf 7453376426261984362564) (lf 3342691) (lf 3342691))) (node (node (lf 1351139264859291660) (lf 117653516222480) (lf 1351139264859291660) (lf 1351139264859291660)) (node (lf 9076798002144061472918) (lf 1116991671688069172) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 1153058410315284696) (lf 7231889365801174908940) (lf 1153058410315284696) (lf 1153058410315284696)) (lf 10938974232)))) (node (node (node (node (lf 77978150488493595035746308) (lf 10939531288) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 16174669997) (lf 113254932381720) (lf 16174669997) (lf 16174669997)) (node (lf 138003407855771) (lf 1080963973643862070) (lf 138003407855771) (lf 138003407855771)) (node (lf 9298289549712696230074) (lf 9002920912068589207564) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 13624369291) (lf 107214061273134) (lf 13624369291) (lf 13624369291)) (node (lf 8120639513) (lf 131948912312344) (lf 8120639513) (lf 8120639513)) (node (lf 1990819) (lf 1117024657037197408) (lf 1990819) (lf 1990819)) (node (lf 3318163) (lf 97867675353126) (lf 3318163) (lf 3318163))) (node (node (lf 1677910035) (lf 113262784577614) (lf 1677910035) (lf 1677910035)) (node (lf 98531217821735768159698950) (lf 119853210615836) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 139104127590573) (lf 1062972120760156228) (lf 139104127590573) (lf 139104127590573)) (node (lf 3227975) (lf 120960372670546) (lf 3227975) (lf 3227975))) (node (node (lf 6509830173) (lf 94563637493776) (lf 6509830173) (lf 6509830173)) (node (lf 16107815112) (lf 810743596075876398) (lf 16107815112) (lf 16107815112)) (node (lf 139104933028083) (lf 990866690986704904) (lf 139104933028083) (lf 139104933028083)) (node (lf 3506553) (lf 1098986069003403332) (lf 3506553) (lf 3506553)))) (node (node (node (lf 1089541) (lf 10939367452) (lf 1089541) (lf 1089541)) (node (lf 8929061900174174208146) (lf 981879282806915096) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 51133398229021) (lf 109956800544840) (lf 51133398229021) (lf 51133398229021)) (node (lf 141304224719069) (lf 9932603412) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 11543879818) (lf 927848737702264884) (lf 11543879818) (lf 11543879818)) (node (lf 102816283967642) (lf 1135001672419213340) (lf 102816283967642) (lf 102816283967642)) (node (lf 16040911047) (lf 891789698409218060) (lf 16040911047) (lf 16040911047)) (node (lf 3408153) (lf 120957688315946) (lf 3408153) (lf 3408153))) (node (node (lf 10330428900450345598984) (lf 981902379597906006) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 119310502125765) (lf 6715425585324827770924) (lf 119310502125765) (lf 119310502125765)) (node (lf 16175194287) (lf 1062964968028889170) (lf 16175194287) (lf 16175194287)) (node (lf 3195219) (lf 7748515307749944885286) (lf 3195219) (lf 3195219))) (node (node (lf 1035923583015338118) (lf 837768490630152208) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1089988771729391762) (lf 1116988373153185838) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 7986798647) (lf 9002956938666584981512) (lf 7986798647) (lf 7986798647)) (node (lf 10938941456) (lf 9003002015344788996178) (lf 10938941456) (lf 10938941456)))) (node (node (node (lf 2617368583) (lf 878297596391964716) (lf 2617368583) (lf 2617368583)) (node (lf 134702591025301) (lf 1135002771930857496) (lf 134702591025301) (lf 134702591025301)) (node (lf 16913244378) (lf 131948912214092) (lf 16913244378) (lf 16913244378)) (node (lf 974943) (lf 7231925398996240449556) (lf 974943) (lf 974943))) (node (node (lf 1224996691971784712) (lf 981891933365026870) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 516155) (lf 1080962874132037660) (lf 516155) (lf 516155)) (node (lf 7315742795) (lf 11140849702) (lf 7315742795) (lf 7315742795)) (node (lf 3522857) (lf 111063023042616) (lf 3522857) (lf 3522857))) (node (node (lf 51129237020685) (lf 1879244816) (lf 51129237020685) (lf 51129237020685)) (node (lf 120410416439435) (lf 9150404810258172526636) (lf 120410416439435) (lf 120410416439435)) (node (lf 1974511) (lf 8707493781512778776584) (lf 1974511) (lf 1974511)) (node (lf 3375457) (lf 9002956965054864048184) (lf 3375457) (lf 3375457))) (node (node (lf 102816082649227) (lf 1080966172666970128) (lf 102816082649227) (lf 102816082649227)) (node (lf 12618104422856248672278) (lf 819754094670823476) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 113643749955258445950943288) (lf 97865930522636) (lf 113643749955258445950943288) (lf 113643749955258445950943288)) (lf 10939367440))) (node (node (node (lf 4899151881) (lf 963877534184423468) (lf 4899151881) (lf 4899151881)) (node (lf 135801968418983) (lf 1135009369000722456) (lf 135801968418983) (lf 135801968418983)) (node (lf 942181) (lf 981897974907617358) (lf 942181) (lf 942181)) (node (lf 8658034785) (lf 9002893894868871446548) (lf 8658034785) (lf 8658034785))) (node (node (lf 1220629) (lf 1080971125435793466) (lf 1220629) (lf 1220629)) (node (lf 46734412161093) (lf 119852807847964) (lf 46734412161093) (lf 46734412161093)) (node (lf 62129722712141) (lf 1062940778773078054) (lf 62129722712141) (lf 62129722712141)) (node (lf 3424567) (lf 14497120324) (lf 3424567) (lf 3424567))) (node (node (lf 188431) (lf 94560953008144) (lf 188431) (lf 188431)) (node (lf 12249124504285601153036) (lf 927836086876094508) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 16577880243) (lf 108860778528776) (lf 16577880243) (lf 16577880243)) (node (lf 3285391) (lf 972888583340376132) (lf 3285391) (lf 3285391))) (node (node (lf 15906218125) (lf 136347495596048) (lf 15906218125) (lf 15906218125)) (node (lf 16644776150) (lf 1080962874132299828) (lf 16644776150) (lf 16644776150)) (node (lf 1153058410180837560) (lf 972878683977482252) (lf 1153058410180837560) (lf 1153058410180837560)) (lf 94568939094040)))) (node (node (node (node (lf 1335429) (lf 138549404860440) (lf 1335429) (lf 1335429)) (node (lf 1466419) (lf 6442680344) (lf 1466419) (lf 1466419)) (node (lf 9224371956933029675162) (lf 1116992771199762486) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 68727329366109) (lf 118756651892748) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 42332338626571) (lf 963865988708352046) (lf 42332338626571) (lf 42332338626571)) (node (lf 16711622837) (lf 1135039055815114776) (lf 16711622837) (lf 16711622837)) (node (lf 7852597349) (lf 666607518017028104) (lf 7852597349) (lf 7852597349)) (node (lf 3326221) (lf 111061815083046) (lf 3326221) (lf 3326221))) (node (node (lf 5838921751) (lf 113262784675918) (lf 5838921751) (lf 5838921751)) (node (lf 127008023109831) (lf 138546787385372) (lf 127008023109831) (lf 127008023109831)) (node (lf 1135039063399415980) (lf 990900776048754758) (lf 1135039063399415980) (lf 1135039063399415980)) (node (lf 3162443) (lf 14765719644) (lf 3162443) (lf 3162443))) (node (node (lf 319523) (lf 1116987273641295888) (lf 319523) (lf 319523)) (node (lf 47834460741651) (lf 9297969756748374245422) (lf 47834460741651) (lf 47834460741651)) (node (lf 139104933028021) (lf 972885280778911752) (lf 139104933028021) (lf 139104933028021)) (node (lf 3391869) (lf 8117513259410799607882) (lf 3391869) (lf 3391869)))) (node (node (node (lf 1409392645) (lf 13086916636) (lf 1409392645) (lf 1409392645)) (node (lf 31339638579221) (lf 1135001672419213336) (lf 31339638579221) (lf 31339638579221)) (node (lf 53332555767837) (lf 8043744296414825070664) (lf 53332555767837) (lf 53332555767837)) (node (lf 1153060609606975708) (lf 115458653700116) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 1140973579) (lf 98966986031156) (lf 1140973579) (lf 1140973579)) (node (lf 1126002723126591642) (lf 95663149137948) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 15503777959) (lf 76972794044428) (lf 15503777959) (lf 15503777959)) (node (lf 3375389) (lf 11945869362) (lf 3375389) (lf 3375389))) (node (node (lf 6107144219) (lf 119859854442586) (lf 6107144219) (lf 6107144219)) (node (lf 13490495625) (lf 7600869300864496861228) (lf 13490495625) (lf 13490495625)) (node (lf 16040911023) (lf 129757339123820) (lf 16040911023) (lf 16040911023)) (node (lf 3342675) (lf 8707809056576439468082) (lf 3342675) (lf 3342675))) (node (node (lf 7046897703) (lf 963869282075574288) (lf 7046897703) (lf 7046897703)) (node (lf 51132995624981) (lf 963865983540953134) (lf 51132995624981) (lf 51132995624981)) (node (lf 16712130775) (lf 8707854069482969071624) (lf 16712130775) (lf 16712130775)) (lf 94568939094032))) (node (node (node (lf 11208302727) (lf 837764099630121004) (lf 11208302727) (lf 11208302727)) (node (lf 134152768102548) (lf 98961147199512) (lf 134152768102548) (lf 134152768102548)) (node (lf 778331) (lf 117654187327564) (lf 778331) (lf 778331)) (node (lf 2105591) (lf 7231952420594004721684) (lf 2105591) (lf 2105591))) (node (node (lf 5570207763) (lf 1080971125167358006) (lf 5570207763) (lf 5570207763)) (node (lf 2105529) (lf 100062001020956) (lf 2105529) (lf 2105529)) (node (lf 16040960235) (lf 13556768842) (lf 16040960235) (lf 16040960235)) (node (lf 3326251) (lf 129754720993336) (lf 3326251) (lf 3326251))) (node (node (lf 85837127537679366701088780) (lf 100059182202896) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 1053962173196812426) (lf 837764095133827116) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 2105585) (lf 7231790284410349322248) (lf 2105585) (lf 2105585)) (node (lf 3490145) (lf 9003074058645175894072) (lf 3490145) (lf 3490145))) (node (node (lf 8633859947400709554314) (lf 109957605818384) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 135804250415315) (lf 8855274923874838855732) (lf 135804250415315) (lf 135804250415315)) (node (lf 13872528070710125199416) (lf 111060070252556) (lf 13872528070710125199416) (lf 13872528070710125199416)) (lf 119859854393360))) (node (node (node (lf 13422895238) (lf 107213927219244) (lf 13422895238) (lf 13422895238)) (node (lf 1107986675685179542) (lf 6443073560) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 1925349) (lf 119853210615892) (lf 1925349) (lf 1925349)) (node (lf 2105597) (lf 972892978165727252) (lf 2105597) (lf 2105597))) (node (node (lf 46731190542357) (lf 109964249792584) (lf 46731190542357) (lf 46731190542357)) (node (lf 97926681115943859833552900) (lf 138546787221532) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 68727060930605) (lf 891813887665029176) (lf 68727060930605) (lf 68727060930605)) (node (lf 3506491) (lf 134153572876356) (lf 3506491) (lf 3506491))) (node (node (lf 86441664369572614215221262) (lf 5100503056) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 12322920488879339913230) (lf 94564443127852) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 9224480056519836713138) (lf 120955406614536) (lf 9224480056519836713138) (lf 9224480056519836713138)) (node (lf 3482023) (lf 9002920942854914785348) (lf 3482023) (lf 3482023))) (node (node (lf 11142328850567594852390) (lf 1135026961187029008) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 51133398278219) (lf 981883681256456244) (lf 51133398278219) (lf 51133398278219)) (node (lf 8255332443) (lf 118756651532300) (lf 8255332443) (lf 8255332443)) (lf 95668450738200)))) (node (node (node (node (lf 1335431) (lf 107214061027356) (lf 1335431) (lf 1335431)) (node (lf 92487031319405306755432466) (lf 810742494416699416) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 53332555817045) (lf 9150666024534118629430) (lf 53332555817045) (lf 53332555817045)) (node (lf 114852675792889672658419804) (lf 8707854071681992327180) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 24740957921293) (lf 107214061436974) (lf 24740957921293) (lf 24740957921293)) (node (lf 33539064422427) (lf 900814488306286620) (lf 33539064422427) (lf 33539064422427)) (node (lf 7852564549) (lf 945830694914506760) (lf 7852564549) (lf 7852564549)) (node (lf 3457297) (lf 11140923430) (lf 3457297) (lf 3457297))) (node (node (lf 14429905047) (lf 119859854393428) (lf 14429905047) (lf 14429905047)) (node (lf 8486466154191170060422) (lf 6715398563727063498796) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7584211047) (lf 118760812568650) (lf 7584211047) (lf 7584211047)) (node (lf 3293515) (lf 14764802140) (lf 3293515) (lf 3293515))) (node (node (lf 1400995) (lf 95662612267024) (lf 1400995) (lf 1400995)) (node (lf 63228026183699) (lf 837765193840148526) (lf 63228026183699) (lf 63228026183699)) (node (lf 9298276040563618513076) (lf 972886380290555912) (lf 9298276040563618513076) (lf 9298276040563618513076)) (node (lf 3539325) (lf 1098997069891141706) (lf 3539325) (lf 3539325)))) (node (node (node (lf 10000343173) (lf 10939531292) (lf 10000343173) (lf 10000343173)) (node (lf 64324987412501) (lf 95662612267032) (lf 64324987412501) (lf 64324987412501)) (node (lf 68725718556749) (lf 981897974504865868) (lf 68725718556749) (lf 68725718556749)) (node (lf 1056891) (lf 129752305074196) (lf 1056891) (lf 1056891))) (node (node (lf 5301985295) (lf 1080962874132160564) (lf 5301985295) (lf 5301985295)) (node (lf 33539064438813) (lf 1135002771930857500) (lf 33539064438813) (lf 33539064438813)) (node (lf 66527500755017) (lf 81370236289044) (lf 66527500755017) (lf 66527500755017)) (node (lf 3490077) (lf 14496972850) (lf 3490077) (lf 3490077))) (node (node (lf 14698111123) (lf 131952334995552) (lf 14698111123) (lf 14698111123)) (node (lf 1663051) (lf 810742497369554988) (lf 1663051) (lf 1663051)) (node (lf 70926084186217) (lf 5460866824533992112136) (lf 70926084186217) (lf 70926084186217)) (node (lf 3408215) (lf 1062950674377441336) (lf 3408215) (lf 3408215))) (node (node (lf 1333122668064718856) (lf 1116991671687872528) (lf 1333122668064718856) (lf 1333122668064718856)) (node (lf 64327672045637) (lf 1116988373153251374) (lf 64327672045637) (lf 64327672045637)) (node (lf 16577781975) (lf 6124985642184786214924) (lf 16577781975) (lf 16577781975)) (lf 98959536447504))) (node (node (node (lf 13356032135) (lf 94563100622883) (lf 13356032135) (lf 13356032135)) (node (lf 93696104730989123407757334) (lf 98962489376792) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1827031) (lf 136347495694412) (lf 1827031) (lf 1827031)) (node (lf 2056415) (lf 118757188403220) (lf 2056415) (lf 2056415))) (node (node (lf 10403094675) (lf 107214866579514) (lf 10403094675) (lf 10403094675)) (node (lf 581699) (lf 102260219002908) (lf 581699) (lf 581699)) (node (lf 16040943819) (lf 14967079004) (lf 16040943819) (lf 16040943819)) (node (lf 3506479) (lf 1769532) (lf 3506479) (lf 3506479))) (node (node (lf 85837127663781805736230924) (lf 113254932348944) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 59929625469003) (lf 8855337969871575646252) (lf 59929625469003) (lf 59929625469003)) (node (lf 7986896979) (lf 666607518621007880) (lf 7986896979) (lf 7986896979)) (node (lf 3195235) (lf 1098993765584617532) (lf 3195235) (lf 3195235))) (node (node (lf 33538124898317) (lf 131948912148496) (lf 33538124898317) (lf 33538124898317)) (node (lf 135804116164807) (lf 963869282075770932) (lf 135804116164807) (lf 135804116164807)) (node (lf 141303956283609) (lf 129751768203276) (lf 141303956283609) (lf 141303956283609)) (lf 131954482479120))) (node (node (node (lf 2885804043) (lf 1116999921515298860) (lf 2885804043) (lf 2885804043)) (node (lf 31339772813337) (lf 113255335444504) (lf 31339772813337) (lf 31339772813337)) (node (lf 1925351) (lf 138546787385428) (lf 1925351) (lf 1925351)) (node (lf 3162371) (lf 118757188763668) (lf 3162371) (lf 3162371))) (node (node (lf 83418980840616371454885892) (lf 13086916684) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 1026930679425286276) (lf 1135020364117164060) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 110016824881924623630434348) (lf 115455096930364) (lf 110016824881924623630434348) (lf 110016824881924623630434348)) (node (lf 3547567) (lf 134153707094086) (lf 3547567) (lf 3547567))) (node (node (lf 1269911) (lf 136347495137296) (lf 1269911) (lf 1269911)) (node (lf 16040714439) (lf 963864884700430380) (lf 16040714439) (lf 16040714439)) (node (lf 68727597867093) (lf 6272640657369000624136) (lf 68727597867093) (lf 68727597867093)) (node (lf 3178869) (lf 990910678431400004) (lf 3178869) (lf 3178869))) (node (node (lf 11745452175) (lf 1117024657037197328) (lf 11745452175) (lf 11745452175)) (node (lf 104576584825608357357895706) (lf 1135006070466150452) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 16980599019) (lf 8117450174931155845132) (lf 16980599019) (lf 16980599019)) (lf 107214597963800))))) (node (node (node (node (node (lf 90117) (lf 113262784528408) (lf 90117) (lf 90117)) (node (lf 131403384971407) (lf 100059182235672) (lf 131403384971407) (lf 131403384971407)) (node (lf 121510733373595) (lf 100061195894838) (lf 121510733373595) (lf 121510733373595)) (node (lf 16846250203) (lf 972888579582279692) (lf 16846250203) (lf 16846250203))) (node (node (lf 11476787339) (lf 837765199141748782) (lf 11476787339) (lf 11476787339)) (node (lf 3825639449) (lf 138546787287064) (lf 3825639449) (lf 3825639449)) (node (lf 1925315) (lf 1080983764853325914) (lf 1925315) (lf 1925315)) (node (lf 3260675) (lf 9003001981259928535060) (lf 3260675) (lf 3260675))) (node (node (lf 98966046916740) (lf 131954482479180) (lf 98966046916740) (lf 98966046916740)) (node (lf 98530627489893313900199942) (lf 136347495596060) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 139104127639725) (lf 990899676537126980) (lf 139104127639725) (lf 139104127639725)) (node (lf 3342661) (lf 129755928952906) (lf 3342661) (lf 3342661))) (node (node (lf 1318945) (lf 900814488306286608) (lf 1318945) (lf 1318945)) (node (lf 1687752) (lf 9150666019036560490540) (lf 1687752) (lf 1687752)) (node (lf 112434528969722038816768052) (lf 972878683709046792) (lf 112434528969722038816768052) (lf 112434528969722038816768052)) (node (lf 3375481) (lf 8707854102468317904964) (lf 3375481) (lf 3375481)))) (node (node (node (lf 1335443) (lf 102265520603164) (lf 1335443) (lf 1335443)) (node (lf 6863008549520194945170) (lf 927836086473162776) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 68725718605909) (lf 1080966172667183162) (lf 68725718605909) (lf 68725718605909)) (node (lf 139105067245789) (lf 93468420816916) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 94567463469188) (lf 1135002774548742190) (lf 94567463469188) (lf 94567463469188)) (node (lf 138001260109995) (lf 94564442800156) (lf 138001260109995) (lf 138001260109995)) (node (lf 7047274567) (lf 9396019212) (lf 7047274567) (lf 7047274567)) (node (lf 3293461) (lf 107763548586026) (lf 3293461) (lf 3293461))) (node (node (lf 10330320810210796666888) (lf 131954482479188) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 57729259970569) (lf 783720899605282860) (lf 57729259970569) (lf 57729259970569)) (node (lf 16175194347) (lf 118761349439570) (lf 16175194347) (lf 16175194347)) (node (lf 3457359) (lf 134156257230956) (lf 3457359) (lf 3457359))) (node (node (lf 100617059360903) (lf 1080959575597105168) (lf 100617059360903) (lf 100617059360903)) (node (lf 102158438020456222074355730) (lf 95663149383726) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 2023543) (lf 972892977360420872) (lf 2023543) (lf 2023543)) (node (lf 3473791) (lf 1062968273408983122) (lf 3473791) (lf 3473791)))) (node (node (node (lf 882786900221427845) (lf 138549404860444) (lf 882786900221427845) (lf 882786900221427845)) (node (lf 101716973740181) (lf 95663954444312) (lf 101716973740181) (lf 101716973740181)) (node (lf 16913244378) (lf 117653516222540) (lf 16913244378) (lf 16913244378)) (node (lf 1007727) (lf 8117315071340380995604) (lf 1007727) (lf 1007727))) (node (node (lf 10035172900632860393480) (lf 927848737836482614) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 68723570810909) (lf 963869282075574300) (lf 68723570810909) (lf 68723570810909)) (node (lf 8121098345) (lf 990873288258060308) (lf 8121098345) (lf 8121098345)) (node (lf 3490079) (lf 12348522552) (lf 3490079) (lf 3490079))) (node (node (lf 15944730714125) (lf 1117024659922944112) (lf 15944730714125) (lf 15944730714125)) (node (lf 99740291233316286277107722) (lf 819749695282135084) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 1657395039200706664) (lf 972854494452875272) (lf 1657395039200706664) (lf 1657395039200706664)) (node (lf 3244381) (lf 9002893914660080746552) (lf 3244381) (lf 3244381))) (node (node (lf 90068884532267569981440010) (lf 1116992771199516688) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 12544308438262509764628) (lf 9150666020136072118318) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 66528440393833) (lf 8707529812508821061644) (lf 66528440393833) (lf 66528440393833)) (lf 102265520603152))) (node (node (node (lf 1677860873) (lf 94563637682220) (lf 1677860873) (lf 1677860873)) (node (lf 135802102669479) (lf 1080963973643681816) (lf 135802102669479) (lf 135802102669479)) (node (lf 12987084341976450695200) (lf 113256140800078) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 8658067569) (lf 8117450179329202356244) (lf 8658067569) (lf 8658067569))) (node (node (lf 12013756563) (lf 102265520914490) (lf 12013756563) (lf 12013756563)) (node (lf 1663171) (lf 113254932774940) (lf 1663171) (lf 1663171)) (node (lf 9224444023324234301610) (lf 16376389748) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3309875) (lf 108864805060676) (lf 3309875) (lf 3309875))) (node (node (lf 221207) (lf 131948911722512) (lf 221207) (lf 221207)) (node (lf 59928551661581) (lf 1080958476085723180) (lf 59928551661581) (lf 59928551661581)) (node (lf 16443662547) (lf 101164197019656) (lf 16443662547) (lf 16443662547)) (node (lf 3178861) (lf 972886384317087812) (lf 3178861) (lf 3178861))) (node (node (lf 1351139265865949196) (lf 119852807913488) (lf 1351139265865949196) (lf 1351139265865949196)) (node (lf 9076798001593970114710) (lf 1135006070465986612) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1153058410315284664) (lf 828739301277106188) (lf 1153058410315284664) (lf 1153058410315284664)) (lf 4496523288)))) (node (node (node (node (lf 1106053) (lf 13087014936) (lf 1106053) (lf 1106053)) (node (lf 1974447) (lf 5637373976) (lf 1974447) (lf 1974447)) (node (lf 138003407790235) (lf 1116992771199696950) (lf 138003407790235) (lf 138003407790235)) (node (lf 2072701) (lf 8117513225325939146764) (lf 2072701) (lf 2072701))) (node (node (lf 13624500363) (lf 927848737299611694) (lf 13624500363) (lf 13624500363)) (node (lf 12416639157) (lf 136347495694360) (lf 12416639157) (lf 12416639157)) (node (lf 8929278100447367282850) (lf 1135039055815114848) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3326211) (lf 101166210285606) (lf 3326211) (lf 3326211))) (node (node (lf 1677910023) (lf 963883583041880142) (lf 1677910023) (lf 1677910023)) (node (lf 118211393167559) (lf 1135026961187029020) (lf 118211393167559) (lf 118211393167559)) (node (lf 1135039063399416036) (lf 909835982755938374) (lf 1135039063399416036) (lf 1135039063399416036)) (node (lf 3260743) (lf 14093713490) (lf 3260743) (lf 3260743))) (node (node (lf 2214797329) (lf 963864884028997648) (lf 2214797329) (lf 2214797329)) (node (lf 1966280) (lf 810743596881182766) (lf 1966280) (lf 1966280)) (node (lf 136905641320629) (lf 1062924286098374664) (lf 136905641320629) (lf 136905641320629)) (node (lf 3539321) (lf 9003074065242245660740) (lf 3539321) (lf 3539321)))) (node (node (node (lf 872488965) (lf 113262784528412) (lf 872488965) (lf 872488965)) (node (lf 8929061901273685835922) (lf 94564442800152) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 68725718605853) (lf 109957605851208) (lf 68725718605853) (lf 68725718605853)) (node (lf 141304224653533) (lf 107762072190996) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 94567463469188) (lf 107214463991860) (lf 94567463469188) (lf 94567463469188)) (node (lf 137451504287914) (lf 810743593928343580) (lf 137451504287914) (lf 137451504287914)) (node (lf 16040911015) (lf 1004413776973873164) (lf 16040911015) (lf 16040911015)) (node (lf 3424537) (lf 11409358890) (lf 3424537) (lf 3424537))) (node (node (lf 10330428900450345582600) (lf 117658683703382) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 14564270279) (lf 6862999537914772619308) (lf 14564270279) (lf 14564270279)) (node (lf 16040943823) (lf 120960775348316) (lf 16040943823) (lf 16040943823)) (node (lf 3227987) (lf 9002893904764476096550) (lf 3227987) (lf 3227987))) (node (node (lf 1035927981061849222) (lf 900818886352863248) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1089990970752647314) (lf 1135002771931103278) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 7986667575) (lf 990910674404868104) (lf 7986667575) (lf 7986667575)) (node (lf 13086425104) (lf 1062970472834891868) (lf 13086425104) (lf 13086425104)))) (node (node (node (lf 4765048839) (lf 810742501865848876) (lf 4765048839) (lf 4765048839)) (node (lf 101167217918100) (lf 819754091852234776) (lf 101167217918100) (lf 101167217918100)) (node (lf 16913244378) (lf 136347495596108) (lf 16913244378) (lf 16913244378)) (node (lf 909407) (lf 7748434233061047418900) (lf 909407) (lf 909407))) (node (node (lf 1224996691971768328) (lf 100066497658934) (lf 1224996691971768328) (lf 1224996691971768328)) (node (lf 516151) (lf 1116991671687872540) (lf 516151) (lf 516151)) (node (lf 7315742763) (lf 12348809272) (lf 7315742763) (lf 7315742763)) (node (lf 3162411) (lf 14497022008) (lf 3162411) (lf 3162411))) (node (node (lf 51131384569877) (lf 94560952975376) (lf 51131384569877) (lf 51131384569877)) (node (lf 1053962173398212802) (lf 9297978762848117375020) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 17248952557) (lf 81372987424776) (lf 17248952557) (lf 17248952557)) (node (lf 3408225) (lf 990910677626093624) (lf 3408225) (lf 3408225))) (node (node (lf 129205167055019) (lf 1135009369000722448) (lf 129205167055019) (lf 129205167055019)) (node (lf 12618104422856248573974) (lf 8855256909476329340980) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 13872528070710259515448) (lf 101164465455116) (lf 13872528070710259515448) (lf 13872528070710259515448)) (lf 13086851088))) (node (node (node (lf 9195012228) (lf 981879287706239020) (lf 9195012228) (lf 9195012228)) (node (lf 828762948696850582) (lf 109956263641112) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 942187) (lf 1117005965339394126) (lf 942187) (lf 942187)) (node (lf 8657969249) (lf 972888580119150612) (lf 8657969249) (lf 8657969249))) (node (node (lf 15944596496403) (lf 1116994973108994106) (lf 15944596496403) (lf 15944596496403)) (node (lf 97926681115943860034904130) (lf 6443073564) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 68726792478797) (lf 118758665084970) (lf 68726792478797) (lf 68726792478797)) (node (lf 3506487) (lf 120959433146436) (lf 3506487) (lf 3506487))) (node (node (lf 778263) (lf 95660598853648) (lf 778263) (lf 778263)) (node (lf 12249124504285601103884) (lf 927836087681400876) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 16846315731) (lf 111059801817096) (lf 16846315731) (lf 16846315731)) (node (lf 3375473) (lf 8117477227315245695044) (lf 3375473) (lf 3375473))) (node (node (lf 129753983303820) (lf 138546787287056) (lf 129753983303820) (lf 129753983303820)) (node (lf 136354006221000) (lf 1135006070466052148) (lf 136354006221000) (lf 136354006221000)) (node (lf 2056315) (lf 8117396131735627300876) (lf 2056315) (lf 2056315)) (lf 94562496643096)))) (node (node (node (node (lf 1597573) (lf 94568939094044) (lf 1597573) (lf 1597573)) (node (lf 32439284441139) (lf 131948911755288) (lf 32439284441139) (lf 32439284441139)) (node (lf 9224371956933029609626) (lf 1135007169977679926) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 68727329366077) (lf 1062968268711362572) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 42333143932939) (lf 963877534318641198) (lf 42333143932939) (lf 42333143932939)) (node (lf 136351858475188) (lf 783720896249823260) (lf 136351858475188) (lf 136351858475188)) (node (lf 7047258181) (lf 9127583752) (lf 7047258181) (lf 7047258181)) (node (lf 3375377) (lf 115459861659686) (lf 3375377) (lf 3375377))) (node (node (lf 14429642899) (lf 1080977173353726030) (lf 14429642899) (lf 14429642899)) (node (lf 8486466157489772093634) (lf 1117024657037197340) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 1135039063399366828) (lf 108858631249990) (lf 1135039063399366828) (lf 1135039063399366828)) (node (lf 3195211) (lf 1769576) (lf 3195211) (lf 3195211))) (node (node (lf 352291) (lf 1135001672419213328) (lf 352291) (lf 352291)) (node (lf 63228026200147) (lf 819750795330633774) (lf 63228026200147) (lf 63228026200147)) (node (lf 136905641205941) (lf 8117450172732132589576) (lf 136905641205941) (lf 136905641205941)) (node (lf 3416479) (lf 8707809069770579001418) (lf 3416479) (lf 3416479)))) (node (node (node (lf 4630618117) (lf 117658683621404) (lf 4630618117) (lf 4630618117)) (node (lf 64325255864371) (lf 810743593928343576) (lf 64325255864371) (lf 64325255864371)) (node (lf 68725987057741) (lf 963880277863219272) (lf 68725987057741) (lf 68725987057741)) (node (lf 1153060609606910172) (lf 14496727060) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 1140973575) (lf 107214464090164) (lf 1140973575) (lf 1140973575)) (node (lf 33539064504365) (lf 95663954444316) (lf 33539064504365) (lf 33539064504365)) (node (lf 1108016365720617126) (lf 1062972117002059788) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3391773) (lf 107764085456946) (lf 3391773) (lf 3391773))) (node (node (lf 3959644179) (lf 1080983768276009050) (lf 3959644179) (lf 3959644179)) (node (lf 119310502109321) (lf 810742496564248620) (lf 119310502109321) (lf 119310502109321)) (node (lf 16040714415) (lf 120953259155548) (lf 16040714415) (lf 16040714415)) (node (lf 3391829) (lf 9002956961756329164850) (lf 3391829) (lf 3391829))) (node (node (lf 7046750217) (lf 981883680853491728) (lf 7046750217) (lf 7046750217)) (node (lf 64327135158341) (lf 981880382318870574) (lf 64327135158341) (lf 64327135158341)) (node (lf 16712130743) (lf 1062924286098735112) (lf 16712130743) (lf 16712130743)) (lf 107213926793232))) (node (node (node (lf 13355786375) (lf 878304193461829676) (lf 13355786375) (lf 13355786375)) (node (lf 1499191) (lf 98961684070424) (lf 1499191) (lf 1499191)) (node (lf 778327) (lf 119853210615884) (lf 778327) (lf 778327)) (node (lf 2105583) (lf 7748461254658811691028) (lf 2105583) (lf 2105583))) (node (node (lf 5570453523) (lf 1135007172595253302) (lf 5570453523) (lf 5570453523)) (node (lf 17181376672) (lf 1135007169977434140) (lf 17181376672) (lf 17181376672)) (node (lf 16846266603) (lf 14093639762) (lf 16846266603) (lf 16846266603)) (node (lf 3391789) (lf 134152767569976) (lf 3391789) (lf 3391789))) (node (node (lf 85837127663781805736280084) (lf 102258473893904) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 51132458688581) (lf 9150422824656682041388) (lf 51132458688581) (lf 51132458688581)) (node (lf 1990771) (lf 7748299118475156291592) (lf 1990771) (lf 1990771)) (node (lf 3514795) (lf 909834881834975292) (lf 3514795) (lf 3514795))) (node (node (lf 8633913990596238000266) (lf 113254932774928) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 119311441748119) (lf 9150422829054728552500) (lf 119311441748119) (lf 119311441748119)) (node (lf 136905775554777) (lf 115458116829196) (lf 136905775554777) (lf 136905775554777)) (lf 10939531280))) (node (node (node (lf 13422895236) (lf 1116987273641295907) (lf 13422895236) (lf 13422895236)) (node (lf 1107986125593821334) (lf 131948912148504) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 1990885) (lf 1080983764853276756) (lf 1990885) (lf 1990885)) (node (lf 17249018097) (lf 8117513229723985657876) (lf 17249018097) (lf 17249018097))) (node (node (lf 46732801155093) (lf 1117002671837872200) (lf 46732801155093) (lf 46732801155093)) (node (lf 125907571875973) (lf 113255335444508) (lf 125907571875973) (lf 125907571875973)) (node (lf 62129722466349) (lf 990893079467360312) (lf 62129722466349) (lf 62129722466349)) (node (lf 3522875) (lf 14497136710) (lf 3522875) (lf 3522875))) (node (node (lf 1319067) (lf 5637373968) (lf 1319067) (lf 1319067)) (node (lf 13893198023) (lf 1080958476085788716) (lf 13893198023) (lf 13893198023)) (node (lf 2007157) (lf 9127657480) (lf 2007157) (lf 2007157)) (node (lf 3506545) (lf 972892981386952772) (lf 3506545) (lf 3506545))) (node (node (lf 11142328850567594852366) (lf 131948912312336) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 67626072694859) (lf 8855419039062914973748) (lf 67626072694859) (lf 67626072694859)) (node (lf 8255332411) (lf 990868890009960460) (lf 8255332411) (lf 8255332411)) (lf 95662008287256)))) (node (node (node (node (lf 1597575) (lf 98966985670684) (lf 1597575) (lf 1597575)) (node (lf 102816619602099) (lf 819749693805658136) (lf 102816619602099) (lf 102816619602099)) (node (lf 53332555817037) (lf 102260219150394) (lf 53332555817037) (lf 53332555817037)) (node (lf 114852675792889672658419772) (lf 9003001976861882023948) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 42333143965709) (lf 1080959579020197934) (lf 42333143965709) (lf 42333143965709)) (node (lf 67624059232299) (lf 94563100622876) (lf 67624059232299) (lf 67624059232299)) (node (lf 16443613413) (lf 118756383383560) (lf 16443613413) (lf 16443613413)) (node (lf 3490065) (lf 129753513033766) (lf 3490065) (lf 3490065))) (node (node (lf 963870385950048390) (lf 10939531348) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 1646665) (lf 7379481350381815316524) (lf 1646665) (lf 1646665)) (node (lf 7584211023) (lf 122610043666506) (lf 7584211023) (lf 7584211023)) (node (lf 3342667) (lf 129757136912476) (lf 3342667) (lf 3342667))) (node (node (lf 1466531) (lf 927837185984806928) (lf 1466531) (lf 1466531)) (node (lf 102158438020456222141603906) (lf 837765194645454894) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 1135043461982863540) (lf 8707754990291166740488) (lf 1135043461982863540) (lf 1135043461982863540)) (node (lf 3359103) (lf 8707854105766852788298) (lf 3359103) (lf 3359103)))) (node (node (node (lf 13221568645) (lf 13087014940) (lf 13221568645) (lf 13221568645)) (node (lf 33538930286613) (lf 927837185984806936) (lf 33538930286613) (lf 33538930286613)) (node (lf 51132995575837) (lf 113256140750924) (lf 51132995575837) (lf 51132995575837)) (node (lf 1056887) (lf 134150351650836) (lf 1056887) (lf 1056887))) (node (node (lf 13892706443) (lf 1135014320561684532) (lf 13892706443) (lf 13892706443)) (node (lf 68723570860077) (lf 819754091852234780) (lf 68723570860077) (lf 68723570860077)) (node (lf 8121032807) (lf 891794096455729172) (lf 8121032807) (lf 8121032807)) (node (lf 3522845) (lf 120958225186866) (lf 3522845) (lf 3522845))) (node (node (lf 12550627467) (lf 131954482479200) (lf 12550627467) (lf 12550627467)) (node (lf 50033081294923) (lf 8855247897879028072492) (lf 50033081294923) (lf 50033081294923)) (node (lf 13577380161132323242088) (lf 76974940848136) (lf 13577380161132323242088) (lf 13577380161132323242088)) (node (lf 3424599) (lf 7453367412465659838520) (lf 3424599) (lf 3424599))) (node (node (lf 1400875) (lf 1135006070465789968) (lf 1400875) (lf 1400875)) (node (lf 51132995510293) (lf 1135002771931168814) (lf 51132995510293) (lf 51132995510293)) (node (lf 16577781943) (lf 6789068428839538032652) (lf 16577781943) (lf 16577781943)) (lf 98966985670672))) (node (node (node (lf 1122313) (lf 94563100811308) (lf 1122313) (lf 1122313)) (node (lf 101717107957927) (lf 1080962874132037656) (lf 101717107957927) (lf 101717107957927)) (node (lf 1827023) (lf 138546787385420) (lf 1827023) (lf 1827023)) (node (lf 2023663) (lf 1098959680723976212) (lf 2023663) (lf 2023663))) (node (node (lf 12013707411) (lf 927848738104918074) (lf 12013707411) (lf 12013707411)) (node (lf 614467) (lf 1080966172666970140) (lf 614467) (lf 614467)) (node (lf 16040943787) (lf 852063) (lf 16040943787) (lf 16040943787)) (node (lf 3522863) (lf 14764703804) (lf 3522863) (lf 3522863))) (node (node (lf 270363) (lf 5637341200) (lf 270363) (lf 270363)) (node (lf 51132458688525) (lf 9150485875051465343020) (lf 51132458688525) (lf 51132458688525)) (node (lf 7718199347) (lf 9002677715489687502856) (lf 7718199347) (lf 7718199347)) (node (lf 3228003) (lf 120960775323708) (lf 3228003) (lf 3228003))) (node (node (lf 59927477723179) (lf 136347495530512) (lf 59927477723179) (lf 59927477723179)) (node (lf 9076798002144061571270) (lf 981883680853688372) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 141303956283577) (lf 134149814779916) (lf 141303956283577) (lf 141303956283577)) (lf 136352529055760))) (node (node (node (lf 5033517067) (lf 1135001675037114412) (lf 5033517067) (lf 5033517067)) (node (lf 66524279136309) (lf 113256140750872) (lf 66524279136309) (lf 66524279136309)) (node (lf 1990887) (lf 1117024657037197396) (lf 1990887) (lf 1990887)) (node (lf 3187075) (lf 1062968269248233492) (lf 3187075) (lf 3187075))) (node (node (lf 98966046916740) (lf 117660831105100) (lf 98966046916740) (lf 98966046916740)) (node (lf 1026930679425286276) (lf 117653516222492) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 110016824868412175078228012) (lf 14496292924) (lf 110016824868412175078228012) (lf 110016824868412175078228012)) (node (lf 3178821) (lf 115462277578826) (lf 3178821) (lf 3178821))) (node (node (lf 1269903) (lf 138546786828304) (lf 1269903) (lf 1269903)) (node (lf 16040714383) (lf 981879283209945132) (lf 16040714383) (lf 16040714383)) (node (lf 68727597867061) (lf 6567788562548890320904) (lf 68727597867061) (lf 68727597867061)) (node (lf 3277173) (lf 118760409989188) (lf 3277173) (lf 3277173))) (node (node (lf 16040452267) (lf 1135039055815114768) (lf 16040452267) (lf 16040452267)) (node (lf 121510733439179) (lf 9150666023434607001652) (lf 121510733439179) (lf 121510733439179)) (node (lf 16980599003) (lf 882782499758440460) (lf 16980599003) (lf 16980599003)) (lf 107214866432024))))) (node (node (node (node (node (lf 155653) (lf 13086916632) (lf 155653) (lf 155653)) (node (lf 1071952929991475342) (lf 109955994845208) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 138003407855819) (lf 963870381587398710) (lf 138003407855819) (lf 138003407855819)) (node (lf 16846250171) (lf 8117477196528920117260) (lf 16846250171) (lf 16846250171))) (node (node (lf 13624270987) (lf 878304193596047406) (lf 13624270987) (lf 13624270987)) (node (lf 8120639541) (lf 119853210615832) (lf 8120639541) (lf 8120639541)) (node (lf 1925283) (lf 1117012562409160794) (lf 1925283) (lf 1925283)) (node (lf 3285391) (lf 1098959680724336660) (lf 3285391) (lf 3285391))) (node (node (lf 12080816260) (lf 136352529055820) (lf 12080816260) (lf 12080816260)) (node (lf 98531217785703672605851654) (lf 138546787287068) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 139104396091621) (lf 107759119622212) (lf 139104396091621) (lf 139104396091621)) (node (lf 3162439) (lf 134153975529546) (lf 3162439) (lf 3162439))) (node (node (lf 2214830105) (lf 94563100622864) (lf 2214830105) (lf 2214830105)) (node (lf 16107815112) (lf 9298276000423524368428) (lf 16107815112) (lf 16107815112)) (node (lf 112434676543674628493180980) (lf 828737105206640648) (lf 112434676543674628493180980) (lf 112434676543674628493180980)) (node (lf 3424633) (lf 9003002007648207601732) (lf 3424633) (lf 3424633)))) (node (node (node (lf 1597587) (lf 107214866432028) (lf 1597587) (lf 1597587)) (node (lf 8929061901273753084066) (lf 94563637493784) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 51133398294557) (lf 1080966172667281466) (lf 51133398294557) (lf 51133398294557)) (node (lf 139105067180253) (lf 97866467393556) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 9463480452) (lf 878301994975412276) (lf 9463480452) (lf 9463480452)) (node (lf 138001260109979) (lf 1080958476085461020) (lf 138001260109979) (lf 138001260109979)) (node (lf 7047274535) (lf 828739303625916428) (lf 7047274535) (lf 7047274535)) (node (lf 3326229) (lf 111062083518506) (lf 3326229) (lf 3326229))) (node (node (lf 10330428900450345598996) (lf 136352529055828) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 1477237857281687560) (lf 9150368781461153497132) (lf 1477237857281687560) (lf 1477237857281687560)) (node (lf 16175194343) (lf 990907373118521426) (lf 16175194343) (lf 16175194343)) (node (lf 3490127) (lf 765703200144965670) (lf 3490127) (lf 3490127))) (node (node (lf 819750800901554310) (lf 1116988373152940048) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 133605361377491) (lf 95663954690094) (lf 133605361377491) (lf 133605361377491)) (node (lf 8121147479) (lf 8117513223126915891208) (lf 8121147479) (lf 8121147479)) (node (lf 3506559) (lf 1098997070428012626) (lf 3506559) (lf 3506559)))) (node (node (node (lf 2617319431) (lf 138551552344092) (lf 2617319431) (lf 2617319431)) (node (lf 134702591025331) (lf 1080959575597105176) (lf 134702591025331) (lf 134702591025331)) (node (lf 1810650) (lf 119852807913548) (lf 1810650) (lf 1810650)) (node (lf 1007711) (lf 8707610881700160389140) (lf 1007711) (lf 1007711))) (node (node (lf 1224988445433233416) (lf 107214598209590) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 68723570745373) (lf 981883680853491740) (lf 68723570745373) (lf 68723570745373)) (node (lf 7584161865) (lf 81370840555540) (lf 7584161865) (lf 7584161865)) (node (lf 3522847) (lf 107764488110136) (lf 3522847) (lf 3522847))) (node (node (lf 18143888187405) (lf 1117024662070427760) (lf 18143888187405) (lf 18143888187405)) (node (lf 99740291233317385788735498) (lf 819749695819005996) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16175194349) (lf 8117197971152999383048) (lf 16175194349) (lf 16175194349)) (node (lf 3277149) (lf 8117477220718175928376) (lf 3277149) (lf 3277149))) (node (node (lf 102815948431499) (lf 927843783054671888) (lf 102815948431499) (lf 102815948431499)) (node (lf 1761367) (lf 9298239972726016966702) (lf 1761367) (lf 1761367)) (node (lf 66528306077753) (lf 91268860657676) (lf 66528306077753) (lf 66528306077753)) (lf 107214866432016))) (node (node (node (lf 40133852274697) (lf 107213927120940) (lf 40133852274697) (lf 40133852274697)) (node (lf 135802102669463) (lf 1116992771199516696) (lf 135802102669463) (lf 135802102669463)) (node (lf 1585337444088922144) (lf 1080977167783460942) (lf 1585337444088922144) (lf 1585337444088922144)) (node (lf 8658067553) (lf 882786897804951572) (lf 8658067553) (lf 8658067553))) (node (node (lf 14161240211) (lf 107214866743354) (lf 14161240211) (lf 14161240211)) (node (lf 1728707) (lf 5637767196) (lf 1728707) (lf 1728707)) (node (lf 1941613) (lf 801731999512805414) (lf 1941613) (lf 1941613)) (node (lf 3326259) (lf 111063828348996) (lf 3326259) (lf 3326259))) (node (node (lf 221199) (lf 136347495104528) (lf 221199) (lf 221199)) (node (lf 59929625468941) (lf 1116987273641558060) (lf 59929625468941) (lf 59929625468941)) (node (lf 16443662515) (lf 9127297032) (lf 16443662515) (lf 16443662515)) (node (lf 3244397) (lf 8707755023276515573828) (lf 3244397) (lf 3244397))) (node (node (lf 11611234445) (lf 6443139088) (lf 11611234445) (lf 11611234445)) (node (lf 136903762043081) (lf 927840485727911988) (lf 136903762043081) (lf 136903762043081)) (node (lf 1121531563521802424) (lf 7231952416195958210572) (lf 1121531563521802424) (lf 1121531563521802424)) (lf 13086457880)))) (node (node (node (node (lf 1138821) (lf 131952334995480) (lf 1138821) (lf 1138821)) (node (lf 1974445) (lf 117653515763736) (lf 1974445) (lf 1974445)) (node (lf 9224371956933029675210) (lf 100062001266742) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 68727732084797) (lf 9002956940865608237068) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 1155085) (lf 95668451049518) (lf 1155085) (lf 1155085)) (node (lf 136901614297269) (lf 138546787385368) (lf 136901614297269) (lf 136901614297269)) (node (lf 1876069) (lf 1135043453861691488) (lf 1876069) (lf 1876069)) (node (lf 3482023) (lf 11140562982) (lf 3482023) (lf 3482023))) (node (node (lf 3691192343) (lf 981897981551394894) (lf 3691192343) (lf 3691192343)) (node (lf 127007486189767) (lf 131948912312348) (lf 127007486189767) (lf 127007486189767)) (node (lf 9298240007368016167084) (lf 945864779774967878) (lf 9298240007368016167084) (lf 9298240007368016167084)) (node (lf 3293511) (lf 129756465823826) (lf 3293511) (lf 3293511))) (node (node (lf 6509830169) (lf 94564442800144) (lf 6509830169) (lf 6509830169)) (node (lf 1728595) (lf 8855247898978539700270) (lf 1728595) (lf 1728595)) (node (lf 139104664576181) (lf 7453367386077380771848) (lf 139104664576181) (lf 139104664576181)) (node (lf 3187075) (lf 118760544206918) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1409359877) (lf 5637431324) (lf 1409359877) (lf 1409359877)) (node (lf 1482805) (lf 1080958476085461016) (lf 1482805) (lf 1482805)) (node (lf 53332555767885) (lf 109957605916744) (lf 53332555767885) (lf 53332555767885)) (node (lf 139104664527069) (lf 108861583835156) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 11543879812) (lf 963877534721294388) (lf 11543879812) (lf 11543879812)) (node (lf 137451504287898) (lf 819750793317302300) (lf 137451504287898) (lf 137451504287898)) (node (lf 16577781959) (lf 945832893937762316) (lf 16577781959) (lf 16577781959)) (node (lf 3473689) (lf 129753781469226) (lf 3473689) (lf 3473689))) (node (node (lf 1269787) (lf 117660831187030) (lf 1269787) (lf 1269787)) (node (lf 13490512009) (lf 7379508371979579588652) (lf 13490512009) (lf 13490512009)) (node (lf 16040943791) (lf 14496366687) (lf 16040943791) (lf 16040943791)) (node (lf 3277139) (lf 9002956955159259398182) (lf 3277139) (lf 3277139))) (node (node (lf 8486322024707295297670) (lf 98961147199504) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 51132995625029) (lf 927837186387722286) (lf 51132995625029) (lf 51132995625029)) (node (lf 16712130803) (lf 118756383457288) (lf 16712130803) (lf 16712130803)) (node (lf 10938974224) (lf 1062970465587101788) (lf 10938974224) (lf 10938974224)))) (node (node (node (lf 9597689991) (lf 819749701120606252) (lf 9597689991) (lf 9597689991)) (node (lf 134152768102578) (lf 837768490630152216) (lf 134152768102578) (lf 134152768102578)) (node (lf 2064605) (lf 138546787287116) (lf 2064605) (lf 2064605)) (node (lf 115457138689183988937637950) (lf 9002812830075578630164) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 1204243) (lf 107214598307894) (lf 1204243) (lf 1204243)) (node (lf 516143) (lf 100060658843676) (lf 516143) (lf 516143)) (node (lf 7449960491) (lf 13154115652) (lf 7449960491) (lf 7449960491)) (node (lf 3244331) (lf 120958627840056) (lf 3244331) (lf 3244331))) (node (node (lf 51131384569869) (lf 95660598820880) (lf 51131384569869) (lf 51131384569869)) (node (lf 981897982089117834) (lf 837764093791649836) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 17248952557) (lf 6789068426640514777096) (lf 17248952557) (lf 17248952557)) (node (lf 3440993) (lf 8707854095871248138296) (lf 3440993) (lf 3440993))) (node (node (lf 6862972516324592599178) (lf 109956263641104) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 103367511432038389123694614) (lf 9150404814656219037748) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 13872496543863466164280) (lf 9395732492) (lf 13872496543863466164280) (lf 13872496543863466164280)) (lf 13086916624))) (node (node (node (lf 109960357789828) (lf 981891932693938220) (lf 109960357789828) (lf 109960357789828)) (node (lf 1107986675685277862) (lf 109956800512024) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 106994141370981130044981282) (lf 117654187327572) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 17249050873) (lf 8117477200926966628372) (lf 17249050873) (lf 17249050873))) (node (node (lf 15944596496389) (lf 109956263641123) (lf 15944596496389) (lf 15944596496389)) (node (lf 97926681079912863791333380) (lf 131948912148508) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 62129722662989) (lf 1062942977796333610) (lf 62129722662989) (lf 62129722662989)) (node (lf 3522871) (lf 13154189380) (lf 3522871) (lf 3522871))) (node (node (lf 516111) (lf 98959536390160) (lf 516111) (lf 516111)) (node (lf 1695823) (lf 9150512896649229615148) (lf 1695823) (lf 1695823)) (node (lf 16846315699) (lf 115457848393736) (lf 16846315699) (lf 16846315699)) (node (lf 3441009) (lf 909834883848290372) (lf 3441009) (lf 3441009))) (node (node (lf 1433647) (lf 117654187327504) (lf 1433647) (lf 1433647)) (node (lf 16644776136) (lf 963869282746941492) (lf 16644776136) (lf 16644776136)) (node (lf 8389615707) (lf 8707691942095406694412) (lf 8389615707) (lf 8389615707)) (lf 107213926793240)))) (node (node (node (node (lf 1138823) (lf 95668450738204) (lf 1138823) (lf 1138823)) (node (lf 63225878437907) (lf 138546786828312) (lf 63225878437907) (lf 63225878437907)) (node (lf 9224371956382669815962) (lf 981884780768084022) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 68727329235005) (lf 1098997065730392076) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 24740152582149) (lf 981891932828155950) (lf 24740152582149) (lf 24740152582149)) (node (lf 1531963) (lf 810742494416699420) (lf 1531963) (lf 1531963)) (node (lf 7852630117) (lf 828737104602660872) (lf 7852630117) (lf 7852630117)) (node (lf 3408145) (lf 14496874534) (lf 3408145) (lf 3408145))) (node (node (lf 12282159239) (lf 1117005970372755534) (lf 12282159239) (lf 12282159239)) (node (lf 7896134315035445444742) (lf 1135039055815114780) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1957999) (lf 1062958370959122502) (lf 1957999) (lf 1957999)) (node (lf 3244363) (lf 15839461484) (lf 3244363) (lf 3244363))) (node (node (lf 417827) (lf 819750793317302288) (lf 417827) (lf 417827)) (node (lf 50033483997203) (lf 819750796135940142) (lf 50033483997203) (lf 50033483997203)) (node (lf 139104664461493) (lf 8707745983091911983112) (lf 139104664461493) (lf 139104664461493)) (node (lf 3441021) (lf 990910678834053194) (lf 3441021) (lf 3441021)))) (node (node (node (lf 4630683653) (lf 117660831105052) (lf 4630683653) (lf 4630683653)) (node (lf 33538661834773) (lf 819750793317302296) (lf 33538661834773) (lf 33538661834773)) (node (lf 53332555702301) (lf 981894676372734024) (lf 53332555702301) (lf 53332555702301)) (node (lf 1139548161054703836) (lf 120956211920916) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 3154255887) (lf 1080962874132037667) (lf 3154255887) (lf 3154255887)) (node (lf 33539064504349) (lf 1080959575597105180) (lf 33539064504349) (lf 33539064504349)) (node (lf 66528037642343) (lf 9932890132) (lf 66528037642343) (lf 66528037642343)) (node (lf 3440925) (lf 108863597101106) (lf 3440925) (lf 3440925))) (node (node (lf 6107389979) (lf 1080983770423492698) (lf 6107389979) (lf 6107389979)) (node (lf 14564270217) (lf 7896017206044386557996) (lf 14564270217) (lf 14564270217)) (node (lf 8855513644349823500462) (lf 1062970465587028060) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 3424597) (lf 882806686598266936) (lf 3424597) (lf 3424597))) (node (node (lf 7046897673) (lf 98962489376784) (lf 7046897673) (lf 7046897673)) (node (lf 46734814781461) (lf 95663954755630) (lf 46734814781461) (lf 46734814781461)) (node (lf 16577880279) (lf 1098953083654569992) (lf 16577880279) (lf 16577880279)) (lf 95668450738192))) (node (node (node (lf 11208351879) (lf 900814494413422636) (lf 11208351879) (lf 11208351879)) (node (lf 31339772796967) (lf 963869282075574296) (lf 31339772796967) (lf 31339772796967)) (node (lf 778319) (lf 1135026961187029068) (lf 778319) (lf 778319)) (node (lf 2056439) (lf 8117396136133673811988) (lf 2056439) (lf 2056439))) (node (node (lf 82814444134824463330082835) (lf 1135014320695902262) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 1597507) (lf 102259682131996) (lf 1597507) (lf 1597507)) (node (lf 15906726091) (lf 1769567) (lf 15906726091) (lf 15906726091)) (node (lf 3359023) (lf 13153894460) (lf 3359023) (lf 3359023))) (node (node (lf 85837127663781805736280076) (lf 109955994812432) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 59928551710789) (lf 900814488574951468) (lf 59928551710789) (lf 59928551710789)) (node (lf 7852679251) (lf 972858892499451912) (lf 7852679251) (lf 7852679251)) (node (lf 3539297) (lf 118760409694268) (lf 3539297) (lf 3539297))) (node (node (lf 8633913991695749628042) (lf 5637767184) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 135804250415303) (lf 900818887158333492) (lf 135804250415303) (lf 135804250415303)) (node (lf 136905775554745) (lf 14496661516) (lf 136905775554745) (lf 136905775554745)) (lf 13087014928))) (node (node (node (lf 2885787659) (lf 1116987276527599660) (lf 2885787659) (lf 2885787659)) (node (lf 1515577) (lf 136347495530520) (lf 1515577) (lf 1515577)) (node (lf 1876163) (lf 131948912312404) (lf 1876163) (lf 1876163)) (node (lf 2105593) (lf 9002956945263654748180) (lf 2105593) (lf 2105593))) (node (node (lf 46732801187861) (lf 113262784528460) (lf 46732801187861) (lf 46732801187861)) (node (lf 125357748953282) (lf 113256140750876) (lf 125357748953282) (lf 125357748953282)) (node (lf 68726792233005) (lf 107758515421244) (lf 68726792233005) (lf 68726792233005)) (node (lf 3326269) (lf 120959567364166) (lf 3326269) (lf 3326269))) (node (node (lf 1319063) (lf 6442680336) (lf 1319063) (lf 1319063)) (node (lf 16040714443) (lf 1116987273641623596) (lf 16040714443) (lf 16040714443)) (node (lf 68727597867123) (lf 129751499767816) (lf 68727597867123) (lf 68727597867123)) (node (lf 3539313) (lf 8117513256112264724548) (lf 3539313) (lf 3539313))) (node (node (lf 11142328850567594819598) (lf 136347495694352) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 104575551798932480008470554) (lf 1080962874132398132) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 8255135803) (lf 7453367388276404027404) (lf 8255135803) (lf 8255135803)) (lf 107214061027352)))) (node (node (node (node (lf 1204363) (lf 107214463729692) (lf 1204363) (lf 1204363)) (node (lf 100617462112403) (lf 837764092583575576) (lf 100617462112403) (lf 100617462112403)) (node (lf 68725987057755) (lf 102261024456762) (lf 68725987057755) (lf 68725987057755)) (node (lf 114852675792889672658288700) (lf 1062926485121990668) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 42334217707533) (lf 1080971124630487086) (lf 42334217707533) (lf 42334217707533)) (node (lf 94905178124558541550665754) (lf 927836086473162780) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 15906676933) (lf 990866691188293640) (lf 15906676933) (lf 15906676933)) (node (lf 3522833) (lf 134151559610406) (lf 3522833) (lf 3522833))) (node (node (lf 13745439023113) (lf 13087014996) (lf 13745439023113) (lf 13745439023113)) (node (lf 57729259987013) (lf 783720898263105580) (lf 57729259987013) (lf 57729259987013)) (node (lf 7584210991) (lf 990902975072010314) (lf 7584210991) (lf 7584210991)) (node (lf 3391821) (lf 134155183489116) (lf 3391821) (lf 3391821))) (node (node (lf 1368103) (lf 95663149137936) (lf 1368103) (lf 1368103)) (node (lf 102157552558725185994768402) (lf 900815588623450158) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 1117027414004498612) (lf 9002902895471056437256) (lf 1117027414004498612) (lf 1117027414004498612)) (node (lf 3383707) (lf 9003002010946742485066) (lf 3383707) (lf 3383707)))) (node (node (node (lf 10000375941) (lf 131952334995484) (lf 10000375941) (lf 10000375941)) (node (lf 64325524332597) (lf 95663149137944) (lf 64325524332597) (lf 64325524332597)) (node (lf 68725718556701) (lf 1080977167783411788) (lf 68725718556701) (lf 68725718556701)) (node (lf 1056879) (lf 7231871355800711905300) (lf 1056879) (lf 1056879))) (node (node (lf 13892968591) (lf 878304194132918326) (lf 13892968591) (lf 13892968591)) (node (lf 68723570860061) (lf 900818886352863260) (lf 68723570860061) (lf 68723570860061)) (node (lf 7584161893) (lf 909808494965243924) (lf 7584161893) (lf 7584161893)) (node (lf 3359007) (lf 11946229810) (lf 3359007) (lf 3359007))) (node (node (lf 14698111115) (lf 136350381572192) (lf 14698111115) (lf 14698111115)) (node (lf 99740291233317385855918146) (lf 9150395803058917769260) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 1657386792662171752) (lf 630578718649188360) (lf 1657386792662171752) (lf 1657386792662171752)) (node (lf 3359067) (lf 7748515317645549535288) (lf 3359067) (lf 3359067))) (node (node (lf 32438747504683) (lf 100061195714576) (lf 32438747504683) (lf 32438747504683)) (node (lf 64327672045589) (lf 1080959575597514798) (lf 64327672045589) (lf 64327672045589)) (node (lf 16577650871) (lf 7231790286609372577804) (lf 16577650871) (lf 16577650871)) (lf 107214463729680))) (node (node (node (lf 1140924423) (lf 107213927055404) (lf 1140924423) (lf 1140924423)) (node (lf 101717107957911) (lf 1116991671687872536) (lf 101717107957911) (lf 101717107957911)) (node (lf 1585337444088922204) (lf 1117024657037197388) (lf 1585337444088922204) (lf 1585337444088922204)) (node (lf 1958111) (lf 7453367392674450538516) (lf 1958111) (lf 1958111))) (node (node (lf 14161191059) (lf 107214866645050) (lf 14161191059) (lf 14161191059)) (node (lf 680003) (lf 109956263641116) (lf 680003) (lf 680003)) (node (lf 16846250187) (lf 15838576703) (lf 16846250187) (lf 16846250187)) (node (lf 3162419) (lf 852028) (lf 3162419) (lf 3162419))) (node (node (lf 270359) (lf 117653515730960) (lf 270359) (lf 270359)) (node (lf 59928551710733) (lf 927836086473424940) (lf 59928551710733) (lf 59928551710733)) (node (lf 111830139851395719213236274) (lf 91268592222216) (lf 111830139851395719213236274) (lf 111830139851395719213236274)) (node (lf 3260771) (lf 14496366652) (lf 3260771) (lf 3260771))) (node (node (lf 59926403964941) (lf 138546787221520) (lf 59926403964941) (lf 59926403964941)) (node (lf 8191327264458147414166) (lf 98962489573428) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 136905641107641) (lf 972868788372684812) (lf 136905641107641) (lf 136905641107641)) (lf 138549404860432))) (node (node (node (lf 9597722763) (lf 810743601377476654) (lf 9597722763) (lf 9597722763)) (node (lf 3825655833) (lf 6443139096) (lf 3825655833) (lf 3825655833)) (node (lf 1892547) (lf 1135039055815114836) (lf 1892547) (lf 1892547)) (node (lf 3195139) (lf 1098997066267262996) (lf 3195139) (lf 3195139))) (node (node (lf 10000416900) (lf 119859854393420) (lf 10000416900) (lf 10000416900)) (node (lf 125357547602052) (lf 119852807913500) (lf 125357547602052) (lf 125357547602052)) (node (lf 110016824881924623227781164) (lf 120952655151164) (lf 110016824881924623227781164) (lf 110016824881924623227781164)) (node (lf 3227973) (lf 14497169482) (lf 3227973) (lf 3227973))) (node (node (lf 1826971) (lf 783720896249823248) (lf 1826971) (lf 1826971)) (node (lf 8781650092016033906830) (lf 1080958476085887020) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 66528305913909) (lf 747672311913824264) (lf 66528305913909) (lf 66528305913909)) (node (lf 3309941) (lf 1062968272469459012) (lf 3309941) (lf 3309941))) (node (node (lf 11745419407) (lf 94560953008152) (lf 11745419407) (lf 11745419407)) (node (lf 138003542139091) (lf 9298239976024551850036) (lf 138003542139091) (lf 138003542139091)) (node (lf 16980598971) (lf 8707745985290935238668) (lf 16980598971) (lf 16980598971)) (lf 109964249595928))))) (node (node (node (node (node (lf 286739) (lf 119859854393368) (lf 286739) (lf 286739)) (node (lf 1433773) (lf 5100503064) (lf 1433773) (lf 1433773)) (node (lf 120410684874907) (lf 100062001201206) (lf 120410684874907) (lf 120410684874907)) (node (lf 16846119099) (lf 8707773006888699510796) (lf 16846119099) (lf 16846119099))) (node (node (lf 11476885643) (lf 900827139535339566) (lf 11476885643) (lf 11476885643)) (node (lf 66524279119897) (lf 1135026961187029016) (lf 66524279119897) (lf 66524279119897)) (node (lf 1990851) (lf 9298276025712291807322) (lf 1990851) (lf 1990851)) (node (lf 3293443) (lf 93469628776486) (lf 3293443) (lf 3293443))) (node (node (lf 1237015) (lf 138551552344140) (lf 1237015) (lf 1237015)) (node (lf 98531217821732469624815622) (lf 117654187327516) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 139104396091565) (lf 1062957271447494724) (lf 139104396091565) (lf 139104396091565)) (node (lf 3211591) (lf 14497235026) (lf 3211591) (lf 3211591))) (node (node (lf 2214830097) (lf 927836086473162768) (lf 2214830097) (lf 2214830097)) (node (lf 1966286) (lf 810743595539005486) (lf 1966286) (lf 1966286)) (node (lf 112434676557187076642734132) (lf 118756383096840) (lf 112434676557187076642734132) (lf 112434676557187076642734132)) (node (lf 3449251) (lf 1062957271447568452) (lf 3449251) (lf 3449251)))) (node (node (node (lf 7158066364012550996100) (lf 109964249595932) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 8929043885775664726162) (lf 963864884028997656) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 68725718605901) (lf 9298239979323086733370) (lf 68725718605901) (lf 68725718605901)) (node (lf 141304224719085) (lf 101165002326036) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 94567463469188) (lf 837768497676632116) (lf 94567463469188) (lf 94567463469188)) (node (lf 138001260044443) (lf 1116987273641295900) (lf 138001260044443) (lf 138001260044443)) (node (lf 6912794663) (lf 1004410478438940684) (lf 6912794663) (lf 6912794663)) (node (lf 3375385) (lf 14496907306) (lf 3375385) (lf 3375385))) (node (node (lf 10330428896601853558792) (lf 138551552344148) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 13490512069) (lf 9297942734051098345516) (lf 13490512069) (lf 13490512069)) (node (lf 16175194319) (lf 115455701016658) (lf 16175194319) (lf 16175194319)) (node (lf 3162451) (lf 118758396362790) (lf 3162451) (lf 3162451))) (node (node (lf 1035927981531652258) (lf 1135002771930857488) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 1089990970954113218) (lf 1080959575597350958) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 8121147447) (lf 945830695518486536) (lf 8121147447) (lf 8121147447)) (node (lf 3539327) (lf 990907373722501202) (lf 3539327) (lf 3539327)))) (node (node (node (lf 4764803079) (lf 783720904101576748) (lf 4764803079) (lf 4764803079)) (node (lf 134702322573461) (lf 1116988373152940056) (lf 134702322573461) (lf 134702322573461)) (node (lf 16913244378) (lf 6443139148) (lf 16913244378) (lf 16913244378)) (node (lf 974959) (lf 9002758786880050085908) (lf 974959) (lf 974959))) (node (node (lf 1224996691971784716) (lf 963877534855512118) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 11658900734477227950124) (lf 98962489376796) (lf 11658900734477227950124) (lf 11658900734477227950124)) (node (lf 8121032777) (lf 1062930883168428052) (lf 8121032777) (lf 8121032777)) (node (lf 3375401) (lf 108863999754296) (lf 3375401) (lf 3375401))) (node (node (lf 33537050976269) (lf 1135039058432458864) (lf 33537050976269) (lf 33537050976269)) (node (lf 129207314800843) (lf 819749696624312364) (lf 129207314800843) (lf 129207314800843)) (node (lf 16175194349) (lf 630578721601978376) (lf 16175194349) (lf 16175194349)) (node (lf 3318163) (lf 8707773031077955321912) (lf 3318163) (lf 3318163))) (node (node (lf 129205167038635) (lf 102260219002896) (lf 129205167038635) (lf 129205167038635)) (node (lf 47834326425623) (lf 819754093865517108) (lf 47834326425623) (lf 47834326425623)) (node (lf 13872528070710259515496) (lf 93467883945996) (lf 13872528070710259515496) (lf 13872528070710259515496)) (lf 109964249595920))) (node (node (node (lf 4899086345) (lf 963864889196724268) (lf 4899086345) (lf 4899086345)) (node (lf 100617327796375) (lf 1080966172666970136) (lf 100617327796375) (lf 100617327796375)) (node (lf 876645) (lf 963883576398102606) (lf 876645) (lf 876645)) (node (lf 8658034801) (lf 8707745989688981749780) (lf 8658034801) (lf 8658034801))) (node (node (lf 14161436819) (lf 1080966176089964602) (lf 14161436819) (lf 14161436819)) (node (lf 1613893) (lf 117653516156956) (lf 1613893) (lf 1613893)) (node (lf 68727060930667) (lf 91266445205542) (lf 68727060930667) (lf 68727060930667)) (node (lf 3359031) (lf 115461874925636) (lf 3359031) (lf 3359031))) (node (node (lf 778267) (lf 138546786795536) (lf 778267) (lf 778267)) (node (lf 12249052438445024641036) (lf 1135001672419475500) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 16577880275) (lf 107761266884616) (lf 16577880275) (lf 16577880275)) (node (lf 3342701) (lf 7748542345840383574084) (lf 3342701) (lf 3342701))) (node (node (lf 15906218155) (lf 131948912214032) (lf 15906218155) (lf 15906218155)) (node (lf 14564376776) (lf 98962489638964) (lf 14564376776) (lf 14564376776)) (node (lf 1153058410315055288) (lf 7453313345080875483148) (lf 1153058410315055288) (lf 1153058410315055288)) (lf 94560953065496)))) (node (node (node (node (lf 1204357) (lf 131954482479128) (lf 1204357) (lf 1204357)) (node (lf 16107552940) (lf 119852807454744) (lf 16107552940) (lf 16107552940)) (node (lf 8191345281055680184474) (lf 1080963973643927606) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 68727732019261) (lf 990910674673303564) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 15944059559947) (lf 107214061338670) (lf 15944059559947) (lf 15944059559947)) (node (lf 16711622839) (lf 1117024657037197336) (lf 16711622839) (lf 16711622839)) (node (lf 7315726437) (lf 630578720997998600) (lf 7315726437) (lf 7315726437)) (node (lf 3383707) (lf 107763280150566) (lf 3383707) (lf 3383707))) (node (node (lf 5838675991) (lf 113256140750883) (lf 5838675991) (lf 5838675991)) (node (lf 127008023060679) (lf 136347495694364) (lf 127008023060679) (lf 127008023060679)) (node (lf 1080994218402152620) (lf 118760544133190) (lf 1080994218402152620) (lf 1080994218402152620)) (node (lf 3457353) (lf 134154512400466) (lf 3457353) (lf 3457353))) (node (node (lf 6509830161) (lf 1080958476085461008) (lf 6509830161) (lf 6509830161)) (node (lf 50033618231379) (lf 9150395804158429397038) (lf 50033618231379) (lf 50033618231379)) (node (lf 139104933028069) (lf 7748515291257270468616) (lf 139104933028069) (lf 139104933028069)) (node (lf 3375485) (lf 1062958370959196230) (lf 3375485) (lf 3375485)))) (node (node (node (lf 4630585349) (lf 5637693468) (lf 4630585349) (lf 4630585349)) (node (lf 33538930286643) (lf 1116987273641295896) (lf 33538930286643) (lf 33538930286643)) (node (lf 68725987057749) (lf 1080973869248577608) (lf 68725987057749) (lf 68725987057749)) (node (lf 1153060609606975724) (lf 111060607123476) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 1171471) (lf 981891933230809140) (lf 1171471) (lf 1171471)) (node (lf 137451504222362) (lf 95662612267036) (lf 137451504222362) (lf 137451504222362)) (node (lf 16577781927) (lf 118756651819020) (lf 16577781927) (lf 16577781927)) (node (lf 3490073) (lf 101167015591986) (lf 3490073) (lf 3490073))) (node (node (lf 3959660571) (lf 1080981571400237142) (lf 3959660571) (lf 3959660571)) (node (lf 14564270277) (lf 810742496027377708) (lf 14564270277) (lf 14564270277)) (node (lf 16040911055) (lf 129756868477023) (lf 16040911055) (lf 16040911055)) (node (lf 3293523) (lf 972892979642122282) (lf 3293523) (lf 3293523))) (node (node (lf 3825524745) (lf 98961684070416) (lf 3825524745) (lf 3825524745)) (node (lf 64327672045651) (lf 927837187193028654) (lf 64327672045651) (lf 64327672045651)) (node (lf 16712130791) (lf 990866691792273416) (lf 16712130791) (lf 16712130791)) (node (lf 13086457872) (lf 1098999263142936668) (lf 13086457872) (lf 13086457872)))) (node (node (node (lf 10134560903) (lf 878301994438541356) (lf 10134560903) (lf 10134560903)) (node (lf 134152566751380) (lf 900818886352863256) (lf 134152566751380) (lf 134152566751380)) (node (lf 794719) (lf 981902372551442508) (lf 794719) (lf 794719)) (node (lf 2105595) (lf 828743699323617300) (lf 2105595) (lf 2105595))) (node (node (lf 3422724115) (lf 1080963977066709046) (lf 3422724115) (lf 3422724115)) (node (lf 1515681) (lf 100061195714588) (lf 1515681) (lf 1515681)) (node (lf 7181262891) (lf 13288333382) (lf 7181262891) (lf 7181262891)) (node (lf 3309867) (lf 12348883000) (lf 3309867) (lf 3309867))) (node (node (lf 85835946946058649289785356) (lf 98959536357392) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 1053955576127045770) (lf 837764094328520748) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 1974509) (lf 666607515668217864) (lf 1974509) (lf 1974509)) (node (lf 3473761) (lf 1062950674377801784) (lf 3473761) (lf 3473761))) (node (node (lf 8633913991695816810658) (lf 109956800512016) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 119311441748167) (lf 837768491838160948) (lf 119311441748167) (lf 119311441748167)) (node (lf 13872528070710259417144) (lf 107761535320076) (lf 13872528070710259417144) (lf 13872528070710259417144)) (lf 117660831105040))) (node (node (node (lf 109960357789828) (lf 94568939520044) (lf 109960357789828) (lf 109960357789828)) (node (lf 1107986675685277846) (lf 5637767192) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 1892581) (lf 1080981565829988436) (lf 1892581) (lf 1892581)) (node (lf 17249050865) (lf 8707773011286746021908) (lf 17249050865) (lf 17249050865))) (node (node (lf 29139004497941) (lf 109956800512035) (lf 29139004497941) (lf 29139004497941)) (node (lf 97926681115941660810297348) (lf 136347495530524) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 68727060930637) (lf 1062947375842844722) (lf 68727060930637) (lf 68727060930637)) (node (lf 3359035) (lf 129755526299716) (lf 3359035) (lf 3359035))) (node (node (lf 778255) (lf 109955994845200) (lf 778255) (lf 778255)) (node (lf 12322920488879339945998) (lf 963864884029325356) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 16309182643) (lf 14496628744) (lf 16309182643) (lf 16309182643)) (node (lf 3457393) (lf 8707773037675025088580) (lf 3457393) (lf 3457393))) (node (node (lf 61026049810447) (lf 119853210615824) (lf 61026049810447) (lf 61026049810447)) (node (lf 1794139) (lf 8855401024664405458996) (lf 1794139) (lf 1794139)) (node (lf 8389615675) (lf 9002839847275296391180) (lf 8389615675) (lf 8389615675)) (lf 95660598911000)))) (node (node (node (node (lf 1204359) (lf 95662008287260) (lf 1204359) (lf 1204359)) (node (lf 92487031301390908245950482) (lf 783720896249823256) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 1810525) (lf 1116992771199860790) (lf 1810525) (lf 1810525)) (node (lf 68726792364093) (lf 990868890815528972) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 42332338626565) (lf 95668451147822) (lf 42332338626565) (lf 42332338626565)) (node (lf 33539064487979) (lf 819749693805658140) (lf 33539064487979) (lf 33539064487979)) (node (lf 7315693637) (lf 891787499385962504) (lf 7315693637) (lf 7315693637)) (node (lf 3440913) (lf 120957419880486) (lf 3440913) (lf 3440913))) (node (node (lf 14429642887) (lf 117660831105108) (lf 14429642887) (lf 14429642887)) (node (lf 8486430125394151096454) (lf 6641611587432091074604) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7584211051) (lf 945866978798223434) (lf 7584211051) (lf 7584211051)) (node (lf 3260747) (lf 16376332404) (lf 3260747) (lf 3260747))) (node (node (lf 1368227) (lf 900815587817930768) (lf 1368227) (lf 1368227)) (node (lf 63227623530515) (lf 837765193303277614) (lf 63227623530515) (lf 63227623530515)) (node (lf 1135043461982863588) (lf 9002893888271801679880) (lf 1135043461982863588) (lf 1135043461982863588)) (node (lf 3506557) (lf 1062968272872112202) (lf 3506557) (lf 3506557)))) (node (node (node (lf 9463472261) (lf 119859854393372) (lf 9463472261) (lf 9463472261)) (node (lf 64325524299827) (lf 900815587817930776) (lf 64325524299827) (lf 64325524299827)) (node (lf 68725987057693) (lf 1135017065582428232) (lf 68725987057693) (lf 68725987057693)) (node (lf 1153060609204256988) (lf 9932963860) (lf 1153060609204256988) (lf 1153060609204256988))) (node (node (lf 5301739535) (lf 1080962877555081268) (lf 5301739535) (lf 5301739535)) (node (lf 68723570860085) (lf 1116988373152940060) (lf 68723570860085) (lf 68723570860085)) (node (lf 7584161895) (lf 14966489108) (lf 7584161895) (lf 7584161895)) (node (lf 3473693) (lf 111062620389426) (lf 3473693) (lf 3473693))) (node (node (lf 12550627475) (lf 1135026965952036954) (lf 12550627475) (lf 12550627475)) (node (lf 972888033719779464) (lf 8043591158634331406380) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 1974385) (lf 129749620686943) (lf 1974385) (lf 1974385)) (node (lf 3359063) (lf 990893079265771576) (lf 3359063) (lf 3359063))) (node (node (lf 162734700691494) (lf 1080962874132037648) (lf 162734700691494) (lf 162734700691494)) (node (lf 64327135158293) (lf 1080959575597416494) (lf 64327135158293) (lf 64327135158293)) (node (lf 16577880247) (lf 81373255860236) (lf 16577880247) (lf 16577880247)) (lf 107214061027344))) (node (node (node (lf 11208417415) (lf 900827139401121836) (lf 11208417415) (lf 11208417415)) (node (lf 93696104730989123407855638) (lf 981883680853491736) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1827035) (lf 131948912312396) (lf 1827035) (lf 1827035)) (node (lf 2056431) (lf 9002839851673342902292) (lf 2056431) (lf 2056431))) (node (node (lf 10134659219) (lf 102265520750650) (lf 10134659219) (lf 10134659219)) (node (lf 565315) (lf 927843783054671900) (lf 565315) (lf 565315)) (node (lf 15906726059) (lf 14764728412) (lf 15906726059) (lf 15906726059)) (node (lf 3440943) (lf 14093533244) (lf 3440943) (lf 3440943))) (node (node (lf 85837127663780156267462668) (lf 5100470288) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 42336231399437) (lf 900814489917128748) (lf 42336231399437) (lf 42336231399437)) (node (lf 7852679219) (lf 8117233999950018412552) (lf 7852679219) (lf 7852679219)) (node (lf 3162467) (lf 1098986069003108412) (lf 3162467) (lf 3162467))) (node (node (lf 1417261) (lf 6443073552) (lf 1417261) (lf 1417261)) (node (lf 135804250415255) (lf 98961684267060) (lf 135804250415255) (lf 135804250415255)) (node (lf 136905775325369) (lf 9396092940) (lf 136905775325369) (lf 136905775325369)) (lf 131952334995472))) (node (node (node (lf 5033271307) (lf 1116987273641484332) (lf 5033271307) (lf 5033271307)) (node (lf 3825655861) (lf 138546787221528) (lf 3825655861) (lf 3825655861)) (node (lf 1876131) (lf 136347495694420) (lf 1876131) (lf 1876131)) (node (lf 2105585) (lf 990910675210174484) (lf 2105585) (lf 2105585))) (node (node (lf 83418980840614172431630340) (lf 5637767203) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 109964384813188) (lf 1080977167783411740) (lf 109964384813188) (lf 109964384813188)) (node (lf 110016382146554406048989228) (lf 108858027065404) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (node (lf 3350935) (lf 13288407110) (lf 3350935) (lf 3350935))) (node (node (lf 1319055) (lf 131948911755280) (lf 1319055) (lf 1319055)) (node (lf 13893197967) (lf 1135001672419541036) (lf 13893197967) (lf 13893197967)) (node (lf 68727329415253) (lf 134149546344456) (lf 68727329415253) (lf 68727329415253)) (node (lf 3424627) (lf 9002956971651933814852) (lf 3424627) (lf 3424627))) (node (node (lf 11745452199) (lf 138546787385360) (lf 11745452199) (lf 11745452199)) (node (lf 104576584825608357357961242) (lf 1116991671688233012) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 16980599027) (lf 972885281047347212) (lf 16980599027) (lf 16980599027)) (lf 107214463729688)))) (node (node (node (node (lf 1335435) (lf 100066497314844) (lf 1335435) (lf 1335435)) (node (lf 133603213615283) (lf 900814488306286616) (lf 133603213615283) (lf 133603213615283)) (node (lf 53332555816989) (lf 1135009369000869946) (lf 53332555816989) (lf 53332555816989)) (node (lf 114852675792889672121417788) (lf 9003074034455920082956) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 42334217805837) (lf 1116988376039227438) (lf 42334217805837) (lf 42334217805837)) (node (lf 94905178124558541550600218) (lf 94563637493788) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 16443547845) (lf 74773770788872) (lf 16443547845) (lf 16443547845)) (node (lf 3522835) (lf 101166478721066) (lf 3522835) (lf 3522835))) (node (node (lf 31337759285257) (lf 131948912214051) (lf 31337759285257) (lf 31337759285257)) (node (lf 40136939708425) (lf 7600842279266732589100) (lf 40136939708425) (lf 40136939708425)) (node (lf 7449927727) (lf 1062960569982378058) (lf 7449927727) (lf 7449927727)) (node (lf 3359055) (lf 15838576744) (lf 3359055) (lf 3359055))) (node (node (lf 3691372583) (lf 963865983540641808) (lf 3691372583) (lf 3691372583)) (node (lf 102158438002440724053245970) (lf 900815589428756526) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 1135041812513980596) (lf 909801898499457032) (lf 1135041812513980596) (lf 1135041812513980596)) (node (lf 3408255) (lf 9003074068540780544074) (lf 3408255) (lf 3408255)))) (node (node (node (lf 13221601413) (lf 131954482479132) (lf 13221601413) (lf 13221601413)) (node (lf 64325255864341) (lf 963865983540641816) (lf 64325255864341) (lf 64325255864341)) (node (lf 68725718491165) (lf 1117005965339246668) (lf 68725718491165) (lf 68725718491165)) (node (lf 1056863) (lf 7748380189865518874644) (lf 1056863) (lf 1056863))) (node (node (lf 927837190347636870) (lf 900827140072210486) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 33538661785629) (lf 98961147199516) (lf 33538661785629) (lf 33538661785629)) (node (lf 8121032805) (lf 945837291984273428) (lf 8121032805) (lf 8121032805)) (node (lf 3408159) (lf 129754318340146) (lf 3408159) (lf 3408159))) (node (node (lf 14698373275) (lf 136352529055840) (lf 14698373275) (lf 14698373275)) (node (lf 99739700883462732043010058) (lf 9297969755648862617644) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1657395039200723052) (lf 7231754255613330292744) (lf 1657395039200723052) (lf 1657395039200723052)) (node (lf 3391835) (lf 8117450199120411656248) (lf 3391835) (lf 3391835))) (node (node (lf 90068884478223274941366282) (lf 100062001020944) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 64327135043605) (lf 1116988373153349678) (lf 64327135043605) (lf 64327135043605)) (node (lf 9150697582724241866934) (lf 7453151215494289850380) (lf 9150697582724241866934) (lf 9150697582724241866934)) (lf 100066497314832))) (node (node (node (lf 40133852209159) (lf 927848737165393964) (lf 40133852209159) (lf 40133852209159)) (node (lf 135802102669491) (lf 100060658843672) (lf 135802102669491) (lf 135802102669491)) (node (lf 1585320401457348640) (lf 1135039055815114828) (lf 1585320401457348640) (lf 1585320401457348640)) (node (lf 1153058960071049438) (lf 7748515297854340235284) (lf 1153058960071049438) (lf 1153058960071049438))) (node (node (lf 12013723795) (lf 963877535123947578) (lf 12013723795) (lf 12013723795)) (node (lf 1614019) (lf 109956800512028) (lf 1614019) (lf 1614019)) (node (lf 16846250155) (lf 15838576735) (lf 16846250155) (lf 16846250155)) (node (lf 3227955) (lf 15838576700) (lf 3227955) (lf 3227955))) (node (node (lf 270351) (lf 119852807421968) (lf 270351) (lf 270351)) (node (lf 59929625468997) (lf 94563637755948) (lf 59929625468997) (lf 59929625468997)) (node (lf 16577896691) (lf 93467615510536) (lf 16577896691) (lf 16577896691)) (node (lf 3309923) (lf 129749620686908) (lf 3309923) (lf 3309923))) (node (node (lf 59927477723149) (lf 113256140750864) (lf 59927477723149) (lf 59927477723149)) (node (lf 9076798002144061571222) (lf 1080962874132234292) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 141303956054201) (lf 8707610877302113878028) (lf 141303956054201) (lf 141303956054201)) (lf 2349039640))) (node (node (node (lf 11476770955) (lf 819750800632234030) (lf 11476770955) (lf 11476770955)) (node (lf 8120639543) (lf 131948912214040) (lf 8120639543) (lf 8120639543)) (node (lf 1892515) (lf 1135043453861691476) (lf 1892515) (lf 1892515)) (node (lf 3219847) (lf 990873288862040084) (lf 3219847) (lf 3219847))) (node (node (lf 12080816274) (lf 10939531340) (lf 12080816274) (lf 12080816274)) (node (lf 1630279) (lf 6443139100) (lf 1630279) (lf 1630279)) (node (lf 139104396091627) (lf 1004413780731969604) (lf 139104396091627) (lf 139104396091627)) (node (lf 3260741) (lf 120959835799626) (lf 3260741) (lf 3260741))) (node (node (lf 1237135) (lf 810742494416699408) (lf 1237135) (lf 1237135)) (node (lf 16174932169) (lf 1116987273641721900) (lf 16174932169) (lf 16174932169)) (node (lf 68727329169461) (lf 7231952413996934955016) (lf 68727329169461) (lf 68727329169461)) (node (lf 3342709) (lf 1098997069488488516) (lf 3342709) (lf 3342709))) (node (node (lf 16040452263) (lf 95660598853656) (lf 16040452263) (lf 16040452263)) (node (lf 121510733439131) (lf 9298276004821570879540) (lf 121510733439131) (lf 121510733439131)) (node (lf 16846315739) (lf 9002893890470824935436) (lf 16846315739) (lf 16846315739)) (lf 10939367448))))))
set_option maxRecDepth 524288 in
private def p24601 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1176227845c88bf113c22f50638332418a82dc45720b50bee16f82fa81ff115c07f5041832e41027dac2df1f69037617280dca0ef063c80d5029899e40a2807c2e3201d3ff61718ffc9faf0b5c7eb42f985be0be217bc04105ed0df622d837c839b06640e641d1833207420e7c199039d103622b840c85eb0b7c17a434d85c60d321a5c2e306950e9e17283a68357065c0d541a7832e069a0d6c1970359074e0cc81d28b4306642d042238336088a113c19b044d06960cb81a486330b8418c43e388b20f8a1f0c45907c108ae0cd822a844b066c1124229833608a20eac19903a90c5e170831686270b84189431585c20c521a7c2e3069d0d46171835087570b941d543db88b20f6a1eec45907b9105622b84148823115c208440f88ae103a209c45708253e360cc8f8c87bf11641ef4ff783363fda83ac0410e3141ce01c904301f541c602a81a8a0df0494836c74d0d571e1c355414f830e02640608165029d1afe35f8170a0d700d4177506981f24094177506788f61662374c7870dd141961778e478e021df271ece3d1c8d418e0fc808303a11b1e80686c6a0c302747de505f895e178a82ec4ff0a0a122a82dc13d01fd41660288059066d0bbe16b82ee9e5311f400d81a89c7f38fc1db83b31cc138fe73883bf1ee50ea617283a89c7b38f471f83bf1e5138f61db83b31c79415e0978152a0a30edc7ba47398cd2114c828838f0e7a1cfc3ce87930e921ce4230815d0791415633484311a7a414e0c4875502a61aee37c86baa0a304d42fa838f07ed413e2fe82aaa09b072c1555039a0723b9c71583b11dd51196227846485f700ec17d4ddd9c823c9c0a38ddc9fc71494291848a9b130624218844f0cd211842e38d4f8e9a1e163c387849a7b113c0c4843108c134e669e8d4f0296053469c4d4f9aae051c6a24d3d9a9e34f40a48d889eb301447f14e0986aa0d8c7044f579d063e141da8fa89e5b0b5c01a80f7204a0bba1d4c56f07513cae33785070c5d391e7238f2d076a3caa72dce5b1eb20ed47ab43a981ce0ea24f4ca8100c627a2825c03d00e7079403950499516018c4fa46d18dee1b4206ec0dd0755411e009801b00d5411601c80fd2087005c035504180a206aa81fc4af0956197a10bc195042d40f617280dd075140ee2fe82ac9b4736ac1d88da2a07340e471883ad1c6940e61dd83b51e113fee3378ffaa06f19c41694fcf85ca0ea236acfcf0da940d605a81f4a06717f41574f8d89c2022c0e94f7b8cc215ec30e452d8a6214b42454e07939a2b7404c8b549c0b38147bd83211ec53816191831f1f1937f67028dfd1bf20d5470c4dfd9c0a381c1a98dfca0630c8c24982ee9c0f0d64702ce071c0a0d7c6fa502f8caa193c2f3502d8cc618727c1c35b06ae3e0a815c033204d40a60c9807b0381409e24b82f08e031d1c38046a38e8e1a8a812c7030d4b1bdc352502386be0d846a4468f89621a3a810c0f502a5407e3388632a03b147416680b503e5406e227866b08c5406624a861309f5405e056866d0cbd405603d81be8dbb1e3436e50138916162428542578596095a808c02f05d9403e040834ca01b1e7436a500b889e118c0a890098e96401e3c986b2815b17e42fb848a815302a400680ac8353065c0d4468f832e1a3a802c165018d267e4cf82071315400e09883f8a00314742a04fff8a3a067c0fa4ffd81020d423a8c7530ea13fee291865e9ff3115c303865e9fef15bc07382269feb157c24585af0b393fce01b80a48bd317f432f45e58bd219442f24ff18e6e1e743534fef8cf61bea7f6c611077a16127f5c037014d3fa617684fb1fcf1bf43b2c7810ec93f9629b820e9fb7184c2c246cb9fb61b2a7f1c03900d53f8601e80a49fbf00dc03646858d0a1dec2c24fdd8b7a046413747118e223f6e3c686fa9fb30054006806c9faf126401a83bf05e13f561db80d101f10f7e2de811907bd3f460c4817108c21af43ce874885f300fc17c44fd821e169409485cf020b1abc3a9878881ff17ec208407f820a003c07f407380fe028a038c073001601c227cc2e31fa1119e27e846709f13f4e06b80fa9fa31384045834e81b3181415540d781b2035c0c04ea988b614cc1be463783b63aa231ac6350c9e18da7a2c19b048e3d12386c7470e190bde16f82f69f9f1e743b547058f1a1c4233dc67b0e093f3606d81009d4b132c2648ea49f971e3436542f7865e0bda396c6850e593f2625183049f8f037407e4707803a03f2370c6850dc119fe33f87069f8b0b7c17b4fc385be0bea17ec2df05f93f0627d8fbf8e221e343b1471985be127c17e46898d121c6236fc6df0d9b1e043664fbd831a113c03184631f77032c7dcc74f0d331dc434c45138226045c01345118a2611c4288478f816a032227ac4f5013a0da2347c059035505b60b681650bde0a7c30f86ef0f3a1e3a346c51d0cd6114405a818f08c61d243a7868f0d1a1cf434c876f07f2031c1ae853e8b43020c0fc81d481830264060459b8b4211cc2cd4f4581b615941134f3b9e763cfc1ab8f449e770d6c1b08f3a9e8f3ee47a383631e753ee61ae83571e81366618e83231b3108ce7dc8fbb04663b827dccfb9047a08bc760423384663ac27ddcec31f733b4c11b8eae9f6f015402b81809f6b00fc17e4fb3807a040a7d8cfb11f6600ac6db4fb39a963ec601680311a75) (q (ReplayFast.packedGroup 6 0x10bc5f05013830e1a6c35c9012a22f026c88b5119830e19ac2188be0a22f061c7e8cfd1222b3ee406350e38cd6063c8715113831e42ee85d80c8a063113c087903108c9444634f86ab02411c8e39181390445443e24d85988e473fdc3918224a21b06247e8510b8bda187a884c6af0dd5441e8838b0f087e3162883c43708662bba391c56d08210dbe1b787230e9d441606d8222a20704641f05081a0f2420430e50838cca420a805c1110b56402a880c6ab0d3d42ae27890aaa1ff06d42a04bfb80c62fea87ec6bb0c39118e21b8462826704cc14e50fb8d0e1b3a0e3c605038e0aba87cc04f00d543de8409078a1eb00ec7e24bfb831203c45fd8d3ca1e711c4240859ca1e31cec3a645f98bf2074a877c0f102a143b67dc90daa1d71cfc3a550e98316439e03180c8a1cb02dc06350e38a3602dc3ba473789de2972085c7370e921192084c10b0212085c3708682a1a704bc15e90d2a1c3043409447a580c61e92390c73f0e411dae3b5853ea1bf13140339086a1bb04a480ed0bf01912ffe2328bfba0da04aa59ec51d016a1d243a7900d0d321dbc80e8b3d018d1a3609a85f50d191d9e32886550c651a46348876697ef07540f54be1a1ae41da5e9c5b50cbd2f3619d8b8f8a420dba2b4c5690cbd2cf60ee853e959718141574a5d816a14743ba49b993722b2c5f0809b17ee10d452e8bfb0aa215240c3820b041a2e3c59e80b5018e1a4c34c900d0e9e3f4483c8bff0c7a07cc3bd81bb037a067c5e98bcd0bfa40cc155817302fa40dc12f865e94bb026c21a866b1f7a297228fc2bd0a3d436e05a80c6a1b3199483c50d78e9e1dbc34c8749201a02d428e90010ef606cc06450d5882e407a869c5ef053d434624f8fc28e1f1c3c3a750cf837a0a7a866c0650191432e84a853ea193063c03290c788ca43168368128a18700fc7e250c1825242fe3558696a17b019406590bb9f72119285cd00d0d25428e2fa833b07f13f2e34e80c68f4710dc2d447998c0e10522d4c189013241dc851874f02ca1a64063451f8bde04bc16484370cca062422787490e961bbc8038777053e0a740a981550c3e18743d180750996155c067809b09ee1d8c7e586dd0d8606fc10b85a90a3e1d6235fd0070d7d1aee35d8798a16f04d41fc50b580a206a2859c49d05e942c60878128a15f12c418c50a38312428a855c663215641da209c13f0c0e104a856c0f102a5150e32d83e08a7b150c31e853ca1571d2c3a787770ede42a630f86430a7d429e0de81f2a14b1d4423250a3a0ee40240aa50a18ea21b6284fc699019142760978154a137055484cd00920f1425e2fd8412a12b423c2325093826217b41c783f6a123146c2a0508f8ea21dca846c71f0d25422e2629000a11314840fa508781921a742a050858e5a1bfa841d0790c3e42063bb874aa0ff41dc7dc80c88f4b043c3d2507d8ea241e281ac7010d7940c63458748a057018c04c80ca9f77063c04e8fbb20f1013e026804f0301409e34386bca02b05a40645013a00a0552808cfbb20ed402e0b8875c8eeb031c29f869d8d3a1dd2801c03701463fee00a806a9fdb0c2c1f047258bda1c927f4c0b701913f463328fc9886e41e27c1cd4b076e35da379c6f30ea91e9e073856f0451040e005801702051e9635581288f47187424a861e8f43126c809479f889e3f423cec2d71fd11a3620d868c8e73169439c479b8312402a230c66908c11e4e24a8fec8183061c060479186ba3e0a3c6c36320551e1e01790308f0317e47fd477b859a40d23b8c2d7204d1d4e16b90108e8f133c80a472588a2400a37cc2d91f9107ce16681f28383064c0e041c38326070a0dfc193037d0d1616d834486030b64180430785b20c1a12cc2cb04b107d616681f486830b6c1a041f1859a07c210cc19504310bb616b82ec85d70b5c17542f185ae0bc21cfc2dd073d0c0e16c8302860b0b64182430985b20c221cdc2dd07350e8e16e83a2873b0b741ce43f588a20fd21fcc45107f10dbe22a836e8d671be435940d58df20352379c6f90de51bb637c86ec8db71be436d46c98df21b2234ec6f90d3905c63a981708d731d4c35c46f78ea61c9234dc7530d351abe3a986ae80131bdc00446f58dee1bd2348c6f70d211b9637b86e48d0f1d1c343472f8e8e1cba3b7c7710edd1c8e3b887228e1f1dc4387455d8f0e157239ac7870e691cee3c3873a8eef1e4c3c8473f8f261cfa399c7930e651c763c9871c8da71e4c36947598f3a1d62345c79d0d151cf63ce873c8e6f1e7439b471f8f3a1c7a377c79d0ddd1b9e3ce86e68ed31da43bd47458ed21d123a1c7810e851c563c087148d871e3436146798f1a19e2393c78d0e4d19363d1864c8ec31e9c326475f8f3e19323aec7a50c991d6e3d0864c8eb31e6c326455d8eee1572236c75d08d91d5e3ad846c8d8b1d6423646c38eae11b2360c76108d91af63af846c82e31b0c0b846b38d8a05c234fc6c102e11a2e35e817081ab1a7c06a40098d160022343c68700111a0e34180088d031a04004467d8cfa002233cc6790011118e0c4844f08c61d2c3c986b3025e054c3c885ef0c3a1d243ce86ef04720a7283dc04105f90a76164829c853f0b2414f43f788a20fda1e4c45307910f3622983cc8797114c1e5437188aa0dc219fc2db067d0d0e16d8342867b0b6c19e43a185ba0e8283cc44f08c1) (ReplayFast.packedGroup 6 0xf1602c90ae873f113c217857908c2353c2e54343941e44bc50843418ce6179a183c66f0bd10bce6b082391a9505b62fd840c828b135c287414383ee447a07bc54f0a1d024e26a834e808b13841a84007807e00ec020849f093a0bcc0228f83001600340148007076e376c005800d0052001c1d883b71e423c8c78e8f170126077c770409399c611c4246846f01ee3c141a88401036a06cc76980931d3903de1c1844d06da182c7e040079c6e352c238848d08de36dc0038e3b08e211bc1d78e2f1c6638d41a88401196e06d40d98e271c42024e0d581a903fe098c32f85df07d9017e1f685b107cd001e71c82dd09920d7471d8555075e38d402f87170e0a1a2438a872d012638b418c83c50ec60d7426482dd000e1af42528e2101ee13ec08ec60b089903de0eb81dd1c4607dc0e84007800e0e8c1f784430c1638a40ef84fa8127128c19088ed0ead017e1ae84c900ee0b74024834306da0e3c1ca83171c5a128c1908047060e23b433e4045801a002c8d480451a9636dc71c8471091a11bc16e8e3b0aaa024c71683170632467c1b683c51c5e13241ae8049185223dc38b86890ed21cb435e839b09720fbc1f8858100be38d2049c55505ba128c19088ef18520d747178351069e0fbc1b681450e1619fc3b4872d0d8a0e6c27583c50b024694719404980ee13248d54045891a00a4006800b008a01246ba8d3b22da359202fc60b08950126246846f00be1b042aa80d108e2123423782dd009204740ca823901ee1a8c3978fd502923bd419080471852024c343411d88e211bc08e87290e5619fc38a814306ba3adc1a7837306da3ad40a2c4a30642011c182414388de30a41908eb5062e467c1b68eb700ee13241a0411d873e0e841e283ef06320d4475a86e51d6d03de3be85550b06170402485850c161e4c06882dd023a1cb407b844d1d7503de0ca80f6823b0e7c1d08ef5078a0fbc17f83ea81ef12ec263846d09d630a2024c55501a20b7466f8cdd1d7e08e4371821704321d1c3be85850b0619842f785c10b863bcc39886a51faa03dc0a381450286052408e861f0f2a1e5c374817102da01242e282588e8f1554068872f073e469c78a46e38aaa1b8c36e872f0ef2160c2e08ef28d8311bc0da81b30e8e3b443608e9a8e8f06cc0da855501a211c4246846f22da46b477c8e8d04b606a476381ed03ee0c648cf8e9f078a3b240c981dd0e8e0e7c39786cea35b11bc0d58e8ca2db09047ed81470efa1a8c7ea4ef98642011c614835d1df20d441a783ef06da0e848b686f89df33b2412d8e909deb0e7c1d083c507de0c642228ef49de71554068839f07420f141f7831907d70d441f58f151dfa3bcc372c35d064230a202fc05f036a06cc6e58dc50d83096c0d542538bfa18ba02fc05f0472372202fc55501a20b740d98dc51b9237640d581a9032a094c0fb82171b8e1b7437284cb0ef21b0425d8582808b376c7918d771e2e0344239847108de00a4007800d001601141ae8f0506a20d3c8cf83ef06da3be42518321008e0c14385872d234e0e72022c0d105ba30a447b83211df20c5c18c837306da0f14782807709920d0438d87170d4a0024396804500be0e7c74e80f70ab63b04116822704b63b4c11d8ee0a3570d741a051a99c6e3c847898f1f091a46a41208edca353155406891a7073e1c9c3bc85850f26182c2268f18a34f0f141f351a58b820faa8d1c36305d946862ca862ea26316f4898519f88e211bc1b98317233b00541a74fc180ee13241ae8fc1068107160e2813b05514476123911ca337158c1fd80dca333126c2cf40798bba166a024c19100f2012400451978902165a8cac33500e11a8633c86a0a2d300dc8b44fdb876e15547ed5193801e0074052519180a2460a8c7c5631f9d463624081d48e1b1c3435e518b8d0a1c2a34fc6e90d3d462623c850aa30f126c2cb84810a15461606d822aa30700e419a806ca3030414092514da29a1b543bd517f893618b42cb517d87f60e9a8bdc4810b3145e6112822308f645de00b81aca2eb138404581d4a2e7003c17e517188f20d3a852d0a50dd545be00582fca2db1cb4385467d8cfe19f28b5c4b100b206b28b4c06d22cf005405251658b220fb2180c4a306013ff61fd8ffca2c70cbc17a5161893e0bee19882faa2bf014c036515d893e3ed28adc5630b2d4566073856f04551d8626a850a8db71b6c3b051578aca08928aac62d0b35454e19084a3008e0c1a8a8c56301b9453e02881a4a29b147429f514b859217bc3ac45698ada15a28a4c5ef0c3d2e3e05c8b8e86df063c05b836f08c9451e09f8607082142063329080a28b04bc2f7829ca1cb063c8725143831e11928a0c5ab0222096289fc43702a944f608785a5079144ee10891398ae6093a89bc74d0e9e1e143b785cf0c8e14ea376c6ed0ea93e6e1408f9aa26b0a0408685a704b13d3e2618f4ea267052c0a68dc0a123130c848513182320f8a897c41d142944b60c68128a25716942e54f9b821a4482072cdfd0f223dac1b18f9a81c3039407081809c273e5c70983571ef92c2e219843508362c2a894d06d0241449e19890f4a24b00e407e5123886610d42168b04980b04340878c04a24319a4863c18d218d438603290e0a20b08b48828232a23f135c0e8511d8aca167239bc1870cc6026c39b476b8eb21daa88dc663031e))) (q (ReplayFast.packedGroup 6 0x12c18451c5831e471235cc6b902ad4966008801f0149459e0059166a43305d413850f78cae196c90c4c8d825e3ad2387c43721ed0c963878324990f321c6465107831a4742646d1071919321e8838c61220e321a92bc3571ccd49562779082a4a715941134f5d9eba3d541918d86a4a312a418945d1a4461742927c4d9069d4936005800d017d492e50880f514b149260bc826ea44304649108272815700f438380aaa4830a0492052478862482a870c41f02621e7a84cc43721324382922c4db039d48961439224a4831984920524389e213cc5f15241830a03c42bc923aa0ab41bc0b180f120a944268849140a47f067c8a05109a21244b2372c6650dc92c7e05a8b1ea47b11ec2408534a47704342d3918090d30b94170913110d10456137826d022a06a291cc13b03a1472633280ef086e472291bc74d20f1054e21e8152a46b0cac1f14f7b8cc206247bd5021825e0ad481046e5831a03cc21786e4a0db41b483c439f831a0e7a919c21b055948c66a785cc9ef70b0c7bd51c9830a41e43a6874b0d56401c8e481249ef710dc2bd8f7b20f148be32b86530c5d48b6268850e8a5714bc295421f843e0ab2915c43101e2117c914d06d0245489e009802101554896079857d2301488e17282e107b548860cd82e50ade122a3f6c7e90fda122a43cc87510f2122a438c86f10e2122a90fc2411e2d41be0c680f120de34f277bcef7063e3bb2095c0f30255487607984c30cce04ae2be812aa43746ec50c8a2501ea27f22e8c51307c117362e8863b0b993dee3a6874b0f0a1ddc2e586411ef53ad675a845ea3eb0f848fa83daa147020c0e84bcd98c215f45f14721a1461c845e65219882a05e41f1516d821a45b290bc0f301e22aaa75bc18d021a482a35dc12f200e3ada0a9c61d0d76054a90ac57f137143de87b9148a3c3027c8f0521381e2055a8c0d1810b95484685f8126a41f19a4232520d81362a62905d06f08bd482608c8272a40f1984095520582220f22901d20524062b22902c0ef01e22fa2901c0f3160146ee90191bb1529480e07780f1166548060318f9aa0a7414c83c51ff851e178a75ad0091d6947f633591f2a3f719942179078a3f33fc409451b1831a46c28fbc10d050247648db51f582260eaa8f9c10d218d47c610d903aa3db027c21a91eca3df04348d251ed8312427615c909ca3d719a470251e98b4a0f2a702c18d1c09479e3358464a3cb043409251e38cd61172852c6e904b1381685291349b3338146cc4ee386460c8477151e181de055a8efc0d7023547762d382810b9d46c633591b108c9476e1858534a3b3041409451d78cd6431a7a3cf471bda37941aa8de6894f36cc6cf835d1a8d0c262538308a3ab0d543b851d3827e04dc1d551d18cd2473e09481050b95473608c82709f1f36cc7c3831f1f1d472e7dc80c282b71b9c12c415981de04820abc15702b605628d0c6570ca64682095c5d10f121abc093c12b02ba049a8e4c16302a50ade33282b6a38f3bbc6ec83571e054716334872aa36b0e3c0854db5a36a3c0c77783531e35016602c81a885e70bcc6bb4cdd8af633726cccdad1b3236426cecd9d1b6a0c746cb4e8584e60a4a732ce65225e3a128e1c6692383063423251bf9fce1dc2387c70f08c900b60168d669ecb0c841918f64a37b2ccc5bb857b16e91cae3958464a37703cc54f51b98bba0fb28dbc5a70b9d46d68da8eeb06b23b928dac35506be3bfa8d9cd4f08c946c63a7876f0a753e7e7cf8ee506ba373a7cfc36306aa3742350c6a101f13e2e2bf857d1709387e7c58f9f06ae387a8d7c10f218d46b60298316a35700540e8514d802e08aa5ffc18d17fd40c60c69030a17b062c85e502b830e40aa3cec4970f393f6e1208fda873f19841cf513f8a3a4532870c189227d118e0c590e0856f0adc23150af831242ba7eac18f1fa93b1e20f8ec68d4700cc3514e2d892638b2215c03308552f3605c8bcca14704d485147a3858a1e8a849c4252125118622784609fff0b347ff514583ba46aa3bec43b0ef9413615e91448c0b1814826478d85ae1e323c3c2d70f0d46ae03a84cb037d46a61fd8350a20716f488151a78aca09142ce51a58b4e095a8b6c06904fa44b289ece33046a3ae2897c3b9077e39fa88fc569045144060cb82e1096202b2857c41f20f140462188e768a5714ac2454fd5816a445483b4f8389e2198c29f4371816e146c1b84f058aca165a77cc08908060d4277ac66d0bc13bce20d90769d93018c4c44ec782623ad275bc18902a53ad60c481549c5f19a4895410b8cd20634085913c9c5b0c74835446d88da2bfa6dbc051006e01aa68dc24900fd338e0c79010990f106c6434cdd8afa31f265bc271044d19e62d38758873319e41cc86c2950f115c2224a0f8e62346a47bc6a7025123be880812291db02dc889479581b608a23c9c66b0ec6117a3bec457084a10c46294763a11e14fa3a3c56501b6091c114473188b20cbc1f3472f831a19a483c872b9a9e173a372d06f20f11b8e14484fc8d0b1a1437f46c197ba2afc20f8bda8d4b127483d46a386ae0bc230fc565045117a622b845b069a0d2c006847105f910ae1b082f086870d0c2158a85086e2a1a215c41f08562a322e1c1890b0312e483c44eb81a2155481344b9a11e1502252c4d5069511b6582841d15f90fae303813f055d) (q (ReplayFast.packedGroup 6 0x3f2c5128a0b14fa13cc21a84c326214c764ad8a0b1f96289404c818714fa483c3a7869921b64c6e1058a3ca63306bc0d985ce9f974c5c33384c312b6282c0c38207147a02d4537809b1f96400298bc20d14fd087e300821ea62b17f480f509b8cea426a989c46f08f6167a8d5c1a7034a11e48d55311a11e41da987c54f0a2141f6335907ca61b10d453750b9833e02d428e877b21720322985c28b23994c2614885910bc94c1e14785b30bcd394628e84b98cd612e495b4d979b2e3942961c283051226e25e6d2c3242a2f32400c0e722610cce19990f48fff20043ff8026a60b196c94a8270a60713541a851dfa3be0602955c65507c546de0ef8dca9e67120c23a850a8f070664955472ba20601648e6415d8b6609ba050c19f165100c601881470141056e33484c704fe067c8db872b0f0605740ad4e4d95ca313421b8c46874303441db85550741392e7998e4d0766392a799c3bf076a3cca980c49d0ec14bfe2d883daa1370a4416945318a62197a09ec189213504e609e8138a5b700dc96d4cf5810a0d3a65cccfd19ea0eec65c52fd86524bca97dc49b0a154bde09f860307524bda97cc13f25ef181c15652f59a520ed468350fd8b620f947f650ad887a43f485652f3893e0bd2972c2e309364b9209cc139004d4bc601c8fc68f3317ec20a4603827e1e622ffc5ff0c06122a977c3cf1975421624c9084a5db004401180fc8e0f003438352eb88aa113c631400388aa114400152e9877234aa973c3bd19814b9626a848aa5af00cc96b871105d9133e22a845100f6133c1a252e388f2143a970c3cf1a2d0cfe00b80fc80071c2433d87150df60cfc00182eca5af115422892d6a5bf0ee4220c451089e1102842c3b305de421496ec45108a615541cd52db8102009a96cc45108a60ecc2aa92d90ee111063088440a5b342141cd433d88aa1144264833c860311542298300a5af01dc19f52d588a2114c068839ca5a7011c18143cba3ce43c41e546f781721bda968c5890b1e14aa967c5b30cbd1b8e0c580630dc501160458044a41b16c42f14fb79f6e06b2061c16901853bde04e920c9dc74b3c7718ef69357293c03189aaa59f35cc6b3831d1ad14b360348067129d4b2e2dc83e0a59315a41124e679d02399c1a98e6ea42b15e490a45678ad6159c32f52c78b6a197c2b583e2a58b0ebc7734f0987663c22961cc4d17ae15ec62552c1830a061c4ab49cd94d6018c4e645618ac2157c32f52bf830e0b1404c8154a11302e484445218a42067c3bd4ff181e204947f883c8a57b16bc2d6848aa4b7140c92d505d8ce641742d685890bc547a608791e8a577425480051f58bf617dc32a83e51dea163c8fa830f01594ae6338829124714ade3359142a56b0d241be46d58986199c05a90010daa3ffa8afc32d22bd4ace33391430e9a1d3c3c2876f0b8e191c2a052b18b123bd2957c19f04b14ab62d883e0a1bf147405a90de895b12b432f52ab832e0812954cf8d040949b6333926c8def14845c786f703e91b6e22a82cd0a421b6c0fa51978936465c28648578ac60e9a42ac85510ae009a211c4230af23d5a953c0411f894a9626e834aa54717343c4875123851bde37b86d8a543079c0a245c38cd6170a94fc4c50a793f6e24a8fda8e73106439c52658a8a49928f7c28123dd47362de91cc80b312c402c439985ba0e62084c10d021149c693891e6a53b3c4c0d88e94a5373de470783571f2948a60c69228a5333b7c0eec1dd03be076c6e341dd83ba3732910d22107bd4a5e1859102a52b014479e529388821d0e3a186fca50310a421a8c709d0f37140ec8e86a0cb41949408e3aa0cb0ecc1df8e308b0f126401a83bf20ca161a941d2831e294a4669c814d1d2d4a3e0a38e368ec719ac3b191e2a51b3a446b8528b9e523a2a944c4ab034d4a1e1f68d98a48f44c41f44ea1831203c492341dd83ba077c750528586c61e72941cea703ba3752729ce531ae914d625483790a6949a62619268a4170634905505ba0b6024a932c49d24593a5e6eb81b31b893a4678c81b31d2d38d67848e35076e3c7272bcf0103663a42729ce9b03663c7a728ce511cae0ecc7294f2d81a20ed47964e9984a249941264e8b9d1635cc6ae81b11ac53a2e74581b5035e3a62745ce8b03663b3a7a4c49709263c7a79ec4ab035136a628491a09b2f365c1df83b51e91365e7a183b71e79356e6cb8d511aa60ecc6ad4d979b2e0efc1da8da89b2f365c1db8d8ea5030ed4787527f9dda3a3c0d98d66a4fb15542c2527b9aca3b740d98e8ca4f33b9c71583b71de13ad621a81891d6949de07e824ea4eb16542c68fe28b0319ac2c04eab9d5606cc74340e78ade039a939c6570ca618ca938c66b097137860de8de0991b06246464c45883e3112937c0f1030a48ee140923aa4db13042a0526b9ce60ecc7315267a4ce0fa2934d1e3211f423c29e5267a1ee1112932c0db01f9432e33590caa02303c48085263830a43ba91cc5910bc5476e827923920751bce88686f321a5420625491da9c5f19a48d98e2e9bfb063c93147918af210bc84040e59bfa03943c8836506c23dba931c09b086a426a8ecc7a7226144ae08791d9225542b621e90ac9f9319847e4526186160f8a92fc38f1ce14976268850aa4b7142424546198eee18628e5d1cb20f1039e07383aaa493086c92482ac8613) (ReplayFast.packedGroup 6 0x2444489890d089e1ce420c85f5273a11742d387510eba1474877888a86df24143ed88a106de120c23a848708fa21e449f818f124a10b4106894527061e4a450c93f120a2494216818f08be1d3c34c809d21b6228473f90e512290dbe3ed836f128a121c23a848308fa21e44798209114123ce1b78945127e2414492842d031e117c3a786990e921c7c16f82e105c602d406480c706c60d747b08b8f122a3db41bf832111e5103617182e5089a10321b7c93f0cd64e0c4828925085a063c22f874f0d324e8c4508e7f122a0dbc1ae90e4a74719ac0c78be0a38b131c13f91c4a7430b7c17180e5120142be33490aea3170b241668884905702dc05a882b1cfe206237cc49123161be26fecdfd013608ec3cd51e1857e47829cfc18503161eba9b6c2e105ca16942d3936c9217200c087890aa05302dc05a90288ff70b8c17287faa0af0af482b539d85c20b94461913112154da617082e526d1224e17082e5110244c4449539b82e60aba9ccc2e105ca16942d3935ca72f0aa415581730c9e0b4a9cac2090fe924a649491311191186630c874aa72717f4318507da0fa1dca36fc55b0dbd4e2e28d851d2053244473f889891eb02dc05a88f49f27062c7b9c0632171380670083630a9e3e4a730c2271d81354e04d8fd49aa3009400d802100261ffa392c33b0e4905f60be865e87e30b7c17283f11aa60ec41dd8f7287e30b7c17182e51cc239ac7388e7707e20eb46a8426d8b6609b236fc0d3052e086436f90288747114c22883a2a537002438d83449aa324649ab8d51124d384e2a7850a9bef384c9c58f6906ba37da701d29b1c063da41ad8df6a723008400980a4a7170d549c5538fa08e4e1a9c6cefd06ae3752701c35306c2380a9c5c3631c0513de264835509ed29f610d826d04d6195453e53898cd602643cd4e959d2a35ba9c3cd6f21de3ca474ace9503663c4a9c2c51d0a3623d64448e7f11e94e0e28e851b122a39fc450534f82f64d3a9c0c5b324320b4a9bfc18b10153e9616f82e51cfb38fc7bf8e7d076a3e929bec09d01891e6617182e50f314dee0c780c6a6f302d49bbc18f222b445483c50eb8a9e07aa849c4370312199484990eb20f1421e3339086a6eb1a643a79078a10f02dc28d84c3210d4dce13181aaa6e3063c3c950ef9cfe201e10583868ff7201c30187fa8d7f061c48888e51016247422a80b7059204bc9b786bf21dd4dbe17082e5021a043c9b6c8cd226224b29b5c8fb150644c4460514989e245229b4c7c122621f3a9b3c4c30b854d960b982d2a6c71ba489a5361a6c224fc3358944a6c3199c334893aa6bf394c454d28d0c2e49ea3fbc8a511521fdc05b8a82a6bb20848988834a6b7199c9acc4c30dc54d5e17182e502d94d5628d90caa6a7443415b851e9aa3354421e843712393546418842f1075209e4188d51104d488e1f285b124454d4607a857f02a53e9e15e91489f43026c6714e7f8a660b8417180bd06f936967d383b51cfd363e17082e30a4e0df231bcedb0c6e3c6a6a9c2df05ca3e847bc83b51ced35463f2831b00360b7c00987af00da01946a98d511b260ed46ab4d5187620eb46a84d5385be0b946a98da50776363a9a7c2e105c6145428d837d12114d3616f82e301ca23e29a5d34914a54d1617082e3016a02dc9a2534985c20b94086810f122d3aa605e8ea8a68f086c0ae4917918a44c448b534592123aa444743a78ad60e9a9a1c4ef0f25471e0c68fc90dda47ba7cfcf9f238d4d0621e8aeaa67f126c2874ec19d8238ec11b8e249d8308d41208ec0a67b197c20292a4a67718ac312865e81270dcc049415b8b4e056a09ec12f086a0ae404f813c864b131c1924afd883610d42168afca10710dc0c490828c130ff430444d189a2134c32f5339821a0a048965221861e16f49105337a406284c07a8a5aa66b19b42f34a81950238ca999c593094145ee238917aa6633ba478383b51c654cbe2b183aaa65b196c32985e69e933d24777848f1dd94cae2c4858f09154ca678985c51e2d4c1e33a9306a64f16c42de829284a719c412953259c6e08d475e52bb83da0162907c62d25f547e608791f923d1001e7e2800705e9438e09890e2a413131433592ba8d8b063c90746878d0e019c034894a8d0f260c0318a1e894716f49044391808e128c16e802b091e064c03a84cb0d8a1af433f86870722454a77bcef713054c8e1b98382a6430ab48ba52a58ace0eaa8cfc40125493f0e2018444862f467c1b98fc3001600348b88316a63f0dcc18b531b8ac64c5e1fd83aa8d3f043434f91eea61b061c04d8a5c82ab04bc15e8154a3b347647ee50e38312107c80d90eb07ed2f4e23884810b3d10ae1dc842a88b311645e94fe58ad208aa7e5c43b2041057e239850a819707f40d440c5818a057c0654a83859604343594a819e220ef478b4a7d82f20ab2399d07907861ccc3a54a7988360cec1fcd07921d60fe2529ca5314fe4c6c53c895b15022894505809914fa061c86d86990e9e117a53cca7914f92a0698b8a5394fa256c505818714a6289453c901b0cd6081c86b8a3c94f34c345054a5394a6075c7f24a5392b6282c5298a830f4629f2529ca7d12b6282c04c8fcb1502061c53784f3086a406c87187930b521d2c53c8515057e1c7405e8a5306d24ae4984833900be4c76195837c9f9729bc4ad931d14fe)))) (q (q (ReplayFast.packedGroup 6 0x4c07e882681cb2404052c0e5026a0cec072848708ea02942cb844d0be9029619d80a501ca029c17182e5084e17d41cf82090896214a104c0a7014a0cec213836f07e623941c8840d11b61d2438f8209171e22121cfc2df05c6075c1cf92271bea3d4c16f82e303be153c7b7439f83ae0b8c172839f244e38021cfc1d705be0b8c1d992270a9e0e7a2fac2df05c60b947b58f9107663e72213c33b05c63bfc19d82df05c6109c772444b8c061112213c62d06760b8c781836306760b8c9c88dd08677039419d8135882e04d49ab844a8677029c17182e50676180c472839111b60b941718603014e20941b7866908ba1d3c34c842701361f12213d0e50f890fce2fe8f2a8723029473f80a706de1f144428871041a214a19dc0a5014e1d7c1c8880306761fea1c8c36f014a1d7c1f980e50722109c19d91b52739109e17082e50bea23221f9c931067624421c8c36f0b4e19a422e8f9b1c0a1d343c29318814b0e4449d839105ca0b8c05388e90c0624d441f813101ca10841b7802105be004c3348445014a1f641f9809b1bf20ed43cd4391814e0b8c1728391082e1114301882511ca109c4428e7f070d109e1b7851d26cd0e461c88f33084d112e3468439108910a679d8dea872311d41c885fd08524a84827903302e619c481b91a70c6110a698a8391a6ae029c4708391084f0b7c1718db48723039421084750906139428781e907220fce16f82e305ca3e447ba83571c150e46072842106de199c05382e3071e109c16585a71dfe11441f9833b11b639fc1c88884884f0b8417288df226222f2211c6550c6104d62168421126103962118135124e0b9417180a711ba180c48c82df106210a448e844503120394491847509ca4a843c9934f2065108e1b790ef111e1f34106886510e2247209ac0a711ba0dbc330844b05ca0b8c3018919084e17b42288135123a20c485787490e961cf43bb8725221624241628e7f10ca223c16684230eb1112e17282e30c06182c16f84e5088603969c880e4884714741068922872314743b540a7814e0e44418439f9c3e38247b8835d1bfd029e1cf842308720dbc2bc848708ea029c2cb802505be004c172844b01fa3d5a225c0a708990e7e211836f05c20b9447c8901089644c432680250036008400982e105ca44c446087ff05020e7a2fad13108970fa49c74423814e0e44422440d8cd211721c8c48708ea029c2cb836f004a0b7c00982e5081a112c1c885f511fa23e407e84228beb0e4415e85ef014e1034225868d090e11d42cb836f0bea0e4415e836f0cc217bc097891d03121c3c84c84e5011a19e22fac66105be0b8c17285791f3a3ea47c2861d06ae0ed435c87968723029c20680210026241c49b85f5072202942a786788d1b1a3421f843b124d1a36483843d11f11036053840d0bd6029c23a80210906004c0528e130cf3029c226836f05be0b8c9d0934d01ca062448382bd0f21029e0539357082e1e6409682c906de19e441d87af0cd2063c83c875510561f9422782e105ca40c4541935c8cf3008405380130f3204b4164836f004a006c33c868d12021f2c33481891a7a23d43aa87ff089e0b84172903126d51a360539357082e1e640bd829506de1afc33493611b1e1a3235fc6bf004a0b94053801301fa19e49ab84170f3205ec0b985fb08ae0a541b7848705c20b8c33882d304ea0a2c1159047270e499c1be865f0d1a168c69e874d0f0a44e42e546bf804a0b94053801301fa19e49ab84170f3205ec096829506de121c23a82e105c616747d2926707d20df4898868d089e19a40c48d3d0e961d548038fcb0fee1ef2346c7d501361afa33cc0a726ae105c3cc817b025a0b241b7891d0f9a4d14334934b0f3d056e333930c826b0dbc17082e50d19029e1b78679014e24c409a820d10d904d647e87d110e243bc44a40a78e420dbc33c90ef0fb61ce4010820d026a17d400980a7112619a4012801b0042004c42e88490f6621a40c7884f14f2056c42f837f10a9224e7948021052a120c0ea82e105ca224c44488fb037a44c444c88c091273ca401082950906075445088930f6e48043fa48a1837a21c49b48899833e3a1c7924871831e1b1404e90ec8fb7008414a848303aa083400988f9111e21940de87cd014e02746e3475f86fe1d7a390c679123a43bc44c8021052a120c0ea89010842121c23a82df08fa004c390891106fe1f54478820d05d221c4053809d1bc11d7e1f6938e8e7f0e3c902468d8b4a169c48b4679a6c20b241b782e105ca0e4447c890112064e1447e87cb0e72113c20c85f520ee19e447d464d8b4e23021c8c36f05c20b9447987db1cfe0e44491893b126a22743ec8739089e04d405a818f125e1b14898875511a22a0c407439191e61f6c73f936105920dbc1c884510bea1a349b6891d11324e2c3ea864d0ebe108405a86990ede1cfc29f90b706ba4dfc063468d826a17d42288e7f26c20b241b782e105c6106c22e87550ea21a343ae85150a3a0df444787b7015e1ce40c7889315061fd2346c5a50b4e224c346936887230b241b782df05c20b8c17289191262225445087d1085a113c22e80b51ca214740c78fd50e921d3c3c9900d0eb21a641ae836303e617cc0648f6107223d9a479c36d070d228617082e50b4a169c4944679a2621d2433c88c08fb74d84164836f1212) (q (ReplayFast.packedGroup 6 0x84c206447d884e0a2c43f87f1021a0a4444f85a704ea103c3da818b00c6474444b44278336109c43e8475a5da092a213c02311060ad440a440f833615cc2078233049a21f2207c27507e215cc01188830336103c43e824f05220a2c074889f10fe1fc40868019033200443da806b00c6048435386e723de0a5c6af41218316018c090440f87e208dc206c7b50336006400887f100d6018c6b043f380d6018c6b243f18032065c1c8c01100d649ea07dc6632291008e0cd8199102a008c15481730556193c16987f1032e05e432a827310fe0e444518291113e490444640238336066482788a3102a21f4161802300221fc407d839f81de38a2012c13f00490e460cd8199209d0e260c48fc88677061482684370de21d4486c42f38caa19449b282ac85cb169c08686ab0dd21e1409291ef0b960b8e074913a85ab174c2ec865e856302047f041a18a8a152c2b041118cb6194c2f040a58b5e12ca036c1b31d2500960cd81990c0e0ac2010c189086a026c8e5401b882a103c2fd844c8027006c00983f110164dbc16a401b8222004e052801b00da00940098021101622cc48e8291107603f482387d501e2018c6a640218042294c9a487cd00c60682010d0ef00420b8c3fa87e522321eaa171c0a505c60a44877904725150b8e010866b0676006c03688ad021e41bc40e42e189320bba16fc66b22250b56010806d0342475c3ea41a1804201b40c581290d5a1aac34c874d0192479c8144191831e297209ac0691ab1006e9c7801b00b6004c0528025045a040424390ef1e523a2c14785dd1cc249ea088c111004219ac3e390ef256e063c86b888680374e3c11690ef1e5204d400d83351d15006e00d8013072104d60528487004a0a3c2ee8227208e0bca088c0210a6e029400d801306360e2473f8f2900de103408887b7098a3a2c6be828f033e1f02088c0210cd601b495b818f0e9e1a6408880c9016a1fd2088c18f00ca405486440218342008409a806d03220cec87787d50f821f3c3db87ab0222067c88441a1832200840d082d50342064419d802100da24bc49d880f0b56044489690ef0d4e227437392ae85ab0cec036837f05aa40a4496880b0222062c86e42d580da063c87782d51116242c40180b5203a44b216ad0ef031e3fa43498699201a1d3c290845f111210b444741a183220cec010813500da234446388cd0ff2043c0c7912d0d5a0dfc34c8fe91185064600d8135002601bc0c88427117d064601081350322004c00d806f08fa06ac8778887033e35720c8c013003601bc9c38021014a0b7c170839f0bba36740d081911ad1068616f8d668323008400d813508fa06ac172831d1afa369c0c881a107660b546d9854f12450b561728da7076615541718d9f093202942e0802505aa0d5426486c30df61de47eb86a30b0635646a3822d1f650e7e0108013003601bc1cf402187e204d423a8021101e018c3ec40218676009400d802100260dfc1f987ff00c61f2a23ac7f900c61f021f9c06d21de0fcc03187cf0faa1f343db818d085a067c22f86ed22810fce40187ab100a202c3fa818f085a1484850845e87e30fc41f987fc85e7009416f801305ca04046ad82f3115504d6052828f0269109e16f82e11dc5103603483f380ce1eaa1cfc06d05be0b841cf8d7e87e301a403187c6873f360418e8d84814f16ac39f406da1de029c18d806c872301bc74541af8cd60952053c0a70ffa029c012801b0042004c1c8880b0f5620140c7837f0ffe200c216845f0e921d3c8068699090611f423a8487014e02dc1cf87ed019206bc8449394873f02740634391814e202c3d5880f256e063c335874f21ae1dbc3fa8e7f1006095428d90fe86df48341f385e4814f411c053433ba4460292053c0a7270d09e63369238814f09d40538135814a19d48778134841305d416940a7a1de029c8c58209014a0f949cf827d117a231c3e088c511022084229810f00c602d409780f111dd095605b90ba841343bc036cf290036004c03682751d1506b632b8630826b0b4c0ba8f2901c9029e13a90ef014a19d405382d302ea09f479488c501cb16cc13840a784ea029c052867521de0b941718603004a006c16f847d002603f407282d30676111c0ba813501e2398c6d29347035a06c47214135804a004c07e80a705ca0b8c301844707e2029433a82d3030643bc4228819106e20ec09a87af23f60f943a68749106a1cec806838f021e0f2432385ab0ef620840ce8a7c81cb09d405382e505c6180c17080e522620a0c45d881d115e22b484988b281cb121c13a80a708ea167c012801301fa43bc00d82df08fa0b9411381ad1c7a039413c8255103a392c0788e4881cb121c0128275014e11d42cf801301fa0b7c17288d5104222942bf82c31cb5029e052867521de121c0128021090617f4169817302ea0abc15681d103ce4e3c794862f0ba6164465b40a587220b9417180a50c060e7c10480e5031a0dbc334802505be004c17080fd10624e6419d84610e9a1aac37487850b9e172c71f83e92262208489a81b32671029605280a711b10e7e05280a711b20094104801301fa03940c6836f0cd2029416f82e105c60b9430188f9088a03c421890111ce6398c1f483b3226248ec460439184120a241b7433b867610642188836867720ec2128930841302946a84135804a) (ReplayFast.packedGroup 6 0x7dc0f2820e8e63155c342433f80160cfa32ec66b0a7d19664f1842f13e1115e22b8af1083a2ba222bc41f086e315201fc03f08ae1df42f4c5e9086231122f4cae908322b9222dc48108e6143a1adc49d22c500fe01f845b070d01ce24e850e807f115c22d803f06960d6c2a78d21141e01ca1adc54f06b20d4c68487311a6100fe2a7865d0cb217a4271835b007e01cc69083531a1101ce1af835919fd00fe01f807286b71ea4659835b1a411ea61b28359195517a622b845b201e17a43d48d0906ca329a3d4c35f06c232ca3bec4570efa2bfc575842116111df622b877d00d6311a3d0c3ab0ac617dc31842f38cca4322104c28b05e64924137864f04111e7e33a820902b9164e0068ffa8b17164c2c5847c8f330164881477181b6091c080468589320ee41af86110d0a1dc23c8c3eb045516d62da811307b907ce0f98643219d1e0e04c8fd08a8319ac2a04775816a1c323b5c4351aa51d7e80392be8eb7026c8094759827e181c919473f8866406a270c08b09c2074211ccee104723ac2392c56323a640ea1fcc13103120fe2386c18f20fd16d61ed91030b6a089a182c70d06091c862fd862e8e1f17b420e87590e924362376c65b0ca6178a363c433268512b625484ac8027004c99546bf8026496a35cc01325b517fe00985fe8273004c09c469f802647d2346c01320b919e600992bc8c9b004c9684583802649d2295c0130a5514b6009852c8aff004c7f145138026405a245c0130f41120e0098ff4815b004c056447f8026144a013c013004d11f6009848a88ef3aac6af44758b620f941a0429983120a6207dc2bb01f510ae2d391c4884f063490443f386ae4b5a0f7c18d03dd0fc624c842a8287079c0a143178b5a4ac2172c327062d0a6e0c49052853319943874287830a48aa095c287025504260ca810884db19a482a41ef885a117a0cdc2c323910646144921c80d710ec9404025830a3f2200fc09d09e61dd200cc66b032100460cd8199004a413c01182cd032e11f41f880110032238c41c87d305320a5c0c382b5033e02d44588ce50b0624f434f88088033007c0f7844f003200441f8847d03360664012904f00460b34473883d0fae0a6414b82b5016a22dc2c189430d3e203200fc29b0cd6008c28e81ef07e213943c9801f0f9220a40a68a5c803f007c0f780230a3a13943c981e90cd610d423f87ac803311dc00f4011803e0064106801080330fc40cd8199004a413c471883911960ad400c88b080230fc40cd8199004a413c136801111ce233c15a88b700330a2c23a40118cd609b40f783f103360664012904f0046004424187be802300640cb801100d60b943e182b51d160a2c3dd42e58cd6120c011426d8336065c40f883d04da128c33587e110821eb49ac88328537109c00f41ef831e06243d6401f88fa007c43783f3089e204c0c4819b033200948278851025e008c166857f052e0a6c2c187e910ea19a423a8275051621342d382e50d3e07bc3ad4475833611d21f9c01f003200443d883f30fd1028e0c4901a803f11f40cd8199004a413c01181bd11c6193401181bd003e0044051819b0332009482788230d723732326c19b033200948278023037a15fc2c188eb0f8621c446b44898bf6407a23ec019002201ac0cc8d5f032e066475544278332109a23bc19908fa0092136c19b032e09b2012c0230cf211dc10680250fba251c243c18f090b19ac241d0d7256d00962438477041a19e424287d7091224cc01288e709060af441e4489831e1074332819709063a2c24488b7058620f2244c2750b060a2c4a1880d119e0b9491b44858cf211dc24384850912008c28e87a9031a4d0c3e4448988661f22242c0230cca065c0c790d720ee443420b847f011a22a452e447f804602d428e819903d6139429f87730d3643a43f044778cf2008c166819b0032065c0cc80110dda193443d87b10d8e199405a818f00d6120c23b884d033e04346bd8d79052e2144012886b21c2204a23bc489033611dc242819708fe128c433868d10f209b6147826c8d1b043c33282890b4a4744896861520d9193600c80110c9a1bb400c80110e4201ac00f801101461a3469d82bb0d7d1c86011819b003e065c0cc801105560aa4051865502f23a1c1398721033e234a390c023058a067c40f46ed8dda1ec43ee8721058a1eb2376c0630d8e1c8437688108e43016c24146ed858a1f82363c48908ee121423f87ec8d7f208c35cc0990f851a8e33284648d1b21ec3ee801f0022028c42180991a7506e60cf8fff0d8e06e233cc9410fa60fc4404868d00c621bc10686788d1b0b1441c467992820fc434688b10b0624f43e98019002224e4331806b1012062c33c468d858620e233cc1971d1609d4011819b098613f46be892b033e128c465464d80d6120a30dd29d1d9517d6261854084ab063c0318254835f062c03181ae8b07066c14884748aff15fc2c18851057e208a2c1c2b3056a204a2bfc84b114e0ae440d4483832e49ea011c0230906201a290ce971a75121e00c801100d5120e05e85330f0511f62838427a4b207aa207c0ef0723018c0934023832e008c00c8390881b198c278861a80471fc4011888308fa21f41598847041a226c3da842704ea103c0cd81970316018c206887f09460a3c448889f0b4a043c33391ce881b008c441847d10fa))) (q (q (ReplayFast.packedGroup 6 0x17821a9cf3b0852249c1a98de692570a24495482396b6130c5ac48219042208c1ae83631cb90d2e26c834a854f0a9c5294945a352120498b42a797ce2f1c8fe8be881c30a9c0704943a4a6037e07180df0301250626188d1238524fe26c8350927b09dc5324923a41e18b48bd48f39cca248c479493b94da2f540778ade9273126c2c480110a5622ba451c6711145207691e856089b3136440e4937a2f64bea093c127031a41b249acbd325f524ce3db883c92630c5c29688ae8a270044289492f89be136c40c492d8506294a495c27f149524a62d984d08f7f11bc8c445438a861efa493cf3b1bc92496284880c9247399489783bb1f5d2476336880c92330dcc8b891ac922f19b43184915865a1fda489d2f90089244618b86be921b1424457490b9c1e051c73b4909851209f46084907854224168c6822a92072a2c13e8c169203011497c917491fb169c086910691f70f841ed8113263523e697288f59d520e1a457c66d115d23ce7c483bd1f0123c657684c315dd23be24d862709a2143a475cc4b09863122474c46f25c5057e240815e91cf003c82148e58986276a471c86d17b2043c52848e1952a2cfc15e8b2a87f3107c1fc48cd830a2332460c4351181237e338939291bb19a469e479f851e1e7a449c56d112511c61fd847106a2007423983aa91b7004423e48d988a6402a46bc2db253523560c290ac91a710d46fe48d18cce44da467c2c326a123360878ff09197199c84848c9a442440a1a1c3430512321a463c439162121a63e388c115fd09ae434819704d520e61d888391eed0d361a5834d118b11e4461c015035104e609c8180918310ec21f8c78917f44f476c48bd9baa0d7477e48bb8c6a1c8422248b78cc215ec2e448b3916635041aa8d4891670d8c1ab8da09163021c0ea48379eae20dc82887d68f8f448c45840e181c21f1a458ce4d085e10c457846198cca186483c48838422413222cc4590cbd21c633785fd10e218cc122888320750a6615e8298915f19e442986210cbd22b6044834c913b22745ba48ab87fa110a454cb47033e2c8a453c6690afa48c469e48a580b23a2a451c5fb0cbd226e44d88089143016474a489f9d863a340d88edc913b28bc0788aa691371a342d782789133128c02c91308f331e642514897875239f2449c2a501c608aa09bc2af026e102415547ed9db237540ec8ea68db7126c449413982721fb205cc0b90db5225680688948ff7035c07e404f809e1fea44ac19f211110962f48c53188e109457545e995fa17a2449c5610b2d1efe3df92cb08f922462dc84b28cb316e432c488f83623a3a446cd5f03b63592445c22d0b35222672b8d6a910f4a646ec81d91d592216237847b0b2d220e09f84448237099408d4881888a1c84226487f9e72378c1b18f3490fb3c4c0da8d6e90f706a47454879a4f6394c0ef852090eb1ed40d348718cde18ba437c56d049921b64dc8a5122422f72435c18b12e921a640f826e90cf199c2e74865a42e27fc07a8a3290bf39f4529408181020df242ec3531f2d21561ee85be90a719e42f0485189a214320d0c49b0342167a427c561221d21362b38fce9097480c99b8a7e8b8b38442e28e148fa319d43e8410b821626e2424c5610b3a11bc2df48478fba06923ddc7b50f7521168bb82269087207c32f48418b660a3413c483f8cda1eda41ec7b5035520ee131865e8b6b3fdc2da483987761f5a41bc7d7077e3d5a22cc4590b7211f241ac48103a520ce1df8e1490630fb490683e68cb30c3c259441d8cb2106420e89ea9057004c3764827876a0efc706482581c23f3a411d2571cdd20866de8dc306aa36fa40fc5bb0b6e11f240ec4dd0cbd206e91491c0903317542ed865e902b35bc78983231dd1204e26b847c90233ba471983bb1e21042e52d8bef02162fd2407cf8f1eca365418e8d9a901b19e42f1480b813e02744b748098ffe195413c4807895e4dca3f0cd8b0fc23d7a402c3d31007006c222411f823e0d0a3ffc5910ffb19b4317464f8caa193c2f147fb823606023fcc6270ac11fde1be83868feb096c8b5423f847e3b821a0c3410bca126c33c47f18fe21fd44a780f512911fd607880f312d91fc64ad89af01de25ca204c569044d0a9e204817c82830a9c0ea413b8bf60502013c13b026e009a3f6c08906a11fa61f580e6864b19a40c78067064908e611c8e288437058c1434209843608223f2c1f709c11f860da8f388fbb015c02a81808fb71774237859c8fb3126483547d78fae1f6473a83b91cbd1f661d683af1cd11f5e9358e828fab19a48ee810526711f4e04381808fa316cc8ff47cf89860a242e645e78b620f942f347cd865a0cd41f0403f807e43e2256c03f0959068601f81a085ab00fc16a47cb807e4b22268c03f09a11f2601f933c8f8f00fc95247c5807e4cea3e1c03f23bd1f0601f8fe48a6300fc29847bf807e4b1a3dec03f223d159e01f85668ac300fc2b047bb807e3eda3dbc03f259d0c1e01f83068ad300fc2b440e1807e0382027c03f009d1e0601f87808f6b00fc81f4513807e144a3d9c03f1fa5035e01f80d68cbf00fc32f4181807e060222bcb0b08ad1bde0cf86f68f6302dc38642198ab608623d7c1f703d51eb603189ae807f00fc5438cd88f5711ec2ce43898a3e0e223d4c01d03a51e7682c81aa8d0b1a14235879c8efb) (ReplayFast.packedGroup 6 0x294145829107d203841f6804b002211b4284863104e7195c32c40e180b2069c4239289095e05e40bd80e107c50296052820704e626e413a807f0bee23cc2618a5b17ea26dc564866917f517de5818bd6861f0c341c34273814a012c0f3829304e60c3c14983e911d6128c3d6841d8fae039a139c0a50526012c139830f8daa3a52139c207014a0a4c168804b00220fa41f681190b7a23ac139846d0a1218c405685fb061e249a052c20705a2012c008828f014a107428485538a06214a20ec7bf034e3a52052c1e7059e0a3c2728207083a17dc2a982d100960044300886d0a1218c432b80ad02760292436c7bf034e4a3493d87c710da230456345f7978e2f9c5c48be9135e067c335913e883b0a3c0f3841d0aa6224a20ec28f040e0b44167804b03ce07a420e863111be17dc1128892814b02946cf838687132fd44db8ac911722ff45e888b507111b5612d86d48faf0fac3d3446d8fae11b2475c25b112701fc11c47d7a51a49ec30a88e288db31e44f58bbb18fe31f42618e50883b294c03f823908da1c8c20e928c8e47069c42388930f6911b61f58722883b10740318d3908d9180615582a900fe18048e987d68aa7154c3d6c07f0fad0a9e15387ad14a5238e6bb8f2103663a721d6c3b9075a3c3a44bc09b018921b65f18abf057a2f3a419ce3704823c8236fcf071d4e3bf436f8eb88fd3312c4758c4913aa25bc62146d59db23c5c11b8eb88097012c18d80708b6f195432d8458809701c4025828b066a0cb4881805b0022079c0f484e504ea0b44103828f20e6164c1c386d522aa126c2cd859d234e2bf428188430b6e09cc1ba81071c0622fc43646d5870e0a3c2c988e7051641cc02d82750daa26e447187e91cfa21341ba88331dd11fa678984c317d11b561478239112e097c52986d50fd20dd449f83eb0f791fa66ea8ee906ae3bf236acba3188e31244758bd28097012c03845ad9aa61a3c7544139870e04e4754404ba08a081c8a782d1065a0cd400881e90b5a0a444738593070e012c24d91870b1a18b4310852b0a0611647e786d5102224443f489f11ea91fa66ea83611e211b5699886d480970a4411681e7049e154c73e804a8aa71fa48ac404b83ce081c540838706da0b440f4891113c6111422683eb0f22182c3e0855306ea4e347898ddd1ec6012c7bf49e39c060dd44f188df0f812a0636a8a811cfa11141f591588b5b16b4149483390660d5c73583bf1f3104e626a837702712c0e5c48ac117d22f9c3b589ae95032a0436a4897912e08e236acba313aa300c62586d5189124465818b01159e2ac436a89728b5b081c16883350022239c1c38e010bc237fc2d685af0b6224447e78e7d17d62e245608be9135e1cdc5eb4e018baa24d426889388df33b6c71481491b99012e02586f8919b2f245f68a59158e16ac4664dff8222102411c4dfd9a7606d46eb4d5b823216f46ad91308277069c3da85fd034e069442387b5002a005c09d4df9a04636541b28d3e9beb06d478c40a7a1e2029a6f6caff013227923d4c4df05461ea43e04de78bfe10526f2c98d01362a8a6f0c9d701322baa3c1c18f0f0537663e3934118b5171e33491b30cd2171a6e8c3470889202e056862e88cf46fc23347d381061f4a18ac80b1c0d0c4e18983151b8f11e48ce480b90163bda6e1c20d015136fe6d283069b7b0ddc0c04da58022148c292882a9b4304341794d9f861a0c441f34b1f9fd22c7c064488d911a35d26c9c18f21b121be4378d7c81030d8c6c9407d80fa0202419c8331b81367640f9218883b10744f24d7f9afe36741b083631e9936766f6835f1bd5366e9618a51050a29d26c7c66911d9362e32a84b29b03061c4b0493d831e06244a4492b927a24aa66cced119b23b0a6bfcf411e7e0d946f24d7d849a46141284d7b80160c625c1c4c5170535e66bc809f013a25ca6bccae5013227526b4c0df044d2d665ac8eca9abf14cc75480bd2551147e28f910c9abb2d941448a209ab703840c04839907228bc13f8a1a9ab3051491682049aa714cc6a44d5186aa3e526a6c87d1d95352605e8204918b07dc6908209039e23140e64d4180c6275a698d03702e640ca690c1f7235512b632f84ad0b7d34260ba903699ff135c33a82d3125233969cd87c099b3076c74f4cab99563b420ecc1d91d3d32de1f584449967018c0c5908694c309fc5304caba36e3b0a653d0bf02411e563ca8232990f41f429e4c559432018c4bf4c458152221a339c6731d1640bc983820b10e91036160840d1f05305e278853c881b190c20641178e56069402c81a7022e4b2a5fbc51d21952f669618a2f050a28625e9c51d23612d6676c823d1e2d2cae06f8228927b4b0c142893c9617153c4434afd84c64a5485a865f08f2251c2fe862117ed2ba66e281471c41278e98189e30ec1221e78a88871ba92a1e832927880d701ac57f4a8387ca440a53ecaa3025e2d4253cc3e52559221e0ef8ed883bb07744434a6581ea03cc50344a9922212a4457490d8a06243252ec18d2252406a525cea30dbe3b9211ccec10471283e335866318f127c64f88df9029636f24f8c14d028e398a421c6270c42210a1fac13107e9278e239879092df199c371494788de419a495c92b1371249e40083e890730a2413e8b48906f00d483446598cb202b23ebc8370fae0ef441c44298b66)) (q (ReplayFast.packedGroup 6 0xe260c6893c868702645974299813a25b2101c203214509c65298be7135e19a47de426b876649f211ec4a5260614cc11e8d48847f0d0c766423d802a06aa0adc15b0447088c11f8e28844708f411d8e3a82b73b0c76982411c4d044632885b6821709c40f38111093a042c0af850b24ba088c40e82d1026e089411c820709ca056c13a89b903ae0a641c486530d89088e088849d0216497498087bf040e0cc43fb90711d15042e088849d04e2081c27286710a060f1c81b818302ea0044197854316b226e40ad810b051209aa088c11104461efc0258271040e040c839887a86a71b14261908e8223088c0af804b04e207a40f3820706a615bc02d88e70b26115c9cb83eb044e112439581111e21115e0af822904721134434435382be1efc2728353272e0fac19583351d16249c0d3435386a6056c22b818f05310d4e1198229066a005c43d4223809609c40f3820709ca19c42818509206e060c0b9817520660d4c111845704661e9c19583351d16491c8bc44579372056c334846504d64b0c08586090f5a0cac8ec9201179509ae52d8bf71465088e00885430ade239c111826b260a1ef2111c92b0446115a2a1c1170a85115e11c810a86a701fc138c27100960cbc13883c702be0a2c3df82d100961274285925d103a207c127427184a241141388251040e1efc745833f03510d0e76283611b950446981834308ae0d4c08846bfa08a15be452833684e31424128907b206e05d40f38d3104a20934103856f0caa17ec43782711eb2016449383368adf40dc0ba817303ce34c42848671040e00442b786bf1afa16ec3da82708adf18c41268569247a11ec2b7801106ea379c22248919bea34e2434c42510222b045f38be9135e3e845eb4805886a3e823fac533070d006e0bd801a8a77199c29d4625865e012a2a1c54304e6420422c43c780960cbc40286250a062074025849d09ca09d410387f5107a042e4dc815b0cd21824362874d0f5a1cec0858bef14b647a41e3885580c6431a3fac8c922061fd43cc483d9db2487c71948058526189640e86250ce222e423d88df0516012c24e8855049d1896025832f0096127417e8625051619c4025800b007620f474a4225900a089240fd30103ce207a42ad1730455207e26983270fee05ec0bf82af09a2456442a413789a6036409b880584be1342360c8050d812076352804a900b106c21a8ac48fef1fdc1c545158d1e3aa428a47f9864e0cbc8814201840206923fbc3270fed1d8e2d3810d239d1ae600891930d710a664da89bb12da0a644d4475d8c861e4a329c7ad137118264db87ad12da18244da442590d21092304c18908c9056e4dc8b8b158e2fd45ee815b1369172e33485ca8bd300bc01a8d4a89571884313858d09551086313881d0b3901ae2f4842100d517de0318a428bbf4c741c341c587d607141a8457184ba097c2b5c2a502fa060228ac059034a4a2402a837c895314743ae44238a560c420d6c65303590e0606f87c08223275c62b8a7118a24d6c62c40a58ca2108a025c0a50222145402589350bba00441c0864d1219012e28a80a5022217740258935066e126c00885030951145608880a50b2217542ed84d125f511fe82d84a482230444052849b0a2a16742cd85030096081c3fc847f071504461f680a50a2a0cac24d91a70022044414945158a2a029402591870a6b0044310858d0c4e1afc3da8e9486230c444484515814a004416883e9230e126c28186210b1a0e1c295845889571ed435f411187d2126c25191310ac6456c35f85030956210a083cef91b7902961c58207014a14d4083801102222434226446da4f6238c11b83a59d7a3a240d98d60820f14d42ef85d708da0e9416783e5014a09d403f84170022079c2728387089a111428486250f8a0fac28a837b0a5623cc2b88239071a0ffc15388cd03021d8c0838a5b1d422b2229ac46d074a0a4a236c38b040e11b209cc1a3027111b623680a5089a012c00885090a061894315881f0cbe11fe29a833688db0a3c23683a503ce0cac1f484a3083a44c2236c3a5014a098c02c819d082e079c27283e905a244c426882a908fe197c3da851508da26e42b58a5b17ea2e344db818d08be42843bd456b8ec6199c5c5913f136911fe312856b0c110e9602582cf05a2081c14585f705220fb41d282070096228419b43a5814a113410382cf05160b4414883e901c2004428480a50c56140c1f485b7088a012c0f4832b070e24441d2824307c6010c0bc847f0692201236fc6df1db1244631586250a061424195838707d211141d285b70ae224421d2c509074a0f44488c6bf0a5612ca45cc0110a1202b431842a583020a9459548b58bf60e9a1d6c8b5075a22e2479c2230f96089406f837b247923ae69c8e91252249ea468c567207922e69628ef0916b3c747848eea884b2f9c560843517ad01ae2f4806b084921b65368063139d0aa61f580e7055121a6434842d08622afa434cac708762f72154c2ab055215ac8e94853898614f23ebc4c320011086212842108762c223d6c4c311a11b564348e4c8cb30cfc0d246019aa60e1a236c25b0352040c11c40a580960b3c16880a5051611b410385f6861f0c3c19b45f79d2a0694391800b002e49da236c0a505220a2c10382d1059e012c1f480e108da4a3447183b924fd11b616782d1040e) (ReplayFast.packedGroup 6 0xd440be41418c5a18aa043c08702fa137c0a045478c66137c2fe88b08a6b20047ee4531865e430a283d2151f162cfa280c6290c4605f2269c1df1ac9102e044834e84e309c4766435188160d42241c46f0f5511b6226914688b707fc41d4439810e0a8441a8b2a884b125427d8fe71fad108e1af885c8843208c2638b8288074c9476e43c5880622b2102c3c5040a354c92843ad875a37ec70e835f1c2d0eb61d68f8706c23eb21d6c36506c63e021d3c3a71e3e125479043a78922123c791431783be375a187c1dd1a4221e2153c1851b0108ae960838915d508963178d8b101507665518b81057a2d420d6c355111106861af83551cd9065e6ca8d8d06ba34fa0afd1030b6904065108b65168647ac5b040d781ae04040af803b0bba0c5c31085d50bb6126c00884d1103224c42bf820e820300ec0af80d70baa176c24d82910342214206bc15f044a035c77a866d085207642d883170c1600ec2e082750636040402d859311ce41cc7f58fcf1bfe217c73e819717ae2f1c4d7810d013a376c6e780c50b0e329a080c0d702be089477a85af0cda10a43ce8e9481af057c112803b03b2153c1f283350bae19b413a828f041e0b3c11588df122e06b42fd83a70f96083c1d682a708da08e40fe80d70202002c47481aa84571fd43e242258a9e07a601d851083b30a440af406d9e1601b46b64197950e2cca0afc19703d200ec2a7820f02be0a4c24d8387028a23bc1318d5282bf057c0cb81e90076153c24d820f051616340ec879d0b6e18020ecc03b11d1065e01d854f232e07a20afc03b0a9e083c014832b00760044474845b11f104de1e4812315ce03c4621410b889e114c22a8c668027004c33c853081ff1b04563406b80d62f9c5fc843917b901ae0358bd7085e2f8a035c42d08662faa01dc10b032e0834168804b026e057c24e820705fa461c005803b0a0614d48c3862d234e00442ce848308f6158c0d4928d00d603fc0bc8e8482bf0a442ea893509a224e41c3413782160834025849d05a2065c00880290aa60834014810b05a2065c2f085b102be079c148804b093a49742858137044a1d840eb86a505fa003c42682390dbd065e085820d0c49042e0ec849b0216079c0088421061e1a9417e824b001e15947828503032e34c481b8d9d04550c3e2a7842103b2042c0f391870a06065c24d91870b1a004423e862708460fa418788e7070e14ac69888430f8241141254423802211f421183868843153c085842103b2081c125859125f6134c24d925d19fe1c3c00788e705fa15ba210c10b03b2164483a82070e1e1afa138cdf51ae107660ec81e98a9e00a20ecc1e70216093412880db0dda193c33a87d119ca0b4a085c1d90216126c00881e904e2248c49b8503206e081c0b9859d090611ec2b18565022a03fc495806b1e9509c62a685070a8e213a0f4c1d90216126c00881e9126a140c33c933483d314041a041d9821600440ec8207041a24dc281903702ea126c2ce848308420fa42b1926083b3042c00885d90ba6076449a86210cbe19341c341d98a0e151c2b091988217153c008810b0cea0764281892483b3042c2f2820703d2139403f8425089a056c0ec833504e11e5603181228f231c1c7e380ff26051c3e8c392fb0bb2174c268470380823a62212c07f02b6109237ac79502b518ae281862b12491ae6882815a8957459c35c4197832e12aa329c087120d182619689188b7f19ac845420180aa0802188c52f0621136e0f480a88407136c10145b78332204a252c66b21ad12363288848860b114438742d985b20c12224c2cb11b11076008889a824f19a4093439185120e421c0c1c9029a052c6dd42c79ae235dc1dc8d6681c30b4410380e0852b0afc1618b7684e32244766423d81322b1a0fcc2c51be507665638ac9083a2aaa0e4ce4f1e6e05246f141399fba0fa2083c1d91d8500a601486a50272041c8228d4d066e0a2c3478e94820f042c1c3832b094a0e1c1ba84d5066a042c014851111d219c419f870707d24c0c2fd88a30c620f5c2de810703560b3c74540df81362622014c1390892042c06f828b0a2219c40a2849d091a135c127823d045a182c22d831b041e0b3c0fd81f90f520e041388631052a0724150891523523fac01f8e7d00523ba476c82ef0e061bd41638d791ba915ae1c384a59d52083a11ec139049e042c22488e908b61444195838701be135c1458671041e0b3c0fd8ea90f52115c31885bf07ae041a06fc3870272093c0858449051623a422d820f059e16b405e80df0f2208f222bc7a90cbd11261288138883b14741c490ca827301fc09c4271866e0e1c1bc830b095904e6085851108b6115c1078139052624ac1538ecb07d20cbc288903702e623a46cb8ff7079e0f441c3903b1d5214cc7c688a3047904e608585110ce2083c272845b08ae12944dc80a9083a0b3c224813907d21fb40a281f9093a209442f8e7d0fd22b045f38d79086a09c209cc5bd094613440fb850f093a04e220ec10b041e26e4288903702ea05dc20e8543a6523b2a20ec3e90b7a3f748e681f703fe10743e285df24c211fa252c9b917b2129222bc23902b60e1c149825d04be19c422b413980221fb41c383350656354c02182610271129650c8b3912822cea224c25d04be11241c34457841e0b3c224c533017a15aa1e3c32b1d51))))) (q (q (q (ReplayFast.packedGroup 6 0x2e4c2638067031e19a451e83ed051213f48818bb0928b14d41f344df89be0b524a0c6b515c924fe32f85fb069524f65f48cdd18f51e4e2788792822716c42998fed06163aa408987c925fd11c63b384b308e124e665581c90f5924de097829c8ae315c47764935926a24dc1b18f1f03623a6a49bcdd70362371249aced106c6372a498cdd7251e3b72493c331065e3532492c0e9049d248e343842117b2361248cc2b51c51245e0c590cc922b164c7f94913830a4792488c18d030a2baa486c07f057e0e7a23ec58d0b2a11f235bc07f0d6a2f342cd8e3a8d6b1ad45378a6514a11ad607780f117ad0c4e1b98312884b09041b18613084908be6ed8ee103be3c8a0abc22f04763892061c18702ae1ad435b86ab0d32030c09140df9af2037c3d644a9859a12a23fac5290fe919f6316870e8a0301d433e43d58b4e172a1bcc32b07ce0cac1c1837911360f3c1ea88030a021132485c6230c521ed21a0c49b068215fc16a46cb9c72076c71146918ce20b3c0fb813a85bb2804031896c81a30b7406886a083832734033806912ad00c61ae803081f3244c7c6407b86be03e203bc6cb00f500c60ef84c900ee4064348803080f7076c14b807b03811cbe33593768b0b49c4323872e884b1614235842491cb23944ec40f789aa03da30ac4910c291e360f681a68c2b18541dc890a8c133f643044585892a1614723878c921716147238786920f098442348f982c61d2c803926291e70b0c3d646d7a14a1b5a477c2891e9d237e8e1874d0f0a19a48f585a726323e6a269cd3b09a635d246ccb2f05862d9a466c3e9117d18e6116807e83eb04340cf80b500c6030434b86930dd2403412c864703e917d633385f48a9b18e42a6447188fa02b4268863285fb11c417e800d001e2512465c1e50151232678083551dda3c041ae8dd70a623c4a45cc629089922ce2a4838a915b0cd48b44653807a464c07e448d8cb6123227bc49709ed081605e8204881310bc45940cb8cb6102202ac055019502ee05d92b4854f062415340e381c6194a2b6c4d7115912961168dfe881f063c25243058cca0c120e2c283081d036606c81c4854b15b415248b3831a43621d8c7ed22410ebe71a83af1c760ec478743af875e0ef471843818fee4a820e4c381039237ac0a38e54828b079c24d8144916300ec35f48af8c42004a34ec0c90d3a15023edc47b0fb522b60f39062914b376436a48a19ffa0fec24091930755226e1959322912300dc8af467d808e19f48a9462b8c5611622f9c35f183d04ce2f9821502650bc606780f982960eec01a80f9204a0bc2447c15f075121ee989905e8ae3223c76245558aaa0b622b4c5690ae121e699688ae90df135403948698c3e056a42fc1ed0351180632a86510f6a1802204c65104be102242ec6750851214601d8808909f067c5cb48498f0a4772421c591107719b445d4835a05e4cb4499482583ee079427047d9877e1f62411c1470f590a360288fde82bb0a340ae481f96522cb459f8b3912fe368450c481d8aaa155c798481386e60cda2efc5df0715202e6a88faa86b30bd47e2846f1af508161028ea88343399c0d08e6306b23972400c45308a2313a1e9c3d303011d0e3a182f08fef12743fb80d70d7d037e06f8b5e8fef1b042a7849b0bca00a22b8c5711ad11f16332843320c116de2db87ac8db718b436d47c1865a0e2a3d6c7ad13f91eee26192b28f5b1f045528aa30f762aa43d68a9a85e719943e282f28f8325a455187bb155219940c684650e9e1a64031820b0f811fb63a78169213d1eee4b48aa30f76018c3f68aa70fee2a641c58801152e04348b6827d0d4e47cc373863b04b2067c1058a92900319c414785b30f6e1b04183864f07ce21042c791cd220247623fbc7ed154e25a40318aa3031a1fdc552866b256e1d343a786ab0d3243a40b490c7024609f48dd8841152d1fde3f68aa712d2018c5518a9f031a20041f28aa110161aac3a687f708bd202e0878aa3031a048c85891bb04ea1072400c7ed154e2a8c54f9309260e2a548dd8a9705063adc3fbc42d15351fb6144896900c62a8c3f4c6690f9744843e2c16922251cae1f2828f0e551f063c78a928f7727f43dd8aa28f7f19ac84a88ca8f772a7c3df87bb15491efe4b4818d0cd64adc3a7869900c6435c7f48a930a662a723ddcaa3031a149c4b48a9d016e018c06486990e9e07bc54d47ad92d210cc332818f20f21d3c3b784ef0d8e190c30c857310a62a9c3e889fd152e018c13e91f28f57190c9b847a98cd219945c2479d89aa4cfa050c0a1162d070626581c08def288c50d86f7142d1b7e141912c8d8301c46a646258cbe097c3e5404d809a02fa025c04b0c4a126c36086270c421afc06b926505fa197c00588070a9e083c1c380bd1ab11b06025930e8d7f153c1c5404b8c4a012c01d92f28d4b3aa41be817b02ee05fc95587ba8c830cbc06b462b862217fa312c54f07160a44014460184c6069a025c54f009517860c3809b02a1176e1f6923507d104065a18101033e2c722e4c4df03a116de2db9133121516de72c8df102923d6a2dac3591ed1161e23784731089154e12d8d688873097421c818087a70f4c4124225a45e08922a6c6410b9114be2f293350b3d122e0438180832f22cc0cb43519a9e219a0bec5d90ba61344245870f0a5e188416a40898112) (q (ReplayFast.packedGroup 6 0x66668001000633841dc8cd68003000c6668053005e00046708cd7008e337a029cccd0006338402983b907661b5c64e92f11a49014e0018cd7000233840298035008e32848ca8d2e80a700046708cdf19aa32d464980dd230646443a08053199219ec1848cce808f126402340dd86be1102023c35f0e861102001cccd008e194c66a80470006047406e889b0642324418f8cba86430c841d0831f19250e8644d800119c2114468a83d307421c9c3bc8fdb19ed03760238cd5023a33841f88cd10642114c2278355067a037496c8c510e260efc33f8c91197e15c497743f1823a000c000830399420c8c69b411d8606000e456800119c2114c2278321210a000c1e9832b113630ac61985ff079e0d54694400399c20c848428003023a228465f411d877e1f6408e83f30df5000e67083210932000400183bf07e10fce33d85711931000e6488cc7197a15c41aa800287e30004670844f1082311c4648d3687a700046708cbb1a1a34541df811d01ba342a190c02f006a3242181c31b22d10476228844f07f631c206ec33d0e224752023cca3003f011c00f849706c60b8200fc0dd199a007c1c683d3008e125c2278365188d007e06e8cd1199a03740238497003e3384172811d08a643d40038d270ace326208ec70b0e5a1d1496e83f107a50376023849706ba0b82023ccd50642333400f811d008e338424b849508aa00cc1b192d9077e0ef41f984f70606037465e8fc103be38a227bc3631a1a113c615831d1a4d0fce22a889b079e345c7e081df19f10ef6229844f18a10c2622a84530611037667083bf092e0d8c00f811d008e0e0c1f383cf0606000406e837d245e113c62d40dd87da05840b5816f089e0dec06e866d186e2a3418389f6808f0c841de8ce1092e1254681803306c64b646928047232a3272023c36309ee00cc1f982ed1a3a1bec023867b0ae2344208ec3bd19c2125c309811d19f913de1918d328643007c1de849709ee0e348b18fc5066611cc0078fcf079e113c1e98cdb199e324c1ae8321185513de00f8ce105ee13dc1db8cd28acf454c68644f7800e32fa1decce1003e0ee41de84f707724b9c9538d0089ef333417b8cb4892f000466f4047879e0dcc085401f8002011c24b8d07003e34da24bc001065e34ba023c04707ff0cbc66a43f186ca1102023c31b07e234140198047092e344c37d867b0ae2327c19a8d2c87e3007c66643d399a2335c17e8cd2803f011c00f831b19c212641f9803300020f4c68f8d1510820ee469a83fb08890f4e24c83f300660d8c24b86fb0dfe19ec3a283011a160c0c96f8d108607114422783fb18a50b862278c46808f007c18d8ce109320fcc19580470002338422a845125d234bc68c83fb06c60dcc61c404799c212641f980330002115422882e10dfe34bc68c874506c611041b98d2b07f630e200fc31b19c200cc84280011a52125c37d867b003e34341958d22803f0c6c1808d268003338426d86bf0636011c666801f000200cc8428cd280030c6c22a8453195a0ecc84292dd000200bc3948c8f0cfe0cb41818ca8803f136c35f8047003e035c6528caf066a32c40da8c8e85f70ffc1e9401f99c222c435f8047199a0bec26785110c160fc426a850f0fee0cd406b801f07f634cc64e81b519e5133e22a844f09ee0dfc61d809d13bd0bee6708047199a126435f831b07e63342023c6bf065e127435f88b1008e03dc68c4047864e0c6c687849d05f6115422984cf06020c0c0238c9e899f1c2438a84cf19d6153c1c040dd8ace234406e83d107fa197a2ffc453089e42149708c3287e3114422783f106c20ee494944b1863a0c8c68886091939108e22c862b080217fc1fe84b10845210618e82e110173fbc18047a5992606d466d46d787720efc66146a5863a0c0227bc455089e0dfc01d8b6a803f192c228816102de18fc2278c5316f627bc00f8c82809301247df84f68b6b00cc24bc497234515c622a8453008e0c7c181433d86aa0cf2211d1310d490cee21185b51ef90c964058f78860f019448b90bf024509e636b877a828334ec6b383631ae902960a08591014a09e2159cec506c63b42109c9350ae1017e02f8a3d064a084c496827d171221045c9421380be2eec51e8325156224b413e8b89172608245cc8bb5067608443cf405f976a267451e818b064a1e945ce806505e62eec094845f256e105c5db807100be360c106854f05222c8498a8b891b0e0acc5cc405f8f4a0c945ce8bb5133a28f403282f3177604a495b8bb7238218ec0c583e700be278c5c9810d08c61a9c35686e70d32095c7f48bad0a4e0c1c5cc92b904262e224f1c28f239a01642a4896f914614d2094c06503161d343a786ab0d3204a40b489168f4b2ed4192899d147a062c4b783e51762278c22f87a50e99278e5588435174525be4b78ba2939b0afc714496f95622ed451e8325133a10d404d896f17124c245dd86651f7925be4ce8bb5147a25bc031889692df28f44ce843503161a5434c90070e9e478480d8b21041a2eda192c99d064a063c5da432592de0c945dc899d041a2ed4590866906fe153c5d18bad013a439434c874f20f2105c20d8433176612245dd49a99f6a0cda4b7cbb7177228f41448bb5133a4adc3a7876f0e9a1e145dc8969898617d427ec64710cd0c965ce8bb9176a267419282ff0856) (ReplayFast.packedGroup 6 0x11542298c510772328c32f838b1bc20f4429b80e90092346200dc11d08aa113c06e8c3b08a6314487b801b06f9047622780dd1856115461d845318a2042c65180010c9618fc1fd840106ea0dcc8988c07023a31640a48c57098249b43b6884914e105262278de1041a2d8208ec2d525fd03a607483b881bb007c1dc8ca3089e026c06e816d06fe274417489e481bb328c00f809b07720d8c085809305ce0004227838b07a6037466383fb25ea279200fcca30772113c575836308aa2bd42298b070216024c1738001023a0e2c06e831b07a60c2c1fd8cc71a2a4bd400f8d36823b0ee4227845515ea0dfc0a4410b8772328c227811d02da0dfc0b7815315d6042c570416f994605b41bf83b9089e275c4e8810b86c2042c2588d3282a7054c651809307720b9c227809b1972311a0b6c455089e2bd461d809b13bd0476227811d03ae05b4623844f15d6054c04983b905ce32e20b6c00102161e741f9414995c20ba457f411d8292328c227838b02ce00ec1f9811d15d5059e6f28b608293328c1dc844f06c62bac0a98167029233f20b3c0931c51054e0498ca3028e0534661411d8126328c66381491a6903a668a831d1a6d024e1dc8ca30002024c074835706c6042c68f862d089903a6000816d0ac640f408e809308aa113c61d88ff02de03a484b817b02a60df41ec88a282a7158c295859500fd03a6227811d012605bc2098c1d188e03a400085730c8a059c0b0863f02a505be226816d023a0ff422788ff08aa30ec0008563207a03a431686290602197c2d885bd02de301a180c52b234201fa0b6c11d012603a40008455089e0ef461d8c4702da0c04311841502f633541bc90f706f90c060748093023a113c623844d02db180c2278c1d000215cc322816702c218fc0b6815398b6054c575411d823a1144227845518d2024c1bf80dd18a50476228844f18e20ee461a82e918a5042e1dc8ca306ae0d8468e40dd8772328c000835706c60d8468f83d31a39024e06e810b07e611542278c3b01ba042c1f983bd01260004228844f06ea0dcc08e830122a244c460a4301877a03a400085730c9205840b5863f089e301c89891031fba101416a827518b24604538411d86e60dd406e810b07e60ef407483b905ce0004227811d22a2101405d88ff060205bc2d885d10072204c6cc8c2a82df113c62c80010ae6058431f816e860303a4000857302c218fc22782d5060104761b9811c860331640b7d23b14e1047606e810b07e6113c07483bd023a00042b9816102d605bc31f8a71247631641f28c2b060e275a08ec0010ae611440b0863f089e0f6c97f83dd0caa05e42088c8524762a12085c00109aa0c0424d80dd0216158c81e9151080a101c008845906ea15fc927925d001a1e42085c00109aa0c0406e810b023a0dfc01d879c8603126c313854b0a1504761dc800101ba042c1ba830109aa126c08e862100221162180c453089e0f14619410b89aa126c23f8e1281bb042c00083b919461144229844f01ba0c046288c81078a0d8c1a38c3306fe0c4a180c0dd02160dcc1ba83030002466c07483b9194615cc0b0863f089e23ec97f86510db634bc1b18a71180e48ec62c40dd82160dd418180e90772328c1f083a10602135406e82e906410f86000857308a2058431f844f18a629c4603840124760b5462c43a18002042c1b9919b01260ee465183631a2a34a467783a10e5219fc2b8830919423d64674410b8002466c0498ca3077200cc16b845508a6113c27c810b07c20e0c4878c3b06c60f9c18083351a2a34a46778ced1a6e3284069850087cf000447d92ff0abe45fc69743e180020de41dc8ca308aa113c1c18c3b06c634bc31684d5099e4bea0a9c2bd02a50c0e000919b0606042c1ef889b22610f16229844f18a20ba46364313a41e34ba181c00123360dcc8988ca308a6113c189409399460004229844f1e8a091c3a3809323363f34006830306e644c4189cc5113da026c5834303878a0d3c27c8aca812700047a287470606114422980930626451c1ff83e718610c4e1f08000812700047a287470ee2003412383130aca40f42118441111e024c1f98455089e30ea220c64908aa05840b5863f089e0f946358a7b25d648945f2442380023d142b28747048e0c4c81e81190b7a036c1ba90fd0f9219c42cd43f38772328c1b183611a690c4e2288453089e451c1ff837308450c0e189800107720b9c3a382470aca3d143b8800b001a00e41f985b30606167c2fe866d107e13641ba834e8607000424d830287e70c6c123911d0906126c98f880e86270c6c00083b905ce0c4c651836307e5108e8988c8087ff1154228844f18d10fce00087471e8a0fcc1f0c56501b63d1481e85bd02320e0c1ba83730f920f842ec83ec87e711542289147100230e41f3c37322610c4e18d82471e8a466c7e6803907ce0de41ef831287cf0c6c89883e71b310fc604d89ee87a718b40f443b9999a0e8e1ff83a2876733040a38cfa87474bcc00043018002126c26a84cf0076143a001c3010006327a1d0c55b01a60e8a190c00108a2113c61a83ed08020b5208ec0010936153c3b040dd8002126c22a8453089e19f431685450a96246c2218c63084631b2029c5630c5a1c3c8bf88ab0a8a0b52023c31d003f202c7164001803e328c000853119a9000e22a845325a5))) (q (ReplayFast.packedGroup 6 0xece1dc820d14420ecc4ab43b9841a28840fc8a51076f0afc00d43b3803602640548dcc8667131c2e641f994de29c44ab833314ea0a4400d820d1b8610c45108099083a29dc22681f8866729c43348957041a288400d820b086202649bc8a388017449c0058d4d008f0cbc1f6404180821fea005c92707660ccc9798fc5001619d437680471d150ece97985e484f3067c13c43a383da42d21d0c8c1118e1b52009c58f002500ce3038446805700cc6b3802b1b9d0e7629485250a4e230c927414f8d6a38a2083d00d0dde053a05dc107017632aa083c1071b950e6e06782350d41066e141819b0f590e06094914286b3191c29d433d8a0e46f2037c365003500e619a8039067e01ba118ce291d8608c4758417792162212014c03b206e05dc1c3820f06b200a424d850f0a66135475485df06790d6601d820f070e19c41ac84d709aa24a42d643598076083c338801106b2126c4574359a06e05d41c390fd0076083c29981730ce2004440687d10c9e11cc24e8631082e0d6428a81f7126645f4819833f0d7235f454380df17ce294c5f489af0cd63ef21acc03b041e02ec6a94357840e07540394353813602743d640f781ee24ea14cc01b05321eb21a0d21b065301fc713431996aa131c5b242f58a9e0c9c859402d806a00b2172d20300fe38a209ac4c70269000e116800302b500c619482e50062001c8598f0c85cb0ca41e7835880630ca417a846f1f8a002c18c83cf254e001c86192fd1ba63c3c7188ed705ca00c477d433d865a3532193c03b064e21bc2b5433b831e1a72190c0b5019242345c741f3845a224a0f3c0e911ed074e0cf877b0c8e0962019c033005e34ea07bc0f7064228120e4c1c9003506f631186290cbd066618580bd0a66356a0a7c12f037a07ca09bc6a90d5a401c34c814e8037281c575897105c225c4575801b15da281c09b8acd021a19ac13e8854828b400c443413792e22bac00d8aed140e24448f3874f0d321d343558aef0b6619ac03190d721d22abc0b486df157e081c3d6813725722bc200dcaef028a074c5758971031e20a40cc84650d46117c31e8af1082e083410587ad155e02d43c7801b0d264c5480690a715a906660e989710e9e1a640cc80c883a725c40318a06828b2bbc1478acd140e04344b8806304ea2bac89686ad0d32051456e8917033302d41058aae828b25c45778a0700c60a3c566810d04ea2bac89686ad0d32063c7f4837f15c5006e34684ff0a0a11ec00d891c826f2bb457592b70e9e1dbc60b8145026e281a0a2caed0cc623c413a828f140e2b3403191f2826f2bb457592b70e9e1dbc60b86990e9a1cec35584f10316432c32388f1098a018c874867515ba05a42f38123026e2b941db860b0f8e1eac30c40498092050e33a88308177079c0a1854f041e07ec2b681450ce2177c05d8f8c828b079c987414383ce153c26b87f70a1a19c46a6859303a602ee2fe84d70a9e06640a28631071611141c088e9070e00a419a832b105602ec0a18e8a864b19ac39781650f3505162a78144864303c407a8a4e81ef03c40798abc80e700ec0f5404b9162170429b8321064a1fdc10780f70096353419688f48097035c025807321e600a2192c53707150c8635f84c30642018c1448641066a3612190c4e506a6130c51584db14e202746eb431f94a228642798a5a863b0cdc24f89a88627178c32785b310e906b60d6927e861304a422f43078a92197a181c8bd1e2900de4c88981006e2632180c37700990ba62fe82ab03f6197a073c0e70e490b86334806305121f2a146cd5f041d05c61228439128505be44385b682db3ed40f5416b8f6a06a20b0cfb9256d054e008857e804707b4011852c829307ec9224001800212a208ec0012221042e000914a81fb00040b840e980021a2a06ec0010d65033678d83bb1c71024e2c685950a55014e3ee81aa809300a41f640478c9e24ca01bc6691296043414087ad20de262200fc33b0649006e3108340800b36446d583bb1aa9000e2b482388003000c6678001000a336c0da8cca8003335400f8000800b000c000801b000a326c64b801f865646e200dc0030036007c64a889119e1007e3d280058006333c448801a800733540018cd30746333466d919519261a9433d86fb0e121c54000801b0f0e001465a83bb19ae22840298cd1067a337a001c01b000245746668003076a32d4002c6530035000e00286fb0cf61c9c35292d5000500162288453003e4b541ce839b000a033423482ef063a0c7c64f8cc5003600dc07e401f8e5219fc00f86a5000734b43528309000633148c88ce6800715c464f831d0005007e394867f0ae2011c6968c9f008e1ca433f830900360cd41468ce680371144227801b1612328c1f88c528037042c65180010c9211540b0816b0c7e114c227801f01ba23fc6288c3b00360dfc6f089d718ae2d84024856307f60ff4170844d1172024c1f283d114e2316432f92250a5636a45ee4093889e114c628845518760c2c7548ba514e2113c22a8c3b08a6314494b8f93180d0126229844f18a2115461d830b000215cc31f9131180e29c404992ff0091024e227845318a2115461d830b14e244c460380010ae618fc1f28049988e49bc62c401b8002042c00d8379003e024c1d98ca28037047406e810b0002006c1fe844d117218b4459844f1856) (q (ReplayFast.packedGroup 6 0x17f406081430ffd030609a85fd12e619d403f87f1135e38a415f8989040e017c49680c101ae0a3c3fe89bd10ea17740cf8e40826b25cc4e3837d00fe1fc448c89ae824f3e4c606411d81160322073c20700bd019e58280ef17d501664b982c3135d00961478acf182605f45e3402181ce19d4012802117d2279c5808187002229fc496806700c6035c1478281181e31f4390810d0bf620640ac864d0d5a1a6402c40e7804a00845f489e718f60a1453f84391096019c03185fb01ae407c20b812718e900960108be9038a31ec14280250ce22c04639813113ce061c53f884b00fe019c03180d70526079c17282b5184617f4129820721e6039c02f82cd016a04740878c6f264e44c41ef865f232a420409a8c2e83cf008421d41c5960231cc098802117d2279c0c38a7f109624b40338063051e303c08682cb023a02d402f820705ca0afc1fe4025960200845f48c7d05860b9453f402194fe279c0318025004231f40e28c7b160231d40fa857307b900960108c7d038a31ec58089e7123e303c53f828b0412308c15e812f0bde079c6378fdd04220a743788751004a31d20f3c12f05920a240318661030e169408790b10dc647e489581e70d4e131c25d84bf0aea02cc05b86ef02160b6426690d28043071453f8021181e043463d828913ce018c580818700d2430444b4021851600820e2c9e71602061c63a8291050231f42c881c514fe00840a18c2f181e18d413e841706110a0663a89e71602061c0b1910d16e61d3c103869900be0a0453f44438b220712220c43526ed10ee1fe8b0117d20afc03f884b1c5110e649e859b00fe212c71d4281816a439a0fac22d14fe31ec4f3891f124231d40fa802518461d3410486ab181e471c140891304222492215d31501ae40da214c18f23821fb440d412d88663eea083c66508664452033c07f1096389a02cc9e71fd23192010c021040e0ff44f382091602308c0968099057231d475a80688043017c1048021160231d461189e707fa02d415c81070d6247b40344021840e017c53f8b0113ce31d405a806300b231ec334802100cd016681b81750ce21644428814301ca21743908059128904b6096812f23e2308a052c0a5101110767648a24876f07ac107439f84b61c8a06bc54f07160c9c06b42058c9a48ba0e2c0290c9e1ff20bec2c3073d0126153838910d5004e336801102fa083c00984d709a213542d882050709004e008817d041e004c02485e480271884009417d8a06142448e887902fa0e1a060c07f0fe2389a034c1b913aa0304614806900e20edc35f808d03890ede0608c2900d2031434d8773076e01c40e28dc307150ede0608c2909ca153c94f8c48838b019c2698b5e80cf2754103805f016a0304614820d18921314033851d0676311a060c1b9018224b4623818d13aa018c0e2820d040e312402f866b05c242e48d78c4b18061cac62141c581822d7c116801b128201fc4e640c183722f5c060820d040e275462483b700be02d40318c4707421c32060cb5f17ae06e406083b70416275402f81c518060a2c104841d0152306c00d80df18960ae41448de2838b071400d43b793aa311c0dc82e118960df60a1884281832d7c62680c11892311c1db89d48183082c02f89d5016a06e40318c4d188e006c1d080c11f72364a045c86d00d2019c4ad40838106022c1be42c185822c42211c2cf0ad10fc605b851b0675050e14885910052050c98441f5830e443480483f082c710dc0b141c584fa07d209bc063057e071407781368443120411081d487cf0f9c2e64415a08a3532209c84f1801104611686f487fb2df45b187ad16e610ec51680f1030a263c1fe845f0e961d3c8038699200a1782203c43f0eb510169ba889688030a043b143ff8502244a1fec35301322d8a1fdc1b50366096214cc299079e0d0a1d0c7c707422292061c06301850fce432805e850f0a1c0b4870c87e310dc28f809902a902066fc8d45010236c21f3cd4f08c10f860ef8822802719b400943dd850223f2174c67105d105e60bc89068113136404443db88521292112c0110449038616780e087b3389c71b81b11c410d0e1a189ac879f0f3c14c43d186a6264404f8978879f0d4c04f897e82c71e0c88681650ebe1d2a0a8c43324a904963a6874b0d56401c092816302a10eee2188ea111f2117a1d9d2cd1355041608285cc837306e45108a71009629dc1d98a7312ae0ede3d1801a86df0b140c4843709e21e4c32190828373012c53b8a710766255c53982071472446c537414f829e006a025c3b314e6012c26184c514ea0eec535404b80960b3c13a83b314e60dbc53a83bb21360a3c0e083b714be255c1038a39016a06e21b7c36f076e081c51c804b04ea0f3c3b6878514a229bc2be85cc879f0ecc53983c58cce1f5a1b7c01b14e2255c025828b14be169c2158a6b078a15cc6c48a6e8097012c2b98a7100360ecc5398a6f12ae446451c8207076e16443dd8a74809719c41d98a731176255c025802906de29d21e2c3b314e60eec53a8957009619c445d43bda56e1d343a787850ede25a21ddc3bb0036255c1d98a730b222944537807f0d6a38a415f8a21040e28e488c8a7087770ecc41d82f585ea035c01443b98ce2094c2fc862e876f288405483b71b9a0ee400d43b794a20edc510414f80fe053a1dcc09912ad) (ReplayFast.packedGroup 6 0x41433782d920c6073c2b491da820b148c0a4820302e2476a025c04b0d0e01c408283ed1add041602581050612370c2ea85890b1e01c43d6807f02a61a1c0de8d38809704141848dc30a9e012c2ee85d50b12163c03f815303ce05ba025c309020a0a4c0a08a2f1296153c13a85731b8628ac025818f1c5e289c99387f906763e7a0a0c10505260c242a7837f041609d42b98dc3032e26444be8987131a26148e1818d1c5e4a8c3a4898b201a4c9c3fc811921121f340d98140832f09d40c58063163e1a5c35581ef05f642c45918b6b16c22de419093270ff2046419c87cd032d07be34c874f16fe2d940f78b74820b0c2410582750b220a2c082837f046a00dc080c18b0202018c19982b316da2c945a488950d250cce0c5806305f60acc5a388a926c61a5a11ac94b142e28bc50d8a231456067c11a9088820b0c24145859104ea15cc038868705ee041451784c71ae50416105803706662c9458c84c7020a118a199c18b016a032434b86ab0f0a118c1998b4886771524337837f127d0c9e03182fa861f2f641a043098cde153c45d42fda006353217bc2f716ad0bee1d891c285ef260c50f8b5b0d0e1fa2040c0811afd041e04e810681ef01fc07b41d5a1e6166c81d81d485cb1c0c128408d9c8a077c6dc406f9db201bc2988dcc80df0cbc17b92f306b63b7c037838b0aa22202037c08d1db61be403742d9925e43ca165c86902ad0ace9be8b1e853f0cd4765429d921642d214ac18d031e2552140c179091508d636c87510d8908c61f48eca82af08c40ab8e27046a3aba0a6c54f07160a042a781e9052a372414e814d00350a7614f8281052a372401d80d7053a006a14fc2951b92153c0f4828101ae006c0a68232853b09341a1414d8c5a3aec0a68eb085030a0426d8dc8852b00ec05442818a9e035c35f803b064e3acc1b08ebb07a6093411983ce84b71d7430c40f781ee38a210cc25d1285085e218806883eb10b450541e7888a228c22641c989e6321a0dfc44d037d07160eb830e81df06e4077801a837f0e84946417d85f60eaa040c3ad036a02020acc3d70301050e74c807e826b082c32c40d381a60862093c25b059e0b44391407580ea43ec8a24123877e1092003c531094e36cc1b28daf05fa0cbc0038da6824337f46e5411d9f3e0702089c1fb08ad042e6b28d4b048235da07ec2b31b95039e27784332621037e1168bd881a3147405a833a81832a3403189f6816f492c07880f3158d02966d18d56812b075c622408b83ae016605484d2805b1b2c7144029805a38aa012cd7f0391004e5298059004a00a404a805f040e2dc46f6808b185a019406286970d56004c6108209181a09f4231401394a60164014809500be00941038b71011630b40328ded0042031434d87730d2a401c57f82910092427420b80a518f216440098634814b13c494f409580522bfc012829100b2294c024867500420b3428e80b5014a283c63c90df185a02dc61080950bce31b205bc209024d02960f68025041e0a4400880a4812b17bc097810f089203f460686f111061e7a045c0291bda075c0128021012a31e427880a901150256148844281170e8422685111c3100a601282910052025402d808b07ca353204ac02100b24adc3a786990cea294c01282910052025402f820701be031204ac049016a4adc3a786990bce0472014c05914a601240108029090a017a014c059004219ac012822d14a6012433a81ed040e00a43d68b6f083a218c430810f256e46bc476874d0e921d3c13e8b690d561bbc34c8b450a66048c06480c504121edc07680eb02ca02c40598147169e17ac3418681053a0a7c37086cd042e11ac0df4029804a081c02c80210cd608b452980490cea00a4416882f15f6018c08792b7235e23b43a687490e9e09f457986ab0e761bbc34c8acf0a66048c06480c504121edc0b280b10166025456c85eb01a21a841e480cf0c8e0a741f090ca80530164529802102c240aa012c05914a600840128029016e2b0457d810f256e1d3435580630dbd02de529804900b200a401080b7256e1d3c34c866b21ae40ac02f8207243502de0108a53256e1d343a786ab0d32019e87481690f2900a603f802914a5009603f805914a60094014caff17ce03bc014892d1c4d00a60778275051e303408681211c521a9c15f900d0dce2dc40e980e6804b016452980490cea0044010866b004a2b04031892d07022b7c1f2802900be044c57980b70e1a105c2f380d70f8e1a7c31940298cea00a421385e715bd00a61478f73159d009602c8021004a017c3b58068804b009402c80210cd6294c008820700c600a413a80d707022ffc8dd80ef01322f54671869f21a900a65298059004a081c03180210cd6004403391bb01de026485e8ce317aa105c34f8029203d019e5298063004219ac214402580fe0164529804900420304073866b004a435c886402580fe294c0338beb00c624b485c80251c4d030606087a300ce2fac14a8e2881832ccc0be8b7680b303044f5810b00fe1fc402c8e28821703044f5802113ca19ac4b98a53026a2624103805f0a3a050c4f0910d0e9a1d24374810b138e08244de827d247d042e37782bd0bde042c49b85ab04221e7c4de414393ca008452981351312081c02f8427139e19d414885e6826b25cc4f280c113d60dbc01040c1826a)))) (q (q (ReplayFast.packedGroup 6 0x57409c41099ac603fe14f8070816f2d845b3898510b24d4c5a6409381fe16f408c87cd051602dc1c3809301b902de07f87f90b7a04643e680b705163f7410e81e9041a19dc23a80a91a9a176c7cf85490f9103fe145838b00e203de02580dc816f0a2c98580b70096082c08b80e9a32a037205bc119051616f405b838b0c161f3406ec3a1089a09c205bc0b713b2275c4ee81b9003608ac007821713b623941448584816f046405b8c5b18be0e2c06e8c41035e06e206ed0fd18c20b840dc40b7803602dc1c580938ce20a2c18582730126050205bc1b900c6003c05b8c5718ba363c61e40b780c6003c05b8c59187e085c3d840b785c232cc61d40a799ea0602052c0050bc9025634b86930dd240340e9408f8972479c3238350810f003c4dc40758b4a0f2c0b48160804710dc83b874b0eee401c3a486ef0eaa19941648fa7209a04bc0aa85ef0de6023c30e85570212037407480b300e9003e002866d04e5001601180b7001e00140118591012a02dc0f49315260e455c17982d70b1e19b42e08633014e073445f88b51c663a546d187f1010e018c7da807325062862002c02303d21224002400fa05e0a72002c589000a434400783ab0b1e0be401180b705e6025416b859101ee0ecc0528d3901fd03de0118591016e07a498a930722ae0bcc45f40058046164405b81e9262a4c1c8ab82f3117e02dc01182f3012a0b5c2c883b3000902de025838b05e602dc01182d505ae0f9419788b5207102de32b8023053902568ca81e9004649cc8b08591012a01fc40c8071014f0b5c0e688b5266102562c881e9004616242c787670a5d008e2c4858f0cda188c04a802302a61edc32f881905aa16bc3399041113d008e04a86230c5a105c16b85890b1e164405380f705aa177419a8edd004601fc81b8e290fc2060c3f8933710ca02dc29c8be081ef025476c40a78c460e140b892f3012a0b542c880f700e23d7204ac5890b1e02540a9816f070d0256311881905aa3b2c053859100fe19b4311804b0b1e197c0cb82d50f6e18b416b860b05ea0254500827d1575025616a809503b603c473d8e79091e0e1c1b6834709c639ac4658fc11b81076e4a78a1914b629640dc82070ed628ca053c623103240dc0c1866d0b2201fc025858f0cbe065c2d882d50f6e18b420b82d710ae0b7417a80a703b62fc405b925f17d9076e0ed830702620e3c52a89b117de03c49c4430794ae26cc5f980f10603026419241db8572075c03f8fa31ce2076c1f087f1266e03c47978fd5149a072c1f940a795762b0c5628ac7014e117a16ec59100fe19b4311865f0b6216bc16a87b705ba0bd611d8e3285bb215c2c8807f0096105c16b82f5040e069c18080b70fe2219499b830705ba1dd2183c0b70fe2219488c9336860339e40d88e4085eb01fc59b921b24be2cd2179c59100fd0b6620780a285af012c00942b38bee2682135c49904d504b6332812c85570214180417982ea05e214ec1e9203d05360a68ebe832b01c44914185832a0e6a092c18502490a060c483ba84e707a445d406580ca0bca091c1df024508d62a88306839f137c0e741878312061c4c6416182c24dea113c3fd15b602644e4421f853226e42e28de8840b0f4400d8b650132276a0f4c54f0716153c0f4854f05e9080e3cd816526ed07be0378ed4838f087c0e388da81bb0b3405a80dc83cf06e4031898480d306e40348b6516ce15e49034111850a130c2fa8647116d01f603e859102220fa209dc28b040e0692056d27303dd01f62c68595015a370c1c387c102de01f47f940ad822245742c685950492370c1c5838710260cdc0b7830d015a04ec03488110b22163431481bd095a098c74a413b81ae16442c6801f0c520a2c25640298bd200a2088c01101ae02a446591670b2a370c1458207034a044409d901f03ce0e2a09dcdc3037a024c1c3411181ae370c32a865b0ece044422284e3068e0e1a008c0110bfa035c80f80110276464c2b28227015207941f5811901964cbc1ef837907c504ee2fe88cb0555004633882012326187c8b38dc301ae0b3c99382030f3204ec149820500220e1a102c58f0a260c441c34203a64e177414984a311323cf4451932e8403081c0544011802208120fcc01108f907be00884708127004404940278022009a0f3c01104e50446008811083a3004440641cf8022162a0e6c0110d3d065e008867882e30044326416f802214aa056c0110159050e01e814282d70b5c81a85b48293035c08283b6826b081c4bf408783ee041430089b9059e19d414788472512021a082c1f70c020a2c16782d104024a24140408da29a0692025c20b061208340258dc30a9e02346a681050b2236942e98dbf00fe1e040de81cf127207743d6921b1a7238a462a82b505062872082c20d009602346a6820b0612370c33780110a9e04142c1916507d20cac74588c503ba050443a81351072188c49c41418b7a25ba082c20d009602346a6820b0612370c337854f21e60fa41878cab03ba24ac0e881cf239a00542fe816a811b4654025820b061208346e1854f082a05bc14e861a80970834184854f0416012c16781051b8607740468719001a21c40e6408d8612370c2a7820b00960b3c082824903ba0a2c46284e1028201a40fc801b01e238a404682b910e2104a0a0c54f1f3d04162a78dc303ba) (q (ReplayFast.packedGroup 6 0x26e434d800f0ee63e0c5fc420581fe358c4da806314b107be1038b8a83cf07b4023417f82fe08620edc17b1bed074e07f8223066a150c2f2825113710346081895101a228d20e6c28914c1020e041827d02a907064b2827d138503de039809901ed06f63388272835f065c51783bd145506ae11e89b48007000c113419b8006076a0a4c0030291004e00180128043000c010419780060ff20cac003063d061e001819482f7000c2ef4179800610820b8c0030ef9059e001896282bf000c533415d80062e320acc003148905560018a8e82a7000c586414f80062a2209cc00313e504a600189b68243000c4bb411d8006296a08dc00317e9040e0018a628203000c50940fd80062f0a07bc00313f1037600189c08193000c4fd40bf8006268a05cc003181102de0018bfc814f000c61240a180062ef204ac003156902260018af6810b000c644408380063062040c003162901ce0018b1280d3000c5d3406580062f7a029c003152101360018c8a808b000c613403180062f12002c003008a0e2c02983351d16000c0298fc3070e0ddc01881bd000a0132029c00300a60e1c1b9838b0c5a01cc00180651f860e1c1b98031037a0014034903a80e7081c8ba81eb09560c72034c24504be057c246405380063f0c1c3837706e6011401881bd00a60b3c0c0826500d2000c122828d01f2413a034c0050525014e0298065808a186a029c0031f860e1c1bb838b008a00c40de8005066a3a2c026c2cf02b20fa2025c1eb008f000c10740458c52188c3da804503f2000c6e88386808b000c314838706e60e2c00280310c461ed40de8045104a464c8b384ab063a32dc3de8807027206aa022c003071618a4002803121e63be431187b50ac206f4316804500e61ebc99082691089011631480050062188c3da90f31df206f431687e503ba0c3c13182cf00a500c60018375070d0076001838a802b3acc7738a4b03dd002e0018386800f1d4c16382ea8007153c0038dc300060052003c01d008e0074003832f002a153c6e1800380063e7a003c01d002a001c2eb82350a920e0c0388003001608340018dc30a9e1a1c08e820d0416370c2a7803103ba020c2e4401d802a000c6e1854f0605005600d8015000e012c1068291029e236416282bf17c5005696081b9000e0054022804b0416083400e804d0d6e0a2c0328b67163a2d945a18661232a10042d3819f1aca183405c40659b86153c19a84d2809b083402581e70d6e016c0038dc30a9e0a2c0e24045802a012c106804516c226143d481e711d901166e18b0a802b00540dc804b041a00741bf89d318822d748ca8063058a359200ec20d1b86153c03881c1003a351c0458318803b001c03881c11aca083402582751b86153c1028315028e131c6d9831700d100566e1804b041a00541bf80710382350c6d68205098e0c5200ac9d318822d7404c82c51be1001e00380f68017370c2a7815d1ae9001e0258071066a0e842268f108007001c0058003000e0dfc0388014800f001c1488003000e09d41bf8071008a0834147804b04161a1c40f8d65009a0204032898d16462d1c0c5801c80cb066c0328992810323cc518406580ca0e045938b4b0c7618f40868278809b2d5c4c18b41143e2c6c14a801d821a02d404a80c8800f0834026800304ea0dfc0388045003a1a1c0258081000e02142638b7e810b1ea42638991070228ba003cdc30a9e36b40038dd6803b000c1bf8045003902065b28b61130a06e409486c4809b000c1bf8045041a0dcc0389287003b09d417b40039b8613e42a781eb003a000c13a804506720a44145820b006e040437b401d8706249c1c18045002a065c3d6818702a600542c9834f08f2370c2a7820b216a084a00ac045002a358c00e820d03cd00760b88015808a003400a804b089a020200ac20d1ab9003600780dc80070e0c006833500063b2c00683350006370c0cb86770096082c94e839d216a01441a6846f08f612bc41a85991ff2104410f400d89f2370c2a781eb00063a2c1ce8015008a19dc025820b001a2f6200ac003002a00742d98e8b041606ba00ecdc309f2153c0228003002a168c0f58dc30a9e14dc6a687ad065e061c01581211d8a059c14c82051ef619a4232874d0f0a172c2be8ed101fa119a00ac003008a370c29b81971a9a1eb41978e8b073a154411a893f0696467c303823f016d00360d787b709ba21ec461834e800702240228339041a0b3c105804d0a92012c33b800d0caa4c9c00e8155002a05ec03f8002809b286458b8b3112fe31540c58320802b012c0068655264e00740aa867709f201141578625002a021402680bf020608e44708c551ac90216993804b0cee060413282930bae0284081808481431f0c042c00301422384793401d869e102c00ac015003a021408d8180801b19dc0228dc309b2197c1a7919f001a02142c987b311d61eb2044c39d0cee0b3c105860102f2136404480a6832f13e40cb40819b86153c04041af834e371c0d240459b86153c0ee84f906fe075c7c680450c0e1f9411a81af039a01c474a41cd8bae0fb20d7c0711d15065e6e190ea82e3370c2a780fc82df10d42024161845a251a05bc85b016d057669d835d1ad5054e0a981b882ab20648bd415386fe006c02d898516c22d747f48699066a1d3c8e1910d16ca02945b34141848e) (ReplayFast.packedGroup 6 0x25241b7894b00ca257c4ad808712ce17b40b38663129204c41c49093119e257400080b512a6081c104894d12a20b3428e80ed00d62592076c167129a147407a89490cea0a442f38955098a170a05ac08712ce25240b3838901d9021e032895f1292059c0078961054e259400f88dd00021d343a787850ede046c4a8828b041202d44a987bf12aa1ce44ac808712b903d6032895f1292107c4b0406580ca252c4a4816712c20a9c4ad843101ea06e40e4800f0986259207ac94912c201944a5816706de259a04fc96103d2252c4a48167037202a404f84f3086a3862032c96102ce03ac4b38663040e253428e8949071244343a687490e9e1e14806876f01da254c09f8607055e06ec07c800101ea044480081f112a206cc4b281b100c903e610380eb12ce059c4a4838901da254c303813f055e06ec8868749201a1d644a880f582ce253428e819f03e103b6886874b0eee401c3a486ef086e17bc15e82b7209a415c81682e3000103ae103894d1292059c4b082a7037210d480d874f0ede003c1e28964816b059c10385bf1299021e1858534803f007c043857d071228341428e2e803f021c2be85c1016a252408092b70e9a1d243c2871f003e280c2de811922620f7c17f83ed06e2498450440b581d602d4043857d045a252408092b70e9a1e1400f8a030b7a03b43d38fdd04ea130c2e640ed8ce217f432f84870fea0fca075c0870afa03b4075874b0e9e1ddc3b78a15020210343d68207090e27fa076c087129103ae0c792b723f6014a05ac57d016a08b42e0859b01d502d605a842d037102d62be822d016a03ae03f8e3a816b17042be80870cd211743a6873507860f041c682e70f0a007c0f4822d0372002c03f8a0301d606844108803088a464c09f82cb0c3e02d2075c00506e6491c73b40b583d208b441080111199021e07a84310b8208b42be807f1c76166c0c488dd0e96401c3a690210e6a0f041c68087098607a40af9315000a112a043c57d0862062414283e6803f09ec1ea40018002007c4d7406b8b4e0c1200fc01f0002017c07c818f090a02d2032c28f0211008e01180eb0535007e103801e804741dc3a59007031e008c0769056803f00040328b328003000403287ad003e00041038aaa803f03e400f8417085a1064035829d0bf62f6a035c06b003f02d400f89b901f2478c3a7876f0789007e05a851d01f2003c00f89bb129e063436389ac803f02d49d180f8800304744dc800f01f210c400f80b50a3a062480d874f0ede1d2c803874d0e6a1d4433580870f7226ec03f894f0fe2150429f84271c5212f425b84e70c1e184c00083c10e6615640b5828124c606d410d408781f210c400f82d90169007e07c8431016a07a403f8087089a007c5c383f3172213bc740401f825203e40c480b50862406c3a5871d00ca1134096801f040e2cfa096c207165d007e0f4809b09de0dac1b4800b0fea0b9c19c80bd02f6007a094c0650269021e043811d823a03e40c480b50862406c3a6878500ca19c4139819b0ae61f3a08ec06501f210c42e0844d023a062405a901b0e9e1dbc1038129078a2e42094c5c10b3602d42bc84c31f5d04762cd829901520cf470d411b8b4e09fc2618866820f431420440b581f202d44dc811b025102de04d8440816b04a40328197016e02d4103815c816f03e400780b70cca0474094818f21ce1a643a791c080cb041c09480f900ca04b44dc800f016e1f1408e412d820e04a407c85c1023704740c792c3064d041e08d810709e626b208dc11b001e26e408380f905c2075c0ca411ba486041e08d806b020d046e096853d0ee61d443b6878503d2041c20b86350ae6003c4dc811b01f104b600784c31371046e2e691e704ea060c81b410781f2046c83b874f0ede04b40838be3001e214c4dc411b81f2041c08d412d81f2041c004811b9376003c93489b8801319ac0c7907726e24c4404e8fbb0e9a1d243a58755167a191c321851b0a32145c9bb86ef0e7a1b4c38e816502d202c4059806106d20dac16d8323092604b40b883f7068a235c38d868902361af410a8133001215720b8c2db01aa0d1446b87050d121bec35e839705dd04b60c981e081ab0e6437d82ef072a0e4c813400989260c8c16d812d023607840c98297001205c41a287170e0a1da437d826b0fb203520b8c3f707321de4135412d8e361dfc1a2826b07ed046e36881c303c1041e07c866b06de13c408d818f02e241dc85593712622096c3a58b3d0576146428b84910da61c7400d809d025a041c27a836b0162018416d832303c2064c0e186cf0d9a1c043ab857705dd05c6305806a823703e41b7896c81f305c459c811b136a03e45fc8a59158e06ac81582c509e21a5436981e282e305c407c8bf882e32b1c5ee811b136a1cdc0f740f981f2003c9618a5881f329640cc811b136a03e40f4806309a622340b88bdd09e6394a0ccc11b136a081459c8a59040e066207cc205023626d452c80f903332e2c05a8f9321d22f2434d828f0ee60f144dc40f994b2081416782d100b6007408d89b5040e2ce41058be501f226e4149935b03322fb207cc20505a20b3c02d8a59040e2ce41058be50a6602f42b4801d023626d4147800f17922fe408680f90d3606ac06240f98dd61dcc7c1864704b206746a9832d01f23aa2105c9b50316046c28d8cb31fd2))) (q (q (ReplayFast.packedGroup 6 0x29e0538a42811f02d405582e10fde0e2418d80bd06da130c95b92b309720b7c047874d0e9e191c28b851902d202cc14280bb0e761dbc000853d092a024c51f83cb0aaa0f22055c0b50cce130c03282890faa04240558994817b02d426180bd0712030417087bf1335030603283f1147502f652189a119662eba05dc1cd051209fc06840b5817e0564050818f05120bea055c28b000204ac02f40a793422e540c591f6814728dc5d0899705c22e7a04ecb9b057a2aca046c1a5011a0cfc029409997820b0c559408b817e018c0ac4089934e018c524408592d6018c4ff4069974a01a44cc81b905c22ea4031801b001e2eac21b828700bd020e04186110c2e3b82041cedb0c263c7201cc653007201fc1248082807300e4007844c807301fc01c8247010706f422640398072020c745809f03ee05dc4808055034e05ec32d8114810707a401c81eb1d16027c02381fd03fe00d40bd4073840e0d5c482847903524732035c063035d01660dc920b0372275c6a0921121d10136515898d0506018c6b140498636007200fca31003e264a022c66309de10fc035402d831e05ba011c12f0cc610dc15b802280430b44211400380420fa4007844d005a004c0108003052201fc00083af075207ca001c003005a075c023867505a605cc32782af03d2072c0e8802f00fe0b94999402d8006003c33a802100ea0cd42ee85d305a605cc0ba80e5008a00b49cb82ad0cae014c03f81cf065612ca016c44703ae3d140168113008d01160eb83eb25f24bdc08984e08007000c00780588007012401081d707d20e240098047016a01148fd842f0cca1d2c803877700e60024001812101120134476400383ae0b14001407389e203ec9aa89c50f462b5a022c389008a19ac8f3874f0d32020c03982b914d240ac4e5408392f6285412a8af8808b020406480450862026415c8c8c80e719ac2188d3d0b52028c3a589cb01e21aea001d21301e2415c001404983ae01240398083010a04e400980990116002421e82c501e2030a041c04901160b1427880828117022c0398049066a027400080a700ea3a2a053c2911515027603a8335057e49ea045c07303d2075c19a80bd13ea003c4fb408383d23b7a039c5c100b300841f4404d8012018c0904049942225d40a98021160e0cd4031935b161e01240848d650522003c1608000809319d403a827504fa4e04568402183d20cd402680a3004225d4031808a80430f9402680a30092008403981210cd2006c04e842d1f7901261f2804d0146012402c897312f2006c261842d0391016602681e900ea075c95b874f0d32006c054809d09e6377c70e81b30189013605182a707ca0134053805901060b8446f89bc810719a4078843108c21d343a786ab0f0a1dbc1ff80830512130c13681250b9e077c1ac40838722037202cc0590106008407b8280814f01d4985890d000101663358059182227a448491f280b319ac07884311a7a1d3435583010382244c4e1404d87ca0cd405d80f1015607a40eb804d20920162026c1d7008e01d415f800126160b1415c81e9039a030408689130d4e1abc3738789234a084408d80a7009a0ba430282530b7207e2060c1e903ae26fc05ec06300b102ee1538075004231dc4f28667026e018c261800123ee4c2c60640ab87ca0cd407880bd1aca41240608e2703ae02ac05d40c183d2075c71480ab0e0e346c94c822f077215e406040bd87ca01d413a91cd039a240a05ac01d00ea075c6a98f8d078d028e0eb8008813f0934119800080eb01d404f81e903b9027e0eb81f7008d021e122855280eb075c05440538496055c0004035800a1132017c15b04a20002016c1e9005a18dc66c811f1119007e5c282e1170100661048000801306e400481970032014c0078065029e00842168101031e07a40aa866908c2007c09e874d0002057c3c2820904a6040c2b9827f07a900660328009029e065c0b18100801300240178a2b006a01945458a110032198c21f82c500d7101c3b98797215100be0178035801213cc515402f80ca0d4c05481e90986387200cc00f15190026335806506a600bc00484ef09e628c43d68a290ed610d40518a170e961c740078a2f00ea0ce41b380a900ca0d4c0058349068e1eb421a81e9144a006401a91a9091100d61da8827000a382a00cc20300c9002603280a906a6002c0f4801900121eb450b843501461fd405e874b0e3a0dac1b482e70672076a004c065006a10d43d185a9057e002201ac01d001607d4032801913fe1f7c18d836d031e19ac83b81c91f764dc49bb874d0e96191c28c851702d202c405980610e761c741b5836909260ce40b88ea905fe0c2c1e68a0c805f01941a9801d0636063c335841b1de61d243a5874f0e7a1c7434c876f006a1eb43ef87e309e607247dd865d018e0dac249802f0c86146428b8165016202cc06a83f6806b0194779874b0e3a401c3a4873d06a6106c7ea801d063619ac098879b1d8e01ac27784f30fd628c43f38a17001e28bc03a833907ea0d9c1da803480eb13cc0328353003a002c0c78ea905fe0c2c03a8a26806b13a427681311de61d2439e874d0f0a106c3358355006a0bbc1fc83f50df617c479686c311a6090425a854c80d701941a9841b07de02a40f484451c310196032806b088a027a035c06b01d6259a035c16712c2) (ReplayFast.packedGroup 6 0xba028c593074636dc23c8356800f00ec003403586624cc2012c0510c7200940778f4710fe00d41208def1ea20d8c7a14011845a004202ac1ed010901461168328809f07b4046400182820002025c22d0595011e049800080870b940004041845a061a01fc22d03da161a01ec22d243500e60f6856e806308b46cd402b83da045a014c1ed229d009e0f69288804307fc018401b83da069200ac2470001002e00e80078016245416882cf000e08b40059073066a006c0108015045a41cc19a88be8043239c2c982d1059e08b411c83db01960a4c12e803f04521ef40fd8220803708b40ee81eb243638ca00ac8e702fe494c12f803f0c3d00462ce800f0b3d002e003822d001600540108011045a01fc00d40118bba01e400883e8804300540018007045a01fc005831b1f62008401385dd00f243cc1f4860b059e001c116829309460974729852124fe4a1426484cb111211dc002901f085616841524027800e08b403f800b003500861978014803749ec419810b11c606cc1208e20802b3a54005c007045a006c005807f002a08e400a82d1059e17742cd84830c460154010845b07d206a444c80170ac605f2010c5dd0525006e003822d001601fc00a82390bba001c116800b00fe0054201823905a20b3c197801b04021f6c8b381a8803708b4149826100fe08e4021801b03ee1f4c2cd854703a9006e1308075009607ac0fe81a3032e1eb40c084c30df20ad40138b52802b049c0fe81ff0041002e003822d00fe0b3c41e88bf0aca021a003c00100160a441f6800b232a001c01c800300020a441458275065e00a4122804707d2005410381eb01c2006c93d40298002002c8ca800700720cbc19582d1049e12840148077044a06fa014c00b000e0cbc8ca803900060004145829104ea005410381491ca649ec471852124fe01040918028802b013c01b806b1ac9001e000800704920914005919500920cbc7a4802b00a2005493d928d24fe0e941af82f10053352c0d98e20802b002c0038003065600a400a402b9dbe3c6c7778e39029a033402c4029811e02a200ac0010492002c8ca828b05220b44037805d03d61a442ca858d0159001e005919500da00041d38003009200a4121802b007a0ac48258fc71b6a005400386fd0eca016c0418ea509f5016e6ba8f1f1e463b7c78d881d0c2900ae000800b232a0a2c148802b00b6394c94688e324fe1cc41d2405b8c6a000c8ca8275020a07ac01b801f035e018c02d8d748053002c8ca863500020124127802900ba01dc729935f251a238c93f835f0d0901de16882cf04020e7a02ec00100164654145829100de081c018814926be23ac02e8a1480df1eb402786f880db0cbc005405180a23bb202dcd770c2235c202cc0cf029620da028ce371dba3af478c80cf00f5011e03e844c8083375c71b8f211dba048c776400b80824114000800b00820a442c98feb00b605140cb87ad1262130c4c88b65100a2dfa020c00100160a2c148805900a20b3c74a804703fa0102028c2910516014402cce9500ea1a3c19b81790d0e35ca028c291051601bc054804f838a065c3d68931098628bc4c880631a96051c69d400b800201b40288207059e239c03b81e5224a0004145829100e20cc400582451db2006e01889011f3e006c4988ae9033e302c26180b88017000414580710662239c2c98275049e128407180811db20cc4473800b0622013c05782ab1f3e006c0dc8c05226601640a38dd480ef01b448a81ea80a3014409d406d9d2a01b4000833f027501b6000808b011200040f5807d048a02447a488151db200a48b39193027649fc7298477074a0a5c0368095035a222403b82ec812b394c06c931b26be17cc946406da4fe00a440a933105de1bec36e80d300d90246044849f02d902260008089049d023e00091670275022e0828e94810f049c0fe80868113081c0938e94810b19d4189408181c6071c482406991461e8201fc2a30542197c0c0837b03f6493401f405f840e00c202ec97b15a63e4c04040458cea01448ca883480470af4011403180be01740078045006202245e08069100a2ae2022c06900ba017c0228159148613bc1c480e70d8e1cfc21986470e9a096c37485730fa228d44ff8805222e05a41fd40458116017402f8063010a003c5598045011e0274000820905222e5413e81088117017c02e8063010a13bc0c586c70e7e10cc4028ce30e1a191c321874d04b6025c04881690166054437485730fa2205c556827d04ae041c0c28a5c810b0284332802d0129017602e8bbf00d2017402f80fd148e018c4028ab680bf01944d0838900be01a402e89a5001e269c4d080bf09de1b1c39f843304b6191c321874d0ae6054437487d1132a043413e8257021208dc030c2910001017e02e89a5001e26841c48065017e01a404484ef0d8e191c39f843304b61d343a785730dd21dbc3e8853d132a04341fd405d80d2017c04c80630116130c15980e701120e2405185810c8e029c520931109da146428b86430fde1fcc030805d0cce4acc042809b016e438c10180b109d5029e338838903d21c842b985c68147105c20d829d0bf6290204cc05f0116130c032828905660e248e1874d24e21e1427e408f97820264022405f8b82017c02480a280bf02d433384c3011e290c1448109014e0a2c000819100bd)) (q (ReplayFast.packedGroup 5 0x1e2c36481b7033a3a2a000c009000200ec0028675001a179c4cf80650026043c14186e4801307a40058009002a07a4002800b002e3534052930701fe09dc01a4017803207a4005801500b2001419a8013009a063c95b874d0e9e1aac34c801701e6019a00cc01503d200140058041000a01140848283002f003c0124015800a01541618639007a38a2006c00500aa0b0c02280711ac90026002804f0212018c02d4005800a001e06b800a800b0014001c01d000601d430d400580b200346a68005001e015c02a90451262130c0238e32800b003400a8d4d000a007c003800900b203fc028801905c200a4015803100460152002cd4d11ce1b042f286750bce10548c78004802b00346a6801501fe09f4144801b260e005a006c02101d2003c02a800d006600da006c00900b219ac03182e1005a0032003c059005e07a403288ef09de001a010c0590042003c00b801509860a247674021802a016401c86630076000403191951ac63a2c13e82890042006c00b87d1003215cc16a80530096015400985eb11a9000600081e6809b0004026401f8002007a02dc001035d00260008008806f000401b40598002065a020c0010081015e00082fc80ab00043d6403d800200f2029c00103b101460008838809f000406f404b800229f2023c001113901160008686808700044c4403f8002264a01dc001131900e60008b80806b00045a5403180022d4a017c001132100ae000887680530004439402780022602012c0011461006e0008b46802f00045bf4015800228aa008c001130500360008b64800f00044c24005806a004a000c01d000a41140028639000e19d4002806100be0b4c19f81751d16015441a80010035001e0028639000a001c00680151d16017c19f885f003616ec4428d0904dd00360038e8b00be001c002803b013e036c19f81430e0e010c00d81eb0072006403983e8800b001c00280ff001a004402283d90476227a008c05f000e00140e980ff066a003401d88e700220f6411d8ed880230e8c0b0890b262a012a002c0071d16017c95d8027066e00bc003800d0076014c2b2801108de00fc42f826704d2005c0258005001e004c541918f08da111c81c40059116176c98a80050552232c7cf80310049009e0178007001a127c029856500210036003800d066a186c02f8051003200a2006c0071d16001c006805f005e00ac95d8337004e00ce02383e8804f4aec003802700361e3400b805708f6016433a800f002629e416a884d009e00cc81c4059895e11ec237859702ee176c33880688057017c0038059065e00ac983887d04610166017849f00be45bc00d402f800e) (ReplayFast.packedGroup 2 0xe000c0f4800b001200140008d4d001a00bc14280fe801b353400280ff260e09dc0134001801200ec02c800500aa000401782850986229c021400180120004007803e8003002402c8005000201240178011050a130c2bd83350b9a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24601 : (runProg 6 (evenMask 217) (s24601,get4 s24601 0) p24601).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1.H1 := by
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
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
  have Z738 := (m.upC 14 0 [6, 30] (by decide))
  have Z739 := (m.upC 14 0 [6, 46] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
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
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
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
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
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
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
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
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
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
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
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
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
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
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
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
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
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
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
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
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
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
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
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
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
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
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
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
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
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
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3993 := (m.poolC true [7, 25] [16] 0 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4049 := (m.poolC true [11, 13] [16] 0 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4057 := (m.poolC true [11, 21] [16] 0 0 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4059 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4061 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4063 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4161 := (m.poolC true [13, 41] [16] 0 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4277 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4279 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4280 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4285 := (m.poolC true [21, 41] [16] 0 0 (by decide))
  have Z4287 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4305 := (m.poolC true [21, 59] [16] 0 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4307 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4409 := (m.poolC true [25, 55] [16] 0 0 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4411 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4561 := (m.poolC true [35, 41] [16] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4633 := (m.poolC true [38, 47] [16] 0 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4661 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4663 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5983 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6055 := (m.poolC false [5, 27] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6171 := (m.poolC false [17, 18] [46] 0 0 (by decide))
  have Z6187 := (m.poolC false [17, 27] [46] 0 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6225 := (m.poolC false [17, 53] [30] 0 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6243 := (m.poolC false [18, 24] [46] 0 0 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6331 := (m.poolC false [20, 43] [46] 0 0 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6443 := (m.poolC false [24, 53] [46] 0 0 (by decide))
  have Z6459 := (m.poolC false [27, 34] [46] 0 0 (by decide))
  have Z6479 := (m.poolC false [27, 45] [46] 0 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6499 := (m.poolC false [29, 34] [46] 0 0 (by decide))
  have Z6511 := (m.poolC false [29, 40] [46] 0 0 (by decide))
  have Z6515 := (m.poolC false [29, 43] [46] 0 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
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
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [20, 40, 43] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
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
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  intro h18 h20 h44 h72 h76 h78 h82 h84 h88 h94 h96 h102 h104 h106 h112 h116
  have u18 := negOk (f:=f) (i:=18) (fun eq => h18 ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u32 := (R u96 Z1606 96)
  have u40 := (R u104 Z2030 104)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u95 := (R u127 (R u96 (R u79 Z1589 79) 96) 127)
  have good : Claims4 f s24601 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z4088 u76 76) u102 102),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1167,(R (R Z4907 u76 76) u78 78),Z1167,Z1167⟩,⟨Z2329,(R Z5589 u102 102),Z2329,Z2329⟩,⟨(R u127 Z3163 127),Z7010,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u65 Z227 65),Z4320,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1404,(R (R Z5040 u76 76) u106 106),Z1404,Z1404⟩,⟨(R u113 Z2534 113),(R Z5853 u112 112),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3321,Z7168,Z3321,Z3321⟩⟩,⟨⟨(R (R Z509 u76 76) u106 106),(R (R Z4608 u102 102) u112 112),(R (R Z509 u76 76) u106 106),(R (R Z509 u76 76) u106 106)⟩,⟨Z1786,(R (R Z5175 u78 78) u106 106),Z1786,Z1786⟩,⟨Z2783,(R Z6551 u44 44),Z2783,Z2783⟩,⟨Z3639,(R (R (R Z7269 u18 18) u82 82) u116 116),Z3639,Z3639⟩⟩,⟨⟨(R (R u79 Z757 79) u95 95),(R Z4786 u72 72),(R (R u79 Z757 79) u95 95),(R (R u79 Z757 79) u95 95)⟩,⟨(R (R u104 (R Z2077 u102 102) 104) u112 112),(R Z5414 u112 112),(R (R u104 (R Z2077 u102 102) 104) u112 112),(R (R u104 (R Z2077 u102 102) 104) u112 112)⟩,⟨Z2986,Z6820,Z2986,Z2986⟩,⟨Z3854,(R Z7763 u116 116),Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4140 u78 78),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1274,(R (R Z4943 u76 76) u102 102),Z1274,Z1274⟩,⟨Z2353,(R (R Z5689 u106 106) u112 112),Z2353,Z2353⟩,⟨Z3208,(R (R Z7037 u18 18) u82 82),Z3208,Z3208⟩⟩,⟨⟨Z272,Z4364,Z272,Z272⟩,⟨Z1490,(R Z5082 u78 78),Z1490,Z1490⟩,⟨(R (R Z2593 u82 82) u116 116),Z6023,(R (R Z2593 u82 82) u116 116),(R (R Z2593 u82 82) u116 116)⟩,⟨Z3412,(R (R (R Z7191 u18 18) u82 82) u94 94),Z3412,Z3412⟩⟩,⟨⟨Z586,(R Z4663 u106 106),Z586,Z586⟩,⟨Z1828,(R Z5320 u106 106),Z1828,Z1828⟩,⟨(R u63 Z2826 63),Z6624,(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3682,(R (R (R Z7291 u18 18) u82 82) u116 116),Z3682,Z3682⟩⟩,⟨⟨(R u20 Z926 20),(R (R Z4809 u72 72) u112 112),(R u20 Z926 20),(R u20 Z926 20)⟩,⟨Z2108,Z5471,Z2108,Z2108⟩,⟨(R Z3017 u106 106),Z6861,(R Z3017 u106 106),(R Z3017 u106 106)⟩,⟨Z3883,(R Z7833 u44 44),Z3883,Z3883⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4182 u78 78),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1307,(R Z4961 u76 76),Z1307,Z1307⟩,⟨Z2369,(R Z5795 u102 102),Z2369,Z2369⟩,⟨(R u63 Z3237 63),(R Z7063 u44 44),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R Z374 u24 24),(R Z4436 u102 102),(R Z374 u24 24),(R Z374 u24 24)⟩,⟨Z1518,(R (R Z5108 u78 78) u106 106),Z1518,Z1518⟩,⟨Z2664,(R Z6151 u44 44),Z2664,Z2664⟩,⟨Z3463,(R (R Z7226 u18 18) u82 82),Z3463,Z3463⟩⟩,⟨⟨(R Z669 u78 78),(R Z4718 u112 112),(R Z669 u78 78),(R Z669 u78 78)⟩,⟨Z1894,Z5342,Z1894,Z1894⟩,⟨(R (R Z2884 u24 24) u40 40),Z6723,(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩,⟨Z3742,Z7650,Z3742,Z3742⟩⟩,⟨⟨Z1048,(R Z4835 u72 72),Z1048,Z1048⟩,⟨(R Z2159 u44 44),(R Z5505 u112 112),(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨Z3071,(R Z6896 u44 44),Z3071,Z3071⟩,(R Z4000 u72 72)⟩⟩,⟨⟨⟨(R u20 Z153 20),(R Z4285 u106 106),(R u20 Z153 20),(R u20 Z153 20)⟩,⟨Z1375,(R (R Z4987 u76 76) u112 112),Z1375,Z1375⟩,⟨(R Z2477 u44 44),(R Z5816 u102 102),(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨(R u63 Z3265 63),(R Z7132 u44 44),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u65 Z447 65),Z4496,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5153 u78 78) u112 112),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2745 113),(R (R Z6231 u18 18) u82 82),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3559,(R (R (R Z7247 u18 18) u82 82) u94 94),Z3559,Z3559⟩⟩,⟨⟨(R u15 Z730 15),(R (R (R Z4747 u72 72) u76 76) u112 112),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1942,(R (R Z5386 u102 102) u112 112),Z1942,Z1942⟩,⟨(R u113 Z2943 113),(R (R Z6751 u18 18) u82 82),(R u113 Z2943 113),(R u113 Z2943 113)⟩,⟨Z3774,Z7733,Z3774,Z3774⟩⟩,⟨⟨(R (R Z1099 u18 18) u24 24),(R (R Z4883 u72 72) u106 106),(R (R Z1099 u18 18) u24 24),(R (R Z1099 u18 18) u24 24)⟩,⟨Z2240,(R Z5557 u102 102),Z2240,Z2240⟩,⟨(R Z3118 u116 116),Z6936,(R Z3118 u116 116),(R Z3118 u116 116)⟩,(R (R Z4050 u76 76) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4106 u76 76) u112 112),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u88 Z1212 88),(R (R Z4913 u76 76) u78 78),(R u88 Z1212 88),(R u88 Z1212 88)⟩,⟨Z2340,(R Z5622 u102 102),Z2340,Z2340⟩,⟨Z3175,Z7015,Z3175,Z3175⟩⟩,⟨⟨(R u65 Z238 65),(R Z4336 u102 102),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u20 Z1414 20),(R (R Z5051 u76 76) u112 112),(R u20 Z1414 20),(R u20 Z1414 20)⟩,⟨(R u113 Z2538 113),(R Z5869 u112 112),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3326,(R (R Z7175 u18 18) u82 82),Z3326,Z3326⟩⟩,⟨⟨(R u15 Z513 15),(R Z4624 u106 106),(R u15 Z513 15),(R u15 Z513 15)⟩,⟨Z1791,(R (R Z5183 u78 78) u112 112),Z1791,Z1791⟩,⟨Z2797,Z6564,Z2797,Z2797⟩,⟨Z3645,(R (R Z7279 u18 18) u82 82),Z3645,Z3645⟩⟩,⟨⟨(R u15 Z762 15),(R (R Z4792 u72 72) u106 106),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R (R u104 (R Z2081 u72 72) 104) u112 112),(R Z5424 u106 106),(R (R u104 (R Z2081 u72 72) 104) u112 112),(R (R u104 (R Z2081 u72 72) 104) u112 112)⟩,⟨Z2992,(R Z6835 u94 94),Z2992,Z2992⟩,⟨Z3863,(R Z7767 u116 116),Z3863,Z3863⟩⟩⟩,⟨⟨⟨Z35,(R (R Z4154 u78 78) u102 102),Z35,Z35⟩,⟨Z1286,(R Z4947 u76 76),Z1286,Z1286⟩,⟨Z2357,(R (R Z5754 u102 102) u106 106),Z2357,Z2357⟩,⟨Z3215,(R (R (R Z7042 u18 18) u82 82) u94 94),Z3215,Z3215⟩⟩,⟨⟨(R (R (R Z297 u72 72) u78 78) u102 102),Z4392,(R (R (R Z297 u72 72) u78 78) u102 102),(R (R (R Z297 u72 72) u78 78) u102 102)⟩,⟨(R (R Z1494 u94 94) u95 95),(R Z5087 u78 78),(R (R Z1494 u94 94) u95 95),(R (R Z1494 u94 94) u95 95)⟩,⟨(R u113 Z2632 113),Z6067,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3433,(R (R Z7198 u18 18) u82 82),Z3433,Z3433⟩⟩,⟨⟨(R Z590 u44 44),Z4676,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨Z1846,Z5327,Z1846,Z1846⟩,⟨(R u127 Z2841 127),Z6667,(R u127 Z2841 127),(R u127 Z2841 127)⟩,⟨Z3699,Z7356,Z3699,Z3699⟩⟩,⟨⟨(R Z966 u84 84),(R Z4814 u72 72),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R Z2133 u106 106),(R Z5479 u102 102),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u63 Z3036 63),Z6873,(R u63 Z3036 63),(R u63 Z3036 63)⟩,⟨(R (R Z3974 u72 72) u76 76),Z7839,(R (R Z3974 u72 72) u76 76),(R (R Z3974 u72 72) u76 76)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4256,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1330,(R Z4965 u76 76),Z1330,Z1330⟩,⟨(R (R (R Z2398 u78 78) u102 102) u112 112),(R (R Z5799 u102 102) u106 106),(R (R (R Z2398 u78 78) u102 102) u112 112),(R (R (R Z2398 u78 78) u102 102) u112 112)⟩,⟨(R u63 Z3242 63),Z7097,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z4452,(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5112 u78 78),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2706 49),(R (R Z6171 u18 18) u82 82),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3515,(R (R Z7230 u18 18) u82 82),Z3515,Z3515⟩⟩,⟨⟨Z689,(R (R (R Z4733 u72 72) u76 76) u78 78),Z689,Z689⟩,⟨Z1912,Z5350,Z1912,Z1912⟩,⟨(R u104 (R u88 Z2895 88) 104),Z6729,(R u104 (R u88 Z2895 88) 104),(R u104 (R u88 Z2895 88) 104)⟩,⟨Z3758,Z7677,Z3758,Z3758⟩⟩,⟨⟨Z1063,(R Z4846 u72 72),Z1063,Z1063⟩,⟨(R Z2212 u44 44),(R Z5517 u112 112),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3093,(R (R Z6904 u18 18) u82 82),Z3093,Z3093⟩,(R (R Z4014 u72 72) u102 102)⟩⟩,⟨⟨⟨(R u20 Z161 20),Z4292,(R u20 Z161 20),(R u20 Z161 20)⟩,⟨Z1382,(R Z5001 u76 76),Z1382,Z1382⟩,⟨(R u49 Z2511 49),(R Z5828 u112 112),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u63 Z3270 63),Z7136,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨Z459,Z4504,Z459,Z459⟩,⟨Z1723,(R (R Z5160 u78 78) u102 102),Z1723,Z1723⟩,⟨Z2756,Z6287,Z2756,Z2756⟩,⟨Z3575,(R (R (R Z7252 u18 18) u44 44) u82 82),Z3575,Z3575⟩⟩,⟨⟨(R u15 Z735 15),(R (R Z4752 u72 72) u78 78),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R Z1948 u40 40),(R Z5390 u106 106),(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R u113 Z2953 113),(R (R Z6755 u18 18) u82 82),(R u113 Z2953 113),(R u113 Z2953 113)⟩,⟨Z3823,(R Z7743 u44 44),Z3823,Z3823⟩⟩,⟨⟨(R u88 Z1118 88),(R (R Z4887 u72 72) u106 106),(R u88 Z1118 88),(R u88 Z1118 88)⟩,⟨(R (R (R Z2291 u76 76) u106 106) u112 112),(R Z5569 u106 106),(R (R (R Z2291 u76 76) u106 106) u112 112),(R (R (R Z2291 u76 76) u106 106) u112 112)⟩,⟨(R Z3123 u116 116),(R Z6977 u44 44),(R Z3123 u116 116),(R Z3123 u116 116)⟩,(R Z4058 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4118 u76 76),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1235,(R (R (R Z4917 u76 76) u78 78) u112 112),Z1235,Z1235⟩,⟨Z2344,(R Z5636 u106 106),Z2344,Z2344⟩,⟨Z3194,(R (R Z7028 u44 44) u116 116),Z3194,Z3194⟩⟩,⟨⟨Z251,Z4346,Z251,Z251⟩,⟨(R u96 Z1433 96),(R Z5055 u76 76),(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨(R u49 Z2543 49),Z5959,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3380,(R (R Z7180 u18 18) u82 82),Z3380,Z3380⟩⟩,⟨⟨(R u15 Z531 15),(R Z4636 u112 112),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1808,(R (R Z5189 u78 78) u112 112),Z1808,Z1808⟩,⟨(R Z2803 u102 102),Z6587,(R Z2803 u102 102),(R Z2803 u102 102)⟩,⟨Z3661,(R (R (R Z7283 u18 18) u44 44) u82 82),Z3661,Z3661⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z4797 u72 72),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z2087,Z5430,Z2087,Z2087⟩,⟨Z3004,(R Z6843 u44 44),Z3004,Z3004⟩,⟨Z3874,Z7804,Z3874,Z3874⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4164 u78 78) u106 106),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1291,(R Z4951 u76 76),Z1291,Z1291⟩,⟨Z2361,Z5774,Z2361,Z2361⟩,⟨(R Z3226 u94 94),(R (R Z7047 u18 18) u82 82),(R Z3226 u94 94),(R Z3226 u94 94)⟩⟩,⟨⟨(R u15 Z302 15),(R Z4406 u112 112),(R u15 Z302 15),(R u15 Z302 15)⟩,⟨(R Z1499 u95 95),(R (R Z5095 u78 78) u106 106),(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨(R u113 Z2636 113),(R Z6091 u116 116),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3451,(R (R (R Z7216 u18 18) u82 82) u94 94),Z3451,Z3451⟩⟩,⟨⟨(R u15 Z622 15),(R Z4696 u112 112),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u104 Z1857 104),Z5332,(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨(R u127 Z2850 127),(R Z6684 u44 44),(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3706,Z7621,Z3706,Z3706⟩⟩,⟨⟨(R u20 Z979 20),(R Z4820 u72 72),(R u20 Z979 20),(R u20 Z979 20)⟩,⟨Z2143,(R Z5488 u106 106),Z2143,Z2143⟩,⟨(R u127 Z3050 127),Z6879,(R u127 Z3050 127),(R u127 Z3050 127)⟩,(R Z3986 u72 72)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4266,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R (R Z1340 u82 82) u94 94),(R (R Z4970 u76 76) u102 102),(R (R Z1340 u82 82) u94 94),(R (R Z1340 u82 82) u94 94)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R (R Z5803 u102 102) u112 112),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3249 127),Z7108,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u1 Z415 1),Z4460,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u96 (R u88 Z1650 88) 96),(R (R Z5123 u78 78) u112 112),(R u96 (R u88 Z1650 88) 96),(R u96 (R u88 Z1650 88) 96)⟩,⟨(R u113 Z2727 113),(R (R Z6203 u18 18) u82 82),(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3525,(R (R Z7236 u18 18) u82 82),Z3525,Z3525⟩⟩,⟨⟨Z693,(R (R Z4738 u72 72) u76 76),Z693,Z693⟩,⟨(R Z1922 u102 102),(R Z5359 u112 112),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u104 (R u88 Z2905 88) 104),Z6738,(R u104 (R u88 Z2905 88) 104),(R u104 (R u88 Z2905 88) 104)⟩,⟨Z3762,Z7687,Z3762,Z3762⟩⟩,⟨⟨Z1072,(R (R Z4864 u72 72) u112 112),Z1072,Z1072⟩,⟨Z2218,Z5529,Z2218,Z2218⟩,⟨(R Z3097 u44 44),(R (R Z6909 u18 18) u82 82),(R Z3097 u44 44),(R Z3097 u44 44)⟩,(R Z4032 u72 72)⟩⟩,⟨⟨⟨(R (R (R Z192 u72 72) u76 76) u84 84),(R Z4300 u112 112),(R (R (R Z192 u72 72) u76 76) u84 84),(R (R (R Z192 u72 72) u76 76) u84 84)⟩,⟨(R Z1392 u95 95),(R (R (R Z5025 u76 76) u102 102) u112 112),(R Z1392 u95 95),(R Z1392 u95 95)⟩,⟨(R u113 Z2526 113),(R (R Z5843 u106 106) u112 112),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u127 (R u96 Z3294 96) 127),(R Z7158 u44 44),(R u127 (R u96 Z3294 96) 127),(R u127 (R u96 Z3294 96) 127)⟩⟩,⟨⟨Z472,(R Z4576 u112 112),Z472,Z472⟩,⟨Z1737,(R (R Z5164 u78 78) u102 102),Z1737,Z1737⟩,⟨Z2768,Z6459,Z2768,Z2768⟩,⟨Z3595,(R (R Z7256 u18 18) u82 82),Z3595,Z3595⟩⟩,⟨⟨(R u15 Z741 15),(R (R (R Z4759 u72 72) u78 78) u102 102),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R Z2002 u40 40),(R (R Z5399 u106 106) u112 112),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨Z2961,(R (R Z6760 u18 18) u82 82),Z2961,Z2961⟩,⟨Z3830,Z7747,Z3830,Z3830⟩⟩,⟨⟨(R Z1151 u24 24),(R Z4897 u72 72),(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨Z2300,(R Z5577 u112 112),Z2300,Z2300⟩,⟨(R u63 Z3136 63),(R (R Z6987 u44 44) u94 94),(R u63 Z3136 63),(R u63 Z3136 63)⟩,(R Z4062 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4132 u78 78),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1260,(R Z4938 u76 76),Z1260,Z1260⟩,⟨Z2349,Z5650,Z2349,Z2349⟩,⟨Z3198,Z7032,Z3198,Z3198⟩⟩,⟨⟨Z261,(R Z4356 u112 112),Z261,Z261⟩,⟨Z1455,(R Z5078 u78 78),Z1455,Z1455⟩,⟨(R u49 Z2549 49),Z6007,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3395,(R (R (R Z7185 u18 18) u82 82) u116 116),Z3395,Z3395⟩⟩,⟨⟨(R u79 Z557 79),(R Z4656 u106 106),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1815,Z5314,Z1815,Z1815⟩,⟨(R u63 Z2811 63),(R Z6611 u44 44),(R u63 Z2811 63),(R u63 Z2811 63)⟩,⟨Z3668,(R (R (R Z7287 u18 18) u82 82) u116 116),Z3668,Z3668⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R (R Z4804 u72 72) u102 102),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z2102,(R Z5447 u106 106),Z2102,Z2102⟩,⟨Z3013,(R Z6851 u44 44),Z3013,Z3013⟩,⟨Z3879,(R Z7811 u44 44),Z3879,Z3879⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4174 u78 78) u112 112),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1298,(R (R Z4957 u76 76) u102 102),Z1298,Z1298⟩,⟨Z2365,(R Z5791 u102 102),Z2365,Z2365⟩,⟨(R u63 Z3232 63),(R (R Z7051 u18 18) u82 82),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u15 Z320 15),Z4411,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1508,(R Z5101 u78 78),Z1508,Z1508⟩,⟨Z2655,(R Z6127 u94 94),Z2655,Z2655⟩,⟨Z3456,(R (R (R Z7222 u18 18) u44 44) u82 82),Z3456,Z3456⟩⟩,⟨⟨(R u79 Z657 79),(R Z4710 u112 112),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1871,(R Z5336 u112 112),Z1871,Z1871⟩,⟨Z2870,Z6713,Z2870,Z2870⟩,⟨Z3718,(R Z7641 u94 94),Z3718,Z3718⟩⟩,⟨⟨(R (R u20 Z995 20) u24 24),(R Z4824 u72 72),(R (R u20 Z995 20) u24 24),(R (R u20 Z995 20) u24 24)⟩,⟨Z2153,(R Z5492 u106 106),Z2153,Z2153⟩,⟨(R u127 Z3061 127),Z6885,(R u127 Z3061 127),(R u127 Z3061 127)⟩,(R Z3993 u72 72)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4277 u102 102),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1366,(R (R Z4975 u76 76) u112 112),Z1366,Z1366⟩,⟨(R u127 (R u79 Z2446 79) 127),(R (R Z5812 u102 102) u112 112),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3255 127),(R (R Z7123 u44 44) u94 94),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4480 u102 102),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5131 u78 78) u106 106),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2738 113),(R (R Z6220 u18 18) u82 82),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3542,(R (R (R (R Z7243 u18 18) u44 44) u82 82) u94 94),Z3542,Z3542⟩⟩,⟨⟨Z697,(R (R Z4743 u72 72) u76 76),Z697,Z697⟩,⟨Z1932,Z5379,Z1932,Z1932⟩,⟨(R u49 Z2926 49),(R Z6745 u116 116),(R u49 Z2926 49),(R u49 Z2926 49)⟩,⟨Z3767,(R Z7722 u94 94),Z3767,Z3767⟩⟩,⟨⟨Z1084,(R (R Z4873 u72 72) u102 102),Z1084,Z1084⟩,⟨Z2229,(R Z5553 u102 102),Z2229,Z2229⟩,⟨Z3109,(R (R Z6915 u18 18) u82 82),Z3109,Z3109⟩,(R Z4040 u72 72)⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4308,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1397,(R (R Z5029 u76 76) u106 106),Z1397,Z1397⟩,⟨(R u113 Z2530 113),(R (R Z5849 u106 106) u112 112),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3317,(R (R Z7164 u44 44) u116 116),Z3317,Z3317⟩⟩,⟨⟨Z484,(R (R Z4596 u102 102) u106 106),Z484,Z484⟩,⟨(R Z1761 u102 102),(R Z5171 u78 78),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨Z2777,(R Z6511 u94 94),Z2777,Z2777⟩,⟨Z3620,(R (R Z7264 u18 18) u82 82),Z3620,Z3620⟩⟩,⟨⟨(R u79 Z747 79),(R (R Z4766 u72 72) u78 78),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u104 Z2009 104),(R Z5404 u112 112),(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨Z2977,Z6764,Z2977,Z2977⟩,⟨Z3842,(R Z7759 u44 44),Z3842,Z3842⟩⟩,⟨⟨(R u88 Z1158 88),(R Z4901 u72 72),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z2319,(R Z5583 u112 112),Z2319,Z2319⟩,⟨(R u127 Z3152 127),Z6997,(R u127 Z3152 127),(R u127 Z3152 127)⟩,(R Z4072 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4092 u76 76),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1171,(R (R Z4908 u76 76) u78 78),Z1171,Z1171⟩,⟨Z2330,(R (R Z5618 u102 102) u106 106),Z2330,Z2330⟩,⟨(R u127 Z3164 127),(R Z7011 u44 44),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u65 Z232 65),Z4322,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u20 Z1408 20),(R (R Z5041 u76 76) u106 106),(R u20 Z1408 20),(R u20 Z1408 20)⟩,⟨(R u113 Z2535 113),(R Z5863 u112 112),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3323,Z7169,Z3323,Z3323⟩⟩,⟨⟨(R (R Z510 u78 78) u106 106),(R Z4612 u102 102),(R (R Z510 u78 78) u106 106),(R (R Z510 u78 78) u106 106)⟩,⟨Z1787,(R (R Z5176 u78 78) u106 106),Z1787,Z1787⟩,⟨Z2788,Z6555,Z2788,Z2788⟩,⟨Z3641,(R (R Z7270 u18 18) u82 82),Z3641,Z3641⟩⟩,⟨⟨Z758,(R Z4789 u72 72),Z758,Z758⟩,⟨(R (R u104 (R (R Z2078 u72 72) u102 102) 104) u112 112),Z5415,(R (R u104 (R (R Z2078 u72 72) u102 102) 104) u112 112),(R (R u104 (R (R Z2078 u72 72) u102 102) 104) u112 112)⟩,⟨Z2989,(R Z6824 u44 44),Z2989,Z2989⟩,⟨Z3858,Z7764,Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4142 u78 78),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1282,(R Z4944 u76 76),Z1282,Z1282⟩,⟨Z2354,(R Z5690 u106 106),Z2354,Z2354⟩,⟨Z3209,(R (R Z7038 u18 18) u82 82),Z3209,Z3209⟩⟩,⟨⟨(R (R Z294 u72 72) u78 78),Z4366,(R (R Z294 u72 72) u78 78),(R (R Z294 u72 72) u78 78)⟩,⟨Z1491,(R (R Z5084 u78 78) u112 112),Z1491,Z1491⟩,⟨(R u49 Z2597 49),(R (R Z6035 u18 18) u82 82),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3418,(R (R Z7192 u18 18) u82 82),Z3418,Z3418⟩⟩,⟨⟨(R Z587 u44 44),(R Z4664 u106 106),(R Z587 u44 44),(R Z587 u44 44)⟩,⟨Z1834,(R Z5323 u112 112),Z1834,Z1834⟩,⟨(R u127 Z2834 127),(R Z6655 u44 44),(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3684,(R (R Z7292 u18 18) u82 82),Z3684,Z3684⟩⟩,⟨⟨Z960,(R Z4810 u72 72),Z960,Z960⟩,⟨Z2109,(R (R Z5474 u102 102) u106 106),Z2109,Z2109⟩,⟨Z3018,(R Z6869 u44 44),Z3018,Z3018⟩,⟨Z3884,(R Z7835 u44 44),Z3884,Z3884⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),(R Z4186 u78 78),(R Z87 u82 82),(R Z87 u82 82)⟩,⟨Z1317,(R (R Z4962 u76 76) u112 112),Z1317,Z1317⟩,⟨(R (R (R Z2395 u102 102) u106 106) u112 112),(R (R Z5796 u102 102) u106 106),(R (R (R Z2395 u102 102) u106 106) u112 112),(R (R (R Z2395 u102 102) u106 106) u112 112)⟩,⟨(R u63 Z3238 63),Z7064,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R Z375 u40 40),Z4440,(R Z375 u40 40),(R Z375 u40 40)⟩,⟨Z1519,(R Z5109 u78 78),Z1519,Z1519⟩,⟨(R u20 Z2665 20),Z6155,(R u20 Z2665 20),(R u20 Z2665 20)⟩,⟨Z3465,(R (R (R Z7227 u18 18) u82 82) u94 94),Z3465,Z3465⟩⟩,⟨⟨Z676,Z4722,Z676,Z676⟩,⟨Z1896,(R Z5343 u102 102),Z1896,Z1896⟩,⟨(R (R Z2885 u24 24) u40 40),(R Z6726 u44 44),(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩,⟨Z3745,Z7651,Z3745,Z3745⟩⟩,⟨⟨Z1049,(R Z4836 u72 72),Z1049,Z1049⟩,⟨(R Z2162 u44 44),Z5506,(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨Z3073,Z6899,Z3073,Z3073⟩,(R Z4002 u72 72)⟩⟩,⟨⟨⟨(R u20 Z158 20),(R Z4287 u106 106),(R u20 Z158 20),(R u20 Z158 20)⟩,⟨Z1376,(R Z4988 u76 76),Z1376,Z1376⟩,⟨(R Z2478 u40 40),(R (R Z5819 u106 106) u112 112),(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨(R u63 Z3266 63),Z7133,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4498 u112 112),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5157 u78 78) u102 102),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2750,(R (R Z6232 u18 18) u82 82),Z2750,Z2750⟩,⟨Z3560,(R (R Z7248 u18 18) u82 82),Z3560,Z3560⟩⟩,⟨⟨(R u15 Z731 15),(R (R Z4748 u72 72) u76 76),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1943,(R Z5387 u102 102),Z1943,Z1943⟩,⟨(R u113 Z2946 113),(R (R Z6752 u18 18) u82 82),(R u113 Z2946 113),(R u113 Z2946 113)⟩,⟨Z3810,(R Z7736 u44 44),Z3810,Z3810⟩⟩,⟨⟨(R (R Z1102 u18 18) u24 24),(R (R Z4884 u72 72) u106 106),(R (R Z1102 u18 18) u24 24),(R (R Z1102 u18 18) u24 24)⟩,⟨Z2241,(R Z5558 u102 102),Z2241,Z2241⟩,⟨(R Z3119 u116 116),(R Z6971 u94 94),(R Z3119 u116 116),(R Z3119 u116 116)⟩,(R (R Z4051 u76 76) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4108 u76 76) u112 112),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u96 (R u88 Z1217 88) 96),(R (R (R Z4914 u76 76) u78 78) u106 106),(R u96 (R u88 Z1217 88) 96),(R u96 (R u88 Z1217 88) 96)⟩,⟨Z2341,(R Z5623 u102 102),Z2341,Z2341⟩,⟨Z3177,Z7023,Z3177,Z3177⟩⟩,⟨⟨(R u65 Z239 65),Z4340,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u96 Z1421 96),(R (R Z5052 u76 76) u112 112),(R u96 Z1421 96),(R u96 Z1421 96)⟩,⟨(R u113 Z2540 113),(R Z5870 u112 112),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3327,(R (R Z7176 u18 18) u82 82),Z3327,Z3327⟩⟩,⟨⟨(R u15 Z517 15),Z4628,(R u15 Z517 15),(R u15 Z517 15)⟩,⟨Z1796,(R Z5186 u78 78),Z1796,Z1796⟩,⟨(R Z2800 u102 102),Z6571,(R Z2800 u102 102),(R Z2800 u102 102)⟩,⟨Z3647,(R (R (R Z7280 u18 18) u82 82) u116 116),Z3647,Z3647⟩⟩,⟨⟨(R u15 Z763 15),(R Z4793 u72 72),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R (R u104 (R (R Z2082 u72 72) u102 102) 104) u112 112),(R Z5427 u112 112),(R (R u104 (R (R Z2082 u72 72) u102 102) 104) u112 112),(R (R u104 (R (R Z2082 u72 72) u102 102) 104) u112 112)⟩,⟨Z2995,(R Z6837 u94 94),Z2995,Z2995⟩,⟨Z3864,Z7768,Z3864,Z3864⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4160 u78 78),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1287,(R (R Z4948 u76 76) u112 112),Z1287,Z1287⟩,⟨Z2358,(R (R Z5757 u102 102) u112 112),Z2358,Z2358⟩,⟨Z3217,(R (R Z7043 u18 18) u82 82),Z3217,Z3217⟩⟩,⟨⟨(R (R Z298 u78 78) u102 102),(R Z4396 u106 106),(R (R Z298 u78 78) u102 102),(R (R Z298 u78 78) u102 102)⟩,⟨(R (R Z1495 u94 94) u95 95),(R Z5088 u78 78),(R (R Z1495 u94 94) u95 95),(R (R Z1495 u94 94) u95 95)⟩,⟨(R u113 Z2633 113),Z6072,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3434,(R (R (R Z7199 u18 18) u82 82) u116 116),Z3434,Z3434⟩⟩,⟨⟨(R Z591 u44 44),(R Z4678 u112 112),(R Z591 u44 44),(R Z591 u44 44)⟩,⟨(R u104 Z1849 104),Z5328,(R u104 Z1849 104),(R u104 Z1849 104)⟩,⟨(R u127 Z2846 127),(R Z6675 u44 44),(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3701,Z7361,Z3701,Z3701⟩⟩,⟨⟨(R Z967 u84 84),(R Z4816 u72 72),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R Z2134 u106 106),(R Z5480 u102 102),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u63 Z3037 63),(R Z6874 u44 44),(R u63 Z3037 63),(R u63 Z3037 63)⟩,⟨(R (R Z3976 u72 72) u76 76),(R Z7844 u44 44),(R (R Z3976 u72 72) u76 76),(R (R Z3976 u72 72) u76 76)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4258,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R (R Z1335 u82 82) u94 94),(R Z4966 u76 76),(R (R Z1335 u82 82) u94 94),(R (R Z1335 u82 82) u94 94)⟩,⟨(R (R (R Z2399 u78 78) u102 102) u106 106),(R (R Z5800 u102 102) u106 106),(R (R (R Z2399 u78 78) u102 102) u106 106),(R (R (R Z2399 u78 78) u102 102) u106 106)⟩,⟨(R u63 Z3244 63),Z7101,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),(R Z4454 u112 112),(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5113 u78 78),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2707 49),(R (R Z6187 u18 18) u82 82),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3517,(R (R (R Z7233 u18 18) u44 44) u82 82),Z3517,Z3517⟩⟩,⟨⟨Z690,(R (R Z4735 u72 72) u76 76),Z690,Z690⟩,⟨(R Z1918 u102 102),Z5351,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u104 Z2899 104),(R (R Z6731 u18 18) u82 82),(R u104 Z2899 104),(R u104 Z2899 104)⟩,⟨Z3759,(R Z7678 u44 44),Z3759,Z3759⟩⟩,⟨⟨Z1064,(R Z4848 u72 72),Z1064,Z1064⟩,⟨(R Z2214 u44 44),Z5518,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R Z3094 u44 44),(R (R Z6905 u18 18) u82 82),(R Z3094 u44 44),(R Z3094 u44 44)⟩,(R (R Z4016 u72 72) u102 102)⟩⟩,⟨⟨⟨(R (R (R Z188 u72 72) u76 76) u84 84),Z4294,(R (R (R Z188 u72 72) u76 76) u84 84),(R (R (R Z188 u72 72) u76 76) u84 84)⟩,⟨(R Z1388 u95 95),(R (R Z5012 u76 76) u102 102),(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨(R u49 Z2518 49),(R Z5833 u112 112),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u63 Z3272 63),(R Z7147 u44 44),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨Z460,Z4506,Z460,Z460⟩,⟨Z1733,(R (R (R Z5161 u78 78) u102 102) u112 112),Z1733,Z1733⟩,⟨Z2761,(R Z6331 u44 44),Z2761,Z2761⟩,⟨Z3578,(R (R Z7253 u18 18) u82 82),Z3578,Z3578⟩⟩,⟨⟨(R u15 Z737 15),(R (R Z4753 u72 72) u78 78),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R Z1950 u40 40),(R Z5393 u112 112),(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨(R u113 Z2955 113),(R (R Z6756 u18 18) u82 82),(R u113 Z2955 113),(R u113 Z2955 113)⟩,⟨Z3826,Z7744,Z3826,Z3826⟩⟩,⟨⟨(R (R Z1127 u82 82) u94 94),(R (R Z4888 u72 72) u106 106),(R (R Z1127 u82 82) u94 94),(R (R Z1127 u82 82) u94 94)⟩,⟨(R (R Z2292 u76 76) u106 106),(R Z5571 u106 106),(R (R Z2292 u76 76) u106 106),(R (R Z2292 u76 76) u106 106)⟩,⟨Z3124,Z6978,Z3124,Z3124⟩,(R Z4059 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4126 u78 78),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1236,(R (R Z4918 u76 76) u78 78),Z1236,Z1236⟩,⟨Z2345,(R Z5637 u106 106),Z2345,Z2345⟩,⟨Z3195,(R Z7029 u44 44),Z3195,Z3195⟩⟩,⟨⟨Z256,Z4348,Z256,Z256⟩,⟨(R (R Z1444 u76 76) u84 84),(R Z5073 u78 78),(R (R Z1444 u76 76) u84 84),(R (R Z1444 u76 76) u84 84)⟩,⟨(R u49 Z2544 49),(R (R Z5963 u18 18) u82 82),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3392,(R (R Z7182 u18 18) u82 82),Z3392,Z3392⟩⟩,⟨⟨(R u79 Z551 79),Z4640,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1812,(R Z5190 u78 78),Z1812,Z1812⟩,⟨(R Z2805 u102 102),(R Z6591 u116 116),(R Z2805 u102 102),(R Z2805 u102 102)⟩,⟨Z3663,(R (R (R (R Z7284 u18 18) u44 44) u82 82) u116 116),Z3663,Z3663⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z4798 u72 72),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z2089,(R Z5436 u106 106),Z2089,Z2089⟩,⟨Z3006,Z6844,Z3006,Z3006⟩,⟨Z3875,Z7806,Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4166 u78 78),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1292,(R Z4952 u76 76),Z1292,Z1292⟩,⟨Z2362,(R Z5775 u112 112),Z2362,Z2362⟩,⟨(R Z3227 u94 94),(R (R (R Z7048 u18 18) u44 44) u82 82),(R Z3227 u94 94),(R Z3227 u94 94)⟩⟩,⟨⟨(R u15 Z305 15),(R Z4408 u112 112),(R u15 Z305 15),(R u15 Z305 15)⟩,⟨Z1505,(R (R Z5098 u78 78) u112 112),Z1505,Z1505⟩,⟨(R Z2645 u116 116),Z6096,(R Z2645 u116 116),(R Z2645 u116 116)⟩,⟨Z3452,(R (R Z7217 u18 18) u82 82),Z3452,Z3452⟩⟩,⟨⟨(R u15 Z630 15),Z4698,(R u15 Z630 15),(R u15 Z630 15)⟩,⟨Z1859,(R Z5333 u106 106),Z1859,Z1859⟩,⟨(R u127 Z2852 127),(R Z6691 u116 116),(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3708,Z7622,Z3708,Z3708⟩⟩,⟨⟨(R u20 Z980 20),(R Z4821 u72 72),(R u20 Z980 20),(R u20 Z980 20)⟩,⟨Z2144,(R Z5489 u106 106),Z2144,Z2144⟩,⟨(R u127 Z3051 127),(R Z6881 u116 116),(R u127 Z3051 127),(R u127 Z3051 127)⟩,(R Z3988 u72 72)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4268,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1341,(R (R Z4972 u76 76) u106 106),Z1341,Z1341⟩,⟨(R u63 (R u15 Z2420 15) 63),(R (R Z5807 u102 102) u112 112),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3250 127),Z7112,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u1 Z426 1),Z4466,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u96 (R (R Z1655 u94 94) u95 95) 96),(R Z5126 u78 78),(R u96 (R (R Z1655 u94 94) u95 95) 96),(R u96 (R (R Z1655 u94 94) u95 95) 96)⟩,⟨(R u113 Z2731 113),(R (R Z6211 u18 18) u82 82),(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3528,(R (R Z7237 u18 18) u82 82),Z3528,Z3528⟩⟩,⟨⟨Z694,(R (R Z4739 u72 72) u76 76),Z694,Z694⟩,⟨Z1929,Z5361,Z1929,Z1929⟩,⟨Z2912,Z6742,Z2912,Z2912⟩,⟨Z3763,(R Z7689 u94 94),Z3763,Z3763⟩⟩,⟨⟨Z1074,(R (R Z4868 u72 72) u102 102),Z1074,Z1074⟩,⟨Z2219,Z5530,Z2219,Z2219⟩,⟨Z3100,(R (R Z6911 u18 18) u82 82),Z3100,Z3100⟩,(R (R Z4034 u72 72) u112 112)⟩⟩,⟨⟨⟨(R (R (R Z193 u72 72) u76 76) u84 84),Z4305,(R (R (R Z193 u72 72) u76 76) u84 84),(R (R (R Z193 u72 72) u76 76) u84 84)⟩,⟨(R Z1393 u95 95),(R (R Z5026 u76 76) u102 102),(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨(R u113 Z2527 113),(R Z5844 u106 106),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u127 Z3295 127),Z7159,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨Z475,Z4584,Z475,Z475⟩,⟨Z1754,(R (R Z5165 u78 78) u106 106),Z1754,Z1754⟩,⟨Z2769,Z6479,Z2769,Z2769⟩,⟨Z3596,(R (R (R Z7260 u18 18) u44 44) u82 82),Z3596,Z3596⟩⟩,⟨⟨(R u79 Z742 79),(R (R (R Z4761 u72 72) u78 78) u106 106),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u104 Z2004 104),(R Z5400 u106 106),(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨Z2965,(R (R (R Z6761 u18 18) u82 82) u116 116),Z2965,Z2965⟩,⟨Z3831,(R Z7754 u44 44),Z3831,Z3831⟩⟩,⟨⟨(R Z1153 u24 24),(R (R Z4898 u72 72) u112 112),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2312,Z5578,Z2312,Z2312⟩,⟨(R u63 Z3137 63),(R Z6988 u94 94),(R u63 Z3137 63),(R u63 Z3137 63)⟩,(R Z4063 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4134 u78 78),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1262,(R Z4939 u76 76),Z1262,Z1262⟩,⟨Z2350,(R (R Z5673 u102 102) u106 106),Z2350,Z2350⟩,⟨Z3199,Z7033,Z3199,Z3199⟩⟩,⟨⟨Z262,Z4358,Z262,Z262⟩,⟨Z1456,(R (R Z5079 u78 78) u102 102),Z1456,Z1456⟩,⟨(R u113 Z2572 113),(R Z6011 u44 44),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3397,(R (R Z7186 u18 18) u82 82),Z3397,Z3397⟩⟩,⟨⟨(R Z562 u76 76),(R (R Z4658 u106 106) u112 112),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1818,Z5317,Z1818,Z1818⟩,⟨(R u63 Z2814 63),(R Z6612 u44 44),(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3670,(R (R Z7288 u18 18) u82 82),Z3670,Z3670⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z4805 u72 72),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z2104,(R Z5450 u112 112),Z2104,Z2104⟩,⟨(R Z3014 u106 106),Z6854,(R Z3014 u106 106),(R Z3014 u106 106)⟩,⟨Z3880,Z7813,Z3880,Z3880⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4176 u78 78) u112 112),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1300,(R Z4958 u76 76),Z1300,Z1300⟩,⟨Z2366,(R (R Z5792 u102 102) u112 112),Z2366,Z2366⟩,⟨(R u63 Z3233 63),(R (R Z7052 u18 18) u82 82),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u79 Z341 79),Z4420,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1509,(R Z5102 u78 78),Z1509,Z1509⟩,⟨(R u20 Z2656 20),Z6135,(R u20 Z2656 20),(R u20 Z2656 20)⟩,⟨Z3458,(R (R Z7223 u18 18) u82 82),Z3458,Z3458⟩⟩,⟨⟨(R u79 Z658 79),(R Z4712 u112 112),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1873,Z5337,Z1873,Z1873⟩,⟨(R Z2880 u40 40),(R (R Z6714 u18 18) u82 82),(R Z2880 u40 40),(R Z2880 u40 40)⟩,⟨Z3719,Z7644,Z3719,Z3719⟩⟩,⟨⟨Z1023,(R Z4825 u72 72),Z1023,Z1023⟩,⟨Z2154,(R Z5493 u106 106),Z2154,Z2154⟩,⟨(R u127 Z3062 127),Z6889,(R u127 Z3062 127),(R u127 Z3062 127)⟩,(R Z3994 u72 72)⟩⟩,⟨⟨⟨Z141,(R Z4279 u102 102),Z141,Z141⟩,⟨Z1369,(R Z4976 u76 76),Z1369,Z1369⟩,⟨(R u127 (R u79 Z2447 79) 127),(R (R Z5813 u102 102) u112 112),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3257 127),(R Z7127 u94 94),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u65 Z440 65),Z4484,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5135 u78 78),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2739 113),(R (R (R Z6223 u18 18) u82 82) u116 116),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3543,(R (R (R Z7244 u18 18) u82 82) u94 94),Z3543,Z3543⟩⟩,⟨⟨(R u15 Z726 15),(R (R (R Z4744 u72 72) u76 76) u106 106),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1933,Z5380,Z1933,Z1933⟩,⟨(R u49 Z2932 49),Z6747,(R u49 Z2932 49),(R u49 Z2932 49)⟩,⟨Z3769,(R (R Z7723 u44 44) u94 94),Z3769,Z3769⟩⟩,⟨⟨Z1085,(R (R Z4874 u72 72) u102 102),Z1085,Z1085⟩,⟨Z2236,(R Z5554 u102 102),Z2236,Z2236⟩,⟨Z3110,(R (R Z6916 u18 18) u82 82),Z3110,Z3110⟩,(R Z4044 u72 72)⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4310,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1398,(R (R Z5032 u76 76) u112 112),Z1398,Z1398⟩,⟨(R u113 Z2531 113),(R Z5850 u106 106),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3318,(R Z7165 u44 44),Z3318,Z3318⟩⟩,⟨⟨(R (R Z506 u76 76) u78 78),(R Z4600 u102 102),(R (R Z506 u76 76) u78 78),(R (R Z506 u76 76) u78 78)⟩,⟨(R Z1762 u106 106),(R (R Z5172 u78 78) u106 106),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2778,(R (R Z6515 u44 44) u94 94),Z2778,Z2778⟩,⟨Z3632,(R (R Z7266 u18 18) u82 82),Z3632,Z3632⟩⟩,⟨⟨(R u79 Z748 79),(R (R Z4767 u72 72) u78 78),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u104 Z2013 104),(R Z5408 u112 112),(R u104 Z2013 104),(R u104 Z2013 104)⟩,⟨Z2978,Z6766,Z2978,Z2978⟩,⟨Z3847,(R (R Z7760 u44 44) u116 116),Z3847,Z3847⟩⟩,⟨⟨(R u88 Z1159 88),(R Z4902 u72 72),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨Z2326,Z5584,Z2326,Z2326⟩,⟨(R u127 Z3153 127),(R Z6998 u116 116),(R u127 Z3153 127),(R u127 Z3153 127)⟩,(R Z4076 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4096 u76 76) u106 106),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z1181 u95 95),(R (R Z4911 u76 76) u78 78),(R Z1181 u95 95),(R Z1181 u95 95)⟩,⟨Z2338,(R Z5619 u102 102),Z2338,Z2338⟩,⟨(R u127 Z3165 127),Z7012,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u65 Z233 65),Z4324,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u20 Z1409 20),(R (R Z5047 u76 76) u112 112),(R u20 Z1409 20),(R u20 Z1409 20)⟩,⟨(R u113 Z2536 113),(R Z5864 u112 112),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3324,(R Z7171 u116 116),Z3324,Z3324⟩⟩,⟨⟨(R (R (R Z511 u76 76) u78 78) u106 106),(R Z4616 u102 102),(R (R (R Z511 u76 76) u78 78) u106 106),(R (R (R Z511 u76 76) u78 78) u106 106)⟩,⟨Z1788,(R (R Z5177 u78 78) u106 106),Z1788,Z1788⟩,⟨Z2790,(R Z6559 u116 116),Z2790,Z2790⟩,⟨Z3642,(R (R Z7271 u18 18) u82 82),Z3642,Z3642⟩⟩,⟨⟨(R u15 Z759 15),(R (R Z4790 u72 72) u102 102),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u104 (R (R Z2079 u72 72) u102 102) 104),Z5417,(R u104 (R (R Z2079 u72 72) u102 102) 104),(R u104 (R (R Z2079 u72 72) u102 102) 104)⟩,⟨Z2990,(R Z6826 u116 116),Z2990,Z2990⟩,⟨Z3860,Z7765,Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4144 u78 78),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1283,(R (R Z4945 u76 76) u106 106),Z1283,Z1283⟩,⟨Z2355,(R Z5702 u112 112),Z2355,Z2355⟩,⟨Z3211,(R (R Z7040 u18 18) u82 82),Z3211,Z3211⟩⟩,⟨⟨(R (R (R Z295 u72 72) u78 78) u102 102),Z4372,(R (R (R Z295 u72 72) u78 78) u102 102),(R (R (R Z295 u72 72) u78 78) u102 102)⟩,⟨Z1492,(R Z5085 u78 78),Z1492,Z1492⟩,⟨(R u49 Z2598 49),Z6055,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3420,(R (R Z7194 u18 18) u82 82),Z3420,Z3420⟩⟩,⟨⟨(R Z588 u44 44),(R Z4668 u106 106),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R (R Z1843 u40 40) u44 44),Z5325,(R (R Z1843 u40 40) u44 44),(R (R Z1843 u40 40) u44 44)⟩,⟨(R u127 Z2837 127),Z6659,(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3686,(R Z7296 u94 94),Z3686,Z3686⟩⟩,⟨⟨(R Z964 u84 84),(R Z4811 u72 72),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z2121,(R (R Z5477 u102 102) u112 112),Z2121,Z2121⟩,⟨(R u63 Z3024 63),Z6870,(R u63 Z3024 63),(R u63 Z3024 63)⟩,⟨Z3885,(R Z7836 u44 44),Z3885,Z3885⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4188 u78 78),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1318,(R Z4963 u76 76),Z1318,Z1318⟩,⟨(R (R (R (R Z2396 u78 78) u102 102) u106 106) u112 112),(R (R Z5797 u102 102) u106 106),(R (R (R (R Z2396 u78 78) u102 102) u106 106) u112 112),(R (R (R (R Z2396 u78 78) u102 102) u106 106) u112 112)⟩,⟨(R u63 Z3239 63),Z7066,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),(R Z4444 u106 106),(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,⟨Z1520,(R Z5110 u78 78),Z1520,Z1520⟩,⟨(R u20 Z2666 20),(R Z6159 u116 116),(R u20 Z2666 20),(R u20 Z2666 20)⟩,⟨Z3467,(R (R Z7228 u18 18) u82 82),Z3467,Z3467⟩⟩,⟨⟨Z682,Z4724,Z682,Z682⟩,⟨Z1897,(R Z5345 u106 106),Z1897,Z1897⟩,⟨(R u104 Z2888 104),Z6727,(R u104 Z2888 104),(R u104 Z2888 104)⟩,⟨Z3746,Z7663,Z3746,Z3746⟩⟩,⟨⟨Z1057,(R Z4841 u72 72),Z1057,Z1057⟩,⟨Z2189,Z5507,Z2189,Z2189⟩,⟨Z3086,(R (R Z6901 u18 18) u82 82),Z3086,Z3086⟩,(R Z4004 u72 72)⟩⟩,⟨⟨⟨Z159,(R Z4288 u106 106),Z159,Z159⟩,⟨Z1377,(R Z4989 u76 76),Z1377,Z1377⟩,⟨(R (R Z2479 u40 40) u44 44),(R Z5820 u106 106),(R (R Z2479 u40 40) u44 44),(R (R Z2479 u40 40) u44 44)⟩,⟨(R u63 Z3267 63),(R Z7134 u116 116),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u65 Z450 65),(R Z4500 u112 112),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R (R Z5158 u78 78) u102 102) u106 106),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2753,Z6243,Z2753,Z2753⟩,⟨Z3561,(R (R Z7249 u18 18) u82 82),Z3561,Z3561⟩⟩,⟨⟨(R u15 Z732 15),(R (R Z4749 u72 72) u76 76),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1944,(R Z5388 u102 102),Z1944,Z1944⟩,⟨(R u113 Z2947 113),(R (R (R Z6753 u18 18) u82 82) u94 94),(R u113 Z2947 113),(R u113 Z2947 113)⟩,⟨Z3813,Z7739,Z3813,Z3813⟩⟩,⟨⟨(R u88 Z1105 88),(R (R (R Z4885 u72 72) u106 106) u112 112),(R u88 Z1105 88),(R u88 Z1105 88)⟩,⟨Z2276,(R Z5562 u112 112),Z2276,Z2276⟩,⟨(R Z3121 u116 116),Z6972,(R Z3121 u116 116),(R Z3121 u116 116)⟩,(R (R Z4052 u76 76) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4110 u76 76),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u96 (R u88 Z1223 88) 96),(R (R Z4915 u76 76) u78 78),(R u96 (R u88 Z1223 88) 96),(R u96 (R u88 Z1223 88) 96)⟩,⟨Z2342,(R (R Z5634 u106 106) u112 112),Z2342,Z2342⟩,⟨Z3184,Z7026,Z3184,Z3184⟩⟩,⟨⟨Z247,(R Z4342 u106 106),Z247,Z247⟩,⟨Z1424,(R (R Z5053 u76 76) u112 112),Z1424,Z1424⟩,⟨Z2541,(R Z5871 u112 112),Z2541,Z2541⟩,⟨Z3335,(R (R (R Z7177 u18 18) u82 82) u94 94),Z3335,Z3335⟩⟩,⟨⟨(R u15 Z518 15),Z4632,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1797,(R (R Z5187 u78 78) u112 112),Z1797,Z1797⟩,⟨Z2801,Z6579,Z2801,Z2801⟩,⟨Z3649,(R (R Z7281 u18 18) u82 82),Z3649,Z3649⟩⟩,⟨⟨(R u15 Z765 15),(R (R Z4795 u72 72) u112 112),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z2083,Z5428,Z2083,Z2083⟩,⟨Z2998,Z6840,Z2998,Z2998⟩,⟨Z3866,(R (R Z7788 u44 44) u116 116),Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4161 u78 78) u106 106),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1288,(R Z4949 u76 76),Z1288,Z1288⟩,⟨Z2359,(R (R Z5770 u106 106) u112 112),Z2359,Z2359⟩,⟨Z3220,(R (R Z7044 u18 18) u82 82),Z3220,Z3220⟩⟩,⟨⟨(R (R (R Z299 u72 72) u78 78) u102 102),Z4400,(R (R (R Z299 u72 72) u78 78) u102 102),(R (R (R Z299 u72 72) u78 78) u102 102)⟩,⟨(R (R Z1496 u94 94) u95 95),(R Z5089 u78 78),(R (R Z1496 u94 94) u95 95),(R (R Z1496 u94 94) u95 95)⟩,⟨(R u113 Z2634 113),Z6079,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3436,(R (R Z7200 u18 18) u82 82),Z3436,Z3436⟩⟩,⟨⟨Z618,(R Z4680 u112 112),Z618,Z618⟩,⟨(R u104 Z1851 104),Z5330,(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R u127 Z2847 127),(R (R Z6679 u44 44) u116 116),(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3703,Z7387,Z3703,Z3703⟩⟩,⟨⟨Z969,(R (R Z4817 u72 72) u102 102),Z969,Z969⟩,⟨Z2141,(R Z5481 u106 106),Z2141,Z2141⟩,⟨(R u127 Z3045 127),(R (R Z6875 u44 44) u116 116),(R u127 Z3045 127),(R u127 Z3045 127)⟩,⟨(R (R Z3978 u72 72) u78 78),(R Z7849 u116 116),(R (R Z3978 u72 72) u78 78),(R (R Z3978 u72 72) u78 78)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4262,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R (R Z1336 u82 82) u94 94),(R Z4967 u76 76),(R (R Z1336 u82 82) u94 94),(R (R Z1336 u82 82) u94 94)⟩,⟨(R (R (R (R Z2400 u78 78) u102 102) u106 106) u112 112),(R (R Z5801 u102 102) u106 106),(R (R (R (R Z2400 u78 78) u102 102) u106 106) u112 112),(R (R (R (R Z2400 u78 78) u102 102) u106 106) u112 112)⟩,⟨(R u63 Z3247 63),Z7106,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z406,(R Z4456 u112 112),Z406,Z406⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z5118 u78 78) u102 102),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2713 49),(R (R Z6195 u18 18) u82 82),(R u49 Z2713 49),(R u49 Z2713 49)⟩,⟨Z3521,(R (R Z7234 u18 18) u82 82),Z3521,Z3521⟩⟩,⟨⟨Z691,(R (R Z4736 u72 72) u76 76),Z691,Z691⟩,⟨(R Z1919 u102 102),(R Z5354 u102 102),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u88 Z2900 88),Z6736,(R u88 Z2900 88),(R u88 Z2900 88)⟩,⟨Z3760,Z7683,Z3760,Z3760⟩⟩,⟨⟨Z1070,(R (R Z4859 u72 72) u102 102),Z1070,Z1070⟩,⟨Z2215,Z5519,Z2215,Z2215⟩,⟨(R Z3095 u44 44),(R (R (R Z6906 u18 18) u82 82) u94 94),(R Z3095 u44 44),(R Z3095 u44 44)⟩,(R (R Z4024 u72 72) u106 106)⟩⟩,⟨⟨⟨(R (R Z189 u72 72) u76 76),Z4296,(R (R Z189 u72 72) u76 76),(R (R Z189 u72 72) u76 76)⟩,⟨(R Z1389 u95 95),(R (R Z5014 u76 76) u106 106),(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨(R u49 Z2524 49),(R (R Z5839 u106 106) u112 112),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u127 Z3291 127),Z7148,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨Z470,(R Z4553 u102 102),Z470,Z470⟩,⟨Z1735,(R (R Z5162 u78 78) u102 102),Z1735,Z1735⟩,⟨Z2765,Z6343,Z2765,Z2765⟩,⟨Z3579,(R (R (R Z7254 u18 18) u82 82) u116 116),Z3579,Z3579⟩⟩,⟨⟨(R u15 Z738 15),(R (R Z4754 u72 72) u78 78),(R u15 Z738 15),(R u15 Z738 15)⟩,⟨Z1977,Z5395,Z1977,Z1977⟩,⟨(R u113 Z2956 113),(R (R Z6758 u18 18) u82 82),(R u113 Z2956 113),(R u113 Z2956 113)⟩,⟨Z3828,(R Z7745 u116 116),Z3828,Z3828⟩⟩,⟨⟨Z1129,(R (R Z4890 u72 72) u112 112),Z1129,Z1129⟩,⟨(R (R (R Z2294 u76 76) u106 106) u112 112),(R Z5573 u112 112),(R (R (R Z2294 u76 76) u106 106) u112 112),(R (R (R Z2294 u76 76) u106 106) u112 112)⟩,⟨(R u63 Z3127 63),Z6980,(R u63 Z3127 63),(R u63 Z3127 63)⟩,(R Z4060 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4130 u78 78),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1254,(R (R Z4920 u76 76) u78 78),Z1254,Z1254⟩,⟨Z2347,(R Z5643 u112 112),Z2347,Z2347⟩,⟨Z3196,(R Z7030 u44 44),Z3196,Z3196⟩⟩,⟨⟨Z259,Z4352,Z259,Z259⟩,⟨Z1447,(R Z5074 u78 78),Z1447,Z1447⟩,⟨(R u49 Z2546 49),Z5983,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3393,(R (R (R Z7183 u18 18) u44 44) u82 82),Z3393,Z3393⟩⟩,⟨⟨(R u79 Z555 79),Z4644,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1813,(R Z5191 u78 78),Z1813,Z1813⟩,⟨Z2806,Z6595,Z2806,Z2806⟩,⟨Z3665,(R (R (R Z7285 u18 18) u44 44) u82 82),Z3665,Z3665⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z4800 u72 72),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z2090,(R Z5439 u112 112),Z2090,Z2090⟩,⟨Z3009,Z6846,Z3009,Z3009⟩,⟨Z3876,(R Z7808 u44 44),Z3876,Z3876⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4168 u78 78),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1294,(R Z4953 u76 76),Z1294,Z1294⟩,⟨Z2363,(R Z5779 u112 112),Z2363,Z2363⟩,⟨(R Z3228 u94 94),(R (R Z7049 u18 18) u82 82),(R Z3228 u94 94),(R Z3228 u94 94)⟩⟩,⟨⟨(R u15 Z308 15),Z4409,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1506,(R Z5099 u78 78),Z1506,Z1506⟩,⟨Z2652,(R (R Z6103 u18 18) u82 82),Z2652,Z2652⟩,⟨Z3454,(R (R Z7218 u18 18) u82 82),Z3454,Z3454⟩⟩,⟨⟨(R u15 Z634 15),Z4700,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u104 Z1862 104),Z5334,(R u104 Z1862 104),(R u104 Z1862 104)⟩,⟨Z2855,Z6695,Z2855,Z2855⟩,⟨Z3710,(R Z7633 u94 94),Z3710,Z3710⟩⟩,⟨⟨(R u20 Z990 20),(R (R Z4822 u72 72) u112 112),(R u20 Z990 20),(R u20 Z990 20)⟩,⟨Z2145,(R (R Z5490 u106 106) u112 112),Z2145,Z2145⟩,⟨(R u127 Z3056 127),(R Z6882 u116 116),(R u127 Z3056 127),(R u127 Z3056 127)⟩,(R Z3990 u72 72)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4274,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1343,(R Z4973 u76 76),Z1343,Z1343⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z5810 u102 102),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3253 127),Z7114,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z429,Z4468,Z429,Z429⟩,⟨Z1659,(R (R Z5129 u78 78) u102 102),Z1659,Z1659⟩,⟨(R u113 Z2732 113),(R (R (R Z6215 u18 18) u44 44) u82 82),(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3536,(R (R (R Z7238 u18 18) u82 82) u94 94),Z3536,Z3536⟩⟩,⟨⟨Z695,(R (R Z4741 u72 72) u76 76),Z695,Z695⟩,⟨Z1930,(R Z5373 u102 102),Z1930,Z1930⟩,⟨(R u49 Z2920 49),(R Z6743 u44 44),(R u49 Z2920 49),(R u49 Z2920 49)⟩,⟨Z3764,(R (R Z7692 u44 44) u94 94),Z3764,Z3764⟩⟩,⟨⟨Z1075,(R (R (R Z4869 u72 72) u102 102) u106 106),Z1075,Z1075⟩,⟨Z2223,(R Z5544 u106 106),Z2223,Z2223⟩,⟨Z3101,(R (R (R Z6912 u18 18) u44 44) u82 82),Z3101,Z3101⟩,(R (R Z4036 u72 72) u112 112)⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4306,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1394,(R (R Z5027 u76 76) u102 102),Z1394,Z1394⟩,⟨(R u113 Z2528 113),(R (R Z5847 u106 106) u112 112),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u127 (R u96 Z3297 96) 127),Z7162,(R u127 (R u96 Z3297 96) 127),(R u127 (R u96 Z3297 96) 127)⟩⟩,⟨⟨Z478,(R Z4592 u102 102),Z478,Z478⟩,⟨(R (R Z1759 u102 102) u106 106),(R (R Z5168 u78 78) u112 112),(R (R Z1759 u102 102) u106 106),(R (R Z1759 u102 102) u106 106)⟩,⟨Z2773,(R Z6495 u94 94),Z2773,Z2773⟩,⟨Z3604,(R (R Z7261 u18 18) u82 82),Z3604,Z3604⟩⟩,⟨⟨(R u79 Z743 79),(R (R (R Z4764 u72 72) u78 78) u112 112),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u104 Z2006 104),(R Z5401 u106 106),(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨Z2966,(R (R Z6762 u18 18) u82 82),Z2966,Z2966⟩,⟨Z3832,Z7755,Z3832,Z3832⟩⟩,⟨⟨(R Z1154 u24 24),(R (R Z4899 u72 72) u112 112),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2317,(R Z5581 u112 112),Z2317,Z2317⟩,⟨(R u63 Z3140 63),Z6993,(R u63 Z3140 63),(R u63 Z3140 63)⟩,(R Z4064 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4136 u78 78),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1264,(R Z4940 u76 76),Z1264,Z1264⟩,⟨Z2351,(R (R Z5676 u102 102) u112 112),Z2351,Z2351⟩,⟨Z3200,(R Z7034 u116 116),Z3200,Z3200⟩⟩,⟨⟨Z263,Z4360,Z263,Z263⟩,⟨Z1470,(R Z5080 u78 78),Z1470,Z1470⟩,⟨(R u113 Z2573 113),Z6015,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3399,(R (R Z7187 u18 18) u82 82),Z3399,Z3399⟩⟩,⟨⟨Z567,(R (R Z4660 u106 106) u112 112),Z567,Z567⟩,⟨Z1821,(R Z5318 u102 102),Z1821,Z1821⟩,⟨(R u63 Z2815 63),Z6615,(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3672,(R (R Z7289 u18 18) u82 82),Z3672,Z3672⟩⟩,⟨⟨Z917,(R (R Z4806 u72 72) u106 106),Z917,Z917⟩,⟨Z2105,(R Z5466 u106 106),Z2105,Z2105⟩,⟨(R Z3015 u106 106),Z6855,(R Z3015 u106 106),(R Z3015 u106 106)⟩,⟨Z3881,Z7814,Z3881,Z3881⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4178 u78 78),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1301,(R (R Z4959 u76 76) u106 106),Z1301,Z1301⟩,⟨Z2367,(R Z5793 u102 102),Z2367,Z2367⟩,⟨(R u63 Z3234 63),Z7058,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u79 Z346 79),Z4424,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1510,(R Z5105 u78 78),Z1510,Z1510⟩,⟨(R u20 Z2660 20),Z6139,(R u20 Z2660 20),(R u20 Z2660 20)⟩,⟨Z3460,(R (R (R Z7224 u18 18) u82 82) u116 116),Z3460,Z3460⟩⟩,⟨⟨(R u79 Z659 79),(R Z4714 u112 112),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1892,Z5338,Z1892,Z1892⟩,⟨(R (R Z2882 u24 24) u40 40),(R Z6720 u94 94),(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩,⟨Z3733,Z7646,Z3733,Z3733⟩⟩,⟨⟨Z1025,(R (R Z4831 u72 72) u106 106),Z1025,Z1025⟩,⟨Z2155,(R Z5503 u112 112),Z2155,Z2155⟩,⟨(R u127 Z3063 127),Z6891,(R u127 Z3063 127),(R u127 Z3063 127)⟩,(R Z3996 u72 72)⟩⟩,⟨⟨⟨(R u20 Z147 20),(R Z4280 u102 102),(R u20 Z147 20),(R u20 Z147 20)⟩,⟨Z1370,(R Z4977 u76 76),Z1370,Z1370⟩,⟨(R (R Z2475 u40 40) u44 44),(R Z5814 u102 102),(R (R Z2475 u40 40) u44 44),(R (R Z2475 u40 40) u44 44)⟩,⟨(R u127 Z3260 127),Z7129,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4488 u106 106),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5148 u78 78) u102 102),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2743 113),(R (R Z6225 u18 18) u82 82),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3553,(R (R (R (R Z7245 u18 18) u82 82) u94 94) u116 116),Z3553,Z3553⟩⟩,⟨⟨(R u15 Z727 15),(R (R Z4745 u72 72) u76 76),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1934,(R Z5382 u102 102),Z1934,Z1934⟩,⟨Z2935,(R (R Z6748 u18 18) u82 82),Z2935,Z2935⟩,⟨Z3771,(R (R (R Z7724 u44 44) u94 94) u116 116),Z3771,Z3771⟩⟩,⟨⟨Z1086,(R (R Z4875 u72 72) u102 102),Z1086,Z1086⟩,⟨Z2237,(R (R Z5555 u102 102) u112 112),Z2237,Z2237⟩,⟨Z3113,(R Z6927 u44 44),Z3113,Z3113⟩,(R Z4046 u72 72)⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4314,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u20 Z1402 20),(R (R (R Z5038 u76 76) u106 106) u112 112),(R u20 Z1402 20),(R u20 Z1402 20)⟩,⟨(R u113 Z2532 113),(R Z5851 u106 106),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3319,(R Z7166 u44 44),Z3319,Z3319⟩⟩,⟨⟨(R (R (R Z507 u76 76) u78 78) u106 106),(R Z4604 u102 102),(R (R (R Z507 u76 76) u78 78) u106 106),(R (R (R Z507 u76 76) u78 78) u106 106)⟩,⟨(R (R Z1763 u102 102) u106 106),(R (R Z5173 u78 78) u106 106),(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,⟨Z2779,(R Z6519 u94 94),Z2779,Z2779⟩,⟨Z3635,(R (R (R Z7267 u18 18) u44 44) u82 82),Z3635,Z3635⟩⟩,⟨⟨(R u79 Z750 79),(R Z4784 u72 72),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z2029,(R Z5412 u112 112),Z2029,Z2029⟩,⟨Z2981,(R Z6776 u116 116),Z2981,Z2981⟩,⟨Z3848,(R Z7761 u44 44),Z3848,Z3848⟩⟩,⟨⟨(R u88 Z1161 88),(R (R Z4905 u76 76) u78 78),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z2327,Z5585,Z2327,Z2327⟩,⟨(R u127 Z3154 127),Z6999,(R u127 Z3154 127),(R u127 Z3154 127)⟩,(R Z4084 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R Z4104 u76 76),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u96 (R u88 Z1210 88) 96),(R (R (R Z4912 u76 76) u78 78) u102 102),(R u96 (R u88 Z1210 88) 96),(R u96 (R u88 Z1210 88) 96)⟩,⟨Z2339,(R (R Z5621 u102 102) u112 112),Z2339,Z2339⟩,⟨(R u127 Z3166 127),Z7014,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u65 Z237 65),Z4332,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1410,(R Z5050 u76 76),Z1410,Z1410⟩,⟨(R u113 Z2537 113),Z5868,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3325,(R (R Z7173 u18 18) u82 82),Z3325,Z3325⟩⟩,⟨⟨Z512,(R Z4620 u102 102),Z512,Z512⟩,⟨Z1789,(R (R Z5179 u78 78) u112 112),Z1789,Z1789⟩,⟨Z2794,Z6563,Z2794,Z2794⟩,⟨Z3644,(R (R (R Z7278 u18 18) u44 44) u82 82),Z3644,Z3644⟩⟩,⟨⟨(R u15 Z760 15),(R Z4791 u72 72),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R (R u104 (R (R Z2080 u72 72) u102 102) 104) u112 112),(R Z5422 u102 102),(R (R u104 (R (R Z2080 u72 72) u102 102) 104) u112 112),(R (R u104 (R (R Z2080 u72 72) u102 102) 104) u112 112)⟩,⟨Z2991,(R (R Z6834 u44 44) u94 94),Z2991,Z2991⟩,⟨Z3861,(R Z7766 u116 116),Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4152 u78 78),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1285,(R Z4946 u76 76),Z1285,Z1285⟩,⟨Z2356,Z5706,Z2356,Z2356⟩,⟨Z3214,(R (R Z7041 u18 18) u82 82),Z3214,Z3214⟩⟩,⟨⟨(R (R Z296 u72 72) u102 102),Z4374,(R (R Z296 u72 72) u102 102),(R (R Z296 u72 72) u102 102)⟩,⟨Z1493,(R Z5086 u78 78),Z1493,Z1493⟩,⟨(R u49 Z2610 49),Z6064,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3432,(R (R (R Z7197 u18 18) u44 44) u82 82),Z3432,Z3432⟩⟩,⟨⟨(R Z589 u44 44),(R Z4672 u106 106),(R Z589 u44 44),(R Z589 u44 44)⟩,⟨(R u104 Z1845 104),Z5326,(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨(R u127 Z2840 127),(R Z6663 u116 116),(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3697,(R (R Z7348 u44 44) u94 94),Z3697,Z3697⟩⟩,⟨⟨(R Z965 u84 84),(R Z4812 u72 72),(R Z965 u84 84),(R Z965 u84 84)⟩,⟨(R Z2130 u106 106),(R Z5478 u102 102),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u63 Z3025 63),(R Z6871 u116 116),(R u63 Z3025 63),(R u63 Z3025 63)⟩,⟨Z3886,(R Z7837 u116 116),Z3886,Z3886⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4254,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1324,(R Z4964 u76 76),Z1324,Z1324⟩,⟨(R (R (R Z2397 u78 78) u106 106) u112 112),(R (R (R Z5798 u102 102) u106 106) u112 112),(R (R (R Z2397 u78 78) u106 106) u112 112),(R (R (R Z2397 u78 78) u106 106) u112 112)⟩,⟨(R u63 Z3241 63),Z7067,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z4448,(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨(R Z1522 u32 32),(R (R Z5111 u78 78) u112 112),(R Z1522 u32 32),(R Z1522 u32 32)⟩,⟨(R u20 Z2667 20),Z6163,(R u20 Z2667 20),(R u20 Z2667 20)⟩,⟨Z3508,(R (R Z7229 u18 18) u82 82),Z3508,Z3508⟩⟩,⟨⟨Z688,Z4726,Z688,Z688⟩,⟨Z1911,(R Z5348 u112 112),Z1911,Z1911⟩,⟨(R u88 Z2889 88),(R Z6728 u116 116),(R u88 Z2889 88),(R u88 Z2889 88)⟩,⟨Z3756,Z7665,Z3756,Z3756⟩⟩,⟨⟨Z1058,(R (R Z4842 u72 72) u106 106),Z1058,Z1058⟩,⟨Z2204,(R Z5514 u106 106),Z2204,Z2204⟩,⟨(R Z3092 u44 44),(R (R Z6902 u18 18) u82 82),(R Z3092 u44 44),(R Z3092 u44 44)⟩,(R Z4012 u72 72)⟩⟩,⟨⟨⟨(R u20 Z160 20),Z4290,(R u20 Z160 20),(R u20 Z160 20)⟩,⟨Z1381,(R Z4999 u76 76),Z1381,Z1381⟩,⟨(R u49 Z2510 49),(R Z5824 u112 112),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u63 Z3269 63),Z7135,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u65 Z452 65),Z4502,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1712,(R (R Z5159 u78 78) u102 102),Z1712,Z1712⟩,⟨Z2755,(R Z6283 u116 116),Z2755,Z2755⟩,⟨Z3572,(R (R Z7251 u18 18) u82 82),Z3572,Z3572⟩⟩,⟨⟨(R u15 Z734 15),(R (R Z4750 u72 72) u76 76),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R Z1946 u40 40),(R Z5389 u102 102),(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨(R u113 Z2952 113),(R (R Z6754 u18 18) u82 82),(R u113 Z2952 113),(R u113 Z2952 113)⟩,⟨Z3817,Z7742,Z3817,Z3817⟩⟩,⟨⟨(R u88 Z1106 88),(R (R Z4886 u72 72) u106 106),(R u88 Z1106 88),(R u88 Z1106 88)⟩,⟨(R (R (R Z2290 u76 76) u106 106) u112 112),(R (R Z5568 u106 106) u112 112),(R (R (R Z2290 u76 76) u106 106) u112 112),(R (R (R Z2290 u76 76) u106 106) u112 112)⟩,⟨(R Z3122 u116 116),Z6974,(R Z3122 u116 116),(R Z3122 u116 116)⟩,(R Z4057 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4112 u76 76),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u88 (R (R Z1231 u72 72) u84 84) 88),(R (R Z4916 u76 76) u78 78),(R u88 (R (R Z1231 u72 72) u84 84) 88),(R u88 (R (R Z1231 u72 72) u84 84) 88)⟩,⟨Z2343,(R Z5635 u106 106),Z2343,Z2343⟩,⟨Z3186,(R Z7027 u44 44),Z3186,Z3186⟩⟩,⟨⟨Z249,(R Z4344 u106 106),Z249,Z249⟩,⟨(R u96 Z1427 96),(R Z5054 u76 76),(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨(R u49 Z2542 49),Z5955,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3341,(R (R Z7178 u18 18) u82 82),Z3341,Z3341⟩⟩,⟨⟨(R u15 Z519 15),(R Z4633 u112 112),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1799,(R (R Z5188 u78 78) u112 112),Z1799,Z1799⟩,⟨(R Z2802 u102 102),(R Z6583 u44 44),(R Z2802 u102 102),(R Z2802 u102 102)⟩,⟨Z3656,(R (R Z7282 u18 18) u82 82),Z3656,Z3656⟩⟩,⟨⟨(R u15 Z767 15),(R Z4796 u72 72),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z2084,Z5429,Z2084,Z2084⟩,⟨Z3002,Z6842,Z3002,Z3002⟩,⟨Z3873,(R Z7794 u116 116),Z3873,Z3873⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4163 u78 78) u106 106),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1289,(R Z4950 u76 76),Z1289,Z1289⟩,⟨Z2360,(R Z5771 u106 106),Z2360,Z2360⟩,⟨(R Z3225 u94 94),(R (R Z7045 u18 18) u82 82),(R Z3225 u94 94),(R Z3225 u94 94)⟩⟩,⟨⟨Z300,Z4404,Z300,Z300⟩,⟨(R (R Z1497 u94 94) u95 95),(R (R Z5093 u78 78) u102 102),(R (R Z1497 u94 94) u95 95),(R (R Z1497 u94 94) u95 95)⟩,⟨(R u113 Z2635 113),(R Z6083 u44 44),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3437,(R (R Z7215 u18 18) u82 82),Z3437,Z3437⟩⟩,⟨⟨(R u15 Z621 15),Z4684,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u104 Z1855 104),(R Z5331 u102 102),(R u104 Z1855 104),(R u104 Z1855 104)⟩,⟨(R u127 Z2849 127),(R Z6683 u44 44),(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3704,(R Z7474 u44 44),Z3704,Z3704⟩⟩,⟨⟨(R u20 Z978 20),(R (R Z4819 u72 72) u106 106),(R u20 Z978 20),(R u20 Z978 20)⟩,⟨Z2142,(R Z5484 u112 112),Z2142,Z2142⟩,⟨(R u127 Z3049 127),(R Z6878 u116 116),(R u127 Z3049 127),(R u127 Z3049 127)⟩,⟨(R (R Z3980 u72 72) u78 78),(R Z7850 u116 116),(R (R Z3980 u72 72) u78 78),(R (R Z3980 u72 72) u78 78)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4264,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R (R Z1339 u82 82) u94 94),(R Z4969 u76 76),(R (R Z1339 u82 82) u94 94),(R (R Z1339 u82 82) u94 94)⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z5802 u102 102),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3248 127),(R Z7107 u94 94),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u1 Z414 1),Z4458,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u96 (R u88 Z1649 88) 96),(R (R Z5120 u78 78) u106 106),(R u96 (R u88 Z1649 88) 96),(R u96 (R u88 Z1649 88) 96)⟩,⟨(R u49 Z2719 49),(R (R Z6199 u18 18) u82 82),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3524,(R (R (R Z7235 u18 18) u82 82) u116 116),Z3524,Z3524⟩⟩,⟨⟨Z692,(R (R Z4737 u72 72) u76 76),Z692,Z692⟩,⟨(R Z1920 u102 102),(R Z5356 u106 106),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u104 (R u88 Z2901 88) 104),(R Z6737 u94 94),(R u104 (R u88 Z2901 88) 104),(R u104 (R u88 Z2901 88) 104)⟩,⟨Z3761,(R Z7685 u116 116),Z3761,Z3761⟩⟩,⟨⟨Z1071,(R (R Z4861 u72 72) u106 106),Z1071,Z1071⟩,⟨Z2217,(R Z5523 u102 102),Z2217,Z2217⟩,⟨(R Z3096 u44 44),(R (R Z6907 u18 18) u82 82),(R Z3096 u44 44),(R Z3096 u44 44)⟩,(R Z4028 u72 72)⟩⟩,⟨⟨⟨(R (R Z190 u72 72) u84 84),(R Z4298 u112 112),(R (R Z190 u72 72) u84 84),(R (R Z190 u72 72) u84 84)⟩,⟨(R Z1390 u95 95),(R (R (R Z5022 u76 76) u102 102) u106 106),(R Z1390 u95 95),(R Z1390 u95 95)⟩,⟨(R u113 Z2525 113),(R Z5840 u106 106),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u127 Z3292 127),Z7150,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨Z471,(R Z4561 u106 106),Z471,Z471⟩,⟨Z1736,(R (R Z5163 u78 78) u102 102),Z1736,Z1736⟩,⟨Z2767,Z6443,Z2767,Z2767⟩,⟨Z3589,(R (R Z7255 u18 18) u82 82),Z3589,Z3589⟩⟩,⟨⟨(R u15 Z739 15),(R (R Z4758 u72 72) u78 78),(R u15 Z739 15),(R u15 Z739 15)⟩,⟨(R Z2001 u40 40),(R Z5397 u106 106),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u113 Z2958 113),(R (R (R Z6759 u18 18) u44 44) u82 82),(R u113 Z2958 113),(R u113 Z2958 113)⟩,⟨Z3829,Z7746,Z3829,Z3829⟩⟩,⟨⟨Z1145,(R (R Z4894 u72 72) u112 112),Z1145,Z1145⟩,⟨Z2295,Z5574,Z2295,Z2295⟩,⟨(R u63 Z3128 63),Z6981,(R u63 Z3128 63),(R u63 Z3128 63)⟩,(R Z4061 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4131 u78 78),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1259,(R Z4937 u76 76),Z1259,Z1259⟩,⟨Z2348,(R Z5648 u112 112),Z2348,Z2348⟩,⟨Z3197,(R Z7031 u116 116),Z3197,Z3197⟩⟩,⟨⟨Z260,(R Z4354 u112 112),Z260,Z260⟩,⟨Z1452,(R Z5075 u78 78),Z1452,Z1452⟩,⟨(R u49 Z2547 49),Z5995,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3394,(R (R Z7184 u18 18) u82 82),Z3394,Z3394⟩⟩,⟨⟨(R u79 Z556 79),(R Z4652 u106 106),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1814,Z5313,Z1814,Z1814⟩,⟨(R u63 Z2808 63),Z6607,(R u63 Z2808 63),(R u63 Z2808 63)⟩,⟨Z3666,(R (R (R Z7286 u18 18) u44 44) u82 82),Z3666,Z3666⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z4803 u72 72),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z2093,(R Z5445 u102 102),Z2093,Z2093⟩,⟨(R Z3012 u106 106),Z6847,(R Z3012 u106 106),(R Z3012 u106 106)⟩,⟨Z3878,(R Z7810 u44 44),Z3878,Z3878⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4172 u78 78),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1295,(R Z4956 u76 76),Z1295,Z1295⟩,⟨Z2364,(R Z5785 u112 112),Z2364,Z2364⟩,⟨(R Z3229 u94 94),(R (R (R Z7050 u18 18) u82 82) u116 116),(R Z3229 u94 94),(R Z3229 u94 94)⟩⟩,⟨⟨(R u15 Z309 15),Z4410,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1507,(R Z5100 u78 78),Z1507,Z1507⟩,⟨(R u20 Z2654 20),(R (R Z6104 u18 18) u82 82),(R u20 Z2654 20),(R u20 Z2654 20)⟩,⟨Z3455,(R (R Z7219 u18 18) u82 82),Z3455,Z3455⟩⟩,⟨⟨(R u79 Z656 79),Z4708,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R Z1868 u116 116),Z5335,(R Z1868 u116 116),(R Z1868 u116 116)⟩,⟨Z2859,(R Z6703 u116 116),Z2859,Z2859⟩,⟨Z3716,(R Z7639 u94 94),Z3716,Z3716⟩⟩,⟨⟨(R (R u20 (R Z992 u18 18) 20) u24 24),(R Z4823 u72 72),(R (R u20 (R Z992 u18 18) 20) u24 24),(R (R u20 (R Z992 u18 18) 20) u24 24)⟩,⟨Z2146,(R Z5491 u106 106),Z2146,Z2146⟩,⟨(R u127 Z3057 127),(R (R Z6884 u18 18) u82 82),(R u127 Z3057 127),(R u127 Z3057 127)⟩,(R Z3992 u72 72)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4276,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1364,(R Z4974 u76 76),Z1364,Z1364⟩,⟨(R u127 (R u79 Z2443 79) 127),(R (R Z5811 u102 102) u112 112),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3254 127),Z7117,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4478 u102 102),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5130 u78 78),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2733 113),(R (R Z6219 u18 18) u82 82),(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3539,(R (R (R Z7242 u18 18) u82 82) u94 94),Z3539,Z3539⟩⟩,⟨⟨Z696,(R (R (R Z4742 u72 72) u76 76) u102 102),Z696,Z696⟩,⟨Z1931,(R Z5378 u112 112),Z1931,Z1931⟩,⟨(R u49 Z2921 49),Z6744,(R u49 Z2921 49),(R u49 Z2921 49)⟩,⟨Z3765,(R Z7696 u94 94),Z3765,Z3765⟩⟩,⟨⟨Z1076,(R (R (R Z4872 u72 72) u102 102) u112 112),Z1076,Z1076⟩,⟨Z2225,(R (R Z5552 u102 102) u106 106),Z2225,Z2225⟩,⟨Z3107,(R (R (R Z6914 u18 18) u82 82) u116 116),Z3107,Z3107⟩,(R Z4038 u72 72)⟩⟩,⟨⟨⟨(R u1 Z201 1),Z4307,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u20 Z1396 20),(R (R Z5028 u76 76) u102 102),(R u20 Z1396 20),(R u20 Z1396 20)⟩,⟨(R u113 Z2529 113),(R (R Z5848 u106 106) u112 112),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u127 (R u96 Z3299 96) 127),(R Z7163 u44 44),(R u127 (R u96 Z3299 96) 127),(R u127 (R u96 Z3299 96) 127)⟩⟩,⟨⟨Z483,(R (R Z4593 u102 102) u106 106),Z483,Z483⟩,⟨(R (R Z1760 u102 102) u106 106),(R Z5169 u78 78),(R (R Z1760 u102 102) u106 106),(R (R Z1760 u102 102) u106 106)⟩,⟨Z2776,(R Z6499 u94 94),Z2776,Z2776⟩,⟨Z3613,(R (R (R Z7262 u18 18) u82 82) u116 116),Z3613,Z3613⟩⟩,⟨⟨(R u79 Z744 79),(R (R Z4765 u72 72) u78 78),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u104 Z2007 104),(R Z5402 u106 106),(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨Z2971,(R (R Z6763 u18 18) u82 82),Z2971,Z2971⟩,⟨Z3837,Z7758,Z3837,Z3837⟩⟩,⟨⟨(R u88 Z1156 88),(R (R Z4900 u72 72) u112 112),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨Z2318,(R Z5582 u112 112),Z2318,Z2318⟩,⟨(R u127 Z3151 127),(R Z6996 u44 44),(R u127 Z3151 127),(R u127 Z3151 127)⟩,(R Z4068 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4138 u78 78),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1268,(R Z4942 u76 76),Z1268,Z1268⟩,⟨Z2352,(R Z5679 u102 102),Z2352,Z2352⟩,⟨Z3201,Z7036,Z3201,Z3201⟩⟩,⟨⟨Z267,Z4362,Z267,Z267⟩,⟨Z1471,(R (R Z5081 u78 78) u106 106),Z1471,Z1471⟩,⟨(R u113 Z2575 113),(R Z6019 u116 116),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3410,(R (R Z7190 u18 18) u82 82),Z3410,Z3410⟩⟩,⟨⟨Z579,(R Z4661 u106 106),Z579,Z579⟩,⟨Z1822,Z5319,Z1822,Z1822⟩,⟨(R u63 Z2824 63),Z6623,(R u63 Z2824 63),(R u63 Z2824 63)⟩,⟨Z3680,(R (R (R Z7290 u18 18) u82 82) u116 116),Z3680,Z3680⟩⟩,⟨⟨(R u20 Z922 20),(R Z4807 u72 72),(R u20 Z922 20),(R u20 Z922 20)⟩,⟨Z2107,(R Z5469 u112 112),Z2107,Z2107⟩,⟨(R Z3016 u106 106),(R Z6860 u116 116),(R Z3016 u106 106),(R Z3016 u106 106)⟩,⟨Z3882,Z7817,Z3882,Z3882⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4180 u78 78),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1304,(R Z4960 u76 76),Z1304,Z1304⟩,⟨Z2368,(R Z5794 u102 102),Z2368,Z2368⟩,⟨(R u63 Z3235 63),Z7062,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R Z349 u72 72),Z4432,(R Z349 u72 72),(R Z349 u72 72)⟩,⟨Z1517,(R (R Z5106 u78 78) u102 102),Z1517,Z1517⟩,⟨(R u20 Z2662 20),Z6147,(R u20 Z2662 20),(R u20 Z2662 20)⟩,⟨Z3462,(R (R Z7225 u18 18) u82 82),Z3462,Z3462⟩⟩,⟨⟨(R u79 Z660 79),(R Z4716 u112 112),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1893,Z5339,Z1893,Z1893⟩,⟨(R (R Z2883 u24 24) u40 40),Z6721,(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩,⟨Z3735,Z7648,Z3735,Z3735⟩⟩,⟨⟨Z1046,(R (R Z4834 u72 72) u112 112),Z1046,Z1046⟩,⟨Z2156,(R Z5504 u112 112),Z2156,Z2156⟩,⟨Z3068,Z6893,Z3068,Z3068⟩,(R Z3998 u72 72)⟩⟩,⟨⟨⟨Z150,Z4284,Z150,Z150⟩,⟨Z1371,(R (R Z4982 u76 76) u102 102),Z1371,Z1371⟩,⟨(R (R Z2476 u40 40) u44 44),(R Z5815 u102 102),(R (R Z2476 u40 40) u44 44),(R (R Z2476 u40 40) u44 44)⟩,⟨(R u127 (R Z3263 u95 95) 127),Z7131,(R u127 (R Z3263 u95 95) 127),(R u127 (R Z3263 u95 95) 127)⟩⟩,⟨⟨(R u65 Z446 65),Z4492,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5150 u78 78) u106 106),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2744 113),(R (R Z6227 u18 18) u82 82),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3557,(R (R (R Z7246 u18 18) u82 82) u94 94),Z3557,Z3557⟩⟩,⟨⟨(R u15 Z728 15),(R (R Z4746 u72 72) u76 76),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1941,(R (R Z5383 u102 102) u106 106),Z1941,Z1941⟩,⟨(R u113 Z2940 113),(R (R Z6749 u18 18) u82 82),(R u113 Z2940 113),(R u113 Z2940 113)⟩,⟨Z3773,(R (R Z7730 u94 94) u116 116),Z3773,Z3773⟩⟩,⟨⟨Z1096,(R (R Z4879 u72 72) u112 112),Z1096,Z1096⟩,⟨Z2238,(R Z5556 u102 102),Z2238,Z2238⟩,⟨Z3116,Z6930,Z3116,Z3116⟩,(R (R Z4049 u76 76) u78 78)⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4318,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u20 Z1403 20),(R (R Z5039 u76 76) u106 106),(R u20 Z1403 20),(R u20 Z1403 20)⟩,⟨(R u113 Z2533 113),(R Z5852 u106 106),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3320,(R Z7167 u116 116),Z3320,Z3320⟩⟩,⟨⟨(R (R (R Z508 u76 76) u78 78) u106 106),(R (R Z4606 u102 102) u112 112),(R (R (R Z508 u76 76) u78 78) u106 106),(R (R (R Z508 u76 76) u78 78) u106 106)⟩,⟨Z1765,(R (R (R Z5174 u78 78) u106 106) u112 112),Z1765,Z1765⟩,⟨Z2781,Z6540,Z2781,Z2781⟩,⟨Z3637,(R (R Z7268 u18 18) u82 82),Z3637,Z3637⟩⟩,⟨⟨(R u79 Z751 79),(R Z4785 u72 72),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u104 Z2062 104),(R Z5413 u112 112),(R u104 Z2062 104),(R u104 Z2062 104)⟩,⟨Z2984,Z6819,Z2984,Z2984⟩,⟨Z3849,(R Z7762 u44 44),Z3849,Z3849⟩⟩,⟨⟨(R u88 Z1162 88),(R (R Z4906 u76 76) u78 78),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z2328,Z5586,Z2328,Z2328⟩,⟨(R u127 Z3162 127),Z7000,(R u127 Z3162 127),(R u127 Z3162 127)⟩,(R (R Z4086 u76 76) u102 102)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24601 ok24601)
