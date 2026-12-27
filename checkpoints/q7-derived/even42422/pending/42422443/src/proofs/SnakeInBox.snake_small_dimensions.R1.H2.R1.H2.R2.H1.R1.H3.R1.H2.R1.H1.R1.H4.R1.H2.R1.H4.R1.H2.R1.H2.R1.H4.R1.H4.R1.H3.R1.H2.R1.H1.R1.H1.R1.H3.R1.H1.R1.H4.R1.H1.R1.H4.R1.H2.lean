import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H1_R1_H4_R1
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
private def s36941 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3424565) (lf 8560054943508725055508) (lf 57349)) (node (lf 2751782921) (lf 1008911876090257472) (lf 9002956967253887303740) (lf 2751782921)) (node (lf 6241738765) (lf 8265069181109560524844) (lf 6241738765) (lf 6241738765)) (node (lf 1925227) (lf 1098983324385181746) (lf 1925227) (lf 1925227))) (node (node (lf 13624270987) (lf 3375457) (lf 108862791794726) (lf 13624270987)) (node (lf 1466419) (lf 8264925050528321617936) (lf 1099005860212703320) (lf 1466419)) (node (lf 51133264076869) (lf 1008922871206674484) (lf 51133264076869) (lf 51133264076869)) (node (lf 17248952553) (lf 127550328922200) (lf 17248952553) (lf 17248952553))) (node (node (lf 1220629) (lf 864780748316999696) (lf 127555697705016) (lf 1220629)) (node (lf 106115288719529) (lf 1080959575597105180) (lf 106115288719529) (lf 106115288719529)) (node (lf 138003407855771) (lf 122604941836296) (lf 138003407855771) (lf 138003407855771)) (node (lf 141303956283577) (lf 891810587452260360) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 86441664369572614215221262) (lf 837764099630121004) (lf 9002893911361545863218) (lf 86441664369572614215221262)) (node (lf 1564855) (lf 1080956277062271016) (lf 1564855) (lf 1564855)) (node (lf 1925315) (lf 1062930883168428052) (lf 1925315) (lf 1925315)) (node (lf 8657969249) (lf 120955675049996) (lf 8657969249) (lf 8657969249)))) (node (node (node (lf 1597579) (lf 3408193) (lf 7305712375291212873748) (lf 1597579)) (node (lf 1400875) (lf 1008922877850550356) (lf 8117477227315245695044) (lf 1400875)) (node (lf 16040714443) (lf 954858784151732270) (lf 16040714443) (lf 16040714443)) (node (lf 7584194667) (lf 990899676537126980) (lf 7584194667) (lf 7584194667))) (node (node (lf 95117487743115) (lf 3342697) (lf 7231970444888118886438) (lf 95117487743115)) (node (lf 8929061901273685835922) (lf 9150404794865009737744) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 134704470319301) (lf 8855401025763917086774) (lf 134704470319301) (lf 134704470319301)) (node (lf 16309182643) (lf 891789696731021320) (lf 16309182643) (lf 16309182643))) (node (node (lf 1237127) (lf 92369915805724) (lf 120959433146436) (lf 1237127)) (node (lf 103916399648939) (lf 954868679756480540) (lf 103916399648939) (lf 103916399648939)) (node (lf 6510321749) (lf 122608834625544) (lf 6510321749) (lf 6510321749)) (node (lf 16846250203) (lf 909834881834975240) (lf 16846250203) (lf 16846250203))) (node (node (lf 1318945) (lf 927848737299611694) (lf 9002956961756329164850) (lf 1318945)) (node (lf 565315) (lf 7822284270745919422504) (lf 565315) (lf 565315)) (node (lf 15906709733) (lf 1099000915765919782) (lf 15906709733) (lf 15906709733)) (node (lf 3293443) (lf 8560117989505461846028) (lf 3293443) (lf 3293443)))) (node (node (node (lf 13221601413) (lf 3342663) (lf 7305793440084505690132) (lf 13221601413)) (node (lf 8633859947400709554314) (lf 774698303697944592) (lf 909835982286176326) (lf 8633859947400709554314)) (node (lf 1728595) (lf 8265069182209072152622) (lf 1728595) (lf 1728595)) (node (lf 131957302001836) (lf 1004423676470984774) (lf 131957302001836) (lf 131957302001836))) (node (node (lf 11745222795) (lf 3424633) (lf 9003056034351061729318) (lf 11745222795)) (node (lf 7852171285) (lf 8265123208911926280208) (lf 7852171285) (lf 7852171285)) (node (lf 48934106488855) (lf 9150539929242110165056) (lf 48934106488855) (lf 48934106488855)) (node (lf 136355885498580) (lf 1062930883167813640) (lf 136355885498580) (lf 136355885498580))) (node (node (lf 1269787) (lf 116561319460892) (lf 14093582418) (lf 1269787)) (node (lf 35738222026805) (lf 1008923970718318620) (lf 35738222026805) (lf 35738222026805)) (node (lf 778331) (lf 129749620613128) (lf 778331) (lf 778331)) (node (lf 14020102020550485573692) (lf 1044950569250865160) (lf 14020102020550485573692) (lf 14020102020550485573692))) (node (node (lf 3557138473) (lf 119857706909748) (lf 7748515317645549535288) (lf 3557138473)) (node (lf 12027736550504854511682) (lf 9150548923247225389096) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 16577798375) (lf 14966816828) (lf 16577798375) (lf 16577798375)) (node (lf 3293461) (lf 8707745985290935238668) (lf 3293461) (lf 3293461)))) (node (node (node (lf 22541129293829) (lf 3277139) (lf 8117513229723985657876) (lf 22541129293829)) (node (lf 129754989961386) (lf 7895963147455695224848) (lf 990902974870650954) (lf 129754989961386)) (node (lf 8929206034056162730178) (lf 927843783054671924) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 16040911023) (lf 1062960569982378058) (lf 16040911023) (lf 16040911023))) (node (node (lf 1204243) (lf 3473791) (lf 107764085456946) (lf 1204243)) (node (lf 9076653869361651925158) (lf 783720896249823260) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1549304248486510676) (lf 9150666037728258162766) (lf 1549304248486510676) (lf 1549304248486510676)) (node (lf 16577650871) (lf 1062942977795899400) (lf 16577650871) (lf 16577650871))) (node (node (lf 51131384569877) (lf 864783498371137576) (lf 7305739413381651562546) (lf 51131384569877)) (node (lf 33538661785629) (lf 8855211866882985787432) (lf 33538661785629) (lf 33538661785629)) (node (lf 843877) (lf 1099000914021089292) (lf 843877) (lf 843877)) (node (lf 2056415) (lf 91268860657676) (lf 2056415) (lf 2056415))) (node (node (lf 96218610196615) (lf 927843788759089210) (lf 7453367414664683094076) (lf 96218610196615)) (node (lf 1663051) (lf 1008900880973856812) (lf 1663051) (lf 1663051)) (node (lf 13282196226605860028456) (lf 15570821224) (lf 13282196226605860028456) (lf 13282196226605860028456)) (node (lf 3326245) (lf 990868890010189836) (lf 3326245) (lf 3326245))))) (node (node (node (node (lf 155655) (lf 3473719) (lf 107762072190996) (lf 155655)) (node (lf 57727112241161) (lf 1080971125838446656) (lf 8560280145480326545468) (lf 57727112241161)) (node (lf 7315431437) (lf 8855392013067104190508) (lf 7315431437) (lf 7315431437)) (node (lf 7181262891) (lf 990893079467360312) (lf 7181262891) (lf 7181262891))) (node (node (lf 7453250302387237781643) (lf 3490145) (lf 127554489745446) (lf 7453250302387237781643)) (node (lf 63225878470707) (lf 837748699420852240) (lf 9003074078436385194076) (lf 63225878470707)) (node (lf 48933972254741) (lf 1080981565829988404) (lf 48933972254741) (lf 48933972254741)) (node (lf 7852679251) (lf 1062970465587028060) (lf 7852679251) (lf 7852679251))) (node (node (lf 10182981059645553156114) (lf 954852740864573456) (lf 108864268189756) (lf 10182981059645553156114)) (node (lf 136901614297257) (lf 116553870114844) (lf 136901614297257) (lf 136901614297257)) (node (lf 9224371956933029609626) (lf 122606955347976) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 9445854497302812360888) (lf 990889780730806280) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 1564833) (lf 981879287706239020) (lf 8117459203021131530290) (lf 1564833)) (node (lf 11806492703664705601592) (lf 7896026211044618059816) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 8929278100447367282850) (lf 1004400584578973734) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 17249018081) (lf 6789203536828359393292) (lf 17249018081) (lf 17249018081)))) (node (node (node (lf 1089541) (lf 3522881) (lf 8117369114535909539860) (lf 1089541)) (node (lf 10994736881380184383498) (lf 1008923977362178134) (lf 8707809066472044118084) (lf 10994736881380184383498)) (node (lf 8781650092016033906830) (lf 1116988373152989230) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 7584194661) (lf 1062957271447494724) (lf 7584194661) (lf 7584194661))) (node (node (lf 774698310208405636) (lf 3441009) (lf 8707709970787567370278) (lf 774698310208405636)) (node (lf 4094074931) (lf 8855301925681393827856) (lf 4094074931) (lf 4094074931)) (node (lf 121510330671253) (lf 8265006138411358617658) (lf 121510330671253) (lf 121510330671253)) (node (lf 7852679221) (lf 990868890009567240) (lf 7852679221) (lf 7852679221))) (node (node (lf 14429642899) (lf 95668450738204) (lf 111063962566726) (lf 14429642899)) (node (lf 138001394393259) (lf 1080969471201902620) (lf 138001394393259) (lf 138001394393259)) (node (lf 6510321693) (lf 115455096930312) (lf 6510321693) (lf 6510321693)) (node (lf 8255348845) (lf 1098986069003108360) (lf 8255348845) (lf 8255348845))) (node (node (lf 4362346513) (lf 1008913530592428078) (lf 8560280139982768406578) (lf 4362346513)) (node (lf 1614019) (lf 9150449844055423057960) (lf 1614019) (lf 1614019)) (node (lf 15906676933) (lf 860285396771553322) (lf 15906676933) (lf 15906676933)) (node (lf 3211529) (lf 7453331359479384997900) (lf 3211529) (lf 3211529)))) (node (node (node (lf 2617319431) (lf 3375437) (lf 8117450179329202356244) (lf 2617319431)) (node (lf 4094009387) (lf 927820693310242832) (lf 8560235114981610897478) (lf 4094009387)) (node (lf 102158438020456222141603906) (lf 8855392014166615818286) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 7584211023) (lf 1062972120894373958) (lf 7584211023) (lf 7584211023))) (node (node (lf 13892968591) (lf 3539321) (lf 108863060230186) (lf 13892968591)) (node (lf 65424633159703) (lf 783718697226534940) (lf 65424633159703) (lf 65424633159703)) (node (lf 135804116066455) (lf 8265123235300205346880) (lf 135804116066455) (lf 135804116066455)) (node (lf 2023543) (lf 846767993437601800) (lf 2023543) (lf 2023543))) (node (node (lf 3959644179) (lf 123156241842204) (lf 14764703832) (lf 3959644179)) (node (lf 33539064504365) (lf 1117015860944044060) (lf 33539064504365) (lf 33539064504365)) (node (lf 1827035) (lf 12818939916) (lf 1827035) (lf 1827035)) (node (lf 1007727) (lf 129749620555784) (lf 1007727) (lf 1007727))) (node (node (lf 1315106070263595048) (lf 131952334995508) (lf 9002893914660080746552) (lf 1315106070263595048)) (node (lf 98531217821735768159698950) (lf 8855446054063609479208) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16040911015) (lf 13289119814) (lf 16040911015) (lf 16040911015)) (node (lf 3473693) (lf 8117459182130410602508) (lf 3473693) (lf 3473693)))) (node (node (node (lf 1188972292932182022) (lf 3424597) (lf 1044916484390453268) (lf 1188972292932182022)) (node (lf 1433647) (lf 9150341744470226436112) (lf 8707908148962381332554) (lf 1433647)) (node (lf 8929206034056095482002) (lf 1116994970222805044) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 62129856946281) (lf 122609640079442) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 5570453523) (lf 131952334995523) (lf 11946098738) (lf 5570453523)) (node (lf 1515577) (lf 864785690750451740) (lf 1515577) (lf 1515577)) (node (lf 51133398278219) (lf 8855419056655101018196) (lf 51133398278219) (lf 51133398278219)) (node (lf 66528306077785) (lf 12616957960) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 85837127663781805736280084) (lf 963877533915988008) (lf 8707691962986127622194) (lf 85837127663781805736280084)) (node (lf 106115557187757) (lf 7084333443002902364200) (lf 106115557187757) (lf 106115557187757)) (node (lf 942187) (lf 801722101760671764) (lf 942187) (lf 942187)) (node (lf 2023615) (lf 6936741460621285212172) (lf 2023615) (lf 2023615))) (node (node (lf 127004935774343) (lf 981891933633462330) (lf 8560172059089269456956) (lf 127004935774343)) (node (lf 99740291233317385788735498) (lf 8264961094718503436332) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 136904835915945) (lf 15838576735) (lf 136904835915945) (lf 136904835915945)) (node (lf 3244331) (lf 8707854071681992327180) (lf 3244331) (lf 3244331))))) (node (node (node (node (lf 1204357) (lf 3359035) (lf 9932832788) (lf 1204357)) (node (lf 57728185999369) (lf 981897979403911246) (lf 9003056046445689634876) (lf 57728185999369)) (node (lf 1495254456089477132) (lf 9150548925446248644652) (lf 1495254456089477132) (lf 1495254456089477132)) (node (lf 15906726059) (lf 891820484734795844) (lf 15906726059) (lf 15906726059))) (node (node (lf 1946263563) (lf 3195235) (lf 8560090982201348735014) (lf 1946263563)) (node (lf 102816619585683) (lf 963849490866274320) (lf 102816619585683) (lf 102816619585683)) (node (lf 64327672045589) (lf 1117015860944044084) (lf 64327672045589) (lf 64327672045589)) (node (lf 16577896691) (lf 1099008064269221996) (lf 16577896691) (lf 16577896691))) (node (node (lf 14295408787) (lf 981874338628845584) (lf 120958896275516) (lf 14295408787)) (node (lf 16711688377) (lf 131948911951900) (lf 16711688377) (lf 16711688377)) (node (lf 6510321755) (lf 105015306240008) (lf 6510321755) (lf 6510321755)) (node (lf 1153058410180968632) (lf 1044936275599491080) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 1564827) (lf 1080958479508570156) (lf 7748542335944778924082) (lf 1564827)) (node (lf 106115557171361) (lf 7084387486198430908456) (lf 106115557171361) (lf 106115557171361)) (node (lf 7047258181) (lf 909818390569893926) (lf 7047258181) (lf 7047258181)) (node (lf 17248821441) (lf 801717705391882252) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 4630585349) (lf 3260741) (lf 7748461254658811691028) (lf 4630585349)) (node (lf 102815948431499) (lf 1008926176385433690) (lf 1062957271447437380) (lf 102815948431499)) (node (lf 16175079631) (lf 7084387489496965791790) (lf 16175079631) (lf 16175079631)) (node (lf 892973) (lf 1004413780866187334) (lf 892973) (lf 892973))) (node (node (lf 1171471) (lf 3539313) (lf 9002893904764476096550) (lf 1171471)) (node (lf 7852171315) (lf 8855364976076177129488) (lf 7852171315) (lf 7852171315)) (node (lf 990909030104334484) (lf 8265096210403906191418) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 8121131061) (lf 9932275720) (lf 8121131061) (lf 8121131061))) (node (node (lf 12416376981) (lf 100066497314844) (lf 127556637229126) (lf 12416376981)) (node (lf 138001260109979) (lf 1008919572671741980) (lf 138001260109979) (lf 138001260109979)) (node (lf 761885) (lf 14965997576) (lf 761885) (lf 761885)) (node (lf 7852630077) (lf 1098987168514752520) (lf 7852630077) (lf 7852630077))) (node (node (lf 1581217) (lf 102265520603188) (lf 7231970454783723536440) (lf 1581217)) (node (lf 1613893) (lf 9150512894450206359592) (lf 1613893) (lf 1613893)) (node (lf 7449944167) (lf 122606955724842) (lf 7449944167) (lf 7449944167)) (node (lf 3408145) (lf 8707709956493916209164) (lf 3408145) (lf 3408145)))) (node (node (node (lf 79187223900077411688054791) (lf 3359055) (lf 7748524305053594992660) (lf 79187223900077411688054791)) (node (lf 4094009357) (lf 6346436645261274316816) (lf 1098987168514900038) (lf 4094009357)) (node (lf 102158438020456222074355730) (lf 8855446057362144362542) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 7449731119) (lf 1004418179181199434) (lf 7449731119) (lf 7449731119))) (node (node (lf 18143082815497) (lf 3391869) (lf 127554758180906) (lf 18143082815497)) (node (lf 101717107957927) (lf 864783491727163420) (lf 101717107957927) (lf 101717107957927)) (node (lf 1108007568553853078) (lf 9150666030031676768320) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 16712130803) (lf 1044926379994693640) (lf 16712130803) (lf 16712130803))) (node (node (lf 14698111123) (lf 131954482479132) (lf 127558113624156) (lf 14698111123)) (node (lf 4094124077) (lf 6715389554328785485864) (lf 4094124077) (lf 4094124077)) (node (lf 12987084341976450695256) (lf 1004410478438940684) (lf 12987084341976450695256) (lf 12987084341976450695256)) (node (lf 115457138689183988937637950) (lf 1098999263142838280) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 1368103) (lf 954870335600754742) (lf 945857082723811384) (lf 1368103)) (node (lf 14430036103) (lf 7084333445201925619756) (lf 14430036103) (lf 14430036103)) (node (lf 9076870068535266164902) (lf 13556768842) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3408159) (lf 7748542315054057996300) (lf 3408159) (lf 3408159)))) (node (node (node (lf 5033271307) (lf 3277145) (lf 9003056024455457079316) (lf 5033271307)) (node (lf 131403384971431) (lf 7600833256674315042832) (lf 1098993765584666706) (lf 131403384971431)) (node (lf 64327403610195) (lf 981890277923356724) (lf 64327403610195) (lf 64327403610195)) (node (lf 1657395039200723048) (lf 1044950575089516626) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 12013707411) (lf 774708755769425936) (lf 134152364916786) (lf 12013707411)) (node (lf 35737953558569) (lf 981879282806915100) (lf 35737953558569) (lf 35737953558569)) (node (lf 121510733439179) (lf 8855419057754612645974) (lf 121510733439179) (lf 121510733439179)) (node (lf 113643749955258445950943320) (lf 14093533192) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 270363) (lf 1080956280485314600) (lf 846774592386596914) (lf 270363)) (node (lf 12685099180) (lf 819747494782468136) (lf 12685099180) (lf 12685099180)) (node (lf 1990885) (lf 1004411578487455764) (lf 1990885) (lf 1990885)) (node (lf 2105473) (lf 97865930522636) (lf 2105473) (lf 2105473))) (node (node (lf 127005875298439) (lf 1080971125435793466) (lf 8117459208518689669180) (lf 127005875298439)) (node (lf 981897982089117834) (lf 8264979109117012951084) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 16712016101) (lf 882803389875388466) (lf 16712016101) (lf 16712016101)) (node (lf 3359023) (lf 91269397528596) (lf 3359023) (lf 3359023))))) (node (node (node (node (lf 1204359) (lf 3506491) (lf 134150351650836) (lf 1204359)) (node (lf 15570641062) (lf 1117005970372755534) (lf 8707755023276515573828) (lf 15570641062)) (node (lf 12322848423038629232654) (lf 9150593961442522431532) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 16846250155) (lf 945863679390810175) (lf 16846250155) (lf 16846250155))) (node (node (lf 1946296333) (lf 3178857) (lf 7231952430489609371686) (lf 1946296333)) (node (lf 837769598262853778) (lf 1116971880478572560) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 102762974726248130400518164) (lf 9150449851752004452406) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 16577880275) (lf 801717702841434120) (lf 16577880275) (lf 16577880275))) (node (node (lf 3691175955) (lf 1080953530431176720) (lf 108864805060676) (lf 3691175955)) (node (lf 33539064487979) (lf 1008908577555300380) (lf 33539064487979) (lf 33539064487979)) (node (lf 761947) (lf 107758515421192) (lf 761947) (lf 761947)) (node (lf 1007675) (lf 990895278289027080) (lf 1007675) (lf 1007675))) (node (node (lf 1826967) (lf 819750800632234030) (lf 9002920932959310135346) (lf 1826967)) (node (lf 9445602264933595545760) (lf 8264979106917989695528) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 893029) (lf 990883183862710310) (lf 893029) (lf 893029)) (node (lf 3195139) (lf 7305739392490930634764) (lf 3195139) (lf 3195139)))) (node (node (node (lf 172037) (lf 3211591) (lf 846758099712180244) (lf 172037)) (node (lf 129204361715851) (lf 1080987068958376032) (lf 9003002007648207601732) (lf 129204361715851)) (node (lf 1843345) (lf 7822284274044454305838) (lf 1843345) (lf 1843345)) (node (lf 1080994218402152620) (lf 108864469663814) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 9731956875) (lf 3309941) (lf 8560280133385698639910) (lf 9731956875)) (node (lf 7852204085) (lf 9150539902853831098384) (lf 7852204085) (lf 7852204085)) (node (lf 1761367) (lf 9150512907644345892928) (lf 1761367) (lf 1761367)) (node (lf 136905641320661) (lf 945837291111350280) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 101165808402580) (lf 105564055535644) (lf 120959835799626) (lf 101165808402580)) (node (lf 9224227824150620029082) (lf 1008922871206674460) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 15034196186) (lf 127550328659976) (lf 15034196186) (lf 15034196186)) (node (lf 14020102023849557459004) (lf 1044946171204288520) (lf 14020102023849557459004) (lf 14020102023849557459004))) (node (node (lf 15101075617) (lf 113262784528436) (lf 8707709980683172020280) (lf 15101075617)) (node (lf 15369543813) (lf 8855392010868080934952) (lf 15369543813) (lf 15369543813)) (node (lf 7986798663) (lf 12819251250) (lf 7986798663) (lf 7986798663)) (node (lf 3391763) (lf 7748515293456293724172) (lf 3391763) (lf 3391763)))) (node (node (node (lf 13355901063) (lf 3539279) (lf 7748542319452104507412) (lf 13355901063)) (node (lf 130304812884139) (lf 6862945479326081286160) (lf 9003056051943247773766) (lf 130304812884139)) (node (lf 133605361361107) (lf 864791188308672564) (lf 133605361361107) (lf 133605361361107)) (node (lf 16175194287) (lf 1004423676739420234) (lf 16175194287) (lf 16175194287))) (node (node (lf 1224996691971768328) (lf 3539325) (lf 8560136020396645777450) (lf 1224996691971768328)) (node (lf 135802102669479) (lf 981877083783626780) (lf 135802102669479) (lf 135802102669479)) (node (lf 66526963769431) (lf 9150548944137946316878) (lf 66526963769431) (lf 66526963769431)) (node (lf 16577880279) (lf 846770192460890120) (lf 16577880279) (lf 16577880279))) (node (node (lf 981886983751221386) (lf 783718705078321192) (lf 134155988795496) (lf 981886983751221386)) (node (lf 4362575925) (lf 7822194198753371848744) (lf 4362575925) (lf 4362575925)) (node (lf 12987084341976450662432) (lf 122604942458892) (lf 12987084341976450662432) (lf 12987084341976450662432)) (node (lf 2105567) (lf 81373255860236) (lf 2105567) (lf 2105567))) (node (node (lf 10847144912193109426215) (lf 1008913531129298998) (lf 9003002001051137835064) (lf 10847144912193109426215)) (node (lf 15637995717) (lf 837764092583641132) (lf 15637995717) (lf 15637995717)) (node (lf 13282196226605860044900) (lf 1564760) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3178789) (lf 9002920912068589207564) (lf 3178789) (lf 3178789)))) (node (node (node (lf 10403029131) (lf 3473755) (lf 97867675353126) (lf 10403029131)) (node (lf 1071961176664260774) (lf 9150359758868735950864) (lf 1044956066809086040) (lf 1071961176664260774)) (node (lf 51132995624981) (lf 954876376337989684) (lf 51132995624981) (lf 51132995624981)) (node (lf 16175194345) (lf 1099000918718709842) (lf 16175194345) (lf 16175194345))) (node (node (lf 12013756563) (lf 819744752043212816) (lf 111063023042616) (lf 12013756563)) (node (lf 66524816023605) (lf 837765192095219740) (lf 66524816023605) (lf 66524816023605)) (node (lf 121510733373595) (lf 8855446081551400173658) (lf 121510733373595) (lf 121510733373595)) (node (lf 136905775554793) (lf 15838576648) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 221199) (lf 1116999921246863400) (lf 7305793456577180106802) (lf 221199)) (node (lf 516151) (lf 954855485616848936) (lf 516151) (lf 516151)) (node (lf 1990887) (lf 81370236518420) (lf 1990887) (lf 1990887)) (node (lf 1056833) (lf 108861046964236) (lf 1056833) (lf 1056833))) (node (node (lf 8486322021408760414342) (lf 954870336271843392) (lf 8560199080687033729084) (lf 8486322021408760414342)) (node (lf 6241738821) (lf 7896071249239915102252) (lf 6241738821) (lf 6241738821)) (node (lf 136905372803241) (lf 105015306551346) (lf 136905372803241) (lf 136905372803241)) (node (lf 3162419) (lf 8707610881700160389140) (lf 3162419) (lf 3162419)))))) (node (node (node (node (node (lf 90117) (lf 3359031) (lf 97866467393556) (lf 90117)) (node (lf 7046766631) (lf 1008913531800387648) (lf 990895278289256508) (lf 7046766631)) (node (lf 7315480589) (lf 8855364991469339918380) (lf 7315480589) (lf 7315480589)) (node (lf 7449976939) (lf 882806688410271800) (lf 7449976939) (lf 7449976939))) (node (node (lf 11476885643) (lf 3408225) (lf 115459861659686) (lf 11476885643)) (node (lf 32439284441139) (lf 8855220860888101011472) (lf 1099008059235991640) (lf 32439284441139)) (node (lf 64327672078421) (lf 1080980466318344244) (lf 64327672078421) (lf 64327672078421)) (node (lf 1153054011731837160) (lf 129749620613208) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 29139004465171) (lf 878307490117713936) (lf 129754720993336) (lf 29139004465171)) (node (lf 12953526455) (lf 1116988373152940060) (lf 12953526455) (lf 12953526455)) (node (lf 9224371956933029675210) (lf 81370235961352) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 136905641238713) (lf 909824986230177800) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 1319067) (lf 864785697394393132) (lf 7453376416366379712562) (lf 1319067)) (node (lf 1564847) (lf 6863008542915004121128) (lf 1564847) (lf 1564847)) (node (lf 1925283) (lf 1004396186532397094) (lf 1925283) (lf 1925283)) (node (lf 8657969217) (lf 127552744914956) (lf 8657969217) (lf 8657969217)))) (node (node (node (lf 1335443) (lf 3440961) (lf 7453286327881157722132) (lf 1335443)) (node (lf 32438747504683) (lf 1080980471888609364) (lf 8707773037675025088580) (lf 32438747504683)) (node (lf 13893197967) (lf 963865983540690990) (lf 13893197967) (lf 13893197967)) (node (lf 7584194667) (lf 1004423676336767044) (lf 7584194667) (lf 7584194667))) (node (node (lf 95117487743109) (lf 3285391) (lf 7453331373773036159014) (lf 95117487743109)) (node (lf 3825639475) (lf 7822257235954015617040) (lf 3825639475) (lf 3825639475)) (node (lf 117112149942421) (lf 8855419040162426601526) (lf 117112149942421) (lf 117112149942421)) (node (lf 9224480056519836713138) (lf 909804095508938760) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1499287) (lf 107213658325020) (lf 127556503011396) (lf 1499287)) (node (lf 103916399648923) (lf 963875879145439260) (lf 103916399648923) (lf 103916399648923)) (node (lf 53332555767837) (lf 111057050353672) (lf 53332555767837) (lf 53332555767837)) (node (lf 16846250171) (lf 945863679390810120) (lf 16846250171) (lf 16846250171))) (node (node (lf 2214830097) (lf 963865988708352046) (lf 990889780731117618) (lf 2214830097)) (node (lf 581699) (lf 7896071247040891846696) (lf 581699) (lf 581699)) (node (lf 16443580645) (lf 12819185706) (lf 16443580645) (lf 16443580645)) (node (lf 3326211) (lf 8707691942095406694412) (lf 3326211) (lf 3326211)))) (node (node (node (lf 13221666949) (lf 3162443) (lf 7453367392674450538516) (lf 13221666949)) (node (lf 8633913990596238000266) (lf 783705503086903312) (lf 8707773038774536716358) (lf 8633913990596238000266)) (node (lf 50033618231379) (lf 9150512897748741242926) (lf 50033618231379) (lf 50033618231379)) (node (lf 1957999) (lf 1044943978019749958) (lf 1957999) (lf 1957999))) (node (node (lf 13892706443) (lf 3449251) (lf 101166478721066) (lf 13892706443)) (node (lf 93091568025198314593337364) (lf 8855446040869469945872) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 103367511432038939215052822) (lf 8043744292016778559552) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 1117027414004498644) (lf 1098959680723648520) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 1946378259) (lf 117660831105052) (lf 127557442535506) (lf 1946378259)) (node (lf 35738222026797) (lf 1080981565829988380) (lf 35738222026797) (lf 35738222026797)) (node (lf 778327) (lf 134153237331976) (lf 778327) (lf 778327)) (node (lf 1056891) (lf 1098993765584617480) (lf 1056891) (lf 1056891))) (node (node (lf 3557105669) (lf 119859854393396) (lf 882806687940509752) (lf 3557105669)) (node (lf 12027664488512300269574) (lf 8265123222106065813544) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 15638257863) (lf 13154902084) (lf 15638257863) (lf 15638257863)) (node (lf 3326229) (lf 9002893890470824935436) (lf 3326229) (lf 3326229)))) (node (node (node (lf 1188959098322862084) (lf 3293523) (lf 8560235087493820203028) (lf 1188959098322862084)) (node (lf 129753983303820) (lf 8043537100045640073232) (lf 1062960569982320714) (lf 129753983303820)) (node (lf 8043744303020015894674) (lf 963872580610506804) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 16040714415) (lf 1062972121162809418) (lf 16040714415) (lf 16040714415))) (node (node (lf 1543675923) (lf 3506559) (lf 108863597101106) (lf 1543675923)) (node (lf 9076653869361651925142) (lf 94561490010140) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1549304248956297302) (lf 8265105231896812109908) (lf 1549304248956297302) (lf 1549304248956297302)) (node (lf 9150697582724241866934) (lf 1098971775351734280) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 51131384569869) (lf 878307491728326696) (lf 7453313365971596410930) (lf 51131384569869)) (node (lf 4094074925) (lf 9150359772062875484200) (lf 4094074925) (lf 4094074925)) (node (lf 942181) (lf 1004393986301149204) (lf 942181) (lf 942181)) (node (lf 2056383) (lf 6789149493632830849036) (lf 2056383) (lf 2056383))) (node (node (lf 127005338443943) (lf 927848738104918074) (lf 7748515319844572790844) (lf 127005338443943)) (node (lf 6107553867) (lf 1080958476085526572) (lf 6107553867) (lf 6107553867)) (node (lf 136905372803303) (lf 15570108511) (lf 136905372803303) (lf 136905372803303)) (node (lf 3162407) (lf 1062926485121859596) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 9518817189505810874372) (lf 3506487) (lf 108861583835156) (lf 9518817189505810874372)) (node (lf 3825541129) (lf 1116998271643877440) (lf 8707854098070271393852) (lf 3825541129)) (node (lf 7315628045) (lf 9150539918246993887276) (lf 7315628045) (lf 7315628045)) (node (lf 16040960235) (lf 1044936275599810616) (lf 16040960235) (lf 16040960235))) (node (node (lf 1155085) (lf 3514795) (lf 129753513033766) (lf 1155085)) (node (lf 11289668611578937106450) (lf 864770297587728400) (lf 9003074085033454960744) (lf 11289668611578937106450)) (node (lf 64327403610133) (lf 1008926169741606964) (lf 64327403610133) (lf 64327403610133)) (node (lf 7852679219) (lf 1099000919389798492) (lf 7852679219) (lf 7852679219))) (node (node (lf 10182981059645083369476) (lf 954870333050617872) (lf 111063291478076) (lf 10182981059645083369476)) (node (lf 16711622839) (lf 117653515960348) (lf 16711622839) (lf 16711622839)) (node (lf 9224371956382669815962) (lf 1564680) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 1153058410315284664) (lf 1044932977064558600) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 1826977) (lf 1008900885470511148) (lf 8560181060790966075442) (lf 1826977)) (node (lf 96718788228421268288241696) (lf 8264961092519480180776) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 1876069) (lf 1004406082137194534) (lf 1876069) (lf 1876069)) (node (lf 17249018049) (lf 6936777489418304241676) (lf 17249018049) (lf 17249018049)))) (node (node (node (lf 872488965) (lf 3547567) (lf 8560090972305744085012) (lf 872488965)) (node (lf 102816082665643) (lf 1080981571400237142) (lf 9002956971651933814852) (lf 102816082665643)) (node (lf 1843407) (lf 7822239238048180518958) (lf 1843407) (lf 1843407)) (node (lf 925805) (lf 1062972120760156228) (lf 925805) (lf 925805))) (node (node (lf 94567664820362) (lf 3457393) (lf 9002857875967457067046) (lf 94567664820362)) (node (lf 33538661834773) (lf 9150449830861283524624) (lf 33538661834773) (lf 33538661834773)) (node (lf 134705007206549) (lf 8855301948771138011194) (lf 134705007206549) (lf 134705007206549)) (node (lf 64329148440629) (lf 1044912086343319560) (lf 64329148440629) (lf 64329148440629))) (node (node (lf 12282159239) (lf 107214061027356) (lf 115462009143366) (lf 12282159239)) (node (lf 138001394393243) (lf 1116998268757737500) (lf 138001394393243) (lf 138001394393243)) (node (lf 761941) (lf 122609640030216) (lf 761941) (lf 761941)) (node (lf 8255348797) (lf 909835981346619400) (lf 8255348797) (lf 8255348797))) (node (node (lf 6509830161) (lf 1116988376039227438) (lf 8707854092572713254962) (lf 6509830161)) (node (lf 1630403) (lf 7822347321140702724136) (lf 1630403) (lf 1630403)) (node (lf 16443547845) (lf 882798991828877354) (lf 16443547845) (lf 16443547845)) (node (lf 3293449) (lf 7748479264659274694668) (lf 3293449) (lf 3293449)))) (node (node (node (lf 4764803079) (lf 3391821) (lf 8707745989688981749780) (lf 4764803079)) (node (lf 3020251149) (lf 954842291477118992) (lf 9002956972751445442630) (lf 3020251149)) (node (lf 102157552558725185994768402) (lf 9150539919346505515054) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 7584210991) (lf 1098987173548294214) (lf 7584210991) (lf 7584210991))) (node (node (lf 7600842263877932630150) (lf 3187075) (lf 111062083518506) (lf 7600842263877932630150)) (node (lf 93696104730989123407855654) (lf 92362466721820) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1108007568553951430) (lf 8855419045659984740416) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 8121147479) (lf 882796790993436680) (lf 8121147479) (lf 8121147479))) (node (node (lf 3959644171) (lf 123151745310748) (lf 15570108504) (lf 3959644171)) (node (lf 33539064504349) (lf 1117024657037197340) (lf 33539064504349) (lf 33539064504349)) (node (lf 1827031) (lf 9396019212) (lf 1827031) (lf 1827031)) (node (lf 974959) (lf 134148203937800) (lf 974959) (lf 974959))) (node (node (lf 1315106069726691332) (lf 131954482479156) (lf 7453376419664914595896) (lf 1315106069726691332)) (node (lf 14430101703) (lf 9150593959243499175976) (lf 14430101703) (lf 14430101703)) (node (lf 16577781959) (lf 13288333382) (lf 16577781959) (lf 16577781959)) (node (lf 3490077) (lf 8560181039900245147660) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1188972292932182020) (lf 3424599) (lf 1098959680724205588) (lf 1188972292932182020)) (node (lf 11142328850567594852366) (lf 6420241635954756255760) (lf 9003074068540780544074) (lf 11142328850567594852366)) (node (lf 1744981) (lf 927847081589604404) (lf 1744981) (lf 1744981)) (node (lf 13577380161132323242088) (lf 990907379560972370) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 82814444134824463330082835) (lf 89619861569552) (lf 120958225186866) (lf 82814444134824463330082835)) (node (lf 35737953558581) (lf 927836086473162780) (lf 35737953558581) (lf 35737953558581)) (node (lf 104576584825608357357961290) (lf 8855446078252865290324) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 66528306077753) (lf 13153894408) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 85837127663781805736280076) (lf 981877088682983464) (lf 9002839868166017318962) (lf 85837127663781805736280076)) (node (lf 105565801365676) (lf 7822203205952626606120) (lf 105565801365676) (lf 105565801365676)) (node (lf 13060808272824844976194) (lf 801722103908155412) (lf 13060808272824844976194) (lf 13060808272824844976194)) (node (lf 1958111) (lf 7305676342096147333132) (lf 1958111) (lf 1958111))) (node (node (lf 100617059360903) (lf 1008908582051905594) (lf 8707746011679214305340) (lf 100617059360903)) (node (lf 129207314800843) (lf 8855256905078282829868) (lf 129207314800843) (lf 129207314800843)) (node (lf 15638257833) (lf 15839518828) (lf 15638257833) (lf 15638257833)) (node (lf 3260715) (lf 9003001976861882023948) (lf 3260715) (lf 3260715))))) (node (node (node (node (lf 1335429) (lf 3391803) (lf 120956211920916) (lf 1335429)) (node (lf 128105521160359) (lf 1008919577168183374) (lf 7453376426261984362564) (lf 128105521160359)) (node (lf 1695823) (lf 8265123224305089069100) (lf 1695823) (lf 1695823)) (node (lf 16040943819) (lf 1004411581708681284) (lf 16040943819) (lf 16040943819))) (node (node (lf 15944059559941) (lf 3260771) (lf 8707664934791293583398) (lf 15944059559941)) (node (lf 133603213631667) (lf 981863889644191760) (lf 133603213631667) (lf 133603213631667)) (node (lf 64327135043605) (lf 1117024657037197364) (lf 64327135043605) (lf 64327135043605)) (node (lf 16846332147) (lf 666609712007053320) (lf 16846332147) (lf 16846332147))) (node (node (lf 14295408773) (lf 981891930814890000) (lf 127555966140476) (lf 14295408773)) (node (lf 16711622825) (lf 136347495333916) (lf 16711622825) (lf 16711622825)) (node (lf 53332555816989) (lf 105015708942344) (lf 53332555816989) (lf 53332555816989)) (node (lf 2056315) (lf 1098979471933243400) (lf 2056315) (lf 2056315))) (node (node (lf 1826971) (lf 1080971124496269356) (lf 909824987169898546) (lf 1826971)) (node (lf 141300197728441) (lf 7822257249148155150376) (lf 141300197728441) (lf 141300197728441)) (node (lf 860261) (lf 1004413778718703654) (lf 860261) (lf 860261)) (node (lf 1157561459784024256) (lf 8117369110137863028748) (lf 1157561459784024256) (lf 1157561459784024256)))) (node (node (node (lf 1409392645) (lf 3293509) (lf 8560117993903508357140) (lf 1409392645)) (node (lf 129205167038635) (lf 1080983768276009050) (lf 1098986069003272260) (lf 129205167038635)) (node (lf 15101190289) (lf 7822257252446690033710) (lf 15101190289) (lf 15101190289)) (node (lf 132507057873069) (lf 945864786217418822) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 3154255887) (lf 3424627) (lf 8707773021182350671910) (lf 3154255887)) (node (lf 64324987412501) (lf 7896161305839299887120) (lf 64324987412501) (lf 64324987412501)) (node (lf 1098999269653364884) (lf 8855392020763685584954) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 66528305913909) (lf 801722100888010760) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 12416458901) (lf 107214597963804) (lf 129755660517446) (lf 12416458901)) (node (lf 138001260044443) (lf 1080977167783411740) (lf 138001260044443) (lf 138001260044443)) (node (lf 123709890978005) (lf 120959097602056) (lf 123709890978005) (lf 123709890978005)) (node (lf 7852499005) (lf 945866977925742600) (lf 7852499005) (lf 7852499005))) (node (node (lf 1843361) (lf 107214866432052) (lf 846777890921480248) (lf 1843361)) (node (lf 11953940565910645915652) (lf 7896161319033439420456) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 7047274567) (lf 1062954526829281322) (lf 7047274567) (lf 7047274567)) (node (lf 3457297) (lf 9002857861673805905932) (lf 3457297) (lf 3457297)))) (node (node (node (lf 11208351879) (lf 3408207) (lf 891794095985967124) (lf 11208351879)) (node (lf 7315365933) (lf 6420223621556246741008) (lf 8707854103567829532742) (lf 7315365933)) (node (lf 120410953392339) (lf 9150593962542034059310) (lf 120410953392339) (lf 120410953392339)) (node (lf 16175194347) (lf 111057050468426) (lf 16175194347) (lf 16175194347))) (node (node (lf 1224988445433233416) (lf 3416479) (lf 129753781469226) (lf 1224988445433233416)) (node (lf 101717107957911) (lf 927833887449874460) (lf 101717107957911) (lf 101717107957911)) (node (lf 9076798001593970114710) (lf 8265096221399022469198) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16712130791) (lf 1062940778772611080) (lf 16712130791) (lf 16712130791))) (node (node (lf 12550627467) (lf 136350381572124) (lf 129757136912476) (lf 12550627467)) (node (lf 4094124061) (lf 6862963506918730334248) (lf 4094124061) (lf 4094124061)) (node (lf 12986944728738600517664) (lf 1004411577950584844) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 2105595) (lf 1062977062656868360) (lf 2105595) (lf 2105595))) (node (node (lf 30239724216359) (lf 963877534855512118) (lf 9002956965054864048184) (lf 30239724216359)) (node (lf 15503777927) (lf 7822203208151649861676) (lf 15503777927) (lf 15503777927)) (node (lf 1908841) (lf 14966931530) (lf 1908841) (lf 1908841)) (node (lf 3473695) (lf 909804096448970764) (lf 3473695) (lf 3473695)))) (node (node (node (lf 2885902347) (lf 3342681) (lf 9003074038853966594068) (lf 2885902347)) (node (lf 131403384971407) (lf 7822194185559232315408) (lf 9003002015344788996178) (lf 131403384971407)) (node (lf 48933972369429) (lf 1008911876090232884) (lf 48933972369429) (lf 48933972369429)) (node (lf 1657395039200706664) (lf 1044950569250971730) (lf 1657395039200706664) (lf 1657395039200706664))) (node (node (lf 14161191059) (lf 878296495001272336) (lf 103366441533496) (lf 14161191059)) (node (lf 66524816023607) (lf 1008900880973791260) (lf 66524816023607) (lf 66524816023607)) (node (lf 138003542139091) (lf 9150566962934502342742) (lf 138003542139091) (lf 138003542139091)) (node (lf 113643749955258445950943288) (lf 720904) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 270359) (lf 1080971124227833896) (lf 8117414167024857743410) (lf 270359)) (node (lf 12886450348) (lf 837761893560385576) (lf 12886450348) (lf 12886450348)) (node (lf 1876163) (lf 909808494965243924) (lf 1876163) (lf 1876163)) (node (lf 1056889) (lf 101164465455116) (lf 1056889) (lf 1056889))) (node (node (lf 6715398561535624495238) (lf 1116999922454822970) (lf 7748542341442337062972) (lf 6715398561535624495238)) (node (lf 1053955576127045770) (lf 8855274919476792344620) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 136904835899561) (lf 891817741525762098) (lf 136904835899561) (lf 136904835899561)) (node (lf 3408175) (lf 7231871355800711905300) (lf 3408175) (lf 3408175))))) (node (node (node (node (lf 1597575) (lf 3522875) (lf 6789203541226405904404) (lf 1597575)) (node (lf 127555698237606) (lf 963886881576763476) (lf 9002902928456405270596) (lf 127555698237606)) (node (lf 12322920488879339945998) (lf 9150666019036560490540) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 15772246187) (lf 945863680263340100) (lf 15772246187) (lf 15772246187))) (node (node (lf 3020038157) (lf 3211625) (lf 7453313359374526644262) (lf 3020038157)) (node (lf 1089973376620322978) (lf 7084369458605781860368) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 121510330785989) (lf 8855364996966898057270) (lf 121510330785989) (lf 121510330785989)) (node (lf 16577880243) (lf 828739301008310280) (lf 16577880243) (lf 16577880243))) (node (node (lf 5838659603) (lf 1080971122617221136) (lf 111063828348996) (lf 5838659603)) (node (lf 94905178124558541550665770) (lf 1080966172666970140) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 6241869853) (lf 122608700391432) (lf 6241869853) (lf 6241869853)) (node (lf 8255135803) (lf 1044938474622779400) (lf 8255135803) (lf 8255135803))) (node (node (lf 1564815) (lf 837765199141748782) (lf 945853784188928050) (lf 1564815)) (node (lf 1153027620231151776) (lf 8855274917277769089064) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 7852564549) (lf 1004423674323501094) (lf 7852564549) (lf 7852564549)) (node (lf 3219847) (lf 7453313345080875483148) (lf 3219847) (lf 3219847)))) (node (node (node (lf 4630683653) (lf 3227975) (lf 8117414150532183326740) (lf 4630683653)) (node (lf 129205167022219) (lf 1117015865977405536) (lf 8707908145663846449220) (lf 129205167022219)) (node (lf 1974417) (lf 8265006131814288850990) (lf 1974417) (lf 1974417)) (node (lf 1080994218402152620) (lf 108858027212870) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 9731956871) (lf 3342709) (lf 8707854085975643488294) (lf 9731956871)) (node (lf 64325255864341) (lf 8043744265628499492880) (lf 64325255864341) (lf 64325255864341)) (node (lf 48934106587207) (lf 7896161332227578953792) (lf 48934106587207) (lf 48934106587207)) (node (lf 136905641205973) (lf 81369766199304) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 12349259924) (lf 107215269134364) (lf 127556905664586) (lf 12349259924)) (node (lf 9224227824150619963546) (lf 1080980466318344220) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 14832845012) (lf 127556167467016) (lf 14832845012) (lf 14832845012)) (node (lf 14020102023849557327932) (lf 1062960569982205960) (lf 14020102023849557327932) (lf 14020102023849557327932))) (node (node (lf 1368227) (lf 116559171977268) (lf 9002857885863061717048) (lf 1368227)) (node (lf 1026937276495052932) (lf 9150539916047970631720) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 7986798631) (lf 12819300408) (lf 7986798631) (lf 7986798631)) (node (lf 3178773) (lf 882782498684698636) (lf 3178773) (lf 3178773)))) (node (node (node (lf 13356032135) (lf 3162451) (lf 8117477200926966628372) (lf 13356032135)) (node (lf 130303739125901) (lf 7084306408210998558736) (lf 9003074066341757288518) (lf 130303739125901)) (node (lf 120410819158163) (lf 963870381587218484) (lf 120410819158163) (lf 120410819158163)) (node (lf 16040943823) (lf 1044946171204460618) (lf 16040943823) (lf 16040943823))) (node (node (lf 9731956877) (lf 3359103) (lf 8707709972986590625834) (lf 9731956877)) (node (lf 100617327796375) (lf 1008898681950502940) (lf 100617327796375) (lf 100617327796375)) (node (lf 66526963769429) (lf 8265123242996786741326) (lf 66526963769429) (lf 66526963769429)) (node (lf 16577880247) (lf 882798990016725000) (lf 16577880247) (lf 16577880247))) (node (node (lf 33537051025421) (lf 92369915904040) (lf 134156257230956) (lf 33537051025421)) (node (lf 35738221912093) (lf 7895981175048344272936) (lf 35738221912093) (lf 35738221912093)) (node (lf 17248821469) (lf 990868890211549196) (lf 17248821469) (lf 17248821469)) (node (lf 2105535) (lf 7305577262904345001996) (lf 2105535) (lf 2105535))) (node (node (lf 10847144907794660253702) (lf 1116999922186387510) (lf 8707908139066776682552) (lf 10847144907794660253702)) (node (lf 1908935) (lf 864785690750517292) (lf 1908935) (lf 1908935)) (node (lf 13282160193960349040680) (lf 778328) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3195173) (lf 945832893468000268) (lf 3195173) (lf 3195173)))) (node (node (node (lf 11476770955) (lf 3490139) (lf 101166210285606) (lf 11476770955)) (node (lf 1071961176664260750) (lf 6862972500923845558288) (lf 1062970465587003480) (lf 1071961176664260750)) (node (lf 64327135158341) (lf 1080977167783411764) (lf 64327135158341) (lf 64327135158341)) (node (lf 141303419347177) (lf 120952655151192) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 14161240211) (lf 878301992559493136) (lf 115461069619256) (lf 14161240211)) (node (lf 66524279119913) (lf 864786790262095900) (lf 66524279119913) (lf 66524279119913)) (node (lf 138003542139035) (lf 9150666044325327929434) (lf 138003542139035) (lf 138003542139035)) (node (lf 136905775554745) (lf 16375513096) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 778267) (lf 783720904101576748) (lf 7748515314347014651954) (lf 778267)) (node (lf 516143) (lf 963862685005807656) (lf 516143) (lf 516143)) (node (lf 1892547) (lf 990873288258060308) (lf 1892547) (lf 1892547)) (node (lf 8658034801) (lf 111060070252556) (lf 8658034801) (lf 8658034801))) (node (node (lf 8486322024707295297670) (lf 981890282822516800) (lf 8707773033276978577468) (lf 8486322024707295297670)) (node (lf 7315480645) (lf 8265006130714777223212) (lf 7315480645) (lf 7315480645)) (node (lf 16175145129) (lf 1044940128856637490) (lf 16175145129) (lf 16175145129)) (node (lf 3227955) (lf 9002758786880050085908) (lf 3227955) (lf 3227955)))))) (node (node (node (node (node (lf 155653) (lf 3408183) (lf 101165002326036) (lf 155653)) (node (lf 31338833174537) (lf 1080969474624847936) (lf 1044938474623008828) (lf 31338833174537)) (node (lf 7315628101) (lf 7896161321232462676012) (lf 7315628101) (lf 7315628101)) (node (lf 7315742795) (lf 909828286174543928) (lf 7315742795) (lf 7315742795))) (node (node (lf 13624369291) (lf 3440993) (lf 11140792358) (lf 13624369291)) (node (lf 30240126951443) (lf 9150368766067990708240) (lf 8707908158857985982556) (lf 30240126951443)) (node (lf 51133264076821) (lf 981902372551442484) (lf 51133264076821) (lf 51133264076821)) (node (lf 1990771) (lf 134153237332056) (lf 1990771) (lf 1990771))) (node (node (lf 46732801187861) (lf 927831143100301328) (lf 134152767569976) (lf 46732801187861)) (node (lf 136902151184567) (lf 102258474123292) (lf 136902151184567) (lf 136902151184567)) (node (lf 8191345281055680184474) (lf 122606686879752) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 141303956185273) (lf 945853783786012680) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 1319063) (lf 927836092177694764) (lf 7748524321546269409330) (lf 1319063)) (node (lf 1581121) (lf 7084369471799921393704) (lf 1581121) (lf 1581121)) (node (lf 1990851) (lf 12819152934) (lf 1990851) (lf 1990851)) (node (lf 8657838145) (lf 129751768203276) (lf 8657838145) (lf 8657838145)))) (node (node (node (lf 1597587) (lf 3473729) (lf 7748434233061047418900) (lf 1597587)) (node (lf 58827026571307) (lf 1117009268907638868) (lf 945863679793578052) (lf 58827026571307)) (node (lf 16040714439) (lf 1008901980485484590) (lf 16040714439) (lf 16040714439)) (node (lf 893035) (lf 1044942878508122180) (lf 893035) (lf 893035))) (node (node (lf 774698310208405636) (lf 3375473) (lf 8117414160427787976742) (lf 774698310208405636)) (node (lf 31339638579221) (lf 7600923328666862616592) (lf 31339638579221) (lf 31339638579221)) (node (lf 134704470319253) (lf 9150666024534118629430) (lf 134704470319253) (lf 134704470319253)) (node (lf 2007157) (lf 945832893064773640) (lf 2007157) (lf 2007157))) (node (node (lf 1761431) (lf 94568939094044) (lf 129755526299716) (lf 1761431)) (node (lf 138001394393267) (lf 981890277923356700) (lf 138001394393267) (lf 138001394393267)) (node (lf 794717) (lf 122609103093768) (lf 794717) (lf 794717)) (node (lf 16846119099) (lf 990899676335603720) (lf 16846119099) (lf 16846119099))) (node (node (lf 4362346525) (lf 963877534318641198) (lf 1044932977064869938) (lf 4362346525)) (node (lf 614467) (lf 8265006128515753967656) (lf 614467) (lf 614467)) (node (lf 15638241477) (lf 11409285162) (lf 15638241477) (lf 15638241477)) (node (lf 3457287) (lf 9002839847275296391180) (lf 3457287) (lf 3457287)))) (node (node (node (lf 107762072780933) (lf 3244363) (lf 7748515297854340235284) (lf 107762072780933)) (node (lf 8633913991695749628042) (lf 79168327090192) (lf 9002920943954426413126) (lf 8633913991695749628042)) (node (lf 63228026216531) (lf 7896161322331974303790) (lf 63228026216531) (lf 63228026216531)) (node (lf 7584211051) (lf 1044943972181205062) (lf 7584211051) (lf 7584211051))) (node (node (lf 11745222791) (lf 3473785) (lf 103365502009386) (lf 11745222791)) (node (lf 1499191) (lf 9150593946049359642640) (lf 1499191) (lf 1499191)) (node (lf 135804116164807) (lf 8265105220901695832128) (lf 135804116164807) (lf 135804116164807)) (node (lf 134706416615636) (lf 11140382728) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 3959660571) (lf 119857706909724) (lf 129756465823826) (lf 3959660571)) (node (lf 35738222026781) (lf 1008926169741606940) (lf 35738222026781) (lf 35738222026781)) (node (lf 778319) (lf 134155384815624) (lf 778319) (lf 778319)) (node (lf 1056879) (lf 120952453791752) (lf 1056879) (lf 1056879))) (node (node (lf 6778429481) (lf 123156241842228) (lf 8117450199120411656248) (lf 6778429481)) (node (lf 12027736546106338197510) (lf 8855419032465845207080) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 15638257831) (lf 13154115652) (lf 15638257831) (lf 15638257831)) (node (lf 3375389) (lf 7453376395475658784780) (lf 3375389) (lf 3375389)))) (node (node (node (lf 9740061023700435124228) (lf 3342675) (lf 9002956945263654748180) (lf 9740061023700435124228)) (node (lf 1062952877763674252) (lf 8264898028930557345808) (lf 1098989367538155594) (lf 1062952877763674252)) (node (lf 8929188018558074372242) (lf 1008908577555300404) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 8855513644349823500462) (lf 1099000918181838922) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 3422724115) (lf 3539327) (lf 111062620389426) (lf 3422724115)) (node (lf 9076653869361651826838) (lf 819749693805658140) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1549304248956297300) (lf 8855401042256591503444) (lf 1549304248956297300) (lf 1549304248956297300)) (node (lf 2039929) (lf 11945787400) (lf 2039929) (lf 2039929))) (node (node (lf 85835946946058649289785356) (lf 954870334661230632) (lf 7748461271151486107698) (lf 85835946946058649289785356)) (node (lf 4094074909) (lf 783718697629237288) (lf 4094074909) (lf 4094074909)) (node (lf 942183) (lf 765693306889125908) (lf 942183) (lf 942183)) (node (lf 2023663) (lf 8560036924712169029644) (lf 2023663) (lf 2023663))) (node (node (lf 100616656707719) (lf 954870335869190202) (lf 882808886963765308) (lf 100616656707719)) (node (lf 7181295691) (lf 1116987273641361452) (lf 7181295691) (lf 7181295691)) (node (lf 16175145191) (lf 15571083368) (lf 16175145191) (lf 16175145191)) (node (lf 3309863) (lf 1098955282677694476) (lf 3309863) (lf 3309863))))) (node (node (node (node (lf 1106053) (lf 3522871) (lf 111060607123476) (lf 1106053)) (node (lf 7046897705) (lf 1116999922857476160) (lf 9003002003250161090620) (lf 7046897705)) (node (lf 1495254456089526340) (lf 8265105209906579554348) (lf 1495254456089526340) (lf 1495254456089526340)) (node (lf 16846266603) (lf 990896933999181884) (lf 16846266603) (lf 16846266603))) (node (node (lf 15944059559947) (lf 3539297) (lf 134151559610406) (lf 15944059559947)) (node (lf 11289920813158069854226) (lf 927820693310439440) (lf 11289920813158069854226) (lf 11289920813158069854226)) (node (lf 64327672045637) (lf 1080983764853276724) (lf 64327672045637) (lf 64327672045637)) (node (lf 7718199347) (lf 1062977062656868447) (lf 7718199347) (lf 7718199347))) (node (node (lf 83418980840616371454885892) (lf 963859940119330832) (lf 115461338054716) (lf 83418980840616371454885892)) (node (lf 12953526441) (lf 119852807651356) (lf 12953526441) (lf 12953526441)) (node (lf 1810525) (lf 778248) (lf 1810525) (lf 1810525)) (node (lf 1121531563521933496) (lf 1062947375842476040) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 1269911) (lf 1008900880973979692) (lf 8707755013380910923826) (lf 1269911)) (node (lf 11806492703664705601568) (lf 8855256902879259574312) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 7315726437) (lf 1004410480183771174) (lf 7315726437) (lf 7315726437)) (node (lf 17248952545) (lf 7305712370893166362636) (lf 17248952545) (lf 17248952545)))) (node (node (node (lf 1409359877) (lf 3178821) (lf 9002812830075578630164) (lf 1409359877)) (node (lf 96218878664843) (lf 1117010368419266646) (lf 990899676335767620) (lf 96218878664843)) (node (lf 1974479) (lf 8264961095818015064110) (lf 1974479) (lf 1974479)) (node (lf 7584194605) (lf 1099000917779185732) (lf 7584194605) (lf 7584194605))) (node (node (lf 94567463469188) (lf 3482023) (lf 7748515307749944885286) (lf 94567463469188)) (node (lf 64325524299827) (lf 7896134284241535614992) (lf 64325524299827) (lf 64325524299827)) (node (lf 134704470204565) (lf 9150449853951027707962) (lf 134704470204565) (lf 134704470204565)) (node (lf 8121131109) (lf 1062926485121237000) (lf 8121131109) (lf 8121131109))) (node (node (lf 14429642887) (lf 10939170844) (lf 13288276038) (lf 14429642887)) (node (lf 102816351084699) (lf 954876376337989660) (lf 102816351084699) (lf 102816351084699)) (node (lf 6241820701) (lf 12818513928) (lf 6241820701) (lf 6241820701)) (node (lf 8658002029) (lf 1044943972181000200) (lf 8658002029) (lf 8658002029))) (node (node (lf 6510092321) (lf 1116999921649516590) (lf 9003001997752602951730) (lf 6510092321)) (node (lf 1663171) (lf 8265069178910537269288) (lf 1663171) (lf 1663171)) (node (lf 1099008067021611204) (lf 891806191083634730) (lf 1099008067021611204) (lf 1099008067021611204)) (node (lf 3326217) (lf 846753701665669132) (lf 3326217) (lf 3326217)))) (node (node (node (lf 2617368583) (lf 3457357) (lf 9002893894868871446548) (lf 2617368583)) (node (lf 7315234859) (lf 1008885487810871312) (lf 990900775847395398) (lf 7315234859)) (node (lf 102158438002440724053245970) (lf 8855401021365870575662) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 7449960527) (lf 1099000917913403462) (lf 7449960527) (lf 7449960527))) (node (node (lf 1187857) (lf 3219847) (lf 11409227818) (lf 1187857)) (node (lf 93696104730989123407855638) (lf 819747494782369820) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 999917328870719638) (lf 9150566950839874437184) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 8121147447) (lf 909818389160312840) (lf 8121147447) (lf 8121147447))) (node (node (lf 6107389979) (lf 123158389325852) (lf 15838576728) (lf 6107389979)) (node (lf 4094124085) (lf 6420241649148895789096) (lf 4094124085) (lf 4094124085)) (node (lf 1827023) (lf 14966423564) (lf 1827023) (lf 1827023)) (node (lf 909407) (lf 1044956066809085960) (lf 909407) (lf 909407))) (node (node (lf 1315106070263562244) (lf 878304194132918326) (lf 7748542339243313807416) (lf 1315106070263562244)) (node (lf 13893165191) (lf 9150666016837537234984) (lf 13893165191) (lf 13893165191)) (node (lf 16577781927) (lf 14966898758) (lf 16577781927) (lf 16577781927)) (node (lf 3522845) (lf 8707754992490189996044) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1138699) (lf 3178841) (lf 8707854076080038838292) (lf 1138699)) (node (lf 11142328850567594819598) (lf 774698304234946576) (lf 990907372917162066) (lf 11142328850567594819598)) (node (lf 51133264076883) (lf 954868679756480564) (lf 51133264076883) (lf 51133264076883)) (node (lf 1657386792662171752) (lf 990907373118521426) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 10134659219) (lf 107212047613968) (lf 127555295051826) (lf 10134659219)) (node (lf 31339772813353) (lf 954857684640038940) (lf 31339772813353) (lf 31339772813353)) (node (lf 104576584825608357357961242) (lf 9150666041026793046100) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 66528305946681) (lf 13288128520) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 85837127663780156267462668) (lf 1008898686447255592) (lf 7231970451485188653106) (lf 85837127663780156267462668)) (node (lf 12886450362) (lf 8264925063722461151272) (lf 12886450362) (lf 12886450362)) (node (lf 1892581) (lf 882786897200971796) (lf 1892581) (lf 1892581)) (node (lf 1958079) (lf 7748398199865981878284) (lf 1958079) (lf 1958079))) (node (node (lf 127005875364007) (lf 1008913531397734458) (lf 9002893916859104002108) (lf 127005875364007)) (node (lf 120410416439435) (lf 9150404810258172526636) (lf 120410416439435) (lf 120410416439435)) (node (lf 136905372803301) (lf 16376127604) (lf 136905372803301) (lf 136905372803301)) (node (lf 3309867) (lf 8707908114877520871436) (lf 3309867) (lf 3309867))))) (node (node (node (node (lf 1597573) (lf 3440955) (lf 127553281785876) (lf 1597573)) (node (lf 12349415590) (lf 1008919579315667022) (lf 7748524331441874059332) (lf 12349415590)) (node (lf 61028197556295) (lf 8855419034664868462636) (lf 61028197556295) (lf 61028197556295)) (node (lf 16040943787) (lf 909834883244310596) (lf 16040943787) (lf 16040943787))) (node (node (lf 1140957189) (lf 3309923) (lf 9002812839971183280166) (lf 1140957189)) (node (lf 133602945163411) (lf 1008885487811067920) (lf 133602945163411) (lf 133602945163411)) (node (lf 102762974726248130400632852) (lf 7084387493895012302902) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16443662547) (lf 747674506507681800) (lf 16443662547) (lf 16443662547))) (node (node (lf 116558232961156) (lf 1008895936393117712) (lf 129754989428796) (lf 116558232961156)) (node (lf 1116998273120780456) (lf 864793387331960860) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 6241869909) (lf 105015977410568) (lf 6241869909) (lf 6241869909)) (node (lf 1007723) (lf 882808885621522440) (lf 1007723) (lf 1007723))) (node (node (lf 1237135) (lf 1116987276527599660) (lf 8117477217419641045042) (lf 1237135)) (node (lf 869299194305118368) (lf 7896044225443127574568) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 7852630117) (lf 1004418176765280294) (lf 7852630117) (lf 7852630117)) (node (lf 3162371) (lf 9002812825677532119052) (lf 3162371) (lf 3162371)))) (node (node (node (lf 106501) (lf 3342661) (lf 7231970434992514236436) (lf 106501)) (node (lf 129204227498123) (lf 1117012567442522202) (lf 8560280149878373056580) (lf 129204227498123)) (node (lf 16174932113) (lf 8264979110216524578862) (lf 16174932113) (lf 16174932113)) (node (lf 132507057823917) (lf 945864779774967878) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 5301739535) (lf 3539315) (lf 9002956955159259398182) (lf 5301739535)) (node (lf 4094107701) (lf 8265096187314162008080) (lf 4094107701) (lf 4094107701)) (node (lf 1098995421161226388) (lf 8043708263219759530048) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 7852433461) (lf 846758097832804360) (lf 7852433461) (lf 7852433461))) (node (node (lf 101165808402580) (lf 102265520603164) (lf 134153707094086) (lf 101165808402580)) (node (lf 7010609527555859234970) (lf 963886874261880860) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 123160135155924) (lf 120952655151112) (lf 123160135155924) (lf 123160135155924)) (node (lf 7315628093) (lf 111056580591624) (lf 7315628093) (lf 7315628093))) (node (node (lf 12953329809) (lf 105564055535668) (lf 8117414170323392626744) (lf 12953329809)) (node (lf 15369674949) (lf 8043735271623384268840) (lf 15369674949) (lf 15369674949)) (node (lf 7047274535) (lf 1098983323848310826) (lf 7047274535) (lf 7047274535)) (node (lf 3490065) (lf 7305793435686459179020) (lf 3490065) (lf 3490065)))) (node (node (node (lf 13355835527) (lf 3457359) (lf 8560181044298291658772) (lf 13355835527)) (node (lf 7315234829) (lf 756683905725431824) (lf 9003002008747719229510) (lf 7315234829)) (node (lf 133605092925651) (lf 9150666020136072118318) (lf 133605092925651) (lf 133605092925651)) (node (lf 16175194343) (lf 122609103208522) (lf 16175194343) (lf 16175194343))) (node (node (lf 1224996691971784716) (lf 3441021) (lf 801734198066298922) (lf 1224996691971784716)) (node (lf 135802102669491) (lf 954855485616750620) (lf 135802102669491) (lf 135802102669491)) (node (lf 53332287348821) (lf 8043744299713359953998) (lf 53332287348821) (lf 53332287348821)) (node (lf 16712130775) (lf 1098969576328445960) (lf 16712130775) (lf 16712130775))) (node (node (lf 14698111115) (lf 136352529055772) (lf 134155183489116) (lf 14698111115)) (node (lf 35738221977645) (lf 7084324435803647606824) (lf 35738221977645) (lf 35738221977645)) (node (lf 106390194929471084095537184) (lf 1004418175020449804) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 2105591) (lf 1099005860212703240) (lf 2105591) (lf 2105591))) (node (node (lf 30239724199943) (lf 981884785264377910) (lf 1098979471933505592) (lf 30239724199943)) (node (lf 8486466157489704943750) (lf 8264925065921484406828) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 66528037642343) (lf 14094426194) (lf 66528037642343) (lf 66528037642343)) (node (lf 3490079) (lf 8117477196528920117260) (lf 3490079) (lf 3490079)))) (node (node (node (lf 5033517067) (lf 3359067) (lf 6936741474914936373286) (lf 5033517067)) (node (lf 131403384938639) (lf 8264916043329066860560) (lf 8707908153360427843666) (lf 131403384938639)) (node (lf 51132995625029) (lf 1080969471201902644) (lf 51132995625029) (lf 51132995625029)) (node (lf 132507192107241) (lf 1062964968028889170) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 12013723795) (lf 89619861766160) (lf 107764488110136) (lf 12013723795)) (node (lf 66524279136297) (lf 1080958476085461020) (lf 66524279136297) (lf 66524279136297)) (node (lf 121510733439131) (lf 9150593984532266614870) (lf 121510733439131) (lf 121510733439131)) (node (lf 113643749955258445950812216) (lf 14764703752) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 270351) (lf 1116985077504344104) (lf 8560136024794692288562) (lf 270351)) (node (lf 532543) (lf 864783491727261736) (lf 532543) (lf 532543)) (node (lf 1876131) (lf 1004413777510744084) (lf 1876131) (lf 1876131)) (node (lf 1056881) (lf 103363488743436) (lf 1056881) (lf 1056881))) (node (node (lf 8486322024707362447522) (lf 927847087293972544) (lf 909830484728037436) (lf 8486322024707362447522)) (node (lf 1053962173196812426) (lf 9150422824656682041388) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 15638241449) (lf 1004411580500721714) (lf 15638241449) (lf 15638241449)) (node (lf 3457327) (lf 7748380189865518874644) (lf 3457327) (lf 3457327))))) (node (node (node (node (lf 1204363) (lf 3350935) (lf 6936777493816350752788) (lf 1204363)) (node (lf 127555698237606) (lf 981901280086278228) (lf 7748542345840383574084) (lf 127555698237606)) (node (lf 12322920488879339913230) (lf 837765192095268910) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 9224444023324234301610) (lf 107758515585092) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 1946263557) (lf 3260777) (lf 8117396146029278461990) (lf 1946263557)) (node (lf 1089971177395601554) (lf 7822239221555506102288) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 134705007206611) (lf 8265096208204882935862) (lf 134705007206611) (lf 134705007206611)) (node (lf 16846315731) (lf 846753699786227720) (lf 16846315731) (lf 16846315731))) (node (node (lf 5838921751) (lf 1116982327450206224) (lf 115461874925636) (lf 5838921751)) (node (lf 94905178124558541550665754) (lf 1116994970222805020) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 6241869853) (lf 108864469516296) (lf 6241869853) (lf 6241869853)) (node (lf 16846315739) (lf 1062952873400696840) (lf 16846315739) (lf 16846315739))) (node (node (lf 1826959) (lf 864786796906020910) (lf 8117513246216660074546) (lf 1826959)) (node (lf 1153027620231119008) (lf 9150422822457658785832) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 958565) (lf 1044926379995160614) (lf 958565) (lf 958565)) (node (lf 3260675) (lf 7748461250260765179916) (lf 3260675) (lf 3260675)))) (node (node (node (lf 565253) (lf 3260743) (lf 8560136008302017871892) (lf 565253)) (node (lf 6862972516324592599178) (lf 1117024662070427760) (lf 9003056050843736145988) (lf 6862972516324592599178)) (node (lf 16175079569) (lf 8855301942174068244526) (lf 16175079569) (lf 16175079569)) (node (lf 131957302050988) (lf 122608834773062) (lf 131957302050988) (lf 131957302050988))) (node (node (lf 11745239183) (lf 3252619) (lf 9003001991155533185062) (lf 11745239183)) (node (lf 4094074901) (lf 8265105194513416765456) (lf 4094074901) (lf 4094074901)) (node (lf 65426915254355) (lf 8265096213702441074752) (lf 65426915254355) (lf 65426915254355)) (node (lf 1117027414004498644) (lf 990873288056143880) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 12349341846) (lf 113260637044764) (lf 129755928952906) (lf 12349341846)) (node (lf 9224227823600260169882) (lf 1117009263874179100) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 15034196180) (lf 127550328922120) (lf 15034196180) (lf 15034196180)) (node (lf 14020102023849020457020) (lf 1098989367538040840) (lf 14020102023849020457020) (lf 14020102023849020457020))) (node (node (lf 1400995) (lf 116561319460916) (lf 7305793459875714990136) (lf 1400995)) (node (lf 1630279) (lf 8265105207707556298792) (lf 1630279) (lf 1630279)) (node (lf 6912794663) (lf 12819333180) (lf 6912794663) (lf 6912794663)) (node (lf 3195157) (lf 8117450174931155845132) (lf 3195157) (lf 3195157)))) (node (node (node (lf 891803995751956615) (lf 3195219) (lf 8707773011286746021908) (lf 891803995751956615)) (node (lf 130304812884109) (lf 7600815242275805528080) (lf 8707809069770579001418) (lf 130304812884109)) (node (lf 120410953375891) (lf 1008906378532012084) (lf 120410953375891) (lf 120410953375891)) (node (lf 16040943791) (lf 1062960569982206015) (lf 16040943791) (lf 16040943791))) (node (node (lf 10805715085) (lf 3383707) (lf 101167015591986) (lf 10805715085)) (node (lf 135801968418983) (lf 1080956277062172700) (lf 135801968418983) (lf 135801968418983)) (node (lf 12691900407449987498068) (lf 9150566958536455831630) (lf 12691900407449987498068) (lf 12691900407449987498068)) (node (lf 16577781975) (lf 909820588183601160) (lf 16577781975) (lf 16577781975))) (node (node (lf 33537050976269) (lf 819747502097350696) (lf 6936804531906789441586) (lf 33537050976269)) (node (lf 4362575917) (lf 8043555127638289121320) (lf 4362575917) (lf 4362575917)) (node (lf 15101304993) (lf 1062926485121916940) (lf 15101304993) (lf 15101304993)) (node (lf 2056439) (lf 7748299120674179547148) (lf 2056439) (lf 2056439))) (node (node (lf 10847144912192706764806) (lf 864793393975787578) (lf 9003074058645175894072) (lf 10847144912192706764806)) (node (lf 1908933) (lf 954857684640104492) (lf 1908933) (lf 1908933)) (node (lf 13282196222757368004648) (lf 1826904) (lf 13282196222757368004648) (lf 13282196222757368004648)) (node (lf 3260709) (lf 8707809035685718540300) (lf 3260709) (lf 3260709)))) (node (node (node (lf 13624254603) (lf 3539291) (lf 103365233573926) (lf 13624254603)) (node (lf 1071961176664227982) (lf 7084333429808762830864) (lf 1098999263142838360) (lf 1071961176664227982)) (node (lf 46734814781461) (lf 1117005965339246644) (lf 46734814781461) (lf 46734814781461)) (node (lf 16175177961) (lf 122610311200856) (lf 16175177961) (lf 16175177961))) (node (node (lf 14161436819) (lf 837759150552727568) (lf 12348751928) (lf 14161436819)) (node (lf 66524816023593) (lf 954858784151683100) (lf 66524816023593) (lf 66524816023593)) (node (lf 138003407855819) (lf 9150666047623862812768) (lf 138003407855819) (lf 138003407855819)) (node (lf 136905775456441) (lf 846774590507466760) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 188431) (lf 94568939159596) (lf 882803389405626418) (lf 188431)) (node (lf 1581247) (lf 981877083783725096) (lf 1581247) (lf 1581247)) (node (lf 1892515) (lf 1004423673115541524) (lf 1892515) (lf 1892515)) (node (lf 8658034785) (lf 115458116829196) (lf 8658034785) (lf 8658034785))) (node (node (lf 1384489) (lf 981891934036115520) (lf 9002920938456868274236) (lf 1384489)) (node (lf 5033730061) (lf 8855301941074556616748) (lf 5033730061) (lf 5033730061)) (node (lf 16712016041) (lf 1062954527366152242) (lf 16712016041) (lf 16712016041)) (node (lf 3277107) (lf 93468420816916) (lf 3277107) (lf 3277107)))))) (node (node (node (node (node (lf 90119) (lf 3424567) (lf 103364025614356) (lf 90119)) (node (lf 57728185999399) (lf 1080969471201927232) (lf 1098981670956761148) (lf 57728185999399)) (node (lf 6241689613) (lf 8265096202707324796972) (lf 6241689613) (lf 6241689613)) (node (lf 7315742763) (lf 101161445818424) (lf 7315742763) (lf 7315742763))) (node (node (lf 13624500363) (lf 3473761) (lf 120957419880486) (lf 13624500363)) (node (lf 63225610018867) (lf 819734300642934800) (lf 9003056064037875679324) (lf 63225610018867)) (node (lf 64327403610181) (lf 1008923970718318644) (lf 64327403610181) (lf 64327403610181)) (node (lf 7986913395) (lf 1044956066809110620) (lf 7986913395) (lf 7986913395))) (node (node (lf 10182981046450943836164) (lf 927848735286345744) (lf 107764756545596) (lf 10182981046450943836164)) (node (lf 12416639145) (lf 105557411659804) (lf 12416639145) (lf 12416639145)) (node (lf 9224371956933029675162) (lf 105014769303560) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 1153058410315284712) (lf 97862440861704) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 1319055) (lf 927848737165393964) (lf 891810588660383794) (lf 1319055)) (node (lf 11806208975238779568160) (lf 7822239234749645635624) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 1990819) (lf 14966636582) (lf 1990819) (lf 1990819)) (node (lf 17249018097) (lf 134149814779916) (lf 17249018097) (lf 17249018097)))) (node (node (node (lf 7158066364012550996100) (lf 3506497) (lf 801722103438393364) (lf 7158066364012550996100)) (node (lf 10994736874783114616842) (lf 981902379597906006) (lf 8117513256112264724548) (lf 10994736874783114616842)) (node (lf 13893165199) (lf 1080959575597154350) (lf 13893165199) (lf 13893165199)) (node (lf 7584194661) (lf 1044942872669577284) (lf 7584194661) (lf 7584194661))) (node (node (lf 79174300680324) (lf 3408241) (lf 8560136018197622521894) (lf 79174300680324)) (node (lf 64325255864371) (lf 8043645186436697161744) (lf 64325255864371) (lf 64325255864371)) (node (lf 134705007206597) (lf 7822284280641524072506) (lf 134705007206597) (lf 134705007206597)) (node (lf 8121131123) (lf 76971719622664) (lf 8121131123) (lf 8121131123))) (node (node (lf 12282159251) (lf 107213926793244) (lf 134153572876356) (lf 12282159251)) (node (lf 103916399583387) (lf 1008911876090232860) (lf 103916399583387) (lf 103916399583387)) (node (lf 6510321693) (lf 115461539381256) (lf 6510321693) (lf 6510321693)) (node (lf 1130536563082215610) (lf 1062957271447273480) (lf 1130536563082215610) (lf 1130536563082215610))) (node (node (lf 6509830173) (lf 981880387217866798) (lf 1098976173398622258) (lf 6509830173)) (node (lf 680003) (lf 8855301938875533361192) (lf 680003) (lf 680003)) (node (lf 16443613413) (lf 14966669354) (lf 16443613413) (lf 16443613413)) (node (lf 3178761) (lf 7305757406889440149516) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1105927) (lf 3342667) (lf 882786896731209748) (lf 1105927)) (node (lf 1417261) (lf 864770297587531792) (lf 945864779305205830) (lf 1417261)) (node (lf 63227757748243) (lf 8265096203806836424750) (lf 63227757748243) (lf 63227757748243)) (node (lf 7584211047) (lf 1062958370959122502) (lf 7584211047) (lf 7584211047))) (node (node (lf 13892706439) (lf 3506553) (lf 107763548586026) (lf 13892706439)) (node (lf 31339772796967) (lf 774711497837576220) (lf 31339772796967) (lf 31339772796967)) (node (lf 118211661586583) (lf 8855401031261475225664) (lf 118211661586583) (lf 118211661586583)) (node (lf 136355885383892) (lf 828753594659684360) (lf 136355885383892) (lf 136355885383892))) (node (node (lf 6107144219) (lf 119859854393372) (lf 134154512400466) (lf 6107144219)) (node (lf 4362575931) (lf 1080987063388209180) (lf 4362575931) (lf 4362575931)) (node (lf 1843423) (lf 1004393985764278284) (lf 1843423) (lf 1843423)) (node (lf 1007735) (lf 127550328864776) (lf 1007735) (lf 1007735))) (node (node (lf 1315079681447624708) (lf 123158389325876) (lf 8707746009480191049784) (lf 1315079681447624708)) (node (lf 12027736550504384708614) (lf 9150566937645734903848) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16040911047) (lf 14966882372) (lf 16040911047) (lf 16040911047)) (node (lf 3391773) (lf 891789697939456012) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1188972292462395396) (lf 3391829) (lf 990873288056700948) (lf 1188972292462395396)) (node (lf 129754989961356) (lf 8855193839290336739344) (lf 8707854105766852788298) (lf 129754989961356)) (node (lf 8929206032956583854226) (lf 1080966172666970164) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 1974385) (lf 115455096979538) (lf 1974385) (lf 1974385))) (node (node (lf 5570207763) (lf 102265520676922) (lf 115460666966066) (lf 5570207763)) (node (lf 9076653868811560468630) (lf 837764092583575580) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1794139) (lf 8265123246295321624660) (lf 1794139) (lf 1794139)) (node (lf 66528440393817) (lf 12348489736) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 85837127537679366701088780) (lf 963862690173468712) (lf 8560118010396182773810) (lf 85837127537679366701088780)) (node (lf 4094009373) (lf 6862972514117985091624) (lf 4094009373) (lf 4094009373)) (node (lf 843843) (lf 9932890132) (lf 843843) (lf 843843)) (node (lf 2023647) (lf 93467883945996) (lf 2023647) (lf 2023647))) (node (node (lf 127005875314855) (lf 963877535123947578) (lf 8117450201319434911804) (lf 127005875314855)) (node (lf 5302214667) (lf 7084369473998944649260) (lf 5302214667) (lf 5302214667)) (node (lf 16712016103) (lf 15839256684) (lf 16712016103) (lf 16712016103)) (node (lf 3162411) (lf 8560280119092047478796) (lf 3162411) (lf 3162411))))) (node (node (node (node (lf 1138821) (lf 3211577) (lf 115458653700116) (lf 1138821)) (node (lf 7046766601) (lf 963883583041880142) (lf 8707908141265799938108) (lf 7046766601)) (node (lf 1495254456089526284) (lf 8855401020266358947884) (lf 1495254456089526284) (lf 1495254456089526284)) (node (lf 15906726091) (lf 1098983325056270396) (lf 15906726091) (lf 15906726091))) (node (node (lf 1140957195) (lf 3162467) (lf 6936777503711955402790) (lf 1140957195)) (node (lf 11289920815357093109778) (lf 954842291477315600) (lf 11289920815357093109778) (lf 11289920815357093109778)) (node (lf 51132995510293) (lf 1080987063388209204) (lf 51132995510293) (lf 51132995510293)) (node (lf 111830139851395719213236274) (lf 1099005865245966440) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 10182981059645553156100) (lf 963877532305375248) (lf 12617187388) (lf 10182981059645553156100)) (node (lf 136902151184553) (lf 123151745187868) (lf 136902151184553) (lf 136902151184553)) (node (lf 6510321755) (lf 1826824) (lf 6510321755) (lf 6510321755)) (node (lf 1153058410315186360) (lf 1098976173398310920) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 1269903) (lf 1008913530458210348) (lf 9002902918560800620594) (lf 1269903)) (node (lf 11806492703664705568800) (lf 9150404808059149271080) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 7852597349) (lf 1004411579695415334) (lf 7852597349) (lf 7852597349)) (node (lf 17248952513) (lf 7748434228663000907788) (lf 17248952513) (lf 17248952513)))) (node (node (node (lf 73733) (lf 3195205) (lf 7305739396888977145876) (lf 73733)) (node (lf 129204361732267) (lf 1008926174237950042) (lf 1044942872669519940) (lf 129204361732267)) (node (lf 1695889) (lf 8855256906177794457646) (lf 1695889) (lf 1695889)) (node (lf 7584194605) (lf 909835982755938374) (lf 7584194605) (lf 7584194605))) (node (node (lf 94567664820356) (lf 3506545) (lf 8707745999584586399782) (lf 94567664820356)) (node (lf 3557187605) (lf 8265069165716397735952) (lf 3557187605) (lf 3557187605)) (node (lf 1098999269653364932) (lf 9150512904345811009594) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 8121131093) (lf 1098955282677071880) (lf 8121131093) (lf 8121131093))) (node (node (lf 14429905047) (lf 13086654492) (lf 120959567364166) (lf 14429905047)) (node (lf 138001260109995) (lf 963883575726948380) (lf 138001260109995) (lf 138001260109995)) (node (lf 6241820701) (lf 6376062984) (lf 6241820701) (lf 6241820701)) (node (lf 7852630109) (lf 1062958370958917640) (lf 7852630109) (lf 7852630109))) (node (node (lf 1319057) (lf 107214597963828) (lf 9003056040948131495986) (lf 1319057)) (node (lf 1728707) (lf 8855364989270316662824) (lf 1728707) (lf 1728707)) (node (lf 1892455) (lf 909832139498405930) (lf 1892455) (lf 1892455)) (node (lf 3375377) (lf 8560136003903971360780) (lf 3375377) (lf 3375377)))) (node (node (node (lf 4765048839) (lf 3490125) (lf 7453376399873705295892) (lf 4765048839)) (node (lf 59926403964941) (lf 1116971880478375952) (lf 1062958370959065158) (lf 59926403964941)) (node (lf 102158438020455122562727954) (lf 8855419035764380090414) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 7449927759) (lf 945866978798223434) (lf 7449927759) (lf 7449927759))) (node (node (lf 9346855575561) (lf 3375485) (lf 120957688315946) (lf 9346855575561)) (node (lf 93696104730989123407757334) (lf 837761893560287260) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1108007568553951382) (lf 8855446067257749012544) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 7986667575) (lf 990883183660941320) (lf 7986667575) (lf 7986667575))) (node (node (lf 12550627475) (lf 131952334995484) (lf 16375513176) (lf 12550627475)) (node (lf 33539064438813) (lf 774711498374479912) (lf 33539064438813) (lf 33539064438813)) (node (lf 1843297) (lf 882782499154460684) (lf 1843297) (lf 1843297)) (node (lf 909375) (lf 1062970465587003400) (lf 909375) (lf 909375))) (node (node (lf 1315106070263595012) (lf 864791194952532022) (lf 8707773031077955321912) (lf 1315106070263595012)) (node (lf 15503909063) (lf 783720896652492844) (lf 15503909063) (lf 15503909063)) (node (lf 15503777959) (lf 13557555274) (lf 15503777959) (lf 15503777959)) (node (lf 3359007) (lf 9002902897670079692812) (lf 3359007) (lf 3359007)))) (node (node (node (lf 2885787659) (lf 3211609) (lf 9003001981259928535060) (lf 2885787659)) (node (lf 96218744414351) (lf 7084324422609508073488) (lf 1044950569250914386) (lf 96218744414351)) (node (lf 48933972369477) (lf 963875879145439284) (lf 48933972369477) (lf 48933972369477)) (node (lf 1657395039200723052) (lf 1004423677276291154) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 10403094675) (lf 756694357259911184) (lf 129754318340146) (lf 10403094675)) (node (lf 66524279136309) (lf 963864884028997660) (lf 66524279136309) (lf 66524279136309)) (node (lf 104576584825608357357895706) (lf 8265123247394833252438) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 66527500640313) (lf 13556596744) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 85837127663781805736230924) (lf 1008913530189774888) (lf 7453331380370105925682) (lf 85837127663781805736230924)) (node (lf 105565801365676) (lf 9150368779262130241576) (lf 105565801365676) (lf 105565801365676)) (node (lf 1925349) (lf 891794096455729172) (lf 1925349) (lf 1925349)) (node (lf 9445859000902036996286) (lf 8707628891700623392780) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 127005338427527) (lf 1080966176089964602) (lf 7453376421863937851452) (lf 127005338427527)) (node (lf 1053962173398212802) (lf 7084387488397454164012) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 16175145189) (lf 16375513183) (lf 16175145189) (lf 16175145189)) (node (lf 3326251) (lf 9003074034455920082956) (lf 3326251) (lf 3326251))))) (node (node (node (node (lf 1138823) (lf 3473723) (lf 129752305074196) (lf 1138823)) (node (lf 127555698237606) (lf 1080977171206242382) (lf 8117459212916736180292) (lf 127555698237606)) (node (lf 43435743043599) (lf 8855446056262632734764) (lf 43435743043599) (lf 43435743043599)) (node (lf 16846250187) (lf 1004413780731969604) (lf 16846250187) (lf 16846250187))) (node (node (lf 24740957921293) (lf 3342691) (lf 6936804525309719674918) (lf 24740957921293)) (node (lf 133603213598867) (lf 1080943082922737680) (lf 133603213598867) (lf 133603213598867)) (node (lf 102762974726246480931749908) (lf 7822284278442500816950) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 16443662515) (lf 9395339272) (lf 16443662515) (lf 16443662515))) (node (node (lf 1237015) (lf 1008913528579162128) (lf 134153036005436) (lf 1237015)) (node (lf 1531963) (lf 954865381221548060) (lf 1531963) (lf 1531963)) (node (lf 51133398294557) (lf 122608163454984) (lf 51133398294557) (lf 51133398294557)) (node (lf 1007707) (lf 103359999082504) (lf 1007707) (lf 1007707))) (node (node (lf 1564823) (lf 95668450787374) (lf 8560199075189475590194) (lf 1564823)) (node (lf 1153027620231151800) (lf 8043618178033072422952) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 7315693637) (lf 122606687289382) (lf 7315693637) (lf 7315693637)) (node (lf 3187075) (lf 7231952416195958210572) (lf 3187075) (lf 3187075)))) (node (node (node (lf 4630618117) (lf 3162439) (lf 7748479269057321205780) (lf 4630618117)) (node (lf 102816082649227) (lf 1080987066810892384) (lf 8707854102468317904964) (lf 102816082649227)) (node (lf 1974497) (lf 8855274920576303972398) (lf 1974497) (lf 1974497)) (node (lf 131957302051044) (lf 1004418178912763974) (lf 131957302051044) (lf 131957302051044))) (node (node (lf 5301985295) (lf 3277173) (lf 990883183661350950) (lf 5301985295)) (node (lf 3825639445) (lf 8855391997673941401616) (lf 3825639445) (lf 3825639445)) (node (lf 1098999269653250196) (lf 8855365002464456196160) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 112434528969722038816768052) (lf 882786895388639240) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 10738647188) (lf 107214866432028) (lf 13556711498) (lf 10738647188)) (node (lf 9224227824150620029098) (lf 981901273039798300) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 123160135155924) (lf 122610311200776) (lf 123160135155924) (lf 123160135155924)) (node (lf 14020102023849557459036) (lf 990902974870536200) (lf 14020102023849557459036) (lf 14020102023849557459036))) (node (node (lf 15100813457) (lf 107215269134388) (lf 8560136028093227171896) (lf 15100813457)) (node (lf 14295801989) (lf 8265096200508301541416) (lf 14295801989) (lf 14295801989)) (node (lf 7449927751) (lf 1099000916034355242) (lf 7449927751) (lf 7449927751)) (node (lf 3522833) (lf 7453367388276404027404) (lf 3522833) (lf 3522833)))) (node (node (node (lf 11208417415) (lf 3490127) (lf 9002902902068126203924) (lf 11208417415)) (node (lf 103915460059277) (lf 6715371526736136437776) (lf 8707908146763358076998) (lf 103915460059277)) (node (lf 118211795902611) (lf 837769590141796404) (lf 118211795902611) (lf 118211795902611)) (node (lf 16175194319) (lf 990902975072010314) (lf 16175194319) (lf 16175194319))) (node (node (lf 1224996691971784712) (lf 3506557) (lf 8117369126630537445418) (lf 1224996691971784712)) (node (lf 101717107859607) (lf 963862685005709340) (lf 101717107859607) (lf 101717107859607)) (node (lf 66526426882133) (lf 8265105228598277226574) (lf 66526426882133) (lf 66526426882133)) (node (lf 16712130743) (lf 11408850952) (lf 16712130743) (lf 16712130743))) (node (node (lf 14698373275) (lf 774711505823563816) (lf 129757942218856) (lf 14698373275)) (node (lf 35738221977629) (lf 7600833269868454576168) (lf 35738221977629) (lf 35738221977629)) (node (lf 12987084341976450695200) (lf 76972190007308) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 2105583) (lf 1099008059235991560) (lf 2105583) (lf 2105583))) (node (node (lf 56628540203047) (lf 981891933365026870) (lf 8707854095871248138296) (lf 56628540203047)) (node (lf 1630405) (lf 819749693805723692) (lf 1630405) (lf 1630405)) (node (lf 66528037642281) (lf 14966997074) (lf 66528037642281) (lf 66528037642281)) (node (lf 3522847) (lf 8707773006888699510796) (lf 3522847) (lf 3522847)))) (node (node (node (lf 9597722763) (lf 3391835) (lf 8707628905994274553894) (lf 9597722763)) (node (lf 855780147877691534) (lf 8855211853688846254096) (lf 9003056058540317540434) (lf 855780147877691534)) (node (lf 64327672045651) (lf 1116998268757737524) (lf 64327672045651) (lf 64327672045651)) (node (lf 16175194349) (lf 1098993770618060882) (lf 16175194349) (lf 16175194349))) (node (node (lf 14161207443) (lf 107212047810576) (lf 108863999754296) (lf 14161207443)) (node (lf 35737953542185) (lf 1116987273641295900) (lf 35737953542185) (lf 35737953542185)) (node (lf 138003542139083) (lf 9150666042126304673878) (lf 138003542139083) (lf 138003542139083)) (node (lf 113643749955258445145505848) (lf 15570108424) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 221207) (lf 1116985074618228776) (lf 9002857882564526833714) (lf 221207)) (node (lf 516155) (lf 927833887449972776) (lf 516155) (lf 516155)) (node (lf 1925351) (lf 945837291984273428) (lf 1925351) (lf 1925351)) (node (lf 1056865) (lf 107761535320076) (lf 1056865) (lf 1056865))) (node (node (lf 8486285992611741450374) (lf 927848738507571264) (lf 8117477222917199183932) (lf 8486285992611741450374)) (node (lf 8634058124478159274122) (lf 7600923344060025405484) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16712081641) (lf 945860937054306354) (lf 16712081641) (lf 16712081641)) (node (lf 3506479) (lf 8560036929110215540756) (lf 3506479) (lf 3506479))))) (node (node (node (node (lf 1335435) (lf 3375425) (lf 7231925398996240449556) (lf 1335435)) (node (lf 15570763945) (lf 1008922871206674499) (lf 909834882774548548) (lf 15570763945)) (node (lf 13893198023) (lf 864786790262145070) (lf 13893198023) (lf 13893198023)) (node (lf 1941613) (lf 122608700555332) (lf 1941613) (lf 1941613))) (node (node (lf 3020136461) (lf 3309929) (lf 8560118003799113007142) (lf 3020136461)) (node (lf 1089973376418857106) (lf 7896026197850478526480) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 121510330785941) (lf 8855392018564662329398) (lf 121510330785941) (lf 121510330785941)) (node (lf 16846315699) (lf 882782497342062600) (lf 16846315699) (lf 16846315699))) (node (node (lf 1237139) (lf 1116999919636250640) (lf 13154058308) (lf 1237139)) (node (lf 94905178124558541550600218) (lf 927847081589604380) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 6510321749) (lf 108858027065352) (lf 6510321749) (lf 6510321749)) (node (lf 16846315707) (lf 1098981670956531720) (lf 16846315707) (lf 16846315707))) (node (node (lf 8191210140627507527822) (lf 878307492130979886) (lf 8560235103986494619698) (lf 8191210140627507527822)) (node (lf 1597507) (lf 7600923341861002149928) (lf 1597507) (lf 1597507)) (node (lf 827461) (lf 1062972118746890278) (lf 827461) (lf 827461)) (node (lf 3285391) (lf 8117396131735627300876) (lf 3285391) (lf 3285391)))) (node (node (node (lf 10000375941) (lf 3293511) (lf 9002857866071852417044) (lf 10000375941)) (node (lf 8633913991695816810658) (lf 756683904920027152) (lf 9003074065242245660740) (lf 8633913991695816810658)) (node (lf 131956429406352) (lf 7822347324439237607470) (lf 131956429406352) (lf 131956429406352)) (node (lf 130307833233580) (lf 990900776048754758) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 13892722831) (lf 3375481) (lf 8707908129171172032550) (lf 13892722831)) (node (lf 7852236853) (lf 9150548910053085855760) (lf 7852236853) (lf 7852236853)) (node (lf 65426915254343) (lf 8855392024062220468288) (lf 65426915254343) (lf 65426915254343)) (node (lf 136355885498596) (lf 1044916484389896200) (lf 136355885498596) (lf 136355885498596))) (node (node (lf 12349341844) (lf 113262784528412) (lf 134153975529546) (lf 12349341844)) (node (lf 1548349) (lf 981902372551442460) (lf 1548349) (lf 1548349)) (node (lf 794719) (lf 129755190755336) (lf 794719) (lf 794719)) (node (lf 14020074998952721350716) (lf 115454627168264) (lf 14020074998952721350716) (lf 14020074998952721350716))) (node (node (lf 1466531) (lf 117660831105076) (lf 7453367412465659838520) (lf 1466531)) (node (lf 56630687883271) (lf 8855401018067335692328) (lf 56630687883271) (lf 56630687883271)) (node (lf 16040927463) (lf 12617244732) (lf 16040927463) (lf 16040927463)) (node (lf 3277077) (lf 8560172032700990390284) (lf 3277077) (lf 3277077)))) (node (node (node (lf 22541129293831) (lf 3227987) (lf 945837291514511380) (lf 22541129293831)) (node (lf 103365704237196) (lf 7822176171160722800656) (lf 9002956974950468698186) (lf 103365704237196)) (node (lf 133605092909203) (lf 864793387331960884) (lf 133605092909203) (lf 133605092909203)) (node (lf 16040911055) (lf 1062960575552520266) (lf 16040911055) (lf 16040911055))) (node (node (lf 87970662170764) (lf 3408255) (lf 103366038880306) (lf 87970662170764)) (node (lf 7010591510958326464662) (lf 1116985074618007580) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1549291054346977364) (lf 9150593980134220103758) (lf 1549291054346977364) (lf 1549291054346977364)) (node (lf 16577781943) (lf 990885382684229640) (lf 16577781943) (lf 16577781943))) (node (node (lf 51129237020685) (lf 837761900606865448) (lf 7231952437086679138354) (lf 51129237020685)) (node (lf 4362575901) (lf 8264916056523206393896) (lf 4362575901) (lf 4362575901)) (node (lf 1153045214564941984) (lf 1062972117002059788) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 2056431) (lf 6272640659568023879692) (lf 2056431) (lf 2056431))) (node (node (lf 100617059377319) (lf 878307492936286266) (lf 7305793462074738245692) (lf 100617059377319)) (node (lf 15570878660) (lf 963864884029063212) (lf 15570878660) (lf 15570878660)) (node (lf 13282196226605860044840) (lf 14967079004) (lf 13282196226605860044840) (lf 13282196226605860044840)) (node (lf 3309861) (lf 9002956940865608237068) (lf 3309861) (lf 3309861)))) (node (node (node (lf 11476787339) (lf 3318163) (lf 107763280150566) (lf 11476787339)) (node (lf 8781505959233624260750) (lf 7822203192758487072784) (lf 1062977062656868440) (lf 8781505959233624260750)) (node (lf 64327135158293) (lf 963886874261880884) (lf 64327135158293) (lf 64327135158293)) (node (lf 17248952557) (lf 127556167467096) (lf 17248952557) (lf 17248952557))) (node (node (lf 7748434236364146507923) (lf 878304191582781456) (lf 120958627840056) (lf 7748434236364146507923)) (node (lf 11511308765289750364200) (lf 1008901980485435420) (lf 11511308765289750364200) (lf 11511308765289750364200)) (node (lf 120410684874907) (lf 76972189384712) (lf 120410684874907) (lf 120410684874907)) (node (lf 141303956283625) (lf 882803388063301640) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 778263) (lf 819749701120606252) (lf 8117450195821876772914) (lf 778263)) (node (lf 1564859) (lf 1008898681950601256) (lf 1564859) (lf 1564859)) (node (lf 1990891) (lf 1044916484390510612) (lf 1990891) (lf 1990891)) (node (lf 8658034753) (lf 9395961868) (lf 8658034753) (lf 8658034753))) (node (node (lf 3825541159) (lf 1008911880586788928) (lf 945859281747066940) (lf 3825541159)) (node (lf 7315628107) (lf 9150449846254446313516) (lf 7315628107) (lf 7315628107)) (node (lf 9150666052579048063144) (lf 1062947375842844722) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3375413) (lf 6567806583544469602324) (lf 3375413) (lf 3375413)))))))
set_option maxRecDepth 524288 in
private def p36941 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4f9e2d483baa7cb06cc09e53e380b60f7a13ac76f04ea067a9f0c05b0b9e0f529efc0c50182009a1d9c3a107654f762bd801b03ed4f6e1c086d702460b8a952c53f0f0a1552856d013222205747c0505f82a64a927facff508e2122c24390449feb3fd423f847b208d3fd682f8493244911961d784649fe73fcc7fa849321593fce23f847b1fe54f6609290b4a7af06941a293d5828a05a29e9c47f244d4f460d3888d02d21f3641587cc8ab314fc2ac4bbd89b6135c5de53cf8caa194c2c453cd8702048c16f4ebd910a230646188c09d6b3ad475e816102c63a4a75ecebd02ba3aa29e5c5c50bfd3ad675a8e9d02be3c629e4d04d246611cc91553c7a0de48e423e9272a78b0e8401d810b27020eca232c6a108c94f0e1d783a909692fd65fa8b2b163a0d0c57b50b58a961b741e784d09ff73fec85a847d21614f0681f920108fa47b29dfd127203211f48a353bd836604e2232c0fd08c94ec61d6861b0b112fd69d88bff068a2fd219cc37f06714eee0d9855ea773181c037856b044e225c3f7c81d0fdd4ede079846688c315242a58460a76b17342e4876ea76708ac19b53b1869e0d6c65653af875e03cc23253ad875e11929d5c5b300964ea62ee93a780ce4e9644f87ab90fe1eaa9d1c12305c94e860dd85c503e94e7e059826c86770dfc19d539d8c36021c121539b8ee61ac439d427d870609f29ccc2791faf198432e858889c312ec2704fc180de08a27dec3df084a0f521cec79107393ede7db8fc11f7a0fec7f44fc19f6e3f5c1fc8fc0a72f16441d94fd787fe3ede7eb8fd5080a3eda9cac75d0ea61c3a9c9c7750e754e4609284cea71f0dfc3498697067948de20083fd246d4e360c1818d026d4e2e03a8228906721fc41953898306063409e538781ce00e4160847f25ca4bc29c2c87f0f814e0e2d386bea70320d43e1c81d0f854dfe20284071d594df62bb85790e4d4abe2e792aea6f704140b4537989b615529bbc37d0f2206e41cc53758f2206e41cd53738c960dec059826aa6e3234446988a6a6df192c316866ea6db14fc3c08556a6d706d41cd53698b32181c03792fd044e4d9e3f387d8a6cb1fe43dd5363875615342a583d4a6c31bf4382876ea6bf122c085535d80ea089a3fcc8cb0ff14d6e2ce8599247d04fe100907e827704ec0c2813ea6b303f423442cd86f20b329abc06326ab1ea4417532586ea4c929a9c3ab00aa03241ea429585a24aba093c027024e0a54171535180fa0fc29a7c3750f024c9c999934d903e1fc646e87f0a69708047f853498a7e155c0b3934791064d1646987c6a68706c4421c125027902be4218850815702ac00780ae83ef06ec0fb534180fa0fca957c1bb255d4cfe30b83f307de007c38e8588a67b0df41ce533b8b461c0c2ff533982f2035299bc14709dd4cd63258670a667192c0e9826ca66301f41fa532f8e3a1164283532d8b42183c31d532b8a7e06b499285572653209c444c88b11114c9e1bc82f1264b06b41c75323807e4b0c0135321824606c4181813ca63f0dfc39186530edd4c762a4837f0e4a1dba98dc5e70e0d4c6635080fd05394c5e05e9315836a037a989c6910b121b4c36153118b260732987c5bd009e0f1a986c1af02794c2e100930983964c1e03293058fb61ea646687a88e23139c29d470d8e221d543865303819a02a2980c20f03954bfe3cb882ca5fb00d412a81cea5f70afc12481ce8f7f06c409c479f90621e7c3df8106a5f30c9c0cf52f78dc204bc17152f58cf619d43b752f38d3e1c9414f410d88fe039c08652f18b3a0b040e752ef8dc204bc26752ed834e06042aa87cf11ba2202975c10d25d31f74973c8a30f7d4b963ee879f0f7e042a971c18110ee234c3e852e18df21bfc3b752df830e061413e876505c94b7632c827ca5b71bdc40188dd117d4b6603d80a4a5a30eb496852d78b8a084c16b805703f14b5609992d38262067a968c61b010e0fca967c723066d4b0e07780ed033d1f8e2ee92c30fc54b361c1827aa59715343318428a55306fc95452c987ae4322963d12107fe446a962c7e5107f21fc41f484391ba229241bc8cb10851e5e3cb8836a587232c44c484d915a213295cc3a925711f9e46587e6a5830ffc89052bf824a067a430c79f10c1226e2d983c48f371e6c44d52bda2760ffc8a847fd8f3e1ff241cc79b10714aee3748f8690bf211445e885ea57316ac25683ba84ef0e0c13b47fb91961f8a3f4c7fb117a1fa295bc5b50bb94ad644387b3915a1eca320c129025a009a31ec6410ade18f2093c12b024e009a959c121023e009a1cdc37d07354ac605980d6a55f016c0fc438d86ea0e32363c0f105391b0636385710d81326664c82f905d60bdc5c74c99a55e32641768ba8a55f0bbc17d8b84a55b3d9c12a90d2a55709547c34ab395722ad426c8ab2a55303c434b829ca54f048c09e51cfa54e473c20491bea54f100c1fe91c6a3b30afc8ec52a1837615e414981faa2bb4a84953915c9f173e2c1588fb2a54f0ae41519176a54b1d6c3a9823106754a8615a92a0a53f0ad494f52a38562437a8aed15d25430afc154916aa53f0afc882515da2ba0ac48dd529d8eb61d6494dc05300ae067a94cc307024604ea94bc04107754a5601f8114a52711bc2409060a52300bc01c80351d254a3e9478fe3080e49ea947c409080a3f82946c1ad0715) (ReplayFast.packedGroup 6 0x25ca0e5339a67205aa9fdc43b27f5518e2e281f6a8c3511c1c6545f886e4feaa2ec7790719516e324841aa8b3051c28e94578e2e13baa2ac81d11ad51060d39440a83b50745f2545382ae1c942844673863e0884966466d8ce61d143365451834e155aa26c1a528954fee64993fb19221e0419f862b0a4a51342ab944f834e2c4aa26c883110e22cc4559448a8971e0c1c653fba7f62c4aa24c73d0e9219baa23c7b5104d511605e92cca8871e141c65441a7fe4d1c0b5543f820204daa08c785282150f60918314a877048c09c5439915619c2a1bc07d015950d60b593470aad50ce41488b0a86343f424390f4a85f50942ac542d817a037aa15c1470e2e110c27654298c9219c2a13c557284b222445754238cb24b32a10c6632599507e328826ca83b220c45993451102204419f836918d2051438c831f02d61cf4110808b0c3e098a9dfcff5277d506e3db86708f931ecc3e4541990c220c2a0bc71709d94dc69b8873ca82b1cf4a09c8b311050e761be839ca8230e34a07d33f104d503641987cea8171fbc3e95409a20643d42048f72a80f1e843e754058b4217faa01c18111254fee2158437087231f46498a99016a19249fbc09927d318ac3ba81a32793035433787b78f6e22c29d9c5a127954e8e1e584d0a73f1c5c46153998eee14a42aa53979f06455c12790d0a6f322ac337536f8cb209e29b4c81b11194d7e07e86a1053d4d76006801902294d264598740a67f22242ab53378e76165439e532b87064fda13ac38304e94c9e01f80a4824f0e04093531b8b4e18da976c53f25d909ee0dd827aa61706ec9fd52fb87024e8a978c38327314b7e0d39348a56300bc985528d83764fa291bcff527912396016935e91c71df49bc48e18eea4dba46fc37526552376201923691b700c49cb48d386f64e7a468c3832765233612a9368919718249ae48c38a824cda45ec18925bd226e1d1889a916f00e497848b58b3a4bea456c785264d222e1d6933e90ff1b4c98d438f86ea0e3a135c37b04d50fa61d283e890f706a495845578a7e155a1e0c3a307810f1e1d183c6859f0de4167426d86f609b2165c37905950c6e1bb831a90570dd4946438b86ea0e2a1c4c37507110e1e1ba8386889b0e9c22643c387460f0a1e2c3a307890f261d183c888930e9c2244451874e1142225c3a7089513be2a084ee8837151420d44eb8a8213aa3d2c82b0f4920a64158828903720ac40d480d905620323dbc82b0f6d060644581808f97222c3e5484f9116213a42bc88b10ad2076445887a8f6b222c3da400b903a002a3f0c81d0fc11eb640e87ac8f4321fc3d0486390fe218a028c8ad00a122ae45688aa90ab22b442a47f5915a1fd2447c8c3111d21a646188689003230c400486b918621aa075c8d301d522ce46988d090ef234c43b486791a6219a425c8d31095204e46988129123237444847a391ba1e8a43ac8dd10e9214646e885090232374408480391ba200a451c8a3116d21c64518870908b22f4422486f919a21ba407c8cd101d1f5646587d48f2b232c3ca485b9196216a3a8c8e10ea1225e4728750912b237c3a8489391c61d42448c8db0ea11a3e45a868e911f22cc347456b912615aa3ebc8910ad51f56447856a8fa7225c2b547cf912a15aa0c0c7d503011ee63e981808f4b1f5c0c047a38f9e0602075c7b901d501463d2805080171e8c00547a18f42002a3cec79d00151e663cc800a8f2b1e5400547c7834e14fc2ab888311a61f1c0a2816911a21c6439d888111ba2044159831ca803010c25483ba863b0ddc18e431f86ee0c7a276c54109d9130e2a184c28833151420c441d8a8a1072227c3a7089d155629f85548aa314fc2a845538a7e154a949c48925254f9e1d493e6a54b06b4952439d83720e729ddc54727754a5e1d49296a723152c9c853b1837a4ec29dbc3af276d0a562e78294a7ff06ac9b653258f0a4c929c5c60927154d461d69350a6b31a849ac5331875a4cc297ec59925f94bce0df92f2a6830eb49a0530f87464c3a997c549265d4b761c192dca59f0dfc9674279870609e213fc38304fd10a62a68428847b06f411e4241837a090211fc1bd047d140e2a4850287770ea41dd43f7875a0fda1f8c3ad07e10fbe1d683ee8d8f06fc36342e187020b82172c38105c90b9e1c082e6867b0dfc19e433786fe0cda19ac37f066907e60dd81f883eb06ec0fa41fb837607ea121c1bd04850a660df8298853b06fc14e4469875e11a2231c3af08c507ce0dd81f289a7152c26944d18a961342267c54b099d0b7e1c082de85c70e0417142a1837e0a8214dc1bf05350a7e0df829e848b06f412243d587560f521f9c3ad07e50fd61d683f488cf0ebc23344cb8a96132a266c54b09990e5e1be839687330df41cc439586fa0e522afc5470abd142e2a4850a8a0f152428345058a921412284c5490a114f861d593e0a7b70c2c9ed4461875e11829cec1bd27394bbe2a592eea63306fc98c52f787024bda96bc1bb25ad4ae602192b8a7fb168c35f427b83e607e42e4827aa7f74abc0fc85c507bd4fe607981148fa31f440c053f781e64b0c9c89352a7eb00ec1d95381a7020eca3e0c87f0f82042a9f9c5a30bfe4fc62bc86bea7df049409b48079186201a9f6c6590d053fee07293c49fe73fcc7fd53eb83620e6a45cd38511714fa602993df03ed)) (q (ReplayFast.packedGroup 6 0x2640d1816a83c74b3413e822f03c61622ac4c1b3024a157c3aa84d0ab07560c62f55878c2218daa6ac0b729a95616430856aab070d9458a55818eaa1d9434154bb8a221c5c3bb81a729760d94a855515835602d4a8a8558aaff06c41ca557d805e082c2ce82b92af7019c98281ccaaf3055c3928506aa1b1ddca8655778f121c2aabac0b90176009aa23d447071d55ce0a28719063955c63bb85110aad55be0d58c76aadb06ac2ac55618d9e0474167430f861e5582ab5c52902d555a6298946aaacf1f843e955658b3e0ecaab1d4130e8155863c5933ca8d70d4ca35555f9dce083c88046418c821342991c07b037a4c8aaaec07b0159556e318862b182d556636682ceaaa75534aa995550dde555e12a8f82aaab09547b95553a2ae1bbc88151dbaaa6476c376928aaaa71ba437791dcaaa3027c7c2554f8a2214a457854298bae50a2aa6d14d04aa3dfaaa5c12f09a5552638b9414aa8f4aac8ad52678d961bd2910cfb711ba4884204926681ef03ec07b819eaa8b498c7f183fd2461550e22984caa51f4a3c9165541801a54fe00b80acaa7b1de438b8519295d539695094e4aa773dd412590c4aa730f6410c5501823a5402a9bc07b2a6b18441205443835a510a550c2eb154154ce25686c2a6e706a49b987830fe2207c1c753798a6218ac3ba81a729764de4a0a548f83461dd404c948ea9c72244a71533983461ed43e59338aa5f0264a975531816a54be0d1952da9764ad695a80d4aa5703140f5827caa53044408980268f731ee406a552788a6133aa8cd51902a20a62a92c04903b9540e3319502aa334c64a8c829aaa471e442af55218c32090aa8fc1a72975547638b873ca99702aca6554f9a9f205a2a8dc2b11df52d2629285311691546634f8506aa2f1d7497982e2aa2b106c42ac855110d542608e9508aa2722bc337551181e20a62a87c12f09a154362aa950ba8261ceaa84c54306ee1b3c14182cd101a225aa0ac7772829541e9ef827caa0b0ebc1d68504aa07032413e55018d9e0b32a7fc13d0276044c95954fd8eea068c3168097279153be180933d0eaa1d5ca7754fba8d205aaa7cc7cb103151ae0a2871928d605aa9bcc8870e924de2a7bc03f25b11f1e29487c6a9eb08b496654f3824a4e8aa78c79b0fad53be0ef827d032a0b925f2c36917c95086115814381925082081c103028553b602093e6a9a70dfca6954eba40e40e424991e4a9d3504c2aa54b9a56604f2a5bc877110551c61819376a7f70e34649c16b19231f2c4134c77816a0352614d49907652f96a5c822b0736060c0c394b696271d7ca3a4a9995322f9421e8c9127f631f463b81ad16262a645f2843d19224fec6148c7d8f1e4daa5f2cb13192653a463b878315322f942198c7d0c9218ac1af9470a9d32f949fd9374a89f088418fc145063d2f96648944f192632445898be5185331dc293835f28212f9654c8b130f02149c2ab8883110e22cc45581b527f60e6c3ab862b0cde1d24324864b0e7a31f4614835306ce02fc5f254e7824a134218fc353063d539616d829c8f731ecc3dc485390ee214aa71c8a50cdd53867c08f7707f23deaa6fc3e329bb214420d54db87fa4492a6cc6d90edd535e1f194d58ca2106aa69c71f0672534634d876ea99f1e3c1cd54cd8ca209aaa65c63d1f0953262ee94c78f361f6aa62c82711121562a61d4c3080e100488d54c3a2420ff489c54bd8e460ceaa47c62b18d302cc32593c8953331a45898a99291e324c2188c7d153202d49fd937518ee2c4c04c81a301aa1ecc412945d86be5172a47c099297a14c4a4754bda7f64dd41af8c76a91f4fec9ba8c770f06068ca3c911102f2156ca474c69962632442938a990132068ca5e8c69297a4feca60c78f27d5520e0d194bb06a6520a634cc770f0a155c44387b3297e30a432c81a30f0a155c44387b3297e30a4a0880d506b60d140588be597ca51d463454bf81660352a5ecb1319222a64649852727fe221c45587b311064d143c080990c56068c99c80d50cde0d9c1a980b10166190c5f28c6928ea30a2a5dc5290eee155aa5cc22b0ea61d5c19d818f28e94cd644388ab0f6622043f880b30c964cd4469820901ad52dea3a94b58ebe0cea18fc719063d52ce308823ea57f152c95f54b18ef252be1c6873d295b22cc41054ab8352026ca3c54a984460c7aa53c857112552963c8946ca94706b4a08542fa85e19baa50c4532721527e0e88218a93b09dc13e865d0485526e0bc9478a9331f8441a54978fe21ebaa4ac71b07c613baa49c22f0c39524605b841ca91f513441387cb034a02640b5850d277551062949440a91b1e3ca36548b8e4a142aa36c1b128d9050e0a18168a883069c04b93ff2882221c0bc87b301a9522631a8588a90f028c0508026a90b142c28484530a7904d60c381950269130e367811d0985520e0a28529034e220c9a2809902d552060d780dea8ff048c171547d816651e2a3dc03f014d51e61c6944701a951de3259470a8eb08ac9665473a6320cf2a38d44d28df50cc33754558c561dd429881470e2e0f8c39e945509dd51b6186933ca8d71cf4a34c7cd11b1519e0b5945f8f9203529fdd45f19224fec63b81ad067e1494a085465830e50760ca8136a7f74fec54c941d16255056a0a8556a83b517c64881ab0eee0cfc29485571106221c9a287b32672) (q (ReplayFast.packedGroup 6 0x1a2c159810b26ca0a3ab20c2d125420a72ae3c58f2b8d4e762e2962c821b0edc08652eb84aa22da973c81306393b7e15882c11d653b76190939c8ad74bac97e410d821a15aa75ace8508911c4615f8251039d15ae0218eb0821b15ac77d847f0d12039c1dc802905821c4475a810d0f764b9c42d87dd089e22dc123824b0c7e18443078edf09d23b7275ac71107720104021815f1d6a590476f824b270d590630882590c7d1c46160847f01ce00a438888b7048e590404f810cac87184431d56418d121eec42d844f09ce18f421b85348e2311fc34480e70e2158fe2bc81f8ac67183c1f9456b87ba58cc2b5563d8dd258ee31585d8ac6711fc34480e7058258cc7a992fd0fb2216c227872f09ce14ec7a65633ac663be2388c7d910b61c4422756398aee07dab1bc61b07e958ce2ce82c108fe58ca2b5cf570ad63d52771d4c7039515ae2c680e70052004400783d71e623d2c2d984bb08e658dc1e084130ad63b8c972456b874e1a142bf844d07e6218479e86050ad558de2c680e7108220f43f0886125fa11343428ee2ac6b4bbc14e56338d12039c97e87d90fba216c451844f2b8e1cbc273853b1e8958c62d9804b07893f06303824f1f8158b616881f8aa4b16d4a924f138b661772771c255055e0af47878f1f1e260a7c76a83170642080cb168ee29e270adc14e82d11e2558be168829cac5b181c0e593671f814b9697292fcac5704942665629810a021c19d554b8dc2552ab13c03d039d589601a802f1d3d1ff6118815306691fae01c831901ca08a43f587e70ffa1f641478563039d588e01f81152c430074056561f89e24edab0ec77f0716583c37a561b84ba0dbe1bf837d06dd58660d293faac2f0394972561581d21a3422756138b4e1b12b08c5a72b79583e41488c8ac1b187c130560b802e02a2b04c011003a029ab03c2010399581600e8298ac07226c1008d0aac0303849e255ff86fe0e04a8853c98c564f22afec57f053557ee12a81caabef01949d285da9b0b16cc2ed4d2d86fe0e0cad4489b9b0a34b444d55e7a6aa0ecaaf2c03107664d5403255a984ce097c3088244a81b0e041c193a1042636ea3e7c83f0f9d502e304940b271502460488794a62334fc44f4e5f8aee18fa712c5930b3e389244dc89b1cbe36127fdc5770c6d3a462bf86369d1f183c9a04e7f89263fea73bc039041655ea738c57903e9397eaef83de9c9715fc35f4e438d2a03cc25293ac9c7311ac1d94e338dca1b02700c38106fa569a312c6250fa937f661481cc9bf750341d94df78c461f526f9c04b00cd36d614d82990af236ce00c81fa9b5f01ec1224da9808e019a69fc04b2bed347602595f09a0f186c043824491cb1eb4033489b9b0a577c1bf8381070623942b6858b0ade15c42d285ab0b5207d40fd81fd008e005c00c82450542341c1da889b1c963a3c7008e911b6a0e8c2d9802f0c0e09340e587d90f2e1f541e3868d09724eb473b489b86fe0e041508383048a226c6f98dfb1b5237f41d185b3005e181c12681cb0fb21e5c3ea83c70d1237da44dc37f07020a840cb8769113613449d68d1d1a7e56a42388e329a7f1ba4af34d1d8d16390c738802f056212ec23880e9039a5794226489b9c7239fc1d1868b06fe0e0c12285b31a7e1e5c3ea8d1d113636cc209860507e636ba69fc7d91a7700bc15893109a3b16cc1d187970faa226c304860708260fcc72f4d079a8634fc68e8d3b1a0e344430383a30b66093434582b10faa1f640e454f1a9e21772afcd5f1039557de3d58066abeb181c3ea55e7805e4eaaad4ce431be6392c017868b05621ba435b95a926212396af388e51b09579e6c28d2d832e06241c083832742084c09e48e5832e062409b80431a5a0eea45cc0e50566579c45c88e4abcf163c15995e6abe70f1c2b2844c9d0b218441e4df98b2653249884d2d8ed2577c0cb837f0eb606241c0837d027a04dc95c84a30e0e544418a81fd2bee37e469d95f51a5937e602595f91cfe3a146fc82b1005e57caafcc02f0096019c3d487db2bf23a3c6fd859d05620732afcc04b00ce1e9c3cb85b32bda0f1c25d8e76abef1d6c3b487072bee38e2afacd432bea3442afbce431be6392cafac6e905622a62af9d3112be34c1403355efa60a072aaf6c58f0dd24eaaaf5c545016e0602af4c8390f314ba607282af25d1579e34595c6abcb218c3ef55e38f2a1e9c0334df789724eb46fb55e18f421f7aaefc381070657762e7805b03f5576e01c82b725d157662fb8706abaf005c0fd53318c1e4cc2aeac017014d574e13080acaba31694a0055cf883e4b42ae6cc29039d572e2d983c0ab9313c499855c78dd2122c35b55c58b56129c94b55c38c1e18daae0c5a5252d52ce1bf8383296556fe2d186c2ab7b1a5436255bb960e0d1c58255b98dd22a62adbc07b04794ba608592e9262156d62d9804b078d56b601c95acab671d6c3b4870eab631a34074844cab5f1d6c3b4870aab5b4b940e655ab839e1adcad4c8a30fb9569eacf8314ab4b065c0c4813cab471a549db55a1832e062409b559f8eb61da4383559d8c9619baacdc359070d56661bb87191121565e1a3811d0d9e0a0c17582cd070e200c40f55958f0651e60d49478a93352640e55593837a06ec13c55918f0e17e434154d18d3e5342ac7c7190e7953d601393df29e9563601c81c6ab17) (ReplayFast.packedGroup 6 0x1184250869519e63634b0084688ecf23943b34d218f521ef268bc03902151d9e6c68d092cda16cc2da85d31a2e06740e481d90ece35f268bc56101ce4f12684c5b30b6a11ac68b8d3708c23424680846f1b19345e2d985b508e2120c680968d1aea599a684c46b0b6616d42e984611a0211cc236819d2d1a57140ec4d059bea4f846c44d018a9615346ca93e11c6d33d66d493628fa7152c2a68d2127c234123b3c5490a9a0fec9a88e22844b1a942d985b50eb21d9c2e98224888b00fc22242258e0e56e46cd41c9839259f4b33819d1bca15242d785670ac216d42d98d3703b24cc471182251b1e36249b180472d2634140178d3b0fb21f7c3d5883300ca03343e98d8300ea1e540748d952cf2595c71c8d8c8fa700fc3b0c25b25b108966f281db8a9615349f085b31b9907662a5854d2ca507260ce8de50a9615340ec85b50b66594c6f281d90b6a59f42d98d370b5e599c3ac8767007e076c0e4825d0e0e08946c78445aa7e4d8a0e4c5930ec2064c19d951105a2363c6c18d8b26c6092415f80472d2634140e4802f2be1076e01f8de50b6a16cc69b85af0b261844222825b00f6363c12193630642011c6c596931a0a0afc01781cd0fbe1eac981806483b33794b33967d033a07646b087d31b42080c2a493311cca59bc73c83a70b263514017804900ce1e9c3d487fb0fb6076ca9281cb04d20b1412386c72a6e1a146b88db68fa715249988e652cde39e41d38de50b26074416884451a6e1b1c6db86850c121f546a287a7041e00bc6f941d9acfa1d643b381d90e0e0896b3382d10d8e15c42bf95110a9a152c9f087610326089419d87d304ba18ec4bbc43b01551f4e0ce8de51a021f4c6a94225acce0b44a88854d0a964f840ce8de5064211146a982250fa7083c01795ed1ab1111616886c70afe096cb4b953683b3599cb3e819d1bca1d643b387071a8e3704b4981d90c2254dc03d826904860c84b4e8225005e012403381db0ff61e9a112cd312d36345a0ecc549266237942c9966f03b236546c98d831b2e0e9c344860919e907662a493311bca164cb3781d90dd236c472a8e691a620e943048689005e01243e941d9acde37942a585490bba22643fd8e3d058a0c1ca9281d916c62f045e389771a1234ac11284449c7b5a643634d478b26351c6ac8d0104061ba471e4dc19bca1524998825d2d2608646e082bf0a92153454c8b7d16ee1ba41f18e54ad3b362c6cb969b857e56e2b4cc57f0ae218fa6fec03d1bf95a5e03d8243064200fc07881bf0eb2062c3b382d10d8e0e6c2c2802703c21c1c18a569580f60902b3ed6672d2a59f46ef5695833a3534b4a85492662374ab4ac8e507f2371ab49c2031b0d38f60178e3cad1f1eb4420557b809255eaafac4a52cad53c61078d0ea7530b4414d53018b1a57d26f5c29d067933666e983ff1bd5067666c965103394ac631085d89d171f3444b4e498b6a16cc6cd419d81161d643b58683033a151c0c5854d1c9139f601593aa9cdf007408a4d7d8a9615342da85b31af9396616881f29ca301249584e4981be10fa66cce491bd63364b33967b1b8e0ff46e94e4d8c5a1782724c4031ba539062c993009b3f164c0e54d7d9c924f846cf4d75893e595a6b8c6090fa9358e34b8d1b8956584a67ac6e929e1336666c8d7499e7152c2a685b50b66358c9f08d7099b333646be8d1b080237947328cf519e61ba472a4cf58eb21d9c3834cf39caa59e472885470a9615241eb8e31097633cc2888cf49c47152c2a685b50b66364c9f08e309c27215c20d4d8d8a9615342da85b31b1a4f847094e1f874a5a3c074879c9a3735f47118de50a96153468d802b1c3e3634716d3e107bd387e70f8e2d0dd2163c2da96949c7b01249d44e23880e33626cdc54b0a9a365c9f08e3c9a6f152c2a68da127c2393266ccd7d1cb25a4c7118de51d16163c3ac87672cf239bc3838e7d0dd25a342a5854d19b212ec72093e11b3634dcb4ac04904124ea266cc54b0a92153467983e319b15a4e0158d36ad23010c9f3568d8a9615342da85b31b364f847204d7d9aea4ae46be8e23080235f6b468e589aeb35d42008d7cad1f13a4b0a4e2387fa388ab46c4071c2d5a2e34b968981e20a7ab13c59f2c4d5a1e3cb885b089a112c2b283e30781111622287d48f3b21843ce56859d7a1bdab41c5470a9214d2b40c199031659e409b567f89421182472c19903164ae409b47d391ca1f4a72fc56d1cbd59f62a38549095614d2b3dc5a9280159e62519656acef152c2a4854d07e20fbc00e857f08d1500e18b836c882f151c2a48538882b105c20a9402aceb15242a683f107de003cb39c56f077559c63a28556acdf152c2a49358a99b02dca66566d8332062c09e566bacbe155a65dccbb2946338ab34c4df10de20bab33c199031604dab32c7830c9206a4b31d439071d59863c093ff2cbf5094338565d8f060e22a1cd4391049596e0d687850e2e14441ac959b2cb352b439d55efabde01aab2bc54b0a92595a230c69508c1595e0798462a6b30ebc9ac565585820732b29cd5327c2351ab28c5490a9a526e30783eea7f714c404c81a30eea0d7ca4d93faac9f1c940ab833aa9c315841d954af8ef21c5ca5754c3a9865382b26c1b106224cf210bc1bb042d592e29f85210d5e238cb24cebd0de9591e3c3870eac8b0c1c172536581ca)))) (q (q (ReplayFast.packedGroup 6 0x1d94b96c5fd0e1d263e4c5898f0b115cae091830b26195ca60de81bb2cf15c9e22a9390ae4b0c1c0fd540f835a1e14292940f2e470bdcacd57218196067ab7dc6b10efa5beab8fc1a7148d59263be86b30a3e5922b76c52506b25bb2b78c1ad06ae5bc2b8ec6b5020a1252b7dc551110a220c46088b30dea1d1c9cd4553adf6154ab8dc40b1f755c6603f8240829b0534b8bc85329295c5638b81472e271cecb88d46902d15c2eb858c4b2e1f1ad454c50738d6a41cab86c6b10d5e2de2b85c6b10d5e3082a74d4e92b1d5c2629586b50e815a9e1ac96a6ac9359242a856e791661dcc35796e6ae0f0c8411f570586c21dcc35886310a6205b4a348740ae071df42ac5701803a006406556ff825e0b9a7a4c4031e915bf61b296d0aa131c643bb9508acdb1df435895638a52547c1b29562a93b59b4a4e53d1a7a2155ab7dd3471a6d5be602595b52d1e0192b7bc2b11e155bd60c18506ade70634173479980ca1ea43cc56f18a4e5bb2b77c7852ddb503c41556eb8f021562b57d6af033d5ba62d98df8adcf14ac3a05349a69220828e7d2d11f37473c7d18f9707f63e6ab72c5a30b4a3ca2b71caf506ae2f8a79ccf531e72100c75555ef805e57bab70c3572d4d5b7e0ab814f08cd159e2b381caadbb00bc720804b260d5b6e09782e4a5b74b6cab056d9a4d23fb41fe923aadaf41a415791a4adab06941af838690ef21dc4104ec19d820abc786551d828e53eca8e4edf9dbe3b0c1578f0e82df5aec284416d82da05c40b756d38072072a745c53f1d1655aab68c5292a3e4d1c0b747c78eee1f1ab67c49f25295b369f0935304ed2a6e54d82ef15155b2e02b81f8ad932e341758b80ad8f14cc6be56c582ae0cf2b61c05b03ed5ace02b96b2acdb0304b3656c18716583c37b56bf8d6259242ac56bd8d9a3992b57c18f2d5e09dab5dc15706e15ae63ab87650e1d5ade3b986b10de95ad62178664ac170034b0556abad562fb41758bfead670b5c0fc56a5835a5a92af2c04b2bc95ac63cb83c6ad5f0c9c041949cad5b0c9c12156ab85de0be45f3566d80f609da462d66d11895aa60ca80dead4f4a94994882aad4b1e14a62882aad4706d499e56a18cc610fab4fc6eb25055a765ee86b118155a6e07b8468ad2f1d5c3b28706ad0b5a142ac569383be568ab46c42125a13af675e8558ad0718ac5fe5679817a09dab37c36517c559b6455866aacaf1ac417c91ba97df0d641a68beeaca72d541a38b52a47f060c0c780de9fdf48fc93583fd1fdd593607a829cac9718c45b0564588424d0273fc2b31cfd58961b38ad0851b03941465601958e0d7c5aa52e5802e09022b5c0350ad51fae01a92e485570aac3f5540b874a502aa7ad59329e9078e7eb81e2a773093c9dc41278b0a049a6dbc1a91b6d39963b98e64aa931444aa452e980724ba2a72c05729c957eeaab9156aad7069cab554778f0651daa3ec1a928f91f1e1a687c6abeb121c96c4e378b7e38da6cbc0f91b2d361e0d58d869a8f144c6a344618b261182af8c0352bf557ae2c893f4a9af0decaf55495816e535a0a6c14d292951060d494bea8570d9ca2054118356504228bc5172855238e29f88e2a6670dec999534d849e4d32aedc78f2679079609581e49c8300bc720552584125492ad1c1232c89561601e9624aae70d4cab9545d834a5172a9fc1b3108520ae3c2882aaa6f1294ad15523aa460d1c1af8934aa472774a87c353127150fe0098015279d50de0209436a69b01bc998c607044d4c0e24483b2a5b3166c1d951f789e20fd28f0d49d0479415e96181149cef1b84a874e698b7e17043b74e6589b6592a726c6cd0599392603d8077259910762ab8855083938f63c0862b2ac6547a71cc01d002203740534e378c1616842c44e2380aa067a0f2c1e505c937d605a84189b830af415490269b6f0e1c9a688d29b6336c415882af20ad36c681082c1231d36a66d491af058240aa6d4c2b1055e41c26d0d21b056245e26cdd3b5253607e26cbc19303223656a68829e91cb13644724d939b2610141fd91f69b27479c1ff91e09b1f3c1c1548f169b1b0d041a28b0e9b170d041a28b0a9b130a0c1614d8781664ad49ff48df8f0a237a6c1c0b50c9210726bec1b92a4535d604284f907e935c63c5964c8ce705040c786729a8f051c69b4d45834e05a269dc1ab2ae134de0d3816a91cb1df493343e58f2e1f541f29630851b1a2c146422591ca0892698c4ad2ccd34ae42d844c9a1312ecad84d0580f6095c9934225844a0ef42e983de9a03039415793c497672ecc26c8bb699eb1a542344cf38d2e58ba46dc6970d7d20fe00083b28fa756142264767916e159e9b388ca888b58c441f87de844b152c2a68dcd27c2361a0edc0f1022907662d592968393083c2c982b72bb6002473b41998b6a16cc3e9820f044a16cc2da81990ece0abc2d785b50b66076c6c785610ba60674b3381d9005e11120ccc199031604f40cc818b287e16cc2da85610b5e174c0ce96670392076401785671a6e4aa41688d8f088b236c3ef81cb048e111246dc5af0f5633d22b3c02f1afa599c7248d090ace1ba467988db1b1a1cbcb4684a92d0533ce2b08835105e1f843cd8e4d03951d9e2a5854d1a0908962d985b5044a366a230c20f039908962da85b308c2089469b44619a1216cc2da85610a9615243b38d012bea) (q (ReplayFast.packedGroup 6 0x1182af8c5992be15c9e36c9726adb71b84b6d56c38b9e5b0ab22c6132c891f0607387c09f7b5eec7de5261a45a3f841fe9260aff350bc37686ef22b13ec67b48fb0a55b5fcc956824b1f0948debea8487091240627b4c25304aa09347b44ff5a46e3fd4244846f20c95fde8a5820321095fd62d0863aab9b06342834ce78a36149c6735433810a13fc0ac5427807a573285cd0b92032123480450b98922123c8934b97828e05145cb4ecf9d9e083c10090b8a17f17240fa509f8f02509c3374f53a8665f0274ad09f1dcd081e75582071d293b4e85f8f53040e3b4a85fc211040a42fabf9c24d25595fc68ab97ef841e3be2bf6d7ed217e08047a957ed841e080c7694ca9ad524c32332c5c7084a199258ccb19195150760d7941cafd750cca2557e9974a2e2c1798bcaafcf06b40d38ad0a86750cca62506188e612149394f5f8916120c23890609e9b09441248f5e9d9f3b3c1018f4cafcb08047b257e3809e501abf0ce9504063aaa614d6270b3e00f46144be785fa0bd45f34ec584163b129e2c0e708fa4f12982c02f00c64c140e74f118b3a456a768c59325153b1ebf08ec7041a07fc7684ec79d8e3c42bf0c20b213f083c100909eafbf164c2cc859f24755f762e481f69d8f080c76357db8b6a080c6fc4ec38d121a2c7824eb9afb63adc75c847b1d855f6ebed849308fa3d0abedcf2908fe3c8abecd0cd049a4532bebd14f09264042bead127223e122c8044f1ba1123c6c77b5089841e08048445621841a3bda853c0112c413c6e10782031d893b268538f1b04063b22853c201041e429abe9cef3040242122a9c527034e154abe8cef3041e452a86dc34521b55f3e1389760a60f00bc98381cca103012c024908095371a8454d57cb8b320732654cca9164d4316be590c4af9b43441269156af97094c12490d2a18b43141269114a8731e0ca1c944caf932154a6a4ca999520d3c5fd50db828a58627d8cfb10496436abe3c013003e02b2be2d06108f64122be1c1470a263512be0c783071d5efe7bf911f07fa44daa62c7830cdd5096a12866ca8875314992542fa1fa452c375914ea6531e04a174bf1835a1e142ac9329288505963e5816496332fc458c834315e55ef6a19944a97e30d6c1a28bf0af770eac1d483deaf7308b40508262ae231c640a29710af6f1c5c0a3851d09d95c46b88873ca6d3547c9b4831eaf6b549c29c577d82a25df258ec34706be2c72b2bd6572f495ece22c853ca6930d649a49748ad7f20046c44ebd8efa5afa472c77d09b23af447257b1853a16149595777831a065404492b2900b201472652a783660c1c953550d8eda1dac30a82452eee01fc0cf481b86ee1b341778283112e203440d94359c9a49960bb831ca44706aca1a52218d5e136c290950c9f6f3f94201926491bb3edc91088dd0816101c9114e139c26209aa1ac0990a4e50d29a4c53126915ebeb0796b6af5b06f412f544f86ca2a2a44ac283112a204cab941dd809e0772973c811289d20169738804af571f0c4504c41816a02cc62057a986ca5d0abd3d60f24cd5e963058636af4706b42ac57a191661cdab76c1ad0f0a5bb2b78c7852de15e7e42a8556ad0b1df436584d92d095e761e58e769543048c9f24a9b81fa119a543ca8715362aaa543caa105f20bcc5434aa195422a62bcdc77708395e661ac835f14895b060d296c0953f1b2c54f56c186ae5b02bcbc0f3095d5e56009801f014d5e4e1e6805cabab0034aea5791850653e2a74c52929d15e3e1188088aeef020cbbb578d8efe0e2abc5cb2706a632a2bc4cfad23ea0ff48f257878b8e0f523fdc7fb2a495e163159548aefb5df428557838c565052bc0c69705395dfe3be877f199d5b063bf96c0aefb142422d853caef702ec02e5773805e4c221a0c3412ee5328636586cd19415de691982b122f95dde30a8244ad530614b5456578ada595abbad75b04315dce594835319551906b9886409b1b363458c836518c95d5e34b9756aee306f4131576f8f025d427decfbd0b8e0f7abb6c33904895dae0d396d0acaf15bc3324c5b8d96316ab24c3592cad324e0d2835719265d2258dc6cd2c910d061a08b11068a319a1a0c35706822c6abadc76d0ebe1dac3ab975aaed30cf41b64fef8c563fbabb3c61307e55d4e03c8077033d5abe3b6876b04e209ccb5752f98eda1dacba9971925f15d96006800f01955d8e07c832305315d8630a8240aebf03cc94a575d85065402badd3b503f55bf60d396fcac93136cb2452ed89b204749765759896212dc34a86beaeaf53bc25a575586e60ceaba1c7170a3a051cba152ed8a26051c97656bd83565af2ba9c615047d5c1604f9704aea3149c96f574f83a65582ba6c7570eca5762a0ed41d29015d2e091830726195d260d2835707155d1e0dd8214ad4f1484b5356e185f25b82b9cc1a506be0e1cb079738ae8b15e42bf8664ae8705a4a34d46927350b861ac8ae3068a2f62095c2e305c204ac0fb445588aa133ab89c52f2e255d06090930c918b1dec358862b118a1bca1a5c14506964deab9fc6152d295cf69af92ee8b7f16fc2ff54f9aae60d4c0a294f8ae7700bc9838e40ae731dcc35786f4ae6f005401080acae6b0d94574572f86265cbab99c4d917f15cc61d783ab099504be09782e725de53be0df83af0d42162245ec30129de077c45e572f8eae) (ReplayFast.packedGroup 6 0x34c0ba80d88d5b121424190188c4f1ab4313873690cf219c44158c18ef2051c28e9618ab2b02d4aca52c187f64b02c5ec747063960061b49374a5db1df497657ab8f1e0e5aa02d811280909ae321826aad6f02f4b3c92cd033e1984b6554258ada15e436253ffa84a4ffab2fc34d00a150d60579494a67f1e0499f526583fe08047734ec59d8a41ea80fc64b0f02597cab645f38aee15fc14f812a8bd317a42f985889edf160c2ba863e9b2f09247b74cc990125dc2662d01f23020abc8264a0788de121c7ef4a018b42252e4378636911f18ac3188c1a90df15dc2b785fe903715ec2b985fe901b15f42ba85fe9013160c2ba86368fff16042b986368f7f4bbc95747bd8bae13ba347ce772d865b6a334c2f906b21ac41614603a79e1a0a198c12307021dbc17383311b2d0586c008f5902c23dd22d8c67d0c790c6e25d95b4859700fc056417f81ce11fc344844e82f716a4ae141718082029a0a5c7e7044d05262c9820f1c82531c789405185de0a0c36687190ee61ac4932943502e21ffc45f88cf070e3624b5b86f30e761ce401c84850b1a14340bf88152ae60c7418d817902ee05ec0a4814b0c0e0934726881b1012203433485b10596083c10181070f761ef4437852509be180c3ea87950d1e12ec0284603929635f421b8a06859700e40e587df270a041a0bfc6b10e321dcc14182ef286a233c39c861f0e76143436688bf0de616342e987ff1b125adc2428039020249940b88387058a1b9440382cb1c9a540410185b5022e05fc08c881b0c8619a430197ab317a62fc447830d0f7d223e01c8cbd199e280466298c10eaa4e44a9384411992223c28e87d50f76041ac60c61f0d0562fe0d98136b17b62f46be831527795eae2428529020e5eac2ed58bd97922e94c5dc78f0d0505c6177828302e150d6401881128695afe1419573020a5afc40a58b981661ee2c5bc6bb0d721622c5ac3830cc21dbac59c69509421af2c58c09929f505460aa8150b15f15fc36254fba9f61ceac56c1b5072962ae37286beaf1b1ceca56978cb15352b41c658a78f121b02b0bc75527215636ac680392c2d62969d88142b14714f4abc58a182ae1c9419c589f86220e5ac4ece7508fa38a2c4dc6d52745583eb0786f2b1070eb42d39882b13321bc26f58979d02122c6bf588780860eea0a8c151004d6216c429886b12b5c9c2c4581fb03e1622c49c0992c31522e0ab948a8e3b1c743908588b1233a141e158758b3661d2c47c62b1c5162362e086d90b11622e020807d014d61b6c369872b11334bc2458d02b10f35ec2458e7ab10b120c2488d78b107183c2c458818a8a150403a860907d161fe3c39826b0fb12a40ed587b85821182c3cc80d059d61de24f93b6b0eb11ec1d9941930e715042a18689089161c626f804b10da1e5c1e1586f8a8614fc23984df30ca61b642d886cb0d73a14c325869ab96138cc33c8711079572e2a285432b9561962a0854301ce112ac31c6d52721618602583c280e71f9c039822902921e52231c4f508ce118c36c94e6b0bf00ac0325309805e02b40538247019a4c22c2dc7d930b5617642087970fc2616e44c8e410c5e3612c2cc52906be5042c2bc789277551be05b946eaddf06b4b774e918b4e3a449c1585587021b5c3b7585383a209f2a44c63329116146308863eac6f021cb1b584f8bda178c2c4529ba53607ea80fc2c10562407a7c9c2b11f254d9e9b381ceb09b0c441ce44d18dba134222bc3af08ae4f7aa90c3292a414d96804936521c1612ea68829ab09307e416c876eab571674ad5505dae1e289435889bca09741b482583f920b95c3e357970eb08f095c0555845a2a644e42018f808d331a7434c876e89a71b643b7869d09a5610e38193fcb08358cc96880c1259960fe2e281f8b07b1a4c348876eb0770ff47c358398e061b02c1bd15b0812449abd3c1a90efe5e9c1c7583583460d9c04b816ab06706a4c18c35d0719542e3bb85210d6a1c64a858550a83f02dca0f582f8ca2074c4695443835a510ac16c6d30da21622c15c6490cdd511e0d49446a3a30cfc9ba51c3a3a2475423d91c2836f06dc3c8933cb0530c2c97d58278daa1c1ac12c5f72c8d511ea2380d6ad271b5cb494285850a0b32ab6c7812ad9608e1f68428b0430c44a9f581f803e0fd2035c6d509a101a6035800100d160768a791550902449a087c649021d606e2e5876eb0331ac4c0a42ada29e0ab487458178f12157ac0aca990d6a2eea67ac4b719ea12c2bebc1a9071951be32894d528de09b2bead44701a948de91b97d72fa95186a3080d8a17342e4c09d12122aa124c80958118ada15dc31c57b1837e047c09197b0b01f450c891847d202920160d18367012e54720b9c61707dd05c60b9817110094996411881f100e204493282ccb01b3bd41ff8eeeae7b1d7c3a98682a5ef5cf497b580b8ea61d74383580982460b9ac03d4cd29aa51be42b87f6844b08946f2410f8f0651bc1c44109821e001408458058b4215dc30693610bfd5786af081c6acd71e040d3966a89df0f8c32487750c56146438b866b115e207442b84ef300705e420d580182be058c80357ff8b5218dabc5cad106a62e426c6cd8d2f155ff62498c28aff7448c7c183fd22754c0e0169302a9cb03d4a7244558db21152bbfc77b2efd52463289490abeb00c4afa4461805e))) (q (ReplayFast.packedGroup 6 0x3ace87882af203136a62788a9a9ad706c4a1d4d6984661fae391833c8bdb01242f6444780960e9c3cb8795088e56d23dfc7bf27c11f4675a95b4801711cc0054625860e5772300c1af087d17b610280668ad71274c6f417387ea05ccb1c44f78c2e13dc1fa444f8bda60b20b9d63702860fc208dc08108460fc2075d68f1be5034627b8172819f07e49d08053259900ce20490e1089e00cc20183dd019e408c8cb8f0323264ae48cc86e904aa0522067c3dd089e00cc2b5902b1d66409c2c680cf0c024092067c44f009600ac2c68033081640a46b58d690746110427896371ffe0954107806f0c0e5b74c2d985d0f2a034406780732b6a046c07587d08ad70f7422783bd0806102c95c80430ad646b478491a923461654127919d094603cc1dd857131d515ae95c83dd089e0ef4a0084a90ada162c2b785712c3e15ac3f58f0b234a46bc01a804b097611c4344862503fa0804105909122ce5acc2668da90f4e63bc59a4da98f2e216c1e184490faf104c27383ee8c4b00d468e95f08ad70f7422783a3080616cc2b58625234e3c1c8c28689041e021cc2d930121a918961278f0f0c03083cc2e831a849f12ec2d983a30dd211c4344824f00120f1c3cb883911324ac43eb456b9e0a09540a491a10dd2466a227c033089e16341eb8f012042461c95c918f0dd209541078e410fb61e6c31585e0889f0f741eb918a806700cc1eb90e2877f1a24ad5424f8d1216cc2ca84bb0dd21134b1d885c8067093c227803309360e8c23592eb0fb21f6c42d879b0c4a1fac07386890ad618041df844c8fd70f748cf46258b2a0e8c2d986012c7a466a300c5950d121892127c44f0066126c253846b234e46840058f0e8067113c2058033235a128478491a331c24672019c40b1e12102c0198403232a021c86b824f089e11ac3f54033889e11ac201840b1b521804019849b094246548d6861b21ae093c1eb91890fd7012c2ca98908067439c30080330fd6012c227846b0816468c253856b234d1fae01983d7230d00ce300844f08161facc70400b81ce0e9c019800ab1c3039c1d3846b00660f5cc71800b809612ecc708565078e21043e187ad0016041c0468062b1c74624253918e8fd7039c227846b0fd563860738033009612ec22698f110c91f4e1d3804b0976002c432844c8c03113c2058da91e12126c253860108d63c147878f07074e039c2ca868907ae0f747808f0b097616cc3e94da9889e102c6d498e11e12126c78258e19b52113cc70849b21cd638620584031b52113c2359195233a0fcc25098e5083e16548c4804b04aa624616092eb22ef4c143ef8099270a04226d4c44f08d6100c20580e71b5246541fa83f309ce104c20f8f092312468c02584bb22ed36a6073844f08d6100c253989107ba0f5c7878f071e063c2c780868907e616cc25d84131b521132c48c44f094e11ac12a98e1270e0f748d75177b122112a2b5c0e7074e00cc16092eb012315ac04887d89b53638c42e444f8806102c8bb844f0022038400e83bb0ade16ac2d28da9230a639424587eb85821faac72d19923ee46b26d4c44f00220eec2d2856f003a45dc2018da9230b639c8d24da9889e00448bb83bb0b4a16ac07080331b5211cc8c24da9820263846d487ea889f6394c76844f22ee04041ee98e1233e039c3f58da931e716ac36258f18f861eb408398ef8132018ac76d8ed089e45dc20193ad31ba12e4c7858ed889e45dc20591a331da46749d684b931dd63b6c7784bb07ae4622c72c44f0806102cc7998ed22ee00cc8cd8255074e039cc7283d71c82461c02596dd31eb1f640478794b1db464cc6e91a2b1d716349d684b931d66374c7658eb8b1a63aac79c44f22ee00cc201840b08e646149d684b931de6374c78c59907ba0f5c8cb98ebb1d6460ac77c59907ba0f5c8d498eda31263ae107985d2b69461612a83dd07ae467c8c298e99c82083c68e444fa2ee100c205857f0ae20eec00798e9089e122c23983d731da0f741fa98eb235213c48cf58eda3221a548cc58eb8afe0fcc1fa841331d61a5427891acb1d716348c2820f30ba58c2c74c40331ca639e2c683d7230e464c10783f330ba104cb1858e587ba4692227c5710776003c2bf868522ee100c20598e507ba0f5c8d49197231647dc1f983f50096467c20984e701ce12ecc48844eb1cb45dcc70c58d00660954720820f0fbe57bc9c287ab0132019c0048106a2ef0404201840b22ee3c2478183dd07ae3c2c7808f070b6663842d598c3001e0044c6f8f0501ce12ec36286850afe11341f9885d0826638e41c83c0b1c3166476f8f0f25fa1ba43ed963b8f3658ea8bbcf091e0645dcc6180111e0e11cc78298df8d2a63762788466a2ef3c3c2458f06a03b0ac415f82c1203940b681682af057a45da816d03f055240b2c14c6d73051636e29188dea8c306a41ad809728c16366186957e98d3068c04c8c68b1af0d943588740a5cf14c4a3598d50c3e1f149738260a89b0d14a2658d5828a0d4c0b5551d8a3a5472c4fc78b313d62be2b798aeadbb083cb6e58d3894e1b02addd5bb06b20d3458a58d18b4219f431b58cf89e254dac66c70304295366112983c8a97152ca6c58cba2ba2a62c64c7752791631e2b88636b18b169c31d5619813e5862c61c4a70e2316ac1dd44c989920f520bac59d0e2103661b8839a81a7) (q (ReplayFast.packedGroup 6 0x14342c280251ae20a7c144831f13b626bc4e687730d621c641a998b0863f06c418181232dfe0b8a144c025075a0ebc0a08147028a27a44e6850b0606048ca8b405181920a245f2801b0af60eb41d782c506f201440a08147028a27a44f1850b1ae21c4c3a9875f136627cca3693eb06ca1dcc366939b05de1ac40fc88d5119e09e4460889104b21bcc32485d327da27c2144c3ab075e150c2a2962b141d01465f281a30f4a22346b88289022e047418f8d7112360d4c1cf80512a3e271a1cfd51f14750c7e1d583af099a279a144c5850ae61afc1bc87a303021f1440c828913660d949bd816913ca04049e1428991b20de40648269073e1c641a998d5063e55cc141828913722a643b986cd2b1e4cdc44b864f27711e961bc8be503461e9408b811d1ae2244c4df89e72cbe28b248dcd71023a045c9ba833f122626fc4f380511459244e1d583af0999241e4df87c713cd23fe06c88ff013203244c380b5034616142b985810af654c44c7843713261924c6448ff81b2008400a80a5012e15cc2c083a9075a3dec7bb863f07f63e1247dc20f2fc923ce3e48d4681b3036448b84370192241c47d88ed002a23cc9ba833f1236161401285730b0218b44898639121623dc08a86c5020a41ca47dc0d9122e4dd419f839d05d210dc48d80c9120e2f9447688ff11ee244c48586b52d7e0c0c47d49138a66515448940d991da03645f288ff0f8e23da06ccd3712361e3c0108581141a090ca11818701b1283650688832a3e23b2506c8ed11e637d41d783ad2916244c0a3850d268a283269bcd371ae2247a6fac36111ed34de3c0850d11da069c06489070aae2224324854507560ebc69b88ff06ee1c6444986cd0d9623ecaa5890e9a6f23b45f288f3075e0eb4a458913028e1e0428681a70aae220c9a288f70a1a0d84506c09f1a6d062e04a818b141a63bc506878f27d635c448f8a0d086e245c2c280250ae60eb41d7833f1bea522c489864d11da23dc14e86bf034e1ac4ba182af235937d619f88fb11fe014447b4a0d819235f421f49638d7e12ba461c1ab2651214e1d483ad075e42e489f9155228e13a450e418b812a008400a80a7031521363a9839a90933e4c7f54673a1d60ac48aa418bb1f6213430f85730b0218fc3ff8be50cb210dc0c5833f04b219cca11818f2a0a21220c5c78f0cb22f941c18585003616042bd94cf2f56060c0c3818b2a0a4b7439398488ce7068c33989ed2a92214c4f481412a0919ce0648673142a21d638c98908ce7051404c81a3075a214c298840d0e323f543e283e3102228c4339950490a71ddc911484db1f652343ff4849929a24bc49b894703565df2326c64d0a3a14a4518464d929a14444a344eb89d614bc2948a2089d72504290894c881f516c42988c2812b0254501843712c5103604c98d4812b1ddc48199070a1a06ac206809513fa155c4419345075e0eb4a4589df0a1a635449d440db216240a04ad9070a1a240c0d5854f019227dc05a839f09ce0f8c506861f1092103c20680950a6a1ddcab8871708d62204441885110ea22cc6fa841b09d61cdc2db864d0d12166c6fd48499092213442888872ce2106a506c0c913ee641c28689030356258c05a8a0d0aae64344404a0d8ee21df49f685f71419643606489f707c6214443a841b0e92230c49d59098042005405359078042005405383a9075a530ab89c1050d6a5c4ac81c9fd136e0d946a34963b206258c06489f714121924481990732126434457862b0cdd643605a87b501aa642e04c893ab213068c49d59078ef62834c82c5fd2f75640e504877503fa03244fb864907520eac1d683af32060f7c2e9881b0c5613bc338985713fa229c286948b116624ec4ef958f86a6563ac81c43f0193198c1d583ad019210a2c80c5850ae61b12b98c6d52e6163fe936922d08f649f2c7ec3ab075e58aac7dc3a9075a2372c7cd56f292e5332965c0c92595178e2b685790bc6180ac3fc5f730fd50ee185943ab1ef18ac84f58f186be56eac77c1b10f1e0c0c99e51f987fa47e227ec76f09fa6392bdad7b50a7963b62d3968eb1d708ac9af58e7883e58cac72c69908cd5aeeb5d832b26f9638e18193ccaf1f054cbc758e1959e597c56658df834e144c9e84b378a1e149c28f8b36b12b521429c58918a52069ca0a485596d221545cf585d8c320ca4122485590aa5242c2dc60b0c1a1dbab90d7532e413fee2b68ffaa933167ca4c5827879e04be370812eaefb0d34aa45027a0d60ac4813570385720ad490356ff8eaa4cf2b4fcb7f09b62de2b47cfd70b1218449664e4b8ade392ab1ed52107261dba11cc2390cba5112b1dcba721af0be45c041298252435ab1cc36d04cd587e1b680a704cd53ae34a8466a93300f4a4c83b2a7035a7c93f503fa9d64e0481a8487207d4e06244848b23d94c06a8192d0a563136c26a8bc0a35f470423891c8a34b413424190489fb7281c7ed847b1fc9467e2e586d507a9467629e8539232f13c425a5195aefa14e28c9c3ab079e62528c3c0bf01720fca22fc3ab079e04a4267845f0b11461652d82f314ad459e133807b04c1038e0718d168f8311cc3e04dfd8b3e37f2873c0bd04f9435e36a84cea1ab171478250918c5e149c84f502985ea3162811d8b7304d3ffe0d597029e0b048cb654f03a7020422780c25304a23e1275ac6e12dfd) (ReplayFast.packedGroup 6 0xebc8f784bb23e504e61f1939e81b363f43f489b3067e161401285730632246c50d80d9144a1b14401829d061604e2401c90b058227c206cc9b30632286c37284d91442417421b85730b0a1b0c01283af13e20a74953881b01b227dc25d9276863316142b983190dca200c35f93c290070c643f483a9075a12ac401894309b2253421b87ff12a21ac47f748038fd2009425583190b0a006c2bd8803070a014499081fb053a2354186897913e2425446c896892f31fa4358831891b3080477248d58b0a009414e83a9075a235437689de91ab1614012829d22d627c417789d29007040419f809505f21dfc0d2838b104620043344319867e14341d683af06320ba446a810111b20254401830b12aa5b5441387cb27ae249c4f9948b1469200e46c809502020ba419f850d1006250c0d28979268a20841c34979875a0ebc9eb892713ce522c5134803812a0cfc28683ad075e200ca808933034a0e1c41387cb27ae249c4e6948b13ad200e04a833f1006207c3bc8388924f06940a3816891b3161400d857b070a0c34181831100a225e40fc86c713b626b40e9907891ab0c6417485850ae64f0c35f892727b623541888095136e289c4eb95011006207cb6a894691ab0c649e186a50b0a15cc35f892727b60ba419f8311012a278c28689b911aa236440388292a025b544a149e38a1a26e446c88292daa24ca4dcc7170ef21cea4dbc3ad075e522c1b64927a78616142b986bf004a249a18cc7e90b0a00941d683af136e0a7414f948b063228b436b89b9287606cc29c49b9895655dc29c43198756278c18c89b913fa280c1fe8f99056e3d6a501c3ab075a413c15b91ca93fb0ea41d591bd056e41024dcc4bb13720ea41d683af056e3d7482283fd20b1278e1d483ad075e278c4fb84bb24be3f7c4fcc3fd245527de1d483ab075a49147e783fd2435278e1d483ab075a278c15c91cb1f320ff48de49e389760ae44dcc3a9075a0ebc8e68f9d07fa47024dbc7e907560ebc4f189b9095627c415c89b693e30eac1d791a10976463a4f4d1991f2a0ff48c049e38fd228b49ed89d307520eb46b8809505d6277e8af8f8907fa458a4dcc3ab075e242c15b89b7a2c212ec8b2490b87560ebc81284bb20411fa63f4890b31fa26fa485c33f0b0a00940108015075a0ebc485892f053a0a7cbd8948b138604044db814727ca4c844e380950f0a637a4dbc3a907560c2c18383df1532206c26c8437138d242e1d683af121626dc25d89de936f0eac1d689b72305242e1d483ab075e45ec25d91788fd326e44d987e8827314340918139035e06cc0d8890b1442504404a49b98b0a00942b983190d7e26e414e830b027526e62c2857307520eb41d786bf2e6226fc4dc84bb22f6277e7c783fd232126e61d483ab075a460c8bc89b787fa3e324d9c46b135f00941d48015075e26bc08a8ff4935f11acc80419383261dba3f4d3c313790c66255891a851f03a418c828f0fd24e2a228c5430a8211424cfc5990c0a559c0e74993857e0af4835498f8f164daa4c3d89f012923feaa288ff243e100c7dd49659ae20252481d2611206487c2008fba9277615c35f492786160a7248dc025002a045247fc3fb11fd244e028824092070fe42038fd291ff10247e943978f160e5a3d1c3ab07521e8c1ef48bd8b3e072a3d1c5810f4663448a648198c96192450c80c913591e8e1d483ad223e0fec89b4555a5fe0eca28bc75d0ea61c2a25ec2b1185110d6091830b27c907762de81dc881b187cbf9414d8a1e053204ac09512750c7e25e84ec831714a40d3877709aa145ca5b8554812b02543ff831f031610f4481418b875e0eb418f80950ffe10c44fb818b2916277c028899f016e14c40d1809928be103218fc0950ffe187c29883ad075e280c40c8777034e10d4481809928d6155c4ef888329164d14c814095812a1e8c40c831f086a282240cca03034e1ddc2988051133e0eb41d789f70aae22044418851268a22cca4a94d513fa522c4ef98d50806563a3d1c0951406069c3bb853100420ea400a83ad075e240c05388dd0aae14e4441948b268a10344ef431f80a2267ca47842f1205062e4fe853100a2267c1f19717273d025604a843714110256028899f291e10e4481405180a202544db8051012a24ec1d783ad0316522c4fe81470e2e0c7c501877706ca069cb8989f90a3a4f44a5d81010d4a4f0a18fc051087a014404a83af075a062ca4589fd12760d9406489f728aa28220c5c18b087201420c5c051012a277c49d87c7140502562c28025012a2f9414f80bd003615ec18f818b03f259e413e875726d6095c98b418b817a51b4c6c94810eae095ca2240d992ca288c2eb8a24812b5cdc98b4051812a062c02887a301b11f1680e902c8f4b1814bf147a38f460b1400d857b0f4a07e44918d7110363c6a3d2c30d125e14341ce894d075e06c499e830f072a1d544aa833f05de5bec26c939112851e8e16287a3291a248a3d1c01b0af607f40fc92dd125e10dc4a68187299e0cfcaed82e9032a14346b889552df60eac1d784d9099a250a06cc05101b20252327c7b3110e155a1cfc2d903f10a260d5909e81b316140128933125e22f449180d917ca0a7c18f40d98382249a028c095031623fc5f280d90192014405a89e31ae20a244dc965f1431014647f8be501b2143402882898346))))) (q (q (q (ReplayFast.packedGroup 6 0x1af450d84af09621a9408089bf103228a40d388d50a521ddc1b29715144e522c4f3968b29f24f6c14189d291ab1af450d881b875e006c1d484af0b0a15cc35f4819875e006c1d484af0b0a15cc49d46bd9286006c2c28573075a0ebc2358819145235f40d9855f012a605c3b88753034a28b428186bd144e0d7c29786af20c25c5240cc46b1286009400a85230fd3045400d83a9075e15ee949904908e6489a06cc6492fd50086236904480372354c7e88d901b2241c00d8a390192008451d86cb11ee5eec2e9881b2e96271c4ec82ef118900860108015014e64144b780c92f765cac2e989d91ae202543c182f10ce222c441497c1034a253200dc90731fa236426c801b147a64144e589731ae21fa200dd8fd11b2136406c857b10321e0428699092f76036c2e98d710036025433881ad267e22ba40cd8fd11b213644aa457bb1fa236426c80d90a1a008400a80a72f76036c2e9966b003710bc00d857b0c861924325881913426414b9581f904f9241e21d88f7b2120362476d0f521f20fec88148d991aa28a44a183ad075e14e4a45890691ab036401080150872029a3ffc35f294516068d7848708de474a147c68d051d10ce255813a87570c4c09d40d981b20a9c2b985810c6e0ea41d5843307bd1fa6a0780948867036433e82a687d30cfc1f443bf86ea0dec02889a88633099c131836904890c163c18670819319243258a15019226a2153c3a907560ebc18282a7077e100c2198fb8860b0eac1d78319060a0ff47ee84bb1f9910ce25d8fb4877f0ea41d583ad075e0efa153c40907f60a9a18cc3a907560ebc91484bb24310a9e1d583ad075e3f1425d8fd081b363f406c89af1435036618c833f01b228b4153894314521dcc28683ad075e069c29c948b13ce051438c9223121e10eca0a862b14550a9e3b9833f0a1a14cc4a18a270e2e051c153890f03460264a7d86b1137d0a9e21e8a2b28aa10cc50740d986320cfc28680d9145214cc4a18a27123e051c50783e328aa4e7c515887d087a1f34ac5890e81b3036418c8d71012a06b419f8281137e26dc51387e9054e0accacd882712861f2cbe147e9944e596c9ed82eb13a50c6618c894301b20a0451685850ae60ea41d689bf0d7e0d943588f8b23da15a61fe91fc8633250c06c850d313e025414089bf06324f6c4e943198ef20d7c1d683af05060bac4f396d52916209c4108a270f9622cc38b892705661cea0add48b0a710366c7e815b01b2250a0bad20108de47b206cc0d902b605d42b483188e570ea41d585f707bd15a64a684d902ba25520bac1750ad2135c4a0456982ea16142b98569144a1af439588d52e1e23622b4c31902ea0eb41d7853b313e522c04a8347126d0c161d583ad075e0c120bac53302ea251a182d25d0976490a0bac7170632150c1d6815d12aa1b2c3b9843712a21ffc3158439085623b449f80b50c920f8ca2d8e5d294d0576c4f809506b224ba0adc17501b20c64182815b02ea135c1b2815d013210e447b430582b605d426c80d90fd2246a0bac15b31fa0c1451484db0efa286c51481a70a1a0eb41d785392916279ca7c83532ae61c640ba4305860a10e44874305886e28aca4793fb00a226920add8fd01b20eb40ad8569145a0c1450d8533144e244c48f8a0f07c651547d48a2b013210f4487491f819210cc21889a5121e523c515491386ca26fa182c30507d30d7c4c3430588d600941d48015060a0fa408a903492175aa409e48d987520eb41d789f924bd23561d483ab08de11c425d921a8e570ea41d78a071f7211c47e145698ad2056c06c835f00a202543c881b9313e26b4a67936b147a523c48f456981b20c621f4c025002a0ebc235872a82b763f406c815b07d215a418cc31911b22352395c30508de045481b4569875a0ebc3958a25313e02541a2856913c91cae1d683af09aa28ecc4f8095068a15a44f643e98a1a0eb41d78a1b145a28a4c4f809507d20d144f38569a91614da1f4d89f012a1e1418283e9144e10560a398de87d3069c1d683af2916279c0a293d0860b0ea41d784730912478a0add8fd0a1a0eb41d787e902b628a451381a72916279c38c95730eee0d4ca7c81759022040446793c30d4a1cea0adc7e908d603641d583af1236056c46a815d02ea12ec15f82bd1f9e12ac7ad4175857e0af47ef84ab1eb90576010858107520ebc0ae84bb1f7230a4123835b049201441208f6c82bb00842c083a907563ed46148249048e0d6c4898f6a82b711ac1d483ab075a0ebc4b4815d02b60c140ba83bfa43a12ec9094305875a0ebc18284bb20b20afc255925e860b0eac1d6904f057e12ac922415b82ba11ac2c2802507520eac1d683af02b612ec1df84ab12164104128859f284e0d5c15a829d053e0254182902e877f12ec23583a907560ff490d82bf04a200d41df415b88d60ea41d583af12f212ac0ad924b242a0afc0bac2511851056e0ad81a70a8612fc260877706ca0d9c1fe807107520ebc70c922b006a1cac0ba95ab0fb215a441b841507d125e60ae8585004a0ea41d683af121641141288c2906ae0ad414e829f012a40c4182d48b060a28d24b4c31911b30ff41d483ab075e236248dc3a907560eb41d78a31291627b41a9831911aa0ff446cd1e30976477a46ac3ab075e3e9c25d8faa900702646c347e989ce14e218cc3ab075a) (ReplayFast.packedGroup 6 0x52c2467c92d002a06ec0de81bf066e1c4c46c83510b0e15d42c1857d119e42a429890a5124627ec31b8539303e428c1f1843113e9248e0d294b0919f06ec1a8831711b206fc0de83370e2641d4847960d0733260c4ab8989124a0bc428e81a53182248ca578035056216749b38fc086a306fc0de88cf12c663644d9895706a20cdc3a9839886a3233c4b189b309da26bcc6c895703a606fc0dd898106a225f4141908e935f15d42c188cf18fa258c31c89ad135d26ce2ba8583119e31f44b18639136526de0df81bb037a0cdc19a875d2de526ce0de90c4935f06f4862897e919f636446749ab8d62445a4acc1452e25233e4678958932b187c045826492b34dd44d584ed0aea160c0de89590c7243144ab88f113221ddc0d593352a3e24924acc78f12b20e644ab4959932a25624d6c1bf0376638a4cac351037e007c0dd81bd00260cdc19a80a50eba06347a682e709da26b41b381d312610e662768587037e15d40dd81b1313e0e644ca86bf12fa0c0c358897f03a6425415490aa935b255c1b38920935726ac4e28365129126ae4ac88cf131526a61008ee892b3091c00f8013014a25621a8c9a912fa0d444d849a9869a0d8c4c049a7824a01aa4d2c1bb1e35268e3c08649283655ba4d0d4ab12ad267631c92ac93371de4c194999816a511a4cbc2fd0bae205247dc8fb2fc103660d480d892f7192405a98c892530cfc4cb89290132068c4bd8a11318227d24cbc90512225154475497b8c9202d4aca80d513f6537c3d74929927a251449c8649016a0f8c0d48e13289513b60de81bb09da09dcac980b10c864dbcb949795101233249568991124a4fdc478440f87c6103a276c92909da5f1a494c92909da25ec0de92ac92b306f4a9d49299ede13b64ac899d037a24a40d284ed0ef20d7c12f89870116269c46c92e71335261e0de826104be187c045951c89db24a44ac899706da13b446c89a692f34834158917289db25644ce81a512f220844598827103a1f2c411880713420d7c0dd81470a3a1c5c4c3939b02d213b44d582b3088260a4c3189992a02268a4d0c959133a06ec17c82eb135660a44cc49878a3a26e24bcc959133a0d640df81bb070e0ba417593cd133125ce2948e3c92df022cbb849698a4e528a4acc1bf03762564c71899892b335c44ac4965901a3b1a4acc9ab12b2266cb2f899692c706f463e880904c10b36c5e82cc909b0cd40c1884d066d25660df81bd12c60cd419b81830ea60e644b28929132e0d942c385750376627c18686bf12b242ac1008f1e92cb265c35883111355258e1b4897b037a5f1c7b792ac91b3055c46c494786221b023a0c5d7128d1cfe3a087430e7d2556980967892a329a453084d914c9253619c83350c325a524a3c1ad0c9220524a1c07d28f5250625393e6927f19dc33f983c92772ef45d949378b6a164c10185dc8f3f00ec3cf4933a0221ab4809492f8c5625c2495c20325d1249e36985d08f3f1e7c1d949238ef259641c4491fa8f64fba48dd2a3222d245e7618f0f0d1a3d0a489c2b12b55243e2438471244d241e241848108da48aa0b0c161215923de1a9958291b306fc0de8725067923560d281a31201233ebca97ac912b14f4282485386b20d7c584481b9ef6446c204913c902b1e0cb31480f8b4218da3f4c78727d91e8e3c395d88e571e14a2146bd84ae5482326c64b286a53121a5c523069516162fe821c8ae7025c1118f668aa3499476244eb901e1f6a1f4c7892e590b9636b82e4877f1df42a843afa2a64b0489c43ad828e146c1ad96188753364c8fd91eb07f2482a18fd0c3049a440a153c35905f220aa064c40301a90256861824b1ee5014642b881d07c6600ca2b402586a64f5200ac0150f45006ebd08882802b63f400d83a9075e01441539857129a005425784b10d4a04044e38365019228e4012864d146202543e588d71372259204ac1470f0e249c0b4809503460c44b518916804b014400d82a730ae032451c8015129a271c1b283af075212c408084af0d4a161401283ad2916140c4f6829f27b627641419573102a20046c482e905da4e542fc896e8193014400d82a730ae271c1df894d0d7a150c2c28025075a0ebc0648775063e522c28189ed053e1c4c9ed89d90d9e225218fc05100360a9cc2b80150eea03244a689c706ca0ebc1d484af0d4a0efc35e85430c9a28c40a387172726235c467881d063e224200ac015004a014400d82a730ae288427587e8854f006c2c280250ae6005440d86c3022a41749c6950510a5014635e801b0b0a15cc1d483af09aa1364028896314490576176974e80a31af426a801b07520eb41d782a71282641425784b112461a94080892f02ba0fa4028809512564f74188982912660bb40e9909d21360fe484c43e9875a0ebc0d6972305ee208cb2d8801128e0b0ca458281126e4f6c141893282bb0cfc0ae42a787d20a9c00d83af07521cac25786a50962040440cc513034e1ddcb8a472b854e069c35e84d50e565e1451142a7834e2064153878512c9206635e84d500360ea41d683af095e2874a45850313ca145c188830b012a26f4acb89d0854f1a9400d85850ae60ea41d786c509620404153852910310a9e0d386bd13865b44ab1808b0c3e0a9a40cc1010d4a0eb41d795050a0605043898d450f96235c39d46bd80360ea41d683af1286)) (q (ReplayFast.packedGroup 6 0x130611185bb042e0cfc475891511fa2364488814711ea0aee3bb94bb0582637a155c8d91222144c0a38217067e0da448088f50f0a5bbca5d82bb31bd088e2dd822311d6130448a422384460aac00f80130d0e1f941c28e13042e0cfc30f85730f6222cc38c87770a4a1cf22b9c1ab09da02cc06b80d50f9202642b947c983761f223f2c31706da085a3e4c67d21111c6e27680b3042e0cfc1758387104e1ed44b780d48d0f16ec34389488ae724e4a46892089831f1c47a42238ae616ec10b833f09da23ac482891511e2069c0a28223300e53341f087f70fe6222442b94d710265244a5487430e261c6c2ab85591222143429184c10a062424229890c8ae716ec27685731426262c4a482230346025ca669497297d15ce00f8013014a0aac3e484ed037a24f42b989848f93085c18b836b09da1f2449287e50fee507ca46895703a626b44bf47e58f6a0264ab747c989da088c04d98f883bb085c19f84ed13fe284c3bc947d2fae209c40f87b510ae1fc443d9491283e00ac10081dd1a7e1f923d2c525294516ee21b82ab942e24644a782ab0b7627bc343c099034613b405980d50f624d1429898d48b77068c10b84ed11b20da45198991028e147404b98350f9252fa155c9c91232253c0d184ed0ca215144748217067e0dec1b68a0511b21de41558a3328fa209c40f88210e2e147404680930f96207442b87f11166224439d873d02064cdca2c9491283e16ec34387a49c27029cbb849c181ca57822dcc4ed0ca2151449681a3042e0cfc1bd837306da26d4123831711b21de4a2e89c1104e207c41087170a3a52bc40e88570fe22244459873b0b2a5164a4894cd0b721a1ca054dfb93b604da6fac5a30d89364e02c8e229b1317c42f38588900b14744024d878f0251426b5c0992671351e3ba86b105f21ce4a56965c9a8b055c392957908ca0ce269bc09728f11ebe043861b04811d1606a874529ba1eba673c0c7004d31f60d5922092b31c644ac4bbd828e505c43b96d49767168c25286950e061b0a000c0010012042a3e7c7cf078928f62be85c50b860174013432b86560db2199c71d0666056251dc7590eae074444d819f253a048c4ed8e4903f528e69a0948a80a314643248050946b069c8484a318eca1d5c3844a2d893e4eba515c5330abe0614a934a298a4a63da513c69509424eb22f0c5c50376168c37f92e1307a18642c445df8bc215842ef4a25805a019a2e3c5c73035288e17c97af2b35005600a968e94430054c7645e3802a178a50ec0152a0d113e00a844e9437005481145e9802a17a250cc015316d1c7600a871c942b0054c464603802a180a0a8c01502a1284600a982c941f0054c274a0d802a5222505c0152971282600a9776940f005471b4a03802a53d24fec0152ae9078e00a81e293f30054a9449f7802a4c8a4f9c0151fad27c600a948693db0054a7f49e7802a4a324f2c015279d278e00a92f093bf005498949db802a4aca013c015004d162600a858893b30d7cb6a94ad0e7d1cde28c86490c561dd438b805111ae1cda166c823103e201c40882cc93af1a74279846893ab00549708619316d248e0dd89231e35244e01c868b8d16244a4e9c6b50a421cea0c9c191032526ce0d389b2935f15c44d7434b834e0d2a3a0c2fd0e81243e241890e8273146409c43058c960c124e8c38531e1273e1af98c0939b226ca6c428582320a124d4d6af1351049e2c38126917b00f445e45cb8f0a5e8a264c5cb0991272e1818d6a938f06a4be046bd80f61af24e1c01504d213b49ef49bf86a65c424dec779269126de0d393d093671ddca7449af8af25d5a4d5c2e92ff126a630a92f8932b0be4b604987841e5cea093c6db024d260e2968ce692c7122c8304953818e5e4a498c1432d99248e2c385750e061afa304c2491ecd085e10b8247037a3dbc86245f98c1214a42fc4609928a14444a445f98a3a28ba1a8c7771d150aae3bc97d728ba23aa10bc21706a20aac1af892485570aac1a886090626161c2ba897d0d7e17e488b4609ae8e0aaa1a8c217055606ec1a882148bf306fc95143518ef20ba4bd6808b06a217e40d289870c12270446c92e7136118260de8261037e4a8c3bc861f269117e61a88313125a161c2ba86bf1356254a1a8c35906be24b210bc2ab06a2260c3048217062617e210bc1bd04c2085c2fcc351136a161c2ba8a0b0d7e26aa10bc5750b06085c2fc86368c130d4449c836513690aae1a882ab0c122774a87835112462582304c2ab06a206ec3049523119d248e0dd88cf935241f2304c2ab12ae257cbd6808b0ef224840d292e6887b0ffc79242eda56a155a155c35105da0aac49c835912590e6621b8538855713b41a881bd05da0e644db88cf03a623641af8365130627ec28e893104be23640dd82ab210e15d42c186370a7210f4bca42ab91b20c5c0df8575037606f484990772176248c859860900ea4e2c15587e71ff21f64a009627215d24c61a8835f130606f4b064923802a161c2ba85830afa607a467c9cf06be24c21ccc96106be2482176c35109da0e6417681d312c6255a1ccc1bf037a0cdc38989b711b2273c4bf89d51262069428e892285db06ec0df908f037a41d419b8713136e236418b83510732258c46782ed0562425c85583150e063b224b1c8d912c225ac4908779034a261a491d8c1132a) (q (ReplayFast.packedGroup 6 0x141a4ffc4a52c2127ee0ab833b06724b44a77948a93ef19e4340876e8e7332645b88a9905e62dd20ccc1990e7127d60cc8d928bc306642f045c78332171a49fc199127d27560cc89d493df0664c2549eb83325c824f0c19930b513f60cc84fc93bb0664c7249c9833258f24e2c1992d6d26c60cc98b48663066419844d38332134a4d6c1991b2926860cc97528d33066434c499d833260f24c8c199253526260cc9804930b0664c2a49818332415a4bfc1991b3525f60cc8e6892df0664a684965833227da07bc19901ed255e0cc94d2929f06649954275833209d24a4c199276925160cc9360927b0664970493983324bd249ac199263d24b60cc92d492530664969491d83324b0a3b7c1990edd067e0cc819e9233082cb104817902e2eea48ac1450e3253ea488c1990d325a6a486ca110e15093e2c7824e92131f6c3cd8d84920b136c26b8c869203320426c8c7e91fb15c42ff48f9805e37e247ac4d9153123ce01782012af523c62cd8e7e91df1eb451244178af21b0a0ccc199082e377a475c02f2aca4d5447348e988de5262473c02f0092080403348e1806e0eca46ac2132739224600e8242902f4ac45e548139a42345a401c5c307a91fce25d854d1d0a56c23b5c31106d9041e0338d21020d1d6601d8f028a9b12ec987454796720f9e59a84d9167908960d684d90d96288a0cec57f0ae218ea0ccc5470a9a06640ce82250eb20f9c70b843f07b603347188d251caa012c018848100c61eb441a95648eb30fe46e383e787ba08960ce8dd307f2371c11283d71b9908966878759033a374c6f281990ed60894b3e967f005a082402583a50a8e153421f80cd00ca1e9c3cb963107ce1e540738dd68ed71d646f281990a8e1534b3385f90b2610fc0668ddd009653c401780652df21eb425d88a11cf21ba47894759833a33622a4c7ab144906762a4854d2ca206741f746038b5218ea0ccc1990a9a152430183ef1ba506663ac843b03311d661fc83ff0ed61d6471583e587ba1a0a0ccc3f90802199c33e8de51a9a53c46f281991b8e343c02083d70b2600bc3b08dcd0bb6369c1f2889900ea111cb408dd687cb0e942c985db07ca2262301c6030c1e1fcc6e946c980961b223f9c4011a9a15fc2bb85830c0628344bb46038eb2067430187f31cc60fe471547f3880a0ffc70b46038ade160c2bf83dd0c0506762bb85490a9a59dc9a883f10fe6005cb3a9363100606742058d531ac235542ca83dd1bca093c6ac419d8fe614346af83dd033a040425948039a621fce3f98e2b081635423f9c405080e357a369c6d30da21d9450695908fcb149446f420d841a082c79c47c9828e150405a92e302711e8629296ee8e730df43c786988e375b0c73b46c98976039c26f886d0f2e216caf946878186031c4fc45f989465a420eec5a30e06236a081cb0f0a3a322a009c0130bf2077421884ed0166040c4e2952f1259077608189c903ba040c49645f9820623d22ddc0972a59040e009842d020513062059124858f3e941588f8885770b0480d426d8eea18acace41038b7609b415d810311dd0aee0dd82190b76246415d82e9042e0cfc18689012cba209445585f909d90aee2dd826d2e8e06ec4b288ee84db16ec15d84ed037e4f6c47c826d058e074c260831311dd17e62e98304858f09b40df82c68b770aecbca85bb0136026466489248b7706fc2dccf7105623e1a163c2c7057243c2136c1bf037609b2260c1bf0593441415890dc8577161c2ba82bb09821afa15dc2bb1ae20b242dc89a50bee0aea2dcc8ef12c21a9410b833f0ef25f5c41088b30b72187c39c87170e3225ac46c895e8b7313b410b833f28fa022c059977113410b262ba85870d7e085c6b882c8898306ecc668218881b06ac06a438d8c563d4a187c51d17790b26bca8cc906e50aee2c385750d7d0aaea8d8ee484db41e4158908c814b149c401408d8c9628d2027c4530999004e0278013011a13b4475951f110e22ac47088f1055623d43e388fc811b013c00984ed003f192c0d58a288027013c046866700265e5466440138cce15d400f8583037a004c052899d12490236276804f0c96023415d8905122a23f405b877504da13b40dc88f5135a23e4141965f2ae6247440b830f0fea4ccc477426d828a13b405b8545042e0cfc0df81bb11aa24041c68827103e535c3f89599022e09b436482c905ce23e215dc4ed291e013a111d0190562400a0eed48f09d9040e40689a4811b013c46c84ed011a523c3ba8217067e13b448888f10e2e1474316937111c1023602788d9042e0da4494404f842e0cfc2dd82230982103402789eb129223641b481a3145e27fc4e2871703ba17e4a58861f0e35013e12384ed0166085c19f81ab0d0e1f2415d83691362278432885292a3e5e6c44088830fe221449a294d5020654c4a0f808d0126239c276804f0f421fb49c594cc8577085c19f89f513ba23644fd85b9028e0aea3e4c217067e25a2343c217067e24d446c8369127217e4a51440d8982088c2dd84ed081a262c4f58949012e23640d194bf145e1ec40a385f90ae74d14c1a440d803e004c05284c10446085c19f81bd035615cc492893511b2251420695488ae706ac27685730d0e025ca5f87b3110e547a343c98111b226222b9c217067e051c2b982bb12f915ce0d58217067e13b404b88f3297d) (ReplayFast.packedGroup 6 0x5bb45aa4d139a262f6a6efc1011bbd4ade1ac973493670d4c4d948bd8bb6531c45e52b59e0a06bc3508d0f03ed4ace0d792b1824604da94ec659217d4a6e3ae854aa51b0bec90d8bfea4cb0c9414d5261810a0fc292ec5ef0b1148a62928c06a44f13cc29a4a0f83a62f5a49ac935141d488669886df0661486e17b82fd1531344e1af8ae29823124c23f91e287131dfc1c44c05980a304460c84d71819304690d84d5182130166058c05180d2fb644d82011a2907fe44d81ff1a252f9e5f38bff05e22fb2689c89b0402344a90fc4d90d1e2d6a90ec1d103ea252644d894891eb2f8447a8bdea437136c602c4d91809267e1d2899e8e371c6c75a5219840241f290acf19041e4822909c52915a948461b1835d160d0d3e1a78b06a1b3149486c4b0588ca4efa1a1c34306b62c12905c33b029e365419b520182aa054c39351fd896e12d427a8538a3f714b456d49199232557a86cc53115b5134e26984d10b11326689382b121c11ce61bf819e827f04fc775425399321ce2126c253049a43628f9c03f130147be56f8acd05e62b42770c059024a0f52124c2491dc13ec648e80f709693b6604192be9cab09341298ed89b2f082472a42519f6209446cb44178ada105a1fbc08502a20fda85dd0bb141509261248f1ca3bf2e941ad8adaa38347047d8412b8702162436f896f02551f4e23887d2a3a75a5c34151cd837a04c448e8043033e01740418026a053352412a8de68e731ce454c82fd2051472e29388dea3830d9cadd51bda226083c77449d793ae12d28ddc5c10dc546de80382c1222d46be1248da28c1354ec12886088497091ca59824a9e033c047ba82552229469eac096468497368c1258d48a343091c1b94f118b323c428cccf71006643ba8c8c9a1264d463e36f82e2a30706c4aed49b18b8217144d886bd26dd45ee0ca92d704f945e604196aca2d703044f65165898a1dba8b1c61d0b1145868528214a2735ecc29c4d898e461c7c6c450cf86fa01ecb9f89c8a18725f499d50bb807e04ea859c33d0e3e3f0a857c5a3133a1afa837cfb520dd42b66d88cc52bca3b7a852c5c51321428e4ce86990969427e3b287570e15170e2e184d09d7b0dfc3b789351d79427638f833ca12f1d7484b509b94221c1a84cc9e10c7108fe30c823ea12f187436f509581ea3652849c7252d89424650887a2a11f169c49f86c4a113169c7258638a0f326840565077933a4e0a83ac65314325d32839d3ef0dc541ae4fa83d486534f8c0fd423f865208fa832c6992759418610f821920bb18941ef50598312066c06f50578ada2642827d2f727c14116a72833ca0830df44c08817061a04ea81bc01d0195205e49d8816a06304949f789a113f24a52817c6a103e540b63ae832505cd36ce6d9829ca04f037406d819ea04b1b7c3b750238eba0c941715021870609e496680531fbd407602981f8a03703144fc81369ff3540c21f4ff5a55e0f7a7f7c65904d213b41c1878714221dba7efc94903f13f762478a2e9faf28bc24993c69fab183475ec71f0b11152e2a586dd0b1131f63668c7185de3af255cc1ab18fa1d1c7324aa398da1e846404a9d951e2ae454e965f1545316662c8c6b15322c1c6378c7106f202d49764fd187be10b49f04fcd832a061c09e4fc5a88a1d5cb514fc38e4616227e0c3830b8e4d4a7ddd1db27013ee607b93ac9f6b1224245848524711b7e36f86db0b113b1613484ed070608dc1938ec49f5705442844fa984d213b4330865d14325a5a7d2c6170edd3e7637d87010edd3e6698c962a9f2b1b8c3b74f938c2216227c4c76f067a25bc3714f6f948a624454a4f6d80fe032a7b3cf671eda484437692049edb1bac37792069ed71d6c3b686829ecf46ec8db86e923653d764f0863e9eb715fc14e423d80f6253411e439f8b9a0e7a7a6c1d1113625bc16e89e10b113c0e44a85369d8b276c0cf4ba3975213645d148ef84264f2a3cfc48926061e7c41a800911dd3b0e0a1843e9d170d74b124e858a9e137273fc0f11b2939e62d4863e9aa757d43748d53105d0a5e14b85889cd310a421f4e638b26398a054c0410151398e9888d849cbb0b44aee4e55809216d4afb4e3d934202a271bd6470e1a169c5084e318b4e18fa715c0f1004d1cd63978735222d388e0a3871729f538662d584a12b790a46324943884770a4411d80269c2f5aac5eb8bdb05e62a62328c6512a29384e0a885069bcb1c742814ddf85823aca6eed0cf049a454a6ebc59d007259526e9d55522053736abc8d069b8f619c26e4da790e213721d3c3a3074e44aa486ca19121934fe3668d3e9b370b049034d9592de0a72280c5010325364e38e85089ac3404415790e88f170c443c5870a9abf0af415f90189ab3409c16082af234d35560a9814f004d354e3cd85de9aa31684ae14d4daf92547a5b8cb7f16f25af45b84d3f83a60bd496d4d318702048c0cf4d25803a0554979850a9a430dcc19b4d1786262a82687c1af017a067a680c23702a652d49664cd98b520052664c41f27c131fe2c782b1260d2ef615896068d43015c029819e81fb03f4350962e966b083c6fe4a358b1e4ada2cdc59f1a010ace2cd93f4851b0acc1464a3389564a52517ca2f146641942469044946711d423b904c945f5f148374a238106067a50bc2c12ff9284e8ac820f1df528161f983f10c2e)))) (q (q (ReplayFast.packedGroup 6 0x1314bda40cf8b8a033aa7ac76f0b8e1b8aa78c01702b21a829b2d365224d3e8677c82551d2d3d8e01880629d373e8474d82091ec553be1ed8e769b4f20c43748da6815f60ac0578d828f3f07043cf54e584163bcaa6dc69713e5475635094628be7518c00c85f28d1f4abcb65806a8b9b1bfc4ce8df489a34bbc95784cb099a1734b65412d8d1e07ccb6181f5025a13428d9d1b3057e4752949d29f21e54a0e14e9319025132b6317964a963b365498c80f109650d0696d8341163a175ca6d83531959214e429928318d9466e07280e7233515ee8d182af20cd0086949857b090a00827dac701133a5392653d57906d927464e88fb4868f53bc1a38353194d14462888cca963b4b6c1a085d7163953be1af8346a0e353bc93b847320e153be238848b20c553a64f0880e9307260c59c4f6982a24982128cf6904a145fe91c82b122fd53963938f9c861f2c3c645830f18e5537e15f9181855246028f1c48708e2478aa6ecba10f4a2edaa6dcb1d165553663c989e0a9af14eca69c1510a15534687395032f0d425e3b29096a7e315b49f84fdda93240225dac0f517693f5e21d863c945f3f5c51784911fb9533636b87068c33186450c54c98b2653240e554c793c24c6aa62cfa507dd47de8fb857f31b9277628089dca973402c1609134a96f06fc4d290058446256a39cd7810d2e03e607c80f50e720a6a15bc2b7200a0b0488254b5a73e1ba4bfd4cf58a7233d2a07c2bd281d52ce9e393c2898352cc7bb84c1224152cea598405080e3e12a59d153296310247c054ada5a2206aa55d2ad06423c02a07c2af21bd206ea07881aa953526488354a79ff6377aa4bc48908de403a309c6130c2e251443754958d2e1b128cbd197096d341e3d783691a0d5226ba2899c9f4b184c7d2540b848e502a445d76711150ade15b82b92031521e49b8ee38b263b8aa35d8af2635517eac3825ea8b726147ef50e5a1ca0ac489f5451a27212d214fd32b053d510ea9a86088c33186430a8f9ca86b40541609158a6cf0e0436b89e09bbf1c049b342239bbe088aa18c749296150be3c48706a853278431b5025870240929f3d0f527ce30a2a07d40f29b63e12a13d8a10a71222e445876ea81f0feca07541faece0fcc1f887211f39506e3c4843e98d31dec6345417aece13dc3b7540f88063dda0f6c22f03d9502e3d792ac91fb15e447e53f788ea49c222cc4591bc94fd64eb8944a5974b2c21f4b17b03a2c5c88f848d22914f9ea189104a7bf097c308880e962f121c2419120868f2c5c1a38b208d5b1ab4499848b22a94f764c497f4935726aca1791010dd244129eacadd179226cc5cd536995be2f2c9b48b9ca7a754ac50153d193e6439a88dd11b2012431c3b3912683db07b42c453cfa636184412f53c78afe631a9e1c4b7096a14cc23453b9ad86173c4984b0588d62c12815d3b9057a0aa481553b9a2ea0abc81e53b5a02a0abc87653ad85a225bc2e847bbad0e1eea9cfd127307644fa9b3c6fb13c22862466d0cd1efe23348a650cf84ae433a66cd38119b12ef60178bbc847706f411d48f9841e23e269bc35b1a6d4ade297971c92b30d344ac49d38eee274a00ad381002928869c08a2086871ad49b342e186860b821aac363256d0d0e1aa8342a73b183c73c50758caa41d284ac19721294e66306880e943b564c50e49af8afe26ba0f1d38103c5278e9c089e2a4cb1a7c9325393834e4e62680c0c11a01343e1c18d0e899300f4ab2405980b213229c0d72900254dee278849b0ade0fd400e857108cd25260e88948a6e317343b749c986fa27224e2c38313894d9e1a996bea6c71deca145361b04e39da313c77b0c4d4d56293966aa6931dccc6b446381f6118a916c34d2a15262630589888ba318d421d8013141a27942e851a58a4a14c459c5047a24a09547bb4297a02e09547ac414f829e0a5a4e8c48113a13ed68238fb52349411e91692330922411a99fd08b226615348a25163a0120abc870506f8876004c8b149d1890e41ba47bc9d111ee56ea99bd12705824022994d14d223e10247bf518fa6520d641af8b0e85bf463c0dd82dea457142c284849b0a790916131932b04893f7623c8fdd24554cce00b81f6a657098c1908266a65331cc1b28b26a5070d945904fb79f6e4a0a993c7732f194c8e8a48f7f080244da98fc50b0936364a989c699099d4c46118833c852f085c14b833a976b03e40cf4b939bce10246a4414d97262ed45d58b6b029a2eda6f5c0dd217525764ad895d05d625825ccc01d02a637aa384c7870e112e463198e36970b2ea45c28b912cbe2dd2269c12529ce1da42694b8b97162dfc5e5965f17314c3e200926a992332440b653078a7a2372980d2d111b94be66e08c53a0720abc8b84c2d985a314c612965f18694bde3b986b10de54bd65bf836515b54bc638e86a2852f08cc14b8338a5db13ec29c4aa39546214c63651f1a3e23c62973c57f0c3246ec3b7529ba5364e42926d279249a5b747a2516393ca458a8fed1fd312a12da751d2e71d460fec75652e788120ff479d52e38106091222fcef50402421a011c02308bd3f5e9e38fd727a628ba970c37d0629275e4eb84b6a5b72744bc552d58a7a13cc25a51f1a41205248f849dd81ee2772969d85d04c5006e3bb801b0aad4b0e1758b4e8a97152c3b745e38f0e178a960cb5f169e) (q (ReplayFast.packedGroup 6 0x486cc578638a437004c71b860f01565a448efc53d298546ce09d8291230a1c3463882f1003e11ac25284ad30c63a2c774910711d641f47e8863ca30b46cc8c2801f16c631c45aa8b5f052204ec56391df16b2136c29196e1169d477e2358b4f06ae0be47b384ad293246c28d9cc7106e546166388291003e0dcc74591851ece3d3454c518585e25694844893f2705374e7de91de975b10ec5d64cc180862602638d183175b18f41784345ae0646ca178c2f11ae20dcc1788d71175a5cac9c48dd305224e5409d870d25520cf400f821714162d7c5638b5516a60d144b44bad85e235c41b982f11ae2004c00f8995141743145d68f0085e3282c1b982f0941704ec178833f14160a447e6801f02024e240d89321268604f40908c712902374c0458cc116be5dac5634cc1afb25f3418f86ef19822a62638c1b1267a1d4c8c28b5f16c62b1c5a88c7116b54616009918513564aa4360837113f20cf403d955298e3136436681a718e22d3a8efd4f507bd46165e58adf179a50ac53448cd9d8a0dc2178c01f2afe23348628995003e0bc2466d57f042e007c09d8dd3175a23326f5cee107bd33065e58adf179a0d849bc4bad827653dc03d8dea9417460c1b9918312ee10ec00f813b119b04047808b5f14a22b1c5aa809906be5daa16fc1b114150a4614888cd0c790a4646682df0ba63f3400f8bad1ae20a440a18cc129024ab45af8b6114a22d545a681ab0c960c14b3088af11621ed441494412896058c5634cc1852210bc055429185be35c45d688cd0ba6007c148918516c22b1c6608b56a30b0dcc8624cc18c924d525d6c13b1ba653dc16f8d71003e3302148cb5f17922b6c5d291df05222eb22e6c1bd0b9933064ea899596be2d545289859158d24d621d80130f0e4f6c36b870b2d161a5c49a48cd8bee0b7a3d7c61b10350b7e16f94050cfa0b7e16f87af003e2334178d30d0246049417848cda30a0b7c3d785d3003e330405592ad29de2d7c5b18b5516b62d845288ac709b21b2c80f8995119933068c280ab1981461616f8fcd003e10eca11918512ee4ab45af8b6314a22b1c90f80991efd461621d87af05be007c4bb92ad158e2d8c5aa8b5114a20bcc04c8f7285e30bc45af8b6316aa2d445ad82f309b243f2178c253063d0b7e16f8dd3280a0bc26e9c1bd1f9a04eca40930d007e0dae03d89da85e30b7c3d7813b003e53dc66094ef07ba0bc45af8b6316b6136499442f187b621bc0de954d06d6205c9e6811302220bc40f592cb004d33063d7801f19824f642ff85a51ba62d8c5aa8b5105e6502216fc1bd0bca17bc8c283810246486c308867b0cea16244b782dea43704ec21d94f72435461621d813b29ee461433e8cc18f5e174c00f8dd316be2d8c5aa8b5116b629440d48cc0a30b10ec09d8843031253dc8c2921b87ba545a8c2c5ef0bca06f4308867b0cea162434c929a8f5f04ec00f81b126424d0cabf813d267a04843a9878f307e23f440687af230a205cadf9085229e43f477980492af94616a8789f88f5f06c499e878f0eae3f34990813d024260fc13e837d027625943d7948121bb0f6c7344cc185e65a125f3d18514d119061e8805c8bc32dec54c84d916fd0bc69729462848735c41b941ff8f02105200fc91929ca090c2fb863d2a2a4e240ff85510b8a4ad41218cc12c16005c17881eb27b60dac9c4813b003e4f6c3af909f2f9e5d54b45401fa7b617dc0dd813b06e617847a68be3179e2f8400f8a6c8bc324f46c4968a86d73c04a55836a85e354542a885c50486330400c800d037604ec9d086410bc20f7417845e1a13e197450c811485e307fc06785e117ce4f9c5eb82f117b52f9e1b98f4c8c831544a8a938903fe171495a8cc12c162752121c5510b8a4e240ff92b51982582c02d80172a2a190443793b329fe090c0f58e7704824ab447a928d2811090e2a88cc10c8253fc2e285ff0b4654549c481ff256a4ecc437960b002e4e8476182431ba62f9c9f3910525260ac419090dc8c8315442e28f05271207fc95a8cc12c16016c00b800d037654542f7921b0eca19d432c865313ca5f3c32081f505be1a5c14992ad11ea0dac7a6521b8cfa15442e2938903fe4ad4660960b00b604eca8a921b1cee275460288f5251a3dcc881840921ea12b41b99292a437330421685510b8a4e240ff92b52c1654540678dd317ce0f748e74dd384a6374a660c5510b8a3c1409e8187271207fc95a81bb02765454c1f946319824f6c2fb85f129b64b34b21921aa9b7536c84f521ba59a1784a7b83731e023d345f08ae314da61645ed4f4da53e4a4c15c911699831544a3185c5271207fc95a8f4d1d8615442e28f4d0bfe168ca7f9515271207fc95a93b328c660fc0dd813b29ee33041ed8e77180a4b2c4fc4cc19ba63c0482395470dda121c1b5921b046e27e46604f4d8aa2518cc1f85c51e0a04f40c385ef1e9a0f74a8d4f4d8cb217140dd867b002a3d3436d947eaa374e240ff85510b8a4ad4782813d030e04eca318659259a53dca8bc42d295927561b98f008b9b27542e652cb810e4b2aa8ac919036204f40909321307e1542480c9011531543e5cc8370aa172674a99550798523baaa72d4e521f954160278538a9ff16949e554fb813e026c51f4f658dbe3af2145c0e505153a6ea5e8588840f3a6c1038211040a3d92a7cc4b5096e) (ReplayFast.packedGroup 6 0xab4240848323010f9e5908b3b167a0f9c3a094e707962cb2909d213176d260e59b8982a40f481c240848323d9481e903848d23c947fec3192ef06292a6e09284cf0eaa47fa19bd64f15360cda487d8ff121e48e42379272a527480c906848723cd0cde19b83350d3a5b7a7a9c64b1ea54a362eb866c8a2b14542968b44a44b32f41ab8b38a3ff1d743b2854aa3df1b1c14e811f026d3b4e7698a9aa3af5a7c46151c78d8e425409b4ed3ac9e4d7a4bcced312f1230e5c08b7f14aa2d9432588c281f703eca19484b909610428d6c37b317145c61a98a5881a7026406948e18b3e2382052cb8116fe29545b280a5159526264c4880e9f4712d498c87c49da70afc15491ac9d8f0ab490382b122e13a563ae87650ed2152a07cc0f9053911de23b922497cf30845848c83190202945474b918f8a4c649df4b87a6fe3c9c2058e9e824f475c5c381270876004c5c88fa295671c7428548bd802e5d9a103c0490b6a2aca102cad10132296a093c1271f46460c8eb821d0876004c7638b86824f2e1c093824723ae22f2093cb8723ae08748c181270876004c1038e95040a2f9c763c6330c6a471c1294b87a3ae2e1a5f3c4091da525de53a809915e516ee0d585ba824f475c7d18ec7024e022c21d8013230608744bb86330c6a096c9b7928d238e47bc5f397e903661e342af4be797ce068c8ff951ea51b25dc12391d71d8e22f633388bca3ff223441488870f6651745b44127a3ae04ec21d80ab043a049c33b867f23063b1c12e947b00f65824ad284370a7a14e4255964f25b626b47b398ca96d32da4a5f8a5a975b582494a495792ae2eb474d51d78cfa3e8a8e7c9f5033e01fc01351c993b601728e3c6df25f547161298dba944701fc5114e9b92ae3a6a8e1c0f113592e1e10e801e97072e1c9168b8281970a7400c80cb1769108e211819e9d173a2cb004e55a33e005cb1942499caa09228dfd117222a1cbc8885101a5b60ea283dc4091e4922f687a907b2202167c2da88bc9fab299451f89b314b13e8e10a81269f3f5e64a278a469f370f3c7ea854a8b0316047cd84070812475a7cdcfa3080a3e7a7cbcae9013229ba328ca9916ee2d945bf8a550efa194222ac45527fa5d64a7c95048be7063c02e41278be6049c00f83df085a5b0c95786591f9a51d48274ab3a74e176a2f9c1272b024bec8c1964704a643f40938e95086e04ec9c495812c8e5cf421d801f1f2e205c23583df048e2acc4a185f3093e142c29c4f97824e0f7cac092fb02764e2400f939101e64c647cb929515653e5eac0939107a2460c21d801313f212948b385ad06da35a48c94ab39f36573c1314a15896a131ca7c493594b65bbc53247af95a6524456446db95aa2e848e58bb68be752648e391c507fe46fa2e1c9a1014d16068e391c508163e5a227c0810195049e21b8126846b526487a41ed8b02470a095c5c30b1228549894127803e04ec7e695a5046a1714093893503ea19e4a1185cd089d049e11a85c51f9a04ec00f812b26ba518c0fc85ef28461964a3a822d230607b4093803f2c7104ae11a85c5003e04ec0898111230617cc1298b8503ee0f7421d80130bde19e4340812b2baa1ebc13145f387ba17bc09d8111022608d42e2843b003e2acc5c281f7002e19e434085f3014e1b6c13193b11f352ace00f813b022608d42e291831f9a10ecc1f81f5002e1964a3a961e920b2acc4828abd09ae2b125c2c65927a507b621d801303da508a11ac5f704692796779914f21d2447c018868a88f7481c8f2847b23fd08d64f2813b2306007c87e825325f64f3436d80f1053e00fc3b2875d0876004c2f782350dbd27964f283dd1709279609d8551230610ec009801f04a617bc2f292fb279a5b6c36d89e50b121d740788817053e044c11ac235014d46e68af82b123912e162f285ef027615447e692dd230656949c4843b0026007c33c8681085a0f6c5c285e1102e04448dc812325f64f34095805d0eba1b6c14f823513f146e685785e50bde10ec0098d9522ba0db475e875d23763e2484e91ce970b5b6c269962b263235a45c292db17160db4b7791b1080a46e284ed09d04ae0ce25d6c2330b110816775820520fd113e3c3843b0026145c3858985089e2eb40fa423580fa08d430e521fa12614e25d6c22f019d2afe32c8a1c920b136c26a8abe8be7179421d80130bde4e840958ebd0be50bc654c89051201007e00f8bad05e2486c38642f1975a007c48c82f116c626ac90dd2b90275461600c94f0803f46145d682f1003e0f7c21c842b077a54fc9c48fcd2b4a06cc9f089f51d8e5e1c5b08a5116ae09f46c18b4d04db2144452826ca367114c26294c4a30b10dc00f4c718c562d825d6c3dd0ba60bc400f839d175a10e42fb85e727ca10d42158f050aa22d545a88b6114a22d5c9619664975b007c1ce82f12a7e4e247e681b327ca34c4090983f0aa22d8c5aa8b5116b60bcc83d90fd1dce43d426b88ea96bb43cc94f93e6949702ac505d4ad2559265604f809b14950bc6178801f073a0dca488c3f9227920660218a088c7312d49e1970112210bc600f8217086e18f45054291886e18f200fc13b0202007c14882f10c3e31c48c2870d0d4a0dcc31c8b5f16aa1e140d68ac7132a0d7c29488192e5626fc5ae92a931422d4a31ccbad18e20dcc8d982f10522461438685a70276))) (q (ReplayFast.packedGroup 6 0x199410c8f1b0366187c1748903026e4fbc91b811f29662dac52f8ba118f22ee2481c219036604c470083408ccb058c0d983df0856199409b8ffb1dc119960b183df021e40c413e824705d2380412f8f1b1202088430895cf1d861994bdf890308d64eca481c903162e156c7698eb4a06309f410c4fc191ee442a2b4c5690dd23ebc8fc91e89f674d744c0903702293b4e34c91649d6b3ecc9cf847122390e0e0e8889b02620d0601f85c284fb043c826905d021f48e4087827d04b609dc0628279042e5a5c7de901b1da60c5213ec10f2472058c0d9825f04560f7c13e8315024604dc7fd93c72d120d0213ec7892d2e1c1cc05827d0daa3f021a0c31519423ad43b2935304f9043e1c1821702c6043c9f19030821f48e40b182170366091c30f82e927c60f7c985918108560e7c2e782950f7e0c2c9f7894f04be09bc115822d1a6227e40ac84f511ee0d04087523984320e0c10b816303c248e4818c1b323025824818523983fa091c12f822b11ee2402912ced506fe0db28cad4992ef1442e7ba910707fa442a2b4c56923d93fe63c4909a9203441c88b94a9090e443a42ac55b2851058e42a81bd04b618440b1948100fe520405d946513f252048c391de82071494081416382c61d943ab875f0eda48e4b50816390aa058cae783de87cf448c1078eea82c70f9c0b18901048e215412c83df2d863c6c23594a90c220884174931b27663b0e5c08b7514aa4dcc5b2490190aa0f9c0b183df2d861844174890092072dac5d08bb926e6297a480cf1b26364b120b1cff907be0f9c95782d705b2215413793e302c608b41c18611037a4c6c18587930ede27e478a84b682c73fe41ef83e7255e0a5416c88550c22096c12c931b06160ba429e81628c4b14944bc43e784320f7c312885504324f8c1f381d11136096c0de822d04de0c4c3c9907713f2011425b89db14063c548ca43e78626215410c83df0c4a1e4c0e8889b03fa096c12c822b03be27bc360843f079614f412383e7055a0bc448143e792063f6c4804163962e240c55186db24be16e448d922502c60f9a6dad7a508512da6a4c911e966f0b446da48559d864f0c78d821901160ba41ef93a7077a2cdc8c787772fce14942ab88870f66215421788df16d12156bf38854966f097410b8247166e568476a903f29512cde01f81332626033406d8b37130211aca544ed5a78e3fec76a946aa7873b0c7fd825d042e0f7c9f181d111364f0c1e5843f0142028c0d780db13e224746fd53c3a77224c4b9253b3857e526489353a7828659e421f4b37913638947288d1493072cdc28a8982a6ab3ba40179354a71f444c7749109088a39029bfc62504314d568898ee931d24422989d609252a51ec099813108d62c844d0530d8dbe3282976d499224128be63696a519010cde42988f7066e28ba972d4991eed4b0e0ef8218a53f481c6de430984320c244c8529b884e0f7a816cffb03ed3b0e94d902d060e0864961946529023b0a816d02d04be4a6ca329481271a4a7c7fa8f1b06da4bb491b938f2c254a7ea32938d0c3e0ba418586c106da4c3478d9237253d40b6972825f25362024816830b271a5684a53836d096a602ca39502da8ca4e34ad08793062a048c1b6930d203640b2986c31505a20cf43af92cd209b5b0c1ef502da05a0cf41ef82d520994a6e94d92e5860e086430092c3abba0f7a94dc80925360ba4961830b0c024b2c78d92e4a5db2edc52f8ba130b22b52972d46b25894b2e9ae81f2a587202494d82e90c021b047fd92c31e364b1629e8b170db54b0e9ae81f6a53f484c5dd8ba115aa5c344ec529b84be0db40898111247a0f7c21f8687079a107cbc789f8a5273ea4939c9c325990fde088811302660e0c0a1901b13860784966892904be27e430583f72f1e0db292fd151041e3bd20f5c1110226406c4e181eb1a62054c4fc523d93fa5202919c0812c65406e13b8187032a030480d4601828618049195239a09a0f7a919d42d1d8548be5858099152148563fe89f89dab377c9c14bed97da3b52903c37d06fe23da860c36515bd3b5615f8f55040243025f6c2bf041e080c76a4b2197da3fca3fdd58516421fea8c0c42b1c5921562ab88df10a945be46f8b749f174aa498c84b0965b3e2c59683fd0ad20ac48b74cf7808a33da8b8cce7085105564fc81551251339e0618ce6a09b2784332876e9e2b14e497692d50266067a3fdc1cb29321f648f490a10ff63c527edd4991fb62cb25b6cb6d15b53f6ea4c94de9aeb5494962963096db29945e48b6d18d22f2a67bca09026d32968b88a3e9943602418a46cf994232943678cf6884735d42114fb39fb611bc24383fd24bd15a62b48fb291f7026447d4ed39d6a3b4c9774bab857a0afc826426d97722dac5d5826d29214596c3b84f322ca1d027f9d4991b8509d627982749ea71ba4bed4e0f890e383a479c8f31fe531e60d48f52855b2cf41568978967b481c9494b2da2da0ac48f64b218b3e16742c9923c921f4694246410f9afa153c21583df27c212e40878ec71f16137c43988710fc220c44708f151c8247a2087cc6d1906043c63c4907803258b23a0c699275d123690a949923cd11de23b890e86831d049038341091a1204241923c8e834a4c1a09279250e121c91a448da50212349174477920e1d0424684768e83241c9fb9232855b) (q (ReplayFast.packedGroup 6 0x3bd40a4912e9f6344ec87295b89d8702942d486370c22387c10c4d759de6452c8428d75225939a61eb8e689d6b280c0fd4e1f82660e0c12f47f3a21241f488687f321bd0a3e866910f226e43a414791409c1f444c37491169bab3bec3748ef69ba745448a190ed1c3e44ea6e4c89b1b9215346ea4d1ba61a0c5267bc3812b4d31e6b1785792c5931a676494a898b7526488c432b8336481c1958dbc97cf0b54192876e974340d416091ec8c7312dc215855b0aba14cc31c4b83a932448a5b8c37f053127a615f82a913d12c868be82a923c90cae1b6837f065529663668c5a937f46140fb432b833e0cac3b7498f94ae597c52c4455895e240c234410fa4420c52052c0a508721152052c0a5137e0294123898f0bfa26246e1810f1bb1263e22a898f04ba4dd412d80a51402084c123880f16422dc425b833712012dc69ba821328f601e4a5e8b6791ee2402590c0a508aa2804109880f0c1a263cb0485a12f4a097412d8247164256849ba923707b6156c480885311ee52cc73b920a964351ec03c8077159224b24c7c0a514020c344c74b179e520ac477f4ad380965dccc2f8acf8ac25ac43d3498f814a1684ae194c308aa156c0528455131e096450080130b425e94ae183db0aba2b3c67b849f06da0dfc183962b13c92b3e9e3853b06da0c1c8e39092959b42341008efa953b10d498545f38312157a22ac5f31ff609740528247153a02942f98455101e028c050825d048e084c2fe8e4b042e276c0d780db07b637ec564977b13f2260254ed33b15991156052845506fa2a7222ac5f304ba029412384550e060c4c566c9891593370c9038dd91c1e2c8222ac793048e02942f9825b04ba203c9e3960914020c1c14e92cf11ee4c4cad089e5101e1834b0485a12f4a570c9e383db087e10a40c78195290a115423384cc953b0c344c445f38be60df40528989061a17ca4f2d3c7237653a22f9c98f014a17cc1b6837f13111a7e14c869f0675043e08784871bd924067749219120117ce05285f3137f1c0c74845f38be648fc4c78259014a203c9e381af060e47bc4d9c7eb06d917ce05285fd131e0964052880f0c1a1684ae193c70f26004c109836d06fe53a41838b99237604948ef91fd0d8e27e419e83d10be5263e9ef80a4926323dca544903af2e12da0aad1c9004d043e6e19603293102960528439021e0294a52830302a9230e56e8adf15a62b640dcc6b10e6d05a64618a3e82ab4dd41b49375067e06e43c8861f05d20c441ef842b27764abc7fd850d1e363b8409b810102aa19bc1a196c7172e230c0d181690f96235c9a48b8f2f222e72461ca5d14ce5154531434382aa19bcc0c83430e7e235c404c7cb0deb02640b6466fb1c22b7a1a1ca9d14ae28fc1a18a5882ab2a6452a8acb16e61dcc0d189be814b043c1be82470c3e029419f825d06d20e44404831106060c340aa80cd262e4c5491f80bb017240bc78d887517163b54a3289f90a7a60644619287217a3d442c98e5082ab043c186830302aa0f367fa8f1a82ab043c186830306220294404839107260da412c837d0c3e0ba41ef92af0cde0f7c7fd93c71daa10fc1e5929b079a205c3718dd31f622784393815513ad19be5c5877727aa3f54ab686f5110e406c455959d0cdd21d65658b7f10ea2dca470d6c31e351bd65c586f515322eec9168b9c8deb2e2c0d58559110a23045b898190dea1b345c148c38a42484a426c84d16fd09de4e18276909b2de4b86852122a918960f08026836b2f2c2948ade814b085c08780a5131e4dac7fd87710eae0c0cc6c862504b60284051944513b607d478d93c7036a04dc04598d906060df408086c7204e21340a08b8b2ea22b3456f8acf2cbe2b2a312c10f014a4f1c18181b523de4c5c9b5875304be4c5491f861100fe5db2213c52527fd029610b810f06fa187c18198d927d63fec9e38ed5014a2f9482f81f51e364fac3a9875503626364181989f042e0f7c8f7843f06720f34a798b6d271a18944fc82f111850296087830327d61d54c6c83df255e10fca81841f084e0f34a79810f27d61d4c10b837d1daa06c4c6c830311c2240c0528131134227e2481c10f06fa627c18181b127d61d4c47093c70536085c76a89032f7e1f14a5a8a989207085c4fc89290106097a470d3c70536085c76a8fb90a7a140c23b898312f22f9a3d7d2d104bd1896a1386248cdf2d9c5b689b315911996614907e871330a479240a59e363e8c052430186025dd2136c77b0cdd07ae54c8c25161e323c6348a9482c71df437a410f821e058c404922482c7058c08782171daa4f1c3ad95a11a364eea087c1630872058c08793c71ff6097419f81b3048e187c17483df08560ef4770813703d6595c9bf8e012d863c6c136846b25ca0814332830b113a0e2441388570f5e026452a86b11379227656f809914d1199678d92e50366153c18a91ef0dca50bc4f284e51caa21c4bfd939f106222744708a3520fd09b61de935d04da0f5458b91ff0ab63b4a0f5c1b307be3fec2158ee1026e4f1c009825904ba24c41e8836d0cca240c80d81eb2615240e7fd8ee1026e24c48ff80f3278e119c08a9093001e0a7414a98e706163c6cbdf939f296a6052332c36d04b209740d9830707ee47bc849853b276e585c9dd410f82c610e40874175a3c605d213ec5692f11043e0b1810f04fa) (ReplayFast.packedGroup 6 0x38ae0df8e2a9d2b06f47c94a37802610ec51b4971802610ec4b84e5d86fe3e223e9c6890fa5388e0d194668f9f0e8c3e74e178e3a4c7a6f5c61525cd351e28e8e2298ff083c63f49fb8e4a27ea3e4c1a30f910cce1ac8d468107020c1994db585d23eea596ce171659191632286470fa92f46716821c962b0cbc9af436197a21cac5ea434986c20b841a48b149b37058485c8b089b1b56846b44d758026281c86e4a73813229ca0a7c14f0c7923ee0558b4f14da23ec5714d69a71a0f7c9f7906a965b2f745ed8be131b62b8a479c8f31d710d3e1708c5f069e2f6a139c2732e3127a64f48b2c976b270c4f9c9f325992db615c920c87371d5474a41eb83562a2a0a7c39b029e55fc0f54b5d8a5646922e0c919279615420f5c0cb03d63d345da8a9883d707ac0658b5d1e9a2a644d585a10bfe4f2c2e092fa96bb07ac12980cb048e2d7256dd1a50c0118960d5971e861347648da41eb83d6032c7a641eb819607ac12d8b6c83d70e6c065862515b6091c30f821f04be4e6409d821f03d62a640fe8bad28f611ac03c833b06120f745b4430989b253bc1844bb587ba26aa312c0cb1f9a087c10a85eb0c4a07ecaea8b6c8c4b17d49e381e2845b08b43124bb181322bea5b6d3df043d24761ef842b07a921567e48fe702923aa23fec49f1da50e6e9e38ffb03660e6c1be93771afa51c405284cb0b524fbc371885487370e6c50093c71ff6004c0658b6d0eb606cc09d8fcd027a2474091812117625a444fc829d0ff92ec60d9842b13c92db6065839b140206cc7fd93bb08562db23fed15d0ffa23dc7b38a9896db04ecb3d89e59bd604f21cdc1b313ca1e441cd49e5a54e06cc9e380cb02763f34ad29389123a0a744f28753067223dc7e695a5027624749e3829d2712457454c8f670bea078c8b049e5a78e4a9c7fd953f0dc606cc09e95a513c210ac4f297ff1bd52c36a00813a95b7077c10a49e3976a0a624c9d3611cee397438d4169932605a24a5c8072a01132e05285a9310e032cb3d8d7d008605ecbd2811103e10f3e1e784ca9267029c03c80771259043679f810d1d4d230e6c588528fe714c480d45f38be62782300d03b05824832184cc6f18463224461947716150a3e6b5882682d3366c81c40ff8a1e149c58640cb8c020a3cc2b8601014a0a3c21583090f125ffc9b380ff04b205a41b693c72ffe18345cc837f0aba032c9c68d68861302942d497a501fe09640b4894a851f02940b4828e82b7056c1b6428f82f636d207fc601029e03fcc2b414f814a16a431b86112f4a05ec12f80412c1207c207fc0a50a1a18040b485a9048e05ecbd286371ff64f1c3068611205a53b402083dd08d6126c1eb959f01fe1e244c295d52c12482c75a89ef051d03fe1eb824705d210fc73481f10826050c0c78187032a053c9c780ff061236349d488df1e365e2a147c8f70fe60a3a3f5c2d10526278a356c6ad1266453c24891488c03180418a812307022b6c12c8169014a16a49c68137036618dc1b68bb105aa1faa56dcadb0c0205a405282470c3e0f741eb8f1b28ca4e3418a8d31058a0fdc0d9843f0826540c5b693551aea178456b835717452b6e3008169014a0c540918a3b04b60104c5f96092baa622c21f81f102865f7256bcadb15be136456b46018c0228240524a3b8b52517a504c3dd04311806052817b042618040528a3b04b209740b48013076e2824c5f8db5a8ca16a41eb8db5087d28ee109830702d20294123902d04b651949c6988b2baa582402080130b520f5c9aa903703665e947fd88f714763a6a81bc43f03e2050cbad502d84be1844bff80a493830e8c02589c09f5b3eb48fa84012405406e28c8b249763536431b460182d202942d4861f1762406c1c08123317e18048168f1b0c6e1e4c4f082d50446475c54c502d814a16a41dd800d2059180680d8169014a16a409198bf29da517c12c8600a0372ec418a4fb183664fba6c5c52b07052ec605285a9077600340b48219060e5e9431b8ffb0c2207ec4a5d4652599230e6318d8b18dd1936808914f270e45021fbc3d71ced0e0e833927d08fe49b20f8c01307ae45c421f416982d207c437e8705026204cc05283f70b522624bd2832a83e302940b483f70b52252a0b4cfb107ee38040528111026204cc02180130b52170c0b4830b301618dc7fd93c70c220a74949825f03ea0db43f58b99031e27e41eb805c82d30294021813302623ec41fb8e010b86128c088967b062a07c416a82d11e3616a4009861f02f65e9431b8ffb1bca287430889e10f2610ac326825f26460cfc0b4838311860264274d2bb1f050e0e5658b7527f62e020f8c0a50b523ec41fb967b00260f5c0f88ca11a361d543b2860f277610fc343842883e3029402185a907ae0fdc7d881110266128c235967b048e0e0c0bd97a50c6e3fec30889e7259a13a40fb41519bca14140f881508c9b2ea45e68bc7176219345b74ff59fea45427d8d69101493b0e13781f287ef0fdc6e9c3dd01490a3e763828e9407078450143f7814a010cb3d80130b52091c1dd85f908d63b0c12e825902220c4c183821902f63fec9e397a507ee0a7475a937f09d34c8c0238dd322b243c48a39135227e455477d868d09d240d26e9cfb120363bdc7c1802b00e2374a80dd01b0dd216e454c503589761f42818c2b121d9406e37484011feb)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x19dc21b893f1d7a064c1be932f061323dc13e8e0c84bf23dc88841a1829a008c33f86770626568483b414d8c66008c2d38013034227fc95c8309066e1b04b09942513be1e1c3498fef0cee10dc847842d139a3af40c98dd91b86097c0e88ab30a6a3c6c0a6851508de39aa19bc013004618cc0d0830913fe0cbc50c83cf257210dc255846b048e004ca60830b1fa20f7c78d92a907a648543d741a18026008c3198309034107ae0f58c728613169c38193fd0cf619d43498309215d06860d080232b42423a0d0c43708d618cc01182470c3e004c19b86fb0f0e286435c9075085a097c188830b271a5194ad093d90ede06842e88f1b07ae0d147c587af066a096ca6147af91ee436424643458a721c9449841a18f0e004c83a86fb0ede1c4c37286a5048e4abc7e884a1094e14147da827d28ea47c4817918f0342006a19bc6330046004c197d3830d26169c33f8677127e0c2681292e084fb14c429285191689097e9a087ae83d3514429e415184f63c6a0a7d15522a21ba47fa405580aa3e1a067c1f5217e4df49b8407fadde2e8a02ace971f063de47be86892069008e0a794c100fe053c3198635019e004c02a825b2baa58240a8813b271a5684a3294230046179433d867528c6255c4d68d1a8047053c319805504b6054403f86350276033c18a812300261b7cad0938d086e008c123867f0cee1dbc18483d7275a07a20a8c14f00aa01fc01186330c6a033c009947b00f201dc33e815119ee24b20a8c4372b4a011425184a9153609f202ac14f086e01fc01186330c6a033c00981510276568418a86df04be179433d8675141a25bc34c80550965097e12f807f019e054409d83150246004c0a786350c661b7cad08437004619fc33b842d204a4b4418483d707ee4eb43e28247065e0d14a2987ea865f14e424d833686135194ad0813b1e2a5d620a8c07f0046053c3198635019e004c089811104be0c2418a813307021b7c5c281510bca19ec33a8939141a3af438e896f137e346a0a8c14f0c6601fc06783150c6a008c0898111170a264c00986df070204c409984370cfe19dc21692d1065e128c25483d7275a346c0a883451d8e25e42928b49231e383a1a2c1030663497c2f09148865f0e041ef8fd10662473a184c07f029e10dc01186330c6a033c00995a5008a128c2548a9b0cfa09f648c827d06120d1456b81b506ca3d9a13eca9915962dd41af8f6680ff008c0a7824704fa01fc197825b076e17ec10c821f014e01dca1180792c12575494c937f03f615e414e81e9866a07a231cca9509b22a42197c07f02760ba494c814f086e09f42fd80230c6618d40678247002619fc33b842d07ae134c31c849b26320cbc0a7807f0c724a6498c827d07ae17ecc5087eb91ee091c9aa469d8a4a14c45874639829e10dc011807f096614e413e83d7085a17ec123825f25a20cdea4581e991ee4d5203fc02304fa128c0a785fb07ae07a4b15807e83d3096c5048e1f043d01fe067814f004617ec13e8437085a0f5c33b867f0952128c31a8247002601fc1bf9579293607a41748307163a0cbe19789790a4a463c9aa432f82064d548c78f9f11be31620f4d3891f9a08744ab978f03d227e203fc0230222053c2fd827d076e18cc009807e845b0fcc00b8f6924660fbc49487630a0d01fe504825f043e0744116889b2b524b8c03f892c84fb053c2fd80230c6618d4009826f885a0f7c8c993e10431043e13e8a9880ab14e489c92f08047004c0a786350c66008ca6080cf00aa2db418a86df086e0eeca76800f0a7a34b4b48867f0cee19f41eb83f7275a1f1450882f122910156067814f0046015400986350c66011421b82470cfe19dc33e842d27d60f7c18a82c5204a14f4087825b066e40fc487410f8a7a091c12f8639162a09ba02ac0130c6a18cc0228133299e0c5436f8381026219fc33b867d085a40941ef869d0f7e328408783312386015419787eb13d6097a34ec7410d3a4f64506426f8f7e11dc78d88530ff50116ad281270cfe19dc33e842d07be3f449578f9b209d008e0a7948d086e18cc31a80cf002619fc33b842d0e120c1c01194ed2d220eec1eb95a104be004426992d10a7a365483287c505e2230c7d640238026053c38485fb07be09bca32802304b6508c9bf40238c6618d42fd83df043201147e8884d0736008a137c14f0cee10b4384867f0c6618d40998bad26ba17ec12380130432097c5648fd104de0e6c9c889dd257d213610c825f045a4dfa384c5fb043d18e63e2853d1b35053e067814e872f213454c40cf802628ec7c9880f0c1a16842f393c71d2a5e942fe870907ba02941cb95af1f9255dc3c486d50dae408431c80cf048e097c480855128f64b6c03c94bc9f9316847ddd3c72b863f346ba4f938e1a627c065470980261c2451dc6350c664242384c709014a53b451d4f898d3a2832508c5250a563202384c0130e123e22137c26f1ed91c2631a86330bee28443844f8982761c342d093c71ff63a545d6825e96db5a4409d490d94221c3c2f3890c86130c2415a8b6c9e7f40ec15791729da71eac00480669d8717f438645158a3e14525f7c2a323611b2623986c8810706f40414bbd8e3e427236ec59d17790d8e1b18bee80a7014c76143cf8dba0f3a75cc77930613a6e25586c08497092c81445e38afa178a139c61504e5) (ReplayFast.packedGroup 6 0x12dc8d9845301561c9c18380888653453c15890e881130ca44fc811308ae054c11b80888be701d42fd83df002a397c0d0875d085a0a4477097b48ad3534c29c43979bfa447a150c9770f423e5a067d8410c1e575c1f94075819e0e5c38286fd0e0617dc2d080152fea067484c96430c1e4d9c1bf889b1b8637641d08ded1a16368c6e780492bea00c403a882d106a1e543f080e105421b746dc4397802a5a641cb85a70d8a033c1cb83df002a004c2b4837d2bbe580c2f945699cbe377a1cbc0150c7a005406783112d2e0c2c1ef85690f0e10b43d18397233e3954b0594c28be73a2c23580ab06e63dd4a7d8c688ad30f7c00a82910be628542b445f3802a0f34745923729b915a6a3283df255e005425a93190c7a397c21692dd07aa005cb05822306e6510c47d454b8a42299227ed423203a09e2197cb2b164e1364591432597b61f945f0426f816602dc53840cf802a18f400a96992706011433f86770cfa0c9400a8437085a0f7c1cb8e5f062a0cbc67b80ab26ba0dcc13783d51d1647fc3708b3d019e03cc27e856917750cbe1628cf7026204cc00a96991cbe004c2358903022638f41b9832f27c60b644f3802713c21dbc9008d30872f397c67b87fd23fe1efc1ea8f1b002e582c745963306e6442a192c015064a12dc33e8677085a10dc02280ab06e609bc7458397207e2b6a192c015008a0dcc192442597b623d4b528be0864b0c941628045002a19f421b83df015614f450a846b1fa20cbe78d8e8b0ff653ec7ba4325808a0c52184c3df026e171c2128ee0808b005431e867d0cee10b41818015008a0a441c9839106fa0c9409883df23220cbc18444d396a62d44b2f8b6286135a641b8830929850cbeb4c87fd06e214e4184948a864b19f400a8e5f085a01141c88d8c8613183c96883ef2c661c945cc426f802a397c78d93e303ee6104a614045a982008e31e8015802a008c02283130689008e00a8023008a17f4052821e8047005402280130da60c4cc124015808a008c1378309042a074444d93891f9a087c2d085eb064a4a9c0d993c7002a2642192c02304de0c249e380451f9a087c6a88d7486130c24052426f8276008c05297ff1c960c92011c0450bf6008c10f4259a43e0db2011c0450bf608640e8889b0c6618d4009867f0cee008c9ec8a9b1f12152a011c6770cfe01142fd821903a2226c21b830700461b0431a824703425a441dd80111b2a4194197864c8047004c01180450c6a18cc13785fb0432074444d8437060e0964123867f0cee41dc33a83d709a619ec29c85f28c7318e454c46919ea20ac4784467b8e4a055c4a48e5c84df17ec1374675861a0db231bcfe505623e4202ac53f0a86151466b4045808a015401182590cfa18dc33a839d0f124f1c407936702764e2436389b28ceb011433e85a100aa3eea31bc0450cfa28022e8c765259901162e88055004609640228fcd2d724b3409d870d272a4e2495c83df2d8660a49549768808b0154011804504ba0964009813b0cea4f940d9842b1ff618dc4f2467580aa011401189190ba20cfc74889ab17521e945e5463782f620622e8c0551232187c0118055073a0cfc1b488751ae206c442185d102764c84080866f17160264bb54045804601548c1836d06fe18cc31a8013008a19dc33f908f121a41da022c0550046460c1b684370c6618d4123801302760114b3d85f907ae55e42f9c27d029e45222e8c9511fa90f3e283827c80ab01542e88515079d174633e805489972a6461684d918450cae1b68f650629015602a80a50b52132c00997a51d223b5418886fb0e02062419544cb80aa0c92197c22305e10c9601180cb072606c4181831106fa0294bff93c71ff6132c83989e080ab008c02a86330c6a097412c8247002619fc33b842d065e0c4437d836d263a3af4a4d832486632dd43d08b7e864b10dc29c86e506620cdc19292b906875194a114331924e0f5ca61432584fa14e4b618ff480ab004c51d86770cfe10dc319863505d2008c12e833f002601541b683150dbe409475e931d064a4f6429c827d22920cc4424925f126a026456b422d974a310404c9478819f43648a44055885a19dc33f84370c6618d4011825d04b20cfc30f801306fa0da418181b113de17441a183d70bf25a44021967b09a608b4235811124e6015443a8b8b0cde149c424889d0132263a02ac37d067e3c6c90e80cf0e26139cbe885f324be015420090e48be72a647b78055245e026426c8b0e8687174408080230cfe19dc1be8369060627bc21b86330c6a0ba419f82470c3e004c1ef92af1e3621d45c5866f0a4e0d0c2359193232a254404c96fc8ba3008c33f867706fa0da418189ef036210dc12c833f0c3e519409b9423024207cc78d822310e9145638193f2879f032c1be898886134ae4265425f8a4a29320a6c5fd043d008e0a6802328d6008c0a683091d22004c1e7825b0d7255fc2d3813b27123fec25585893106615c6c994bd04fa097a1e7c14d279e008a195c19706550d161ee821e861305340118013014a51ac70c817b0b4e129c7fd86371d223b546f286fb0e020df41bf85f3061105361a28023029a486a1a2c14d0046004c09381d111360cdc49f8a0c866f17940c9c5cf07bd05360a68313032506862fd8fd10431064e01181a100264e0c34986910d8212ac9f885a70cfe)) (q (ReplayFast.packedGroup 6 0xc4438187010df6531c17381e9178a2e04b2d8ba683d35f9c9b6888d105207a4565959b15a107a60f496d516e90b9ea3281af271a34c409b811f2f020484ad089231d9e37ec782897f03e64df4bdc823706e60cd2119c54f04fa51940d7938d026e4fbcad0822d8a9e06bc698811f2f021a9421d93f1153208b418693f3256a3b3c56b90c112e62f32116c31504f20d541b98f3e834303fc2a784ad094e12842d59465035e4e346988137023e5e040d0831115322d242bd41a1a8ca06bc9c68d31026e047cbc0846b03424e3413e932f2af2141c35f836d11ee1c8438182171e2e162490285af18a623e20d0d465035e4e346988137023e5e040668f4503420c54381857b24f2083c11641a1875615ec54c40ff8b5612b425084a701fe1364372854f271a06bc9f795a10d4a10ec35f93f1265e09f40d0830d27e64ad47678bbf16f62b5c0f4c36512e50686256938d094e1b942d586bf265e06bc25080ff09b21df409b94651a624fbc17483b1062a068413c81e904662f7a07fc6e50a9e51940d7938d1a6204dc08f97812b4211ac21d80cd01fe0c3435f93f127e64cbc95a97f704fa15ec11641a18dca51940d7938d1a6204dc08f978105d21a9435f932f034103fe3729465035e4e346988137023e5e0435f8315265e07f407f4233990a31bc1d68b0a83d313640f4823284f3048408f948113e206ec504423389b21b94119854f11be0cba119d6f11b0e2fe4441862f013e212a0f4c5270a1e2cfa07fc46b019a07a407f822da0ce3d148cd881300d107a6292857a83431b940d79465271a34c49f7843b0d9e068426c8c89198e5bc45a141a182c6231c46488891052068463a8c8d0a1e4a920d0c57b1b8220ac28841999bfa44920adc6cd153d02063158bc880ff01fc089815b2bfe08b4040836d06e604cc09880450b864caa0adc43700fe004c1168081085a056c48181310266044c1b680450dba12bc1bf85c3033217ec1ef81e906fe055c8e7909283330dcc1b68113026604c418a81a10bca17bc33c8681065608cc131415b893e0964968815a810310b41168391086e1e3c1be80450dba01fc009813102260c0c2e182790bca17bc33c83db010212bc0cc82e708aa237408d9261257d0b9e229871d1f290206009849f0a7258ac38e876f237615fc40d84f907e60204496427980fe04c4116839106fa044c2e1842d086e1e3c02283df2e7a62ec2e38279095e0b9c22981e984fa07a2173c3df07aa005cbb388dc84f30df403f83df0f1e01149f68131045a0e4408985c3086e14e440d801309f224b44fa8687089d08b603f8045002610dc21681310266044c08882792bfe170ca60822d060e4c6414c829d095e15e42bf857113f614e2116d5ff086e11ac36e8315058a0b4416a822d0a7212bc9af93591cee0f441ed80272e7a054c8e7833a845b4bcc4fb83df045a055c8e7964e845b099c116427980fe09e42fd83df03fa530425a84af0222044c0998131085a10dc333804500263dacb9e85c305ce114c1e8827d004e115c47b962911b9115e90191e7241a3c646a9920885cf01142fd973d1ed60f7c0878abf05ce0ce40a986b911b90b9e46e80fb096d09e6a6084b5095e01fc0888113026604c402280130dba0c541c081a10cf21a041ed86991cee0b9c23441a187020f7c0d082790e360f443ab845724e63b6401344b580fe04440898133026210b421b85393142530425a85fb07be14e40228f6b2b02170cbda810f157e3f0427c84b7925a27d422744b5886e14e4098813329820b9a184cb7529462dfa173d8a111ee10dc02282e90dba0c541c085c304ce3c0448d832484f306849f6871a83d3454ca58912080ff12dc21b853900fe465c02280ab10350686ac08fd105cd01fe18484b7048e10dc02280130dba01fc2fd85e50bde19e434083152b42428ca3281230b123c543b7919d03d20b64119836d16cd01fe36f80450dba0c2425a84b70a1a10dc235853908a609e439381a12baa0114216843705d23f447de86830ee23c6c56b89510bc20d9403f4279808a560432c8fd104323284c7582788e4f091c7e897f716d11b7e02284b7086e467440d4309808a0c2436ec5f70dbd0c2625b84b5086e14e4279878f06fa011400981b106061b7418498ba8e273b9475888f11df51b7eac087a28dbb19e42f785e5086e12dc25a90a3233a14e42c481e908a637aa35cc4ff07e108b678d8f012ca61fea0f4c5e50bde07a429c92d520dd01fe03f822c8d27379413e443d9e4e10f4790467b880a0fec82d46759e4e3c842018e9e833b0674b09464d8b3e164c89146019cee3e622f9c2a9200515a675882c11df513161b39210821f084c71640cf8dd240c2022c045004501d64798c6c808b01d418980448113503c803405b96e23652022c0750bf6011433f8677085a016c0d0830707be01d410c95df002a5a649c182911cbe0ba406780890ede131429e850308ee043c36380ab06e627a4551410f86e6260c429860115450226b4c938305d21d749c880fd244e022405593b706e6514c47b8b3d021e46944bc408986e61f1450898131545016e00a9699270601d42fd842d0cee19fc14883df1cbe004c04482190342577c02d876f0dc2131406784b5095e044c2b44089802a5a649c180750bf60f7c216867f1cbe004c3b1860d0432068402d85f3095e) (q (ReplayFast.packedGroup 6 0x86c050804d043206ec9f189f884cb526413240cf837a033c1b48311061a06bc10d95a10146028421d80db13c637ec2ba8587101a269435f9004819f06bc9f7804d043606f4ad082570146028421d82cb062a04dc9c68dfb023e27142be8583059a5ad406742cd887613b40dd833f1e3625c44908961125e51da165c1af009a086c0de8257014602841898dfb020615d421c82592eb106f610d80db043606bc0de807905960dbc49442cb843606f402681af27de01ec00e8103059906f610d82cb03790996bb98b16837b06bc09b8121009a086c12495a108d610ec066810306e60c441c982e7037a1af46fd8fdf0052478418b842f04ca0f6c861897d0bfe162c9b28713076642049ab42e7835e04dc08f804d27de0b3621c8371212633d2132c137023e4fbc1ef8d8d0b8e4fc44eb4249861a0dca119c4c51a25086e1198ca8832727940c9821a846710e4119941d0222044c0808249042e48f2124c311061a10ec19f923d101a26944b6897112421e0420a896b11b2257c0a28527136d08cea0e81110226013421d923d037a085c1b980a504c5020e9608e8b195a020a0ffcd110d16350a0bdc5a70e021bec84c414f829e3efc7f684051fcd053e0a7923b080e4a120a7c40b081248d2081c137024626bc8f740cf8e064fd2041d1eb1e3a23ac854406986920d3a026c08300d206bc026813d0242047c0c689f10b0615d4217813b07ba10e458693410202128c282805c8107013400f804d068901a60d7804d1215017610b833f037607fa026c3dd009a01a402e4081a296261c77940699136527c700405d8102044c0888069042e48f44fe83d707ba10bc2548439076a128c098804d035e033449489a120f227e4123805d04ca085c21d80830aee07bc06795d304fa55e46d740cf887605ea041c0cf2ba609f404192d10a05033e10b817a80d30f5c1ee842f010212a421c84a30222044c0988101035e0cfc166806901b657fc12489a12a2238ac168805c80d30cfc04084a307ae0f7421784a9087204440898131020201340d7843b019a0b3404580db0466380449489a120f20504123825d00d2033c1438f1b037627e4023814f020655e43b58a991e224c146ea414f848e053a143cb7f17025dbc56540cfa49a5f441434069867e0b34194806905ce0c443398a13019e2d22173c2850ce501a60d789a1011601a4023802712da25c4bb7892080d306bc83c825d134203340344245a70251145da86612c8a1162119c0810202044c08884a9094610e421783dd067e0b341eb8131009a06bc06681fd061a08640dd81d11136268483c89f9048e011c1198245029e329c0814245a29643a48a78c7f1de508ce12e80cd065201a617385610b26091411980690f4e1e5c1e384bb24ee165493a42e7a6120aaa166c1af01be48fc91e80b9140a06ec28281ff84323c6c4b68971124207fc4b542878a622b2a142cca704f909960a7924c84a30b449d0417b9ff605ec349424d98ea237c647424986fe06fc19189fd12590916b7b8f5484674964158918a845b4a1c15891a883d3462415892548343468c158927c82cb102c200926282a342dc7288f44822f0df491f9317205d023699595fd0489020604081af026e047c0468217024227c4b54408187ba50740d7808d042e01046fd807b011604dc08f811728ca4e3469882e9009a11ac21d80cd02a207f41d5830d03021f1419a8a99069e020431e81a081031f141a78be317ae2b8c5ec8bdb01021dec0a281a50716209c16692e902c9068612480690f521f6c230824d241d054621d863d011a01340d7938d28ca34c409b811f283a085c0208dfb00f606043e281212b4243140a88b4e83031a7c8f740ff8f8a0ce41a7408d835e04dc090811f28ca4e3469893ef2b4201341db80ff08720c341888393085e037c1ee808d06d227c44f189a512b6259c4b6897509b23562046d465035e037c09b8121271a34c4ad0843b015a01ec13d89c51e3606041118b6517022b2c5a7808d16fd06068f79745212903fe02681af026e048408f946501be0f7407f827906e503fe1b994b713e1027692c9249270e4152026c4ad009a04ea043c18d06e60db419e81bd0462276a040d1752b1a40f2026c4a70872021c256938d0942013499795790a0e1414390843b02f60ba42d586a50d7e0c441b6842f26824b4413291c12ab62f845fd89bd15e50136253843904fa021c2569465035e4e346988137023e5e04ad0843b009a0c3418893f327e23a4495a8ecf01010136253843904fa021c2569465035e4e346988137023e5e04ad083b70876013418a87030e021beca6382e701032dfc04080fe809b10e413e9465035e4e346988137023e5e0417486a508760eac7488279009a2a645878c8b18e602745f0404d8302013407f418199fa333c60b8cf9168e0276bbf83ac809b04dc08b9465271a34c49f786290c5e188c60c8bfb1826262c4c68be9181a2bccbbf8375034a5d242a081471bf61b344118827192601b440388c10302027401982852ac21bcc14385b5009a501a07fd06d055e46aa043c1a101fe12b49c683b7094e12840d7843b03d255e4282817b045a0c4438188f706da085c6fd807d010e09441eb852523e108b62a79465035e4e3409b93ef2b422d2411641e9834203fc2a784ad2b420edc17484a70d4a10ec13e82330626) (ReplayFast.packedGroup 6 0x85c9c08d8d1dc24cec2ff833f0e0a070c188804d035e10ec0668137023e020c9df805d00ea2c244b48c80830310ec0528263085e10e402692d1260d043e47083de815b0ba402681af2e960c34189824901b647cc9f78137271a043ca76804108720eec13c85710b5650dc05691ef1f72225403d853713060dcc6ee8232821f06bc026974b0492036c8f982ab27de0c4c186843b087210bc08782190bea17ac31e81af009a47cc09b811f271a4fbc1b98181293a45ec4aa875f0cba0ce44fd9781160a14dc42983a8830304dc08f938d27de086c8628181050d0aae0d781370242047c9f780db062607f4026843b019a029405080a313e25ec40dd85750b0e08643618fb903864efc1ed90ad1375092621c824884e30294133424984e20922143cb2d180a4be2138d74b009a06bc91f80df2d52343c1439464849309c4189830d2e9601340d7843b247e037cb548d0f04920ab431e8f010a7a0aaa156d46523de03c42bf971903010aae59686c112f20ab49144249849209c6ba5804d035e5204a16923f28ca09c4143c3dd310e415c10c4271885e10ec052827104f74c041314271809a14f2132c049059908d644d8e251fe6394411a8d3284b33a8c33a42458ade0c6211ec2d11ce258ba11cd161043d08d628f91fa82071484081423381fe1f14212421bad2a08f42bf80f88387167c9ad405d998a3b7c02e8db0820714bc57940839f725d14832405d80960b32026c05d024606bc10d838113420134235843b019a020cb958103048e028c11992b1101a04444fc89fd147a011c09e85ff2676162c1ed977b05a2070c1324233809a0f7c02e8123035e086c1c089a10106040c0518137085e08d409e843b014a091c23580cd2fbe08ca11ac9f91c5615f49c0871b07a908ce9f18f1b0469040e02e81230702086c0d78103022641e2081d2b300b9020eba5805d80ba085c10d804d08d606bc21d80cd0106091c05080a313b642ec6fd82e9014a04444fc89fd008e08e41ed8a3d2ef6098410993a1281a4cec6878233048a4f2c2c5825904e20b340818c2884e3162c06694df260a5b943988f2684cb4c14a834259a20e0b3478f84bd1df908e6041805d042e06bc10d80a3014237ec088843913f2011c4fe81010876013485d80a513b6091c045846b019a0f7c9f183d107a6096411c97df079a3fcc0cf814104660a1c7ed8c690c32099459082cd1b1d099618a8ad726d61dc4ba892f4846b526411a42598436020c050805d042e06bc0518dfb13f201349f18218848b1c0c38286fd274208ac13894f1128a140427d84ae8473086c04180a100ba085c0d7843b009a42ec0528260846b3bac728907e84670cb44f141bd857a56b20c8c94b1109020e02e82170436013423581af0876020c42197411f9a04ec9c495a5003e42ec4b281fd315a10bc5e88215214a08e468097f5218a24c20bdc21f003d040e15482bf1e1d03fe1aa8232819f074c62e40838436017402681af010604c408981912c0641e2041c04d019e086caa0930b214e10e402e81af08764fbc9c6808306224fac081863d19ea1d5cc5090e7047a431407f83cd2fa64fcc7d188f481ff134c5a74083835e0134067821b2a824c2c853843900ba10ecad0938d27de0ba42358103062a06dc07f817b0e060f3404141b7a00e441c2cd90de819f07f410d805d009a06bc0c893ef019d0646aa0821708d604c408989f920f201ec44d8dc31fe623ac8d78d14819f086c026842f021e08642fa8439061a0c4c06d82e900ba085c0d7843b271a5684081863d019e06444a683390e3e4f420c8cb19069e01a45fa82e12e664be207fc9d701fd033e85380cf19ea1e4c9fe98a1293a5222067cfa313ae109419c90c5293a56da02ec0cf0202017419f821b0116013423581af0322028412e8257217606ecba38551124206f46b881b706d25dac5c541bdae8e06ec2a8895d02b10646067805d043606bc1b9837d2e823f3409e9389003e2594a368fc5042a1d4c822837082b30c7c11a40cf8276017621d804d00ba029431e405d8436033c098805d06fa409c06781bd00ba0da4a888311061a044409881010436095c05180a1048e022c026846b087603340a0818f02b2139cb638191079a10bc40688fd10de145451e83db13f24d042c480472ef6162c9d08269048a30a4982846b1dfe3b6c79088cb087a1fb424f88632c2a3c8a122d51108d603340e1cc99059a0aaa0c8c287171619bc3bb975080bb033c098821b037a091c02e81912c06409a0c8c13104360134235830e80bb033c16583150222086c0de8257009a063c0c897630872096402e83cd0e0617c41e683db04ae028c123846b019a070c614813f26b64e849858245008e09f498283888387095c23580cd038a070c64c83b3106a1eb41558f63008e09ec840405d8436095c21c825902820404123808b009a11ac21d80cd050e017438183db29320b9c132405d843610e408080a1048e013423580cd2fbe0db40ab805d04fa27e402394992ee63c92166cf630062579a165c0cf0262086c0de824705d2013423581fd06260b2c10982cd061f3fcc8134265a9324d6c13242cd8436095c16581fd01420134bb1843907b65dec4fc858704b24ff44fc846b095e1104166836c85cf36840258b16859b091c19f815704fa0b344da87a1061d0b36a4c917e8597)))) (q (q (ReplayFast.packedGroup 6 0xa260d580b50512006c574872b05f22b8a144c77d0c861d9426c84db15de2bb49c894e708a60ef4578850f0839006e010801b15ea1e3c14493ea8037008400d42898efa0cfc52081ab0a4a155c4428883118222cc144861f15c61ac49cd87470e2e52345788ac705f6399497b88e515da174c57781252b02549a144c33f055a1cfa00dc289148214940d5862b14521d2400d82ad313e2bda156c6b115c50a263158525004229040d5833f282a1d2414442ab8e2e1ddc010989f14820cfc0d5873b282655c2143c1b103660d5457487a115e509e630798c484d74ab4a558891053109965e78a0f169d0896bde830482c7098c8b3823106d905060a0928e82b71de439e414184ca5c6c91840b78876050405b8a68828310ec0ad8a5f086e29943be814114c25604092952714c6058c52a8225298206c419f93ef0202105451f422594ca296c51f83570a2624d20b1c43b02c5056e21d815b02c70ba48c1826b14b5056e21d8a55087610dc53284db0d66056cc778a570d9a058c46388890a960efa0adc43b086e2994b538a5a816f10ec21b8a650282298400987870bc61a0c9f686430cae194c5298a5d143602dc52f854b134e35c41de8a5b035a5e6a0a0c141044a1e340ad8682844b10ec0a08a6914ca056cc5d8a5b044a29520a0c43b147e1e1c341865714ba4fb4529973d002610dc532951f1a9a220c1f0934520ea297c29e83e309aa298c284945302823f5465284032ad5056e21d8a3f02b610ec5348a5b050e09ae17c8a5482b710ec32c8a5306f6195c52e80b70c86150c25c91831ae263bc52a82e914d2295c4c7815b0ee6047451f82790fee202c449826b1c9a1c5c11082812126298a13cc43b04f10a1e21d96d5104e09e6444951f086e2992132c407080a3f8a124d2ef099e1744aee42458042029a11fc0f70ad508d629984531456157c3ae96f4846700d40e5422d805e57e210dd0ed041e3b9210bd015041e3ac20ffc2d903e907a674b820f1f05059e0d1809902cd06fe6568c70835f01949d28f12833f48dc808914f05820e5a0cbc6e919bd05462b685711b65045e3af922a821f08fc4d4876e81bf126c1dd40db95e62fc457440bf95ea14b460440bdadc62ff205dc7330e6a456a05cd1530e624552056c27d308902961d1804b0f31028674c80331e19020e1c0837d1c02567c8e2404d8e8e1bca010c0212b42020c026962320b1020e21d81af009a00840cb8083027a0f7405080b9014a091c05640b9827a1c0c20b933a815b56840d78197027a370c01e95ff1bb2226c06681c3015a1b9405c848704ca07fa05cc89b1ca2350a056c38125c102866e195a1048e376444d819b009a03340fe9481252a03cc2cf8e511a4e11bc7f940838042568404182471bb2226c06690592c0610e405083d71b8638947f982351ca2121c2378d431a4e028e0798a3281431da4a7395a11bb2013421c83df102e4ae4acf4083804201d6a4f889a804300840d78fcd027601348f98ca8804300841ee8075009a008405682e9035e10e40418303062202846609691310e588c05e856f022e5c6478d92ad042d02860418311060610e403a8021015a0ba40d781370242047c9c6946527de0134a4080a32f8e53b402081f3004e3c6c03d90412fb2085a041c083004210e403a804d015a06bc6608137271a0284051c26909da048c0d79481138a01041b540a1835e0134660813702460c54090938d05d207cca408f1b2f8e53b402092c113b60eec03d85710b5643148f780a0810710e403a804d004202b4174818f017a519406d9691310e15b42b792b52e323c6c95692c080eb008403a80a3009a06bc660938d0105028e02680b9017a519406d9691048a621a03ac021009a06bc03a818f19824e3203ac02100ea0134041946501b65a4413340a1b0165da203ac02100ea020e02681af033e520408f8121014627c42ba83ba80eb008405682e9009a02f4a328043022a03cc8ff80750dca5cac9658f1b28ca0134021811501e602ec05c8e2b01b602fc05e833f048e10e41eb96912572621c13180a10b164b4428589830a6e0cc442a822d03d239f4348407581b6519405f80bd048e0084056804d019a10e41eb9691310e098c050856d25a2142c95a89830a6e3c6c40b924c80bb15b42bc86c50e0d008603a8021087602b49ee83db085e10e402681af00ba588c06f810f062221bc041410f804202b40d78075087210bc1ed805d02620134b11923f1a1e475406f843b27ba0ba40df97d30172013421d810f062a21bc73b9719255a3012087c6fd0e0a17c42f3888b1035017602681af087603349f7813728ca4e3409196a925ae043c18888fd10de5014adf91ef1f724d040e193bf112a017429b898308be2de2087c1af026e4b5c09182e9009a0c5438192370db60dcc07f88ce80430084098804d00ea588c056842f08720ba421d923f1a1e043c0df83030622054410bcb4f16b22d445af8b1b16c506fe217843908764b040a8c63d141500860d780ad00ea10bc21c804d08764fbca328d690aee15e4c088fb92fbe06bc09b812302420f7c9f793e1271a519402680cd01be0f34a6893412d2a225429b89831bba05440108b5883030bc451740a181724b4a041d187103501d6217843908760294056804d035e060406d80a1014647cc6fd93ef026e15f40dd8575037e) (q (ReplayFast.packedGroup 6 0xbc15c820b03990ca612d863c8647095c96640658976012cbb98acf00c90c7e2c9820f1212390218cc59312125b4a187c593060b083c179c04b04590bc6010801485df038408a42e78042250a170c4f12c6d0b662448758859704cc0989190855b0ab41b2835f16e90ab6565835915a10aae6af91b6854f19445be83e316ed0a1e010843e84ff2eac5d041b9809208041164193a09619ec82483ff208503b6076902682c31e3c9f6406986fe01a46de415d82c2006a081c905012e151a07dc63d0b4205ec06dc43b0b520112064c5710ada241cb1740afa63255e4a8c406b887601fa027c1d12a05006e081806b0276006c579804f06220c34b638af7158e2bc421b842b15ea1ef4575404f80d6006c579813b05d200845208ae90352013c57b8ae301fe566c3588821116610dc57a80db0c56143439f404f8042290457481a90206006c57998570a6603fc578953d0c5610dc57a401b80d604ec174946500362bbc057804f15ee0c4c1858311158e2b945748ae3264a208c403815d2ac2614c570406b80362bbc08180af0222044c571806b05d204cc0648af3009e2bdc189830b06222b1c5728ae911be4c9441188072a020574bae956105022b8457381d1138609fc76298a12a9d0326081806b05d22b8c08880af086e2bd406d84ab01921ac457b8789086a0c4402d835506e6246a06dcaf5004229046be82e081930324156406b82062b8c010801f1f9a4e2406d8af3036634c421b8ae501562bd431e806b0c5603ec57b86b105de4774255858081f73b0c255985681b7040c9c4801f15c6006c57780211482013c57b85fd1d864e5435284a50956141c578954f05562ba41aa941080d7007c0818ae300362bbc95c84a91d862bdc0278af31afa0dccb248ae8809f136406d401b80d62bdc571801b2686210c57482f9050d006e0278ae905d22b8c00d8af5086e5bb4579404f80362bd421b8af300d60b2a00dc06b15ee040cb9380211482064c3ae87690dc22b940dc884327de0ba4363801b15d6013c1de8d8310b2214441488a5138e2ba41869363158d013e081806b15ee064c3ae87690dc22b940dc93ef2e4e1b1c00d8021024a199c027962b30ee562421f401b824a02bc492842b07961a1c579804f085258ac95f963701f6006c69041b98ef604940108a41036206cc5748af305e6237c4e38827104a1ed40dc8aeb0796013c2878af0837322ac0108a412ade102cc154193820604949d18aeb2a4e2bc40358af703722b8a035c103024a0084520806b0daa618cc4d83bd2a4e2bac578819315ea360c42888811a762bccc2b849f317d064e08181253136618c36a90b530fe60942fb84a1094a0ba457195a1050e35a2081c2a715da040c57981b305b254fc00f813b15de4a9c57282e715ee17f4761842b2572064a173c10315e61abc26b839d0042290457482f32f4d0b6657a8aed02062bcc0108a4105d20b6418682e195d206a4215826d15d50b661748af50eea040c579802114822b1c2158aeb0c561924c1588b11052271c574830306222b9457b8ae3059b1b342eb88c4854f2bb4081843715e5040e0108a410356153c06d84db09aa2bdc57786d5134e0494c4d83bd15d602d408187772f36155c3a4864911062bd4459987f304a1a9418880ff0e75036e1538ae5004229040d580db15d235c41668af681b7153c1c280da854f153c15380db81fe036a153c2a731de2bd2165c01b15ed0a9e1658af7004229040d596eb111a20a457182a700362ba2166cc7d15c50b2e0108a4103565bac44688290f0235c40108a4115d203fcbeb42ad88562baa144c7750c5660aa136c64907190326299873715e102be3ab8765124a02bc57a843715e6032457b9075304a2bb4174831105b2237c57440c9855a00840578af5086e2bcc1448aea815f0ab457587570c86199c064877b05962bcc9dd80af15da14cc578862b00a2544a057c66701921dec1568aeb004229043b2826d0c56539c1de80ae84db199c06487570c861abc16c82cd115218ac13642d98a1a4eec08142cd8cce032457784d70ef61b2c46086f10ba6499c174886905962bcc09d93e50202048424c83b11f790b2e33380c9055a2bac010828985122902064caf715ea03242e982d915da2bd43ab82ad15d60b2c9dd853309de2bc2156c76529e60ab2064caf515ee1d5c3b280212e5e29043878ac705d20c441668ae915da1e0c0d489c7104e20943da885711560324579810311bd03260108a410c8610ac57580b508360324c1542d98bfa174c0108a4105b210ac575801f05d20c44b328ae885b3008452085d30c862bcc081966085975cbc5638021148202d45798af50f02190c16582cd0ba619c44d188af10ae100420d42cdae5e1d5c3b28fa90e1e0c44185837301fe42fc76442cbae5e2b1c5798781004229040d5864326da598499a85d31f522b82156caef0826195c331865f0cb610ac57982cb055a0b32165c2cb059b008452042cb95ee2bd43c08ae1124a02cc0d5972f158e4cd46b8855915d213549a78aed15ca2864185909e855b2bac3318ae101661d942158af3055a1034a7987b315de221c26c8ffe855b2bac3318ae10166195c57a877b0c861d940d594f315de13647ff901f110a220444393350baa21ac3f887b3158e234c06b81d1009200ac03395a30f4e2b943cb83c50985) (ReplayFast.packedGroup 6 0x12d6073802d09761eec0854499891622dc1609176865f04944d0832e891f156c29e40ed81de03b4b04417f82fe21943f084778c6222da234c7df00720b043e044598cfa38da22bd5ff1cfd0b2e03382ca88ab00c42f6444f80ce259202dc76500b5030e0619822887b054c988442580421d8220dc1f90af206ec2b689f303e50e660d680210c490d4609991cc868b07f42e043418b56542a197c021123d0a9e9c08bb484f70cfca074241802a02aa114c29108720052110c533302d06860bc9222821f14cc9dd40cf94460902045c26701fd01fe03f98ef291a0cbc04598bb253a195cb9e878f27da35c421d810f271a068478d8437019e178413d83e10ca1033e087938d036204dc08f832f011662ec32a86571dc20684c77948d253a3c6c1538437016e01fcb9e878f27da530419f8d71019e0da41318b8b0cde0884683822926d248ac1a88b970aa5033ec5d929d1e36194c21d80cf2bf60a5caa6826b29f6205c7b08f7108d624aa067cf1b16b62d8c5af84d9019d0a9e197808b086e523403f98bb0cae5604b9e878f27da460c1748d71298263bc867964504f610ec1a084373176190c5c582a7171e2f04a848b9c854f10ec1a098bb2c8a10dc32a8013054e0d441da8e1706890d465c584d91712597c5ca4345876a10ec1a288db31a609f42bd43459ab20a641a0c36901550a9e333893b30321b04bec901924a20c64940427b8876178491582a684530264337834483430cbc04598bb0caa06c4087837d0cae35a2087c07f31de5234197808b1ae253048c181b10262043a0b7d8371f0d043ec5d929d0f1e4fb41be843b021e0da4a86834104c5043e78d958127da10ec0879191255a2d8c5ad80cf09b210dc5af40cfa10a3bcc1df914a80ff0cbc0459581230606c421d80cf27224fbc20b84a500fd033e197808b317604943c793ed036263bca46929d0cae5604a60837d0876539c9f783d703423ecc00797671035022e114918331de35c40b794c106d20e6413d808b06fa06c409289a10876247a045d8ef29821e3ca4691831ae205bc1148369073209ec12b841b0116174c19f82e9086e10ec067874d0e9e0d446318a911616520c643435195320d4454a8c5d161e309408e81a301661ee40a28c6486a35a140d381ab1489033e54c8a5906a2150c067441b8cb226c427e435198c62c2c64383770e3205141a840cf95321dcc0678b7318ae319460e84d91a7d033e54c877314b20ddc38c95990ea222fc3fa86f70bc218e426584d9019e234a1ccca990ba60ba4a46878f06fa10ec35293fd128e42bcb9386430cb2195c21b805514b21dcc37988bf0fe2566460e8b7318ae2a24c178c6084f708a41979183087610dc1ee842d00fe14f413d4265a5a2098a114c3dd04520cbc21d842d149508a66b8816f1532530419f918305d21e3c1be843b14da10dc5f08ab917ba08a432c83dd215e01fa114c16f29820cfc8c182e9087629b46b88a99086e2f8455c948d31de4e8413283dd0cc905be1ee816e834310ec8c88257007e08a20b7c3db06fa106c0b798ef0f1e19e473f8d71215e06840898437234a14f433941a182de0df48c198ef0f1e19e420d8e7f1ae242bca46843b086e01fc0d0811501e658aa0b7c425083611ac1be98ef0f1e19e473f8d71215e0cbca60843b00260f6c21b85e50bde16241cc94e72c561d749db80f3252a11ac29e816f04c6186c46e416f86e205bc9d89092873311ac37187410ede11dc3908398884b0df48c198ef0f1e19e420d8e7f026235c4857948d0876004c2bf85710d3204ac21b807f084a14f423b44259ae20df485781a1a6ba14f48d2983f08be205c0d0441b9ae20df43c78679298263bc0d8841b13de4994bb1832112fa4fbc72e441b9ae20df43c78679215e088a20bc04309464fe2197cd7131de460c3c7837d0876011400a8e7907ae5a6472f89e1065e1b8a20ad4fb00360264528429d887600520f3d2a10b12079c14e440db10e04ea1f1c6bb0be21c321c1c963070503deae484f10afe046c2338e3901ed0f4e20983c287a3082c11643cd928a007a1dfc59303710eb615190f0872f008402240bb809657a4ada40b9a37e02ec05c438d880a24421b7c405220d08760a1884327c2200c10e4229a6de3eca0cdc13100ce04cc2e14189a12e51fa051c067007e24ca034c0210155019e0108069253e586c033408381e65b3a034c0210eb60624034855f00eb00842548bac80d301a43b6819b311639a2034c89b03a201d410c807500d2020a03ac67d08760f74033cdc31286373c1fd8de68007226444f87e70f5608a4001806680d3226c03480a306de37846dd8d0b00ea1b9449b93a511cd0dbe051806907020df417495b304a5028e05187032b49028e03495a500eb0e04954889b03a21da41be8ca080d3226c0e8821500ea028c0fe837d0e060dbc36080690719028e95c81fd048e226c6e18ff30b3e3764240846f0372349c0518d32871b11ac2568ff287173e0412a9152871308243f19524870b1804232436386c6123c244914886c740442409012869f0d8c1a7437f894e63ca065c0cb04cd0dee1588f5286d7183c3014349806a080ca4343458876295404c8aca83ff1d743aa894903fd016e3aa82d500b50cc658988d085bb0b7410a432fac5604940d885f9026d0cb600a863e8567124c159432b8b3a))) (q (ReplayFast.packedGroup 6 0x8e22dbc06713c516d60338be68b43019c7d9442380ce108a2cdc067238504ae033812a8683019c1a0459580ce17322c3c0670c25160e0338fa48b03019ca0b457d80ce53122bdc067283d15d6033945a8abf019c6ef455980ce423a1a8c06706a1154e03390ae8a9b019c7ef454b80ce3e722a3c067205d14de03386a08a5b019c7ae452180ce171a28fc06713c1146e03389a08a2b019c34c451380ce2672288c0671301143e03392be8a0f019c4b7450380ce24b2280c067125113ee033876e89ef549c22995cc89d70084a3d44dba222441c2029114881f14a40d3951f268e63521a7d00b202a3ac41be830485ff003c7374293a7b60c2c14982ff065b5a2c09d42ff8486627c149834f27b64d7c18586e51e9a43cc8879117221a167423886890d6e22ec3f0832b1dd10a4e26d830b0e1a4f6c149830b0042004c17f85e9003d0bfe26d840f0486627c07f93db06161b5c16286e50e46427c196938903fa079411d8f4d222a43cc01482ff09d65f2a26dd3db0526090cc14830b0042004c27d84f70b8a14042c4861509b5140603385c51f8624f211dc23b297913ee2d184f7861605ea207d3db052660a41858021002613dc2e4840f0c16169c2c444f7861613dc9ca89850f0e18f227bd3db0526090cc14830b0042004c2e285a10b123a5426dd389297912d688a83cd9eea1024883432d80ce0f320bfc61100420cb20b9c00f003a280c50e415d86d26362076c78d021d037e780815c80df10ec31a86330f0e19f4009909a8017002c031915700de5fec00a891900ce3c6caea81fd073e18f433f80db1eb901be005806322ae44ec03790152cf6005492f840102fd01be005806322ae246489d8f1b03fa09040f4840122a25f44037800d073e005403385a91eba19fc31e406f82023bdc2d489410776037ca1a83d708d6450c25a9130801705cc89184f722ae3bdcbe8806f0016136c92f400b87ae44c4261914308ee002c8ac95c51f0501be0b991231dee00bcbe884f722ae0f5c89890152572284c27d91510986250c8a1806f08e243b415880ed1a1113ee0b9912309ee455c26dc40b09b513de0b9912309cf00549ce44dbb1163e0a0b9c17322ae0ec4022891882ff02ac7c1417380ce0ec478d81fd081210147c191512baa01f4b22894309ee05cc80a84e709e2450cc07817f22b224647ce859b21da032446d418f91ee063c07f416b80fe0c52032c02f00c9033e03380ce82b7147438b8147034a209c41087cb103a22cc0b594570806056a268cadd012e2d82207ca0714610cd64ca8a7300350cc628d840e831f08ac19a818f06610e262da83888703019c02085c286fb16642c9915686f71964b50424b801a005c6fd4073858201ca033d5a100ce0dec6f64067ac06019c12585011a9200d427d8de11b3e1f643cb84db1b76134444d81d107020df42d598b3062a3764a9c8dc886f7019c27d8de11a9200d4aff8db911360dec6ec4501913613ec6f080671a921b941a444fb87ba134226dc2e92b49134626d802109a202ac6a484f98136026400d44d19a160084268889b1b8600c426d85911b2e199c055863d1725136e123889b09a20efc68544d19bc213446e18b931a920ff46e7860f31a1134e0108a8689a3019cad044cf8d2e0dfa083c02d020d132e0108a54893313449dc44918d0219e485740b7816e299a226c20914690fbe20f934087a701ac21f43d198224f021c1c38312c6124423c92708773626442e41af809606ba119c6050f9d01363a1804c810310247ac406f80c6132c019823301020384078806e8467132c8318091808661f2040c08100660ee4048987d2031024604083b9098a3e0c031809130fa41a2048c3b930fa11c42cc825500960f4481983d3046607f410080c91fed020603184cb098a00cc7c182550b325004040809120290f4e25d86890fb21e5c42d854d078611247fb841309ce0b447ad83ee8123012c0739277093249ba040d401006601be262804b1f0600d40318081203241a483190710d121f4c25d806f089a400442e92d110720f4a040c04b04aa16641d18081006a4a0493792eb058211fc04844cb893636a2040c04b0016126493b40338b56129ca4a8063318600442b592b9098a3e0c01980811d7e3d0407282af0d1a4bf47a387d9097611cc6954081898a012c7c1803300c6630c008856b2572095401a85990746020483180e5055e4bf4c7a93048103012c0198255006a0e8c07484cb2dae4bf43ec8795011e0202265c00b202913161eb913089874dec24d83bb001e00448fb40ed8b3221943f08631039d018e30f80632bf644ec1fd840300c63efc1eb8eab1f96012c755859903d208b203ac0ed1465018e89d83fb00c6448a039c0391bae56b476987de80c74af403195c522b1018e8a58075257a44ec20183d708ee12f424586050e62018c03989130985038e2a784e480e71ca4396848b058222dc3ef938501c61f643fc80390dda1b9c35384c5133d018e160848b116e1f7c9c280010f5600e403180cd00e513167968d3d1a72130c2db85bd112e61e414644c39e823c2c24d83848213029c8b380aa80e7122c16088b70fbe4e1407187ab0fb200e41d280ab2226095c8988ef71bc64344025810900c61d9c03981a3235912f6123806888ef11a423b4075a57a01d480a44b780425752094c1292c69) (q (ReplayFast.packedGroup 6 0x15142c784e306d63a0c71d804b0b661f3c30289431ca50dae220847106d5138e1eb82b28947150c29f85f8892737bc1598d3d1a5e11c42ec83d71a3d0fe615984930f2e0fe415983dd0a8634a473995b507ae38d2249c2b307ba37bc2a1853f10da124c7338e730dd2138a249c2b307f3128cbaf42b380420acc05486190c16124c309840512860fe47304613856618643058021092602a474483fb1286395a249c2b30c32184c6f78625092602a430a8e7a8c4b02a46bd84051b0118666f780a91c520acc3978e208c27346415986131a6918562028e828c2702a42028d408c1703ec0548d5d080a356a300c07d00f61802159c2b31b89180e6c083fb1ae50ace3058def0c0634bc01886151af2184cc3a82b31cce20b4278879726a217b420f8e3a8c2b34bc0188def30ea020c733403b806200ec68146039bde343424386028c2702a474183fb1ca5182e07d860b1a9d124e24986038a8614fc301460b81f6355c07d8def0a8614fc2438cff0c0759a4afa4445888a61ea2fcc6e909b917662a1853f0dd2371cae544838a8a150c29f987086d715142a1836b107a120c3058e448907150c29f86e92b961374c368e3486d7150c29f886110e261cc26e86e91ce50a462a1853f09bd03ee07d80a91bde0a447418e2907ae0f747238e8d1a82572c2c786e90f2e22641078f12852303ec6f785450a860a441b58dc507ba39147408d3d00960f0c41e886110e2100c72d85d90bf211ac2388483310e39cc9bd8e868bf30f74c398e730986102c74345d99d02150c29f989709bd0dae1eb83db1c4d0a4607d829106530f5c6e242919bde03ec6ed86e90a8614fc1488e1106521374436885b080661cc7178e350986102c71f43299bde11c42418e351c7e130c2018e2e8523376c37485430a7e61a20bfc2551c8103ee6f780a901f605fc01b80a91bde4b6441687970812391c2f68d4082ff02a41ed829102fe10247464291815237bc07dc48701f505fe6f7803701520ca407dc4091d0502a60548d4b05e205fc307819701f618ea0cbc5450a7e10ec2fc842d086e026c557417f82fe0a441fe8dd082ff16a41788def0a8a14fc1eb83dd02fe180c307836b0cce19fc21684371bc6376c51b909b032d05fe1ee83d70b52150c29f85d91c763914374861309ba21b441b988102fe36b2309c46b09165a446b745d98a8a150c2ec95cb0c170f0c0258d3c8bb320f441d879710e2211444c98811bb6378c2d9858f0b52150c29f86e909ba1764235848b0cce5a44b218d648c07150c29f8e5b1c5e394c37495cb107a21c426e846b09165a446b9429185e215142a180fb05220f6c68c8e1100960f0c41d88450cfa590c99686019b56620470a42919c3a02a46a782f11bde389c374829105e214fc30080450e1a306404d8ac48c030bc47eb43298a8614fc1944073841e01ca1cdc39b2a85109697f95ca8653369c96c40a99bde02a4194825d1b4a36fc686802f116a1f6441b98811ba217ac74743298c7a10ec12040a99bde0ca4010825b00f602a433e84251b8a34346f1803f1ace124c1608b348bff6194073879c8bf3151429f843b086e10b400a8c008be32184c3245ed8a8a150cc3045eb885e00522f4d5812f6917861ee940889db06a4bea4465a87a62fa166c78d0d05031e0d18d4680c310ac1ed8d8c80bf156484d4027818e31240138d711872017c189830b16d630ac6108061188a4f644d381f504db0f6c78d4061804229fc0d4878305d20e3c4118807004e13b4bae95611866074478d85d30dfa1c146c488150c8613ea02fc02700be05345b5405f818e31240138d7118721e0c0fe805f1e360744b61812d0bc231140108a7f004e35c461c81a9071e43dc87e88230976201c87d956108ca0b3202fc02114fe009c6b88c390352031c13680151892174c1ed83dd0bc2599440a8ee7220643dc87a864700be01841e285970aa9178617b8c20859b4f6c615426d97a6031c624802114fe09b4623842b187e02d432494fd15f909b60638c49004229fc5e9942b15f9031e013802114fe17dc21b8c4703561ddc2168c3f0a4a155c44387b3018e2f4c04d956e818f008453f81ab0eee14942ab888d1052009c3c384ed00fe30e4063870f0da61b5c5b588ad1855031e17487e4804f009c0638c3881874a5c1ef4027804e030c21b8c46818f01fc013c0271872031c62380c381861f92063c02114fe009c61c81a91892312c2158c3f0bc209b2061c5e11895009e6248c4b004e10ac61f839d0c920ba4181830d185630841668b6a804f3124625802114fe311c0d585e916d6175c2f582e906065a146158c21188a030c61f94f30eca009a061c6cd0bae4d8c45488c125ed009e18193d903ea049401380c70c81009e1e5962b0c021b6409293d9036204dc610802114fe13b49db80f30186009c021803f15fa0f7c99d80990b7117ae6258c490bd22dac2eb802114fe06ac0d88c2105f65a144218c448bd3312c18681b11086311426c86c12e16453a2f0c2f918411176013845d1c2517563ba95688ba314dc2a645cd99061ac467645c9855e56321c1cd8b07063d7c80c42bb9d660ac415d45c7803606940d18a6e88c311840178d1c865f0b44932406780ce0cba03ac06700e903de03380f68923019c24845c380ce288a11fc067047d170603393dc8b7b019c660423980ce) (ReplayFast.packedGroup 6 0x35dc01d8054810700f401b80550042250c1208e4f07f639d2030c5430a7e018202ac5430a7e11bc26f85410a8621b4438885b106201542244061acd21322002c00500c20ef41ef4005800a37a417885b0800b0184041846b000a38742418d18800b165c202846b000a02a4068803b076620b43cb85ed1a52127469a40d1815212ac2528e6c8107034400283fb0106101407d408387f6165c30f8005006e17b43cb882d080a020c7338e4f260601f42758d768107046c2e281bb0bda1e5c41680a90b4600dc34a80eb0b124c0c06e80f70106180a06ec0a90d2a06ec01b8e571af601f430b803f275e54dca3d845d09fe037429b411b806217b43cb882d076621043d680370152065c0759303046603dc08d42338bda1e5c416930310821eb405486031b222ecc22a8e04832f17b43cb882d000a00dc0548e671cda4c0c03a8d76823735ec6cc8bb308aa08ca07dc0371a5234d407b8d2281d700dc73d80f71ca503466e28061815216ac0028037252e11ac25080d11ccd001601b80a90882018400295c51cf64ae46bc847907ee34ba002c061000a3872030c005006e02a4075846b08da11cc03092b900ea3882075c5430a7e0ee42a285410a86112c22480090aca0f2441e88710521018601b80a903b235b2002c5450a82150c030846f01d6112c2248005032d03ae2a2854310ba218441c883107820f0c2b0883e80c300dc054806108fa11d46bc80751cf50186030882d0f2e046a030c5410a8608d42258449000a01562b183b2806f03ac02a806104f203ec01b8d7908fa619411ac85d1072046e2f68d2e806f03ec03082791a9603ac01b85450a82150c237811b089611240cbc0090ac615541e1411b81d6018413c80fb08de352c01b85450a8621744308839106253841e040fb80c209e40548235032e03ec2ae811b00aa03ac6bb8e67091203462418d2880c308d40cb80fb0aba156c02a80eb0762107c068852100c1046e278811b047d09e6075823501f6352c0548437087209e42048e46832f065c11a4279802a09e211acd4b01d60ff42048e61045203ee07d84251a9503ee6a584071a960e8404c80eb08120dac02a83b10152150c29f802100260e1455e8023079608d46c08e4709e20facc4e80fb156a3a342d1839a874314fc1d0802114990e866a580eb0a7e10242a28b310a862d041b58055006e0ec41d080cd011e108411a8023079613c46c08e751c8e62742ff804b1a81108629f8545085a2cc21b5cd4b06d6101e21d842d070b151429f8b3101322aba1b5c385048e02a41b5827908a10e160108d4b0a7e25dc00a845080ab015420383850a7a0daa1c2c055070a02a2074c85f01d1101e0108055086e08d21c2c4ab06d703ac6a583fd080e395a11ac0eb1a960ff420480231cc108ce70384811c11015602a8197832e11420cec2350eaa0daa0cbcd4b032e06740544055815201542228431085e06740548055084211142ad8513319e12ac1c28df50465111602a80a9319e12ac0758d4b0a82150c29f844519de338c20483eb085a4c6c249444580aa107c05498cf2c5501561c280a9319e1114b158054888b02a40758d4b07b61024119860f032e4c6a119cd4b01d600dc73a8dff1d063a34074846f2832066a02acd4b046601521c2c0eb1a9602a42a1853f25525a2c2298385319e358c0ed800f088a107c215954b19c61024249ce7508de3a0a222c3f30ade52521c2c0a925525a2c22981db001e11141c298e708a303ac6a58409080e3a22222c5410a8614fcabc8445083e10ac2284453815215142a085430a7e12ac252957925de33bc2158cd488a3552c67744458a8a15042a192ef19a910be6a5840901d510962a0853f168a02640108ac086d71d4c27b40eb9a960dac07584251ada10bc2158439086e15142288a491666026c222801a88a3151404f809914e22ac4222c015311d10be2a285410a7e10bc66d8b3102be388429e8e1d08a661bc70d442f885e10b429f8451149a2d1c04d844500351146216842f0a7e027c04c8977158611162f5988e884b352c2a1853f04662d0402a842f01322af2119c5450a8610e42158b2f01322ab20cec5a72b8503ae1b580a907ae0f74075846b094206746818d1f1a5261ac119419d833a0fdc71d83f9b0de38d21fbc5ed090620f42f88e66833b02a42d585410a8614fc6bc8d6f1afe35dc2f687d1107a1a1443898ab09b903ae1ee83d7252206746818d6f01d635fa0cecd4b1a1a0f5c0ce88410bda372a0cec0a90e22004400683dd07ae14fc3d6819d1c8a3a0424186c9009612147398a2511ce3a1ca758a2709e607f46ce848f07ee15320cec7e10f5a083c0bf8e41048e06746f98e46833b02a40cb819c86d73714159d2b9015108ceae585ed1a7903a634680e908a1066e2c883b281d7083c07595ca81f71094af540a981f6352c15980a91bde151402083dd03360fe423583bb07ae162cc429889312e11141b586e9091636046bb8d6f01ee00bc10796e90b66012c6b986ab046511162a28d791d0234bc2228e3a87f3376c15983f9033637bc2ec84930946138e1eb8d6e894737bc25188730fc261ea249cdef07f217642718d1e87f30acc1ee8e8107ae39142418d3c8337008415983dd008237bc1fc84930bf23a04238987310ca1f84195819b1c1517e615983dd07f2124c6f786890152))))) (q (q (q (ReplayFast.packedGroup 6 0x10ec9118a6887630ec45b78adf004229a4059952e8763153c0da8adf17ca1ffc5d443ad8a4a5e0a1d4cadf00422f345d493fb14d10e86123862d012e532a1cdc4e91efd0e5631585d4870b09a4a314377834a06a45224195832a13021bac11306e906560ca881a86eb0bc401f804306ea14f426042c985660b221bac03f04c610ac968804310350b8e3ae90230b360b8a1b5d7650b410d362f2925c81170cfc04543438f0e506a19bd6970cb6197c50c43298cb2195432b93332ecd0c8e27d93950b2a1c2a18ec46b0e221ab2165cbfd087629ba02fc5fb00bd0a469c0811313f2044414842838efe1dec5fe42398ef262a44dc40e981d2444211bc71905060d3418e40258e3251a4012421d880a3be20f1d70f2d3907361578eb0832b4b4430d842280e7122c039418d80420b2a0c2c1232c99040e33687b701a50256360970f2031015e02283de802b015c96b85c51e0a07f400a8ee721fa4414017859d039a1f7c3d588332bea43d41ec8df321ed015e04a92d70592005600a90d50bfa4b5c01085fb03fa015c235813b095a42242f094f702b1015e2fe86c0802b43542fa809525ae06340c281230472008402b81950652078c1918bbd0042005409d836d089e098204ad2d721aa06340c281230472047c01081fd00ae06540dd87390532040c04a82470456005410e8ee721ee3c441794095804207f44f68237043a3b9c88290f70b3a012c11680ab0129040e86a92d70246047c0ca81850e724c64092802103fa17f409d92950b7a17840f6822921fa3dcc08190fd21ea23a487d4329802a1782191d33d072a1d5c19142dd835202d43a29478833b14cc0ce40df84ce037a075c0eb1e35030e28c80c285ab018c94242b385720eb2011c0210045029e02080ab014e00548b342918b8649ca11ac37906ea0ddc64a40db8bee017e3c3865927da017c11a86590876004c3c393ed01b61c342898a2104bf061c8b540db846a19643c393ed0876004c06d855f299a0c4c12f42358f0e4fb421d80130aee15b484d82351c61017e02f85770c224d9c27e83130f0e4fb402f98af0e19017e21d80130f0e116406d805e84f70d7c4b442798a725cf49154009ab5a1f7c004854884bf1e1c34184fd0c22286484d425d8a623244a2e425ba4ca5d8c2e8423f83ea151cb5d921c846b10ec00a85f70fd1016618983e9075617f476193e5257201641ef42338e925faa0fcc2813141071e963912480e7163c03941978dd200e41608dd71bf21f742b288a32b8d063e20d8f1a818714945e14037806e1e1c2fb86830ca656042f181970876004c3838a19018505ae29d8d7c81870f7c2d580c2825f1b5c90e412d8efe13b2022c07f008901ee1b19009090a447a022c19707b60f5c216843700f604b421d80ab025e095c1a180452b025754174937f2d863c6c0b5818f16ba1b6c8a486c113a1063e21d819707ae10b421b812d2baa01141ed9581025e05ac03d80ab04ae0d0c9bf96c31e36091c23583d31c960db41f7945304fa4bb20b5c5390a7a0f4ca5093f107a904be1eb843b025a01141ed80ab086e10b4130812f04320cdc9f0937f0456058447b8ee10bd2136a097c07b271a10ec05583d7025a011413095cf07b65cf4aea8437085a04bc78d833727c258b4b6196b302c217a4a42827d031e4442097c43b01560f5c096804504c2573c1ed973d2baa10dc2168197038e15e41ea812f02c208aca428539220104be2b8857f0af25b0c097816a838f01fc1ed83d7086e01ec096843b008a02ac8b380a7038e0984ae7973d2b02091cb0495d5085a065c35f856d07aa07e49c884c708ce17a428441f988d60ab4a42827d0a7212320e3c43b008a0ba403585ad0a7a50fc85c98bb0db504b609d807b885a0f5c1ed843b038e049ca3d93e100ee01eca11821f0259071e21d80a2832f10ec0cb803f085a5754053919f00ee01e42819824832f065c01b87870876004c1ed90750d05065e0cb843b2c11065e1ed80370f0e1a0c21681c7233e1e8ca1283d5086e1e1c0cb875f272253ac9c69484838f10ecaea41978b060fba0c9c36d26560dca08dc53104bd03ee16a82dc81ef10042058f3a81d725240fb40e9856a43fa06ed0ef055e405a002c00529c500f601e803920110226044827b0be503460c982bd075102a6804900d07f6405a041c22305a20ada037c53703f101860108a74807711bc8864037807610ec0098061006e53b400a8e5f0abe007a01bc0610cfa00ec2d38787087600dc37d851f0c7e156412d825d08d601fc185806f2baa106c03b947b28c901be1238f1b055a52a201bc43b002600dc3198458806f00ec33e86770b4e10ecb05863f0c1a00da030c43b00260184319831308b1018601d867d0cee087c718860d0a9500ee21d806f015500de3c3821f0aea049a002cddb007600142448060800b00ec002803701520ca470880410e2212841fc405583624fba01dc005007601542718d6c80ab00ec01b80a900aa020c03e807b004204cc15986011a32380c70a8dab108e00bc10587ef0fc202ac123938b038e0c5c151968b1be1020e275803680ab00ec010803728f600dc054807700fa01e4698850f2552390c02a95c50c02386c0748df080ab00842a285410a8614fc2828b3f19aa2aec67784311afa33c49fd8cc2807700ec6b3803701521294baf403b8106) (ReplayFast.packedGroup 6 0xbc433f807f072e16a4061852d280251942d494010a1a0d1cb4c8e5f06fe33640ff8f1b1d160c241b982aa8187008403f82f105d2030c0c6837301fe027c7ba40c3872e51949c685a905e219fc33383470042004c27396991cbe18fc66c8d930a3e07fc78d80c322a2421c77a8593005e081a1a3c67d1ba61702146c28d04350a8629d9856838f036c9a084c0813f13e40e3809f0541071e52387a1149901ee1b1807b2241062e2fd85fd1d2100262cc80092f95036e06d83ae830338ac9798fab093e349206dc38d038d009656e81811772008453381a301b603340c58b9b004a2f2429188e311064d141a58b80804b036c06680252c76036c0668025174e0d1c5df86cb03022ee426b973883170d1c5df80db019a1b2c0c08bb909ae008453381a317021acc0c58025174e0d5c17c961c8317036c066818117722e043598105068e2efc26b802114ce068c5e4852311c6221443484950882110cc518bc481b72e0406d818117720d1c5df8379179213540c5834d178a1104c5140db83022ee41a38bbf06f22f2426a852317362e0408280db1ae22e9a1bcc379004a2e9c21a96c886f3615c5c08025174e0d5c0c08bb9020a1434010839514cd0d1e0c08bb9068e06cc0128ba70a5e0d7c1bc98630882210c17496d51702208c41381050d6a21a43e589d9092e10240b64379868e00945d380cd21ae0de40108a67068e00945d38181177214bc1af8395adaa2024413437983022ee40828b80868f2e045e4877703022ee429181250042299c0d18365068e03344d383bd31362ebc05a841d2a3e1d2444188b313a50d369c98867256d0d1e0c08bb9020a0d94291802114ce068c4718883268a1bd20c0c18117922b740108a67059e2e0212fc33f04be51d219fc65d213e198450c433386d2627a17ec529076506060768add004a06045e2853305f906060108a67174e0d7c0a3818085fb2e040108a67013200945d3835f30ae033417c96d52672209a012c02114ce009405e84d11ae2033417e8773015618f40df80ed100a3fa42998bc485fb2ee46b880cd004a02f45c081052e0900969ba87910042299c0d1833f06d22e045cd8d71019a597c5c6830302464eec9de850d020200920c0cba70ef203b4c49412b8da21a8a06dd3d7268e4a92068c67d086e17940fc826122ce099c06d85fb0876124421683dd00d64b4429e8b5d2baa07dc22f947b217203445bc40db8d0219f417e865922f6036c0fc82e90876004c2f7842d07ba0f4c133916704c208bc115834d025601fca3d85070a2a4efc3e2834703010bf632c80db0d02154a0fcc3dd087602ac33e81a100d6130421b853c83431c0c248417582ea11ea01dd10f0076441a08ec3ad0e1a033205fc5991da102f600d80bd1812008453b81f9181e13e405f8c1705fa062c0d0840f182a0cfc6a28bf2817f59bc0108a77017a02fc27c81a3181210ac60180b501aa1ec49a2816d020a2f8a05ec02114ee0e5460d8773023a02f45fe97d7104e006c11cc5311ad504761ca8c1b004229dc199801b03f2303cb638c150472272c5f58379023a1f242158c02872b008453b83330036615c2998c1509f2273cc268bfc8667008400d8be3182e0b3c53b40d38c9e034a0fcc02114ee0e5460b801b03f230240ce8c1506662ff427c89ce86670e5460b81f91812067460a801b3042306c7d88239804229dc0d181012f522f8a0fcc395182e07e4c108395182e06cc9f78395182e07e45f18c1b073a0c345b083030d6611ac9ae86c1159a60fc50941f9804229dc5fe81f91836615c1498beb17c6143400d81a306b20bac1c3882709f24ce20fccbfd004229dc00d81a3017a14bca2e86af104608e44008c1506662f8c1b9810505f207e416143958036008453b82cf17c50cce00d8bfd0ef206945f9895917c50bf6235854f0a790b3e1b281a08577084410482ce854b0aec15c82a4855b068c04c839484670bf42eb8997071e1d2cb0740ed804208cc86c850d0a6214640768ad8846714ac2988ad481db35f451f8ad10352615c07680cd15ba18ac5688acb055a08cc19943f786060e721f7d45d10ee51620d0c777034254ba0c7c1fd031d0fae6e6963687b32e1c1ec43e3af3a10fa1eccea920f63d3a1e5c709003d0f2637780cc84970084009824a87730f7cb3983f2876333ac669966519790eb68ed8db521f9079e15f92a2837706ec0f3426b848e09aa180c301043d02ee1d180ba8493092426643a9856646e21d0c3e312190a9680c90f1054a0aea163c531051d06d615982c6826b13e453c809f149d03360da8bcb019a10e453440cd836a2f2c06684371799033609a80cd0cce2d8c1d08ade826b06d45e58135004201fc5348adf179a068c3ba8a9906ca0ea45dd895930022e721d4c775036a2f2c56f802114d2068c09a8791021e2f1c315889d2a3904d609a83a886b718ac295825da8625faa09acadf17520d6c5b183ad0cb214c421d889d06be1de40da8bcb0f1a09744e790db02022f1c5ce822b28ea4c749b780c5073e04d21d6c43b113a2ea41af877914d251f45b7435b975210ec53481a91d72209c04b835b0a624ce20dac3ad16c6153c0da8adf07622f3421d8a69076716eca8f81790ae6220a1d8cadf075a2d8c1b39378875b2b7c1d88b9d07662f3438c8353034e0eb21d9cadf07622e740a283530eee)) (q (ReplayFast.packedGroup 6 0xcccc45819280b7008418b8311000a027c0d9843f08260f5c0c1800101220f74185980b2d2e0cec199861b3116022c135938e801f0c5c000809107ba0c4c1858311013e0ba42868299053616dc00c8e390af206ccb16836d11ee3b2411884cf03260aaa002c0050022630c1ee8787062e027c8e9400580020c5c185978100b61e8a000c02100260c5c007800500021e1c04f83e4800b1c0425385ab0a2662bca128588800300040d983dd30160c5c189831101de027c174850d04460904126862b2fe1000618b831306220f74c0580ef0446090478d80210672622c18b831306220c2c1ee980b01de04dc78285af0ada048400785750ee207cc01086e5013e0ce41eb8323087e104c111850d05d2093412084c32522027419e859300023e840028324800340647a58f4300023cc2002c1cf0fb21e5c48b95ab08d60b0c29a83bb07460f040e9810d0faa191425f82350c421c54002433d9e8e3afcafd8f551e1641c4489409d8826130c10795fb013a012c1e288410fc2073c05fc59d017d0c8e18b83dd301603bc1914339862e0f74c0580ef001e0ccc191c22306450cce01094651cd10c8e18b831306220f74c058241061603bc0d98789271a174478d42418042009452a8b7527f62b2a077c0210026010c09981310952500420b811526ba0f5c2b7801d01de090421583b929ad090621f84231e0508c68b78b7e801f0f74b4b85ab094e0c5c3af940131864e340078e19048214ec285842b0af5023604682630462581218bc3172ba204ea18bc70d094e16ac20642eb86ea04ea161c2c305d64144245924a85d711cc23890188587414c928847f248d0a3e1e89006843b3bd410e8eea850b1bac0664283841e3bba120c4a70a7908de3c1828317fd08a603196d8814f0084053414b8fb2181c0a54225a5721c32104c0213115000625d847309c221b443987970f8600041e342078942143414241f986ea38aa0eec70d1e36075e4d580cc83ab17ec02b41d38456424a0dbc03d039d06a604f826703f1068606b813a8283008400940ab81ae0f74010813b0282539405582472c124a542358b6881570084055814181ae0f740a0801f03164ca20a0c0d702760f740d082f11d3605020d0c2f101ae0f7437f86f90bce098c47f968d06450516315842681af06dc38181a10b4606a42df81450d8212ac253846b03ba0c340fe809f007a0dcc12380d6836f1c0c0d085a3035216fc0a286c109564e34253846b03ba0c343af833911ee06da0d4c1450e0606a42ad8552828b60e40a298430d2a0f7425841c7a02e07168098405201106b646794a8828b60e42d18703034223bc0108013013e04c409984ad028a1a1c4a9850113f201e404288dc8353068438193f30aa60c343c94145b07212b4381809f1c96071a06cc1a9035a29d206bd49922c6449480480091dd5028e75b82af1dfd024e01080a280cf0084b04404f8366019a001c0971ae2000c6588b39190232f4a26881f10220514ab9823705024f6c64e4003812e35c455a8003004e2ce465e8783012602d4669804f28c25084603404f956a35c404b8003004e024c05a8cd30482338c65e81a9167232041ab944b1046201c40081c5193a0bac0279560812732f40d48097167232041ab944b104e215c3da8823100e20043c186e51a6e51e406b8c070126071464e82eb28420ec466980d91b0616341de93ab134e0824ab08ce2838b32041ab8a1f0dca4f6c1859693050204ec5db810105ee43f416181c5041e139435494390c8a21b2001cb39062e32f43c18ab503521b9432580b31a6e32041ab947728960894413881f0b1a1ed43f8800310f60e244694003835208942c680b30c961e0c1759373288e36dc303820903ae075400185dc82d704041d54097812e35c410340979906025c012816b038202f20b5cced040e320c59d85cd0d8205ac5f28cb30f8e597c67583f7193d05ae64182070362025c01282fb02d60c0c882416b804e2cec641836502d6081c04b8025193e597c0e98cb306d2055c2a390aa82d733a41038b3b00422adc0b58ceb04520bf4a418c09066632ca114cb3b19061734a5d416b82d6081e0108097004a32fc1038ab71676068c641835705ee0a3c1c342078a622cea04bc207067a08a459d853100422adc10380bd1336209c59d8367012e4ce219ecb3b017a008455b82fd19d50c2629382ec8453529465f4207840e32fc59d8021156e5294c6c8ceb06d2520c65942078452081c174814c84530cf4672834719da0c244138889069633ac26c822886970d1c676830910462304403833d19ca1b2c9538c9f2ac2074410c8c830ba64bda1a3c33d19ca2cec1a396d519d6208c68b8807193e55840e883130b090cf619e83130daa0d1c1f48cea868f472c59d433d80422adc59d81a319da1dfc184882711120cf40d9834719d50cf66768309104e0cf4676877f111233ac0108ab71676068c1a3c5270aad0cf66418b3b27de04046768309104620040108ab7034619a4bd4935d050233a421592a71086327cb2f8cb302ae1c9419e850304563db2184c77f16765d2464142ed83560bb2120c125313508a62e58cea840f33b417c8c82818716d422b409f85e2030c1868397004610ec12085a9018617ec33382e907ae08a4c2880ff06e6027c3048fa71d3a0c7c7d741ff841e4052061c2290046) (q (ReplayFast.packedGroup 6 0x1c86586c100fa15ea003c64d007a072c3ec87e7293211ac202809f0c0e089c003806d0332404c1a780a90b02467c3604199a93212241168ef2831f193401e90c71dd6072c30387d90fce089c003822c822f024c034800503fa091c1ab80672c5e03f4679857f277e4d04a4c911a821b590459b40e5a02e0664244914c80f7418400240778632485c50b92548043018c93f400982e201e403b8209004214e408b8428800b002400283df01ca01a4123809f00120df40498005007a072c3ef883300f60d5c03384b7031e0e7c9dc85cf2d864abcb59810d0932015c24e94eb09ea0ebc247855d04e9063e123809f06fa04ac0c781979d623fc41df9014831f52642448ef303724212095ceeb037241fa086c19f246e2e0c2648eeb201201cc893410b9df63bdc0cb8ef2804305c403c820904f20a1a002c17100f20824004807b013e001421b8278800b05c403c8077041201ec0028389022e14e2002c17100ee01ec02098c301ca024c03480670aba146c002846506d20084169829880130f740728069048e027c06b8f11012600f40e587df106601ec033810b246e132477580d7048e027c788803d03961f7c419923709924cdc00491248217035c04f901720120feca4c900d277e57242bf858700d66372072c07b012601a4123835700ce12dc0e280e502e204ac0858eb1269604340ff412b94262b34086c10d0255042e03b8247116e1f643fc810b021a04acbe9846921060804778412b8b4a0104a3188d5307e39245c282a70ebe04aca7f410b9e36063c16282d10519039625b806700d2091c049807b038a48dc0728eeb0ad230a2072d237039e027c788820f034a06dc3ef9385007a0cfc1f3813f0216235407290e0839f3ac419f9008838b035cae297d11e360f9c679821b038a122410b41c5867e0734614407b812601a4123835700ce12dc04f81f300f608240b88077038a035c0ec84a11e360df40c7849919e60b1416b834f0702086c01c8391055e073c3ec87f928060a2a0e2c09f043a083c1008385038a405a1c2c3dd00c50876c068ef8838b456c86997f1227a422c1c2876680f7027c03d83e7027e035c46a81c480f701ec04f821d067f083c61481a501ae3c6c67993b4834b0694a1a88d5044507ce0498069048e07cc03d80ed25d907ce076809300820c74034824700ce12dc04f901322a63bd42cc85c921d631e40dc9086838b07148ad9125142e405a0e2c33f03e6071219fd127080a45520f9c72f224223c48754021844600840f940f9804203e206cc02101b10426010810882e300840b8414182820cfa0c0c14103010b7e0a082de84bf050412f43af80420f8a1bbc02106ed0dae010836a826b008409a43ad804234121d0c0210b8d0e66010897680170084005433580420cd21cbc02108290dee010837a870300841c040b7804202da1cac1411aa906260a0818884df0084137411b8042046a0f5c02103d50e360a083a087130084734438780421682102c02104090e0e0108f9686ff0504859437980423e7a1b3c02113290d8e0a0868686af0084c23434d828227e21a5c02114f50d1e0108a8e86870084544433d80422a2a19dc02115210ce60108a5a866f00845364333804229ba192c02114f10c8e0a08588862f00845214313804229aa188c02114f90b660108a80859b008453842c780422a92161c02115510a760108a8c8503008454b424d80422a12120c021148908d60108a8284630084555422580422a4a103c021154d07ce0128a5515960ab45b941f180b60b3201dc03b295104be3c3805b2c8e4e549f6812e83df47741589168834b2b342b482c1269503ae02d973d01d5064617b82f90199060e35786cb09ae58720aac05b2b01054e163945c826f14740d289cf07de0d7c20194ae8243167c3cf82d8823f016c8d3410d8936570207ccbfb14ea266460040ef8ba60ba437796470199032e2d588da8173016c31e40af813231da04ec5fb27d9022e02d881a810f19345c18ee30bb5016e14e809f00b6007a042cef522a20c7c897405b8cfa027c10f401381ae1542007d2b9000604cc02d40038002615c01080130006003c04380430262105c1ee83d707020274c05969702560a1c0578111076a1a1c0f88503010a27e40aa808b03de6292045c09f06220fac045826306e502be04f98570dca2d741c58ff4813b4ae4043408b813e02e2043c08b048e003c18880030002615c01086e507ae0f7409b809d30165a5c07780cb010e3fd411180ae81df0084c458332815f0edc508409d801e022c09b809d07ae269c08f8a2707ba091c188800300021b947fa8089194e0c440009857040e260a04ec3d707ba091c00098570dca1a747fa408b801e0c4400183d707ba03fc1b991090112444c77491bd08c1003e09d83dd0449000e001804303b6003c00184ad00b70f74386400f800603c4021800130ae0084009830b0d8e02bc08a82990afe10fc1ee8ce7066e140c0f8815307e9000e140800130ae0084a32943b001e04ec1748311015e4c64c3184b30706025c00188531306528c1cc936d1976064464b400fa8761ce2000c00101225194002c005062e000404883dd06160084009800f01f21ce42bf85712d2e426c7fc853d0a720ccc1a18137076e0fb4bd8400f801e001418b800101220f74188809f004206cc267969700b6) (ReplayFast.packedGroup 6 0xac038865900b605cc131822f07e6206a015c3d700ca00ac038826903fa199c21680e101763dfc05f8e9681c33de4af887d90fce4d3420190c925a244a205fc58d03fa012c6c28899113e1e5c3d5831b144a02ec0798f7c817716340fe80bb1b0900ae03281fd00b6199c77c8f85226600ac731407180ca07f402d866701c201c477c8f8500560f5c731913280e301c40708065017e16cc085811987ae3de2085c0650b660f5c2019128817f07f4032858d0cce176c44f87ab11321e5c07083d7017e3dfc74b8f790636012c7be8a2501e7105c7ac40bf83fa01942c686670bb602ee45087e12be101c62fd842d017e17ec21682190e1205c4038818f12925d9c00b972480e3016c07086670bf60f5c21692d104c6502c21b815500ca1e1c05d94e711ea0d541b98071063e4422070c5fb20c102ee96883e10e120ba421b85fb00b60864a05826303a202ec05fc19f117a0c0205dc36128de2fdc3f28c00814b440c7b9840321f1024608c80ba80e30dcc07f8ee880cb019421685fb00b601c48ab826500c501960328071808a03ca032c0910bf607f402d80631e7249a41148fed07ae01c427c802b24fe495c05280e12bf6012cbb98ad300ca02fc25c8a2724e9024621b842d012103de00d810b01320e6418982cd0f0a149cbcf94d481234b4407b80910732006ca46827b070503de2fd805b272d03ce2fd83df0bf6016c10480b980c6455a048c0690bf63e0a010c2470171000e0118093103603cc07b8093004610dc0d980030122102cc22840325720084ae8940100c6162c09a819d0dd2083c12a95ef013218ac5a5419d87ae491209ac06304aa0c12048d2b901ee03cc0108093004604d425495d1033a455c09a81b3086e000c01580230dd25fbcaf68a9901220f5c158918c833b010c95c802b251649ac1d28071041e0f5c92d804b05de578a09ac1b3086e000c01183d707ba06740d08135261e4a2209ac6e9026a091c18741a1a486100492940f781ee024c0118f8481ef024c011881b07ba0f5c03181b3086e000c95c80f30042024c07b81a107fe1cbc7ec41a1a5723fac374812b10a903de0d9843700064ae404980f71f9e1ba40488a9905623e3207bc58d01ee4aac18240f78dd2093c20b809115320ac47c740f38042024c0118259257203cc7578ead07ae0f747508f39049e105c75240f3836610dc011809304b2000c95c802101ee03cc7ab8f4f2ba23ce437483d7006a04d479782470b665fbca6440f3804603dc049825900864ae42018f371e7a12a4ae8940107ae3ce42b685711e561ba412785b3006a09541a494c91e663b340fe80f3145a118c4f3850e8043024c01188ff07ba0f5c01081659e6a3d2475340218042024c47f92b902ca3f1c7f18fd307fe3f8408b80910c6d059601088ff25723edc2c7802b02ca068493d924f0952083c08b830f27561acc1b341a18806490412a830e833b018c7c182d5080249a209fc65b0c390306a0482e711d901660ce842b00b101763c6809c80b3055c0d98fb10a1e061c06080c503f2074a009c4370856016421a81a100260764235813f00ba615a09fc1b326ba092a009c43708560164c2b8001086a11ac09f935d307e004c0d0c339173e08140128ad1016a19249f4413f834248da009c013027e5f4c2438acc83b3269c9ec868f04d90176000878908560f7c48e919f00b9073e19e8b070346073c0ec8c75013225ea0e7cc6b0856076463a8c7303d6073c60f864b1451073e5838c7303b231d419e82fd17b60ab40e741d9886e31cc3bb8b07067a10b463580990a4e02d417641cfa842317a0e3c0b506610716003813a830f061c1b540af834602ba0dbc667046d025623580948187030c2cd41a58dd211320a5c7530295067e02d98ba8333016c9f6418f80b61a0a04ec05b013905c602d973c82b70d7c0ad416186a624520a5c75f05c504ae123888e82370e5411d4117841e1182035c66700c201ac165410b834e068c03040e58e1a087c48c81d681534b7c0bc82ec810f198cbad401d802e00740dd402380b6008a042c05b02c101ee8b381f880f3573c12b881a80ef3e1c8ad95f1006a10243ef91270f560f5c89a8df31df5013635888c711ae01349cd400f8276003c1ef406d85320a6c00c963e80d7046cb77400980960df41164007800a07f40498069048e027c00380d7042600240e1923700735264095400987ba001e00281fd012601a4123809f000e199c01b973d086e011401c820902e2002403c850904fa021201cc667007a00e4360846b1706021c2d98c5a8073027c21b866700d62d7429e81c700ee4542003c007096e019c1ab806901260014104817100da01ec10c810d03fa091c04f80a900720df4b69403980d2091c0b8806d03fa01041eb803902160394772403980721f7c3d5814b022e37cc898414b8072358487489c12259045e01c87df0f5601040398df3226a438c072d5c5063a1722054c0a91d621f7c01787ab07ae37cc80540a980d2091c80a8e411d6101ee0fe8247013e09a403d80a91d623ff480a814b1c8102a61be803903961f643ef87e70f564cc476b8df3259101ee8699017227a0df401c8566800f00140fe809306ae027c03d82690286086408b8007224a0374072400784d20d5c0a1835700d2091c049800503fa063c25b949907f611ac1439237314e)))) (q (q (ReplayFast.packedGroup 6 0x241ee8033006a00a4005803307363a5c7c3820f00e600bc7ac80430952076c1eb85b92dd23de201ac029002200241ee8033001600d4020820f02fe1f7c3ed87ab0f3637cc1eb91350dd218ac2ef4041880600240208ef109863bba020c04107ae3bb2020c029002200241ee80330016093c77d402987ba00440048033001600a42019137229e130c1eb83a7228244b43448ef304aa16cc2c6817f063e37dc3ec402980120f740198f7e802300241ee803300223dfc0088009318600a41ee80330016163430f840307ae5534be88ef300c244dc89695f10c46130c1d185b32dba1f643ea9141011e111a008c00925720f74019800b00223d64758840302fe40343ec83d709861e5c805831b201d004600484a7318600a41ee803300161634020801100be095403184c3060a3bc2031c40300e20bcc777405f8b1a3a5c0f48e332755004600483dd0066046400498c30022100c1eb912b0ad644a2020c0010012129c239862b012d00ceae2805e8017002c1ee80330011002e1ee8f83001657c43ec885b0012452c26280630986450c8ac847708e2405468480430952076c876400987ba01d4020861f07ae01fc03b8ef700160024898407780ea017c02083d70e22128423592b90b1a01dc776900b2256083c0e480e7037a43dc003910880ef01d4020861f00ee01fe123817b2aba001c86240778c3e01d4104830f043901d630f80751f063e041ff8f7b07ae3de403b92b91eb2037c74b81e91efe121418792e9048e4ab476e8f7080ef01d47c083ff1ef60f5c7bc861f1f063a5c1cd85b3029223e412392ad1e023b742dc40758c3e102c1c5915107ae44bc1878ef480bf017c072405b8582016a00dcf0104ce0d9400d406d80025a0a035cf87057e3dd2032c02300090176204800480b7016c89382ab056e027c0028409000e3e1a02dc3dd1df60adc04f82ab22b2001caa3805b02920f5ca5c405b9356008c1558007142601da025c08304460aac18a839304b50126168806c808f00041a24045800218ac647403180020a1a016c1e7123600ae15490f0800b3be401697f10056001495c80310126087c08e40319f0a00ac00292b922b600b41be802f2fe2455c8a686e907ae44cc0a4809b035d00b61ee8004805700ac0028ef8805704ec80b8ef9005a0f748ab837d2fe200ac16082bd01ba456c88a8697019616ac3628e190dca11ac8a281292756039c8998031020e011c024908b05a20cbc9f080870a9500c680b802b0582456c15e911501ba133c8a9813b02be001c7c2402b87ba455c77c811707ae44ca002d14d224a167c0029017260620d43f0802b024212f4aa8402b8b3e00c40e58a172fe2082c8ad80d722050016015915b000a0b9c03a80da800b00ac8ad91251036130400284c9106221c42558e9b0dca038c29e402b80024494afa8487105a20d4418882f0f2e216c3f088710f360cac88180931f0a206c2608045228a1a24015915707b644cc99f804b0976084c1e184490b0e1f5a022c2e1093e098c19a402b80021ba40d2831b211644cc664841f09723a141434005890e11bc8ad98cf22890006022800500b600043c789d500021e343c7804500ba0ba401592c1008a0194000878f00d501c60058403050501ae1b980ff2379000602e807f0002019421b815502e213ec32b819900560114174800500b64b04bf881e9080603dc1c1400180ca01ac1eb815502e213ec3298655033201740158045000a016caa692ad1f423c04afd82732ec25c1c00b80eb03ee0d4414b919901da22e41c595470002634a022c045000a016c40d83dd00fe01ac002805b04ce098c21b8171008a001402d836d064e48ac29c80ac80d7016c002804510350196002805b008a0f7440d405d808a0174002805b01490176022805d00e2084403580710ba6047c015805d00e2084406686ef008a01c42e9805d0422486c0324071808a016c03883dd017101c6002808a80d7174c09380050056016c47f812f07910196002802b00b63edc386828480bb011402d800504b20f740aa8005008a016c12c83dd041a0014022805b04b20f7479c802b01de001402d8164808b10b49688045000a016c13183ca808b01fc02d92d1000a098c02283730351011603f802b00b64b440028263008a0f84333805d0f0e0a4c0c7929d1e3602dc5ab839716aa2d3c1ac82dc80bb01fc015805b25a2001413182e9008a199c02e865906523c6c05b8b4d072e2d54066826f0259017600281f106e603fc03584f91ee90116022800500b64ab2022c42d25a100de29380d2800b01140038005006e0344022405780c6083c1018ecd07f63b2a002c0450056016c02b8041000a0422022c03700b60174022910300ca091403e90f907f643d409d83ff095243fa032c2eb07950116015805d0276044400f803f00fe094c0918247086e016c333804505ce12dc08484eb02960db421e81810a7209f406d821d22a644bc18f838480bb04ec17f84ea805700ac02e80930e11017602e813a80c33bcc18f912c80bb0174015805f800e029a02ec1d5005717ec10c81d10e120ba403892c30056561404e877100be021402e806500b610b405d8a0b103613041f092d10a1a508c058806117f60ccca97801a80c3036446f838f00c230645f480f91802208c41384ed011e201c42b95592ac2024420c40bb885a) (q (ReplayFast.packedGroup 6 0x44b6380270d82041404a82ff09d63e1a02ccb910051015e6b8804f804600143158003009b0134037805c809b0084031831305e20362025c029027617f401180091ae2037c00182f701810116004940880871dd43158531009900e61578f06806f2ec4188400381ba000c042807500fe00be1678028804b06ac01b40138c56040a007c3650051000e0018013001e1fcc2158025007200bc666823100ee32e2017c62b251a22bc45387cb0f6a207442788b3269200bc04c8045034603542088cb502f21c5cbdb81670c4e4f12017c2c70272081a012c08500fe0244038813910f21ecc0574003885600240078025005e000c02184b7153a1542021c4b70046035c1ef918100ae5fb2001c013005e4d4425b8789001e0024150887f008607dc0018550808700bc3c4801300120a849a8802300da000c1c681410a2e524a001c007086a000c7d18028805f10ac017403980fe2c7c01c8b24805f008c009806d0046012c011816307e100960118789002610ac36a857d009e012a009c0130366210c009804f0046003c01291ff09e256241ed83d7029e083c1ec402580260494c5f800327c9004e06e81b30046021403f81a3013214c40098533277608843b88025085600bc039805902c100bea2992d12126593cabc845b02ae4cbc01080bd030a04f4003829e802700bc00780970026009426b86af0086453a02bc3d527c215dc9a0805680db0084036800480ef1c5c0e340598d6200a201cc0390511003e568802906720b3c5d2842b001e2e7a02ac2b303dd014e152802880a3357c147404d847222bc46b94488073014445740359afa143401c8d7d0a1a02646b5880b006a023c02686cd057605f40bb8e22806b35f42868d6b101602643c8984d016a02bc71187b102ee051c9a2816d0202041402a8097017e043c01a82bb0099011605787b726c500e68e8984d008a022c04c80b5015e388c3d88147268a00e40b696c7020a025a022c7750346613404c862b291e0ab46b5897b2a3a310c46b8caf19ba2f940e097092d8e302a014c04501ba00a4215809a8053037403b8097008a01640e780531afa02b42868533005204e40a3887d0f9a4744ac5407780460364056804500b2073cc26970f08d61b040299375073a001c04c8f8680df0d7c0a9405980460364029806f02a602b2029c053068e011402c984d06f2073c1bb835b0105014e02c8045309a09040d981cf0442014a02cc0590a62090202cca99014e132c04185d7013a011402c879100ed029e02c830d00b20e74022409d80b247440224077810601143ba842b053a18ac2778649044a19ac08788a72dce0d1a02cc083039e016419b862d06ba0ddc12e4059839e2a64022837906ee01dc1a3970f013a0ba40c1932706761c5c38c822500b20d0a04eca99039e0ddc022970f013a0de495384d32a7e060c19d409d839e020c3ba8233099501de0e7804506f2090454c807705d22a842694077808a008c04187752daa2084412815b116622ac112853308560a7431586490e7e49ec374866a808b037401080bd008a01dc0e780ab008a02e454c877d00ee073c01080bd010602b4053809d0166031604c8308814f02b40418be52906029a05cc077313e073a055c08306d2029ca4180ac80ef011413d80ac80df0d7c0564045804601140024053826e0892025c0091035010e05597d0804b037403b4021848e01a4123806f0042090c00280d101ce06c40258043208e0094aa3954d090e4ab4002806f048e1bb4aaa830d060602e48bc826b01c623c414b81310a0626a406780c5052218b404b404b804a551caa680052aae1ba40684043804a551c956954d000a01bc12380e703620f74aab80e50dd20c3418183931532033478d804b00a608fc02188cc81cf4684037c0231e01009612380251e0218242d39850804b091c121802301ce4ab41238e4b22f24fc400280d7048e0dcc18681b1060601bc78d862d0049039e123802302760dcc956824703620e746b8933d06e21b0474d8753064e12941e7838a81c709547b840db8012036a070c09f031a0dcc07f80090969037e01280dd804603663158004801f0094324877506722b4405a81a301324f22000c001001d025e0008096804b000401240bd800202f2069c00104e10346000812a819700040df40bf80021b3a05dc00111f902e6000886e816f0004ba240b180024f2a056c0011621029e0008c66814b000461e409d8002309a04dc00118f502460008cb6811f000464d408b80023382043c0011899021600082c281070004140407f80022ca203bc00119a101d60008cce80e7000465540718002332a032c00118a9018e000823480c3000461b405f8002314202ec001160101060008c2e8073000467d40358002328a017c001198d00a60008c8c80230004627400b81264ae400580d7013e00bc0148f7f03d20042014c0d7013e5f7c02e8028805f027c2608035013e00bcc67881a805f0dd400580d7005e35c407f8373237a00ea017c02f0d8100d6017813301ae144408a929b070e1b0409986fb284a253a019c09f2fbe3c6c01c402f813e12b425584c08053448c77583052231002e04f92ad0262002c3aa87650df604cc1a08194801704c4099800a80233ddc00288e907f63df47bd98cf0981002e04f8247255a3c042e189a913920dca004c0650022) (ReplayFast.packedGroup 6 0x76000822301ae4ed200bc021007a367c3ef88330b2600048b180050812005c74b400d801a00a4000801d001600b200ec00d0052006e0008088801b001c006800b0012027c00cc0290023000400285b9001f102464c400d800e00840fe8009007a367c3ef8833013e00a400c8011001e00340cd840909123a4a00cc02103fa002401e8d9f0fbe20cc0148593013e005e0009163000a35849818080802b00041114013800206d402a84090751004600080a2801f0004760400d800200e475d400380020afc01540018012000401080290022027c001800b01ae00340fe8f1b237a0a5415e834e801b004404f800301ae5f7c00580290002003400e829507bd0036008800301ae002c014800d00024b0c98c802100760af48089009292e3f72001c011013e00a400680010006003c1558013031a005a009c09f04c208aca889689061602ea007c0030022027c014800d000207f4109800f0026063400d8015263205d400c4015860e0042009c09f04c208ac1839510801f070c0148021007a357c13f81cb1dd2401c3ef8833260605a2001c0290002000c8de82bf1425000e00080290022003c1558003031a0e5c0354003800200a4008809f001e0aac07881c3004200340698261252a08ac23580490005003e008809f00520084006800103fa4b0c10c931903c2003c03d818d003600ea008c029001a00040118011003e0984115832d1e9900460008029001a08540ef8f4d255204ea007c02900b2004a006c001001e027c014801108d600340028599004e035c00a82aa804f00a4007809f000a16640008011001a11ac00e801583b600fc00d8014803b008400a82bd032d00560108ee9037241f2008c0110052003c000801501ae094400cc02100320afc8938acd2931006601081ac802b00a4008800f013e00142cc802100020064078800b047a000e00a8002803300840088029001e000415580331cb200646794015857e2fb4a4c801c80073ba4764949900050046014800f013e0004008846b001a00540789295002f001400d83cc802b086406b830700b10036235802901fa0b440a8949500a203c40ed800d0219004601081fd0052003c04f80010022002c0e180150426526400b82bf003b3ca40dc90b0802f0084a4c809f0016070c0018ee8802b003c008800b004207f40148001043203f49d9803a8027526413f4011804207f401480012932004415e900880230084a54400f800200a40088f4d02765a2c00f8023001e4caa008c001043e008c10a85c50052004434b85a31b660c8c07d81e502765a2c03d811b000a00fc00982932b7d004e255940901d20ad41b7401180023d34014400fa2ce13aa001c1b921410006007800300260004bb192a90042008c0788011007e0dd408980e11ae2078c0b740119386140a007c0130002544419080030d8e15c495480f1001e007c1ba81db04ee097c058804703ad003e001801300025444190931925520084014802303fa003c7e692cd0eae427ca3696ab03da0562007c003042a087c0fe80130002544419081430d8e15fc98c92a9004200a4011837504c6076c51c846b095e14e49f29499002a0ae489340038026000400186c70d365d8c9548011001e140c00b8187253602ec3c580e0802f06340118363032602dc1c980c28023000c009800f061a0382007c0030002008c003808c8007004c00086c72552000c2bc81f503ba012c05d40038026000436385710afe15e4a888023042a07ec00e800d05be12dc0c94001a6420004011800703250006007801301e2007c1ba800115420dec9e94001801e004c00f837503b611ac010802900464c840018001032243d4a4c85511232518c00b824503250006007812305ca5b0c0258000801f0c1c10a81df001e00840098029043e08542e981d1029a009c0ed8375264202f40db83a10c96004433840278026085416d814b01f607949908aa100260d3410a821f0bea008c078819306da0eb403e81bb027e00c2009c0130276035c0108027005e236c36080c908d600ca017c0130276035c34b830b2f02499494180191f7a152a013c0130276035c34b821901fa33cc16893a9003203d419083ab11b60544a3282491f7a4b32012c5a3009602c2009c1c50276004c014809f000a016c0404013a66e00a2008c64b114a22c43f8882911a60ccc19282f92f81003e00880df00265294017831115f6003c05240138026009400880df02d6004c017802715f600a401b96fc804f35c40128013802600bc61d80270022057406f402f8046036402640279ae2009400880df004e529416c805f055a2bfa013caf90696018401393fb1861009e0138025186a0044a5280de804f00bc0138028805f613457c8c3100c24fec1a54027986a35c40138c30804b0094126802900c618acb368316804f0d643d24025805e037402e401183fa015c0088065049a2c0c007c00f0085004606e8010802700845ea401183fa0044027806300ba004c02f842b264200a48e882fb0069004e0fe8063009e017404c81b100221df40d58527018a155c054817d110a040440389cb00821b3417a82bb2d0a4fbc04340118022004c031805f0efa009402e40138022175c01382d900262bfa013c145062e069c293936d110e22ac315866c802300a4358877303fa013c37280dd00c601741b28099018e))) (q (ReplayFast.packedGroup 3 0x1400180cb000e099c049801a800f001c004801300160042009c0070025005600a80d70002007410d820f0399004e00b801c800707f400080290042000c10f800900264574013949908d6012c3604027804e0aa45f74027800245b415a915e8027004c0fe80290006087c10a8009001a062c013803f075a168c2e2800100d2019c17384b72712062475a837f0eae51b41b64027808a0a8c00091988033000487082a321e9004e001813a801b008401480010566014c1d49499004611ac0f6975f0025000e0148001001a006400180d70059000e000902b2226002c0014019800e027c004802700160062013c029001a) (q (ReplayFast.packedGroup 2 0x2c0dc8f608003003c0148007000600042a880250591003e00780130022019c1738a3301b500460018007003e00441334013800e04ea008c00f0006001c00f813b04c64ae403c83de801f001c01480010591002e014800700023b9c15180a0800f000400380050052005400580930b72002400740078052) (ReplayFast.packedGroup 1 0x46000c0038009003e000409d8375000a019c1738115001a10cc06d4005800e003c001800100120084014800d004a001400c85990812)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36941 : (runProg 6 (evenMask 217) (s36941,get4 s36941 0) p36941).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H1_R1_H4_R1.H2 := by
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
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
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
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
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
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
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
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
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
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
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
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
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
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
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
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
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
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
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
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
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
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
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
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
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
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
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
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
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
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
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2516 := (m.upC 48 0 [50, 32] (by decide))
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
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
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
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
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
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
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
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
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
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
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
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2975 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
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
  have Z3074 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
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
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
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
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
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
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3345 := (m.bitC 2 3 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3927 := (m.poolC true [28] [16, 32] 1 0 (by decide))
  have Z3963 := (m.poolC true [55] [16, 32] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4299 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4659 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 23] [46] 0 0 (by decide))
  have Z5976 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6017 := (m.poolC false [3, 51] [30] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 23] [46] 0 0 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6111 := (m.poolC false [9, 20] [46] 0 0 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6117 := (m.poolC false [9, 24] [30] 0 0 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6240 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6263 := (m.poolC false [18, 36] [46] 0 0 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6279 := (m.poolC false [18, 45] [46] 0 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6295 := (m.poolC false [20, 23] [46] 0 0 (by decide))
  have Z6296 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6315 := (m.poolC false [20, 34] [46] 0 0 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6359 := (m.poolC false [23, 29] [46] 0 0 (by decide))
  have Z6360 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6367 := (m.poolC false [23, 34] [46] 0 0 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6382 := (m.poolC false [23, 43] [30] 1 0 (by decide))
  have Z6383 := (m.poolC false [23, 43] [46] 0 0 (by decide))
  have Z6384 := (m.poolC false [23, 43] [46] 0 1 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6392 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6396 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6443 := (m.poolC false [24, 53] [46] 0 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6463 := (m.poolC false [27, 36] [46] 0 0 (by decide))
  have Z6475 := (m.poolC false [27, 43] [46] 0 0 (by decide))
  have Z6479 := (m.poolC false [27, 45] [46] 0 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6545 := (m.poolC false [33, 40] [30] 0 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 43] [30] 1 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6621 := (m.poolC false [36, 53] [30] 0 0 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 24, 43] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 24, 45] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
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
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [18, 23, 40] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [20, 24, 43] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [20, 24, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [23, 24, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [23, 24, 36] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [23, 24, 40] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [23, 24, 43] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [23, 29, 40] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [23, 34, 40] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [23, 40, 43] [] 0 0 (by decide))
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
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [24, 27, 36] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [24, 27, 40] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [24, 29, 36] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [24, 34, 43] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [24, 36, 43] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [24, 36, 45] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [24, 40, 43] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [24, 40, 45] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [27, 36, 40] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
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
  have Z7771 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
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
  intro h18 h24 h38 h62 h68 h76 h78 h82 h88 h90 h100 h102 h104 h108 h126
  have u18 := posOk (f:=f) (i:=18) ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mpr h18)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u36 := (R u100 Z1818 100)
  have u40 := (R u104 Z2030 104)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u17 := (R u49 (R u18 (R u1 Z821 1) 18) 49)
  have good : Claims4 f s36941 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3566,Z7079,(R u1 Z3 1)⟩,⟨(R u18 Z973 18),Z4539,Z7722,(R u18 Z973 18)⟩,⟨(R u38 Z1933 38),Z5393,(R u38 Z1933 38),(R u38 Z1933 38)⟩,⟨Z2700,Z6446,Z2700,Z2700⟩⟩,⟨⟨(R u65 Z233 65),Z3758,(R (R Z7311 u24 24) u88 88),(R u65 Z233 65)⟩,⟨Z1235,Z4809,(R Z7847 u108 108),Z1235⟩,⟨Z2147,(R Z5568 u90 90),Z2147,Z2147⟩,⟨(R u104 Z2902 104),(R Z6679 u108 108),(R u104 Z2902 104),(R u104 Z2902 104)⟩⟩,⟨⟨Z459,Z4006,(R (R Z7509 u24 24) u88 88),Z459⟩,⟨Z1425,(R Z5099 u78 78),Z1425,Z1425⟩,⟨Z2340,(R Z5956 u68 68),Z2340,Z2340⟩,⟨Z3110,(R Z6809 u68 68),Z3110,Z3110⟩⟩,⟨⟨(R u15 Z741 15),Z4266,Z7596,(R u15 Z741 15)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5232 u90 90),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2535 113),Z6163,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u63 Z3272 63),(R (R Z6955 u24 24) u88 88),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3615,Z7098,(R u65 Z30 65)⟩,⟨Z1023,Z4660,Z7744,Z1023⟩,⟨(R u104 Z2006 104),(R Z5424 u90 90),(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨(R u62 Z2755 62),Z6555,(R u62 Z2755 62),(R u62 Z2755 62)⟩⟩,⟨⟨Z276,Z3800,Z7343,Z276⟩,⟨Z1287,Z4836,Z1287,Z1287⟩,⟨Z2170,Z5640,Z2170,Z2170⟩,⟨(R u113 Z2958 113),(R Z6722 u68 68),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),(R Z4122 u78 78),(R (R Z7527 u24 24) u88 88),(R u79 (R u76 Z543 76) 79)⟩,⟨Z1478,(R Z5141 u78 78),Z1478,Z1478⟩,⟨(R u62 Z2360 62),(R Z5996 u68 68),(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨(R u127 Z3164 127),(R Z6840 u68 68),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z758,Z4340,Z7622,Z758⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5261,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2568 113),Z6292,(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3325,Z6979,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3651,Z7128,(R u65 Z68 65)⟩,⟨Z1072,(R Z4752 u78 78),(R Z7771 u108 108),Z1072⟩,⟨Z2083,Z5484,Z2083,Z2083⟩,⟨(R (R Z2805 u102 102) u126 126),Z6588,(R (R Z2805 u102 102) u126 126),(R (R Z2805 u102 102) u126 126)⟩⟩,⟨⟨(R u79 Z340 79),Z3860,Z7396,(R u79 Z340 79)⟩,⟨(R u18 Z1308 18),Z4894,(R u18 Z1308 18),(R u18 Z1308 18)⟩,⟨Z2198,Z5736,Z2198,Z2198⟩,⟨(R (R Z3014 u90 90) u126 126),(R Z6746 u68 68),(R (R Z3014 u90 90) u126 126),(R (R Z3014 u90 90) u126 126)⟩⟩,⟨⟨Z618,(R Z4164 u78 78),(R (R (R Z7552 u24 24) u88 88) u108 108),Z618⟩,⟨Z1501,(R Z5179 u78 78),Z1501,Z1501⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6023 u68 68),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u62 Z3203 62),(R Z6871 u68 68),(R u62 Z3203 62),(R u62 Z3203 62)⟩⟩,⟨⟨(R u18 Z875 18),(R Z4402 u90 90),Z7646,(R u18 Z875 18)⟩,⟨(R Z1786 u36 36),Z5301,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u113 Z2622 113),(R (R Z6360 u24 24) u88 88),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3418,Z6999,Z3418,Z3418⟩⟩⟩,⟨⟨⟨Z153,Z3703,Z7159,Z153⟩,⟨(R (R Z1124 u82 82) u88 88),Z4778,(R Z7808 u108 108),(R (R Z1124 u82 82) u88 88)⟩,⟨Z2130,(R Z5524 u90 90),Z2130,Z2130⟩,⟨(R u127 Z2850 127),Z6623,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨Z406,Z3884,(R (R Z7491 u24 24) u88 88),Z406⟩,⟨Z1389,(R Z5073 u78 78),Z1389,Z1389⟩,⟨(R (R Z2266 u12 12) u36 36),Z5835,(R (R Z2266 u12 12) u36 36),(R (R Z2266 u12 12) u36 36)⟩,⟨(R u127 Z3063 127),(R Z6791 u68 68),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z690,Z4210,Z7569,Z690⟩,⟨Z1517,Z5205,Z1517,Z1517⟩,⟨(R u49 Z2509 49),Z6100,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3255 127),(R (R Z6918 u24 24) u88 88),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z949,Z4482,Z7689,Z949⟩,⟨Z1871,(R Z5336 u90 90),Z1871,Z1871⟩,⟨(R Z2673 u36 36),(R (R Z6390 u24 24) u88 88),(R Z2673 u36 36),(R Z2673 u36 36)⟩,⟨Z3496,(R Z7027 u108 108),Z3496,Z3496⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3577,(R (R Z7085 u24 24) u88 88),(R u1 Z9 1)⟩,⟨Z980,Z4544,Z7727,Z980⟩,⟨(R u38 Z1943 38),Z5400,(R u38 Z1943 38),(R u38 Z1943 38)⟩,⟨(R u49 Z2719 49),Z6479,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨Z244,Z3762,(R (R Z7317 u24 24) u88 88),Z244⟩,⟨Z1248,(R Z4814 u90 90),Z7851,Z1248⟩,⟨Z2151,(R Z5574 u90 90),Z2151,Z2151⟩,⟨(R u49 Z2920 49),Z6695,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R Z482 u12 12),Z4022,(R (R Z7513 u24 24) u88 88),(R Z482 u12 12)⟩,⟨Z1429,(R (R Z5108 u78 78) u90 90),Z1429,Z1429⟩,⟨Z2345,(R Z5972 u68 68),Z2345,Z2345⟩,⟨Z3119,(R Z6814 u68 68),Z3119,Z3119⟩⟩,⟨⟨(R u79 Z745 79),Z4294,Z7601,(R u79 Z745 79)⟩,⟨(R Z1628 u24 24),Z5241,(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u113 Z2540 113),Z6244,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨(R u127 Z3296 127),Z6959,(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩⟩,⟨⟨⟨Z35,Z3619,Z7103,Z35⟩,⟨(R Z1048 u17 17),Z4680,Z7757,(R Z1048 u17 17)⟩,⟨Z2029,(R Z5429 u90 90),Z2029,Z2029⟩,⟨(R u38 Z2765 38),Z6563,(R u38 Z2765 38),(R u38 Z2765 38)⟩⟩,⟨⟨(R Z296 u102 102),Z3828,Z7351,(R Z296 u102 102)⟩,⟨(R u18 Z1293 18),Z4856,(R u18 Z1293 18),(R u18 Z1293 18)⟩,⟨Z2180,Z5659,Z2180,Z2180⟩,⟨(R u62 Z2972 62),(R Z6727 u68 68),(R u62 Z2972 62),(R u62 Z2972 62)⟩⟩,⟨⟨(R u79 Z551 79),(R Z4130 u78 78),(R (R Z7531 u24 24) u88 88),(R u79 Z551 79)⟩,⟨Z1482,(R Z5145 u78 78),Z1482,Z1482⟩,⟨(R u62 Z2364 62),(R Z6007 u68 68),(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨(R u62 Z3182 62),(R Z6847 u68 68),(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩,⟨⟨(R u15 Z766 15),Z4356,Z7627,(R u15 Z766 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5266,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2573 113),Z6298,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3352,Z6984,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3671,Z7133,(R u1 Z91 1)⟩,⟨(R u18 Z1081 18),(R Z4760 u78 78),Z7784,(R u18 Z1081 18)⟩,⟨Z2104,Z5491,Z2104,Z2104⟩,⟨(R u63 Z2814 63),Z6596,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u79 Z346 79),Z3864,(R (R Z7402 u24 24) u88 88),(R u79 Z346 79)⟩,⟨Z1361,(R Z5058 u78 78),Z1361,Z1361⟩,⟨Z2235,Z5743,Z2235,Z2235⟩,⟨Z3018,(R Z6768 u68 68),Z3018,Z3018⟩⟩,⟨⟨(R u15 Z630 15),(R Z4174 u78 78),(R (R (R Z7557 u24 24) u88 88) u108 108),(R u15 Z630 15)⟩,⟨Z1505,(R Z5188 u78 78),Z1505,Z1505⟩,⟨(R u127 (R u79 Z2443 79) 127),(R (R Z6046 u24 24) u88 88),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u63 Z3238 63),(R (R Z6876 u68 68) u108 108),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u18 (R Z886 u17 17) 18),(R Z4410 u90 90),Z7651,(R u18 (R Z886 u17 17) 18)⟩,⟨Z1791,Z5307,Z1791,Z1791⟩,⟨(R u113 Z2633 113),(R (R Z6366 u24 24) u88 88),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3455,Z7005,Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u36 36),Z3710,(R Z7164 u108 108),(R (R Z166 u12 12) u36 36)⟩,⟨Z1129,Z4782,Z7815,Z1129⟩,⟨Z2135,(R Z5530 u90 90),Z2135,Z2135⟩,⟨Z2860,(R Z6656 u108 108),Z2860,Z2860⟩⟩,⟨⟨(R u1 Z426 1),Z3963,(R (R (R Z7496 u24 24) u88 88) u108 108),(R u1 Z426 1)⟩,⟨Z1394,(R Z5077 u78 78),Z1394,Z1394⟩,⟨Z2300,Z5844,Z2300,Z2300⟩,⟨Z3085,(R (R (R Z6795 u24 24) u68 68) u88 88),Z3085,Z3085⟩⟩,⟨⟨Z694,Z4232,Z7576,Z694⟩,⟨Z1528,Z5211,Z1528,Z1528⟩,⟨(R u49 Z2518 49),Z6117,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u127 Z3259 127),Z6935,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z953,Z4496,Z7694,Z953⟩,⟨Z1897,Z5348,Z1897,Z1897⟩,⟨Z2682,(R (R Z6395 u24 24) u88 88),Z2682,Z2682⟩,⟨Z3521,Z7032,Z3521,Z3521⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3589,(R (R (R Z7090 u24 24) u88 88) u108 108),(R u65 Z21 65)⟩,⟨Z990,Z4630,Z7731,Z990⟩,⟨(R (R u38 Z1950 38) u40 40),Z5406,(R (R u38 Z1950 38) u40 40),(R (R u38 Z1950 38) u40 40)⟩,⟨(R u113 Z2733 113),Z6535,(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨(R u38 Z256 38),Z3767,Z7329,(R u38 Z256 38)⟩,⟨Z1273,(R Z4820 u90 90),Z1273,Z1273⟩,⟨Z2155,(R Z5582 u90 90),Z2155,Z2155⟩,⟨(R u113 Z2940 113),Z6710,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u76 Z489 76),Z4030,(R (R Z7518 u24 24) u88 88),(R u76 Z489 76)⟩,⟨(R u76 Z1439 76),(R (R Z5112 u78 78) u90 90),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R u62 Z2351 62),(R Z5978 u68 68),(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨(R Z3123 u108 108),(R Z6826 u68 68),(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩,⟨⟨(R u79 Z749 79),Z4302,Z7606,(R u79 Z749 79)⟩,⟨Z1644,Z5247,Z1644,Z1644⟩,⟨(R u49 Z2544 49),Z6263,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨(R u127 Z3300 127),(R Z6966 u108 108),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3637,Z7112,(R u1 Z39 1)⟩,⟨Z1057,Z4696,(R Z7761 u108 108),Z1057⟩,⟨(R u104 Z2064 104),Z5443,(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨(R u62 (R u38 Z2773 38) 62),Z6572,(R u62 (R u38 Z2773 38) 62),(R u62 (R u38 Z2773 38) 62)⟩⟩,⟨⟨Z300,Z3832,Z7361,Z300⟩,⟨(R u18 Z1297 18),Z4880,(R u18 Z1297 18),(R u18 Z1297 18)⟩,⟨(R Z2184 u108 108),Z5689,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R u62 Z2978 62),(R (R (R Z6734 u24 24) u68 68) u88 88),(R u62 Z2978 62),(R u62 Z2978 62)⟩⟩,⟨⟨(R u76 Z594 76),(R Z4138 u78 78),(R (R Z7536 u24 24) u88 88),(R u76 Z594 76)⟩,⟨Z1492,(R Z5168 u78 78),Z1492,Z1492⟩,⟨(R u62 (R u38 Z2368 38) 62),(R (R Z6012 u68 68) u108 108),(R u62 (R u38 Z2368 38) 62),(R u62 (R u38 Z2368 38) 62)⟩,⟨(R u62 Z3195 62),(R Z6855 u68 68),(R u62 Z3195 62),(R u62 Z3195 62)⟩⟩,⟨⟨(R u79 (R u76 Z790 76) 79),(R Z4374 u90 90),Z7633,(R u79 (R u76 Z790 76) 79)⟩,⟨Z1712,Z5290,Z1712,Z1712⟩,⟨(R u49 Z2595 49),(R Z6332 u108 108),(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3393,Z6990,Z3393,Z3393⟩⟩⟩,⟨⟨⟨Z113,Z3680,Z7139,Z113⟩,⟨(R u18 Z1093 18),Z4768,(R Z7790 u108 108),(R u18 Z1093 18)⟩,⟨Z2109,Z5503,Z2109,Z2109⟩,⟨(R u63 Z2826 63),Z6608,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨Z364,Z3874,(R (R Z7408 u24 24) u88 88),Z364⟩,⟨Z1369,(R Z5062 u78 78),Z1369,Z1369⟩,⟨(R Z2240 u108 108),Z5750,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u127 Z3045 127),(R Z6776 u68 68),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u79 Z657 79),(R Z4180 u78 78),(R (R Z7561 u24 24) u88 88),(R u79 Z657 79)⟩,⟨(R u62 Z1509 62),Z5195,(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨(R Z2475 u40 40),Z6064,(R Z2475 u40 40),(R Z2475 u40 40)⟩,⟨(R u63 Z3247 63),(R Z6880 u68 68),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z917,Z4444,(R Z7673 u108 108),Z917⟩,⟨(R u100 Z1800 100),Z5316,(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨Z2645,(R (R Z6371 u24 24) u88 88),Z2645,Z2645⟩,⟨Z3462,Z7010,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3729,Z7171,(R u1 Z201 1)⟩,⟨Z1168,Z4791,(R Z7836 u108 108),Z1168⟩,⟨Z2139,(R Z5537 u90 90),Z2139,Z2139⟩,⟨(R (R Z2884 u24 24) u40 40),Z6662,(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩⟩,⟨⟨(R u65 Z440 65),Z3986,(R (R Z7500 u24 24) u88 88),(R u65 Z440 65)⟩,⟨Z1399,(R Z5083 u78 78),Z1399,Z1399⟩,⟨Z2326,Z5854,Z2326,Z2326⟩,⟨Z3092,(R (R (R Z6800 u24 24) u68 68) u88 88),Z3092,Z3092⟩⟩,⟨⟨(R u15 Z726 15),Z4242,(R Z7583 u108 108),(R u15 Z726 15)⟩,⟨(R (R (R Z1551 u78 78) u90 90) u126 126),(R Z5222 u90 90),(R (R (R Z1551 u78 78) u90 90) u126 126),(R (R (R Z1551 u78 78) u90 90) u126 126)⟩,⟨(R u113 Z2527 113),Z6136,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3264,(R (R Z6946 u24 24) u88 88),Z3264,Z3264⟩⟩,⟨⟨Z963,Z4504,Z7701,Z963⟩,⟨(R Z1919 u102 102),Z5359,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u100 Z2687 100),Z6411,(R u100 Z2687 100),(R u100 Z2687 100)⟩,⟨Z3536,(R (R Z7054 u24 24) u88 88),Z3536,Z3536⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3595,(R (R Z7094 u24 24) u88 88),(R u65 Z25 65)⟩,⟨(R (R (R Z1019 u68 68) u82 82) u88 88),Z4644,Z7739,(R (R (R Z1019 u68 68) u82 82) u88 88)⟩,⟨(R Z1999 u40 40),Z5413,(R Z1999 u40 40),(R Z1999 u40 40)⟩,⟨(R u113 Z2744 113),Z6545,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u38 Z262 38),Z3793,Z7333,(R u38 Z262 38)⟩,⟨(R Z1282 u90 90),(R Z4824 u90 90),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2162,Z5606,Z2162,Z2162⟩,⟨(R u113 Z2952 113),(R Z6718 u68 68),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u15 Z524 15),Z4038,(R (R Z7522 u24 24) u88 88),(R u15 Z524 15)⟩,⟨Z1452,(R Z5134 u78 78),Z1452,Z1452⟩,⟨(R u62 (R u38 Z2356 38) 62),(R Z5991 u68 68),(R u62 (R u38 Z2356 38) 62),(R u62 (R u38 Z2356 38) 62)⟩,⟨(R u63 (R u62 Z3128 62) 63),(R Z6835 u68 68),(R u63 (R u62 Z3128 62) 63),(R u63 (R u62 Z3128 62) 63)⟩⟩,⟨⟨(R u79 Z753 79),Z4318,Z7611,(R u79 Z753 79)⟩,⟨Z1655,Z5254,Z1655,Z1655⟩,⟨(R u49 (R u18 Z2548 18) 49),Z6279,(R u49 (R u18 Z2548 18) 49),(R u49 (R u18 Z2548 18) 49)⟩,⟨Z3319,Z6973,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z43 1) 18),Z3644,(R Z7123 u108 108),(R u18 (R u1 Z43 1) 18)⟩,⟨Z1065,Z4712,Z7765,Z1065⟩,⟨(R u104 (R u100 Z2074 100) 104),Z5457,(R u104 (R u100 Z2074 100) 104),(R u104 (R u100 Z2074 100) 104)⟩,⟨(R Z2801 u126 126),(R Z6582 u108 108),(R Z2801 u126 126),(R Z2801 u126 126)⟩⟩,⟨⟨(R u79 Z328 79),Z3848,Z7392,(R u79 Z328 79)⟩,⟨(R u18 Z1303 18),Z4887,(R u18 Z1303 18),(R u18 Z1303 18)⟩,⟨Z2189,Z5730,Z2189,Z2189⟩,⟨Z2994,(R Z6742 u68 68),Z2994,Z2994⟩⟩,⟨⟨(R (R u76 Z614 76) u108 108),(R Z4146 u78 78),(R (R Z7542 u24 24) u88 88),(R (R u76 Z614 76) u108 108)⟩,⟨Z1496,(R Z5174 u78 78),Z1496,Z1496⟩,⟨(R (R (R Z2398 u78 78) u102 102) u126 126),(R Z6017 u68 68),(R (R (R Z2398 u78 78) u102 102) u126 126),(R (R (R Z2398 u78 78) u102 102) u126 126)⟩,⟨(R u62 Z3199 62),(R Z6860 u68 68),(R u62 Z3199 62),(R u62 Z3199 62)⟩⟩,⟨⟨(R u79 Z794 79),(R Z4392 u90 90),Z7641,(R u79 Z794 79)⟩,⟨(R u100 Z1754 100),Z5295,(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨(R u49 Z2608 49),(R (R Z6350 u24 24) u88 88),(R u49 Z2608 49),(R u49 Z2608 49)⟩,⟨Z3403,Z6995,Z3403,Z3403⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3688,Z7146,(R u65 Z129 65)⟩,⟨Z1111,Z4772,Z7795,Z1111⟩,⟨Z2115,(R Z5510 u90 90),Z2115,Z2115⟩,⟨(R u127 Z2841 127),Z6616,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),Z3879,Z7441,(R (R Z379 u24 24) u40 40)⟩,⟨Z1376,(R Z5068 u78 78),Z1376,Z1376⟩,⟨Z2248,Z5826,Z2248,Z2248⟩,⟨(R u127 Z3056 127),(R Z6782 u68 68),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R Z669 u78 78),Z4194,(R (R Z7565 u24 24) u88 88),(R Z669 u78 78)⟩,⟨(R u62 Z1513 62),Z5201,(R u62 Z1513 62),(R u62 Z1513 62)⟩,⟨(R Z2479 u40 40),(R Z6084 u108 108),(R Z2479 u40 40),(R Z2479 u40 40)⟩,⟨(R u127 Z3251 127),(R (R Z6887 u24 24) u88 88),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R Z939 u17 17),Z4456,Z7684,(R Z939 u17 17)⟩,⟨(R u100 Z1847 100),(R Z5328 u90 90),(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨(R Z2668 u36 36),(R (R (R Z6382 u24 24) u88 88) u108 108),(R Z2668 u36 36),(R Z2668 u36 36)⟩,⟨Z3488,Z7015,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3738,(R (R Z7307 u24 24) u88 88),(R u65 Z225 65)⟩,⟨(R Z1177 u88 88),Z4797,(R Z7843 u108 108),(R Z1177 u88 88)⟩,⟨Z2143,(R Z5559 u90 90),Z2143,Z2143⟩,⟨(R u104 Z2891 104),Z6672,(R u104 Z2891 104),(R u104 Z2891 104)⟩⟩,⟨⟨(R u65 Z449 65),Z3998,(R (R Z7504 u24 24) u88 88),(R u65 Z449 65)⟩,⟨Z1407,(R Z5090 u78 78),Z1407,Z1407⟩,⟨Z2330,Z5863,Z2330,Z2330⟩,⟨Z3099,(R (R (R Z6804 u24 24) u68 68) u88 88),Z3099,Z3099⟩⟩,⟨⟨(R u15 Z732 15),Z4248,Z7588,(R u15 Z732 15)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5228 u90 90),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2531 113),(R Z6151 u108 108),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u63 (R u62 Z3268 62) 63),(R (R Z6950 u24 24) u88 88),(R u63 (R u62 Z3268 62) 63),(R u63 (R u62 Z3268 62) 63)⟩⟩,⟨⟨Z967,Z4528,Z7709,Z967⟩,⟨(R u38 Z1929 38),Z5367,(R u38 Z1929 38),(R u38 Z1929 38)⟩,⟨Z2691,(R Z6430 u108 108),Z2691,Z2691⟩,⟨Z3553,Z7066,Z3553,Z3553⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3572,(R (R Z7082 u24 24) u88 88),(R u1 Z4 1)⟩,⟨(R u18 Z974 18),Z4540,(R Z7723 u108 108),(R u18 Z974 18)⟩,⟨(R u38 Z1934 38),Z5394,(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨(R u49 Z2701 49),Z6455,(R u49 Z2701 49),(R u49 Z2701 49)⟩⟩,⟨⟨(R u65 Z237 65),Z3759,(R (R Z7314 u24 24) u88 88),(R u65 Z237 65)⟩,⟨Z1236,Z4810,(R Z7848 u108 108),Z1236⟩,⟨Z2148,(R Z5569 u90 90),Z2148,Z2148⟩,⟨(R Z2907 u88 88),(R Z6683 u108 108),(R Z2907 u88 88),(R Z2907 u88 88)⟩⟩,⟨⟨Z465,Z4008,(R (R Z7510 u24 24) u88 88),Z465⟩,⟨(R u76 Z1426 76),(R Z5100 u78 78),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨Z2342,(R Z5959 u68 68),Z2342,Z2342⟩,⟨Z3112,(R Z6810 u68 68),Z3112,Z3112⟩⟩,⟨⟨(R u79 Z742 79),Z4270,Z7597,(R u79 Z742 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5235,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2536 113),Z6236,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R u63 Z3273 63),(R (R Z6956 u24 24) u88 88),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3616,Z7099,(R u65 Z31 65)⟩,⟨Z1025,Z4664,Z7746,Z1025⟩,⟨(R u104 Z2007 104),(R Z5425 u90 90),(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R u38 Z2756 38),Z6556,(R u38 Z2756 38),(R u38 Z2756 38)⟩⟩,⟨⟨Z285,Z3823,Z7345,Z285⟩,⟨(R u18 Z1290 18),Z4842,(R u18 Z1290 18),(R u18 Z1290 18)⟩,⟨Z2171,Z5644,Z2171,Z2171⟩,⟨Z2961,(R Z6723 u68 68),Z2961,Z2961⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),(R Z4124 u78 78),(R (R Z7528 u24 24) u88 88),(R u79 (R u76 Z544 76) 79)⟩,⟨Z1479,(R Z5142 u78 78),Z1479,Z1479⟩,⟨Z2361,(R Z5999 u68 68),Z2361,Z2361⟩,⟨(R u127 Z3165 127),(R Z6842 u68 68),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u15 Z760 15),Z4346,(R Z7623 u108 108),(R u15 Z760 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5262,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2569 113),(R (R Z6294 u24 24) u88 88),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3327,Z6980,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3661,Z7129,(R u65 Z70 65)⟩,⟨Z1074,(R Z4753 u78 78),Z7774,Z1074⟩,⟨Z2084,Z5486,Z2084,Z2084⟩,⟨Z2806,Z6590,Z2806,Z2806⟩⟩,⟨⟨(R u79 Z341 79),Z3861,(R (R Z7399 u24 24) u88 88),(R u79 Z341 79)⟩,⟨Z1311,Z4898,Z1311,Z1311⟩,⟨Z2214,Z5738,Z2214,Z2214⟩,⟨(R Z3015 u90 90),(R Z6747 u68 68),(R Z3015 u90 90),(R Z3015 u90 90)⟩⟩,⟨⟨(R u15 Z619 15),(R Z4168 u78 78),(R (R Z7554 u24 24) u88 88),(R u15 Z619 15)⟩,⟨Z1502,(R Z5180 u78 78),Z1502,Z1502⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6026 u68 68),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u63 Z3232 63),(R Z6873 u68 68),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u18 Z878 18),(R Z4404 u90 90),(R Z7647 u108 108),(R u18 Z878 18)⟩,⟨(R Z1787 u36 36),Z5303,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u113 Z2623 113),(R (R Z6362 u24 24) u88 88),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3420,Z7000,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),Z3704,Z7160,(R (R Z163 u12 12) u36 36)⟩,⟨(R (R Z1125 u82 82) u88 88),Z4779,(R Z7810 u108 108),(R (R Z1125 u82 82) u88 88)⟩,⟨Z2131,(R Z5526 u90 90),Z2131,Z2131⟩,⟨(R u127 Z2852 127),Z6624,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u1 Z408 1),Z3885,(R (R Z7492 u24 24) u88 88),(R u1 Z408 1)⟩,⟨Z1390,(R (R Z5074 u78 78) u90 90),Z1390,Z1390⟩,⟨(R (R Z2267 u12 12) u36 36),Z5839,(R (R Z2267 u12 12) u36 36),(R (R Z2267 u12 12) u36 36)⟩,⟨Z3068,(R Z6792 u68 68),Z3068,Z3068⟩⟩,⟨⟨Z691,Z4212,Z7570,Z691⟩,⟨(R u62 Z1518 62),Z5206,(R u62 Z1518 62),(R u62 Z1518 62)⟩,⟨(R u49 Z2511 49),Z6108,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u127 Z3256 127),Z6920,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z950,Z4484,Z7691,Z950⟩,⟨(R u38 Z1873 38),(R Z5337 u90 90),(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨Z2678,(R (R Z6391 u24 24) u88 88),Z2678,Z2678⟩,⟨Z3498,(R Z7029 u108 108),Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u17 17),Z3578,(R (R Z7086 u24 24) u88 88),(R (R u1 Z18 1) u17 17)⟩,⟨(R u18 Z984 18),Z4546,Z7728,(R u18 Z984 18)⟩,⟨(R u38 Z1944 38),Z5401,(R u38 Z1944 38),(R u38 Z1944 38)⟩,⟨(R u113 Z2727 113),Z6483,(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨Z247,Z3763,(R (R Z7318 u24 24) u88 88),Z247⟩,⟨(R Z1256 u17 17),(R Z4815 u90 90),Z7852,(R Z1256 u17 17)⟩,⟨Z2152,(R Z5577 u90 90),Z2152,Z2152⟩,⟨(R u49 Z2921 49),Z6700,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R Z483 u12 12),Z4024,(R (R Z7514 u24 24) u88 88),(R Z483 u12 12)⟩,⟨(R u76 Z1430 76),(R (R Z5109 u78 78) u90 90),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2347,(R (R (R Z5974 u24 24) u68 68) u88 88),Z2347,Z2347⟩,⟨(R Z3120 u108 108),(R Z6815 u68 68),(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R u79 Z746 79),Z4298,Z7602,(R u79 Z746 79)⟩,⟨Z1629,Z5243,Z1629,Z1629⟩,⟨Z2541,Z6252,Z2541,Z2541⟩,⟨(R u127 Z3297 127),Z6960,(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3620,Z7104,(R u1 Z36 1)⟩,⟨Z1051,Z4684,Z7758,Z1051⟩,⟨(R u104 (R u100 Z2061 100) 104),Z5436,(R u104 (R u100 Z2061 100) 104),(R u104 (R u100 Z2061 100) 104)⟩,⟨(R u62 (R u38 Z2767 38) 62),Z6564,(R u62 (R u38 Z2767 38) 62),(R u62 (R u38 Z2767 38) 62)⟩⟩,⟨⟨(R (R Z297 u78 78) u102 102),Z3829,Z7352,(R (R Z297 u78 78) u102 102)⟩,⟨Z1294,Z4857,Z1294,Z1294⟩,⟨Z2181,Z5660,Z2181,Z2181⟩,⟨Z2975,(R Z6728 u68 68),Z2975,Z2975⟩⟩,⟨⟨(R u79 Z555 79),(R Z4132 u78 78),(R (R Z7533 u24 24) u88 88),(R u79 Z555 79)⟩,⟨Z1483,(R Z5146 u78 78),Z1483,Z1483⟩,⟨(R u62 (R u38 Z2365 38) 62),(R Z6008 u68 68),(R u62 (R u38 Z2365 38) 62),(R u62 (R u38 Z2365 38) 62)⟩,⟨(R u62 Z3184 62),(R Z6848 u68 68),(R u62 Z3184 62),(R u62 Z3184 62)⟩⟩,⟨⟨(R u15 Z767 15),Z4362,Z7628,(R u15 Z767 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5285,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2575 113),Z6311,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3357,Z6986,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3672,Z7135,(R u1 Z92 1)⟩,⟨(R u18 Z1082 18),(R Z4761 u78 78),Z7786,(R u18 Z1082 18)⟩,⟨Z2105,Z5492,Z2105,Z2105⟩,⟨(R u63 Z2815 63),Z6598,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨Z349,Z3866,(R (R Z7403 u24 24) u88 88),Z349⟩,⟨Z1363,(R (R Z5059 u78 78) u90 90),Z1363,Z1363⟩,⟨(R Z2236 u108 108),Z5744,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u63 Z3024 63),(R Z6769 u68 68),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u15 Z632 15),(R Z4175 u78 78),(R (R (R Z7558 u24 24) u88 88) u108 108),(R u15 Z632 15)⟩,⟨Z1506,(R Z5190 u78 78),Z1506,Z1506⟩,⟨(R u127 (R u79 Z2446 79) 127),(R (R Z6047 u24 24) u88 88),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u63 Z3241 63),(R (R Z6877 u68 68) u108 108),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u18 (R Z887 u17 17) 18),(R Z4412 u90 90),Z7652,(R u18 (R Z887 u17 17) 18)⟩,⟨(R u100 Z1796 100),Z5308,(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R u113 Z2634 113),(R (R Z6367 u24 24) u88 88),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3456,Z7006,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R (R Z167 u12 12) u36 36),Z3719,(R Z7166 u108 108),(R (R Z167 u12 12) u36 36)⟩,⟨(R Z1153 u24 24),Z4784,Z7817,(R Z1153 u24 24)⟩,⟨Z2136,(R Z5534 u90 90),Z2136,Z2136⟩,⟨(R Z2880 u40 40),Z6658,(R Z2880 u40 40),(R Z2880 u40 40)⟩⟩,⟨⟨Z429,(R Z3978 u78 78),(R (R Z7497 u24 24) u88 88),Z429⟩,⟨Z1395,(R Z5080 u78 78),Z1395,Z1395⟩,⟨Z2316,Z5847,Z2316,Z2316⟩,⟨Z3086,(R (R (R Z6796 u24 24) u68 68) u88 88),Z3086,Z3086⟩⟩,⟨⟨Z695,Z4234,Z7577,Z695⟩,⟨(R (R Z1547 u78 78) u90 90),Z5215,(R (R Z1547 u78 78) u90 90),(R (R Z1547 u78 78) u90 90)⟩,⟨(R u49 (R Z2524 u17 17) 49),Z6119,(R u49 (R Z2524 u17 17) 49),(R u49 (R Z2524 u17 17) 49)⟩,⟨(R u127 Z3260 127),Z6937,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨Z960,Z4498,Z7695,Z960⟩,⟨Z1911,Z5349,Z1911,Z1911⟩,⟨(R u100 Z2683 100),(R (R Z6396 u24 24) u88 88),(R u100 Z2683 100),(R u100 Z2683 100)⟩,⟨Z3522,Z7033,Z3522,Z3522⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3591,(R (R Z7091 u24 24) u88 88),(R u65 Z22 65)⟩,⟨Z1005,Z4634,Z7733,Z1005⟩,⟨Z1977,Z5408,Z1977,Z1977⟩,⟨(R u113 Z2738 113),Z6536,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨Z258,Z3771,Z7330,Z258⟩,⟨Z1274,(R Z4821 u90 90),Z1274,Z1274⟩,⟨Z2156,(R Z5584 u90 90),Z2156,Z2156⟩,⟨(R u113 Z2943 113),(R Z6713 u68 68),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u76 Z500 76),Z4032,(R (R Z7519 u24 24) u88 88),(R u76 Z500 76)⟩,⟨(R u76 Z1440 76),(R (R Z5113 u78 78) u90 90),(R u76 Z1440 76),(R u76 Z1440 76)⟩,⟨Z2352,(R Z5982 u68 68),Z2352,Z2352⟩,⟨Z3124,(R Z6828 u68 68),Z3124,Z3124⟩⟩,⟨⟨(R u79 Z750 79),Z4304,(R Z7607 u108 108),(R u79 Z750 79)⟩,⟨Z1645,Z5251,Z1645,Z1645⟩,⟨(R u49 (R u18 Z2545 18) 49),Z6264,(R u49 (R u18 Z2545 18) 49),(R u49 (R u18 Z2545 18) 49)⟩,⟨(R Z3316 u126 126),Z6967,(R Z3316 u126 126),(R Z3316 u126 126)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3639,Z7115,(R u1 Z40 1)⟩,⟨Z1058,Z4698,(R Z7762 u108 108),Z1058⟩,⟨(R u104 Z2065 104),Z5447,(R u104 Z2065 104),(R u104 Z2065 104)⟩,⟨Z2783,Z6578,Z2783,Z2783⟩⟩,⟨⟨(R u15 Z308 15),Z3837,Z7375,(R u15 Z308 15)⟩,⟨Z1298,Z4883,Z1298,Z1298⟩,⟨(R Z2185 u108 108),Z5690,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z2981,(R Z6735 u68 68),Z2981,Z2981⟩⟩,⟨⟨(R u76 Z603 76),(R Z4140 u78 78),(R (R Z7537 u24 24) u88 88),(R u76 Z603 76)⟩,⟨Z1493,(R Z5169 u78 78),Z1493,Z1493⟩,⟨Z2375,(R Z6014 u68 68),Z2375,Z2375⟩,⟨(R u62 Z3196 62),(R Z6857 u68 68),(R u62 Z3196 62),(R u62 Z3196 62)⟩⟩,⟨⟨(R u79 (R u76 Z791 76) 79),(R Z4376 u90 90),(R Z7638 u108 108),(R u79 (R u76 Z791 76) 79)⟩,⟨(R Z1736 u36 36),Z5292,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u49 Z2597 49),Z6342,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3395,Z6991,Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3682,(R Z7140 u108 108),(R u65 Z126 65)⟩,⟨(R u18 Z1094 18),Z4769,Z7792,(R u18 Z1094 18)⟩,⟨Z2110,Z5504,Z2110,Z2110⟩,⟨(R u127 Z2834 127),(R Z6611 u108 108),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z3875,(R (R Z7409 u24 24) u88 88),(R (R Z376 u24 24) u40 40)⟩,⟨Z1370,(R Z5065 u78 78),Z1370,Z1370⟩,⟨Z2241,Z5819,Z2241,Z2241⟩,⟨(R u127 Z3049 127),(R Z6777 u68 68),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u79 Z658 79),(R Z4182 u78 78),(R (R Z7562 u24 24) u88 88),(R u79 Z658 79)⟩,⟨(R u62 Z1510 62),Z5196,(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨(R Z2476 u40 40),Z6068,(R Z2476 u40 40),(R Z2476 u40 40)⟩,⟨(R u127 Z3248 127),(R Z6881 u68 68),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z922,Z4448,Z7677,Z922⟩,⟨(R u100 Z1801 100),Z5320,(R u100 Z1801 100),(R u100 Z1801 100)⟩,⟨Z2647,(R (R Z6372 u24 24) u88 88),Z2647,Z2647⟩,⟨Z3464,(R Z7011 u108 108),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3732,Z7172,(R u1 Z211 1)⟩,⟨Z1171,Z4792,Z7839,Z1171⟩,⟨Z2140,(R Z5538 u90 90),Z2140,Z2140⟩,⟨(R (R Z2885 u24 24) u40 40),Z6663,(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩⟩,⟨⟨(R u65 Z441 65),Z3988,(R (R Z7501 u24 24) u88 88),(R u65 Z441 65)⟩,⟨Z1401,(R Z5084 u78 78),Z1401,Z1401⟩,⟨Z2327,Z5855,Z2327,Z2327⟩,⟨Z3093,(R (R (R (R Z6801 u24 24) u68 68) u88 88) u108 108),Z3093,Z3093⟩⟩,⟨⟨(R u15 Z727 15),Z4244,Z7584,(R u15 Z727 15)⟩,⟨(R (R (R Z1552 u78 78) u90 90) u126 126),(R Z5223 u90 90),(R (R (R Z1552 u78 78) u90 90) u126 126),(R (R (R Z1552 u78 78) u90 90) u126 126)⟩,⟨(R u113 Z2528 113),Z6139,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u63 (R u62 Z3265 62) 63),(R (R Z6947 u24 24) u88 88),(R u63 (R u62 Z3265 62) 63),(R u63 (R u62 Z3265 62) 63)⟩⟩,⟨⟨Z964,Z4508,Z7706,Z964⟩,⟨(R Z1920 u102 102),Z5360,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨Z2688,Z6414,Z2688,Z2688⟩,⟨Z3538,Z7058,Z3538,Z3538⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3596,Z7095,(R u65 Z27 65)⟩,⟨(R (R Z1020 u68 68) u82 82),Z4652,Z7740,(R (R Z1020 u68 68) u82 82)⟩,⟨(R Z2001 u40 40),Z5415,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u113 Z2745 113),Z6547,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u38 Z263 38),Z3794,Z7335,(R u38 Z263 38)⟩,⟨(R Z1283 u90 90),Z4827,(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2167,Z5629,Z2167,Z2167⟩,⟨(R u113 Z2953 113),(R Z6719 u68 68),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u15 Z525 15),Z4040,(R (R Z7523 u24 24) u88 88),(R u15 Z525 15)⟩,⟨Z1469,(R Z5135 u78 78),Z1469,Z1469⟩,⟨(R u38 Z2357 38),(R Z5992 u68 68),(R u38 Z2357 38),(R u38 Z2357 38)⟩,⟨(R u63 Z3140 63),(R Z6836 u68 68),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u79 Z754 79),Z4322,(R Z7618 u108 108),(R u79 Z754 79)⟩,⟨(R Z1656 u88 88),Z5255,(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R u49 Z2549 49),Z6280,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3320,Z6974,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3645,Z7124,(R u1 Z44 1)⟩,⟨Z1069,Z4716,Z7766,Z1069⟩,⟨(R u104 (R u100 Z2075 100) 104),Z5460,(R u104 (R u100 Z2075 100) 104),(R u104 (R u100 Z2075 100) 104)⟩,⟨(R Z2802 u102 102),(R Z6583 u108 108),(R Z2802 u102 102),(R Z2802 u102 102)⟩⟩,⟨⟨(R u79 Z331 79),Z3849,Z7393,(R u79 Z331 79)⟩,⟨Z1304,Z4889,Z1304,Z1304⟩,⟨Z2191,Z5732,Z2191,Z2191⟩,⟨Z3005,(R (R Z6743 u68 68) u108 108),Z3005,Z3005⟩⟩,⟨⟨(R (R u76 (R Z615 u68 68) 76) u108 108),(R Z4148 u78 78),(R (R Z7543 u24 24) u88 88),(R (R u76 (R Z615 u68 68) 76) u108 108)⟩,⟨Z1497,(R Z5175 u78 78),Z1497,Z1497⟩,⟨(R (R (R Z2399 u78 78) u102 102) u126 126),(R Z6018 u68 68),(R (R (R Z2399 u78 78) u102 102) u126 126),(R (R (R Z2399 u78 78) u102 102) u126 126)⟩,⟨(R u62 Z3200 62),(R Z6861 u68 68),(R u62 Z3200 62),(R u62 Z3200 62)⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z4394 u90 90),Z7642,(R u113 (R u65 Z853 65) 113)⟩,⟨(R Z1763 u102 102),Z5296,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u49 Z2609 49),(R (R Z6354 u24 24) u88 88),(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3412,(R Z6996 u108 108),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3697,Z7148,(R u65 Z130 65)⟩,⟨Z1112,Z4773,Z7796,Z1112⟩,⟨Z2116,(R Z5515 u90 90),Z2116,Z2116⟩,⟨(R u127 Z2846 127),Z6619,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u104 Z383 104),Z3880,Z7442,(R u104 Z383 104)⟩,⟨Z1381,(R Z5069 u78 78),Z1381,Z1381⟩,⟨Z2254,Z5828,Z2254,Z2254⟩,⟨(R u127 Z3057 127),(R Z6783 u68 68),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z679,(R Z4198 u90 90),(R (R Z7566 u24 24) u88 88),Z679⟩,⟨Z1514,Z5202,Z1514,Z1514⟩,⟨(R u104 Z2494 104),Z6087,(R u104 Z2494 104),(R u104 Z2494 104)⟩,⟨(R u127 Z3252 127),Z6892,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R Z940 u17 17),Z4464,Z7685,(R Z940 u17 17)⟩,⟨(R u104 (R u100 Z1850 100) 104),(R Z5329 u90 90),(R u104 (R u100 Z1850 100) 104),(R u104 (R u100 Z1850 100) 104)⟩,⟨(R Z2670 u36 36),(R (R (R Z6383 u24 24) u88 88) u108 108),(R Z2670 u36 36),(R Z2670 u36 36)⟩,⟨Z3489,(R Z7022 u108 108),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3739,(R (R Z7308 u24 24) u88 88),(R u65 Z226 65)⟩,⟨(R Z1179 u88 88),Z4801,(R Z7844 u108 108),(R Z1179 u88 88)⟩,⟨Z2144,(R Z5563 u90 90),Z2144,Z2144⟩,⟨Z2896,(R Z6675 u108 108),Z2896,Z2896⟩⟩,⟨⟨(R u65 Z450 65),Z4000,(R (R Z7506 u24 24) u88 88),(R u65 Z450 65)⟩,⟨Z1409,(R Z5091 u78 78),Z1409,Z1409⟩,⟨Z2331,Z5866,Z2331,Z2331⟩,⟨Z3101,(R (R (R Z6805 u24 24) u68 68) u88 88),Z3101,Z3101⟩⟩,⟨⟨(R u15 Z734 15),Z4254,Z7591,(R u15 Z734 15)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5229 u90 90),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2532 113),Z6155,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u63 Z3269 63),(R (R Z6951 u24 24) u88 88),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨Z969,Z4534,Z7710,Z969⟩,⟨(R u38 Z1930 38),Z5369,(R u38 Z1930 38),(R u38 Z1930 38)⟩,⟨(R u100 Z2692 100),Z6438,(R u100 Z2692 100),(R u100 Z2692 100)⟩,⟨Z3557,Z7067,Z3557,Z3557⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3574,(R (R Z7083 u24 24) u88 88),(R u1 Z5 1)⟩,⟨Z978,Z4542,(R Z7724 u108 108),Z978⟩,⟨(R u38 Z1941 38),Z5397,(R u38 Z1941 38),(R u38 Z1941 38)⟩,⟨(R u49 Z2706 49),Z6463,(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R u65 Z238 65),Z3760,(R (R (R Z7315 u24 24) u88 88) u108 108),(R u65 Z238 65)⟩,⟨Z1238,Z4811,Z7849,Z1238⟩,⟨Z2149,(R Z5572 u90 90),Z2149,Z2149⟩,⟨Z2912,(R Z6686 u108 108),Z2912,Z2912⟩⟩,⟨⟨Z478,Z4018,(R (R Z7511 u24 24) u88 88),Z478⟩,⟨Z1427,(R (R Z5103 u78 78) u90 90),Z1427,Z1427⟩,⟨Z2343,(R Z5968 u68 68),Z2343,Z2343⟩,⟨Z3115,(R Z6812 u68 68),Z3115,Z3115⟩⟩,⟨⟨(R u79 Z743 79),Z4282,Z7599,(R u79 Z743 79)⟩,⟨Z1606,Z5236,Z1606,Z1606⟩,⟨(R u113 Z2537 113),(R (R Z6238 u24 24) u88 88),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u63 Z3274 63),(R (R Z6957 u24 24) u88 88),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3617,Z7101,(R u65 Z32 65)⟩,⟨Z1027,Z4668,(R Z7754 u108 108),Z1027⟩,⟨(R u104 Z2009 104),(R Z5427 u90 90),(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R u62 (R u38 Z2761 38) 62),Z6558,(R u62 (R u38 Z2761 38) 62),(R u62 (R u38 Z2761 38) 62)⟩⟩,⟨⟨(R Z294 u78 78),Z3826,Z7349,(R Z294 u78 78)⟩,⟨Z1291,Z4851,Z1291,Z1291⟩,⟨Z2172,Z5650,Z2172,Z2172⟩,⟨Z2965,(R Z6725 u68 68),Z2965,Z2965⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),(R Z4126 u78 78),(R (R Z7529 u24 24) u88 88),(R u79 (R u76 Z545 76) 79)⟩,⟨Z1480,(R Z5143 u78 78),Z1480,Z1480⟩,⟨(R u62 (R u38 Z2362 38) 62),(R Z6000 u68 68),(R u62 (R u38 Z2362 38) 62),(R u62 (R u38 Z2362 38) 62)⟩,⟨(R u127 Z3166 127),(R Z6844 u68 68),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u15 Z761 15),Z4348,(R Z7624 u108 108),(R u15 Z761 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5264,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2570 113),(R (R Z6295 u24 24) u88 88),(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3345,Z6981,Z3345,Z3345⟩⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u82 82),Z3665,Z7131,(R (R Z87 u68 68) u82 82)⟩,⟨Z1075,(R (R Z4754 u78 78) u90 90),Z7775,Z1075⟩,⟨Z2095,Z5488,Z2095,Z2095⟩,⟨(R u63 Z2808 63),Z6591,(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨(R u79 Z343 79),Z3862,(R (R Z7400 u24 24) u88 88),(R u79 Z343 79)⟩,⟨Z1341,Z4899,Z1341,Z1341⟩,⟨Z2229,Z5739,Z2229,Z2229⟩,⟨(R (R Z3016 u90 90) u126 126),(R (R (R Z6765 u24 24) u68 68) u88 88),(R (R Z3016 u90 90) u126 126),(R (R Z3016 u90 90) u126 126)⟩⟩,⟨⟨(R u15 Z621 15),(R Z4170 u78 78),(R (R Z7555 u24 24) u88 88),(R u15 Z621 15)⟩,⟨Z1503,(R Z5183 u78 78),Z1503,Z1503⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6028 u68 68),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u63 Z3234 63),(R (R Z6874 u68 68) u108 108),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u18 Z879 18),(R Z4406 u90 90),Z7648,(R u18 Z879 18)⟩,⟨(R Z1788 u36 36),Z5304,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u113 Z2624 113),(R (R Z6363 u24 24) u88 88),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3451,Z7001,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3706,Z7162,(R Z164 u36 36)⟩,⟨(R Z1127 u82 82),Z4780,(R Z7811 u108 108),(R Z1127 u82 82)⟩,⟨Z2133,(R Z5528 u90 90),Z2133,Z2133⟩,⟨Z2855,Z6628,Z2855,Z2855⟩⟩,⟨⟨(R u1 Z414 1),Z3886,(R (R Z7493 u24 24) u88 88),(R u1 Z414 1)⟩,⟨Z1392,(R Z5075 u78 78),Z1392,Z1392⟩,⟨(R (R Z2268 u12 12) u36 36),Z5840,(R (R Z2268 u12 12) u36 36),(R (R Z2268 u12 12) u36 36)⟩,⟨Z3071,(R (R (R Z6793 u24 24) u68 68) u88 88),Z3071,Z3071⟩⟩,⟨⟨Z692,Z4228,Z7572,Z692⟩,⟨(R u62 Z1519 62),(R Z5208 u90 90),(R u62 Z1519 62),(R u62 Z1519 62)⟩,⟨(R u49 Z2515 49),Z6111,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u127 Z3257 127),Z6929,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z951,Z4488,(R Z7692 u108 108),Z951⟩,⟨(R u38 Z1874 38),(R Z5338 u90 90),(R u38 Z1874 38),(R u38 Z1874 38)⟩,⟨(R u100 Z2679 100),(R (R Z6392 u24 24) u88 88),(R u100 Z2679 100),(R u100 Z2679 100)⟩,⟨Z3505,(R Z7030 u108 108),Z3505,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3579,(R (R Z7087 u24 24) u88 88),(R u65 Z19 65)⟩,⟨(R u18 Z985 18),Z4548,Z7729,(R u18 Z985 18)⟩,⟨(R (R u38 Z1945 38) u40 40),Z5404,(R (R u38 Z1945 38) u40 40),(R (R u38 Z1945 38) u40 40)⟩,⟨(R u113 Z2731 113),Z6518,(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨Z249,Z3764,(R (R Z7319 u24 24) u88 88),Z249⟩,⟨(R Z1259 u17 17),(R Z4818 u90 90),(R Z1259 u17 17),(R Z1259 u17 17)⟩,⟨Z2153,(R Z5578 u90 90),Z2153,Z2153⟩,⟨(R u49 Z2932 49),Z6703,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z484,Z4026,(R (R Z7516 u24 24) u88 88),Z484⟩,⟨(R u76 Z1437 76),(R (R Z5110 u78 78) u90 90),(R u76 Z1437 76),(R u76 Z1437 76)⟩,⟨Z2348,(R (R (R Z5975 u24 24) u68 68) u88 88),Z2348,Z2348⟩,⟨(R Z3121 u108 108),(R Z6816 u68 68),(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩,⟨⟨(R u79 Z747 79),Z4299,Z7603,(R u79 Z747 79)⟩,⟨(R Z1630 u24 24),Z5244,(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u49 Z2542 49),Z6256,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u127 Z3298 127),Z6962,(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3632,Z7106,(R u1 Z37 1)⟩,⟨Z1052,Z4688,(R Z7759 u108 108),Z1052⟩,⟨(R u104 (R u100 Z2062 100) 104),Z5439,(R u104 (R u100 Z2062 100) 104),(R u104 (R u100 Z2062 100) 104)⟩,⟨(R u62 Z2768 62),Z6568,(R u62 Z2768 62),(R u62 Z2768 62)⟩⟩,⟨⟨(R (R Z298 u78 78) u102 102),Z3830,Z7356,(R (R Z298 u78 78) u102 102)⟩,⟨Z1295,Z4877,Z1295,Z1295⟩,⟨Z2182,Z5661,Z2182,Z2182⟩,⟨(R u62 Z2976 62),(R Z6729 u68 68),(R u62 Z2976 62),(R u62 Z2976 62)⟩⟩,⟨⟨(R u79 Z556 79),(R (R Z4134 u78 78) u90 90),(R (R (R Z7534 u24 24) u88 88) u108 108),(R u79 Z556 79)⟩,⟨Z1490,(R Z5165 u78 78),Z1490,Z1490⟩,⟨(R u38 Z2366 38),(R (R Z6010 u68 68) u108 108),(R u38 Z2366 38),(R u38 Z2366 38)⟩,⟨(R u62 Z3188 62),(R Z6853 u68 68),(R u62 Z3188 62),(R u62 Z3188 62)⟩⟩,⟨⟨(R u15 Z768 15),Z4364,Z7629,(R u15 Z768 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5288,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R Z2593 u82 82),Z6315,(R Z2593 u82 82),(R Z2593 u82 82)⟩,⟨Z3359,(R Z6987 u108 108),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3675,Z7136,(R u1 Z100 1)⟩,⟨(R u18 Z1083 18),(R Z4764 u78 78),(R Z7787 u108 108),(R u18 Z1083 18)⟩,⟨Z2107,Z5496,Z2107,Z2107⟩,⟨(R u63 Z2820 63),Z6600,(R u63 Z2820 63),(R u63 Z2820 63)⟩⟩,⟨⟨Z353,Z3868,(R (R (R Z7406 u24 24) u88 88) u108 108),Z353⟩,⟨Z1364,(R Z5060 u78 78),Z1364,Z1364⟩,⟨(R Z2237 u108 108),Z5745,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u63 Z3025 63),(R Z6771 u68 68),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u15 Z634 15),(R Z4176 u78 78),(R (R (R Z7559 u24 24) u88 88) u108 108),(R u15 Z634 15)⟩,⟨(R u62 Z1507 62),Z5193,(R u62 Z1507 62),(R u62 Z1507 62)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R (R Z6048 u24 24) u88 88),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u63 Z3244 63),(R Z6878 u68 68),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u18 (R Z888 u17 17) 18),Z4424,Z7661,(R u18 (R Z888 u17 17) 18)⟩,⟨(R u100 Z1798 100),Z5310,(R u100 Z1798 100),(R u100 Z1798 100)⟩,⟨(R u113 Z2635 113),(R (R Z6368 u24 24) u88 88),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3458,Z7007,Z3458,Z3458⟩⟩⟩,⟨⟨⟨Z194,Z3725,Z7168,Z194⟩,⟨(R Z1154 u24 24),(R Z4785 u90 90),(R Z7833 u108 108),(R Z1154 u24 24)⟩,⟨Z2137,(R Z5535 u90 90),Z2137,Z2137⟩,⟨(R (R Z2882 u24 24) u40 40),Z6659,(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩⟩,⟨⟨(R u65 Z434 65),(R Z3980 u78 78),(R (R Z7498 u24 24) u88 88),(R u65 Z434 65)⟩,⟨Z1396,(R Z5081 u78 78),Z1396,Z1396⟩,⟨Z2318,Z5850,Z2318,Z2318⟩,⟨Z3087,(R (R (R Z6797 u24 24) u68 68) u88 88),Z3087,Z3087⟩⟩,⟨⟨Z696,Z4238,Z7578,Z696⟩,⟨(R (R (R Z1549 u78 78) u90 90) u126 126),Z5218,(R (R (R Z1549 u78 78) u90 90) u126 126),(R (R (R Z1549 u78 78) u90 90) u126 126)⟩,⟨(R u113 Z2525 113),Z6131,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u127 Z3261 127),Z6940,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨Z961,Z4500,Z7696,Z961⟩,⟨Z1912,Z5350,Z1912,Z1912⟩,⟨Z2684,(R (R Z6398 u24 24) u88 88),Z2684,Z2684⟩,⟨Z3524,Z7034,Z3524,Z3524⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3593,(R (R Z7092 u24 24) u88 88),(R u65 Z23 65)⟩,⟨(R (R (R Z1017 u68 68) u82 82) u88 88),Z4636,Z7735,(R (R (R Z1017 u68 68) u82 82) u88 88)⟩,⟨Z1989,Z5409,Z1989,Z1989⟩,⟨(R u113 Z2739 113),Z6539,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u38 Z260 38),Z3773,Z7331,(R u38 Z260 38)⟩,⟨Z1277,(R Z4822 u90 90),Z1277,Z1277⟩,⟨Z2159,Z5587,Z2159,Z2159⟩,⟨(R u113 Z2946 113),(R Z6715 u68 68),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R (R Z510 u78 78) u90 90),Z4034,(R (R Z7520 u24 24) u88 88),(R (R Z510 u78 78) u90 90)⟩,⟨(R Z1442 u90 90),(R Z5127 u78 78),(R Z1442 u90 90),(R Z1442 u90 90)⟩,⟨(R u38 Z2353 38),(R Z5986 u68 68),(R u38 Z2353 38),(R u38 Z2353 38)⟩,⟨(R u63 (R u62 Z3126 62) 63),(R Z6829 u68 68),(R u63 (R u62 Z3126 62) 63),(R u63 (R u62 Z3126 62) 63)⟩⟩,⟨⟨(R u79 Z751 79),Z4306,Z7608,(R u79 Z751 79)⟩,⟨(R Z1653 u88 88),Z5252,(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨(R u49 Z2546 49),Z6272,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3317,Z6970,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z41 1) 18),Z3641,Z7118,(R u18 (R u1 Z41 1) 18)⟩,⟨Z1059,Z4704,Z7763,Z1059⟩,⟨(R u104 Z2066 104),Z5450,(R u104 Z2066 104),(R u104 Z2066 104)⟩,⟨Z2792,Z6579,Z2792,Z2792⟩⟩,⟨⟨(R u15 Z309 15),Z3841,Z7387,(R u15 Z309 15)⟩,⟨(R u18 Z1299 18),Z4885,(R u18 Z1299 18),(R u18 Z1299 18)⟩,⟨(R Z2186 u108 108),Z5727,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R u62 Z2984 62),(R Z6737 u68 68),(R u62 Z2984 62),(R u62 Z2984 62)⟩⟩,⟨⟨(R u76 (R Z612 u68 68) 76),(R Z4142 u78 78),(R (R Z7538 u24 24) u88 88),(R u76 (R Z612 u68 68) 76)⟩,⟨Z1494,(R Z5172 u78 78),Z1494,Z1494⟩,⟨(R (R Z2395 u102 102) u126 126),(R Z6015 u68 68),(R (R Z2395 u102 102) u126 126),(R (R Z2395 u102 102) u126 126)⟩,⟨(R u62 Z3197 62),(R (R Z6858 u68 68) u108 108),(R u62 Z3197 62),(R u62 Z3197 62)⟩⟩,⟨⟨(R u79 Z792 79),(R Z4378 u90 90),Z7639,(R u79 Z792 79)⟩,⟨(R u100 Z1752 100),Z5293,(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨(R u49 Z2598 49),Z6346,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3397,Z6992,Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3684,Z7142,(R u65 Z127 65)⟩,⟨(R u18 Z1095 18),(R Z4770 u90 90),Z7793,(R u18 Z1095 18)⟩,⟨Z2112,Z5506,Z2112,Z2112⟩,⟨(R u127 Z2837 127),(R Z6612 u108 108),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z3876,(R Z7418 u108 108),(R (R Z377 u24 24) u40 40)⟩,⟨Z1371,(R Z5066 u78 78),Z1371,Z1371⟩,⟨Z2243,Z5823,Z2243,Z2243⟩,⟨(R u127 Z3050 127),(R Z6778 u68 68),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u79 Z659 79),(R Z4184 u78 78),(R (R Z7563 u24 24) u88 88),(R u79 Z659 79)⟩,⟨Z1511,Z5197,Z1511,Z1511⟩,⟨Z2477,Z6080,Z2477,Z2477⟩,⟨(R u127 Z3249 127),(R Z6882 u68 68),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z934,Z4450,(R Z7681 u108 108),Z934⟩,⟨Z1817,Z5323,Z1817,Z1817⟩,⟨Z2652,(R (R Z6378 u24 24) u88 88),Z2652,Z2652⟩,⟨Z3465,Z7012,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3733,Z7296,(R u1 Z213 1)⟩,⟨Z1174,Z4795,Z7840,Z1174⟩,⟨Z2141,(R Z5539 u90 90),Z2141,Z2141⟩,⟨Z2886,Z6667,Z2886,Z2886⟩⟩,⟨⟨(R u65 Z446 65),(R Z3994 u90 90),(R (R Z7502 u24 24) u88 88),(R u65 Z446 65)⟩,⟨Z1403,(R Z5085 u78 78),Z1403,Z1403⟩,⟨Z2328,Z5858,Z2328,Z2328⟩,⟨Z3094,(R (R (R Z6802 u24 24) u68 68) u88 88),Z3094,Z3094⟩⟩,⟨⟨(R u15 Z728 15),Z4246,Z7585,(R u15 Z728 15)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5224 u90 90),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2529 113),Z6140,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u63 (R u62 Z3266 62) 63),(R (R Z6948 u24 24) u88 88),(R u63 (R u62 Z3266 62) 63),(R u63 (R u62 Z3266 62) 63)⟩⟩,⟨⟨Z965,Z4522,(R Z7707 u108 108),Z965⟩,⟨(R Z1922 u102 102),Z5361,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u100 Z2689 100),Z6416,(R u100 Z2689 100),(R u100 Z2689 100)⟩,⟨Z3540,Z7062,Z3540,Z3540⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3613,Z7096,(R u65 Z28 65)⟩,⟨(R (R Z1021 u68 68) u88 88),Z4656,Z7742,(R (R Z1021 u68 68) u88 88)⟩,⟨(R Z2002 u40 40),(R Z5419 u90 90),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨Z2750,(R Z6551 u108 108),Z2750,Z2750⟩⟩,⟨⟨(R u38 Z265 38),Z3797,Z7339,(R u38 Z265 38)⟩,⟨(R Z1285 u90 90),Z4831,(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2168,Z5634,Z2168,Z2168⟩,⟨(R u113 Z2955 113),(R Z6720 u68 68),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u15 Z531 15),Z4042,(R (R Z7525 u24 24) u88 88),(R u15 Z531 15)⟩,⟨Z1470,(R Z5136 u78 78),Z1470,Z1470⟩,⟨(R u62 Z2358 62),(R Z5994 u68 68),(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨(R u127 Z3162 127),(R Z6837 u68 68),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u79 Z755 79),Z4326,Z7619,(R u79 Z755 79)⟩,⟨(R Z1657 u88 88),Z5256,(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u49 (R u18 Z2550 18) 49),Z6283,(R u49 (R u18 Z2550 18) 49),(R u49 (R u18 Z2550 18) 49)⟩,⟨Z3323,Z6976,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z45 1) 18),Z3647,Z7125,(R u18 (R u1 Z45 1) 18)⟩,⟨Z1070,Z4724,Z7767,Z1070⟩,⟨(R u104 Z2076 104),Z5461,(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨(R (R Z2803 u102 102) u126 126),(R Z6584 u108 108),(R (R Z2803 u102 102) u126 126),(R (R Z2803 u102 102) u126 126)⟩⟩,⟨⟨(R u79 Z334 79),Z3854,Z7394,(R u79 Z334 79)⟩,⟨(R u18 Z1305 18),Z4890,(R u18 Z1305 18),(R u18 Z1305 18)⟩,⟨Z2192,Z5734,Z2192,Z2192⟩,⟨(R Z3012 u126 126),(R Z6744 u68 68),(R Z3012 u126 126),(R Z3012 u126 126)⟩⟩,⟨⟨(R (R u76 (R Z616 u68 68) 76) u108 108),(R Z4158 u78 78),(R (R Z7544 u24 24) u88 88),(R (R u76 (R Z616 u68 68) 76) u108 108)⟩,⟨Z1499,(R Z5176 u78 78),Z1499,Z1499⟩,⟨(R (R (R Z2400 u78 78) u102 102) u126 126),(R Z6019 u68 68),(R (R (R Z2400 u78 78) u102 102) u126 126),(R (R (R Z2400 u78 78) u102 102) u126 126)⟩,⟨(R u62 Z3201 62),(R Z6862 u68 68),(R u62 Z3201 62),(R u62 Z3201 62)⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z4396 u90 90),Z7643,(R u113 (R u65 Z856 65) 113)⟩,⟨Z1765,Z5299,Z1765,Z1765⟩,⟨(R u49 Z2610 49),(R (R Z6358 u24 24) u88 88),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3413,Z6997,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R Z139 u68 68),Z3699,Z7150,(R Z139 u68 68)⟩,⟨Z1122,Z4776,Z7806,Z1122⟩,⟨Z2122,(R Z5517 u90 90),Z2122,Z2122⟩,⟨(R u127 Z2847 127),Z6621,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u104 Z394 104),Z3881,(R (R Z7489 u24 24) u88 88),(R u104 Z394 104)⟩,⟨Z1382,(R Z5070 u78 78),Z1382,Z1382⟩,⟨(R Z2263 u36 36),Z5830,(R Z2263 u36 36),(R Z2263 u36 36)⟩,⟨(R u127 Z3061 127),(R Z6785 u68 68),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z688,Z4202,Z7567,Z688⟩,⟨(R u62 Z1515 62),Z5203,(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨(R u104 Z2495 104),Z6095,(R u104 Z2495 104),(R u104 Z2495 104)⟩,⟨(R u127 Z3253 127),Z6895,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R Z941 u17 17),Z4470,Z7687,(R Z941 u17 17)⟩,⟨(R u104 (R u100 Z1856 100) 104),(R Z5333 u90 90),(R u104 (R u100 Z1856 100) 104),(R u104 (R u100 Z1856 100) 104)⟩,⟨(R Z2671 u36 36),(R (R (R Z6384 u24 24) u88 88) u108 108),(R Z2671 u36 36),(R Z2671 u36 36)⟩,⟨Z3493,Z7025,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3741,(R (R Z7309 u24 24) u88 88),(R u65 Z227 65)⟩,⟨(R Z1180 u88 88),Z4802,(R Z7845 u108 108),(R Z1180 u88 88)⟩,⟨Z2145,(R Z5564 u90 90),Z2145,Z2145⟩,⟨(R u104 Z2897 104),(R Z6676 u108 108),(R u104 Z2897 104),(R u104 Z2897 104)⟩⟩,⟨⟨(R u65 Z452 65),Z4002,(R (R (R Z7507 u24 24) u88 88) u108 108),(R u65 Z452 65)⟩,⟨Z1412,(R Z5095 u78 78),Z1412,Z1412⟩,⟨Z2338,Z5869,Z2338,Z2338⟩,⟨Z3106,(R Z6807 u68 68),Z3106,Z3106⟩⟩,⟨⟨(R u15 Z735 15),(R Z4258 u90 90),(R Z7592 u108 108),(R u15 Z735 15)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5230 u90 90),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2533 113),Z6156,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u63 Z3270 63),(R (R Z6953 u24 24) u88 88),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨Z970,Z4536,Z7711,Z970⟩,⟨(R u38 Z1931 38),Z5370,(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨(R u100 Z2693 100),Z6442,(R u100 Z2693 100),(R u100 Z2693 100)⟩,⟨Z3559,(R (R Z7068 u24 24) u88 88),Z3559,Z3559⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3575,(R (R Z7084 u24 24) u88 88),(R u1 Z8 1)⟩,⟨Z979,Z4543,(R Z7726 u108 108),Z979⟩,⟨(R u38 Z1942 38),Z5399,(R u38 Z1942 38),(R u38 Z1942 38)⟩,⟨(R u49 Z2707 49),(R Z6475 u108 108),(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R u65 Z239 65),Z3761,(R (R Z7316 u24 24) u88 88),(R u65 Z239 65)⟩,⟨Z1239,(R Z4813 u90 90),Z7850,Z1239⟩,⟨Z2150,(R Z5573 u90 90),Z2150,Z2150⟩,⟨(R u49 Z2914 49),Z6691,(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨(R Z481 u12 12),Z4020,(R (R Z7512 u24 24) u88 88),(R Z481 u12 12)⟩,⟨(R u76 Z1428 76),(R (R Z5104 u78 78) u90 90),(R u76 Z1428 76),(R u76 Z1428 76)⟩,⟨Z2344,(R Z5970 u68 68),Z2344,Z2344⟩,⟨(R Z3118 u108 108),(R (R Z6813 u68 68) u108 108),(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨(R u79 Z744 79),Z4284,(R Z7600 u108 108),(R u79 Z744 79)⟩,⟨(R Z1627 u24 24),Z5240,(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u113 Z2538 113),(R (R Z6240 u24 24) u88 88),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨(R u127 Z3295 127),(R (R Z6958 u24 24) u88 88),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3618,(R Z7102 u108 108),(R u65 Z34 65)⟩,⟨(R Z1046 u17 17),Z4676,Z7755,(R Z1046 u17 17)⟩,⟨(R u104 Z2010 104),(R Z5428 u90 90),(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R u62 Z2764 62),Z6559,(R u62 Z2764 62),(R u62 Z2764 62)⟩⟩,⟨⟨(R (R Z295 u78 78) u102 102),Z3827,Z7350,(R (R Z295 u78 78) u102 102)⟩,⟨Z1292,Z4854,Z1292,Z1292⟩,⟨Z2179,Z5656,Z2179,Z2179⟩,⟨(R u62 Z2966 62),(R (R Z6726 u68 68) u108 108),(R u62 Z2966 62),(R u62 Z2966 62)⟩⟩,⟨⟨(R u79 Z550 79),(R Z4128 u78 78),(R (R Z7530 u24 24) u88 88),(R u79 Z550 79)⟩,⟨Z1481,(R Z5144 u78 78),Z1481,Z1481⟩,⟨(R u38 Z2363 38),(R Z6006 u68 68),(R u38 Z2363 38),(R u38 Z2363 38)⟩,⟨(R Z3175 u126 126),(R Z6846 u68 68),(R Z3175 u126 126),(R Z3175 u126 126)⟩⟩,⟨⟨(R u15 Z762 15),Z4350,(R Z7626 u108 108),(R u15 Z762 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5265,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2572 113),(R (R Z6296 u24 24) u88 88),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3351,Z6983,Z3351,Z3351⟩⟩⟩,⟨⟨⟨Z88,Z3670,(R Z7132 u108 108),Z88⟩,⟨Z1076,(R Z4757 u78 78),(R Z7782 u108 108),Z1076⟩,⟨Z2099,Z5490,Z2099,Z2099⟩,⟨(R u63 Z2811 63),Z6595,(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨(R u79 Z344 79),Z3863,(R (R Z7401 u24 24) u88 88),(R u79 Z344 79)⟩,⟨Z1343,(R Z5057 u78 78),Z1343,Z1343⟩,⟨Z2230,Z5740,Z2230,Z2230⟩,⟨(R (R Z3017 u90 90) u126 126),(R Z6767 u68 68),(R (R Z3017 u90 90) u126 126),(R (R Z3017 u90 90) u126 126)⟩⟩,⟨⟨(R u15 Z622 15),(R Z4172 u78 78),(R (R Z7556 u24 24) u88 88),(R u15 Z622 15)⟩,⟨(R u62 Z1504 62),(R Z5187 u78 78),(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6040,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u63 Z3237 63),(R (R Z6875 u68 68) u108 108),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u18 (R Z885 u17 17) 18),(R Z4408 u90 90),Z7650,(R u18 (R Z885 u17 17) 18)⟩,⟨(R Z1789 u36 36),Z5305,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u113 Z2632 113),(R (R Z6364 u24 24) u88 88),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3452,(R Z7004 u108 108),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u36 36),Z3708,(R Z7163 u108 108),(R (R Z165 u12 12) u36 36)⟩,⟨(R (R Z1128 u82 82) u88 88),Z4781,Z7813,(R (R Z1128 u82 82) u88 88)⟩,⟨Z2134,(R Z5529 u90 90),Z2134,Z2134⟩,⟨Z2859,(R Z6655 u108 108),Z2859,Z2859⟩⟩,⟨⟨(R u1 Z415 1),Z3927,(R (R Z7495 u24 24) u88 88),(R u1 Z415 1)⟩,⟨Z1393,(R Z5076 u78 78),Z1393,Z1393⟩,⟨Z2295,Z5843,Z2295,Z2295⟩,⟨Z3074,(R (R (R Z6794 u24 24) u68 68) u88 88),Z3074,Z3074⟩⟩,⟨⟨Z693,Z4230,Z7575,Z693⟩,⟨(R u62 Z1520 62),Z5210,(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨(R u49 Z2516 49),(R (R Z6115 u24 24) u88 88),(R u49 Z2516 49),(R u49 Z2516 49)⟩,⟨(R u127 Z3258 127),(R (R Z6932 u24 24) u88 88),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨Z952,Z4492,Z7693,Z952⟩,⟨(R u38 Z1875 38),Z5341,(R u38 Z1875 38),(R u38 Z1875 38)⟩,⟨(R u100 Z2681 100),(R (R Z6394 u24 24) u88 88),(R u100 Z2681 100),(R u100 Z2681 100)⟩,⟨Z3517,Z7031,Z3517,Z3517⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3582,(R (R Z7089 u24 24) u88 88),(R u65 Z20 65)⟩,⟨(R u18 Z986 18),Z4628,Z7730,(R u18 Z986 18)⟩,⟨(R (R u38 Z1948 38) u40 40),Z5405,(R (R u38 Z1948 38) u40 40),(R (R u38 Z1948 38) u40 40)⟩,⟨(R u113 Z2732 113),Z6530,(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨(R u38 Z251 38),Z3765,Z7321,(R u38 Z251 38)⟩,⟨(R Z1260 u17 17),(R Z4819 u90 90),(R Z1260 u17 17),(R Z1260 u17 17)⟩,⟨Z2154,(R Z5581 u90 90),Z2154,Z2154⟩,⟨Z2935,Z6706,Z2935,Z2935⟩⟩,⟨⟨(R Z485 u12 12),Z4028,(R (R (R Z7517 u24 24) u88 88) u108 108),(R Z485 u12 12)⟩,⟨Z1438,(R (R Z5111 u78 78) u90 90),Z1438,Z1438⟩,⟨(R u38 Z2350 38),(R (R (R Z5976 u24 24) u68 68) u88 88),(R u38 Z2350 38),(R u38 Z2350 38)⟩,⟨(R Z3122 u108 108),(R Z6817 u68 68),(R Z3122 u108 108),(R Z3122 u108 108)⟩⟩,⟨⟨(R u79 Z748 79),Z4300,Z7604,(R u79 Z748 79)⟩,⟨(R Z1631 u24 24),Z5245,(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u49 Z2543 49),Z6260,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R u127 Z3299 127),Z6965,(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z38 1) 18),Z3633,Z7109,(R u18 (R u1 Z38 1) 18)⟩,⟨Z1053,Z4694,(R Z7760 u108 108),Z1053⟩,⟨(R u104 (R u100 Z2063 100) 104),Z5440,(R u104 (R u100 Z2063 100) 104),(R u104 (R u100 Z2063 100) 104)⟩,⟨(R u38 Z2769 38),Z6571,(R u38 Z2769 38),(R u38 Z2769 38)⟩⟩,⟨⟨(R (R Z299 u78 78) u102 102),Z3831,Z7360,(R (R Z299 u78 78) u102 102)⟩,⟨(R u18 Z1296 18),Z4879,(R u18 Z1296 18),(R u18 Z1296 18)⟩,⟨(R Z2183 u108 108),Z5685,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R u62 Z2977 62),(R Z6730 u68 68),(R u62 Z2977 62),(R u62 Z2977 62)⟩⟩,⟨⟨(R u79 Z557 79),(R (R Z4136 u78 78) u90 90),(R (R Z7535 u24 24) u88 88),(R u79 Z557 79)⟩,⟨Z1491,(R Z5166 u78 78),Z1491,Z1491⟩,⟨(R u62 Z2367 62),(R (R Z6011 u68 68) u108 108),(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨(R u62 Z3194 62),(R Z6854 u68 68),(R u62 Z3194 62),(R u62 Z3194 62)⟩⟩,⟨⟨(R u79 (R u76 Z789 76) 79),(R Z4372 u90 90),Z7631,(R u79 (R u76 Z789 76) 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5289,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2594,Z6318,Z2594,Z2594⟩,⟨Z3392,Z6989,Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3677,Z7137,(R u1 Z104 1)⟩,⟨Z1086,(R Z4766 u78 78),(R Z7789 u108 108),Z1086⟩,⟨Z2108,Z5500,Z2108,Z2108⟩,⟨(R u63 Z2823 63),Z6607,(R u63 Z2823 63),(R u63 Z2823 63)⟩⟩,⟨⟨Z354,Z3873,(R (R Z7407 u24 24) u88 88),Z354⟩,⟨Z1366,(R Z5061 u78 78),Z1366,Z1366⟩,⟨(R Z2238 u108 108),Z5747,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u63 Z3037 63),(R Z6775 u68 68),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u79 Z656 79),(R Z4178 u78 78),(R (R (R Z7560 u24 24) u88 88) u108 108),(R u79 Z656 79)⟩,⟨Z1508,(R Z5194 u90 90),Z1508,Z1508⟩,⟨Z2454,Z6063,Z2454,Z2454⟩,⟨(R u63 Z3245 63),(R Z6879 u68 68),(R u63 Z3245 63),(R u63 Z3245 63)⟩⟩,⟨⟨(R u18 (R Z889 u17 17) 18),Z4426,Z7665,(R u18 (R Z889 u17 17) 18)⟩,⟨(R u100 Z1799 100),(R Z5313 u90 90),(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u113 Z2636 113),(R (R Z6370 u24 24) u88 88),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3460,Z7008,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3726,Z7169,(R u1 Z200 1)⟩,⟨Z1167,Z4788,(R Z7834 u108 108),Z1167⟩,⟨Z2138,(R Z5536 u90 90),Z2138,Z2138⟩,⟨(R (R Z2883 u24 24) u40 40),Z6660,(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩⟩,⟨⟨(R u65 Z437 65),Z3982,(R (R Z7499 u24 24) u88 88),(R u65 Z437 65)⟩,⟨Z1398,(R Z5082 u78 78),Z1398,Z1398⟩,⟨Z2319,Z5853,Z2319,Z2319⟩,⟨Z3091,(R (R (R Z6798 u24 24) u68 68) u88 88),Z3091,Z3091⟩⟩,⟨⟨Z697,Z4240,Z7580,Z697⟩,⟨(R (R Z1550 u78 78) u126 126),Z5220,(R (R Z1550 u78 78) u126 126),(R (R Z1550 u78 78) u126 126)⟩,⟨(R u113 Z2526 113),Z6135,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u127 Z3263 127),Z6944,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨Z962,Z4502,Z7697,Z962⟩,⟨(R Z1918 u102 102),Z5352,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u100 Z2685 100),(R (R Z6399 u24 24) u88 88),(R u100 Z2685 100),(R u100 Z2685 100)⟩,⟨Z3525,Z7036,Z3525,Z3525⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3594,(R (R Z7093 u24 24) u88 88),(R u65 Z24 65)⟩,⟨(R (R Z1018 u82 82) u88 88),Z4638,Z7737,(R (R Z1018 u82 82) u88 88)⟩,⟨Z1990,Z5412,Z1990,Z1990⟩,⟨(R u113 Z2743 113),Z6540,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨Z261,Z3774,Z7332,Z261⟩,⟨Z1280,(R Z4823 u90 90),Z1280,Z1280⟩,⟨Z2161,Z5601,Z2161,Z2161⟩,⟨(R u113 Z2947 113),(R (R (R Z6717 u24 24) u68 68) u88 88),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨Z512,Z4036,(R (R Z7521 u24 24) u88 88),Z512⟩,⟨Z1447,(R Z5131 u78 78),Z1447,Z1447⟩,⟨Z2355,(R Z5988 u68 68),Z2355,Z2355⟩,⟨(R u63 (R u62 Z3127 62) 63),(R (R Z6834 u68 68) u108 108),(R u63 (R u62 Z3127 62) 63),(R u63 (R u62 Z3127 62) 63)⟩⟩,⟨⟨(R u79 Z752 79),(R Z4314 u90 90),Z7609,(R u79 Z752 79)⟩,⟨(R Z1654 u88 88),Z5253,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u49 Z2547 49),(R Z6276 u108 108),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3318,Z6972,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3642,Z7122,(R u1 Z42 1)⟩,⟨Z1063,Z4710,Z7764,Z1063⟩,⟨(R u104 (R u100 Z2073 100) 104),Z5451,(R u104 (R u100 Z2073 100) 104),(R u104 (R u100 Z2073 100) 104)⟩,⟨(R (R Z2800 u102 102) u126 126),Z6580,(R (R Z2800 u102 102) u126 126),(R (R Z2800 u102 102) u126 126)⟩⟩,⟨⟨(R u15 Z320 15),Z3847,(R Z7388 u108 108),(R u15 Z320 15)⟩,⟨(R u18 Z1302 18),Z4886,(R u18 Z1302 18),(R u18 Z1302 18)⟩,⟨(R Z2188 u108 108),Z5729,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z2989,(R Z6738 u68 68),Z2989,Z2989⟩⟩,⟨⟨(R (R u76 (R Z613 u68 68) 76) u108 108),(R Z4144 u78 78),(R (R (R Z7541 u24 24) u88 88) u108 108),(R (R u76 (R Z613 u68 68) 76) u108 108)⟩,⟨Z1495,(R Z5173 u78 78),Z1495,Z1495⟩,⟨(R (R Z2396 u78 78) u102 102),(R Z6016 u68 68),(R (R Z2396 u78 78) u102 102),(R (R Z2396 u78 78) u102 102)⟩,⟨(R u62 Z3198 62),(R Z6859 u68 68),(R u62 Z3198 62),(R u62 Z3198 62)⟩⟩,⟨⟨(R u79 Z793 79),(R Z4380 u90 90),Z7640,(R u79 Z793 79)⟩,⟨(R u100 Z1753 100),Z5294,(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R u49 Z2606 49),Z6348,(R u49 Z2606 49),(R u49 Z2606 49)⟩,⟨Z3399,Z6993,Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3686,Z7144,(R u65 Z128 65)⟩,⟨Z1110,Z4771,Z7794,Z1110⟩,⟨Z2113,(R Z5509 u90 90),Z2113,Z2113⟩,⟨(R u127 Z2840 127),Z6615,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z3878,Z7419,(R (R Z378 u24 24) u40 40)⟩,⟨Z1375,(R Z5067 u78 78),Z1375,Z1375⟩,⟨Z2245,Z5824,Z2245,Z2245⟩,⟨(R u127 Z3051 127),(R (R (R Z6779 u24 24) u68 68) u88 88),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u79 Z660 79),Z4190,(R (R Z7564 u24 24) u88 88),(R u79 Z660 79)⟩,⟨Z1512,Z5200,Z1512,Z1512⟩,⟨(R Z2478 u40 40),(R Z6083 u108 108),(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨(R u127 Z3250 127),(R Z6883 u68 68),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z935,Z4452,Z7683,Z935⟩,⟨(R u104 (R u100 Z1845 100) 104),(R Z5327 u90 90),(R u104 (R u100 Z1845 100) 104),(R u104 (R u100 Z1845 100) 104)⟩,⟨Z2665,(R (R Z6380 u24 24) u88 88),Z2665,Z2665⟩,⟨Z3467,Z7014,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3735,Z7305,(R u65 Z221 65)⟩,⟨(R Z1176 u88 88),Z4796,Z7841,(R Z1176 u88 88)⟩,⟨Z2142,(R Z5540 u90 90),Z2142,Z2142⟩,⟨(R u104 Z2888 104),Z6670,(R u104 Z2888 104),(R u104 Z2888 104)⟩⟩,⟨⟨(R u65 Z447 65),(R Z3996 u90 90),(R (R Z7503 u24 24) u88 88),(R u65 Z447 65)⟩,⟨Z1405,(R Z5086 u78 78),Z1405,Z1405⟩,⟨Z2329,Z5860,Z2329,Z2329⟩,⟨Z3096,(R (R (R Z6803 u24 24) u68 68) u88 88),Z3096,Z3096⟩⟩,⟨⟨(R u15 Z731 15),Z4247,Z7587,(R u15 Z731 15)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5227 u90 90),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2530 113),Z6147,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u63 (R u62 Z3267 62) 63),(R (R Z6949 u24 24) u88 88),(R u63 (R u62 Z3267 62) 63),(R u63 (R u62 Z3267 62) 63)⟩⟩,⟨⟨Z966,Z4524,Z7708,Z966⟩,⟨Z1923,Z5365,Z1923,Z1923⟩,⟨(R u100 Z2690 100),Z6426,(R u100 Z2690 100),(R u100 Z2690 100)⟩,⟨Z3542,Z7065,Z3542,Z3542⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3614,Z7097,(R u65 Z29 65)⟩,⟨(R (R (R Z1022 u68 68) u82 82) u88 88),Z4659,(R Z7743 u108 108),(R (R (R Z1022 u68 68) u82 82) u88 88)⟩,⟨(R u104 Z2004 104),(R Z5420 u90 90),(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨Z2753,(R Z6552 u108 108),Z2753,Z2753⟩⟩,⟨⟨(R u38 Z267 38),Z3799,Z7340,(R u38 Z267 38)⟩,⟨(R Z1286 u90 90),Z4832,(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2169,Z5635,Z2169,Z2169⟩,⟨(R u113 Z2956 113),(R Z6721 u68 68),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),Z4044,(R (R (R Z7526 u24 24) u88 88) u108 108),(R u79 (R u76 Z539 76) 79)⟩,⟨Z1471,(R Z5140 u78 78),Z1471,Z1471⟩,⟨(R u38 Z2359 38),(R Z5995 u68 68),(R u38 Z2359 38),(R u38 Z2359 38)⟩,⟨(R u127 Z3163 127),(R Z6838 u68 68),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u79 Z757 79),Z4328,Z7620,(R u79 Z757 79)⟩,⟨Z1659,Z5260,Z1659,Z1659⟩,⟨(R u49 (R u18 Z2551 18) 49),Z6288,(R u49 (R u18 Z2551 18) 49),(R u49 (R u18 Z2551 18) 49)⟩,⟨Z3324,Z6978,Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3649,Z7127,(R u65 Z66 65)⟩,⟨Z1071,(R Z4751 u78 78),Z7768,Z1071⟩,⟨(R u104 (R Z2080 u102 102) 104),Z5481,(R u104 (R Z2080 u102 102) 104),(R u104 (R Z2080 u102 102) 104)⟩,⟨(R (R Z2804 u102 102) u126 126),Z6587,(R (R Z2804 u102 102) u126 126),(R (R Z2804 u102 102) u126 126)⟩⟩,⟨⟨(R u79 Z335 79),Z3858,Z7395,(R u79 Z335 79)⟩,⟨(R u18 Z1306 18),Z4892,(R u18 Z1306 18),(R u18 Z1306 18)⟩,⟨Z2197,Z5735,Z2197,Z2197⟩,⟨(R (R Z3013 u90 90) u126 126),(R Z6745 u68 68),(R (R Z3013 u90 90) u126 126),(R (R Z3013 u90 90) u126 126)⟩⟩,⟨⟨(R (R u76 (R Z617 u68 68) 76) u108 108),(R Z4160 u78 78),(R (R Z7545 u24 24) u88 88),(R (R u76 (R Z617 u68 68) 76) u108 108)⟩,⟨Z1500,(R Z5178 u78 78),Z1500,Z1500⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z6022 u68 68),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u62 Z3202 62),(R (R Z6869 u68 68) u108 108),(R u62 Z3202 62),(R u62 Z3202 62)⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z4400 u90 90),Z7644,(R u113 (R u65 Z857 65) 113)⟩,⟨Z1785,Z5300,Z1785,Z1785⟩,⟨(R u113 Z2621 113),(R (R Z6359 u24 24) u88 88),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3417,Z6998,Z3417,Z3417⟩⟩⟩,⟨⟨⟨Z147,Z3701,(R Z7158 u108 108),Z147⟩,⟨(R (R Z1123 u82 82) u88 88),Z4777,Z7807,(R (R Z1123 u82 82) u88 88)⟩,⟨Z2125,(R Z5521 u90 90),Z2125,Z2125⟩,⟨(R u127 Z2849 127),Z6622,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R (R Z400 u68 68) u88 88),Z3882,(R (R Z7490 u24 24) u88 88),(R (R Z400 u68 68) u88 88)⟩,⟨Z1388,(R Z5071 u78 78),Z1388,Z1388⟩,⟨(R (R Z2264 u12 12) u36 36),Z5833,(R (R Z2264 u12 12) u36 36),(R (R Z2264 u12 12) u36 36)⟩,⟨(R u127 Z3062 127),(R Z6789 u68 68),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z689,Z4206,Z7568,Z689⟩,⟨(R u62 Z1516 62),Z5204,(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨(R Z2503 u108 108),Z6096,(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨(R u127 Z3254 127),Z6917,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z948,Z4472,Z7688,Z948⟩,⟨(R (R u100 (R Z1868 u68 68) 100) u108 108),(R Z5334 u90 90),(R (R u100 (R Z1868 u68 68) 100) u108 108),(R (R u100 (R Z1868 u68 68) 100) u108 108)⟩,⟨(R Z2672 u36 36),(R (R Z6388 u24 24) u88 88),(R Z2672 u36 36),(R Z2672 u36 36)⟩,⟨Z3495,Z7026,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3756,(R (R Z7310 u24 24) u88 88),(R u65 Z232 65)⟩,⟨Z1181,Z4806,(R Z7846 u108 108),Z1181⟩,⟨Z2146,(R Z5566 u90 90),Z2146,Z2146⟩,⟨(R u104 Z2899 104),(R Z6678 u108 108),(R u104 Z2899 104),(R u104 Z2899 104)⟩⟩,⟨⟨Z455,Z4004,(R (R Z7508 u24 24) u88 88),Z455⟩,⟨(R Z1418 u12 12),(R Z5098 u78 78),(R Z1418 u12 12),(R Z1418 u12 12)⟩,⟨Z2339,(R Z5955 u68 68),Z2339,Z2339⟩,⟨Z3108,(R Z6808 u68 68),Z3108,Z3108⟩⟩,⟨⟨(R u15 Z737 15),Z4262,Z7593,(R u15 Z737 15)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5231 u90 90),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2534 113),Z6159,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u63 Z3271 63),(R (R (R Z6954 u24 24) u88 88) u108 108),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u18 Z972 18),Z4538,(R Z7718 u108 108),(R u18 Z972 18)⟩,⟨(R u38 Z1932 38),Z5371,(R u38 Z1932 38),(R u38 Z1932 38)⟩,⟨Z2695,Z6443,Z2695,Z2695⟩,⟨Z3563,Z7069,Z3563,Z3563⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36941 ok36941)
