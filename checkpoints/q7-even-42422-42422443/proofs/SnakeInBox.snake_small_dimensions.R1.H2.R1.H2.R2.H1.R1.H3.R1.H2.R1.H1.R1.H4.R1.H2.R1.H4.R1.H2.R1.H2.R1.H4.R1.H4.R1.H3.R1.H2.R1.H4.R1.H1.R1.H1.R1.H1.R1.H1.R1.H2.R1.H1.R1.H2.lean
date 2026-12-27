import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s21511 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 7600878297068635340824) (lf 57349) (lf 57349)) (node (lf 15369412741) (lf 1080981572004216918) (lf 15369412741) (lf 15369412741)) (node (lf 8929206034056095482002) (lf 6789167508031340363788) (lf 8929206034056095482002) (lf 8929206034056095482002)) (lf 8658067521)) (node (node (lf 900803498022609030) (lf 9297969746852769595420) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 64325255864341) (lf 14966161428) (lf 64325255864341) (lf 64325255864341)) (node (lf 139103322218653) (lf 97863783038996) (lf 139103322218653) (lf 139103322218653)) (lf 3227955)) (node (node (lf 88520417976457) (lf 136353133035560) (lf 88520417976457) (lf 88520417976457)) (node (lf 8389140533) (lf 1004418178912763974) (lf 8389140533) (lf 8389140533)) (node (lf 66528037642281) (lf 891806191956049962) (lf 66528037642281) (lf 66528037642281)) (lf 3260771)) (node (node (lf 10537361555) (lf 1008906378532094006) (lf 10537361555) (lf 10537361555)) (node (lf 58829174300683) (lf 990866690986377224) (lf 58829174300683) (lf 58829174300683)) (node (lf 16712130775) (lf 891820485607211076) (lf 16712130775) (lf 16712130775)) (lf 819734300642836496))) (node (node (node (lf 1204363) (lf 963880281621315608) (lf 1204363) (lf 1204363)) (node (lf 57728185999399) (lf 9150566962934502342742) (lf 57728185999399) (lf 57728185999399)) (node (lf 118211661586583) (lf 7453313345080875483148) (lf 118211661586583) (lf 118211661586583)) (lf 3219847)) (node (node (lf 7453250302387237781643) (lf 981894680399265820) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1515577) (lf 122606687453222) (lf 1515577) (lf 1515577)) (node (lf 53332555800657) (lf 108858899480596) (lf 53332555800657) (lf 53332555800657)) (lf 3522881)) (node (node (lf 14161436819) (lf 1116992771199516716) (lf 14161436819) (lf 14161436819)) (node (lf 1564855) (lf 115455096930384) (lf 1564855) (lf 1564855)) (node (lf 13429788193594314407980) (lf 909824989048946738) (lf 13429788193594314407980) (lf 13429788193594314407980)) (lf 3482023)) (node (node (lf 121506572230797) (lf 13691846720) (lf 121506572230797) (lf 121506572230797)) (node (lf 8634004080183119200394) (lf 801715505831755784) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 140754200477880) (lf 107759925035076) (lf 140754200477880) (lf 140754200477880)) (lf 1080973871396290576))) (node (node (node (lf 2617319431) (lf 9298122867041077215256) (lf 2617319431) (lf 2617319431)) (node (lf 7315234829) (lf 74774039224328) (lf 7315234829) (lf 7315234829)) (node (lf 67626206978131) (lf 891789699281633292) (lf 67626206978131) (lf 67626206978131)) (lf 3260685)) (node (node (lf 702640716170477700) (lf 100059182366760) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 66524279021593) (lf 97863783407666) (lf 66524279021593) (lf 66524279021593)) (node (lf 942187) (lf 7231952430489609371686) (lf 942187) (lf 942187)) (lf 3490127)) (node (node (lf 10268893319) (lf 113263120072748) (lf 10268893319) (lf 10268893319)) (node (lf 1459221259480481796) (lf 122609640243282) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 1974385) (lf 97863783481394) (lf 1974385) (lf 1974385)) (lf 3219847)) (node (node (lf 1319055) (lf 113263389507662) (lf 1319055) (lf 1319055)) (node (lf 43435743043599) (lf 882780301003620360) (lf 43435743043599) (lf 43435743043599)) (lf 2072701) (lf 8043483061248158040088))) (node (node (node (lf 22541666230281) (lf 837755296490553372) (lf 22541666230281) (lf 22541666230281)) (node (lf 32439284441139) (lf 122606686879764) (lf 32439284441139) (lf 32439284441139)) (node (lf 53332555816989) (lf 828753594659684372) (lf 53332555816989) (lf 53332555816989)) (lf 3359007)) (node (node (lf 13892706443) (lf 102258876825640) (lf 13892706443) (lf 13892706443)) (node (lf 1126004372998078634) (lf 107757508788287) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 7047258181) (lf 7231952432688632627242) (lf 7047258181) (lf 7047258181)) (lf 3277145)) (node (node (lf 84626873552489231146975240) (lf 1117010363385823276) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 113812943986823) (lf 630578715964833800) (lf 113812943986823) (lf 113812943986823)) (node (lf 8255332435) (lf 945857082321141816) (lf 8255332435) (lf 8255332435)) (lf 136353133035555)) (node (node (lf 2214797329) (lf 1008926176720978010) (lf 2214797329) (lf 2214797329)) (node (lf 1513271052884099088) (lf 828739301008375820) (lf 1513271052884099088) (lf 1513271052884099088)) (lf 2105583) (lf 810731499300421656)))) (node (node (node (node (lf 548869) (lf 9150422813661565763608) (lf 548869) (lf 548869)) (node (lf 15302295684) (lf 1135026966556016730) (lf 15302295684) (lf 15302295684)) (node (lf 1802450) (lf 765688908372852748) (lf 1802450) (lf 1802450)) (lf 8657969249)) (node (node (lf 2885787659) (lf 918836589034422300) (lf 2885787659) (lf 2885787659)) (node (lf 1499191) (lf 1004396186532397094) (lf 1499191) (lf 1499191)) (node (lf 139103053652125) (lf 101160438923284) (lf 139103053652125) (lf 139103053652125)) (lf 3424567)) (node (node (lf 720655664502898824) (lf 1135043453861691432) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 3557138461) (lf 122608834904134) (lf 3557138461) (lf 3557138461)) (node (lf 1925227) (lf 93465736839210) (lf 1925227) (lf 1925227)) (lf 3211625)) (node (node (lf 14698111123) (lf 9150512902146787754038) (lf 14698111123) (lf 14698111123)) (node (lf 12175328519691862294538) (lf 6789149491433807593480) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 16577781975) (lf 107758045757508) (lf 16577781975) (lf 16577781975)) (lf 109960826814480))) (node (node (node (lf 1409359877) (lf 1135017067461705752) (lf 1409359877) (lf 1409359877)) (node (lf 1400875) (lf 9150593986731289870426) (lf 1400875) (lf 1400875)) (node (lf 1108007568553853078) (lf 828739304498331660) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 3285391)) (node (node (lf 9887580933094851559428) (lf 1135017067730141212) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 31339772715033) (lf 122606955724842) (lf 31339772715033) (lf 31339772715033)) (node (lf 106390194929471084095471648) (lf 7785283604) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (lf 3227973)) (node (node (lf 10182836931263069331474) (lf 112162668757036) (lf 10182836931263069331474) (lf 10182836931263069331474)) (node (lf 581699) (lf 120952655151184) (lf 581699) (lf 581699)) (node (lf 7584211051) (lf 97863514849330) (lf 7584211051) (lf 7584211051)) (lf 3195253)) (node (node (lf 120957017759898) (lf 136352864600128) (lf 120957017759898) (lf 120957017759898)) (node (lf 112713566560397) (lf 801715508247674888) (lf 112713566560397) (lf 112713566560397)) (node (lf 17181909176) (lf 6980042832) (lf 17181909176) (lf 17181909176)) (lf 1080976070419546128))) (node (node (node (lf 9597689991) (lf 8855446045267516456984) (lf 9597689991) (lf 9597689991)) (node (lf 11745452199) (lf 1004393985764278284) (lf 11745452199) (lf 11745452199)) (node (lf 104576584825608357357961242) (lf 909804098328018956) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 3457297)) (node (node (lf 918820095555379332) (lf 13690568744) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 136901614280857) (lf 1004411580903374904) (lf 136901614280857) (lf 136901614280857)) (node (lf 1892581) (lf 7453367402570055188518) (lf 1892581) (lf 1892581)) (lf 3244369)) (node (node (lf 14429642899) (lf 136352864600108) (lf 14429642899) (lf 14429642899)) (node (lf 15369576645) (lf 14966128728) (lf 15369576645) (lf 15369576645)) (node (lf 70926084186217) (lf 882806687940509752) (lf 70926084186217) (lf 70926084186217)) (lf 3506559)) (node (node (lf 1269903) (lf 131955087179888) (lf 1269903) (lf 1269903)) (node (lf 131405532717255) (lf 74774575972360) (lf 131405532717255) (lf 131405532717255)) (lf 8389501021) (lf 83565836828696))) (node (node (node (lf 9740061028098951421958) (lf 927827290380140572) (lf 9740061028098951421958) (lf 9740061028098951421958)) (node (lf 102816619602099) (lf 122607894986772) (lf 102816619602099) (lf 102816619602099)) (node (lf 1567305453124927516) (lf 828755793682972692) (lf 1567305453124927516) (lf 1567305453124927516)) (lf 3162407)) (node (node (lf 1187857) (lf 13690732584) (lf 1187857) (lf 1187857)) (node (lf 4362559541) (lf 1004418178778546244) (lf 4362559541) (lf 4362559541)) (node (lf 1876165) (lf 828755795830571050) (lf 1876165) (lf 1876165)) (lf 3244381)) (node (node (lf 84628054252200188107194376) (lf 1135030259721961516) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 8486466157489772093634) (lf 630578719991365640) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 16309182643) (lf 101162318168120) (lf 16309182643) (lf 16309182643)) (lf 6715299469142098378768)) (node (node (lf 6509830161) (lf 1117015866312949856) (lf 6509830161) (lf 6509830161)) (node (lf 50033618214931) (lf 76971182817292) (lf 50033618214931) (lf 50033618214931)) (lf 2056431) (lf 112160386940952)))) (node (node (node (node (lf 548875) (lf 963853888912883736) (lf 548875) (lf 548875)) (node (lf 88859811084653856798556166) (lf 1117024662674407536) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 48934106587207) (lf 7305712370893166362636) (lf 48934106587207) (lf 48934106587207)) (lf 17249050865)) (node (node (lf 10403029131) (lf 109961632284700) (lf 10403029131) (lf 10403029131)) (node (lf 101717107859607) (lf 1004411579695415334) (lf 101717107859607) (lf 101717107859607)) (node (lf 778331) (lf 101162317971476) (lf 778331) (lf 778331)) (lf 3178813)) (node (node (lf 3422724115) (lf 1135002771930857516) (lf 3422724115) (lf 3422724115)) (node (lf 11658900736126495391772) (lf 122608835002438) (lf 11658900736126495391772) (lf 11658900736126495391772)) (node (lf 16040943787) (lf 828760195756130354) (lf 16040943787) (lf 16040943787)) (lf 3195245)) (node (node (lf 8043618171440365453450) (lf 1008908577555349562) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 113813212455051) (lf 6567806576947399835656) (lf 113813212455051) (lf 113813212455051)) (node (lf 66528306077785) (lf 945863681135755332) (lf 66528306077785) (lf 66528306077785)) (lf 819734301314039824))) (node (node (node (lf 4630683653) (lf 1080976070956417048) (lf 4630683653) (lf 4630683653)) (node (lf 102266259726474) (lf 122604673466376) (lf 102266259726474) (lf 102266259726474)) (node (lf 66526963769369) (lf 882782498147827724) (lf 66526963769369) (lf 66526963769369)) (lf 3383707)) (node (node (lf 9887652997286160605188) (lf 1008918477186793500) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 35737953542169) (lf 122606955954218) (lf 35737953542169) (lf 35737953542169)) (node (lf 1153045214564941984) (lf 7785480212) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 3162439)) (node (node (lf 1677910035) (lf 13422297132) (lf 1677910035) (lf 1677910035)) (node (lf 1630403) (lf 7248535632) (lf 1630403) (lf 1630403)) (node (lf 7449731119) (lf 945853785262669874) (lf 7449731119) (lf 7449731119)) (lf 3252619)) (node (node (lf 270359) (lf 131955086458944) (lf 270359) (lf 270359)) (node (lf 990904631520952460) (lf 828737104132898824) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 8255266907) (lf 7785513040) (lf 8255266907) (lf 8255266907)) (lf 8265105194513416765456))) (node (node (node (lf 11208351879) (lf 9298275989428408090648) (lf 11208351879) (lf 11208351879)) (node (lf 131403384971407) (lf 1004411577950584844) (lf 131403384971407) (lf 131403384971407)) (node (lf 121510733373595) (lf 76973062357004) (lf 121510733373595) (lf 121510733373595)) (lf 3227925)) (node (node (lf 5301723147) (lf 136347495268392) (lf 5301723147) (lf 5301723147)) (node (lf 136351858458776) (lf 101161445818424) (lf 136351858458776) (lf 136351858458776)) (node (lf 1925351) (lf 891803992932794406) (lf 1925351) (lf 1925351)) (lf 3195219)) (node (node (lf 7896026202252887867526) (lf 123158993305644) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 1630279) (lf 14966227032) (lf 1630279) (lf 1630279)) (node (lf 13577380161132323209296) (lf 891813886658396216) (lf 13577380161132323209296) (lf 13577380161132323209296)) (lf 1116999920173121560)) (node (node (lf 1826967) (lf 981897981886939214) (lf 1826967) (lf 1826967)) (node (lf 1071978770998050958) (lf 74774039166984) (lf 1071978770998050958) (lf 1071978770998050958)) (lf 16980590812) (lf 83567179005976))) (node (node (node (lf 110511187370119) (lf 1080949679992438812) (lf 110511187370119) (lf 110511187370119)) (node (lf 1089973376620331187) (lf 6375997460) (lf 1089973376620331187) (lf 1089973376620331187)) (node (lf 123709890977997) (lf 93464394285076) (lf 123709890977997) (lf 123709890977997)) (lf 3457321)) (node (node (lf 44531361882121) (lf 138546787123240) (lf 44531361882121) (lf 44531361882121)) (node (lf 3959857197) (lf 1004423676336767044) (lf 3959857197) (lf 3959857197)) (node (lf 7047274535) (lf 828755797709619242) (lf 7047274535) (lf 7047274535)) (lf 3375457)) (node (node (lf 87971199107208) (lf 109963242897460) (lf 87971199107208) (lf 87971199107208)) (node (lf 8486466157489704943750) (lf 630578722407284744) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 112434676557187077582389300) (lf 990893079266000952) (lf 112434676557187077582389300) (lf 112434676557187077582389300)) (lf 8855121781696298680336)) (node (node (lf 15100813469) (lf 1135043458961997944) (lf 15100813469) (lf 15100813469)) (node (lf 12470404365078690807826) (lf 76973598736396) (lf 12470404365078690807826) (lf 12470404365078690807826)) (lf 2023615) (lf 1116976278525018136)))) (node (node (node (node (lf 1204357) (lf 1116976278525181976) (lf 1204357) (lf 1204357)) (node (lf 126456052433063) (lf 8855401038958056620110) (lf 126456052433063) (lf 126456052433063)) (node (lf 103366625961301253300994070) (lf 801717705391882252) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (lf 17248952545)) (node (node (lf 13624270987) (lf 1134992876326354972) (lf 13624270987) (lf 13624270987)) (node (lf 9076653869361651925158) (lf 122606687289382) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1827035) (lf 990899676335603732) (lf 1827035) (lf 1827035)) (lf 3375425)) (node (node (lf 12013723795) (lf 1008905279020367916) (lf 12013723795) (lf 12013723795)) (node (lf 516155) (lf 122609103339594) (lf 516155) (lf 516155)) (node (lf 68727060930605) (lf 882803390479368242) (lf 68727060930605) (lf 68727060930605)) (lf 3342701)) (node (node (lf 1946329101) (lf 1135017069743407162) (lf 1946329101) (lf 1946329101)) (node (lf 120410416439435) (lf 8117333079141820743688) (lf 120410416439435) (lf 120410416439435)) (node (lf 66527500640313) (lf 990899677409542212) (lf 66527500640313) (lf 66527500640313)) (lf 1116971880478670864))) (node (node (node (lf 1155205) (lf 9150512885654113337368) (lf 1155205) (lf 1155205)) (node (lf 1053944579064422538) (lf 74773166686216) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 12691900407449987498008) (lf 882782500026875916) (lf 12691900407449987498008) (lf 12691900407449987498008)) (lf 3326217)) (node (node (lf 86321394720901) (lf 8043744272225569259548) (lf 86321394720901) (lf 86321394720901)) (node (lf 66524279119897) (lf 122607492530226) (lf 66524279119897) (lf 66524279119897)) (node (lf 876645) (lf 765703203366191142) (lf 876645) (lf 876645)) (lf 3162443)) (node (node (lf 3691175955) (lf 123151745286188) (lf 3691175955) (lf 3691175955)) (node (lf 178127595151426) (lf 115455096979538) (lf 178127595151426) (lf 178127595151426)) (node (lf 16175194287) (lf 97864320221234) (lf 16175194287) (lf 16175194287)) (lf 3473785)) (node (node (lf 188431) (lf 981902372551442496) (lf 188431) (lf 188431)) (node (lf 1695823) (lf 882780299124572168) (lf 1695823) (lf 1695823)) (node (lf 16980598971) (lf 7785513064) (lf 16980598971) (lf 16980598971)) (lf 702645107706527768))) (node (node (node (lf 13356032135) (lf 1116978477548240924) (lf 13356032135) (lf 13356032135)) (node (lf 1966254) (lf 1004423672578670604) (lf 1966254) (lf 1966254)) (node (lf 9224371956933029609626) (lf 76973599293452) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3375385)) (node (node (lf 9731956871) (lf 100059853537320) (lf 9731956871) (lf 9731956871)) (node (lf 3959775259) (lf 122607895478328) (lf 3959775259) (lf 3959775259)) (node (lf 1089999768121016514) (lf 91267250618406) (lf 1089999768121016514) (lf 1089999768121016514)) (lf 3490135)) (node (node (lf 31337759285257) (lf 1008919572671741996) (lf 31337759285257) (lf 31337759285257)) (node (lf 12027736546106338197510) (lf 122610311397468) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 8255348851) (lf 909828285167910968) (lf 8255348851) (lf 8255348851)) (lf 4496654376)) (node (node (lf 2214830105) (lf 981902379933450326) (lf 2214830105) (lf 2214830105)) (node (lf 62127843434513) (lf 74774576201736) (lf 62127843434513) (lf 62127843434513)) (lf 974959) (lf 1080947480969150488))) (node (node (node (lf 110511187435657) (lf 6862999529118679597084) (lf 110511187435657) (lf 110511187435657)) (node (lf 1482805) (lf 122610311200788) (lf 1482805) (lf 1482805)) (node (lf 15101305037) (lf 93466273333268) (lf 15101305037) (lf 15101305037)) (lf 3359023)) (node (node (lf 10035389081661512728584) (lf 136352864600104) (lf 10035389081661512728584) (lf 10035389081661512728584)) (node (lf 8389091373) (lf 122608700719172) (lf 8389091373) (lf 8389091373)) (node (lf 16577781959) (lf 8117450191423830261802) (lf 16577781959) (lf 16577781959)) (lf 3514795)) (node (node (lf 101165808427144) (lf 1117002670831239220) (lf 101165808427144) (lf 101165808427144)) (node (lf 110514207752328) (lf 828737101985120264) (lf 110514207752328) (lf 110514207752328)) (node (lf 13724936103172250566708) (lf 101162318364728) (lf 13724936103172250566708) (lf 13724936103172250566708)) (lf 900805697044971536)) (node (node (lf 1008894837687255184) (lf 1080977173957705806) (lf 1008894837687255184) (lf 1008894837687255184)) (node (lf 16309215443) (lf 7453232280287582666764) (lf 16309215443) (lf 16309215443)) (lf 2105473) (lf 900818891721572376))))) (node (node (node (node (node (lf 90117) (lf 8264961083723387158552) (lf 90117) (lf 90117)) (node (lf 1474692) (lf 1117010369023246422) (lf 1474692) (lf 1474692)) (node (lf 14832787653) (lf 7231889365801174908940) (lf 14832787653) (lf 14832787653)) (lf 8658034801)) (node (node (lf 900803498022609028) (lf 918834390011133980) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 7852171285) (lf 12818743316) (lf 7852171285) (lf 7852171285)) (node (lf 16980353229) (lf 97864319909908) (lf 16980353229) (lf 16980353229)) (lf 3277107)) (node (node (lf 9731940489) (lf 138552156323880) (lf 9731940489) (lf 9731940489)) (node (lf 4362444829) (lf 122608834773062) (lf 4362444829) (lf 4362444829)) (node (lf 13282196226605860044900) (lf 93465736773674) (lf 13282196226605860044900) (lf 13282196226605860044900)) (lf 3309923)) (node (node (lf 10537361547) (lf 1116992771199598646) (lf 10537361547) (lf 10537361547)) (node (lf 12175328519692063694914) (lf 74773770174472) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 16712130743) (lf 909834882237677636) (lf 16712130743) (lf 16712130743)) (lf 79169132494864))) (node (node (node (lf 873778601320824964) (lf 1008916277895102488) (lf 873778601320824964) (lf 873778601320824964)) (node (lf 57727112241161) (lf 9298140915524447191126) (lf 57727112241161) (lf 57727112241161)) (node (lf 1108007568553951430) (lf 828739302619283468) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 3227907)) (node (node (lf 1155085) (lf 1008916278163537948) (lf 1155085) (lf 1155085)) (node (lf 35737953558569) (lf 122606687518758) (lf 35737953558569) (lf 35737953558569)) (node (lf 70925010313305) (lf 111057654333460) (lf 70925010313305) (lf 70925010313305)) (lf 3547567)) (node (node (lf 945853788618670227) (lf 1135007169977434156) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 1564847) (lf 122609640030288) (lf 1564847) (lf 1564847)) (node (lf 13429788191944845590572) (lf 945853783786258482) (lf 13429788191944845590572) (lf 13429788191944845590572)) (lf 3506545)) (node (node (lf 121506840682637) (lf 113263120072768) (lf 121506840682637) (lf 121506840682637)) (node (lf 8634058123378647646346) (lf 7748434226463977652232) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 140754200477880) (lf 108858899759174) (lf 140754200477880) (lf 140754200477880)) (lf 1117002668415320080))) (node (node (node (lf 4764803079) (lf 8265123213309972791320) (lf 4764803079) (lf 4764803079)) (node (lf 1433647) (lf 74774576095240) (lf 1433647) (lf 1433647)) (node (lf 67626206978123) (lf 891789699818504204) (lf 67626206978123) (lf 67626206978123)) (lf 3293453)) (node (node (lf 918813498284261508) (lf 102258474057768) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 101717107974297) (lf 122607492759602) (lf 101717107974297) (lf 101717107974297)) (node (lf 876611) (lf 828753596270444582) (lf 876611) (lf 876611)) (lf 3539279)) (node (node (lf 12282175639) (lf 117661166649388) (lf 12282175639) (lf 12282175639)) (node (lf 13758963909) (lf 122609640308818) (lf 13758963909) (lf 13758963909)) (node (lf 62129856946281) (lf 97864320352306) (lf 62129856946281) (lf 62129856946281)) (lf 3359103)) (node (node (lf 1564833) (lf 117661436018774) (lf 1564833) (lf 1564833)) (node (lf 100948774286038799349235726) (lf 882780301540491272) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (lf 68727329366109) (lf 8264843990133075312664))) (node (node (node (lf 9739988966106397196292) (lf 85766202294300) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 30240126951443) (lf 105014769303572) (lf 30240126951443) (lf 30240126951443)) (node (lf 68725718605853) (lf 882796790993436692) (lf 68725718605853) (lf 68725718605853)) (lf 3440927)) (node (node (lf 11745222791) (lf 112162668757032) (lf 11745222791) (lf 11745222791)) (node (lf 1126004372998078618) (lf 107758515519556) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 7852630117) (lf 7305739408983605051434) (lf 7852630117) (lf 7852630117)) (lf 3342681)) (node (node (lf 84628054252200188107210772) (lf 1135024762163740716) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 127008023060679) (lf 6567671468958578475016) (lf 127008023060679) (lf 127008023060679)) (node (lf 7718199347) (lf 101160975990840) (lf 7718199347) (lf 7718199347)) (lf 1008919579315667022)) (node (node (lf 4362346521) (lf 1117012567778066522) (lf 4362346521) (lf 4362346521)) (node (lf 1513271053890756624) (lf 882782497342128140) (lf 1513271053890756624) (lf 1513271053890756624)) (lf 2105567) (lf 819738698689380376)))) (node (node (node (node (lf 90119) (lf 109961363849240) (lf 90119) (lf 90119)) (node (lf 15302295684) (lf 1080987069562355808) (lf 15302295684) (lf 15302295684)) (node (lf 1720516) (lf 765688909446594572) (lf 1720516) (lf 1720516)) (lf 8657969217)) (node (node (lf 5033271307) (lf 8264979100320919928860) (lf 5033271307) (lf 5033271307)) (node (lf 93696104730989123407855638) (lf 1004400584578973734) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 9298167940976811278492) (lf 101160975794196) (lf 9298167940976811278492) (lf 9298167940976811278492)) (lf 3473719)) (node (node (lf 1204243) (lf 95661806960684) (lf 1204243) (lf 1204243)) (node (lf 8389042221) (lf 108858899685446) (lf 8389042221) (lf 8389042221)) (node (lf 7315742795) (lf 93466273710122) (lf 7315742795) (lf 7315742795)) (lf 3260777)) (node (node (lf 12550627467) (lf 9150593966940080570422) (lf 12550627467) (lf 12550627467)) (node (lf 99740291233317385788735498) (lf 7231871349203642138632) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16577650871) (lf 107759119499332) (lf 16577650871) (lf 16577650871)) (lf 112159850070032))) (node (node (node (lf 4630585349) (lf 927853683625541656) (lf 4630585349) (lf 4630585349)) (node (lf 90068884478223274941366282) (lf 9298239996915272777818) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 66526963769431) (lf 828739305035202572) (lf 66526963769431) (lf 66526963769431)) (lf 3293443)) (node (node (lf 9887652990688889487364) (lf 927853683893977116) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 66524279136297) (lf 1004423674591936554) (lf 66524279136297) (lf 66524279136297)) (node (lf 106390194929471083827036192) (lf 6980042772) (lf 106390194929471083827036192) (lf 106390194929471083827036192)) (lf 3260741)) (node (node (lf 10182836929063844724740) (lf 1008908577555300396) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 614467) (lf 122610311200848) (lf 614467) (lf 614467)) (node (lf 7584211047) (lf 97863783284786) (lf 7584211047) (lf 7584211047)) (lf 3228021)) (node (node (lf 990879889489084556) (lf 138551887888448) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 121509793849485) (lf 7305739390291907379208) (lf 121509793849485) (lf 121509793849485)) (node (lf 8389615707) (lf 7785349200) (lf 8389615707) (lf 8389615707)) (lf 1117004867438575632))) (node (node (node (lf 10134560903) (lf 9150593950447406153752) (lf 10134560903) (lf 10134560903)) (node (lf 11745452175) (lf 860288693293219852) (lf 11745452175) (lf 11745452175)) (node (lf 121510733439179) (lf 76971720179724) (lf 121510733439179) (lf 121510733439179)) (lf 3490065)) (node (node (lf 1171471) (lf 113254932512808) (lf 1171471) (lf 1171471)) (node (lf 101717040857240) (lf 122607895183416) (lf 101717040857240) (lf 101717040857240)) (node (lf 1925349) (lf 882796791798988838) (lf 1925349) (lf 1925349)) (lf 3260753)) (node (node (lf 12282159239) (lf 138551887888428) (lf 12282159239) (lf 12282159239)) (node (lf 13490495621) (lf 7248535640) (lf 13490495621) (lf 13490495621)) (node (lf 62129722695761) (lf 882806689014251576) (lf 62129722695761) (lf 62129722695761)) (lf 3539327)) (node (node (lf 1564827) (lf 136353133691000) (lf 1564827) (lf 1564827)) (node (lf 113813078204559) (lf 945830695786921992) (lf 113813078204559) (lf 113813078204559)) (lf 140754468946140) (lf 810731499300388888))) (node (node (node (lf 9740061028098951421956) (lf 963856087935975452) (lf 9740061028098951421956) (lf 9740061028098951421956)) (node (lf 100617462112403) (lf 122608700391444) (lf 100617462112403) (lf 100617462112403)) (node (lf 1567320846287716380) (lf 882798990016725012) (lf 1567320846287716380) (lf 1567320846287716380)) (lf 3211559)) (node (node (lf 9346855575561) (lf 123151745286184) (lf 9346855575561) (lf 9346855575561)) (node (lf 4362559533) (lf 107758515585092) (lf 4362559533) (lf 4362559533)) (node (lf 1892455) (lf 8117396148228301717546) (lf 1892455) (lf 1892455)) (lf 3277149)) (node (node (lf 101715094462601) (lf 1135043453861691436) (lf 101715094462601) (lf 101715094462601)) (node (lf 7896134315035445444742) (lf 630578720528236552) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 68727597867123) (lf 101162855039032) (lf 68727597867123) (lf 68727597867123)) (lf 684626312492679184)) (node (node (lf 6510092321) (lf 1135030264822464608) (lf 6510092321) (lf 6510092321)) (node (lf 63227757748243) (lf 76971719688204) (lf 63227757748243) (lf 63227757748243)) (lf 2056415) (lf 927825091356885016)))) (node (node (node (node (lf 77978150488493595035746308) (lf 981868287690801176) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 88859811120682653817520134) (lf 1135039061183922288) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 65426915254343) (lf 7453286323483111211020) (lf 65426915254343) (lf 65426915254343)) (lf 17249050849)) (node (node (lf 11476770955) (lf 112160655540252) (lf 11476770955) (lf 11476770955)) (node (lf 100617327796375) (lf 1004413778718703654) (lf 100617327796375) (lf 100617327796375)) (node (lf 778327) (lf 101162854842388) (lf 778327) (lf 778327)) (lf 3244349)) (node (node (lf 5570207763) (lf 837768490630152236) (lf 5570207763) (lf 5570207763)) (node (lf 11658900732827557789724) (lf 111057050402890) (lf 11658900732827557789724) (lf 11658900732827557789724)) (node (lf 16846250155) (lf 882803388868755506) (lf 16846250155) (lf 16846250155)) (lf 3244397)) (node (node (lf 1286173) (lf 1116994970222854202) (lf 1286173) (lf 1286173)) (node (lf 120410282221707) (lf 6789167505832317108232) (lf 120410282221707) (lf 120410282221707)) (node (lf 66528306077753) (lf 107759119564868) (lf 66528306077753) (lf 66528306077753)) (lf 9150404794865009737744))) (node (node (node (lf 9463472261) (lf 1117004867975446552) (lf 9463472261) (lf 9463472261)) (node (lf 128655344124075) (lf 1004393985495842824) (lf 128655344124075) (lf 128655344124075)) (node (lf 1549304248956297302) (lf 7748515293456293724172) (lf 1549304248956297302) (lf 1549304248956297302)) (lf 3178761)) (node (node (lf 86321394720907) (lf 1080976071224852508) (lf 86321394720907) (lf 86321394720907)) (node (lf 66524816023605) (lf 1004410480989077554) (lf 66524816023605) (lf 66524816023605)) (node (lf 1153045214564941984) (lf 7785512980) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 3211591)) (node (node (lf 1677910023) (lf 13690732588) (lf 1677910023) (lf 1677910023)) (node (lf 1663171) (lf 14966161488) (lf 1663171) (lf 1663171)) (node (lf 16175194347) (lf 945853785531105330) (lf 16175194347) (lf 16175194347)) (lf 3375481)) (node (node (lf 270351) (lf 136353133035584) (lf 270351) (lf 270351)) (node (lf 112713499443340) (lf 828737105475076104) (lf 112713499443340) (lf 112713499443340)) (node (lf 8255135803) (lf 120954064437336) (lf 8255135803) (lf 8255135803)) (lf 8855401004873196158992))) (node (node (node (lf 13355835527) (lf 85764860084252) (lf 13355835527) (lf 13355835527)) (node (lf 8781505959233624260750) (lf 76972189941772) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 120410684874907) (lf 76973599227916) (lf 120410684874907) (lf 120410684874907)) (lf 3277077)) (node (node (lf 5301723143) (lf 138546786959400) (lf 5301723143) (lf 5301723143)) (node (lf 1531963) (lf 122607895248952) (lf 1531963) (lf 1531963)) (node (lf 1990887) (lf 91266713518118) (lf 1990887) (lf 1990887)) (lf 3277139)) (node (node (lf 1253401) (lf 131955086458924) (lf 1253401) (lf 1253401)) (node (lf 56630687948871) (lf 122610311299164) (lf 56630687948871) (lf 56630687948871)) (node (lf 17181843694) (lf 891813887195267128) (lf 17181843694) (lf 17181843694)) (lf 85764591607836)) (node (node (lf 1564815) (lf 1008919579651211342) (lf 1564815) (lf 1564815)) (node (lf 1071978770998018190) (lf 990866692060708872) (lf 1071978770998018190) (lf 1071978770998018190)) (lf 17181941980) (lf 109961363652632))) (node (node (node (lf 84122371432581) (lf 1116978477548273692) (lf 84122371432581) (lf 84122371432581)) (node (lf 1089971177462849682) (lf 14965932052) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 14832853197) (lf 990885382684229652) (lf 14832853197) (lf 14832853197)) (lf 3162411)) (node (node (lf 10035172900632860393480) (lf 13691846696) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 3959857181) (lf 107759119622212) (lf 3959857181) (lf 3959857181)) (node (lf 6912794663) (lf 7453367404769078444074) (lf 6912794663) (lf 6912794663)) (lf 3440993)) (node (node (lf 101165808427158) (lf 112162266153012) (lf 101165808427158) (lf 101165808427158)) (node (lf 110514274869385) (lf 747672307484491784) (lf 110514274869385) (lf 110514274869385)) (node (lf 13724936103172250681396) (lf 101162049798200) (lf 13724936103172250681396) (lf 13724936103172250681396)) (lf 9150269686876188377104)) (node (node (lf 10805780625) (lf 963883583645859918) (lf 10805780625) (lf 10805780625)) (node (lf 12470512451469747699730) (lf 6789149493632830849036) (lf 12470512451469747699730) (lf 12470512451469747699730)) (lf 1958111) (lf 1134990677302935576)))) (node (node (node (node (lf 1597573) (lf 1134990677303099416) (lf 1597573) (lf 1597573)) (node (lf 126455515504774) (lf 9150548944137946316878) (lf 126455515504774) (lf 126455515504774)) (node (lf 103367511432038939215151126) (lf 801717707270930444) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3162371)) (node (node (lf 11476885643) (lf 112163609083932) (lf 11476885643) (lf 11476885643)) (node (lf 9076653869361651925142) (lf 1004423674323501094) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1827031) (lf 107759119400980) (lf 1827031) (lf 1827031)) (lf 3440961)) (node (node (lf 14161207443) (lf 1135006070465789996) (lf 14161207443) (lf 14161207443)) (node (lf 516151) (lf 111057922941002) (lf 516151) (lf 516151)) (node (lf 13429788193594314408036) (lf 882803390747803698) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3285391)) (node (node (lf 51129237020685) (lf 1080976073238118458) (lf 51129237020685) (lf 51129237020685)) (node (lf 129207314768011) (lf 765686710691774472) (lf 129207314768011) (lf 129207314768011)) (node (lf 113643749955258445950812216) (lf 990899677946413124) (lf 113643749955258445950812216) (lf 113643749955258445950812216)) (lf 112163608985616))) (node (node (node (lf 13221601413) (lf 8265105198911463276568) (lf 13221601413) (lf 13221601413)) (node (lf 3020251149) (lf 1004423672310235144) (lf 3020251149) (lf 3020251149)) (node (lf 1549304248956297240) (lf 882782500563746828) (lf 1549304248956297240) (lf 1549304248956297240)) (lf 3178765)) (node (node (lf 112709673787525) (lf 9298239962830412316700) (lf 112709673787525) (lf 112709673787525)) (node (lf 35737953443865) (lf 1004423675128807474) (lf 35737953443865) (lf 35737953443865)) (node (lf 942181) (lf 7231925408891845099558) (lf 942181) (lf 942181)) (lf 3195211)) (node (node (lf 5838659603) (lf 136347495432236) (lf 5838659603) (lf 5838659603)) (node (lf 178125514752004) (lf 1004423677276291154) (lf 178125514752004) (lf 178125514752004)) (node (lf 16040943823) (lf 990889781536456754) (lf 16040943823) (lf 16040943823)) (lf 3506553)) (node (node (lf 86441664369572614215221262) (lf 1117015860944044096) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 44535523139655) (lf 7748515291257270468616) (lf 44535523139655) (lf 44535523139655)) (lf 16846315739) (lf 702645109048705048))) (node (node (node (lf 1122313) (lf 783712100156801052) (lf 1122313) (lf 1122313)) (node (lf 16107552912) (lf 122604942589964) (lf 16107552912) (lf 16107552912)) (node (lf 9224371956382669815962) (lf 76973599424524) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3424537)) (node (node (lf 11745239183) (lf 109963377033256) (lf 11745239183) (lf 11745239183)) (node (lf 94905178124557991190806554) (lf 891820484734795844) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 1876069) (lf 7231925411090868355114) (lf 1876069) (lf 1876069)) (lf 3178841)) (node (node (lf 48929945329673) (lf 1117005965339246636) (lf 48929945329673) (lf 48929945329673)) (node (lf 12027736550504384708614) (lf 14966161512) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 7852679251) (lf 909828285704781880) (lf 7852679251) (lf 7852679251)) (lf 13690535971)) (node (node (lf 2214830097) (lf 1008923977697722454) (lf 2214830097) (lf 2214830097)) (node (lf 62128917192721) (lf 747674506507747340) (lf 62128917192721) (lf 62128917192721)) (lf 115457138689183988937637950) (lf 1116976278524985368))) (node (node (node (lf 684626317392527492) (lf 810733699129049116) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 3557187605) (lf 6980100116) (lf 3557187605) (lf 3557187605)) (node (lf 16980386013) (lf 882803388063301652) (lf 16980386013) (lf 16980386013)) (lf 3457327)) (node (node (lf 10035389081661512712200) (lf 138551887888424) (lf 10035389081661512712200) (lf 10035389081661512712200)) (node (lf 8389091357) (lf 107759924928580) (lf 8389091357) (lf 8389091357)) (node (lf 15503777959) (lf 882798992432857130) (lf 15503777959) (lf 15503777959)) (lf 3539297)) (node (node (lf 1269787) (lf 109963377115190) (lf 1269787) (lf 1269787)) (node (lf 13490503816) (lf 882780298318872584) (lf 13490503816) (lf 13490503816)) (node (lf 8121147479) (lf 101162855235640) (lf 8121147479) (lf 8121147479)) (lf 918820095554453520)) (node (node (lf 319523) (lf 1117005970976735310) (lf 319523) (lf 319523)) (node (lf 14430134419) (lf 747674509326467084) (lf 14430134419) (lf 14430134419)) (lf 8658067577) (lf 8264952076524132401176))))) (node (node (node (node (node (lf 155653) (lf 9150404799263056248856) (lf 155653) (lf 155653)) (node (lf 1867956) (lf 1008926176989413466) (lf 1867956) (lf 1867956)) (node (lf 14765670596) (lf 7305676342096147333132) (lf 14765670596) (lf 14765670596)) (lf 8658034785)) (node (node (lf 1138699) (lf 837755296893321244) (lf 1138699) (lf 1138699)) (node (lf 12416622771) (lf 7785406484) (lf 12416622771) (lf 12416622771)) (node (lf 14832738461) (lf 882806686598234132) (lf 14832738461) (lf 14832738461)) (lf 3309875)) (node (node (lf 10805715085) (lf 1117015860944044072) (lf 10805715085) (lf 10805715085)) (node (lf 8389140525) (lf 1004423676470984774) (lf 8389140525) (lf 8389140525)) (node (lf 13282160193960349040680) (lf 93466273644586) (lf 13282160193960349040680) (lf 13282160193960349040680)) (lf 3342691)) (node (node (lf 12550643867) (lf 1117002670965456950) (lf 12550643867) (lf 12550643867)) (node (lf 12175256455500754599946) (lf 74774038609928) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 16577880279) (lf 909834884116725828) (lf 16577880279) (lf 16577880279)) (lf 112159850037264))) (node (node (node (lf 1089541) (lf 1080973871933161496) (lf 1089541) (lf 1089541)) (node (lf 57728185999369) (lf 8855446079352376918102) (lf 57728185999369) (lf 57728185999369)) (node (lf 999917328870719638) (lf 828739303156154380) (lf 999917328870719638) (lf 999917328870719638)) (lf 3252619)) (node (node (lf 15944059559947) (lf 1080973872201596956) (lf 15944059559947) (lf 15944059559947)) (node (lf 35737953558553) (lf 860288695306485802) (lf 35737953558553) (lf 35737953558553)) (node (lf 53332555800609) (lf 120952453726228) (lf 53332555800609) (lf 53332555800609)) (lf 3178821)) (node (node (lf 83417800140907063963435012) (lf 102258876825644) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 11806492703664705568800) (lf 6376063056) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 13429788193594314358828) (lf 97862441107506) (lf 13429788193594314358828) (lf 13429788193594314358828)) (lf 3539313)) (node (node (lf 87971467575436) (lf 123158724870208) (lf 87971467575436) (lf 87971467575436)) (node (lf 8634058124478159274122) (lf 801715507442368520) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16712122552) (lf 108859436662854) (lf 16712122552) (lf 16712122552)) (lf 963882480107700240))) (node (node (node (lf 4764917767) (lf 9150566928849641881624) (lf 4764917767) (lf 4764917767)) (node (lf 11142328850567594852366) (lf 122604674252808) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 51133398212635) (lf 909804095912099852) (lf 51133398212635) (lf 51133398212635)) (lf 3326221)) (node (node (lf 918820095555379338) (lf 4295327784) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 136901614297269) (lf 105015306780722) (lf 136901614297269) (lf 136901614297269)) (node (lf 942115) (lf 828753596807315494) (lf 942115) (lf 942115)) (lf 3178833)) (node (node (lf 14429659287) (lf 123158724870188) (lf 14429659287) (lf 14429659287)) (node (lf 125907840344261) (lf 120952655151192) (lf 125907840344261) (lf 125907840344261)) (node (lf 62129856946257) (lf 97864320385074) (lf 62129856946257) (lf 62129856946257)) (lf 3383707)) (node (node (lf 1826977) (lf 119860459274330) (lf 1826977) (lf 1826977)) (node (lf 100949364644900102929465358) (lf 909801899304763400) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 8389566573) (lf 9150287705672744402968))) (node (node (node (lf 9740061023700435124228) (lf 109961632120860) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 92487031301390908245950482) (lf 122606955347988) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 68725987057693) (lf 91267250044948) (lf 68725987057693) (lf 68725987057693)) (lf 3490079)) (node (node (lf 13892706439) (lf 1116994970222805032) (lf 13892706439) (lf 13892706439)) (node (lf 1126004372998013082) (lf 122608700489796) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 7315693637) (lf 7453313361573549899818) (lf 7315693637) (lf 7315693637)) (lf 3359067)) (node (node (lf 84628054252196339615170568) (lf 1135026961187029036) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 118210990497927) (lf 6789032397843495747592) (lf 118210990497927) (lf 118210990497927)) (node (lf 16577880243) (lf 990893079265935416) (lf 16577880243) (lf 16577880243)) (lf 1080977167783411747)) (node (node (lf 6509830169) (lf 1135026966287581274) (lf 6509830169) (lf 6509830169)) (node (lf 1728595) (lf 891789696731086860) (lf 1728595) (lf 1728595)) (lf 2105535) (lf 83567179038744)))) (node (node (node (node (lf 155655) (lf 112160387104792) (lf 155655) (lf 155655)) (node (lf 1368103) (lf 1117015866581385312) (lf 1368103) (lf 1368103)) (node (lf 1802436) (lf 765688910251900940) (lf 1802436) (lf 1802436)) (lf 8657838145)) (node (node (lf 5033517067) (lf 9150422815860589019164) (lf 5033517067) (lf 5033517067)) (node (lf 93696104730989123407757334) (lf 1004403883113906214) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1826911) (lf 990893079265738772) (lf 1826911) (lf 1826911)) (lf 3522871)) (node (node (lf 1543675923) (lf 1008901980485435436) (lf 1543675923) (lf 1543675923)) (node (lf 8389042205) (lf 122608834936902) (lf 8389042205) (lf 8389042205)) (node (lf 7315742763) (lf 93466273841194) (lf 7315742763) (lf 7315742763)) (lf 3309929)) (node (node (lf 14698111115) (lf 109963645550650) (lf 14698111115) (lf 14698111115)) (node (lf 120410416455883) (lf 747672310303211528) (lf 120410416455883) (lf 120410416455883)) (node (lf 2039929) (lf 107759387934788) (lf 2039929) (lf 2039929)) (lf 1116971880478507024))) (node (node (node (lf 1409392645) (lf 963882480644571160) (lf 1409392645) (lf 1409392645)) (node (lf 90068884532266470469812234) (lf 9298240000213807661152) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 53332287348761) (lf 7305793435686459179020) (lf 53332287348761) (lf 53332287348761)) (lf 3350935)) (node (node (lf 9887652997286160605194) (lf 963882480913006620) (lf 9887652997286160605194) (lf 9887652997286160605194)) (node (lf 66524279136281) (lf 122606955855914) (lf 66524279136281) (lf 66524279136281)) (node (lf 140752589668572) (lf 7248478228) (lf 140752589668572) (lf 140752589668572)) (lf 3293509)) (node (node (lf 10182836931262867980292) (lf 1116994970222805036) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 680003) (lf 6980100176) (lf 680003) (lf 680003)) (node (lf 7584211023) (lf 97864320155698) (lf 7584211023) (lf 7584211023)) (lf 3277173)) (node (node (lf 120956816408716) (lf 113263388508224) (lf 120956816408716) (lf 120956816408716)) (node (lf 121509793800333) (lf 7453313342881852227592) (lf 121509793800333) (lf 121509793800333)) (node (lf 8389615675) (lf 7248609360) (lf 8389615675) (lf 8389615675)) (lf 1135019265948090384))) (node (node (node (lf 11208302727) (lf 9298167903037351002136) (lf 11208302727) (lf 11208302727)) (node (lf 11745419407) (lf 882782497342480396) (lf 11745419407) (lf 11745419407)) (node (lf 138003542139091) (lf 990868890010124300) (lf 138003542139091) (lf 138003542139091)) (lf 3178773)) (node (node (lf 3154255887) (lf 117653515894824) (lf 3154255887) (lf 3154255887)) (node (lf 136351858475188) (lf 101160975851576) (lf 136351858475188) (lf 136351858475188)) (node (lf 1990885) (lf 882796793678037030) (lf 1990885) (lf 1990885)) (lf 3293521)) (node (node (lf 14429642887) (lf 113263388508204) (lf 14429642887) (lf 14429642887)) (node (lf 13758931077) (lf 14966161496) (lf 13758931077) (lf 13758931077)) (node (lf 13577380161132323242088) (lf 882806689282687032) (lf 13577380161132323242088) (lf 13577380161132323242088)) (lf 109960826740752)) (node (node (lf 1826971) (lf 138552156946556) (lf 1826971) (lf 1826971)) (node (lf 1071978770998051014) (lf 945830696323792904) (lf 1071978770998051014) (lf 1071978770998051014)) (lf 17181942010) (lf 819738698689347608))) (node (node (node (lf 84122371432583) (lf 981870486713892892) (lf 84122371432583) (lf 84122371432583)) (node (lf 102816485367955) (lf 122608834625556) (lf 102816485367955) (lf 102816485367955)) (node (lf 1567320846489067548) (lf 909820588183601172) (lf 1567320846489067548) (lf 1567320846489067548)) (lf 3260711)) (node (node (lf 44531361898505) (lf 131948912050216) (lf 44531361898505) (lf 44531361898505)) (node (lf 4362559517) (lf 122608700555332) (lf 4362559517) (lf 4362559517)) (node (lf 7986815079) (lf 828755796904312874) (lf 7986815079) (lf 7986815079)) (lf 3293533)) (node (node (lf 101715631349897) (lf 837768491032854580) (lf 101715631349897) (lf 101715631349897)) (node (lf 8486430125394151096454) (lf 8117197971152999383048) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 68727597867109) (lf 945857082723811384) (lf 68727597867109) (lf 68727597867109)) (lf 900803498021683216)) (node (node (lf 10805813401) (lf 1117024662405972080) (lf 10805813401) (lf 10805813401)) (node (lf 63228026183699) (lf 76972793430028) (lf 63228026183699) (lf 63228026183699)) (lf 2023663) (lf 963853888912719896)))) (node (node (node (node (lf 1106053) (lf 1008889885857677336) (lf 1106053) (lf 1106053)) (node (lf 100617059360903) (lf 1135043459230433400) (lf 100617059360903) (lf 100617059360903)) (node (lf 48934106488855) (lf 801717704855011340) (lf 48934106488855) (lf 48934106488855)) (lf 17249018097)) (node (node (lf 13624254603) (lf 1008892084880932892) (lf 13624254603) (lf 13624254603)) (node (lf 135801968418983) (lf 122606687223846) (lf 135801968418983) (lf 135801968418983)) (node (lf 778319) (lf 107757508788244) (lf 778319) (lf 778319)) (lf 3326269)) (node (node (lf 5570256915) (lf 98960341893164) (lf 5570256915) (lf 5570256915)) (node (lf 11658900736126092673052) (lf 122609103208522) (lf 11658900736126092673052) (lf 11658900736126092673052)) (node (lf 15772246187) (lf 882803389405626418) (lf 15772246187) (lf 15772246187)) (lf 3260781)) (node (node (lf 15944730714125) (lf 1135009369000771642) (lf 15944730714125) (lf 15944730714125)) (node (lf 129206375243915) (lf 7231889363602151653384) (lf 129206375243915) (lf 129206375243915)) (node (lf 66528305946681) (lf 107759388000324) (lf 66528305946681) (lf 66528305946681)) (lf 112159850233872))) (node (node (node (lf 1122437) (lf 1135019266484961304) (lf 1122437) (lf 1122437)) (node (lf 128654538793098) (lf 882780300131205128) (lf 128654538793098) (lf 128654538793098)) (node (lf 1549291054346977304) (lf 8117450174931155845132) (lf 1549291054346977304) (lf 1549291054346977304)) (lf 3211529)) (node (node (lf 112709673787531) (lf 1117004868243882012) (lf 112709673787531) (lf 112709673787531)) (node (lf 31339638497305) (lf 1004411580500721714) (lf 31339638497305) (lf 31339638497305)) (node (lf 140752589668512) (lf 6789167522324991524902) (lf 140752589668512) (lf 140752589668512)) (lf 3227975)) (node (node (lf 3691192343) (lf 113254932676652) (lf 3691192343) (lf 3691192343)) (node (lf 1728707) (lf 7785406544) (lf 1728707) (lf 1728707)) (node (lf 16175194343) (lf 97863514914866) (lf 16175194343) (lf 16175194343)) (lf 3424633)) (node (node (lf 221207) (lf 138552156323904) (lf 221207) (lf 221207)) (node (lf 120960038027404) (lf 7305793433487435923464) (lf 120960038027404) (lf 120960038027404)) (node (lf 16980599027) (lf 7248609368) (lf 16980599027) (lf 16980599027)) (lf 9150548910053085855760))) (node (node (node (lf 11208417415) (lf 85766202261532) (lf 11208417415) (lf 11208417415)) (node (lf 16174669969) (lf 122604942393356) (lf 16174669969) (lf 16174669969)) (node (lf 8191345281055680184474) (lf 76972793987084) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 3293461)) (node (node (lf 5301985295) (lf 98960341893160) (lf 5301985295) (lf 5301985295)) (node (lf 3959840811) (lf 105015709368376) (lf 3959840811) (lf 3959840811)) (node (lf 1990891) (lf 91267250389030) (lf 1990891) (lf 1990891)) (lf 3359063)) (node (node (lf 13745439023113) (lf 136353133035564) (lf 13745439023113) (lf 13745439023113)) (node (lf 12027736550504854511682) (lf 120953527591004) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 1990771) (lf 891813888269008952) (lf 1990771) (lf 1990771)) (lf 112160655302684)) (node (node (lf 1826959) (lf 1080977173689270350) (lf 1826959) (lf 1826959)) (node (lf 62128917192783) (lf 990866692597579784) (lf 62128917192783) (lf 62128917192783)) (lf 1056879) (lf 112160386908184))) (node (node (node (lf 110510650499205) (lf 1134992876326191132) (lf 110510650499205) (lf 110510650499205)) (node (lf 1089973376486105234) (lf 122609640030228) (lf 1089973376486105234) (lf 1089973376486105234)) (node (lf 16980353243) (lf 93465468026900) (lf 16980353243) (lf 16980353243)) (lf 3244331)) (node (node (lf 10035389073414974177288) (lf 123158724870184) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 8389091381) (lf 122608700686404) (lf 8389091381) (lf 8389091381)) (node (lf 16040911047) (lf 882798990822244394) (lf 16040911047) (lf 16040911047)) (lf 3473761)) (node (node (lf 101165338640520) (lf 1135006070465888308) (lf 101165338640520) (lf 101165338640520)) (node (lf 13490503876) (lf 765686706262409224) (lf 13490503876) (lf 13490503876)) (node (lf 13724918087124272316468) (lf 101162318233656) (lf 13724918087124272316468) (lf 13724918087124272316468)) (lf 702640709660016656)) (node (node (lf 15100813465) (lf 981897982155374670) (lf 15100813465) (lf 15100813465)) (node (lf 12470512453668770955282) (lf 7231871351402665394188) (lf 12470512453668770955282) (lf 12470512453668770955282)) (lf 1958079) (lf 783709902341521432)))) (node (node (node (node (lf 1138823) (lf 112163609051160) (lf 1138823) (lf 1138823)) (node (lf 126456052375686) (lf 8265123242996786741326) (lf 126456052375686) (lf 126456052375686)) (node (lf 103367511432038939215052822) (lf 7231952416195958210572) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 3187075)) (node (node (lf 13624369291) (lf 927851484870721564) (lf 13624369291) (lf 13624369291)) (node (lf 9076653869361651826838) (lf 91266445205542) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1827023) (lf 107759387836436) (lf 1827023) (lf 1827023)) (lf 3473729)) (node (node (lf 12013756563) (lf 100059853537324) (lf 12013756563) (lf 12013756563)) (node (lf 516143) (lf 122609103372362) (lf 516143) (lf 516143)) (node (lf 110016824881924623630630956) (lf 882803391284674610) (lf 110016824881924623630630956) (lf 110016824881924623630630956)) (lf 3375473)) (node (node (lf 6241361941) (lf 1117004870257147962) (lf 6241361941) (lf 6241361941)) (node (lf 8634058124478226456770) (lf 765686711228645384) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 113643749955258445145505848) (lf 107759388131396) (lf 113643749955258445145505848) (lf 113643749955258445145505848)) (lf 927851484065415184))) (node (node (node (lf 1613957) (lf 8855401009271242670104) (lf 1613957) (lf 1613957)) (node (lf 7315234859) (lf 74773770788872) (lf 7315234859) (lf 7315234859)) (node (lf 1794139) (lf 7453376395475658784780) (lf 1794139) (lf 1794139)) (lf 3195149)) (node (node (lf 112710479126669) (lf 95660598984744) (lf 112710479126669) (lf 112710479126669)) (node (lf 66524816023593) (lf 97863514710066) (lf 66524816023593) (lf 66524816023593)) (node (lf 876647) (lf 801731998506172454) (lf 876647) (lf 876647)) (lf 3359055)) (node (node (lf 5838921751) (lf 138546787123244) (lf 5838921751) (lf 5838921751)) (node (lf 1459221259480481796) (lf 115455701016658) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 16040911055) (lf 990889781804892210) (lf 16040911055) (lf 16040911055)) (lf 3539321)) (node (node (lf 1319067) (lf 1117024657037197376) (lf 1319067) (lf 1319067)) (node (lf 61028331806791) (lf 8117450172732132589576) (lf 61028331806791) (lf 61028331806791)) (lf 16846250203) (lf 900805697581842456))) (node (node (node (lf 22541129293831) (lf 810733698323677212) (lf 22541129293831) (lf 22541129293831)) (node (lf 1966224) (lf 76973062479884) (lf 1966224) (lf 1966224)) (node (lf 1810525) (lf 765703198936973332) (lf 1810525) (lf 1810525)) (lf 3490073)) (node (node (lf 13892722831) (lf 112162400288808) (lf 13892722831) (lf 13892722831)) (node (lf 102816351084699) (lf 1004411581708681284) (lf 102816351084699) (lf 102816351084699)) (node (lf 7315726437) (lf 801734197529428010) (lf 7315726437) (lf 7315726437)) (lf 3211609)) (node (node (lf 48932092846101) (lf 1135020364117164076) (lf 48932092846101) (lf 48932092846101)) (node (lf 118211393167559) (lf 14966227048) (lf 118211393167559) (lf 118211393167559)) (node (lf 7852679219) (lf 909828286778523704) (lf 7852679219) (lf 7852679219)) (lf 117661166649379)) (node (node (lf 4362346525) (lf 1080981571735781462) (lf 4362346525) (lf 4362346525)) (node (lf 1513271053890756686) (lf 765688905285664780) (lf 1513271053890756686) (lf 1513271053890756686)) (lf 2105595) (lf 1134990677302902808))) (node (node (node (lf 900799099506311300) (lf 900818891990007836) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 7852171315) (lf 14966128660) (lf 7852171315) (lf 7852171315)) (node (lf 15101304989) (lf 97862440861716) (lf 15101304989) (lf 15101304989)) (lf 3506479)) (node (node (lf 9731956877) (lf 113263388508200) (lf 9731956877) (lf 9731956877)) (node (lf 4362510381) (lf 122608700784708) (lf 4362510381) (lf 4362510381)) (node (lf 66528037642343) (lf 882798992701292586) (lf 66528037642343) (lf 66528037642343)) (lf 3162467)) (node (node (lf 6107144219) (lf 112162400370742) (lf 6107144219) (lf 6107144219)) (node (lf 13490487432) (lf 909801896485748744) (lf 13490487432) (lf 13490487432)) (node (lf 8121147447) (lf 101162855268408) (lf 8121147447) (lf 8121147447)) (lf 8264843985735028801552)) (node (node (lf 352291) (lf 981902380201885782) (lf 352291) (lf 352291)) (node (lf 16309248211) (lf 747674510937079820) (lf 16309248211) (lf 16309248211)) (lf 8658067569) (lf 819738699360550936))))) (node (node (node (node (node (lf 286725) (lf 837753097870065688) (lf 286725) (lf 286725)) (node (lf 1867908) (lf 1117012568046501978) (lf 1867908) (lf 1867908)) (node (lf 14765670596) (lf 765688907835981836) (lf 14765670596) (lf 14765670596)) (lf 8658034753)) (node (node (lf 1812045835) (lf 900822190524940316) (lf 1812045835) (lf 1812045835)) (node (lf 12349513906) (lf 14966226964) (lf 12349513906) (lf 12349513906)) (node (lf 16980353181) (lf 891813885987192852) (lf 16980353181) (lf 16980353181)) (lf 3326259)) (node (node (lf 10805715081) (lf 1117024657037197352) (lf 10805715081) (lf 10805715081)) (node (lf 8389140509) (lf 108858631249990) (lf 8389140509) (lf 8389140509)) (node (lf 13282196222757368004648) (lf 93465468403754) (lf 13282196222757368004648) (lf 13282196222757368004648)) (lf 3178857)) (node (node (lf 12550627475) (lf 1117004869988712502) (lf 12550627475) (lf 12550627475)) (node (lf 12175328513094792527882) (lf 74774575480840) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 16577880247) (lf 945863679390908484) (lf 16577880247) (lf 16577880247)) (lf 1116971880478474256))) (node (node (node (lf 872488965) (lf 1117002668952191000) (lf 872488965) (lf 872488965)) (node (lf 10920940896786378440712) (lf 9298167937122211463254) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 1108007568553951382) (lf 828739304229896204) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 3260675)) (node (node (lf 24740957888523) (lf 1117002669220626460) (lf 24740957888523) (lf 24740957888523)) (node (lf 66524816023607) (lf 93464864358442) (lf 66524816023607) (lf 66524816023607)) (node (lf 106390194929471084095537184) (lf 7248412692) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (lf 3195205)) (node (node (lf 10182728842672787832836) (lf 109963645501484) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 565315) (lf 14965997648) (lf 565315) (lf 565315)) (node (lf 1957999) (lf 990889780731052082) (lf 1957999) (lf 1957999)) (lf 3178869)) (node (node (lf 990879889489084556) (lf 131954818023488) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 121509793849541) (lf 801715507710803976) (lf 121509793849541) (lf 121509793849541)) (node (lf 140754200477880) (lf 111058459754570) (lf 140754200477880) (lf 140754200477880)) (lf 1008918476381487120))) (node (node (node (lf 4765048839) (lf 9298140881439586730008) (lf 4765048839) (lf 4765048839)) (node (lf 11142328850567594819598) (lf 122604941901836) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 104575551798932480008470554) (lf 909804097522712588) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (lf 3375377)) (node (node (lf 918820095354028164) (lf 13422133288) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 136901614297241) (lf 122607492825138) (lf 136901614297241) (lf 136901614297241)) (node (lf 106994141370981130044981282) (lf 828753598149492774) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3211601)) (node (node (lf 12282159251) (lf 131954818023468) (lf 12282159251) (lf 12282159251)) (node (lf 112713432342661) (lf 6980100184) (lf 112713432342661) (lf 112713432342661)) (node (lf 62129856913489) (lf 882806687403638840) (lf 62129856913489) (lf 62129856913489)) (lf 3441023)) (node (node (lf 1269911) (lf 123158994157664) (lf 1269911) (lf 1269911)) (node (lf 100949364644900102929432590) (lf 74774039101448) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 8389566557) (lf 9297861658262689251352))) (node (node (node (lf 9740061028098481635332) (lf 112160655376412) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 92487031319405306755432466) (lf 122607492284436) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 1567320846489067610) (lf 801734195516096532) (lf 1567320846489067610) (lf 1567320846489067610)) (lf 3522847)) (node (node (lf 13892968591) (lf 13422297128) (lf 13892968591) (lf 13892968591)) (node (lf 9224227823600260169882) (lf 945863680263340100) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 7852564549) (lf 828755795293700138) (lf 7852564549) (lf 7852564549)) (lf 3490139)) (node (node (lf 84628054252200188107210760) (lf 1117015860944044076) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 127008023109831) (lf 7231754255613330292744) (lf 127008023109831) (lf 127008023109831)) (node (lf 16846315731) (lf 101162049732664) (lf 16846315731) (lf 16846315731)) (lf 1008926176385433690)) (node (node (lf 4362346513) (lf 1080987069293920352) (lf 4362346513) (lf 4362346513)) (node (lf 63228026216531) (lf 909804095509004300) (lf 63228026216531) (lf 63228026216531)) (lf 2056439) (lf 109961363685400)))) (node (node (node (node (lf 155659) (lf 927825091357048856) (lf 155659) (lf 155659)) (node (lf 30239724216359) (lf 1135030265090900064) (lf 30239724216359) (lf 30239724216359)) (node (lf 1761367) (lf 7231925394598193938444) (lf 1761367) (lf 1761367)) (lf 17249050873)) (node (node (lf 9597722763) (lf 9297996768450533867548) (lf 9597722763) (lf 9597722763)) (node (lf 101717107957927) (lf 1004410480183771174) (lf 101717107957927) (lf 101717107957927)) (node (lf 794719) (lf 101162049536020) (lf 794719) (lf 794719)) (lf 3522875)) (node (node (lf 1812111379) (lf 1116988373152940076) (lf 1812111379) (lf 1812111379)) (node (lf 8388976669) (lf 108859436556358) (lf 8388976669) (lf 8388976669)) (node (lf 7181262891) (lf 828760193877082162) (lf 7181262891) (lf 7181262891)) (lf 3178861)) (node (node (lf 14698373275) (lf 112162668806202) (lf 14698373275) (lf 14698373275)) (node (lf 129206509478091) (lf 747672310840082440) (lf 129206509478091) (lf 129206509478091)) (node (lf 66528440393833) (lf 107759924805700) (lf 66528440393833) (lf 66528440393833)) (lf 1134986279256424464))) (node (node (node (lf 4630618117) (lf 1008918476918358040) (lf 4630618117) (lf 4630618117)) (node (lf 102816082649227) (lf 122606687084582) (lf 102816082649227) (lf 102816082649227)) (node (lf 66526426882073) (lf 7453367388276404027404) (lf 66526426882073) (lf 66526426882073)) (lf 3449251)) (node (node (lf 9887652997285959254020) (lf 981896879422521372) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 35737953542185) (lf 93465736896554) (lf 35737953542185) (lf 35737953542185)) (node (lf 123709958095008) (lf 7248609300) (lf 123709958095008) (lf 123709958095008)) (lf 3342661)) (node (node (lf 10182836931263069331460) (lf 1135009369000722476) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 1614019) (lf 14966128720) (lf 1614019) (lf 1614019)) (node (lf 7584210991) (lf 945853784188928050) (lf 7584210991) (lf 7584210991)) (lf 3309941)) (node (node (lf 120957017759884) (lf 123158993305664) (lf 120957017759884) (lf 120957017759884)) (node (lf 120960038027460) (lf 828737103596027912) (lf 120960038027460) (lf 120960038027460)) (node (lf 8255332443) (lf 7785480272) (lf 8255332443) (lf 8255332443)) (lf 7896134284241535614992))) (node (node (node (lf 13355786375) (lf 9150666008041444212760) (lf 13355786375) (lf 13355786375)) (node (lf 16040452263) (lf 882782499154460684) (lf 16040452263) (lf 16040452263)) (node (lf 121510733439131) (lf 76972793921548) (lf 121510733439131) (lf 121510733439131)) (lf 3195157)) (node (node (lf 5301739535) (lf 123151745122344) (lf 5301739535) (lf 5301739535)) (node (lf 136351858475160) (lf 105015709204536) (lf 136351858475160) (lf 136351858475160)) (node (lf 1876163) (lf 882796794214907942) (lf 1876163) (lf 1876163)) (lf 3162451)) (node (node (lf 14429905047) (lf 117661435084844) (lf 14429905047) (lf 14429905047)) (node (lf 8412634141899923931268) (lf 7785406552) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 13577380161132323242064) (lf 882806689819557944) (lf 13577380161132323242064) (lf 13577380161132323242064)) (lf 1008913529116033048)) (node (node (lf 1237135) (lf 963883583377424462) (lf 1237135) (lf 1237135)) (node (lf 999912930287337614) (lf 74773770731528) (lf 999912930287337614) (lf 999912930287337614)) (lf 140754468946140) (lf 837753097467265048))) (node (node (node (lf 110510650499207) (lf 1008892084880769052) (lf 110510650499207) (lf 110510650499207)) (node (lf 133602945163411) (lf 122609103093780) (lf 133602945163411) (lf 133602945163411)) (node (lf 15101305051) (lf 93463857414164) (lf 15101305051) (lf 15101305051)) (lf 3326247)) (node (node (lf 18143082815497) (lf 136347495432232) (lf 18143082815497) (lf 18143082815497)) (node (lf 8389140539) (lf 990899676537126980) (lf 8389140539) (lf 8389140539)) (node (lf 7047274567) (lf 828755797172748330) (lf 7047274567) (lf 7047274567)) (lf 3318163)) (node (node (lf 828750302635278472) (lf 9297996781644673400884) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 8486466154191170060422) (lf 630578721870413832) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 68727597867061) (lf 945857084065988664) (lf 68727597867061) (lf 68727597867061)) (lf 918817896531165200)) (node (node (lf 10805813393) (lf 1135039060915486832) (lf 10805813393) (lf 10805813393)) (node (lf 12470512453668972421186) (lf 76973061865484) (lf 12470512453668972421186) (lf 12470512453668972421186)) (lf 2023647) (lf 1008889885857513496)))) (node (node (node (node (lf 1138821) (lf 1080947480969347096) (lf 1138821) (lf 1138821)) (node (lf 100067236438150) (lf 8265105228598277226574) (lf 100067236438150) (lf 100067236438150)) (node (lf 103367511432038939215151174) (lf 7748434228663000907788) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 17249018081)) (node (node (lf 11476787339) (lf 1116978477548437532) (lf 11476787339) (lf 11476787339)) (node (lf 7010591510958326464662) (lf 1004418176765280294) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1843423) (lf 107758045659156) (lf 1843423) (lf 1843423)) (lf 3350935)) (node (node (lf 5570453523) (lf 109963242799148) (lf 5570453523) (lf 5570453523)) (node (lf 532543) (lf 1004423676739420234) (lf 532543) (lf 532543)) (node (lf 62129722712109) (lf 8117450195821876772914) (lf 62129722712109) (lf 62129722712109)) (lf 3309933)) (node (node (lf 1946378261) (lf 1080973874214862906) (lf 1946378261) (lf 1946378261)) (node (lf 129207314800843) (lf 765686709349597192) (lf 129207314800843) (lf 129207314800843)) (node (lf 70926621024345) (lf 107759924871236) (lf 70926621024345) (lf 70926621024345)) (lf 1008885487811166224))) (node (node (node (lf 13221568645) (lf 7896134288639582126104) (lf 13221568645) (lf 13221568645)) (node (lf 128655344099466) (lf 1004411577682149384) (lf 128655344099466) (lf 128655344099466)) (node (lf 1549304248486510616) (lf 882782499758440460) (lf 1549304248486510616) (lf 1549304248486510616)) (lf 3293449)) (node (node (lf 112710479093899) (lf 1135019266753396764) (lf 112710479093899) (lf 112710479093899)) (node (lf 66524279119913) (lf 97862910869554) (lf 66524279119913) (lf 66524279119913)) (node (lf 843877) (lf 765703201487142950) (lf 843877) (lf 843877)) (lf 3260743)) (node (node (lf 5838675991) (lf 117653516058668) (lf 5838675991) (lf 5838675991)) (node (lf 1613893) (lf 14966227024) (lf 1613893) (lf 1613893)) (node (lf 16175194319) (lf 97863783350322) (lf 16175194319) (lf 16175194319)) (lf 3449251)) (node (node (lf 221199) (lf 1117005965339246656) (lf 221199) (lf 221199)) (node (lf 120960037978252) (lf 7453367386077380771848) (lf 120960037978252) (lf 120960037978252)) (node (lf 16980599019) (lf 7785513048) (lf 16980599019) (lf 16980599019)) (lf 9150593946049359642640))) (node (node (node (lf 13355901063) (lf 112160655343644) (lf 13355901063) (lf 13355901063)) (node (lf 1425552) (lf 122604942458892) (lf 1425552) (lf 1425552)) (node (lf 9224371956933029675162) (lf 76973062422540) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3326229)) (node (node (lf 9731956875) (lf 112162266054696) (lf 9731956875) (lf 9731956875)) (node (lf 8254873651) (lf 101162318291000) (lf 8254873651) (lf 8254873651)) (node (lf 1990851) (lf 91266445148198) (lf 1990851) (lf 1990851)) (lf 3424599)) (node (node (lf 18143619751945) (lf 138552156323884) (lf 18143619751945) (lf 18143619751945)) (node (lf 12027664488512300269574) (lf 122610311331932) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 7986913395) (lf 891813888537444408) (lf 7986913395) (lf 7986913395)) (lf 112160655564828)) (node (node (lf 8191210140627507527822) (lf 1117005970708299854) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 53331750412305) (lf 74774039298056) (lf 53331750412305) (lf 53331750412305)) (lf 1007735) (lf 1008889885857480728))) (node (node (node (lf 110511187370117) (lf 918829991964557340) (lf 110511187370117) (lf 110511187370117)) (node (lf 1089973376620322962) (lf 14965997588) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 14832853149) (lf 93465736462356) (lf 14832853149) (lf 14832853149)) (lf 3309867)) (node (node (lf 10035389081661512728588) (lf 131954818023464) (lf 10035389081661512728588) (lf 10035389081661512728588)) (node (lf 3959791645) (lf 107759388057668) (lf 3959791645) (lf 3959791645)) (node (lf 16040911015) (lf 7748515309948968140842) (lf 16040911015) (lf 16040911015)) (lf 3490145)) (node (node (lf 828750302635278472) (lf 1008916279774150708) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 110514207752328) (lf 801715503818244104) (lf 110514207752328) (lf 110514207752328)) (node (lf 13724936101522781798452) (lf 101162855104568) (lf 13724936101522781798452) (lf 13724936101522781798452)) (lf 702640711002193936)) (node (node (lf 15100813457) (lf 1008919579919646798) (lf 15100813457) (lf 15100813457)) (node (lf 14698602707) (lf 7305658327697637818380) (lf 14698602707) (lf 14698602707)) (lf 9445859000902036996286) (lf 810731500105793560)))) (node (node (node (node (lf 1204359) (lf 927851484602286104) (lf 1204359) (lf 1204359)) (node (lf 31338833174537) (lf 8265123247394833252438) (lf 31338833174537) (lf 31338833174537)) (node (lf 135804116164807) (lf 7305739392490930634764) (lf 135804116164807) (lf 135804116164807)) (lf 3195139)) (node (node (lf 13624500363) (lf 963880281889751068) (lf 13624500363) (lf 13624500363)) (node (lf 9076653868811560468630) (lf 122606687420454) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1843297) (lf 107759924707348) (lf 1843297) (lf 1843297)) (lf 3506497)) (node (node (lf 14161240211) (lf 1008906378532012076) (lf 14161240211) (lf 14161240211)) (node (lf 1564859) (lf 122609103437898) (lf 1564859) (lf 1564859)) (node (lf 13429734148749317144620) (lf 891810590002561074) (lf 13429734148749317144620) (lf 13429734148749317144620)) (lf 3457393)) (node (node (lf 6241361933) (lf 1135019268766662714) (lf 6241361933) (lf 6241361933)) (node (lf 8043708269824413548682) (lf 7231925392399170682888) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 17181909238) (lf 107759925002308) (lf 17181909238) (lf 17181909238)) (lf 1008916277358231568))) (node (node (node (lf 1105927) (lf 9150548914451132366872) (lf 1105927) (lf 1105927)) (node (lf 59926403964941) (lf 122604674154504) (lf 59926403964941) (lf 59926403964941)) (node (lf 51133398278219) (lf 891789699013197836) (lf 51133398278219) (lf 51133398278219)) (lf 3244301)) (node (node (lf 112710479093893) (lf 98959536521256) (lf 112710479093893) (lf 112710479093893)) (node (lf 66524816023577) (lf 122607492726834) (lf 66524816023577) (lf 66524816023577)) (node (lf 942183) (lf 801732000922091558) (lf 942183) (lf 942183)) (lf 3457359)) (node (node (lf 10268893331) (lf 13691846700) (lf 10268893331) (lf 10268893331)) (node (lf 1459221259480481796) (lf 122609640210514) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 16040714415) (lf 990889782341763122) (lf 16040714415) (lf 16040714415)) (lf 3187075)) (node (node (lf 1319063) (lf 1135043453861691456) (lf 1319063) (lf 1319063)) (node (lf 61028197556295) (lf 882780300735184904) (lf 61028197556295) (lf 61028197556295)) (lf 16846119099) (lf 918820096091324440))) (node (node (node (lf 22541129293829) (lf 819740897712635932) (lf 22541129293829) (lf 22541129293829)) (node (lf 1466419) (lf 122604942688268) (lf 1466419) (lf 1466419)) (node (lf 68725987057755) (lf 801731996492808212) (lf 68725987057755) (lf 68725987057755)) (lf 3244315)) (node (node (lf 11745222795) (lf 1116992771199516712) (lf 11745222795) (lf 11745222795)) (node (lf 855786745484361882) (lf 909834883244310596) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 7852597349) (lf 801734199945347114) (lf 7852597349) (lf 7852597349)) (lf 3227993)) (node (node (lf 48932092846089) (lf 1008923970718318636) (lf 48932092846089) (lf 48932092846089)) (node (lf 127007486189767) (lf 14966227052) (lf 127007486189767) (lf 127007486189767)) (node (lf 7986896979) (lf 909828287046959160) (lf 7986896979) (lf 7986896979)) (lf 123158993305635)) (node (node (lf 6509830173) (lf 1117010368754810966) (lf 6509830173) (lf 6509830173)) (node (lf 1513262256791076880) (lf 801717702841499660) (lf 1513262256791076880) (lf 1513262256791076880)) (lf 2105591) (lf 783709901133545496))) (node (node (node (lf 900803497552822404) (lf 918833290499489820) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 64324987412501) (lf 7248535572) (lf 64324987412501) (lf 64324987412501)) (node (lf 123709890863261) (lf 97863514603540) (lf 123709890863261) (lf 123709890863261)) (lf 3162419)) (node (node (lf 9731956873) (lf 123158993305640) (lf 9731956873) (lf 9731956873)) (node (lf 4362510365) (lf 122608834707526) (lf 4362510365) (lf 4362510365)) (node (lf 62129454243881) (lf 882798993238163498) (lf 62129454243881) (lf 62129454243881)) (lf 3195235)) (node (node (lf 85232590957988797898440714) (lf 927841584031465526) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 1663051) (lf 945830694041583624) (lf 1663051) (lf 1663051)) (node (lf 7986667575) (lf 7453376426261984362564) (lf 7986667575) (lf 7986667575)) (lf 79167790317584)) (node (node (lf 417827) (lf 1008923977966157910) (lf 417827) (lf 417827)) (node (lf 14698569875) (lf 6567806579146423091212) (lf 14698569875) (lf 14698569875)) (lf 8658067553) (lf 918834389742698520))))))
set_option maxRecDepth 524288 in
private def p21511 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x33a46878249046609a410c462589d235dc26784cd0ab6388c6b6840108e610322d4c1fb09e2088c020821100ca386c28244ff82022ec42748d490c5e03b46ad832b09b635d428584ff0b5238822fcc0e904b516a66ba82030072090461244ff9aea17146bb42019aea35dc2e284ff099a35dc0808bb10c5e03b46ad832b09d2352426d8d75067a1a9430e86cf081e16a41008273029e2b3c2c5829d15a610a402c850b09923884101821b00720924262cc251c1e33a2100cd7702022ec431780ed1ab60cac2748d4909b635d419e86a50c3a1b3c20784ff0b521aac314872d0d52189438986690a16133c26582790402171428d8e210aee15e411e8241097e13142808ce9184a024c11a8df30046090c662803f042116a60858e2302420fcc6b644ff82022ec42748d490c5e03b46ad832b09b635d419e86a50c3a1bf46bb84c9159e343c70881ff0aba389427784f11aa6370466242959aea35dc2e28101176218bc0768d5b065635d42748d490a16136c19e86a50c3a1ae414a8085070e0ee400e86a90c4a1c4c37e8d77099e13245668ad10a3615242a5854309fe163c28084fd0eb6389447989030ab2156c1bc85db1ada0dc420687430842121c23d863102ea215c47f86f10faa076425544ff852a136c0808bb10c5e03b46ad832b09d2352419e80170d5618a43968d77040609e42bc429582022ec42748d490c5e03b46ad832b09b635d419e86a90c4a1c4c352861d0dfa142c2d28d77099e13342648acf15a62b3456886590446331427f85c50a3614042a585430ec2272c50a8e2506f2155c2ac855d1c4601646e08d0f004608042d4821b052a09d412785b90bed16a62fc8613136628342ed81eb095637f43a145a58b52177c2d244ff82022ec432c84e91a9218bc0768d5b0656136c6ba833d0d521894389850b1aee13fc7144659820213a41be88f28c5f00ac70b40ed81da0c9c70b40ed9c2e03b409dc3370819045636a87450cb103b66bb81011762383435386210d8e18d4352861d0d9e0cdc5668ad11c5610f42258dfb1ada156c1fa83ef001a04ec08a84731ac60df422e847708ea11bc44d89cd138e077c2ff84a71bfe1bcc076862f00c6196c0b14e2b9c5604045d884cf09960e8c1d283ab077235d46b18c2501e2152c1f04e2b82022ec426d8095184a009c2748d49064e0cfc35486250c7e04045d88095184a027c6748e0f010a358c01380f10155389e354854b0c4a1c4c28f4e099bca1a92080cd750202136c2748d491c4e356c04f809519d23094017823f1c110ce619383389c4f358c6bb84db0a16152c2748d491c4e38a62e2851a9c4f0c9c26d87130c4a1aa419c4e258656142c2634e238ab615746b681211a1d1b4e2e185768ca7152c285851e898700cc08180c2820304042748d4909b6130c612802f0da6194c1a0c3270681194e35486250e26194a70cc50d047e147a329cd751aee194c703c5c509711b4e7038d748d6307b40b94653899e00d40118d75099608f46748237040609b414344c38202133c01a8023021613a46a483271aee322c01884c30326381435586290ca604b413c8202898700d470c4101820213a46a48031191504060258049002a35dc26d84cb159e2b4c2748d491aea389467486b1184a08d411b82430202075c0c28103010504062e2804f1aa6013466281fb09de0ca401f80150202030c19e8c8b0d4a1aa435582830c3a189431484c30cd21c4c396851b042214042bc46b189d235246ba804f1aa613bc194803f002a136c19e86a50c3a1ac41ac83b90482136c6ba833d1aee133c2658e230982142c6ad83a50d5618a46ba84db040609e43694e2389b6388c6ba4e2589d235246ba850d009e354c1948d7709b608f4711c5c51c430cf42918e1f8d52387639887129c37090c074854104b5386608180c09c2f13a46a44e15899608d2369c6d3191535c62e285768da71b4c3968dfb0aee170c6b844c38a16356c26184c1075638146b886ab0b86384e314872d0aed38462c5814f0535383e11f8d749c1b136c1a04e0b8d721cfc3524e099aea14342748d49064e35cc19e86a90c4a1c4c28f8e078a96358a702c4e700620d02701c113025938062c5814f084d37fe0ef81bb094e19846fec7450de137ee21e844b1ada37e6196855b02260fd26fbc71b0ca5149601d834e8a43197437c873a8107024c06040818106005404043a1892e12d2148c333074101561488055043912e629284b90a4137d628585228743145404f83a09be7024c12482349bc719fc39f87268ba7378c33443d18a7e0f422e8c5d10bba174a6f8c0570045374600480031ba137be0a182c302dd37b624e83d08cdf08f46ef462d8c5a19ba6f5c5db0aa21d0c6f4c7450e39379e39f86b89bcb18743584007800e000427882109ba7001c002827d1ba5378e39f87068ce71cfc3394de18d661aea6efc007000614341154ddd828a075a679c50d0a1633ca6edc6290da5376600480011baf13bc1ac4dd58c421c226e9c2d50aba099a341c6290d051ace31086b29ba3142c1c34dcf8d721cfc387466b8e8219aa6e6c73f0cd1372e34086758e6219d26e4c4f10a0d371e37a86498e4219220a6c149029a008a6e2c14b028e008a6e1c141027e008a6e0c059043936fe24c838d07a136f64198a0d085a280a6ddc9c707b61e6a19dc3270675) (ReplayFast.packedGroup 6 0x80a39fc5ff0e6f1194253468f8d1e1bea398c1210ad209d2137c32104dd1cb61908e168e1307fc3844679864e19e2389c0290e251b4e27186d28c4b0c5c31244b1892e12c2390c49916d91c7e0158de28df30c7470746ef8f9a201232cc3270cb11b9e1948dd6852b00c414a45cf8c1e173a192c3170649091618e8244845b07f4116422b83fa08aa1c5c32b071512a624784a886ab0ca41aa435b86520d6a146c31b0519084e0fd8212842307ec1084247863a091a1c3c32b070d099e0ff82668d4700c419d43f3865a0fca1abc32906ad0d66194835887df0cb41f743f1865a0fc2223c491088d0f1624a83c48cc31a8c33046a18d461a82347c6a30d1d1a36351868c83771be40dd46c18df21b0234bc6f90dcd192e37c864a8cbb1be432e46958d2e1a52322c6970c8918e634b86388d0f1a5c34340138dde004a376c6ef0dd91b3637786cc8c871bbc321471b8e421c7a35fc7210d7d19ee390867a8ce31c8433846d78e6e1b5a37fc7450dfd18ae3a2862a8dcb1d1437246d58e8a1b5235ec7450d791c1638d872c8dd71c6c37546e18e361b820bfc73102fd1ba639886e88d931cc436446938e621a4a31fc7310c7d1b763a086dc8d8f1d0436346678e7e199a30dc73f0c351b3e39f86ce8bb71d2c2ed47038e92176a380c7470bb51bfe3a185da898f1c0426346fd8dfe131a333c6fd098d199638284c68cc71c0c26341bb8cca06ea330c6670375197e33181ba8c5719840dd417f8cbe05fa009c62b0025189e31380128c47188c009461f8c3e004a30dc61b00250b6e18c82da8893124422444178926105a20dc493083510662498418883b124c20e43c3892a0f0a1e3c495078d0e16195838487130cac1c4438386560e0a1fac32d07e9129e24784a69c5b07ac7164ad3863e2b4a25ac4970969370624d8dc0933b0c7c4ce4acf83d22b3a27fc60d09fd1ab628786ac8c6b0ccc31a46b98ad21ae2317c3330c5d38161938e0484030ca41004525865e1492314c4990c5139462748d9e84a70c8c129434f865e0d3a1d2c33307490e7e199839e873b0ccc1ce43cf893a0f3a1e6c49d07990f4e24e83d285330c8414c429d86420a7214fc321053d0b9e18f82e685c30c7c17042df863e0b7a200c33508010dbe198836e8853126c21444278936109a14bc321052d0a6e190829a86e30cc41b8436d86620db21b4c33106d10dae198836a87470ccc1d144238936108a212c49b0849393e29b8dbe88b7126422d44578932115a22ac49908a9116624c8458895f125c25744ad892e12b2259c4970965133e19884ce9c03126c7004e1186423842726c11104ca1d840964e4b82c63926379865b8e6e196a723c031068139160968e439aa60d02720c113067d38fe6e181729c37051470d81708db31be436c46898e6e1a2271ec0311c7715d471cc3411c6f08243974e3582220cfa719c24b1c63025c11a4e2f8caa1cba267c05909f60dc2071c0e301be008a00dc01b099e081a716c48f0c1a129a258c47b096138a60a28e289c5700d471084c9040d2db60c680d703ad2b4e2dc82e08957123c25548d98492086c00e82308ffb1bcc39ac7370e691f363fe88d90fa20a9c3e648d9857e0ab446c47fd85820aac15e87fc925b24b40ce819f16c124b65c0819916d9237e2748ad2912f177c2f385ca867f0c9c018812b1aa60cfa402c8df100922364968897111a0bac4394e29893616241b184289c37126c5688e210b1210a23d1c82700c21e8a496ce1b12760bb449642e3863e0b8a4c1c035009a01ea46fc98305760a9446f498391de0aa44c14805900a1f6c15188189c4b007c03d4e2384ee008c117818b05c93886026821c84cb07fc132416f83da05ba70dc2f70606264a4cec5b905c51c364d988b505da267231bc70d0dde18da0bbc1f302ed385e14e8143029601fa707c0cd048d0b9618f82e49c1b0c7c2dc82e49bff145404f82369bfb13842834dfb882210da6f9c1fd011208b225ac619096937a6217842d13d12fae5f5815f02b62f825f5cc2502b22faa6f1c4e1067d33a65c98c6902b633a26e0c145084d0cf6017833c9aef06f40e381708d5b07f4046822c84131bbc356403d89d200f410446558dde19526b6c0390405356e01c820a9aa71abc32bc6970cad343e2f485dd0aa52b4e01e820695a313ec6e04acf891e18241ed84a8959b0c9c19ec4e50679240e27185c50a451d8633f864c8eb70cc424e849b06e11c4e0ad812a8e13157408885771bc6099a33fc73f0cfd1bde06e810882f3139c6d8417582ea06fc0bc46b982421002145c31b051519e6015833d00c619a608086a689ff0c5c27f465980560cf2127c24f043509be0118dc504de0a6a31ac095073d16de24d814d004606040eb41d38e8a19e20e1c1c303a604222dacde90d7903262db85b509b103160628017019118c6297855087a3127407383d08c5f02541d146298b760ff422b4625891e07ac27f84a90c431a7c30ec6f90ded16a601c820689ff07ac19241af892e11f425841ad835a06f40d7429584fe0444096421985760aa44be420189e6011c1ad41018e8218d2076cd7302022ec431780ed1ab60cac26d84e91a9235d419e86a50d4e187431086690dfa18d43848295040213fc2d48cc50c4a18a46a984ef04323892314c4cf099201641be836e8433132c26481fd03fe)) (q (ReplayFast.packedGroup 6 0x3a9233ccb2f0936127441d8b53075a0eac5ad8af51632139441e83d507b6273c3d780790cf20dda41ec49b093a28641eb83bb13ba1ecc58480790cf3133c51f8a9f008219e241dc4a1169120de24b849b093a20dc41d8e6d107a0f545974e6d8be6178c2a9469d9cda1a7277cc58d092e126c2188ef89f3715740888f6586821a9435786ab0cfe195c7b24f99866a1ae27cbc28904c9294652884cf14913e5603c825c9d0b13947a547c780b23a123e0c7c10f8e1f0a7c9c6150b4d1d863b082669f233b342824e8189c2166411085068f6f06f474047b58f6e1ed27c7c4df1e513e360fb8f0a9f170b4c11b4f898c2a3e1e2cf8f858bda154a7c1c59108653e0614181991c053dfe2c885029efb14541d14f7b81e202c2146c5db05193de62a5851e9eef09e42ba4f758116142c1c34f7389de010c1ac4f7185063d1c0cc872f0caa380a35bc3f50d6e1b9a7b7c28f04393db62788ee48c3f19ac30f4f6b8cae04aa7b4c5e70bbe17327b3c36906e2013c1be4f658e0a3d8e133829505f615da7b0c1170ac60fd27afc76b0e053d7600782669eb70bbc48a4f2f8e0a1c52343c3ab1e5d199613386870cc91a4633f86909eb3181c1924f57860e24ba316c62d0d5d3d560c980c69ea7186c3264f51803200840614f4f8a1a147a7a6c01d01853d2e1a08e1f0a3d3d26286852305f61ab27a3c55b1ae13c1e2fa85e51e0d3d162778f438a96141231bc0650c6e14126f0c4e90b5137661dd8dd11bc237626f9cde1070d19de6f986770c863c727a0c02b068219a40324f3f808605640334f3d811202aa79dc2d5124d08e618f83230a2a027c11c4f398a1a199a416cdbd13fe3bcc4164dbd881e36f4215842f105d3cde088827f1bb61c4e71787129e6710c450f4ddb89be09fc79946b79bb61ada79ac42d14511ede21784310f611ed63da8773085a1eda3b5c49501aa06ea3b4c769054e1daa799c55d1e513cc627783549e5f112c3174f2d809e0dba795c08d0a1e0e22794c5910ae93c9e17d89249e0f0c8c7834f25863e0c841a7c1210ad209da119c037069d08c611982311e47132c00b82069e4338bc0954f1f825638bc2ba4f1d811202ba6f9c2d50a1a37ca78dc59112f13c662b1811707e53c5e2ae85749e0f154c12c421786420c8c026821693ab10bc783479d93aa1e744e983d90f3d1e761ed83d50f3927563d089d507ae279a259c61909653c560e3845a9e27376c26341ab83de06aa6f8c1d7023637c22d1c60f0b45060e06b80d9004506060c181811e2301cc03680229e1f39cc1924f0d8bfe117c2544f0b8c2e0e82784c57f027a0a32783c1370af6106a782cdc5004609ac14d4f039766056c6484f01855a04d42be828c9dff14046bc4efd9dfa35e42ca8db89dfb16442cc8d7c9df7208c77ccde913b5259677c896508c221d277cc45f08ca21b272fc5011cbd3a8e0f28ea28f8f117c3e34ef783ca059a410cef713be10c44104ef7885610b44134ef58af6166a779c4311b79046e08f811b03ad3bc61ff848a9083214421588409ddf0fdc2114eed830a0692771c31f030a075a0f8c0e50a6e07c21a6c18505c902fe24280bf069a0eda750c4851d423b8c0114eeb8a7e039c1e94edf830639ee0708e7a9b8f04f476f471b819e076c1eb871b1b8e03da774c03301813b9e1fb84269dcb010410946bf8d7e1bd2771c181034d3b860a784288d1b051421445db8d1a176a3a4c485038e050409f8e7d1d421d220dcc1b901f13b7e2bf828a9dbb06240eb4e5d9cba03e276dc5dd0bc23b6622c81c91bd93b5e0a287449dab072422c4e0187ee3802769c02f068202ac768c6450d5d3b3e73383409d9b37543534ecb817a06b274cce9906493b266f1807a9d8f196c34d83249d8b07dc25a4ec387ca102a760c38d095e12b40de85dd08b13afe0fb8ea69d7b080c10280171c293aee0fb84ae83e30d841e941af83e218640d74eb989060eda75bc185035116de05c85b69d6b06040c180229c1b06147064eb383da35dc0d24eb186a20f1a757c5231d5b191438c4eab8b0a17da122c53104893aa61fb84570bce109a753c61309611c6e23285ff095118c637a871b0c921bc40e980cd0a5e18c437c822301f1377624d8ddc9d4b0d0c1be4e618c263982751c4ab1c92059a750c0bf034d3a7e6ea8710878b0dfc1e24e9d9b8e12aa74dc1d30c8d3a6632e81669d2f371414e4e9582860a6a73ac4851ce93a4e1a183b29d2307040e781709d1f050c14e4e8d809a086a732c6191cc93a2e29c85529d1304dc0b34e8786861032742c4fb06dd3a0e0f884ae9d0307240844e7f83e211f42574e7d83da069a73dc391014139e61ae83d30bda10a273bc1f7074139d61a183b69ce7192c34f4e618902398212dc3d104b539c601a820a9cdf03747274e6d8e361542735ce37067139a604a80c69ccf186c35244b383ee12ca732c1f70961398e39184aa9cc307c4259465d8cba1a7a72fc52d0aa11c8e30e87229cbb1af43234e5b8a62091a72ccddb0d5516ae2d584489caf150412e4e55959e371c07c4e5383ea0e8270bc14302e525e670b89789c7708243314e17807a383e101803506f9378e024804b03ad004e00986629baf06ec3814b6d8a6e0f4a402c01d00f51f362738e3a8e9707b40b84749816e008a3a3c5370aa51d161ae84288e87033c07c4741806a) (q (ReplayFast.packedGroup 6 0x138401783410d4a379c1c48a3f8a162a024f1c0a3038a073453c81a713c61032513c49b093a13c42778a61140f133c53649e3950e003c2f184970bde29dc2cf859113ae229c1a188b508c22832453c8a708c227a24ebc499140e0d0c4f144a58b222c52251c19307ae02a2221c3d7019e07a474e80f8882b018405444138936127427884ef07832a3c2678adc877f125c24d848d093212744eb89e913c6277c1e083bf094a128c2228443082a104c6eb4a1b8936127454c84cf1605280e026807e908f126c24e8aa3099e2c423dac49b13be0d0c50147018936127427884ef0ca32a6c2678b048c7f0064712443f8e6a1c021f4c3ab0c690f9e02384f306b10d4e2ad883b1c05003e5a4835307ce2bd45ae800f0bd6178c24b849b0bde167c21f83e9075a18fa21fc5ef0bc6167c1f38af5001e054c24b843e86a70f9c57a800f02a6178c24b85ef1692167c1a9843f908e0d0c6f4435396ba0f9c57a8a5b0f6a2d242f785e30b3e0d4c21f8b19001e17ac24b849b07d20e9c31fcb53165e2d6c2e584a10b86289a1f4c153092e126c1f4443f906e2c24007843f16a6100c59f84110c7e0eec597463f893612744f98a1b06863be221fc08b106e2c241948037065e003c0a9849b093210fc59f86b9157e29f40ff827f022200b40cd812d0c9a194430d863f007e02a4074807a8f6b178c2f78b490b3e28fc52d800f02a6075424b849b038a2cbc08480f10f690f9e1f3803114f90f9e19b8ec307cd210e0f287fd8c0a129c3d9c7fd0b390fa677989fe87cf2d7427383410d561c14352867f0d5e126c24c8b3f066a1ae455f8a7d0aba195c273827f052a04442bb82fb04cd0d4e00785e3092e126c2f784991692167c1a98f3514410d4e24b849b093210bc7994013826e079421685ff1c96129a007c00f167e0d4c53e400f94fa0f9c007800307d21abc32b81270326004a33cc4cb046d004e3d98b19011a2ab40458a5b002619e40e8849b038a12745a48171082200cc584804f06d601e404143e787d21a946f38b5b0f662c64285838914fa0d4c1f38b3e86a70d4c57a803107d21abc32b849b09320cd435c8abf10862d721f3c3e7165d2896027875a87d32d6c1a98af509ca0ce21f3cb5b06a62bd4272867907d20f9c5128a3f1ab61a9419c4d5b96b60d4c57a84e50f662c64285832b093612746f3838707762c24267804f153e1d6c0fd84eb0ccd28965ad835315ea13943d98b190a160cac24d849d005619643528de7070e0eec58484cf153e07ec020861a86a70d4c59f80130cf207440e28b4902e2104441b8b0886a72d6c5ae84e3065e1ecc58c850b0656004c33c81d10936071424c86b9157e29f40ff855d022209fc2018b5302e21b4c41b87270e5e2c246f386670caa0d4c6e8812a906f126c24e883693bb384c3554843822209fc0954837809e0dcc1b547b38f662cfc421883714f9210e24d8499093a0e7c1ce802109aa100241bcb5b106e296c01687fb155a022424d849906661ecc59f86b9157e044411f884315ea0e9c5a9819b015e19046fb8126908720dc52d802d0936126419987b3167e1ae455f8111064e2d7419e827f10833dac35748378936126419987b3167e1ae455f8111093a18d404a8b5b07520e9457a84cb09ca00c41a086af0cae04ac13c8d5a8f6719e424c849d0f66296c31a809507520e94268849b093a2d247b388368f671ecc53e47fb893212743e0c09f0a2a0e923d9cb5b0f6600b4089832d002619e40e881c5169205c42088b09024e27746fb83730d560cf457a47b396ba066c5a9819307ca004c33c81d1038a1ecc5a4817108222c244ee804f00ee0dcc3ad8af50992289413c820a8f67125c24c85c109160e9c205401380262d223a7c01d0181004e73687c10cf2126c24e874f065e100c1d683a7068629f45ae8843167e296c5ad8b190f660cb41f48411005a022c28584e31612133c1b4836b153e13ac01f81fb00251d3e33c85e30bde2bd45ae88430b3e139c3a7842b0ea20ce435587050f6615d4205849b09321ae455f827f14f91ece24d849907ce157459f86b9157d1d3e57a8b5d09ce17bc2f1859f1082170424b849b09321d3c3fd827914fa102c19f86b90f6521064208e6d965e17cc2f184970aa639b44178f9d87aa20c2736c49d1055034e1e385d50951034606880d30c3521063e084830bc617bc2cf8497109a126c4208b48908f178c24b85ef1cd9210e24b8499108619e42f185ef1692167c4234e6d9692167c6de4a258936126401884e71c0a1abc35586570e0a04ac2bb810b022615542008b3e9433126c24c8f9893bb126c24c849d06d20dac268801d0749211e2158844907b04ac41dce2f0aed1f160e281cd0932211423081a90f891f062f585e30b961f023fdc84d0ff615bc42547c196a6125c24c87c1038a07340d447c18f8220ec4218465108d20ee2308463109920de2088b08848b035412247b382222afa3d8cd53024d1ebe36e86a68cf339b433c8497093627fc33c87af0936127459783d513e51ebe24d8a008d3b1a7419245518e46154233cc83703aa126c0e2849d165e19e43d887af14320f5c4ee883b0f651ebe0ea849b038a12741ea83db139e20ec3d747b183aa125c24d81c5093a285c51283d913b61ec441dc079021119e659784970936127433c8a17144a0f644ed87b100f2) (ReplayFast.packedGroup 6 0xa9442543f38df61a8427f43bf963e1fec55842658aba09921dec34313b10d6e1ea894082771b5439940d182a600cc0268a06808b2a6425b8045151e0efc1c44045871218d427084b7021628bc1948413092e126c246849d06821a9435786ab0d4e379436786570e0a1b846ea813b108e169c54b841107e60fc43ae89cf13b60d6c2af85af01a201143da81271bf6165c0be81df037618ac38186f1077a12a22d3c49b09320cd435c85a6908f126c24c811302222a5c7cc8a8a8f6b12dc20984970936127477c85030f6a273c4ed83d515291ed62f184970bde167c6f4413b88ba04ea25bc10b06a212dc1ba471f80420064060463580620e222d3ca8b1bb62a8a25bc10b0bc617bc2d384b71535169e31a8a930b4e042a25bc59f096e100c38f87b48c6b042c194835108261fec54481fd0c6a2924199884715421374286837508062a8c54b81130822156c78983f2908f042c1a886351492211c19946358c6a0dd2423c10b06a20dd454d8497038a073431a8a49034e066c54a84a1068622c21dfc5e3092e126c0e281cd0bde12644238a9b077e2a4c31a8a49034e066c44f88a3114210ac2cf88a6908f042c2f1849b0bde167c25b89df08061c7e2088a96877f042c5178a9b1546178c2f785910b3e0efa2d3c497093a2a541dd84a1068627da25bcaa30b222a621e0c0291e7d042e08584df108d042e50d83c1065e211c5158389021612dc519802902b600f413c8a5a87830f0419384b714661c7c3558705108e102c1c4849b09320cd435c85a71bb6286a1e0c49b093a0f02085c1130222042c51b85690b4d291e26485a8945b152c586410b893612640858113080228da515c49b0932156c2ae8a370d72169a25bc4b7106f13243adc035040d12de51284b70b4e28643ad8a37148e0e2442382810b2620dc46f8adc906f156c2708e3c896f2894548804d03a217bc12f84b705360872380c67f03fe199c13385091f1512de5128a911c420e24423827f108e137c548855d096e19fc3938f291435104e27584f109de1c045198a2508260e223adca2514d9104e27884ef0e0228cc209827909d639c42668847050209fc52388370b4d1c06209827909de13c42758a2b044a291c1c48a610eb61c045168ab494c300f424d8499002a007c10584cd14a310042054a2d84fe211a515ca2d00b613bc27881d10bc607142f7838902b605c4423859f0b221f6a41bca910f8b0a3c139801f1edd1c063ad8f6f1521169e24d849d14c1104e27784f10826286a25bc289051e2ad40888264882713bc2788847096e104c5328388896f0e2453384ef09e2211c2c88a510bde178c2cf85a709d612dc41b8403092e212c3e28700906f07440e28171058620dc7108a90896f299c27784f1108e164425b84bf0aea1cbc32a8a37022604ac01684e90b5228aa533c5a709de13c42758a6b0712056c533840b146620dc536ca91009a3dba535c49b09320cd435c838914cf13bc27888470b2212dc25f85750e4e19fc275815b14662994209883715222ad471081111f2d29962c884b7097e38f241fc1010c9d1d463548e1d0a35169e1c484f109de291c50d85990bde178c2d381d10936071424c849d02ba05cc3a8883f0226044451b86b914c32ad42678a8a907f07440e2817309de13c450d8a4702ba17bc2f185a70b32125c24d883f104e12dc19f8413068636f252dcf211e5128de24d849d152e133c5804a338936127451b84cf1465294627784f10bc617bc2cf8f1b1435291e24d849d1592133c5464a2b8936127452846339b9a18ca513c0930469281e081807a93af013c1ba47658932127404a83a48c6b126424e83a90c69198e713834087132a1c1c4800f0bc617bc53b859f0b2228aa1c4ca47001e137c51389d7071217cc2f183ab075a29bc5358a810aa629cc195850b0a96198c24d849d03f61d9453083bb140d198e33182090671291e24d84990ab6157453a8f9914cd28ae5408a870bd6178c2e685c51429275e1998a469177142c33344a383fa137479c438994f22a0454385c30bd6178c2e58a791502003c2f985e3092e07140e684990352154c539854b145622ea199ca7715020e24051800f0bd6178c24b81c5039a17bc543859f0b220ccc53c81a70b96170c20689d7142a0d0c4534333950e16443fd8a650a1a07f451384dd0666128c2018a75065a156c3338727147f3ddc01e44a389361264535840b064e0cf435c86a50946299a516c4f109de286a515ca2b08c228b21f3c3bb07cd28c6766834094533b440574a2189e20104111821093c713841a0484583d6183419286211c590fb676883408713278c0078a6f07120fb453584e1005e0d043528de714e60eec7ba8a80894707fc333855d150d0fb600785e30bde2a1c53b859f0b22100c3da841114e90e2653789e3001e29b41c484a314d62a0424e849b099e298441b8a310082088c013840314ea07ec045832b144e137428583ed0e0e3d0c53943ed8c360fb433344a3801e29bc01784e10682128c2e08a810d523874270850b0a36152c53944a394de28fc54089e314de003c01784e106821a946f3808b070e1abc3228337014617cc2f184970932154c53983b30a96122c2518a0a871329b400781d10bc6125c24d81c50bde126453b838914d620dc0b88a870b3e16445148a21085a21121c4c00f0116)))) (q (q (ReplayFast.packedGroup 6 0x7cc0c081a49f1705140b94f7189c228ba533c4e314cd29960168a649b7b16146de44b183ea12c27a4c02b0eb92c0e2c58b02957f13ec55f4df1866237c2332c1ff0cc938fe11e8f48960b14fc29b8258930f006c71f497b9f16261c4bd89b2930f0a8c15e898692fb3eac1f1497b855625f22a8c5511609236e28482368f67236c3d982ab057a25ea3f6c48308191ece4c282a3135106c63d981b10fd928467d48a1090673dc47d8883313653ec615e82c110193ebe30284a69f5b387c19c4fab8d8e1c427d4ca0b086220c2419c2bb10653e9e00c801f00fd39a61d58e68936325344a883d512a5238e4718856933726c44cd82ed1165238e47182ed11d137464998dd110cd3e962c88e389f4705ac0eb4fa186ba1afa27bc04d09ed115e0e384569f3f119c229c6e90d51064604e8453032138e627380311c7215e238cc6450e3212e27c0c2bd1095262e142829e91cf3e0415182bd1315236e47388f9054e236a7cbc8e711f20afc3e94ad384d22b4a1adc94706b6251246ec7d511d20a9446e4f91918a234415388c09f17240447482a711b9222e46287c9057e2342443c88b110d3e064dd82ab13013cfe79f89c89ef721c41ea88689ef3370c0bb4f7791be0df27b8c7d512020afc4744f6d857a0aac48e44f789ee086a127c4f7049d18ce11186329ed7156c2ae8ba29ecf00340314baf9ace330c1118bae9ea733146b9822317613c8679089ca91eb23e447a84310fa5200615388009b2713742728d928cd3196401586689d5f00c43e649278a1a08fc0448eaf0155221e49388948f87221c448893105ee2632347c7c30d1d154630485509323074c122492793220bdc49c4887910e0c0c1768926910f219417588869e8f0ab44bf4f4592aa10c43f4484783c60afc7a1468f8d1e211a799cc510476340a6e8c2ed060624a2401c9a91e66202a208c4111ba20afc40149a3934a268c4d34f438c160c9279fc3d51381268e1ea89a29e6710c44d2488b9e66222c175886e9e7317842f685a09e6b0e341e74f3386060bb44954f29837e073c0844f218862207278dc57b082d3c4e4a284310fcd1f0e34781e303ba1f0a712c121081537d6773848a9ba310444c54dab9bea284239bc1f50bc20e82345cdd11c49084e02382128bf717ec21887368cf719ec3454da99ace16446b54d639ac636ac2c98da89df707ac25540ad8c0a15ec21580ac92c325841d0477387b626c23b4c7730ed20afc15687908ee71e643b982a50f2529462398a509c4f17b4713853a9df30bbc44344f589ea0dc26fac3d513f51a3e0f581df03ca1eea16dc68f05b50da627a83689043208477d4de99bea37a2423c81503b22252048c091011e075a3c2c8470f093bce288823484c309846e34ee1866a0cbc2024edd802e08d2259c47d0965120624084b29d9b00e40414ec19ece0dd274ece0d11853a0617488c294d70ac44bc46918d220c4a430c86110ba0bb4489486185fe0ba4430429b85360a640a5821a8cbf29ac17144a98952197a173c2e7053d392672484a685cf071c1734e6d86ba108a725c485035938f62888a269c4f0d746de453b8a7a14ea712cdf509b1380e18688629bf706144ce4df5866a0cc42114de9829a10a26e8c3f91b8136f61fc8422896b07d425a477783be1dda6adc1451dcd045608a8ef696bb17fc7514b5b96b60afc15987e096b71f9415c891496a70c1c4374b498c0a12aa59fc2691c212cbe0a7829e908f127c423441b827a106a58cc5e10bda167a556cc4f0b26314a2edc31b0afe176c78449e7955a279a58ac47909592c26134899d038e0a7a20ec57b08392c1630484aa8a4310c430281670a42166a581c14f053925860df8428836325843d941698bd217842e6416582d206c40b244a98d1212a2580cecd06712bd6160881695bb14644e64abf80b2086a334c66900d5174e2788a210ba61412556c43113d92a8600b801d00fd2a7e30281e5086212aa3a7c0150e9d2a6615888c48fdb1fbc21587ec92c310c4217895e8f671fc44b3842d12c102c62c98db6815b1ecc25540038162000c0564a979c763812497c43f0b390bd617a830105d224ba17ac92505ea24f254ac09301852a4e4ab892905de24ca548cf5302592a3e172834d0316031a319c02b008228843198064951b07bc0d24a8b826e3a8a544c24314412a06027836c94fb19fc1334a799bfe0eca53bc55d0222099a53acf91068129be44f862d144129b614282e284cb04441324a6b813608d233bc4cd09920a3c7b7801f04ed135e120867684df135c1374a6785063d1a532c4e31ee129860138f7a94b713747bc4749837e1d22384c27f0e1129262708e46946f13c47404a33805a3e02517c02f068128ae26e8f44943713946fa465389ba194a3b5c31d0ed5281e24185ca8f6b08fc3da49df84463db247ec479095d0cf6193833c914f03745b64045808a2a7a44fc4e10cb1211e47e83d711fd1ed6044850d04551d7627383408e07112c1d146d5872203841e746bf8b163b82254c57d05150f1e25486bf078d1ae627a836c8c6b014c0eb43c3819e0f5c1e140d983de03640eb462b89e208420b1c1e302c514ee29d84d888e311c476046258c1a18922fec5190bfa153a2d7c0cf07b214b41e345a7813a11441d14597812608da2afc5e90b9512de307859e891b126476e4411854e) (ReplayFast.packedGroup 6 0xffc1fe834b004614ec1cc80e11bd900fe19783ff07fa0d2c201853b0b7a0f4c1cc86e280770d9c198803b007e0d5c24a849306e63bac5838b3d07de1b443598355040213ac7468a9c86cf0d9c24a848f0926285c1de803b07ee0d5e5a38a3d167a0d5c53d41898312008a1cdc2c902e90d9e24a848f0926285c19883bd08720d9c1fb840a86cf125424787630926285c1b9803707ee36f477784250bce16240e3814d09b20e6c22d4331892a123c4e983bd06620fdc1ee43318926123c4ed83bd07f20cc42f685e907923c54213433186620ef40e78ded071a123c4e3433187f20d9c19883bd0872109c2f385850d9637b41cb84d88d9707241e5845a87f3109421181cf0bda0f4a1dec48f09220ef424a8a1d0926287c3b383f908721b2c5798e271f8a1092365c3bd0922123c4f046c983de1bda1dec49309221b241fc86cb08f20ef420246cb892612444fe46c9892a124436486db13ea1b2436d83f90846124436546db87f2109c0df88fc8d930fe42ef83a1037e1094256849108f21b24365c35d13891b2624a849113e90fe624884930d920fe436586b714451b2e364849309220fe44dc8e7f060e22e235bc6131f990fe624a83f90d921b2c1ae84910d6e27d2365c6cb095e100c1ba46cb892a12440df81c10852177c2f68b1507a627d235bc4791d0d0fe636484390db61b2c23c84ad095e177c2f081bf066a1254248849313b227441fc84291bda0d9c35b46db838212bc23c86cb89222712364c491091e27842478491092a28742498a1f066a10e45798e2707a6073c5028e5b0e8a17b42c283cd0d6f0e3c26c45bd879a0f3c2f48ed48b7716ec2de84d88d6b14dc6f6446989ce28ba1efc0dd07a50f76249848f13b50e2e0278e58870b092455f403b807e00ec1c2838b07ba124c2478aeb15ce164435a843287bb0e2c01d854b007e125424783df16720fbc36886c707b90f7e01f85910076152c26f8a350dc21b7438587290a0612fc51f43a984f200f21c5c03f0076152c24a848f0d9600fc01d838515d60e2c01f8fd900750e2e2018b44870b137c35b403b807e00ec26f8f3115ed01a601c80c080772d2c034803f092a12442478a350db61b7c6f386c90dd20f7c074838514ba00ec1d483ad16362d541c58469155e064c04143858922123c1c28b1b074e2d54234819b14fd1b8e07280228d6b2bec1f743f18d921ad2034cb4b1f0610e401f8493091e164421986db1bca0fc4585806914820dcc1194069807e124c247859108661b743948f8308721b8c53f8ddb158218e40ad8069044a00f41428ad680d301a407885a914b93e0e57b803f09be3cc653f80311e622d2a1c5c49509220234287838a95e712542488493091e287c1ae8a1c887313a421c4aef897a146a35dc6c70d751b2e1ee86cb0dc228d256fc6150aa52b6e30a8fca9487013c1b9807e8d8b0d74453443995de290c01f8495091e2bdc21c8adb0d8a0f742a58af295b7132c6f386cf07062b7c3438ada8873290c21c8a4e9c0f09047034439948600fc247849508720f7c36586e115e628d45754adb87de2b9a51ac493091e3e0a21cca4315ee00fc24a8493091e03a40788a3515e6152c01a83dd0d8a1b2c6f286e107e22b6c027807b02a62bac2c8843895df290c5798a43007e2bbc57b8fd9892a123c2a583dd0d961bac23346b78d6e1254247854b07b93cc6249848f0b223f641a04a43807e290c26d8f310926123c2c883391fb31ebc2194f3189b6125424783390d4e1b1c1ee854b16950e1624a84910709290e7988a429faf03a472b4a43947a136c0158493091e29ec1a086ab0dc2290c5a34f3189b63cc401a8493091e0ce435586e1168e10d40a9807b13ae0202798c0e909b6125424783df0d6f1adc19c4e59806a01fa1f7c55b0922124c1f744678922123c2334b4f812a008a587c4910926156c5878acc88cf170c2334b0f9cb20fba1abc493091e056c21a835715f71b3c36d403f807e237c57d4a85811e02546f64383892a124428583829487056c21a43f1892a124c798403f950a1254249848f169e1a8c35286ab0d4e379437086c7086a0f7c0a9815b148600fc074803500f50e16045838486af1244249811307e100fe24a8493007e013c1ab8b0e9fab01b40bb48f98b8a138c28e44a991f201e43c3410d821e043408884a89fa700d4026807c9fa31e6c4e383d713813f0619085830bed3df604f8f7c80b3016427d836c8adf252c48b856f1291396e2c484288d6f1b24354456181aa396a2a3c60d03d60c9434d87350af6167434f861d095604dc7e082bf0af618340f5848f062e0f542a38845064a1a6c34c865b0dae1bfc0b1841d13aa1584220811300861ada7e0c2bf1f81153e29683d90a9d0a2e0f3828a9f9f15ec217859c9f9b11ec2564fcb8b02167a7c3c60f1f0d3f262c08fc786ba1d147e2c1cf07a53f0e0f3806105173c3c07c426384c60a2a7e0cef70cbb197427f441d826e10bc20e4fbd8c123ef27dfc35d1dd53ef60f483db09553eee15f84fe9f7312e475680029f6f14dc235c6110aa501ae2c0842880d301ac000806888a7114c235436b89ce0a542ae883a80a7014c1b54fb59e1e03da7d9c91712620c044a54fb180fa012402783d29eb7244c7ad891a9f57013c03e4f0b890e17420fac14305a104be0fa8f0a825304bc00281289f53)) (q (ReplayFast.packedGroup 6 0x2cd622e88df0819206e2bd860310352cc6020810a965f00cc7a6807c965b007403e4a05857a215a231ca09141e281423188b09413282445b845f115d2cae13c8d6c941311842328a0896530104021810a95d300547a64ab38ab615745748a1915652c9677c8890883715fc20d4b21802e007404d807b02da3e8a58dc0331d912c5e55f86be9627120c4164b0b868627aa583c55d09c6171428685770e4e19cc33f86da95f7139c2e189dd159907d60fa829e95ef07b44278e7c874307041d04af583aa373c7954af387ee1092578c56702e118d602b8634834f2b9c0d34aeb8df61a847dd40e581ca008a33bc4830ba10d9e0f681c7034a04ae05980b90acd016655f83d100b100361ed81e91ca90006000800d0255082e14286770415006e00d83668663006c19845bb803616ea0c4c01b03110fd600d83f48b6f006c2db4ae780363ad2571c01b1d2d2b5e00d8f789583006c7884181803606020c1c01b03052aee00d8f04956f006c750474980361d22557c01b1c45032600d80c89557006c6e245678036370a0a6c01b0299008e00d802289b3006c26c444d8ace11342004aa79d3e140a54ec6150e8d2a6e1938a2f005e399a332c1110aba199254bc16908d529c636383e08c2716047c9456d857a15b22c2c4e50c25098e1ec8584831b07ac0c641398272098a0a0c1411fa909ae0a3826a807700ec5384a7f80762b8a51cc03b147129ee01d8b2c94bb00ec5944a5980762a9a529c03b14a5294601d8b30948300ec5894a3f80762c8251ec03b166928ee01d8b2481c7006c07145db94a210322c3c4930bb509be2c3826e8bf707642fd4a359e5205c2511c4e50a35287e06e8dec943b00ec55b4a1788ba17424fec6191629148609b85ff058215ec2908ef70b8e39224f0c14500d5276e074825c8517033c14549d983ce3d0a4e9c2bb1f8527462428e86939f181c145456d8a0215b20efc1df08ca3eba4e2c01b0f6e02e475a49b98036040c7d4499f9b56283245cc5e7096d144e17182df0a26289a2b6c1eb07aa14b42b6413b9f9e04ec20e4163885a058a3d8c24904b11e5e4f588a308c6278234ec03102261ec41a045638c1a0a2a0eecf6b1752158c5e641db83be07740ed87968b37039c06e82568adb182c34e43f38c1a0fca2b5c56d0ad62a5a2bec31d11710a9e2be82a70b3525de0f18f4287e70fcc77d492989c229242778e3a82c704dc0b148fd856a0b044bc48d58a023f3a45cc5311ebd21460f681a5109f071c0b9481b8a0237aa07cc06101f10cee6a9833a8d5b0b541338dcb0d59184e1dd8a2f1c163dd2279c18505bd084e27982128963184c25847f983da06a23c1c1ed1dc51e0616082bd10351de64bb84310ff11d9e13482d08ecb10c409a82ad1ded0ae615c88d48ec7160c2d1474d9e8a2542058c0b11b69037e19180df013a075a385c8ff0faa10c448046f986e213441d246f79f5a12e2374c44b09151b9e245844b08151b8e01786df89c213c453a46dd8f060a9c3c0410f832e043c09646db85aa3d7411646d18062391208ac42b058204dc08a841c8d97185456d874706e11ace29b84f48ca3037435a40d387ae033c069462183d22d2230fce43025116fe463878900c21f9a24ac58b165d0f161ae83de832b027c28a823482c3033c24a869b0d3e196c32581bb02c2065407940f59ce603d21dacf55052903de34f86c107b214b406783c5019e0f6434f864b01ee028c1da45bd89363aaa126c55b02263c7a0d9c24d043503ee0f781a881eb03d40d980fa8b6320bc7ce882a8b0b079c0678e5d0b5d14ee10f82230b3912b62708f4088e30af427f40f9841e033429786f91d3603e2223c449088e16c41c342278a02089a0b2c16503c63b1a054c02f06823b44054446f88de255c177892888df0c14175899e88b7139427084e71b710fb61f6800288b30af457a4439909e0aec4de43fd8576214214bc6bf157e2c0a135c26b052d0fd675a81a48423187c10843c9805a066405743bd89e214120eac50d0a45029e0078389014e28ec3a0827916ae237c26e8af10062278c5ac86ab07921c146b840a783aa237c57880a7071200a41fe800f1656088c2d4810b09960fd43b28b1683ab003c46f8af1113e1a9c6ea84e107fa104c7a08fd70a09029e46f8b2b14b203c40e2805b03aa04240e681a7071200a41fe83bd001e126c24e8af1064e138444f8f410d4a1abc1118645153610e426783770e9a1de4053861a88ab07f4044861a887302ac79e808b15561fec58b43fd8936127402080430ca10fd61dd89e31c121b9a1eec10304b90ef6089811107790f262ae855b077b2aec50c8b3a872f156c1fa418d9f7a18847a14189831a06221b3c033169d0d5e0a2874a86ab0fdc22a434b88f23aea198c5bb09b20e5c22c418f831e16fc171403f8b021d1201dc3bd007600fc198803b077a177c2378ee7037e12ba19ac5e10bbe3f1a198c03b077a1254249833108de273c74389f286630cc401d83bd0872124c238846f1dc212b42578edb037a07041cb862907a613641af89c2866300ec1de85e1007f11bc256403b807e00ec205403f80760d9c1de8439066a00fc1fe853b079a0cbe225840c807f0cd41b38331077a10e4249848f06ba0d7c2dd83fd0a7613641cb8ded0392116423989fe80770d9c19883bd08720cbc01d803f06c2) (q (ReplayFast.packedGroup 6 0xbe44c645cd8c22173253ac30505d62662539c2fd06120c2c44c4a7193420fcc4e34a2d839e07040b94a2b945a28aa534c09b046d10961fd84248177180c2ce40b5817602d456b40d781ae2ada52fcd470b26363a0a8c01d02a1295e1c88dec93b731542c98c5888cb080c102801513b5004e23280128b7b16f42c484d8935b0f5c4d6498180722a52156c981055a26ea52acdb10b2636b2522c15f170a05745e840b19dfa02c2516cbeb16c205745b54a2b97d62d92512cc250b22309a50cc4cb0b2d05460108150941b289c26585a8855b0ab440a4a0b83da069241dc83b025928065568c2293f333c42c88cec93c725042f385a29253157449449db899208720afc15f02b232b24cfc277050d02462c5814f01222aea4a0c60f0b99228610e8ae7155603423fec1c9038206a23fdc5e70bba1682363c7fb0d8e22423fdc305060622a23d4c1a3034203423c1c8a50606269a1f8c3f107c11de60a880d08ee307b46ee47538d4e0eec53847298ace0d62363c30f13551a8e2708a748c6f05b40b580908baf05b40b580d088930104278863688330244061441795ce0342082c10501fa03420dac6f30de21b5c37284170832175c0da8448819303242e5469d8ace1ac22f7c5ef0f1118d63bc89788bef027406845f3936e0a944c445ef92820f5c4a244559e7a115431d45eb9e0e05c22f1cd650b9235a21c9c91b10ba0c1c48a41838306008c20080b5031306241c980a08aeb1494068456b81fe03422aac949128610ac4a2454788ca117c45045258316141e0c380228247051c091450595d62a7a275c3df1f6105be161816e894b038c12944a38492065224ec4df1b91126e08380d084cb09fc1324497852a354c3ae441594122112209c0e716d90f0604d80d0877f24fc56e89c8801f003c31a43ad801e3b221c4c00f16350e1e0078b2081bf003c06f4359801e1e0a048c00f01210cce0078fc081b3003c06c41d7801e37c20e6c00f1dc5046e007811a82e3003c6f14115801e17da068c00f03ad029e007863506d9003e0078388808b13042bb400f808a029c1bf8333078200c400789e30d52387427080d116be297c1df810b8a963862068c00f008a029c3fd83c10062278c3548e1d09c210541d680d10a0216445a68aa91c32295a068c333078200c400789e30d4e37542708413039a140c757854b0aba2b0a022c00f0782138420983330062278c3538dd5008a2c742a58503094a2c7a022c333078200c400789e30d4a379c6f28413082a0734022854b0a0203441dd835916be002c75784c1070d03462f985e30666154c1e0833702e2125c2f7849d161a289426485a90b3e0ecc4cf40458be6178c2a983c10062003c4f186a71baa13842098415066e05c402d84970936140c02280d1094613ac08585a90766280408a8a0a8217003c08581fb07821384209803113c61a9c6ea85030d5238741938171099228945868b110a1615ac28d44eb86660f0419b8171092e20c442483b307ae040c3b844a386660f0419b8171092e128c1d989c9141601e41eb87a889470f740b840d1801e0f04199803113c61a9c2f985e30aa61b1c4ed83e0808b17cc2f183330aa60f04018800f13c61abc32b86a51bca104c19b8171039a12741f383bb008a0d644fc800101a20eca20ac4150d460f0220ac4150d4e37541e0800f08261384282800f0666152c5af4499857e151a20ac6a71baa128c20a83c10666003c2098dfd14561262251c3c109ce0ccc0b88a2509d6003c28285070a9612662c88b4c882b0f0427386a71baa0ccc0078413145a14121d6c3c1066e3b0a199cb27075a2bfc1998171144a13242d48a548667003c08583c109c205c4017833306821aac35387051baa28dc20a8a2509922b2c7388285166e376c55c4415801e042c1e084e1005e0d043538dd5146e2b243558705066607342f185ef0b3e2c442c88ddb12f20a1455a43ad87820d4419b8497093610541d6837510410eb61e0815314e60eb42728b32882b178c2f7859e87d327ec3d583d714190f0646f8aed15ca2bf455981cd001e137c2c885750e52375459d854b15f10eb60e68e411646286459b81d11571029e59a80a7093212741f4427183ca15ec3fe424d82b60932105c3ad0a4907462738b30838b0df441041718bc617bc2cf88df03a207140b8800f0be617ac2f18497093617341be855310422d445a68b270b8a152c4f741cd950e29a40e68a19158d07365348a87158e10545348279039a00f41c4802d0416003c5a18ab1148a2bf4196811303fa02245948e67113d082e13c8740839b09e43a085eb039a10541728a6904f200f40078413078209e45a18a5f1562291457e832d0072227c1058b5f0d4a2a8c6e684a304463b942aa828904e1105653481c5039a2cac0d2800f07122cac1148279077e297c20a8741148910560cc8279165200b40458b4302260cb401e8afd09c2227c35286af0d3a186c32284150ea529a6141838887830f0456c828314d12a1e13d83888437005410d43c184f2003c1c48281007a2bf452486af0c721d041508a8707822912598c27f1c690f06112802900ce0f045984a8795b22a1c0ac8a44908300c442086a29677104c7bf461f8062187a19dc031067604b2204c3e508112b0e24d849915863e645a04b398aee1304481436b84fe0daa592cb251151) (ReplayFast.packedGroup 6 0x15c76281b084e306c449c8937127609c43f245339352202c15e882688c31e5c2a388a908c22792224ca7310f60c1444041a9938a06a2212c2f710f5070e13482de82930afc18287dc81b30bac181887881af13c40a440bd817a07bc0e18f290f6e042406c80d6835702f43db81aa86db13845188502853f01e41be429b82e21de214cc20f0ac105262708752814f23f405382af056e2062053c0a712f100de01b8a42816b052421240a785820af43fb405784aa197c05380570c2a154c2f48e3d1ada05a42d0828505c2223c05e898e80af029c08180571ada09545068d0f016a173446f837d14e902d601c82e1151e0a1405a41518bca17d42a94057814e197c12a829b157e054416782d10b5200e426887db0992015c56483710d662a120a8c151014e040c32f825505362afc2a080e911be16a401c84c909b60a7c377829908910a7e581829d15c6015c04a865106e10a6614c836d053d11266638d79176611246a644d193160b3a1b6c23d196a1124670429f847a33b214cc23d1725029e14d80a70c2a1d1c2a9829f014e18542a987470cbe095414d829911be16841b6837d0d710db63db8f290bea005406c8203050a05a416f888e85333bcc00e8298853f013c14ccadb09e9029e05381f3146a029c14d875b006a01e42648534814f197c12a829b157e054405382cf05a20a143ed829f038e015c54682df0d66154c308888e814f029c32f825505362afc2a0836d0dde0a7414c81bf1e52015c3a0803504d20fd4058888c86db237c6a68cc7185235e427084f1145e1a9c6ea85031dfa35d20a8c8df04aa0a6c0ca853309a21b2c328837d06d9029e32f8151014e18542cf415182a21aea053c1511e52197c12a829b157e1cb4053465f8bbe3e12053c0a70cbd1cb614e829f050a0b42365c015003a385410344d18992134476e8206814f237c0a8837d11be09540ca83b30ca205440e1829b014e07bc4d083031135054646f829b020e03fc027875b006a132436586b306e2154c32885e502a2034404e80230e17046c20541518536013c365875b09920dc432880350a6a01e426680ff020e05440a38aab073210040ebc8df081505460e3829b0d66154c2f288df02a2075c20546cb8eb6132414d804f006a14d436580790a661d0412a8abf0fb6197e16786ef0f6514d602780ff020e2a04796807f0e8e19440a285df0bca034404e8ac102363702299c75b0996132414d804f01fe041c46f8255032a08c411a8651063e026c1b880d10842102a254cea50e150dde14e8767053d029e3db8109014e1344719429b84aa12a42a985e90536040c71e88df06ee05a456344f789be368214dc29b0952154c12a88df0bd205a44e1429b91be0a6c12a84a90aa613dc2f485ed0a8214cc6d18c4119a2360401784f109c20d043538dd50a0616340b48ac28a670a6c12a84a90aa6041c29a85330bd217b42a081690cbe2acc15085a10e59197e0b484f70bd217b4074819507661f5454382a11e710a6e25485531632237c12a84a90aa617a456581070a6a14cc3a0803505360a1432f8ab8853717b4083892905361ece11e824118010a6e01a87410f660a6c1348ab6925306541d9837512512b2e25481690aa511260158448895309542ee86110952040c5068aca95af1b1c0c28a749597237c1bb8ac695932aac2b382ce8953237c254444984461122563ca75069a1b1a254c2550bbe177430886150a8212a44e18ac3820e1d6c26484cb1d1a1f540ca872d156700d43a08ab3050a2ae61708ab7911e29d455ac06f07e92ace1cf8c288fab1d0407483b30faa2a1c6208d811b4a355c01782851942347c0cc8496950f1d0454382850cbe0b844c74a879ad2357c1dd8cc6895309542ee86110952270e3db89c3032a0ddc54682e50f85086e10282030992086a4e1c377076624a2254c2550c2a177c25489c3032a090411e8c0493871d6c2648e8d09b61d0413c83b30faa090460f8c3d185a30fc6218bf7050a0cac28584f117ca3044018849705ee199232fc65f04611f5615087b31d1e20ca254c1070a82095430886150c32177c2ee87d50952065412087410eb613243968843050a0b84559823d181a2ffc5ee8031150e125a421c23d18011cb674680350e820a843d9829b0e5a09a403783f5111d1d4e5808502895303a41d988430e821d6c2648e8d04821d4c6248c2f17f212a4610828517ce304c01884970b8a0c0c4da44a99066164c11084a88ea737641dd87529253268418289cc90871d6c2648e8d04822ff41dd8c468fab210c3ea819515611ece3d980790ddd1f5619483b30e821d6c2648e8d0faa09046188c4518a62fec28581fb0442308c1428be9125230523eac7d500f223ca421c241189d11461d28451076d1d4e5fa875317f10fc61b2802287cf10c442143bb87ce0eec1f847538ea62b324d4c2c1057626a2287c50f011a0eec6f983e69133207421689c2911f2a1c447888505f22262559c23d18052ac6120823d180d2ab66a68c1d047e338235dc1f314690f861dd8f750d760f82554cf8110292a8e04d80228fb7162c0a7829d050a12523e8c241047a302a1cfc241047633ba1cec39d1e460e7a3e5c7cb0fa20acc3ed47d58faa23fc480850511d11136226840a911f0bac182888e931f11bc4c782f913692a1e181830f05ee265253aca751356))))) (q (q (q (ReplayFast.packedGroup 6 0x5bc0098057026a234c4628255117a12047db88cf1196051c45f82e90562230c27f8e0d01721a620a3c0570026231409a88d30902233c30681e3028e0c947dd82a113c623420a3c01300ae04d44698481119e23140f180fd0d3e1a6430e81d30ef2059c09b88cd16060b144688797028d04d607e80570026231412a8301060e0bbc45f8853118607bc0c282690a26069207ec01300ae231409a81a911a605bc07e8134835307cc18382ef10a6230c18f818506ce077a09ac01300ae04d40d48e6511a506a602b8013118a0c1c259885282cb053408241358026015c46087c9026a231415281e3119e13fc34f869903a605940b3816f90a60bb405988c282cf015c12a8013117a3edc46582450ed608a416c8e9c82cb015c00988cf11821f2446282a511a60c1c42981a90f2e3e2446840139d8a004a0b1c143020a282a0a3ca171f5d03560a189b902dd004e02b801301aa24c205cc2291321004e54b816300ae02e40b384950fc60e4c2a3805702ca06ac15e81eb064a1a640e9869b0e6a211422e801303e6095403c8ea51bde0df46bb837b082a051c1a4862906be0cc2107c2af057a25e20efc1051dd902e602b80b901aa151a0d5c873060e25aa0cbc2ed1ead02e60b1801300ae02e42aa814513721d2a05cc0b90025059e07e801282c73e1c009805701aa03f42a3414b8592169207ec9b90255035600988df053d02e603c812a816716e42e6401380ae004c4988ec50026015c05c872d0296058c06a868f002602e40a580570e5a02cc12a8165092a03f419288450d361a6439a81d3048e004c0a580570e5a24fc737846081ab004c05c814b00ae1cb406a8163928a083c42240d5802602e40a580570e5a2514422845d01a903f63f582bb092a13fc34f861d0f66252c39f886481ab24fc07e81aa80273b14059825500ae02e439680d512761f944858939086207940b18863002624f41078faf02ce1bc4362819703a6158449a416780ae24dc3f2893903ca24ec218825512163ebc0b386f3126a1b5c45383510839004e218825500ae242c18681df05f6004c48a86f3124a24dc3448b3f032e3c0448e416380ae03543f2893903ca02e449d86050862095448580b302c624f47db893504e2065c2b0867d0c3a083c253427180ae035405980b902c624f47db893504aa242c0b3820f88ba0a5a0b3c7e5126e04dc49c81e5127610c43968faf04e21bcc378865b03a6059c111856082c7015c3f2893903ca24ec302843104aa242c0b186c5126a065c2b0867d0c3a129c22e8ecb1265065e106820f160624720b1c0570fca24e40f2893b086224dc290805b017a24ca06ac05701721cb4059819701aa21141b2845d02c60a5e308855f08d5058e02b872d09fe1a640e9869b0e6a196c422860d04aa1fac0b186010d8a091e14b8147828e091c488895d0532248a123c3070b8e0a9c42f41638c1a058c0ce887310ea171c77a40d580ae1cb412a8967121a1fbc29d860703c61b1419289590d3214c406a81d3048e08341078b03123d0d9602b872d152e06a6422845d035a040c237419780ae1cb412a81b1052e1b140cb8967121a1fbc48f8959041e1944780419789fe1a640e98147086213443ef4147921e248410786ca817317d4059c057028e24c402b81470fee015c0a387e51f1224ec16782a10166218c0cb89370b16053c0d4825500ae242c3f2893b0bf60bec378892503a60ddc1068abf0ac202e20cbc0570352004e09b81e5091e095402b890b063a17ec00986f30df6065c36b8661083a03541a880b9914e24d2059c057028e1f947c482cf064202cc49b80b903532a5c49e40b980ae24ec2bd813703de07942188605091e0954485852100b602e40d48eb701f607c4492817b126a16b42be41479f12051c12a8364892b2d4c4b44365859e0b44142849481fb07bc08180fd108a11740d640fd8fe625a2059c2cf029e0c840f787b7017206b407e80b30b6e0d941bd47b783de03fc0378075082d1806435830712c5051e7628146817302e429ac7b7034902e605980b903422b2408241658c0e18044b541479f1214d4150805702ca14ec27f8845028e1a6c22e865b127e1f9c4a181ab02c60674432453b8a6a095402b8967121a1fbc4af87dd0c0e078c2bd83250d361a6436b873503a6107429d83510ac2229c4ac414785423e240b2837b05423e240b28f89028d11be0f780bd1d6e11ba0b2c53500ae016c08187dd108a11740d68165152e1faa3eec9670fde257c30381e3026e3a620b2c4ff0d36196c422860d02ca1f7477b47f79d8a24e23f9c30705de21bc776892a8fd71fcc18387b88a8f151c4a547e386020bfc43a47dd826e067443544d18fd60a643f143ed805e0fb20a5c0571d8a19ea0a3c255157e0b3c16887db028e13440a58f29148e0dc2268c2d104aa2afc2684147859e095455f853703e21f74794814700722a1401147dd85a2134632f84d08fab061c56047b38fce251421689428ef3015c12a877911791e5e02b84311d8a233a3bcc20d157e158445388ca8ecf3db449d82a312411d4e2bd894e8e5b1cb449d82bb0fe11cb615e82c10fc91b2e487856112b51ace076875a8cf73c4c4a446518cf615822fac6151e72154a2f2c91907e62452095c74b02563ca2230c461126221144a245a1929624c42a3c30710c9125658b84948a6b) (ReplayFast.packedGroup 6 0x56411f8c7085732ec46628d73184a352411186e284db36d41128bd083f33ddc04885a9063e03b20e9c1d3048208ec68441d3981208f462b410597a22dac11f8b9681cf039c12940df876620ca048c5a51eee23d429980df020a004c78381d30b4a3ddc4108091089e0592048c8df0b5200e4264826d043a024420681a303f109b600e874f08c2030a0e9c5a51eee208458186ef04da16947bb88f504ae114406f88df02ca09e410c83b30f82074c77542a98816103420f8df483a7237c1c381d3005e09d41cf824105c109b62d28f77104216940828b0301be16a426680131a1e09b44c080c51ea20d344cf426d9eee23d405188df00261184766874f00d2023c04a83af090609b42f0845e84db004c2a987470d7211d415c826d05820aa44f4426d84da2ebc5d58bad0a1e2e2223ac76d0f7a208c40f871b10511186242840c88bf094c12b44519e42271a227c24904ad07161e88256820b237c206844f0b4a041422881c51c02117c242883288bf237c20685a5020a122c752831e88a316942418832889f16943778104855310c4154898481b7095c12e80db04a5018e015806284eb13842728d78820b04142d288df1eee209c412840d1dfa146413a441d805600c45bc439f82ca0d043578657070a074c1208c91033204a21c3cc1d0482353216ec8310a3220d2136cced1726088c65a41d3984e2d941118bf282cb0e7c4218c28820b074c78380df0862237c17085a5047a09046748a2b012600e42d484cb099a0a1c2cb82dd04da05941c385db029a041412e41658ba209740b28b1284ef046413b43879422146450a40c78126031a0e9c5a503a616941c388df083a212442585011af2113c3f6882e883b0b8446f85a5083a237c206848306fa271a20ec37d083a279a227c8490a32213220ec51913d50e962bc84bb0ae50e1e2d284a911e90c8e41f8128861b153c2da85ae85c3291478142c587ae256a15aca251855037e7bb80de836f3a943a6400d88be3c3400686f1036e1b942d5425586863ae207ec0db04ad037e15a80fd058a0ad406f8254858b0ad43d985810b463eca15ac5a5056a18d416242b58b4a0ad4162c0a704a90ae63d1806108621e7a15ac5a505fa200a13ac8290906207207ec67b01fa095212cc24304ad0956076820482e3046413a40df88a20ad415c406b806a1d6c46f874104ae1334191806b059e037c0408fa71cb2280c08387db089e05c206fc2570e820a1401a82550206041c03783f504b23afc73b85dd058a037c55b8dd0858b141c1704259806a0954083810300de0fd446f837501fe004c03582cf04ae0c8c3a082850eb6133426480df058a17447b485130e16102c23a84010fb63e8446c8259111a221c6e8830d08621f442d88f32858b01bc12b840b081a1ba424583d11c020dc206fc03504aa041c081806f11be03fc12b875b099a0ecc191870b0816176c011846101bd095646f83a480d71d0414282a1058a2c6412a806b070e3e34040438791be3e341d2425582062b7c12e406b806a38ac58c825706461d6c26684cb11be0e1c0408aa11cb203fc083804f0096094c0b884eb00d608dc12a818508390e1e58c825706460e1c07f810700de125a283c2e3045e141a1c3c3871632095c152863f04ba038c56d8253046e113c171451395a61ec45844259861a315469a8cab1a0e36d40cc8258865f0cbc20544d789a6176a12cc02d09ad095e12c825689a337fc1e84227844e1404338873901750966009825889671dbc3d3842d0f49125e129870b1546125a24cc119155d125e068870b0816118414d4495892a30d40ce8be2892b067c0cc8c9889033df41e841bf838e06fa20ec41d0901113e206844f081512064d08a710026226c1bb830707be05a44e6446f8a960eea08ec0230233046408e446188420dd222cc8c7129214044a34451922a1f8415d88be889f113c20042b5856a0abc3f2444d901e205c1ea881485732a643e440a7814e1f2c15c82bf14d50ae615c88ee88730c3c1818974883b22644e34415989a06646524411831e3df21fec5c9033e3ee2198c3fd0fb20cc447643fd88b210e21f6c3fd137d0e9601a89d700f50e1e2f385dd0b3d0dde79f89c686cf0c1c4c6416f82de23721b2c8b311560f544584331857e241a18fc5331f2d0c6e459850111690c36386899b0a02238a0dfc1bf0349042e26e810a860309f458340d981b2218202bca7300ad036617e80d885db00c424b416183c20582108c1fb0421043618d810c85d3180c72f40d383d2034a16cc4e107d90ade21784988567088c2e942b185620f5c4fd843110550ac63b784310f550ab63ca89ad135d0a9e3c288fe854b005c402429f8e5a222a14cc097070d0a5e1618e8e84e3102c20684770801095622883b2848f0ecc1d2821988e60eda0efc017165905be10c816e83a7077c0e9420f848e0954159820f1201095647482b71365091e46b820f12e50916797851c84530af415d883883bf2aa415d82c11375074e4758905057e1f5a0d5c48b089e102a0d4c4110559047608e80d082df203415187fe82cf0534213416385da26620a3c44d081904d62c085a281fb2d6c3f88a6b127503562de811481730bd47ad40578fc6380c49e401380ae004c46280fd017206a4469816f064203540b188bf030a3a0205cc057002623143e4813511a6)) (q (ReplayFast.packedGroup 6 0x10c420c87b8884b188437d86a110c611c442944198c0a17a42f085270bda10ac4358dc10d1a0fdc1a883c712ca281c433440b9d4a219a200c0130eea1814221806110a50e362f085ed12c106d6437886708020e34436840b076221c430483db0eea01b41ef83c50f720d4443581e5085a129c76181b488170d0c433440190de219c50f877507b621944388343076321bc009886508b2219c200853706ea0d7442983b110d6004c3ba81e908563ebc37d86a108e2218a200c53700260d145428ee906f90ec656f887286bf14dc0748a851dd203041a3837c868b117429b8401071a0ec476c835f068a16ea200c25512c90f2e02d8090873f21c4009877483f301b4009895512a61fa44648951136207e2190c3210ddd08b6286822c8727171461d430980da01aa17fc4fd0ae10bf619a8fca846b020404840e3846e08d4071835885e709fc53b42f193921e6c1ec89c0803f006400f807c85bb12242e841f3934a0c0c45141ab83de14d20c0ca5b0a9625f20b9c06d00260b7206cc0d905e20bcc21241419e4e24f2095c199187101ce03989ba813714340a3407989a2125a039c9b707aa26f2036c12b0206026c0a08af7090a07cc0b9812b1cfe03fc03680731f1601e400985670286095c0d585a506450506095816b013607cc07f8f0703020342095c12b0137026c0818140859f116c0e5c1cb1b3e138c6ce41cb89ba13da0bbcc9d050636820a3c4e30a46387c70241418282024202bc0570395050646f837d0281047e08f886505fe24c20a0c09b1aee35b414287c3133a118208fc2fd0612224204dc09b023e073c07f8176823f026c0f98e17023e01cc04d814111be07cc3a08207050e102c26681731c4a3c940a281470932095a0e5c439072506ae257809f092d047e048809b8d7605ac04d81f31e0e15aa04dc6bb00f207cc04d834b1d4e0e7a04dc6bb11be102c167811f039610341e5809b076606aa04dc2c302d605a404d43cb8e821aea1cfc89b139a0c1c4d0409b91be102c1cf81f3002603fc04d870b01a2386c1e58ac085e72494179886286d31f1c12980e706d10ffe3c1894687f7139c4ee42f185e21092084cf0701a103f607e81088337066c236409b80e601b40f980ff04ae046c0688ac10802026c269821d09490f2e04d80da873f07cc1ff872115810b3e0c587d482a3054470742b989f20dc20a8c2cf057207b44e8837d02a201dc20c852085730b3c161840b073e1034239837d06ea054412b82b902da01c403b85390ada3ba40118e9307f6046c1e586f8873f0b3c205840d096a343c1be815104ae17341cf42cf86fa3e24167457980c205822b9cab11e650e7e0b6816b00ee06ac778839e8a433acc0f6852082cf00841fd81668893138419c4439887211222b6c021053212920e3c015003e071a2b0c327065235fa2afc801101d153e0388af08a8f1e9c21587a481e7079c78780f28a0f141c517453187ae10ac4f9436186c217ca06ac0d50d150c2e1108530860308f418042f586160bd2288c0b71dbd0d8e2c4836284a31444128453d8926206a0a4c2bd029114ae13f866481630a8405845298a5214ac3334415838e0d9a1b0c2bf1e8d071e1b084a88143071c0e780a085e30c2406c82f111090c2e17e82f1061626520cfc19f082914ee431886f10e206343ba44818902039a299c7730f29109606c896d084a2452128c2511c6110660b58077083114c62c9849c8a4301c41fa451380ee01c401140d58bbe0352283c02f145113ae6b18da90b2a16646d744c583d21dda25dca5f1b15108e15e82ab0f210d8e1b1842286bf0d7c29e83cc859f11f416744af9bda0f3c29e836e80cf056c03344a981c20f4a1b3c02301c2295a191c9c71392272c4d088f30ada27020cfc19d033e2fa2033c32300cd07262c88570838318b44ef41a5839207040d24163964a058c1b382d305f62c92072c9a713de0c1c45240e181c203920facdbb139106460fa82cc81f3078407c40a1814205320b1c1631355047e08f819081ab179c2f685f101a9125e7758ad101cd11f6161806a85732b441ba4229845226dc16082b888eb169c35a43c18b2a166462d4097812e0f02230c6c70b41117e40683030f7d1166437877507ae21a220fc41f119d10862868e84883f0f5c465439f81c603421c3c951129a0f5c3c5434d931e2a4a18fc4e50ea22b32154c40b08420aa215cc229101d024646f809083ef1d9c7c84091863e0df412e82b9012207dc7538ebb08fa168218fc26d01210b867c6825c858b23dc28c88fa85730ae404881f7095e11f404882b91d7e3ddc36341af835e097215cc09104ba09b612b821f8c323a2a10ac21504ad06de36e8786812305d42d281b7043e024414f88df06fa11646b9421f8b4a06dc0098091053e2ec47bb85be836f169404881b70cf507e64a68a9f0e460ba20afc967058a1e32082ceeb04ad02462d2809103f20414227826d0989041604888df03f204140af80e9043e09b646f82b8843f2ec46ba8d49198a01046c98f40820b087c2278105098a08941a6826c843f3d4c10f82e1171d0ae61be831e82bf057c12e40e78a7e039a0afc5a50122237c0fc82b9089e0414262815f06fa13143e98827044a02c41a6cc55047e341a10fc221043e2f3a170c225043e335a15cc1f901223ddc2a088df063e0ae20afcbeb02be) (q (ReplayFast.packedGroup 6 0xc7405386ef054201bc03a826b0046052406f80db044b089415d82c11325089640482bd100d036e06f8075054201b418e86ef014e09ac037802301b62c0c009833106320894301850105820af43c08a7b102216b42bd82e70dfe1c742a68519053d0b9e15e82c10a4e14b429782290fea0f4420a83990901089606f80db063a01b41f6831d00da0be414f40df80da0c7437780a700ea0a84135806f0046052406d80df1212089447241498292095a112c2ef11dd037e03a82a100da0c7437780a704d601bc01180db01be23c403686ef014e095c14f814905f223820a4c225045e09a42f685e905cd037e036831d01b6052414f40db82d2004c06d806d063a029c03a82a10dde09ac0378023013e040c46f80de863b0a842d242ad80da004c22641af80da06ba147c3e9055a0af415342258042005c11784a482b30a14147846481eb0664056407f833a04a2034c47d1c41002e07a800b1ada306a005c0f5007a34740058d111a86138403f8ba9044a320c0ac80690cd101fe07a874080fb01f4036807e81eb002c143406981e234b2005c0f519060c740348ba91a8a306c1208199068a347427285070cb2002c04580890d4a348466f8dcd09463af465f8d430486088c3154345807a0c7618e88df1a390cce01480f114c2190431e8df702023d9c092431d990603d460d81991a8a09e40348ba909ca34e40f8c15b0c3d03d646f8d1d1a8601a45d48c830052351407a823d19be2834227824314de32fa07acd4311be34742d484db01ea227c28686a519be3734506844f0486288465f40f58cc634b2034cd45158a00d407a823d0482081c66f8c1b0996024c2cb8e33020601a40c281d703461ea40b583ac83af1fe403540f58e82351446f8d1d1a8600d402d82a1158a09e40eb80a3020607c435786a90d2a387417480c3063a01a416e8d3f032603d218ec3ab1a5a194c69040f58b921e3c18a81b901ea12e2174c637054907c65248c8283af320c46f8d1d1a8613740eb87170412391a0ebcc83006a306c0cc8d43158a081c05684cb034a06fc0f882af046e29a40eb8298855f0d6403541f199be042c69641d781fe126a0c8c5df03210756018802f17e106e6272854b0ded03d607a89d8836b07bc03a8ab482cf139428341519bd2059c1f8414b9e3a3ab40ea413b899a13243e24115806a3eaa07bc38d063903760098150819701b412e40ad815a1ee4036825d01ba032c42940dd815a1ee425a813a819703dc43180dd015a1ee4036877505d20d2c437860d0ac6189414580cb10d2219c727846b12c903de43180ad0f720abc42e814b057a21ca06ec05b08162192056c86501ee21bc056885310c60aec433811501ba0fcc312842d08ba259443583f70686101208ac0f710de079408a8871015a21d442985ff10c60cd434f864b0576219417487750a760f6c0308743086210b443488731f9221aa06ec865022a21c405680f710de0ba41ea8869036a03746df8964822b045443982e915bd045607b813b00261dd443780ad10ea0454435813710a610c403082c116b904ee009886f05d221941d8845910ce0d1c0da81f106ce1c7c1a2411590ca004c07b886f05d204ec1d8845910ce0d1c0da835d0daa045209dc863057e03dc437843107e504560608344815b219407b886f05d2045443980ad10d604ec1af8013078a3dea09dc11510e6214c16080f710de181420081e509561bcc39a813b10e2140405d85d90aa104ee07b886f022a21cc302840103ca12ac37a864910a60b04009877500c206e475140ad90a60b0407b886f0c0a10040f2813b015a2a2c2808061073d04ee42982c101ee21bc30282e906be004c438850107aa04ea08ac8b905d2183c2008f07022a1604435833310be173c22e84190de61b5c20d83e503ad106620080f710de38b4431440181ee21bc1748431085a21cc435860f117216041f3cf0702290f7e01484df07431574088883a86bf1dd407b886f05d221941ed845910ce21c40da835f06890cd615d8324827704ec434835107bd03de12b80f71cae087c43840f790c603dc435801310e2182c42982bb12ee1a6c39a8f8d11aa21ca07bc3a110e203dc43988651f1a1dd4174831d10d20f6406788630c160cd21d0c0f710e60ba430b855281ef03dc438834b93fa219a19ac9d310a503de07b8866863b0d7419a83a107a503de43182bf12ee078c4328b15069611e419a877501ee21a2174c86508860ba418e806d07ce21c425a845910de21a420c877487cf0ba42f083e71ca621ba1f3c44305d20c74434806d0eea0f6420c431d8bda3b5c18e42e98f720ba42f08b1510cd0ba6221886f08620ba44388537080221a2174c2e90eea0f6c20c842485d307940098b1910e221cc429843105d22c1443442e98c120f5473182e8863b21ac2498527077214dc29f887110b60c7421c886f0c1211c41ed88670eea01b406e87b9163221cc429857b0a020b047e783e702761cec39983510db21bfc79a89d5088221b2238c871088615ec21584250eea01b43dc8a9f0de6214c39a8501058202ea221cb1910e510e62f084391cee1dd221cc5370a7e17e21c6c35d0719109621c81e110d214fc42d853710e2180c2128a9e88731ee439b886f0f7221a429f885b0a6e21c430185ed03d2219476b886b08561884212c63110a510660f480cf084a) (ReplayFast.packedGroup 6 0xdc03e4123864e138c2bb87270e5e1c0410480051599045e1938051089e3c1c00385c509c609e42d48093099608dc0348b7309e2045c091850b16fa1a1c5c086d31c6e1122091c1ff064e053a08bc00716fe15dc08b87010e4d01a6506824b02063b340c281d70bae068c1c44051847a04ac2d484c90246237c01c800709c60a1413c8a6318ce31ac2e281ff0aba0c9c0288b7502060ba403480c118ba13c40a48c6d0a16053e263870500e50526261810307561ff40544051800e0a14633855d03fe171446f8c6b025616a426481230072138c13c802b04ae2bec1218c7300a2015619384e30a2e227c35286ab0cce1c1417f40518056298c1598c5d00aa01443d48e6918da142c18f412b847a09045ee4123847a31d208ec23d172904665c28ba717b20bb45e0411387aa2a7a083c2c11dfd03fe11d80ac81db26c4009838681cf04442ae883c81c70a0c088855d0d59037e08982830e26299a06dc1e30669014602881b281af0cac2b040d183d6127c347806d098900361ed800c8157137c0e4404b83da069a003c04b18ca237c64f8007170e02ac65984e506821a946e68257151232c2025ccb3089e31e428680ab11be327c272804b196102ae46f8c9f0056001c5c3404b995208f43314007996232cc003854b1951001e0038cb30096251c12083dd17e1012e003803704b9001e01a8cb3196213742a0804b11be327c3ad84cb150602ac63c8e33089e319427880b91926088435183bd03aa1c1c5068dcd0486001a05cc013053208dc035807102da05ac2ba40ab815632cc65884dd0a8208f47a7870f0ce6096433740ab996632c426e854111be327c286823d1e95012e01a80131fa601f4025804903be007c040875b099602a411b80e301661182029c7c701ce014c1b440a984ba095c29c825281430bd4050897512360bac4b740a18b8202e417c830512d901d61e68251079d01ce273857680df04ac64e4037861200da023c19f015900de01b82870e8100de06d807300da040c08380ff00de01d40748047006e028406f81650152021401181191496022455240a9815203440558c271846152c61440d19a8e35342a58d4a815302a40688cc31ace351c27580d681a302ac6a68ce11a9633046a481cb1a9e042c2788591154d02ae13a8ed28153309c5f98c1d056a035a050c04700de02840e2883706e1028603a806f01fe041c78381190046011c08180db16060d7405480a11e0e041c07f80ab04ee13343ad40ab845e095a054c0d10a4a02a458182b9053902a613b834f09a615942138370808f011c06d80730206041c07f806f00ea03a405480ab184502a607680a91ad103b607f810701be02a46ac850b11be35ac6a38c89048217140a340df8472027c08e40ab984e307c5258c2917e6152c08c83bb0046027c61040a98206041c07f80e91e0e081c46f811909b6008c042809f076602a46138c1f18522fcc2378c208153004c07480a9015635546a585851ab902a66a68c91033202a2055c54b0482254a023c073020603a40238ced184e35e46bd85c509c6249c0168c8e808f040c039816501d2036c06f8047183e30046148bf309de13742a58f4f0e1e1c5c3888de50d9a375410083e30a0610ac6124047820601cc0b280e901b6037c0238cef19c6152c1f083fd19ca33ac63480730206004c0748199036a0b6445983a719c1011e036810300e6059407480ff020e036c06f806f00ea004c04480ed1aae2b546638329008e143c08c8d5f0046027409180ab08aa18ec6f28dcd0402103c14d8289042606d46488113033235bc2b481830b4a0c6a091c02d192103b604484dd0a96143408581810e1e1c5c3888de50c863754055802d18c2321c27882010a0610ac64540df9ad2330c6a88c231ace339c26e81fb09e20ca4023823f0112143406f80ab124e115431d86451bca199c357820107d632247238d610bc6100c6a340df805a322206dc0130f621694036810300de041c127821700e603fc03a8e2b01b6059406f88df0766048c70881b101da133c1ba412382320a4c2fb802281db0f4c1c8838f09f609bc07684d881bf01b4081807302ca036c2d2806f049e083402d801303f223244a989550e9a0f143a9822681b701cc08180db1cfe3aec0b280ad08f2255c183893281b7041c753407380da0c7414f814f063a0524039807500de03fc08380db030e037a039c31d01b6004c3d881490312053c1608123020639fc00980730ae506260a4814f00da01d403780ff020e040c18e80db01be093c19083d3070a13ec0c38ae7114239ec419418785820b4c446414f824601b403a806f01fe041c18e80db01be053c3dd82f7053d053e0368107063a036c037807515ce1bbc07f832101a2113c555829f030e01b403a806f01fe041c081831d01b6037c09180130662052440c86ef06422b9c0688aab089e053c408857b0312204c2d9850114f6180c18c82290a5a14f437f82ad0e3a39842a685190f0106260c48832830f1444419414980da0c7414f831d024601d403780ff020e040c06d80df05ee0fd442a412380da0c7403a806f01b60a7c08380ff05d6037e036812301be239447082bf0f9d037e03680a700261bbc134852501bd048e03680a70dde0c8411282690292008c08d81870245052603680a70dde09a4009818b01bf1ec416f40db80da)))) (q (q (ReplayFast.packedGroup 6 0x4a40cc8c16808b344c5d08d250806037c6914001850a002c0018049000a09e404d8001008a34a469285c51f4901160058e050d561c1422d803101d616342e28045139a15042a5847b03ea34d4036845081d7002c031c5c51c71000670286ab0dc21c1435786390cae00c46a08ba71a5634dc2c8815b1f1e10ec00084bf00c60f6c1b640af8a960112039c5c51c7200c472386ab0e0a01cc260831f0c06155c2ac86a91c3a051c11e86af0cae043c3758695033a119c30f846d086202bc2a58545157a24ba057c505153e0b6c188409b866e026a045c69105e50166120850b0116240c75683c88007000c02c809b80920df202cc3430007012404d800300b2237c5e140598006026c0e580591b1e36c46f08c531c96071202cc0590136000c46f8d9e80b3237c04d80030cee01640248da10b92152c6cd8461017a11fc05787a10f3a03c41c983ab04b502be02480bd0006026c6d080af187609040788788815f343c001809b050a002c0d085a914da132c2cb8cff03123cea02cc0030136072c4548059129623ec0c48223089e333a02ccde11c9500262c8815b13e20b24414400391be0014004802902c6075426f809b03960a1413c85c500060e8468940038006058c2e2809b0012075426f81cb000a0a1413c854b00b202bc25c851b047a142466d8a27089e090c1598cba815f1c5c32a809b050a001400481cb03aa09e40b180590252056c68a40598b8a0f7a001c1630b8a0014004802903aa137c04d81cb050a09e400183a1181d000e1d9802909be09e42e28a7f0482052c02c8ae11a2633d4088855d03021a14340867f0caa190c3498e1d0e4e049400180af06260c5425c857102aa055c075808705ae182c2a1858f1bad060617982d31bfd01662a5871914c100260b181d509be026c0e58049000a0a1413c88df17722e7c2e2854b0012075c387867f05e60b4c16a818114f2012404d81d509be058c46f85c51772152c13c8285000a072c00481d70e1e11745cf855d03fe028c1d58059176e13c419588ba83af12e428d82410a162d9c1d58bb680132e7c2ae81110b8a0edc1d78bbd012a1b4c1d083010e4e1cac00481811c3a2bbc38041b1974629946f08b6282c7237c0eb85c10136072c0248005050a09e45e08d1b0b8e00a408881b1090a04b4326867f05e60b4c0b141d783aa137c04d81cb00920014142827911be2f0468d80290741075604d81d511be36720eac09b0092075446f8bbe83ab001401484e303960a1413c81d503ae34a20eac0050052138c04d81cb050a09e40ea81d78b8a0e820eac02909c634642e2867706a634c42018d351a7612845858e831151026e0e58049000a0a1413c82a10062116c0ea8e050d5e1aac32b8705052a287404d8ba51a822af469481f10b8a15dc1d280450ab2155c301859d0a8a10fa04dc285000a07540e58e050d5e195c14a827908b6012404d8ba703e234da04dc00503aa072c70286af0cae0a543548e1d0d561c1422d833700920a1413c85c5028e15dc1d282410982288c2a0854b0a0230545d0809b05ba0b120eac45b000a072c1428279030e002a046c23d05aa023411641cb832619dc230409b800a227c35587050d5e195c352867f050a09e405c8d2b01363374766844f141a03a465e82430c65072611186de808b011418f40d78b22093202cc2cf00922ef45dc8bc1177e2d9c5c583ab0a96171402c8bb7176a035c28584ef0cce1c3c28d41c5848202b20dac1ff06d60e842ae8009005215dc5e08bb7177e1c14180850b172a131c278844f171506ce2ae8e4c834f365c6d08c3b178609040d3409b8b8a08f4180809b1a2506c619d8d98834f056c199419f82b621020a3c5c509c62ce2055c0ab0982051a0c7c199005a04442ae82d50ec204b20c1c30101c6361205cc4e7022215747b140b380da0bc425a8fd0809301ac01a82070996237c23e8e2b00da05ac78381830092063c7198299046e02e415780b30b41063e0c182570a72129406e801e8093060c46f80dd009102e67838e330171062e01a804f071601ee01b807a831333fc11e8da08093004c01a8207099611f4715807d0102012478385d7015229a40598ad6830f04443684183861209720c0cb95173a0bb45c8405187f61d72002c8df00a2001c1428279195a32046578c9d059e15742c88f170f9a1c9c002802f0cfe099c5f78dd305a631dc0a7ca190b5102ae27185771c6e0cf2028c051029e001c2e284e304f239ac2bb405191be326c00385c511be325c0a7805104f202ac3958e1d0972152c64a41659efa063c6ff414f800e171402884e3050a09e4260855d0a461c5438283a518fa164463f41498ce619fc2ae86da822f00e4734406989c609142bb40558a2a10442cb405180a2001c271828504f209042e288df1e0e113c02a8c6317c631ec50685a90aba090c64d84cb0b2e01a45bd8a211c2619b202ac051089e3c1c1208007050a01542ae8bdf18be28342d4824318fe132c2cb806914de2dda02ac051089e3c1c00385c50482138c1428279022e2f7c62f8a0d0b5207ec1218c7f0996165c0348b7700aa0aca091c5771c6e227a08bc117000e171427182790aee1cbc1048f48822f090402881171e0e2e0c5f6810305d216a40348678822f01442278f07000e17141208279022e2d845ed803509e2048c00e82990257) (q (ReplayFast.packedGroup 6 0x223c056819702810236419829712f5022e13d827d000d01fe1bb80131fa101d60f281d9116101ce7838097130d01be78381ed082d00b6016842080d3050c358406783da0fd2032c2830b8a02aa01ec00100790156120890280a3000414340499dd6065403a404580560722021c11f122e25c4181887c805300046b6402586c2157c41c4011946228da005c6151d1500260058011030a002427980011ada08140d28a8d027602a2008c0011ada30e400081770022346c3988da11b22156c64e8d9d146619543978f8f1b2900460bb800919fa000416a8d6d122608ec61c400b801233f40008d6d187201bc07f40099b2a00046b68d9d089e1d041018ccd17823274037802502ee01041118066800b00043a0400389ce3e6a000c00100921574002800b0052000c13c80090086138c2e2805500e601140288011074215dc0c98727015e19fc3678cf905e60bdc03280690a1233cc31780950e0610f46fc8cf680cb152c67a40118b8a138c2ae823d05aa143417981490d021c3c39386750a3a15c411684fd002214aa022c065008901ce2e284e3033a0e82032c04900861714000855d000a09e402840458092010c2e284e300021574002827900ca0bcc33f804480cb0154004800105a60b540a78cfa80ab37840044043801237840048039009200040018005059e0154021808500ca0bcc34286550769019600080490aba001413c805105f60bb2021c049000a002c0148001022207fc13c804300ca0104039867f04ca0bcc14482d500fe0b4c0a7407f9a022b4465c40738d4a3812032c327022207fc30d86270c9a1c9c34180b880870c9c0218ece80ab0014024800100120194179867f059e002c001827900a9019600082d305aa053c67e40558072157401481110c9a1c9c09685770326067418780af1b3233f4734818280130004024855d000a002c014811103fe000c13c88df059e002402a819900e636740c7812d19fa19346f280651b020ca402184ef1ee62a4433383b907020a446c24065800a0664005802904f20004088812d0c9e040402481b305122b446c68ccd01e20104111806480e701540cc818680ab157401481111eca30e2004c0490b8a237c1678001000a09e400480730b8a15740288c36801301242e288df059e00042ae800504f2002402a80510602300a02ac5c500e5002646f82cf001209e4002804904821714000819901160b4c1b5855d001600a408881ff00060a140b2844f0462090c02a804109e2088c31587590cd6084437e808511b5015602c8cc88013012446f82cf00020014005800304f20a842e2855d005204440ff83a101ce15dc091849502aa1c9c3958a4f149a19fc70e826505e60b5c17b805518660024617832b0a1623e433385490a5213b4278828c80ab1b3c2ae81ff065a0e5c78c843d1efa30bc28588f90cce152429484f10b0d012602a804911be365a024c05500fe237c6cf8049000a09e46c7837d0a96023461d8199034d023602a8f07000a002c0ad807f00060124142808d031202bc4c0814f1bf605ca046c7e7128e01b416484b51aee3a4406287710aa901fe02a88df1b410156002800b0002044413c8055033e36da02ac00500060004005827909ca00a408886d1067e0d040c9819d0332056c3528db318b219cc01c80af1a1602347348da6808b1c9c2bb400b80020124002827900162f642ae804517360b54179867f0e4e2f447c78bd6808b01240058003000a0a1402a8119008a2f5a02ac193033202bc5b74045808a0004024800b17b21574002827909d2100c2d48bcb17a22dbc5198e2f1f1d0116024800b000a0a145e9819d11be0462005c001000601240028279001601142ae84e30b8a014402a807f00e62d9a03fc5c50806174449681ad116d015613c8005008a00042ae85c500a2002c001804900aa064c0ce80af00fe100c1808b9880ff01fc5de40518062014203fc0af172a04740718117176d01560228001000a0bb46f085c509c600040018049000a0a1413c8301172a01540da40458016001400081110006012413c807f1bc22f0c272809b032606745ea80af173a391c35286a90ce6387471f8044815f00e4063409b9786139408882790da101fe5b881990136100c03f8bc2813717445ea81ad0b9222da03fc4e50da101ce01681990741002e46f800a808b045c5e2400b80920a140ee80050002044413c82cf001617145e1803106821b4435282fb14f9002e024828503ba00140008111000609e40058bc3179a00c41a086d10d4a1aa433f86cf1c3a099c7b082d505ee10f45ce8a1b1efa2f12005c049050a0774000800504f20c042bb87090e5e0b4c1048e0517762e54532814f16cd00262258f7c80030a140028049000600042e8827900160024150804511be002c68b8d191a26171c2a589cd01ba284a022c4e3008a01cc69d40458062138c1a086ab0e0a171403980af1a4d00266a08ba71a7a34dc2e3859102b60e94717807e80030a140058049000a09e400080091a3635045d3840309be00a469980d71a6d00260008009050a002c0028d15080634bc5328de118310026142800b000a01240008009173e100c0d84009850a002c2e280050092000402280df0136002c68c837d0a96164400481691ed211ac25b89ec813700140ad8285001609e42018d310b220e9439786551bc2) (ReplayFast.packedGroup 6 0x1b47e940c982ea2144019869c80fb070444f407b80f601f205dc0351306013409540b581a2076c44a40af8902092424b40ad87961acc5d8409784661324796409382b62fa2043c1b708461e1c3cc82a30f2501d61d9800c80c3308c6738d691a8e02240b3405f9912017c46f8c8480bf324402f854b191d017e03a8be100c231a419b805f191d018603a8be1010e2de464884e50a1a024c28f870f0ce6324428684e5066e16a42648c8f00c2198c74682431bbd021e0438093847a3242043cc8f09c2227c3548e1d1e9e324203acc8f19223dc43548e1d021631a419b844f00c332142a584e118c213c40308be1145e1a9c6ea8503000e16446454061990a017c63480070b8a08f40dc405f992200e4642854b09ba024c2278c6100be040c2d484c31dd2132c0c98e330b2e001c0c28729015e062c0d180490b8a32341d787c1067210f4229405f96f210740e4405d8cba3a2202ac2871ad900961eb8024807f005400e821515c50036006805500ba004c3bd805f0f7e078401f88ad085e215c0308e890cb61a6c7ac889280bf01740068075007e22b4009877b1126017c458805507e60f5c45584ff0d361b5c422845d04ae104c1a884091e3501d602e803f115a0034215810e80bb00fc456800d00ba10bc21587bf1162017e25880d280bb00342c68857063622cc02a803f115a15ec05d873d0d42224c02a89d912ee032c3bd405591262814006403f9136003402a877b00ba22c4449803f0f7e0afc2188505031a0f5c45988ab00be01d4441405f86ba2db40e7805e80eb01543bd805d1162224c006803f0f7e14141eb88ab06ba3eec34d865b0eca016c1bd405f8b161d1202ec6b701a50156009805500ba17841e283651d7e034a02ec055002639dc1b283c50bd2003403687bf116210c403a88b30c0601747d7845d1126172c064405d80da1efc00686fb0d423eec4494055801a004c459860300da1efc02a88b1153e1bec35080b510ad015602a8013116603dc75f88ab116e14b42fe80ac80ab01b43df80131166003439286a1108e224a006c8b501b6127c02a8087012e01743df842d115a226c006803701c6035c2c082a1096e017c312889281c716041a484b705520de206bc2fd06c9003642b80550ef601743df80870542018400680d71125003602e87bf00c2036c02a88b307b622d404b842d115a160444d849f00ea3e84736888307ca0fdc07c88af10ee003429f80e3116d032e03687be812f036c04382a11126211422e803d0819021e2d288b480bf1174231809707ee0d8c2dd405d8196015602a88ab153a22d202ac0130ef6033c06d83d70772224c306831703d222d43aa875710ae274c3df889b007e22b4074805b00ba017c08884ff0c4a039c34d869f0d120e6c43f8175058e220c09e857f1e12371c130813900aa088c12f888902f6021c311862702fe37dc16f8445024e0a44651411185420a8c7c98583110503a645a80cf01b60f5c18e856281b722d406d8f8701a702b406988b681b722d417088b081af1dec459860b1156035c14540d3860a224a064c1e3057e3d0c34f861d116210c408984a714120adc44d88ab115a0d741fb83f8816b036c449403f912601b43bd803f00b602d442b88830d7e162c7d08351115603a413182a1057a22cc7c988b4807f224c06988b5019200fa069c893140a181c2c6806d0ef6079c192869f0d8204441a8835d01a622ac2d788b28223181c036877b03ce0c9434f861d022222c40a2868d15e603244598acf08ba225c23140b580da1dec02d807710ae0a8c07488ab1dae0d742f680b50951032625a88b102ea3a446bb82a11126045c0648624822f01b43bd814507ae39e445540c9896a38a40a2845d1d52032423140d3916a181c036877b03ce0c9434f86c10c3a0444458835106ba22ac07483c301a6016c1bf845d1aee045c1aa8462822f016c0ba8e290193184406e83490191044625a80ca807f22cc09789e106a201b43bd814511620444455803f113504461ed81e70c16033c29685af061a0f1c36186a113b20a842e48135116d03a60f380cf01d20a2c3a189cf0baa191c45a86bd1d622782074c3b901d2035c1eb810f896a22c2086c1bd109d040608180908037006c0864055803606ea01dc14300dd00ae2f7801306b5006e5288a3d003628fc1f786cf0e4e299c01d401b8202006c2018a7e8037040402a8a5314a228f400d8a390056138c08783410d4a379c1c181171481043e271819300760a0c0f88a3a803701545298039020228f452884e3092200ec0878a3f0222064c0d181a10bd617141b58a1d0242008c00d80931482296411e8af4822300e470286a51bce0e0c7348a40821f00c45874101947a294452e810114fe119c37586ab1c0a00ea080c0551bc2294a02aca3d14a2043c52e803b0b86040453f83a90b86123c0cd86eb0e2a1bb439786d309820152087ca3d14a228ec0888a7f021e29ea088c111080628fa088c11111be29fa088c02f161d043e249848f0b2210cc3d78448820312442478f9f08d103fe03b869c81e320cc0b785831f2502e60e680b881d7005400e854e81cf079c7da40e38c1e22e41f340df828a1ac206bc77b11560f6445940c79e0e175a062cf070f5102e67838170801f3c1c00740af9e0e0e22055cf070919026e783811a812f3b9c1fb8456812b))) (q (ReplayFast.packedGroup 6 0x28b435a800b00e612d4373840c803f3ddc039853700da01dc25a81c702da05ac011859b015601bc04d801e80e7025c082406d91be01ae041837c804b079c01240138026057a034c01301c1019600980b480c7004c1474061802614ca02cc013010d014600983e8809f004c153404b802612ca023c0130561010e00981da8067004c12e403180261dfa015c0130f4d009e00987a4804b004c3be401d80261e5200dc7ad002700747bb80130062006c01284791d76006a012c9a1004a2734182893e804b3afc00dc01b004a009c1ea801b00fe00cc44e80130036268c181802a804f006c012802b0036009403f803303e500960138001003a00943648042806f1d0400e825d0002006201ac485007500ce00e80bc806309744d383ff128e00c40c282eb132d00c607d89c900621214072403189062722014c343048d006e013801d00da000446f801b0595009e048801d8612169446f8103004e0edc23c801c804f00dc479806d006e004c4e480e31396041c1df8ebf003b237c01b806d0026040c00e82570eb6062c2658eeb048e0c8a00dc06d0036009c6b68f29053a3da40d58056803701b4014801b1ada113c053857300c2017a00dc0290ff61d8c00d80a1089e0b92014c06d004f029401480fd03de009c02b402580520402005c00b0e8100567df82568017004c00580df054a00d403d814d009e00c2005c0190066004c0058025008e0052024c0b105560af44bf404780ee07b43a48072808b00e4556403f84ea391a012c019001600cc51680ff0096121c0098257015208bc1a6400b803200e473a826d0b4a20b42d280250e8e177c0054025815a00642d2803304da004c01f80031cea02fc32f8025016e2b8a01fc0ad0b4a09b4009828f0005002e0568013006a002a019c0bb00d238aa008cd0d18b608fc008401f8916101a00cc01f002600cc00c81df0192030200fc013007e00d4065801f00a2095a01fc035007e010400981df11be081c2658049048d01061368013007614dc074403f8026045201dc07f000500be001874700fd00660098080802b28b4054400b814e1bbc152803e800700e412b85410032090c46f8009005e011c03180050006002c22785730081002e00c88df0012090c0238063000a0004001800b0a7211ac2a0803b008a00545e480dd0add00ee5c68cd500b2227a001c009007615045e380030566113c669406391be002401d8019005e090c2a083410d4a1aa43398e1d00c6113c03287b51c0e3412032c06311be002401d8019005e0d043538dd50d4a19cc6b48a550032113c6818089008e237c004803b0486150428184bd0ae608aa031c8df001200ec00c802f008e0d043538dd500c636c46b4830b19a5018e46f8091001200ec00c802f008e0d043548e1d0d4e375435286730016197c12185410f6a018c04683b300ca34141858cb680cb1d0401a809f007e09040fb40639c0e35aa023c8df0012150400c80471b5901663548e1d1c0d011e19e86a91c3a381c6d74041884231bc0328d048033314c023801914020104628806317d1011e00c8c2305022fa200cc001189e011c0208005040a080c5f48c5316d2133400c805903a20a241398c1480b30104702807d0d4a2fec33f815904ca3052023cc4b008e308c0ae8be8808f054c049806b16d1010646f8c30807713940bc4027812a250200dc057030a028200ac0d316d1002600d8c31001200541ee8bb8802b00541e5401b9b1a325400a8241014600ec0238d8b1b1e171424380c31b1100560008d8d1ada080c1028c951b1e30c400b84cb002a011c02c8a650076360c6c384850e0500560008d6d186209046c64009807230c46c682410012363c0028bb9192a362c00a8ccb0446000414188be802b002400082050992080c00a8c951b1e00145dc8d8b1b1a0a8401c8c31089e3dbc10d8cf51a26087c11f808b1e6e1792004cd8d1b1e00e461882410b8a197c7c98a97097625aa001c027054200246818dad194e36c40fe80890036334c0ac8d2b04fe000a00dce050d4e37543528dcd064e009c1118041144201f424e84ad0c36033400d40d3800a09045e340c38b2216944b5401d803a005c03d406180c2066461140b193120a8c4db40a580020b42023c1ad008d025606c85b900ad01360528a9a8063197c21440118022032c66c8005012900466dc804d017633646db88df1b42001c018801100d635f204acdb900aa16946be822101cd01366dc80051afa1d04047822119b201347ca408f80aa16940734067812a070c02b404b80da07b407580d3009600e412e40559dfa02c405640518a721292026c05500a21d6c26480350072013471080bb04d2019c54b809480ab0004048403b848203d201cc0130072035c061808f152a2ba46b6800100aa16a405484c9043a00ec1528090807f00fc55d40d791be01546b680010072004c06b809101b6020e0c5837480ab2a5c01c80130182023c3a780831ada000402a85a90152132410e82690129034e00080d2812f0dcc04b40258ed200940d440e9806a3ec2073c0e710b2234418188ee81cf23bc4688f0b060a2422071c80d01ce038c41a40e78fd23c2c22f40e3860a1fa2046c08d041d03862a387aa81b702440198235165e035e05b869c8023138400840d3806a0242011c0e1004637b404e8108803703bc00d40cb8176) (q (ReplayFast.packedGroup 5 0xc035800080070014000801d001a0ecc00a82190f8203747c480e7059e1504752807700e20dd400f808f002e00841ca801900060024056805f007e1aa470e80079c3227e2001c0011c5203540028ea5003a0ecc06e808f01ce007c00a82190f82150400185950b32001c7288d0d002200b200cc0050002005426b8ec080070004002801d0766005410c87c10006074c01840178002197c00a81510df1003e0008003002a239c02c83d70091003600083430009002e017800480030034000800a801b0064048400b952e002c7c480a5001e015a005c03701210016005803d002e00147c48257014a000c1be83d10165002e01480150006005c00e88df001a0c5c048805b04da002c03a80230036038c078801304ea009c30980510c0e3d6401a89f700561d7c067816101e604cc098804c806b011c0564027803603c4071809104da002c011805b001a00d4025802b00ba009a01ac01b01e2038c048826d0016008c02d800d00520054001803509fe0f5c34d89f30cb610b47444035803603c4071809104da002c011801d002e237c03a8029002a000c027800d062e27dc4ff81370af23d642fa805080370244136800b0046007400b88df00ea00340148015000617d403b807100c601440098f5904ea1a7c34b8375015a0ce435286ab1bce1b8400d806909ea14c42358307141d006e0a9865f001a0054001840f1b8205446ad843507ca0214250803507ae0c1c54b801a806b27d40be8446804b010c289401791be005c197839c802f009400a8537006a000410282030cbe2b7c2658017014a0e8c12b8eeb1ab6014a01ac015005301040484025852200540208091002a14dc0008a9d05a211ac01284608027237c04880098052002401b8d4b1a9e00cc13680150bea01140098591015900a60048037003a30746a6875b006609b400a8029048203b2014c4cb0766027c014401d807200ca006c01d006a39fc00689b4806b1adc00e400d801a0c3c499401d803a26844d7803b0069010e04c80c6807726b400a8060806b000c0194031883e00c2012c03b004a06bc54e80348077003c01281af005e00ec161825708ee02ba017c4850049003e0128485004a07b4032802f0342003c021813f028a0dbc26484d3041609c2021c043005f00dc0d28a0b035e00ec0128475037e069403281af03da135405c802f06ae1f1c0c84065859a06bc01d853700ca06941e940658286010e0d7803b004a166c0624025807206b2011c04301a20094032401f856a0f044ed40159f6e00547bb801f000a14dc0e3806d00ee0d9c516810d16da0dcc32f8d0f04ae389474a82e300f1007e7bb806d003e) (ReplayFast.packedGroup 2 0x660074002800104aa00144fe8003000a0074000800d0766002c00a8f8904321f040048ea500ee01c41ba801700420274012800700ce003a003c001000a00741d98153002a08643e085410026017c0568275007e1aac35486e11c3a0064207843700aa001c00f4009800200340354003801a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok21511 : (runProg 6 (evenMask 217) (s21511,get4 s21511 0) p21511).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H2 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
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
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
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
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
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
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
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
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2466 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2519 := (m.upC 48 0 [52, 32] (by decide))
  have Z2522 := (m.upC 48 0 [56, 16] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2528 := (m.upC 48 1 [49, 32] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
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
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4009 := (m.poolC true [7, 35] [16] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4121 := (m.poolC true [13, 19] [16] 0 0 (by decide))
  have Z4153 := (m.poolC true [13, 37] [16] 0 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4191 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4217 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4565 := (m.poolC true [35, 42] [16] 0 0 (by decide))
  have Z4605 := (m.poolC true [37, 47] [16] 0 0 (by decide))
  have Z4613 := (m.poolC true [37, 59] [16] 0 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4637 := (m.poolC true [38, 55] [16] 0 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6061 := (m.poolC false [5, 33] [30] 0 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6437 := (m.poolC false [24, 51] [30] 0 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6443 := (m.poolC false [24, 53] [46] 0 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6473 := (m.poolC false [27, 43] [30] 0 0 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6475 := (m.poolC false [27, 43] [46] 0 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6541 := (m.poolC false [33, 39] [30] 0 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 24, 43] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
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
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [24, 40, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h30 h36 h38 h74 h82 h84 h86 h88 h96 h104 h106 h108 h116 h118 h122
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u94 := (R u30 Z1500 30)
  have u42 := (R u106 Z2136 106)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u81 := (R u113 (R u82 (R u65 Z847 65) 82) 113)
  have good : Claims4 f s21511 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4983,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u82 Z910 82),(R Z5804 u38 38),(R u82 Z910 82),(R u82 Z910 82)⟩,⟨Z2135,Z6934,Z2135,Z2135⟩,(R u63 Z3268 63)⟩,⟨⟨(R Z192 u84 84),Z5114,(R Z192 u84 84),(R Z192 u84 84)⟩,⟨Z1304,(R (R Z6164 u74 74) u118 118),Z1304,Z1304⟩,⟨Z2390,(R (R Z7105 u74 74) u118 118),Z2390,Z2390⟩,Z3557⟩,⟨⟨Z390,(R (R Z5283 u38 38) u84 84),Z390,Z390⟩,⟨(R u30 Z1513 30),Z6580,(R u30 Z1513 30),(R u30 Z1513 30)⟩,⟨Z2665,(R Z7459 u118 118),Z2665,Z2665⟩,Z3771⟩,⟨⟨(R u79 Z645 79),(R Z5604 u96 96),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1887,(R Z6744 u74 74),Z1887,Z1887⟩,⟨(R u127 Z3050 127),(R Z7739 u118 118),(R u127 Z3050 127),(R u127 Z3050 127)⟩,(R Z4771 u84 84)⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z5015 u36 36),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z979,Z5855,Z979,Z979⟩,⟨Z2230,Z6974,Z2230,Z2230⟩,Z3320⟩,⟨⟨Z244,(R Z5152 u36 36),Z244,Z244⟩,⟨Z1394,(R Z6288 u118 118),Z1394,Z1394⟩,⟨Z2465,(R (R Z7143 u74 74) u118 118),Z2465,Z2465⟩,Z3619⟩,⟨⟨(R u65 Z452 65),(R Z5350 u86 86),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z6631 u104 104),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R Z2777 u38 38),(R Z7611 u122 122),(R Z2777 u38 38),(R Z2777 u38 38)⟩,Z3830⟩,⟨⟨Z706,(R (R (R Z5708 u36 36) u38 38) u96 96),Z706,Z706⟩,⟨Z1920,(R Z6811 u104 104),Z1920,Z1920⟩,⟨(R (R Z3119 u116 116) u122 122),(R (R Z7768 u118 118) u122 122),(R (R Z3119 u116 116) u122 122),(R (R Z3119 u116 116) u122 122)⟩,(R Z4865 u36 36)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z5046,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u30 Z1096 30),(R Z6023 u118 118),(R u30 Z1096 30),(R u30 Z1096 30)⟩,⟨Z2301,(R Z7007 u118 118),Z2301,Z2301⟩,Z3376⟩,⟨⟨(R Z294 u86 86),(R (R Z5195 u84 84) u86 86),(R Z294 u86 86),(R Z294 u86 86)⟩,⟨Z1414,(R Z6443 u118 118),Z1414,Z1414⟩,⟨(R u49 Z2518 49),Z7333,(R u49 Z2518 49),(R u49 Z2518 49)⟩,Z3686⟩,⟨⟨(R u79 Z543 79),(R (R Z5374 u36 36) u86 86),(R u79 Z543 79),(R u79 Z543 79)⟩,⟨(R (R Z1737 u38 38) u42 42),(R Z6668 u118 118),(R (R Z1737 u38 38) u42 42),(R (R Z1737 u38 38) u42 42)⟩,⟨Z2859,(R (R Z7630 u116 116) u118 118),Z2859,Z2859⟩,Z3868⟩,⟨⟨(R u79 Z744 79),(R (R Z5753 u36 36) u38 38),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1990,(R Z6846 u118 118),Z1990,Z1990⟩,Z3177,Z4916⟩⟩,⟨⟨⟨Z158,(R Z5076 u86 86),Z158,Z158⟩,⟨Z1236,(R Z6108 u74 74),Z1236,Z1236⟩,⟨Z2352,(R Z7056 u74 74),Z2352,Z2352⟩,Z3460⟩,⟨⟨(R u79 Z341 79),(R (R Z5247 u84 84) u96 96),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R Z1495 u94 94),(R Z6541 u104 104),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u49 Z2544 49),Z7424,(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3729⟩,⟨⟨Z586,(R Z5406 u86 86),Z586,Z586⟩,⟨Z1798,(R Z6713 u74 74),Z1798,Z1798⟩,⟨(R u49 Z2929 49),(R Z7667 u104 104),(R u49 Z2929 49),(R u49 Z2929 49)⟩,(R Z4613 u38 38)⟩,⟨⟨(R u15 Z763 15),(R Z5779 u36 36),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R (R Z2053 u36 36) u38 38),(R Z6889 u74 74),(R (R Z2053 u36 36) u38 38),(R (R Z2053 u36 36) u38 38)⟩,(R u127 Z3250 127),(R Z4938 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z5000,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R (R u82 (R Z914 u81 81) 82) u84 84),(R Z5810 u38 38),(R (R u82 (R Z914 u81 81) 82) u84 84),(R (R u82 (R Z914 u81 81) 82) u84 84)⟩,⟨(R (R (R u106 (R Z2185 u74 74) 106) u108 108) u122 122),(R Z6941 u108 108),(R (R (R u106 (R Z2185 u74 74) 106) u108 108) u122 122),(R (R (R u106 (R Z2185 u74 74) 106) u108 108) u122 122)⟩,(R u63 Z3272 63)⟩,⟨⟨(R u1 Z200 1),(R Z5129 u38 38),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1341,Z6236,Z1341,Z1341⟩,⟨Z2394,(R (R Z7111 u74 74) u104 104),Z2394,Z2394⟩,Z3575⟩,⟨⟨(R Z401 u104 104),(R Z5312 u84 84),(R Z401 u104 104),(R Z401 u104 104)⟩,⟨(R u30 Z1517 30),(R Z6592 u116 116),(R u30 Z1517 30),(R u30 Z1517 30)⟩,⟨Z2700,(R (R Z7481 u108 108) u118 118),Z2700,Z2700⟩,Z3794⟩,⟨⟨(R u79 Z657 79),Z5630,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R Z1896 u38 38),Z6767,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u127 Z3061 127),(R (R Z7749 u104 104) u108 108),(R u127 Z3061 127),(R u127 Z3061 127)⟩,(R (R Z4789 u36 36) u86 86)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z5020 u36 36),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1023,Z5864,Z1023,Z1023⟩,⟨(R Z2240 u108 108),(R Z6980 u118 118),(R Z2240 u108 108),(R Z2240 u108 108)⟩,Z3324⟩,⟨⟨(R Z269 u38 38),(R Z5156 u36 36),(R Z269 u38 38),(R Z269 u38 38)⟩,⟨Z1402,(R Z6332 u108 108),Z1402,Z1402⟩,⟨Z2478,(R (R (R Z7157 u74 74) u104 104) u122 122),Z2478,Z2478⟩,Z3635⟩,⟨⟨(R Z482 u42 42),(R (R Z5354 u38 38) u86 86),(R Z482 u42 42),(R Z482 u42 42)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z6639 u104 104),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u63 Z2808 63),(R (R Z7615 u104 104) u116 116),(R u63 Z2808 63),(R u63 Z2808 63)⟩,Z3843⟩,⟨⟨(R (R Z720 u74 74) u94 94),(R (R Z5715 u36 36) u96 96),(R (R Z720 u74 74) u94 94),(R (R Z720 u74 74) u94 94)⟩,⟨Z1957,(R Z6817 u122 122),Z1957,Z1957⟩,⟨(R (R (R Z3123 u108 108) u116 116) u122 122),(R (R (R Z7824 u104 104) u108 108) u116 116),(R (R (R Z3123 u108 108) u116 116) u122 122),(R (R (R Z3123 u108 108) u116 116) u122 122)⟩,(R Z4873 u38 38)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z5051,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u88 Z1156 88),Z6040,(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨Z2318,(R Z7015 u122 122),Z2318,Z2318⟩,Z3395⟩,⟨⟨(R Z299 u86 86),(R (R (R Z5199 u38 38) u84 84) u86 86),(R Z299 u86 86),(R Z299 u86 86)⟩,⟨Z1436,Z6460,Z1436,Z1436⟩,⟨(R u113 Z2525 113),Z7354,(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3691⟩,⟨⟨(R u79 Z551 79),(R (R Z5380 u36 36) u86 86),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u106 Z1752 106),(R (R Z6680 u108 108) u116 116),(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨Z2870,(R Z7647 u108 108),Z2870,Z2870⟩,Z3885⟩,⟨⟨(R u79 Z748 79),(R (R Z5758 u36 36) u38 38),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z2015,(R (R Z6868 u104 104) u122 122),Z2015,Z2015⟩,(R u30 Z3197 30),(R (R Z4921 u84 84) u86 86)⟩⟩,⟨⟨⟨(R Z166 u36 36),(R Z5080 u86 86),(R Z166 u36 36),(R Z166 u36 36)⟩,⟨Z1262,(R Z6124 u74 74),Z1262,Z1262⟩,⟨(R (R Z2370 u38 38) u42 42),(R Z7070 u74 74),(R (R Z2370 u38 38) u42 42),(R (R Z2370 u38 38) u42 42)⟩,Z3498⟩,⟨⟨Z353,(R (R (R Z5259 u38 38) u84 84) u96 96),Z353,Z353⟩,⟨(R u30 Z1501 30),Z6548,(R u30 Z1501 30),(R u30 Z1501 30)⟩,⟨(R u113 (R u82 Z2577 82) 113),(R Z7429 u108 108),(R u113 (R u82 Z2577 82) 113),(R u113 (R u82 Z2577 82) 113)⟩,Z3745⟩,⟨⟨Z591,(R Z5414 u86 86),Z591,Z591⟩,⟨Z1812,(R Z6724 u104 104),Z1812,Z1812⟩,⟨(R u113 Z2958 113),(R (R Z7671 u104 104) u118 118),(R u113 Z2958 113),(R u113 Z2958 113)⟩,Z4738⟩,⟨⟨(R u15 Z767 15),(R Z5784 u36 36),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z2096,(R (R Z6894 u74 74) u104 104),Z2096,Z2096⟩,(R u127 Z3254 127),(R (R Z4943 u38 38) u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z5006 u96 96),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z940,(R Z5814 u38 38),Z940,Z940⟩,⟨Z2191,Z6962,Z2191,Z2191⟩,(R u127 Z3292 127)⟩,⟨⟨(R u65 Z225 65),(R (R Z5138 u36 36) u96 96),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1375,Z6260,Z1375,Z1375⟩,⟨(R u63 (R u15 Z2417 15) 63),(R (R Z7116 u74 74) u118 118),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,Z3598⟩,⟨⟨(R u1 Z414 1),(R Z5326 u86 86),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u30 Z1523 30),(R Z6600 u122 122),(R u30 Z1523 30),(R u30 Z1523 30)⟩,⟨(R u113 Z2739 113),(R Z7577 u122 122),(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3811⟩,⟨⟨Z669,(R Z5659 u96 96),Z669,Z669⟩,⟨Z1901,Z6780,Z1901,Z1901⟩,⟨Z3085,(R Z7757 u118 118),Z3085,Z3085⟩,(R Z4827 u96 96)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z5026 u38 38),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R Z1070 u81 81) u86 86),(R Z5960 u74 74),(R (R Z1070 u81 81) u86 86),(R (R Z1070 u81 81) u86 86)⟩,⟨Z2261,(R Z6994 u104 104),Z2261,Z2261⟩,Z3341⟩,⟨⟨(R Z273 u38 38),(R Z5161 u38 38),(R Z273 u38 38),(R Z273 u38 38)⟩,⟨Z1406,(R Z6348 u122 122),Z1406,Z1406⟩,⟨(R Z2503 u108 108),(R (R (R Z7171 u74 74) u116 116) u122 122),(R Z2503 u108 108),(R Z2503 u108 108)⟩,Z3642⟩,⟨⟨(R u15 Z513 15),(R (R (R Z5363 u36 36) u86 86) u96 96),(R u15 Z513 15),(R u15 Z513 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z6647 u104 104) u118 118),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u63 Z2826 63),(R Z7620 u116 116),(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3854⟩,⟨⟨(R u15 Z727 15),(R (R Z5722 u38 38) u96 96),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R Z1972 u104 104),(R Z6824 u108 108),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u63 Z3138 63),(R (R (R Z7832 u104 104) u118 118) u122 122),(R u63 Z3138 63),(R u63 Z3138 63)⟩,Z4890⟩⟩,⟨⟨⟨(R u65 Z126 65),Z5056,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1171,Z6068,Z1171,Z1171⟩,⟨Z2330,(R (R Z7020 u104 104) u118 118),Z2330,Z2330⟩,Z3415⟩,⟨⟨(R u15 Z315 15),(R (R Z5206 u84 84) u86 86),(R u15 Z315 15),(R u15 Z315 15)⟩,⟨(R (R Z1446 u84 84) u96 96),(R Z6475 u108 108),(R (R Z1446 u84 84) u96 96),(R (R Z1446 u84 84) u96 96)⟩,⟨(R u113 Z2530 113),(R Z7368 u118 118),(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3699⟩,⟨⟨Z562,(R (R Z5386 u38 38) u86 86),Z562,Z562⟩,⟨Z1765,(R (R Z6688 u108 108) u122 122),Z1765,Z1765⟩,⟨(R Z2884 u24 24),(R Z7653 u104 104),(R Z2884 u24 24),(R Z2884 u24 24)⟩,Z4116⟩,⟨⟨(R u79 Z753 79),(R Z5763 u36 36),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R Z2027 u104 104),(R (R Z6876 u108 108) u118 118),(R Z2027 u104 104),(R Z2027 u104 104)⟩,(R (R (R Z3228 u94 94) u118 118) u122 122),(R (R Z4926 u84 84) u96 96)⟩⟩,⟨⟨⟨Z176,(R Z5085 u86 86),Z176,Z176⟩,⟨(R Z1283 u81 81),(R (R Z6143 u74 74) u104 104),(R Z1283 u81 81),(R Z1283 u81 81)⟩,⟨Z2376,(R (R Z7077 u74 74) u108 108),Z2376,Z2376⟩,Z3512⟩,⟨⟨Z366,(R (R Z5267 u84 84) u96 96),Z366,Z366⟩,⟨(R u30 Z1505 30),Z6556,(R u30 Z1505 30),(R u30 Z1505 30)⟩,⟨(R u49 Z2598 49),(R Z7433 u122 122),(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3758⟩,⟨⟨(R (R Z613 u74 74) u108 108),(R (R Z5532 u36 36) u96 96),(R (R Z613 u74 74) u108 108),(R (R Z613 u74 74) u108 108)⟩,⟨Z1817,(R Z6730 u122 122),Z1817,Z1817⟩,⟨Z2987,(R Z7678 u108 108),Z2987,Z2987⟩,Z4748⟩,⟨⟨(R u79 Z788 79),(R Z5788 u36 36),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R Z2105 u42 42),(R (R Z6900 u74 74) u122 122),(R Z2105 u42 42),(R Z2105 u42 42)⟩,(R u127 Z3259 127),(R Z4950 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z5010 u96 96),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R Z965 u81 81) u84 84),Z5825,(R (R Z965 u81 81) u84 84),(R (R Z965 u81 81) u84 84)⟩,⟨Z2211,(R Z6966 u108 108),Z2211,Z2211⟩,(R u127 Z3298 127)⟩,⟨⟨(R u65 Z233 65),(R Z5147 u96 96),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1389,(R Z6276 u108 108),Z1389,Z1389⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z7133 u74 74),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,Z3614⟩,⟨⟨(R u65 Z446 65),(R Z5336 u86 86),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z6620 u116 116),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2768,(R Z7594 u116 116),Z2768,Z2768⟩,Z3817⟩,⟨⟨(R u30 Z688 30),(R Z5671 u36 36),(R u30 Z688 30),(R u30 Z688 30)⟩,⟨Z1912,Z6789,Z1912,Z1912⟩,⟨Z3091,(R Z7764 u118 118),Z3091,Z3091⟩,(R Z4857 u96 96)⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),Z5034,(R u82 (R u65 Z67 65) 82),(R u82 (R u65 Z67 65) 82)⟩,⟨(R Z1075 u81 81),(R Z6003 u104 104),(R Z1075 u81 81),(R Z1075 u81 81)⟩,⟨(R Z2267 u36 36),(R Z6999 u118 118),(R Z2267 u36 36),(R Z2267 u36 36)⟩,Z3359⟩,⟨⟨Z284,Z5178,Z284,Z284⟩,⟨Z1410,(R Z6424 u104 104),Z1410,Z1410⟩,⟨(R u49 Z2510 49),(R Z7305 u118 118),(R u49 Z2510 49),(R u49 Z2510 49)⟩,Z3661⟩,⟨⟨(R u15 Z524 15),(R (R Z5369 u86 86) u96 96),(R u15 Z524 15),(R u15 Z524 15)⟩,⟨(R (R (R Z1733 u36 36) u38 38) u42 42),(R Z6655 u108 108),(R (R (R Z1733 u36 36) u38 38) u42 42),(R (R (R Z1733 u36 36) u38 38) u42 42)⟩,⟨(R u127 Z2841 127),(R (R Z7626 u108 108) u122 122),(R u127 Z2841 127),(R u127 Z2841 127)⟩,Z3862⟩,⟨⟨(R u15 Z735 15),(R Z5738 u96 96),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1977,(R Z6841 u104 104),Z1977,Z1977⟩,⟨(R u127 Z3154 127),(R (R (R Z7852 u116 116) u118 118) u122 122),(R u127 Z3154 127),(R u127 Z3154 127)⟩,(R Z4905 u86 86)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z5071 u84 84),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R (R u88 (R (R Z1230 u84 84) u86 86) 88) u96 96),Z6088,(R (R u88 (R (R Z1230 u84 84) u86 86) 88) u96 96),(R (R u88 (R (R Z1230 u84 84) u86 86) 88) u96 96)⟩,⟨Z2345,(R (R Z7030 u108 108) u122 122),Z2345,Z2345⟩,Z3432⟩,⟨⟨(R u79 Z331 79),(R (R Z5236 u84 84) u96 96),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R u30 Z1455 30),(R Z6492 u122 122),(R u30 Z1455 30),(R u30 Z1455 30)⟩,⟨(R u113 (R Z2540 u81 81) 113),(R (R Z7397 u118 118) u122 122),(R u113 (R Z2540 u81 81) 113),(R u113 (R Z2540 u81 81) 113)⟩,Z3722⟩,⟨⟨Z579,(R Z5393 u86 86),Z579,Z579⟩,⟨(R Z1788 u36 36),(R Z6700 u122 122),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u49 Z2917 49),(R Z7660 u104 104),(R u49 Z2917 49),(R u49 Z2917 49)⟩,(R (R Z4191 u84 84) u86 86)⟩,⟨⟨(R u15 Z759 15),(R Z5774 u36 36),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z2040,(R (R Z6883 u118 118) u122 122),Z2040,Z2040⟩,(R u63 Z3241 63),(R Z4934 u84 84)⟩⟩,⟨⟨⟨Z185,Z5103,Z185,Z185⟩,⟨Z1288,(R Z6156 u74 74),Z1288,Z1288⟩,⟨(R u106 Z2385 106),(R (R Z7081 u74 74) u122 122),(R u106 Z2385 106),(R u106 Z2385 106)⟩,Z3536⟩,⟨⟨(R Z378 u24 24),(R (R Z5275 u36 36) u84 84),(R Z378 u24 24),(R Z378 u24 24)⟩,⟨(R u30 Z1509 30),(R Z6564 u118 118),(R u30 Z1509 30),(R u30 Z1509 30)⟩,⟨(R u113 Z2634 113),Z7449,(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3763⟩,⟨⟨(R (R Z617 u74 74) u108 108),(R Z5549 u36 36),(R (R Z617 u74 74) u108 108),(R (R Z617 u74 74) u108 108)⟩,⟨(R (R Z1868 u108 108) u116 116),(R Z6736 u74 74),(R (R Z1868 u108 108) u116 116),(R (R Z1868 u108 108) u116 116)⟩,⟨(R Z2991 u42 42),(R (R Z7685 u116 116) u118 118),(R Z2991 u42 42),(R Z2991 u42 42)⟩,(R Z4758 u36 36)⟩,⟨⟨(R Z810 u96 96),(R Z5793 u38 38),(R Z810 u96 96),(R Z810 u96 96)⟩,⟨(R u106 Z2112 106),Z6924,(R u106 Z2112 106),(R u106 Z2112 106)⟩,Z3264,(R Z4969 u36 36)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4987,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R (R (R u82 (R Z911 u81 81) 82) u84 84) u86 86),(R Z5805 u38 38),(R (R (R u82 (R Z911 u81 81) 82) u84 84) u86 86),(R (R (R u82 (R Z911 u81 81) 82) u84 84) u86 86)⟩,⟨(R u106 Z2167 106),Z6936,(R u106 Z2167 106),(R u106 Z2167 106)⟩,(R u63 Z3269 63)⟩,⟨⟨(R Z193 u84 84),(R Z5118 u38 38),(R Z193 u84 84),(R Z193 u84 84)⟩,⟨(R u30 Z1307 30),(R (R Z6166 u74 74) u122 122),(R u30 Z1307 30),(R u30 Z1307 30)⟩,⟨(R u106 Z2391 106),(R (R Z7106 u74 74) u122 122),(R u106 Z2391 106),(R u106 Z2391 106)⟩,Z3559⟩,⟨⟨(R u88 Z391 88),(R (R Z5284 u38 38) u84 84),(R u88 Z391 88),(R u88 Z391 88)⟩,⟨(R u30 Z1514 30),(R Z6584 u108 108),(R u30 Z1514 30),(R u30 Z1514 30)⟩,⟨(R Z2668 u36 36),(R (R Z7472 u104 104) u118 118),(R Z2668 u36 36),(R Z2668 u36 36)⟩,Z3773⟩,⟨⟨(R u79 Z646 79),(R Z5606 u96 96),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R Z1892 u38 38),(R (R Z6745 u74 74) u116 116),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u127 Z3051 127),(R Z7741 u104 104),(R u127 Z3051 127),(R u127 Z3051 127)⟩,(R (R Z4773 u84 84) u96 96)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u81 81),(R Z5017 u36 36),(R (R u65 Z34 65) u81 81),(R (R u65 Z34 65) u81 81)⟩,⟨Z980,Z5856,Z980,Z980⟩,⟨(R Z2236 u108 108),(R Z6975 u104 104),(R Z2236 u108 108),(R Z2236 u108 108)⟩,Z3321⟩,⟨⟨Z247,(R Z5153 u36 36),Z247,Z247⟩,⟨Z1399,(R Z6292 u122 122),Z1399,Z1399⟩,⟨Z2466,(R (R Z7149 u74 74) u116 116),Z2466,Z2466⟩,Z3620⟩,⟨⟨(R Z455 u74 74),(R Z5351 u86 86),(R Z455 u74 74),(R Z455 u74 74)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z6632 u104 104),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R Z2778 u38 38),(R Z7612 u104 104),(R Z2778 u38 38),(R Z2778 u38 38)⟩,Z3831⟩,⟨⟨Z712,(R (R Z5709 u36 36) u96 96),Z712,Z712⟩,⟨Z1922,Z6812,Z1922,Z1922⟩,⟨(R (R Z3120 u108 108) u122 122),(R (R Z7794 u116 116) u118 118),(R (R Z3120 u108 108) u122 122),(R (R Z3120 u108 108) u122 122)⟩,(R Z4866 u36 36)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z5047,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1129,(R Z6027 u122 122),Z1129,Z1129⟩,⟨Z2303,(R Z7008 u122 122),Z2303,Z2303⟩,Z3378⟩,⟨⟨(R Z296 u86 86),(R (R Z5196 u84 84) u86 86),(R Z296 u86 86),(R Z296 u86 86)⟩,⟨Z1423,(R Z6444 u118 118),Z1423,Z1423⟩,⟨(R u49 Z2519 49),(R Z7336 u104 104),(R u49 Z2519 49),(R u49 Z2519 49)⟩,Z3688⟩,⟨⟨(R u79 Z544 79),(R (R Z5376 u36 36) u86 86),(R u79 Z544 79),(R u79 Z544 79)⟩,⟨(R u106 Z1749 106),(R Z6672 u122 122),(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨Z2860,(R (R Z7631 u116 116) u122 122),Z2860,Z2860⟩,Z3880⟩,⟨⟨(R u79 Z745 79),(R (R Z5755 u36 36) u38 38),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1999,(R Z6847 u122 122),Z1999,Z1999⟩,Z3194,Z4917⟩⟩,⟨⟨⟨(R Z163 u36 36),(R (R Z5077 u86 86) u96 96),(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z1238,(R Z6110 u74 74),Z1238,Z1238⟩,⟨Z2358,(R Z7058 u74 74),Z2358,Z2358⟩,Z3463⟩,⟨⟨(R u79 Z343 79),(R (R Z5249 u38 38) u84 84),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R Z1496 u94 94),(R Z6543 u104 104),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u49 Z2546 49),Z7425,(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3732⟩,⟨⟨Z588,(R Z5407 u86 86),Z588,Z588⟩,⟨Z1799,Z6718,Z1799,Z1799⟩,⟨(R u49 Z2932 49),(R (R Z7668 u104 104) u108 108),(R u49 Z2932 49),(R u49 Z2932 49)⟩,Z4636⟩,⟨⟨(R u15 Z764 15),(R Z5781 u36 36),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R (R Z2056 u36 36) u38 38),(R Z6891 u74 74),(R (R Z2056 u36 36) u38 38),(R (R Z2056 u36 36) u38 38)⟩,(R u127 Z3251 127),(R Z4939 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),(R (R Z5002 u36 36) u96 96),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R (R u82 (R Z915 u81 81) 82) u86 86),(R Z5811 u38 38),(R (R u82 (R Z915 u81 81) 82) u86 86),(R (R u82 (R Z915 u81 81) 82) u86 86)⟩,⟨(R (R (R u106 (R Z2186 u74 74) 106) u108 108) u122 122),(R Z6943 u116 116),(R (R (R u106 (R Z2186 u74 74) 106) u108 108) u122 122),(R (R (R u106 (R Z2186 u74 74) 106) u108 108) u122 122)⟩,(R u63 Z3273 63)⟩,⟨⟨(R u1 Z201 1),Z5134,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1364,Z6244,Z1364,Z1364⟩,⟨Z2398,(R (R Z7113 u74 74) u108 108),Z2398,Z2398⟩,Z3577⟩,⟨⟨Z406,(R (R Z5316 u86 86) u96 96),Z406,Z406⟩,⟨(R u30 Z1518 30),(R Z6595 u118 118),(R u30 Z1518 30),(R u30 Z1518 30)⟩,⟨(R u49 Z2706 49),(R (R Z7482 u108 108) u122 122),(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3797⟩,⟨⟨(R u79 Z658 79),Z5648,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1897,Z6769,Z1897,Z1897⟩,⟨(R u127 Z3063 127),(R (R Z7751 u104 104) u116 116),(R u127 Z3063 127),(R u127 Z3063 127)⟩,(R (R Z4790 u38 38) u86 86)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z5021 u38 38),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1046,Z5867,Z1046,Z1046⟩,⟨Z2248,(R Z6981 u122 122),Z2248,Z2248⟩,Z3325⟩,⟨⟨(R Z270 u38 38),(R Z5157 u38 38),(R Z270 u38 38),(R Z270 u38 38)⟩,⟨Z1403,Z6336,Z1403,Z1403⟩,⟨Z2479,(R (R (R Z7164 u74 74) u108 108) u116 116),Z2479,Z2479⟩,Z3637⟩,⟨⟨(R Z483 u42 42),(R Z5359 u86 86),(R Z483 u42 42),(R Z483 u42 42)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z6640 u104 104),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u63 Z2811 63),(R (R Z7616 u104 104) u118 118),(R u63 Z2811 63),(R u63 Z2811 63)⟩,Z3845⟩,⟨⟨(R Z721 u94 94),(R (R Z5716 u36 36) u96 96),(R Z721 u94 94),(R Z721 u94 94)⟩,⟨Z1959,Z6820,Z1959,Z1959⟩,⟨(R u63 Z3127 63),(R (R (R Z7826 u104 104) u108 108) u122 122),(R u63 Z3127 63),(R u63 Z3127 63)⟩,(R Z4874 u38 38)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z5052,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u88 Z1158 88),Z6054,(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z2326,(R (R Z7017 u104 104) u108 108),Z2326,Z2326⟩,Z3397⟩,⟨⟨Z300,(R (R Z5200 u84 84) u86 86),Z300,Z300⟩,⟨(R (R Z1441 u84 84) u96 96),(R Z6468 u104 104),(R (R Z1441 u84 84) u96 96),(R (R Z1441 u84 84) u96 96)⟩,⟨(R u113 Z2526 113),(R Z7355 u104 104),(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3692⟩,⟨⟨(R u79 Z555 79),(R (R Z5381 u36 36) u86 86),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u106 Z1753 106),(R (R Z6683 u108 108) u118 118),(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨Z2871,(R Z7649 u116 116),Z2871,Z2871⟩,Z3886⟩,⟨⟨(R u79 Z749 79),(R (R Z5759 u36 36) u38 38),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z2016,(R Z6872 u118 118),Z2016,Z2016⟩,(R (R Z3224 u118 118) u122 122),(R Z4923 u84 84)⟩⟩,⟨⟨⟨(R Z167 u36 36),(R Z5082 u86 86),(R Z167 u36 36),(R Z167 u36 36)⟩,⟨Z1264,(R Z6132 u74 74),Z1264,Z1264⟩,⟨(R (R Z2373 u38 38) u42 42),(R Z7072 u74 74),(R (R Z2373 u38 38) u42 42),(R (R Z2373 u38 38) u42 42)⟩,Z3500⟩,⟨⟨Z354,(R (R Z5264 u84 84) u96 96),Z354,Z354⟩,⟨(R u30 Z1502 30),(R Z6551 u108 108),(R u30 Z1502 30),(R u30 Z1502 30)⟩,⟨Z2594,Z7430,Z2594,Z2594⟩,Z3746⟩,⟨⟨Z599,(R Z5417 u86 86),Z599,Z599⟩,⟨Z1813,(R Z6726 u108 108),Z1813,Z1813⟩,⟨Z2966,(R (R Z7672 u104 104) u122 122),Z2966,Z2966⟩,(R Z4740 u96 96)⟩,⟨⟨(R u15 Z768 15),(R Z5785 u36 36),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z2099,(R (R Z6896 u74 74) u108 108),Z2099,Z2099⟩,(R u127 Z3255 127),(R Z4944 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z5007 u96 96),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z941,(R Z5815 u38 38),Z941,Z941⟩,⟨Z2197,Z6963,Z2197,Z2197⟩,(R u127 Z3293 127)⟩,⟨⟨(R u65 Z226 65),(R (R Z5139 u38 38) u96 96),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1381,Z6264,Z1381,Z1381⟩,⟨(R u63 (R u15 Z2420 15) 63),(R (R Z7117 u74 74) u122 122),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,Z3601⟩,⟨⟨(R u1 Z415 1),(R Z5328 u86 86),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u30 Z1525 30),(R Z6603 u104 104),(R u30 Z1525 30),(R u30 Z1525 30)⟩,⟨(R u113 Z2744 113),(R Z7590 u104 104),(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3813⟩,⟨⟨Z671,(R Z5661 u96 96),Z671,Z671⟩,⟨Z1906,Z6781,Z1906,Z1906⟩,⟨Z3086,(R (R Z7760 u108 108) u116 116),Z3086,Z3086⟩,Z4836⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z5027 u38 38),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R Z1071 u81 81) u86 86),Z5968,(R (R Z1071 u81 81) u86 86),(R (R Z1071 u81 81) u86 86)⟩,⟨(R (R Z2263 u36 36) u42 42),Z6995,(R (R Z2263 u36 36) u42 42),(R (R Z2263 u36 36) u42 42)⟩,Z3351⟩,⟨⟨Z275,(R Z5162 u38 38),Z275,Z275⟩,⟨Z1407,Z6412,Z1407,Z1407⟩,⟨(R Z2504 u104 104),(R (R (R Z7172 u74 74) u118 118) u122 122),(R Z2504 u104 104),(R Z2504 u104 104)⟩,Z3644⟩,⟨⟨(R u15 Z517 15),(R (R (R Z5364 u38 38) u86 86) u96 96),(R u15 Z517 15),(R u15 Z517 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z6648 u104 104) u118 118),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u127 Z2834 127),(R Z7621 u118 118),(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3858⟩,⟨⟨(R u15 Z728 15),(R (R Z5723 u38 38) u96 96),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R (R Z1973 u104 104) u118 118),(R Z6827 u118 118),(R (R Z1973 u104 104) u118 118),(R (R Z1973 u104 104) u118 118)⟩,⟨(R u63 Z3140 63),(R (R Z7845 u108 108) u122 122),(R u63 Z3140 63),(R u63 Z3140 63)⟩,Z4891⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z5057 u84 84) u86 86),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1181,(R Z6075 u104 104),Z1181,Z1181⟩,⟨Z2339,(R (R Z7021 u104 104) u122 122),Z2339,Z2339⟩,Z3417⟩,⟨⟨(R u15 Z318 15),(R (R Z5207 u84 84) u86 86),(R u15 Z318 15),(R u15 Z318 15)⟩,⟨Z1447,(R Z6476 u108 108),Z1447,Z1447⟩,⟨(R u113 Z2531 113),(R (R Z7381 u104 104) u118 118),(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3703⟩,⟨⟨Z565,(R (R Z5387 u38 38) u86 86),Z565,Z565⟩,⟨Z1782,(R Z6692 u116 116),Z1782,Z1782⟩,⟨(R (R (R Z2906 u104 104) u116 116) u118 118),(R Z7655 u108 108),(R (R (R Z2906 u104 104) u116 116) u118 118),(R (R (R Z2906 u104 104) u116 116) u118 118)⟩,(R Z4121 u84 84)⟩,⟨⟨(R u79 Z754 79),(R Z5764 u36 36),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R Z2028 u104 104),(R Z6879 u118 118),(R Z2028 u104 104),(R Z2028 u104 104)⟩,(R (R (R Z3229 u94 94) u118 118) u122 122),(R (R Z4927 u36 36) u84 84)⟩⟩,⟨⟨⟨Z178,(R Z5086 u86 86),Z178,Z178⟩,⟨(R Z1285 u81 81),(R (R Z6144 u74 74) u104 104),(R Z1285 u81 81),(R Z1285 u81 81)⟩,⟨(R u106 Z2379 106),(R Z7078 u74 74),(R u106 Z2379 106),(R u106 Z2379 106)⟩,Z3517⟩,⟨⟨(R Z374 u24 24),(R (R (R Z5268 u36 36) u38 38) u84 84),(R Z374 u24 24),(R Z374 u24 24)⟩,⟨(R u30 Z1506 30),(R Z6559 u116 116),(R u30 Z1506 30),(R u30 Z1506 30)⟩,⟨(R u49 Z2610 49),Z7445,(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3760⟩,⟨⟨(R (R Z614 u74 74) u108 108),(R (R Z5533 u38 38) u96 96),(R (R Z614 u74 74) u108 108),(R (R Z614 u74 74) u108 108)⟩,⟨Z1848,(R Z6732 u74 74),Z1848,Z1848⟩,⟨(R Z2988 u42 42),(R (R Z7679 u108 108) u116 116),(R Z2988 u42 42),(R Z2988 u42 42)⟩,Z4749⟩,⟨⟨(R u79 Z789 79),(R Z5790 u38 38),(R u79 Z789 79),(R u79 Z789 79)⟩,⟨(R Z2107 u42 42),Z6920,(R Z2107 u42 42),(R Z2107 u42 42)⟩,(R u127 Z3260 127),(R Z4951 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z5011 u96 96),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R Z966 u81 81) u84 84),Z5826,(R (R Z966 u81 81) u84 84),(R (R Z966 u81 81) u84 84)⟩,⟨Z2212,(R Z6970 u122 122),Z2212,Z2212⟩,Z3317⟩,⟨⟨(R u65 Z237 65),(R (R Z5148 u36 36) u38 38),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1390,Z6280,Z1390,Z1390⟩,⟨(R u127 (R u79 Z2446 79) 127),(R (R Z7134 u74 74) u116 116),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,Z3616⟩,⟨⟨(R u65 Z447 65),(R Z5339 u86 86),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z6623 u118 118),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R Z2774 u38 38),(R Z7595 u118 118),(R Z2774 u38 38),(R Z2774 u38 38)⟩,Z3823⟩,⟨⟨Z689,(R Z5677 u38 38),Z689,Z689⟩,⟨Z1917,(R Z6791 u118 118),Z1917,Z1917⟩,⟨Z3094,(R Z7765 u122 122),Z3094,Z3094⟩,(R (R Z4859 u36 36) u38 38)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z5043,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u30 Z1084 30),Z6016,(R u30 Z1084 30),(R u30 Z1084 30)⟩,⟨(R (R Z2268 u36 36) u42 42),(R Z7000 u122 122),(R (R Z2268 u36 36) u42 42),(R (R Z2268 u36 36) u42 42)⟩,Z3372⟩,⟨⟨Z286,Z5191,Z286,Z286⟩,⟨Z1411,Z6436,Z1411,Z1411⟩,⟨(R u49 Z2511 49),Z7322,(R u49 Z2511 49),(R u49 Z2511 49)⟩,Z3663⟩,⟨⟨(R u15 Z525 15),(R (R Z5371 u86 86) u96 96),(R u15 Z525 15),(R u15 Z525 15)⟩,⟨(R (R (R Z1734 u36 36) u38 38) u42 42),Z6660,(R (R (R Z1734 u36 36) u38 38) u42 42),(R (R (R Z1734 u36 36) u38 38) u42 42)⟩,⟨(R u127 Z2846 127),(R Z7627 u116 116),(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3863⟩,⟨⟨(R u15 Z741 15),(R Z5748 u96 96),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1978,Z6842,Z1978,Z1978⟩,(R u127 Z3162 127),(R Z4910 u96 96)⟩⟩,⟨⟨⟨Z141,(R Z5073 u86 86),Z141,Z141⟩,⟨(R u88 (R (R Z1231 u84 84) u86 86) 88),(R Z6092 u116 116),(R u88 (R (R Z1231 u84 84) u86 86) 88),(R u88 (R (R Z1231 u84 84) u86 86) 88)⟩,⟨Z2347,(R (R Z7035 u116 116) u122 122),Z2347,Z2347⟩,Z3434⟩,⟨⟨(R u79 Z334 79),(R (R Z5237 u36 36) u84 84),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1473,Z6535,Z1473,Z1473⟩,⟨Z2541,Z7413,Z2541,Z2541⟩,Z3725⟩,⟨⟨Z580,(R Z5395 u86 86),Z580,Z580⟩,⟨(R Z1789 u36 36),(R (R Z6704 u116 116) u118 118),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u49 Z2920 49),(R Z7662 u108 108),(R u49 Z2920 49),(R u49 Z2920 49)⟩,(R (R Z4217 u38 38) u84 84)⟩,⟨⟨(R u15 Z760 15),(R Z5775 u36 36),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z2050,(R Z6885 u74 74),Z2050,Z2050⟩,(R u63 Z3247 63),(R Z4935 u84 84)⟩⟩,⟨⟨⟨(R Z188 u84 84),(R Z5104 u96 96),(R Z188 u84 84),(R Z188 u84 84)⟩,⟨(R u30 Z1294 30),(R (R Z6159 u74 74) u116 116),(R u30 Z1294 30),(R u30 Z1294 30)⟩,⟨(R u106 Z2386 106),(R Z7097 u74 74),(R u106 Z2386 106),(R u106 Z2386 106)⟩,Z3540⟩,⟨⟨(R Z379 u24 24),(R (R Z5276 u36 36) u84 84),(R Z379 u24 24),(R Z379 u24 24)⟩,⟨(R u30 Z1510 30),(R Z6567 u122 122),(R u30 Z1510 30),(R u30 Z1510 30)⟩,⟨(R u113 Z2636 113),(R Z7450 u116 116),(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3764⟩,⟨⟨Z618,(R (R Z5598 u36 36) u96 96),Z618,Z618⟩,⟨(R (R (R Z1869 u104 104) u108 108) u116 116),(R Z6738 u74 74),(R (R (R Z1869 u104 104) u108 108) u116 116),(R (R (R Z1869 u104 104) u108 108) u116 116)⟩,⟨(R u63 Z3024 63),(R (R Z7686 u116 116) u122 122),(R u63 Z3024 63),(R u63 Z3024 63)⟩,(R Z4759 u38 38)⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z5794 u38 38),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u106 Z2113 106),(R Z6925 u104 104),(R u106 Z2113 106),(R u106 Z2113 106)⟩,(R u63 Z3265 63),Z4975⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4989,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R (R u82 (R Z912 u81 81) 82) u84 84) u86 86),(R Z5807 u38 38),(R (R (R u82 (R Z912 u81 81) 82) u84 84) u86 86),(R (R (R u82 (R Z912 u81 81) 82) u84 84) u86 86)⟩,⟨(R (R (R u106 Z2183 106) u108 108) u122 122),Z6937,(R (R (R u106 Z2183 106) u108 108) u122 122),(R (R (R u106 Z2183 106) u108 108) u122 122)⟩,(R u63 Z3270 63)⟩,⟨⟨Z194,(R Z5127 u96 96),Z194,Z194⟩,⟨(R u82 Z1316 82),(R (R Z6167 u74 74) u122 122),(R u82 Z1316 82),(R u82 Z1316 82)⟩,⟨(R u106 Z2392 106),(R Z7108 u74 74),(R u106 Z2392 106),(R u106 Z2392 106)⟩,Z3560⟩,⟨⟨(R u88 Z393 88),(R Z5308 u84 84),(R u88 Z393 88),(R u88 Z393 88)⟩,⟨(R u30 Z1515 30),Z6588,(R u30 Z1515 30),(R u30 Z1515 30)⟩,⟨(R Z2670 u36 36),(R (R Z7473 u104 104) u122 122),(R Z2670 u36 36),(R Z2670 u36 36)⟩,Z3774⟩,⟨⟨(R u79 Z647 79),(R Z5615 u36 36),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R Z1893 u38 38),(R (R Z6746 u74 74) u118 118),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u127 Z3056 127),(R Z7746 u118 118),(R u127 Z3056 127),(R u127 Z3056 127)⟩,(R (R Z4775 u38 38) u84 84)⟩⟩,⟨⟨⟨Z35,(R Z5018 u36 36),Z35,Z35⟩,⟨Z990,Z5857,Z990,Z990⟩,⟨(R Z2237 u108 108),(R Z6977 u108 108),(R Z2237 u108 108),(R Z2237 u108 108)⟩,Z3322⟩,⟨⟨Z249,(R Z5154 u36 36),Z249,Z249⟩,⟨Z1400,Z6302,Z1400,Z1400⟩,⟨Z2467,(R (R Z7154 u74 74) u104 104),Z2467,Z2467⟩,Z3632⟩,⟨⟨Z480,(R (R Z5352 u86 86) u96 96),Z480,Z480⟩,⟨(R Z1631 u24 24),(R (R Z6635 u104 104) u108 108),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R Z2779 u38 38),(R (R Z7613 u104 104) u108 108),(R Z2779 u38 38),(R Z2779 u38 38)⟩,Z3832⟩,⟨⟨(R (R Z718 u74 74) u94 94),(R (R Z5713 u36 36) u96 96),(R (R Z718 u74 74) u94 94),(R (R Z718 u74 74) u94 94)⟩,⟨Z1923,(R Z6815 u116 116),Z1923,Z1923⟩,⟨(R (R (R Z3121 u108 108) u116 116) u122 122),(R (R Z7796 u118 118) u122 122),(R (R (R Z3121 u108 108) u116 116) u122 122),(R (R (R Z3121 u108 108) u116 116) u122 122)⟩,(R Z4870 u38 38)⟩⟩,⟨⟨⟨(R u1 Z103 1),Z5049,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R Z1153 u24 24),(R Z6028 u122 122),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2304,(R Z7009 u104 104),Z2304,Z2304⟩,Z3380⟩,⟨⟨(R Z297 u86 86),(R (R (R Z5197 u84 84) u86 86) u96 96),(R Z297 u86 86),(R Z297 u86 86)⟩,⟨Z1424,(R Z6446 u122 122),Z1424,Z1424⟩,⟨(R u49 Z2522 49),(R Z7338 u108 108),(R u49 Z2522 49),(R u49 Z2522 49)⟩,Z3689⟩,⟨⟨(R u79 Z545 79),(R (R Z5378 u36 36) u86 86),(R u79 Z545 79),(R u79 Z545 79)⟩,⟨Z1750,(R Z6675 u108 108),Z1750,Z1750⟩,⟨Z2862,(R (R Z7632 u118 118) u122 122),Z2862,Z2862⟩,Z3881⟩,⟨⟨(R u79 Z746 79),(R (R Z5756 u36 36) u38 38),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z2001,(R Z6862 u122 122),Z2001,Z2001⟩,(R u30 Z3195 30),Z4919⟩⟩,⟨⟨⟨(R Z164 u36 36),(R (R Z5078 u36 36) u86 86),(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z1259,(R Z6112 u74 74),Z1259,Z1259⟩,⟨Z2364,(R (R Z7067 u74 74) u122 122),Z2364,Z2364⟩,Z3465⟩,⟨⟨(R u79 Z344 79),(R Z5256 u84 84),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R Z1497 u94 94),(R Z6544 u104 104),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u49 Z2547 49),Z7426,(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3733⟩,⟨⟨Z589,(R Z5411 u86 86),Z589,Z589⟩,⟨Z1800,Z6719,Z1800,Z1800⟩,⟨(R u113 Z2953 113),(R Z7669 u104 104),(R u113 Z2953 113),(R u113 Z2953 113)⟩,Z4637⟩,⟨⟨(R u15 Z765 15),(R Z5782 u36 36),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z2083,(R Z6892 u74 74),Z2083,Z2083⟩,(R u127 Z3252 127),(R (R Z4941 u86 86) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R (R Z5003 u38 38) u96 96),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z917,(R Z5812 u38 38),Z917,Z917⟩,⟨(R (R (R u106 (R Z2188 u74 74) 106) u108 108) u122 122),(R Z6945 u122 122),(R (R (R u106 (R Z2188 u74 74) 106) u108 108) u122 122),(R (R (R u106 (R Z2188 u74 74) 106) u108 108) u122 122)⟩,(R u63 Z3274 63)⟩,⟨⟨(R u1 Z213 1),Z5136,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1366,Z6248,Z1366,Z1366⟩,⟨Z2401,(R Z7114 u74 74),Z2401,Z2401⟩,Z3579⟩,⟨⟨(R u1 Z408 1),(R Z5323 u86 86),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u30 Z1519 30),(R Z6596 u118 118),(R u30 Z1519 30),(R u30 Z1519 30)⟩,⟨(R u49 Z2707 49),(R (R Z7487 u116 116) u122 122),(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3799⟩,⟨⟨(R u79 Z659 79),(R (R Z5653 u36 36) u96 96),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1899,(R Z6772 u104 104),Z1899,Z1899⟩,⟨Z3071,(R (R Z7752 u104 104) u118 118),Z3071,Z3071⟩,(R Z4797 u86 86)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z5023 u38 38),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1048,Z5870,Z1048,Z1048⟩,⟨Z2249,Z6992,Z2249,Z2249⟩,Z3328⟩,⟨⟨(R Z271 u38 38),(R Z5159 u38 38),(R Z271 u38 38),(R Z271 u38 38)⟩,⟨Z1404,(R Z6340 u116 116),Z1404,Z1404⟩,⟨(R (R Z2501 u104 104) u108 108),(R (R (R Z7165 u74 74) u108 108) u118 118),(R (R Z2501 u104 104) u108 108),(R (R Z2501 u104 104) u108 108)⟩,Z3639⟩,⟨⟨(R Z484 u42 42),(R Z5361 u86 86),(R Z484 u42 42),(R Z484 u42 42)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z6643 u104 104) u116 116),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u63 Z2814 63),(R (R Z7617 u104 104) u122 122),(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3847⟩,⟨⟨(R (R Z722 u74 74) u94 94),(R (R Z5717 u38 38) u96 96),(R (R Z722 u74 74) u94 94),(R (R Z722 u74 74) u94 94)⟩,⟨Z1968,Z6821,Z1968,Z1968⟩,⟨(R u63 Z3128 63),(R (R (R Z7830 u104 104) u116 116) u118 118),(R u63 Z3128 63),(R u63 Z3128 63)⟩,(R Z4875 u38 38)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z5053,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u88 Z1161 88),Z6061,(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z2327,(R Z7018 u104 104),Z2327,Z2327⟩,Z3412⟩,⟨⟨(R u15 Z308 15),(R (R Z5202 u84 84) u86 86),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R (R Z1442 u84 84) u96 96),(R Z6473 u108 108),(R (R Z1442 u84 84) u96 96),(R (R Z1442 u84 84) u96 96)⟩,⟨(R u113 Z2527 113),(R Z7360 u118 118),(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3694⟩,⟨⟨(R u79 Z556 79),(R (R Z5382 u38 38) u86 86),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u106 Z1756 106),(R (R Z6684 u108 108) u118 118),(R u106 Z1756 106),(R u106 Z1756 106)⟩,⟨(R Z2881 u24 24),(R Z7650 u118 118),(R Z2881 u24 24),(R Z2881 u24 24)⟩,(R Z4009 u36 36)⟩,⟨⟨(R u79 Z750 79),(R (R Z5760 u36 36) u38 38),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R Z2024 u104 104),(R Z6873 u122 122),(R Z2024 u104 104),(R Z2024 u104 104)⟩,(R (R (R Z3225 u94 94) u118 118) u122 122),(R Z4924 u84 84)⟩⟩,⟨⟨⟨Z172,(R Z5083 u86 86),Z172,Z172⟩,⟨Z1267,(R Z6136 u74 74),Z1267,Z1267⟩,⟨(R (R Z2374 u38 38) u42 42),(R Z7074 u74 74),(R (R Z2374 u38 38) u42 42),(R (R Z2374 u38 38) u42 42)⟩,Z3503⟩,⟨⟨Z360,(R (R Z5265 u84 84) u96 96),Z360,Z360⟩,⟨(R u30 Z1503 30),(R Z6552 u108 108),(R u30 Z1503 30),(R u30 Z1503 30)⟩,⟨(R u49 Z2596 49),(R Z7431 u116 116),(R u49 Z2596 49),(R u49 Z2596 49)⟩,Z3747⟩,⟨⟨Z608,(R Z5521 u96 96),Z608,Z608⟩,⟨Z1814,Z6727,Z1814,Z1814⟩,⟨Z2976,(R Z7673 u108 108),Z2976,Z2976⟩,(R Z4741 u36 36)⟩,⟨⟨(R u79 Z785 79),(R Z5786 u36 36),(R u79 Z785 79),(R u79 Z785 79)⟩,⟨Z2102,(R (R Z6898 u74 74) u116 116),Z2102,Z2102⟩,(R u127 Z3257 127),(R Z4946 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z5008 u96 96),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z960,(R Z5816 u38 38),Z960,Z960⟩,⟨Z2198,(R Z6964 u104 104),Z2198,Z2198⟩,(R u127 Z3295 127)⟩,⟨⟨(R u65 Z227 65),(R Z5144 u96 96),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1382,(R Z6268 u104 104),Z1382,Z1382⟩,⟨(R u63 (R u15 Z2421 15) 63),(R (R Z7130 u74 74) u104 104),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,Z3604⟩,⟨⟨(R u1 Z424 1),(R (R Z5329 u86 86) u96 96),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R u30 Z1526 30),(R Z6612 u108 108),(R u30 Z1526 30),(R u30 Z1526 30)⟩,⟨(R u113 Z2745 113),(R Z7592 u108 108),(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3814⟩,⟨⟨Z676,(R Z5662 u96 96),Z676,Z676⟩,⟨Z1907,Z6783,Z1907,Z1907⟩,⟨Z3087,(R (R Z7761 u108 108) u118 118),Z3087,Z3087⟩,(R (R Z4850 u38 38) u96 96)⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),(R Z5028 u38 38),(R u82 (R u65 Z64 65) 82),(R u82 (R u65 Z64 65) 82)⟩,⟨(R (R Z1072 u81 81) u86 86),Z5991,(R (R Z1072 u81 81) u86 86),(R (R Z1072 u81 81) u86 86)⟩,⟨(R (R Z2264 u36 36) u42 42),Z6997,(R (R Z2264 u36 36) u42 42),(R (R Z2264 u36 36) u42 42)⟩,Z3352⟩,⟨⟨Z277,(R Z5163 u38 38),Z277,Z277⟩,⟨Z1408,Z6416,Z1408,Z1408⟩,⟨(R (R Z2505 u104 104) u108 108),Z7295,(R (R Z2505 u104 104) u108 108),(R (R Z2505 u104 104) u108 108)⟩,Z3645⟩,⟨⟨(R u15 Z518 15),(R (R Z5365 u86 86) u96 96),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z6651 u104 104) u122 122),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u127 Z2837 127),(R (R Z7624 u108 108) u116 116),(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3860⟩,⟨⟨(R u15 Z731 15),(R (R Z5724 u38 38) u96 96),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R (R Z1974 u104 104) u118 118),Z6839,(R (R Z1974 u104 104) u118 118),(R (R Z1974 u104 104) u118 118)⟩,⟨(R u127 Z3151 127),(R (R (R Z7846 u108 108) u116 116) u118 118),(R u127 Z3151 127),(R u127 Z3151 127)⟩,Z4892⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z5062 u84 84) u96 96),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u88 Z1218 88),(R Z6076 u104 104),(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨Z2343,(R (R Z7028 u108 108) u116 116),Z2343,Z2343⟩,Z3418⟩,⟨⟨(R u15 Z320 15),(R (R Z5224 u84 84) u96 96),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R u30 Z1452 30),(R Z6486 u118 118),(R u30 Z1452 30),(R u30 Z1452 30)⟩,⟨(R u113 Z2534 113),(R (R Z7382 u104 104) u122 122),(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3716⟩,⟨⟨Z567,(R (R Z5388 u38 38) u86 86),Z567,Z567⟩,⟨(R Z1786 u36 36),(R Z6695 u118 118),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨Z2912,(R Z7657 u116 116),Z2912,Z2912⟩,(R Z4153 u38 38)⟩,⟨⟨(R u79 Z755 79),(R Z5765 u36 36),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z2038,(R Z6880 u122 122),Z2038,Z2038⟩,(R u63 Z3234 63),(R (R Z4928 u38 38) u84 84)⟩⟩,⟨⟨⟨Z180,(R Z5087 u86 86),Z180,Z180⟩,⟨(R Z1286 u81 81),(R Z6148 u74 74),(R Z1286 u81 81),(R Z1286 u81 81)⟩,⟨(R u106 Z2380 106),(R (R Z7079 u74 74) u116 116),(R u106 Z2380 106),(R u106 Z2380 106)⟩,Z3521⟩,⟨⟨(R Z376 u24 24),(R (R Z5273 u36 36) u84 84),(R Z376 u24 24),(R Z376 u24 24)⟩,⟨(R u30 Z1507 30),(R Z6560 u116 116),(R u30 Z1507 30),(R u30 Z1507 30)⟩,⟨(R u113 Z2632 113),(R Z7446 u104 104),(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3761⟩,⟨⟨(R (R Z615 u74 74) u108 108),(R Z5541 u96 96),(R (R Z615 u74 74) u108 108),(R (R Z615 u74 74) u108 108)⟩,⟨(R (R (R Z1865 u104 104) u108 108) u116 116),(R Z6733 u74 74),(R (R (R Z1865 u104 104) u108 108) u116 116),(R (R (R Z1865 u104 104) u108 108) u116 116)⟩,⟨(R Z2989 u42 42),(R (R Z7680 u108 108) u118 118),(R Z2989 u42 42),(R Z2989 u42 42)⟩,(R Z4752 u86 86)⟩,⟨⟨(R u79 Z791 79),(R Z5791 u38 38),(R u79 Z791 79),(R u79 Z791 79)⟩,⟨(R Z2108 u42 42),Z6922,(R Z2108 u42 42),(R Z2108 u42 42)⟩,(R u127 Z3261 127),(R Z4955 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z5012 u36 36) u38 38),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R (R Z967 u81 81) u84 84),Z5828,(R (R Z967 u81 81) u84 84),(R (R Z967 u81 81) u84 84)⟩,⟨Z2214,Z6972,Z2214,Z2214⟩,Z3318⟩,⟨⟨(R u65 Z238 65),(R Z5149 u36 36),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1392,(R Z6283 u116 116),Z1392,Z1392⟩,⟨(R u127 (R u79 Z2447 79) 127),(R (R Z7135 u74 74) u118 118),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,Z3617⟩,⟨⟨(R u65 Z449 65),(R (R Z5341 u86 86) u96 96),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z6624 u118 118),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2775,(R Z7596 u122 122),Z2775,Z2775⟩,Z3826⟩,⟨⟨(R u30 Z690 30),(R Z5678 u38 38),(R u30 Z690 30),(R u30 Z690 30)⟩,⟨Z1918,(R Z6792 u122 122),Z1918,Z1918⟩,⟨Z3096,(R (R Z7766 u116 116) u118 118),Z3096,Z3096⟩,(R Z4860 u36 36)⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),Z5044,(R u82 (R u65 Z71 65) 82),(R u82 (R u65 Z71 65) 82)⟩,⟨(R u30 Z1085 30),(R Z6019 u116 116),(R u30 Z1085 30),(R u30 Z1085 30)⟩,⟨Z2295,Z7001,Z2295,Z2295⟩,Z3373⟩,⟨⟨Z288,(R (R Z5193 u84 84) u86 86),Z288,Z288⟩,⟨Z1412,(R Z6437 u116 116),Z1412,Z1412⟩,⟨(R u49 Z2514 49),(R Z7325 u104 104),(R u49 Z2514 49),(R u49 Z2514 49)⟩,Z3680⟩,⟨⟨(R u15 Z531 15),(R (R Z5372 u86 86) u96 96),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R (R Z1735 u36 36) u38 38),(R Z6663 u116 116),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R u127 Z2849 127),(R Z7628 u118 118),(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3864⟩,⟨⟨(R u79 Z742 79),(R Z5750 u96 96),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1983,Z6844,Z1983,Z1983⟩,(R u127 Z3164 127),(R Z4911 u36 36)⟩⟩,⟨⟨⟨Z147,(R Z5074 u86 86),Z147,Z147⟩,⟨(R (R u88 (R (R Z1234 u84 84) u86 86) 88) u96 96),(R Z6095 u118 118),(R (R u88 (R (R Z1234 u84 84) u86 86) 88) u96 96),(R (R u88 (R (R Z1234 u84 84) u86 86) 88) u96 96)⟩,⟨Z2348,(R Z7053 u74 74),Z2348,Z2348⟩,Z3437⟩,⟨⟨(R u79 Z335 79),(R (R Z5238 u38 38) u84 84),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1490,Z6536,Z1490,Z1490⟩,⟨(R u49 Z2542 49),(R Z7416 u104 104),(R u49 Z2542 49),(R u49 Z2542 49)⟩,Z3726⟩,⟨⟨Z581,(R Z5396 u86 86),Z581,Z581⟩,⟨Z1796,(R (R Z6708 u116 116) u122 122),Z1796,Z1796⟩,⟨(R u49 Z2921 49),(R Z7664 u116 116),(R u49 Z2921 49),(R u49 Z2921 49)⟩,(R Z4565 u36 36)⟩,⟨⟨(R u15 Z761 15),(R Z5776 u36 36),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R (R Z2051 u36 36) u38 38),(R Z6886 u74 74),(R (R Z2051 u36 36) u38 38),(R (R Z2051 u36 36) u38 38)⟩,(R u127 Z3248 127),(R Z4936 u84 84)⟩⟩,⟨⟨⟨(R Z190 u84 84),(R Z5105 u36 36),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R u30 Z1295 30),(R (R Z6160 u74 74) u116 116),(R u30 Z1295 30),(R u30 Z1295 30)⟩,⟨(R u106 Z2387 106),(R (R Z7102 u74 74) u108 108),(R u106 Z2387 106),(R u106 Z2387 106)⟩,Z3542⟩,⟨⟨(R u88 Z382 88),(R (R Z5277 u38 38) u84 84),(R u88 Z382 88),(R u88 Z382 88)⟩,⟨(R u30 Z1511 30),(R Z6568 u122 122),(R u30 Z1511 30),(R u30 Z1511 30)⟩,⟨Z2652,(R Z7451 u118 118),Z2652,Z2652⟩,Z3765⟩,⟨⟨(R u15 Z622 15),(R (R Z5599 u38 38) u96 96),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R (R (R Z1870 u104 104) u108 108) u116 116),(R Z6740 u74 74),(R (R (R Z1870 u104 104) u108 108) u116 116),(R (R (R Z1870 u104 104) u108 108) u116 116)⟩,⟨(R u63 Z3025 63),(R (R Z7687 u118 118) u122 122),(R u63 Z3025 63),(R u63 Z3025 63)⟩,Z4764⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z5802 u38 38),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u106 Z2115 106),(R Z6929 u116 116),(R u106 Z2115 106),(R u106 Z2115 106)⟩,(R u63 Z3266 63),(R Z4980 u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4991 u96 96),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R (R (R u82 (R Z913 u81 81) 82) u84 84) u86 86),(R Z5809 u38 38),(R (R (R u82 (R Z913 u81 81) 82) u84 84) u86 86),(R (R (R u82 (R Z913 u81 81) 82) u84 84) u86 86)⟩,⟨(R (R u106 (R Z2184 u74 74) 106) u108 108),(R Z6939 u104 104),(R (R u106 (R Z2184 u74 74) 106) u108 108),(R (R u106 (R Z2184 u74 74) 106) u108 108)⟩,(R u63 Z3271 63)⟩,⟨⟨(R u1 Z199 1),(R Z5128 u36 36),(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R (R (R Z1337 u74 74) u94 94) u122 122),(R (R Z6168 u74 74) u122 122),(R (R (R Z1337 u74 74) u94 94) u122 122),(R (R (R Z1337 u74 74) u94 94) u122 122)⟩,⟨(R u106 Z2393 106),(R Z7109 u74 74),(R u106 Z2393 106),(R u106 Z2393 106)⟩,Z3561⟩,⟨⟨(R u88 Z396 88),(R Z5310 u84 84),(R u88 Z396 88),(R u88 Z396 88)⟩,⟨(R u30 Z1516 30),(R Z6591 u116 116),(R u30 Z1516 30),(R u30 Z1516 30)⟩,⟨(R Z2671 u36 36),(R (R Z7480 u108 108) u116 116),(R Z2671 u36 36),(R Z2671 u36 36)⟩,Z3793⟩,⟨⟨(R u79 Z656 79),(R Z5623 u38 38),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R Z1894 u38 38),(R (R Z6747 u74 74) u122 122),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u127 Z3057 127),(R Z7748 u104 104),(R u127 Z3057 127),(R u127 Z3057 127)⟩,(R Z4782 u84 84)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z5019 u36 36),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z995 u24 24),Z5859,(R Z995 u24 24),(R Z995 u24 24)⟩,⟨(R Z2238 u108 108),(R Z6979 u116 116),(R Z2238 u108 108),(R Z2238 u108 108)⟩,Z3323⟩,⟨⟨Z255,(R Z5155 u36 36),Z255,Z255⟩,⟨Z1401,(R Z6323 u104 104),Z1401,Z1401⟩,⟨Z2477,(R (R (R Z7156 u74 74) u104 104) u118 118),Z2477,Z2477⟩,Z3633⟩,⟨⟨(R Z481 u42 42),(R (R Z5353 u36 36) u86 86),(R Z481 u42 42),(R Z481 u42 42)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z6636 u104 104) u108 108),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2806,(R Z7614 u104 104),Z2806,Z2806⟩,Z3842⟩,⟨⟨(R Z719 u74 74),(R (R Z5714 u36 36) u96 96),(R Z719 u74 74),(R Z719 u74 74)⟩,⟨Z1955,(R Z6816 u118 118),Z1955,Z1955⟩,⟨(R (R Z3122 u108 108) u116 116),(R (R Z7811 u108 108) u122 122),(R (R Z3122 u108 108) u116 116),(R (R Z3122 u108 108) u116 116)⟩,(R Z4872 u38 38)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z5050,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z1154 u24 24),(R Z6032 u74 74),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2317,(R Z7013 u116 116),Z2317,Z2317⟩,Z3392⟩,⟨⟨(R Z298 u86 86),(R (R (R Z5198 u36 36) u84 84) u86 86),(R Z298 u86 86),(R Z298 u86 86)⟩,⟨Z1430,(R Z6448 u122 122),Z1430,Z1430⟩,⟨(R u49 Z2524 49),(R Z7341 u118 118),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3690⟩,⟨⟨(R u79 Z550 79),(R (R Z5379 u36 36) u86 86),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1751,(R (R Z6679 u108 108) u116 116),Z1751,Z1751⟩,⟨Z2865,(R Z7645 u104 104),Z2865,Z2865⟩,Z3883⟩,⟨⟨(R u79 Z747 79),(R (R Z5757 u36 36) u38 38),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z2002,(R (R Z6867 u104 104) u118 118),Z2002,Z2002⟩,(R u30 Z3196 30),Z4920⟩⟩,⟨⟨⟨(R Z165 u36 36),(R (R Z5079 u38 38) u86 86),(R Z165 u36 36),(R Z165 u36 36)⟩,⟨Z1260,(R Z6120 u74 74),Z1260,Z1260⟩,⟨(R (R Z2369 u38 38) u42 42),(R Z7069 u74 74),(R (R Z2369 u38 38) u42 42),(R (R Z2369 u38 38) u42 42)⟩,Z3467⟩,⟨⟨(R u79 Z346 79),(R (R (R Z5258 u36 36) u84 84) u96 96),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1499,Z6547,Z1499,Z1499⟩,⟨(R u49 Z2549 49),(R Z7427 u104 104),(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3739⟩,⟨⟨Z590,(R Z5413 u86 86),Z590,Z590⟩,⟨Z1808,Z6721,Z1808,Z1808⟩,⟨(R u113 Z2955 113),(R (R Z7670 u104 104) u116 116),(R u113 Z2955 113),(R u113 Z2955 113)⟩,Z4696⟩,⟨⟨(R u15 Z766 15),(R Z5783 u36 36),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z2095,(R Z6893 u74 74),Z2095,Z2095⟩,(R u127 Z3253 127),(R (R Z4942 u36 36) u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z5004 u96 96),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z922,(R Z5813 u38 38),Z922,Z922⟩,⟨Z2189,Z6961,Z2189,Z2189⟩,(R u127 Z3291 127)⟩,⟨⟨(R u65 Z221 65),Z5137,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1369,Z6256,Z1369,Z1369⟩,⟨(R u63 (R u15 Z2411 15) 63),(R (R Z7115 u74 74) u116 116),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,Z3596⟩,⟨⟨(R u1 Z411 1),(R Z5325 u86 86),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u30 Z1520 30),(R Z6599 u122 122),(R u30 Z1520 30),(R u30 Z1520 30)⟩,⟨(R u49 Z2719 49),(R Z7573 u108 108),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3810⟩,⟨⟨(R u79 Z660 79),(R (R Z5654 u38 38) u96 96),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1900,(R Z6774 u108 108),Z1900,Z1900⟩,⟨Z3073,(R (R Z7753 u104 104) u122 122),Z3073,Z3073⟩,(R Z4798 u86 86)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z5025 u38 38),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1063,Z5890,Z1063,Z1063⟩,⟨Z2252,Z6993,Z2252,Z2252⟩,Z3333⟩,⟨⟨(R Z272 u38 38),(R Z5160 u38 38),(R Z272 u38 38),(R Z272 u38 38)⟩,⟨Z1405,(R Z6343 u118 118),Z1405,Z1405⟩,⟨(R (R Z2502 u104 104) u108 108),(R (R (R Z7170 u74 74) u116 116) u118 118),(R (R Z2502 u104 104) u108 108),(R (R Z2502 u104 104) u108 108)⟩,Z3641⟩,⟨⟨(R Z485 u42 42),(R Z5362 u86 86),(R Z485 u42 42),(R Z485 u42 42)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z6644 u104 104) u116 116),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u63 Z2815 63),(R Z7618 u108 108),(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3848⟩,⟨⟨(R (R Z723 u74 74) u94 94),(R (R Z5721 u38 38) u96 96),(R (R Z723 u74 74) u94 94),(R (R Z723 u74 74) u94 94)⟩,⟨(R (R Z1971 u104 104) u118 118),(R Z6822 u104 104),(R (R Z1971 u104 104) u118 118),(R (R Z1971 u104 104) u118 118)⟩,⟨(R u63 Z3136 63),(R (R (R Z7831 u104 104) u116 116) u122 122),(R u63 Z3136 63),(R u63 Z3136 63)⟩,Z4877⟩⟩,⟨⟨⟨(R u65 Z118 65),Z5054,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u88 Z1162 88),Z6063,(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z2328,(R (R Z7019 u104 104) u116 116),Z2328,Z2328⟩,Z3413⟩,⟨⟨(R u15 Z309 15),(R (R Z5204 u84 84) u86 86),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R (R Z1445 u84 84) u96 96),(R Z6474 u108 108),(R (R Z1445 u84 84) u96 96),(R (R Z1445 u84 84) u96 96)⟩,⟨(R u113 Z2528 113),(R Z7361 u122 122),(R u113 Z2528 113),(R u113 Z2528 113)⟩,Z3697⟩,⟨⟨(R u79 Z557 79),(R (R Z5384 u38 38) u86 86),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1761,(R (R Z6687 u108 108) u122 122),Z1761,Z1761⟩,⟨(R Z2883 u24 24),(R Z7651 u122 122),(R Z2883 u24 24),(R Z2883 u24 24)⟩,Z4108⟩,⟨⟨(R u79 Z751 79),(R Z5762 u36 36),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R Z2025 u104 104),(R (R Z6875 u108 108) u116 116),(R Z2025 u104 104),(R Z2025 u104 104)⟩,(R (R Z3226 u94 94) u122 122),(R Z4925 u84 84)⟩⟩,⟨⟨⟨Z174,(R Z5084 u86 86),Z174,Z174⟩,⟨Z1277,(R Z6140 u74 74),Z1277,Z1277⟩,⟨(R u106 Z2375 106),(R (R Z7075 u74 74) u104 104),(R u106 Z2375 106),(R u106 Z2375 106)⟩,Z3506⟩,⟨⟨Z364,(R (R Z5266 u84 84) u96 96),Z364,Z364⟩,⟨(R u30 Z1504 30),Z6555,(R u30 Z1504 30),(R u30 Z1504 30)⟩,⟨(R u49 Z2597 49),(R Z7432 u118 118),(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3756⟩,⟨⟨(R Z612 u74 74),Z5531,(R Z612 u74 74),(R Z612 u74 74)⟩,⟨Z1815,(R Z6729 u118 118),Z1815,Z1815⟩,⟨Z2978,(R Z7676 u118 118),Z2978,Z2978⟩,(R Z4742 u38 38)⟩,⟨⟨(R u79 Z786 79),(R Z5787 u36 36),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R Z2104 u42 42),(R (R Z6899 u74 74) u118 118),(R Z2104 u42 42),(R Z2104 u42 42)⟩,(R u127 Z3258 127),(R Z4948 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z5009 u96 96),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R Z964 u81 81) u84 84),Z5824,(R (R Z964 u81 81) u84 84),(R (R Z964 u81 81) u84 84)⟩,⟨Z2210,Z6965,Z2210,Z2210⟩,(R u127 Z3296 127)⟩,⟨⟨(R u65 Z232 65),(R Z5146 u96 96),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1388,Z6272,Z1388,Z1388⟩,⟨(R u127 (R u79 Z2437 79) 127),(R (R Z7132 u74 74) u108 108),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,Z3613⟩,⟨⟨(R u1 Z426 1),(R (R Z5330 u36 36) u86 86),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z6616,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨Z2757,Z7593,Z2757,Z2757⟩,Z3816⟩,⟨⟨(R u30 Z677 30),(R Z5669 u36 36),(R u30 Z677 30),(R u30 Z677 30)⟩,⟨Z1911,(R Z6788 u108 108),Z1911,Z1911⟩,⟨Z3088,(R (R Z7762 u108 108) u122 122),Z3088,Z3088⟩,(R Z4855 u96 96)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z5030,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R Z1074 u81 81) u86 86),Z5996,(R (R Z1074 u81 81) u86 86),(R (R Z1074 u81 81) u86 86)⟩,⟨(R (R Z2266 u36 36) u42 42),(R Z6998 u116 116),(R (R Z2266 u36 36) u42 42),(R (R Z2266 u36 36) u42 42)⟩,Z3357⟩,⟨⟨Z282,(R Z5164 u38 38),Z282,Z282⟩,⟨Z1409,(R Z6423 u104 104),Z1409,Z1409⟩,⟨(R u49 Z2509 49),(R Z7300 u104 104),(R u49 Z2509 49),(R u49 Z2509 49)⟩,Z3647⟩,⟨⟨(R u15 Z519 15),(R (R Z5367 u86 86) u96 96),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1712,(R (R Z6652 u104 104) u122 122),Z1712,Z1712⟩,⟨(R u127 Z2840 127),(R (R Z7625 u108 108) u118 118),(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3861⟩,⟨⟨(R u15 Z732 15),(R Z5730 u96 96),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R (R Z1976 u104 104) u118 118),Z6840,(R (R Z1976 u104 104) u118 118),(R (R Z1976 u104 104) u118 118)⟩,⟨(R u127 Z3152 127),(R (R (R Z7848 u108 108) u118 118) u122 122),(R u127 Z3152 127),(R u127 Z3152 127)⟩,Z4899⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z5064 u38 38) u84 84),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R (R u88 (R (R Z1229 u84 84) u86 86) 88) u96 96),(R Z6084 u108 108),(R (R u88 (R (R Z1229 u84 84) u86 86) 88) u96 96),(R (R u88 (R (R Z1229 u84 84) u86 86) 88) u96 96)⟩,⟨Z2344,(R (R Z7029 u108 108) u118 118),Z2344,Z2344⟩,Z3420⟩,⟨⟨(R u79 Z328 79),(R (R Z5226 u38 38) u84 84),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R u30 Z1454 30),(R Z6487 u118 118),(R u30 Z1454 30),(R u30 Z1454 30)⟩,⟨(R u113 Z2537 113),(R (R Z7389 u108 108) u116 116),(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3719⟩,⟨⟨Z576,(R (R Z5389 u38 38) u86 86),Z576,Z576⟩,⟨(R Z1787 u36 36),(R Z6696 u118 118),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u49 Z2914 49),(R Z7658 u118 118),(R u49 Z2914 49),(R u49 Z2914 49)⟩,(R Z4155 u38 38)⟩,⟨⟨(R u79 Z757 79),(R Z5766 u36 36),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z2039,(R (R Z6881 u116 116) u118 118),Z2039,Z2039⟩,(R u63 Z3237 63),(R Z4933 u84 84)⟩⟩,⟨⟨⟨Z182,(R Z5093 u38 38),Z182,Z182⟩,⟨(R Z1287 u81 81),(R (R Z6152 u74 74) u108 108),(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨(R u106 Z2381 106),(R (R Z7080 u74 74) u118 118),(R u106 Z2381 106),(R u106 Z2381 106)⟩,Z3524⟩,⟨⟨(R Z377 u24 24),(R (R Z5274 u36 36) u84 84),(R Z377 u24 24),(R Z377 u24 24)⟩,⟨(R u30 Z1508 30),(R Z6563 u118 118),(R u30 Z1508 30),(R u30 Z1508 30)⟩,⟨(R u113 Z2633 113),Z7447,(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3762⟩,⟨⟨(R Z616 u108 108),(R Z5547 u36 36),(R Z616 u108 108),(R Z616 u108 108)⟩,⟨(R (R Z1867 u104 104) u116 116),(R Z6735 u74 74),(R (R Z1867 u104 104) u116 116),(R (R Z1867 u104 104) u116 116)⟩,⟨(R Z2990 u42 42),(R (R Z7681 u108 108) u122 122),(R Z2990 u42 42),(R Z2990 u42 42)⟩,(R Z4757 u96 96)⟩,⟨⟨(R u79 Z793 79),(R Z5792 u38 38),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R u106 Z2110 106),Z6923,(R u106 Z2110 106),(R u106 Z2110 106)⟩,(R u127 Z3263 127),(R Z4968 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z5013 u36 36),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z978,Z5853,Z978,Z978⟩,⟨Z2229,Z6973,Z2229,Z2229⟩,Z3319⟩,⟨⟨(R u65 Z239 65),(R Z5151 u36 36),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1393,(R Z6284 u116 116),Z1393,Z1393⟩,⟨Z2454,(R (R Z7136 u74 74) u122 122),Z2454,Z2454⟩,Z3618⟩,⟨⟨(R u65 Z450 65),(R Z5348 u86 86),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z6628 u122 122),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R Z2776 u38 38),(R Z7603 u118 118),(R Z2776 u38 38),(R Z2776 u38 38)⟩,Z3829⟩,⟨⟨(R u30 Z691 30),(R Z5679 u38 38),(R u30 Z691 30),(R u30 Z691 30)⟩,⟨Z1919,Z6808,Z1919,Z1919⟩,⟨(R (R (R Z3118 u108 108) u116 116) u122 122),(R (R Z7767 u116 116) u122 122),(R (R (R Z3118 u108 108) u116 116) u122 122),(R (R (R Z3118 u108 108) u116 116) u122 122)⟩,(R Z4864 u36 36)⟩⟩,⟨⟨⟨Z88,Z5045,Z88,Z88⟩,⟨Z1086,(R Z6020 u116 116),Z1086,Z1086⟩,⟨Z2300,(R Z7006 u116 116),Z2300,Z2300⟩,Z3375⟩,⟨⟨Z291,(R (R Z5194 u84 84) u86 86),Z291,Z291⟩,⟨Z1413,(R Z6440 u116 116),Z1413,Z1413⟩,⟨(R u49 Z2515 49),(R Z7331 u122 122),(R u49 Z2515 49),(R u49 Z2515 49)⟩,Z3684⟩,⟨⟨(R u79 Z539 79),(R (R (R Z5373 u36 36) u38 38) u86 86),(R u79 Z539 79),(R u79 Z539 79)⟩,⟨(R (R Z1736 u36 36) u42 42),(R Z6664 u116 116),(R (R Z1736 u36 36) u42 42),(R (R Z1736 u36 36) u42 42)⟩,⟨(R u127 Z2852 127),(R Z7629 u122 122),(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3866⟩,⟨⟨(R u79 Z743 79),(R Z5752 u96 96),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1989,(R Z6845 u116 116),Z1989,Z1989⟩,(R u127 Z3166 127),(R Z4912 u38 38)⟩⟩,⟨⟨⟨Z153,(R Z5075 u86 86),Z153,Z153⟩,⟨Z1235,(R Z6100 u122 122),Z1235,Z1235⟩,⟨Z2351,(R Z7055 u74 74),Z2351,Z2351⟩,Z3445⟩,⟨⟨(R u79 Z340 79),(R Z5245 u84 84),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R Z1494 u94 94),Z6539,(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨(R u49 Z2543 49),(R Z7422 u122 122),(R u49 Z2543 49),(R u49 Z2543 49)⟩,Z3727⟩,⟨⟨Z585,(R Z5404 u86 86),Z585,Z585⟩,⟨Z1797,(R (R Z6712 u118 118) u122 122),Z1797,Z1797⟩,⟨(R u49 Z2926 49),(R Z7665 u118 118),(R u49 Z2926 49),(R u49 Z2926 49)⟩,(R Z4605 u38 38)⟩,⟨⟨(R u15 Z762 15),(R Z5777 u36 36),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R (R Z2052 u36 36) u38 38),(R Z6888 u74 74),(R (R Z2052 u36 36) u38 38),(R (R Z2052 u36 36) u38 38)⟩,(R u127 Z3249 127),(R Z4937 u86 86)⟩⟩,⟨⟨⟨(R Z191 u84 84),(R Z5106 u38 38),(R Z191 u84 84),(R Z191 u84 84)⟩,⟨Z1298,(R (R Z6163 u74 74) u118 118),Z1298,Z1298⟩,⟨Z2389,(R (R Z7104 u74 74) u116 116),Z2389,Z2389⟩,Z3553⟩,⟨⟨(R u88 Z385 88),(R (R Z5281 u38 38) u84 84),(R u88 Z385 88),(R u88 Z385 88)⟩,⟨(R u30 Z1512 30),(R Z6576 u104 104),(R u30 Z1512 30),(R u30 Z1512 30)⟩,⟨Z2654,(R Z7452 u122 122),Z2654,Z2654⟩,Z3767⟩,⟨⟨Z643,(R Z5600 u96 96),Z643,Z643⟩,⟨Z1871,(R Z6742 u74 74),Z1871,Z1871⟩,⟨(R u63 Z3037 63),Z7733,(R u63 Z3037 63),(R u63 Z3037 63)⟩,(R (R Z4768 u84 84) u86 86)⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z5803 u38 38),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u106 Z2116 106),Z6933,(R u106 Z2116 106),(R u106 Z2116 106)⟩,(R u63 Z3267 63),(R Z4982 u38 38)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p21511 ok21511)
