import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1_H4_R1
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
private def s34745 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3195179) (lf 1098997064119549972) (lf 57349)) (node (lf 160535408869380) (lf 1135019267223158860) (lf 160535408869380) (lf 160535408869380)) (node (lf 5167996997) (lf 138553095848026) (lf 5167996997) (lf 5167996997)) (node (lf 1925227) (lf 1098987168514957382) (lf 1925227) (lf 1925227))) (node (node (lf 79174032212100) (lf 3391835) (lf 6936804531906789441586) (lf 79174032212100)) (node (lf 1974465) (lf 131951059927056) (lf 1974465) (lf 1974465)) (node (lf 102158438020456222141603906) (lf 1004410478170505224) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 8389566579) (lf 882780298318872584) (lf 8389566579) (lf 8389566579))) (node (node (lf 10805715081) (lf 837759150552727568) (lf 7748515319844572790844) (lf 10805715081)) (node (lf 12953526455) (lf 864791188308672552) (lf 12953526455) (lf 12953526455)) (node (lf 51133398278219) (lf 107764957872148) (lf 51133398278219) (lf 51133398278219)) (node (lf 2056315) (lf 9003056017858387312648) (lf 2056315) (lf 2056315))) (node (node (lf 18143888187405) (lf 1080971124630487086) (lf 18143888187405) (lf 18143888187405)) (node (lf 141300197728441) (lf 113261912113206) (lf 141300197728441) (lf 141300197728441)) (node (lf 1925349) (lf 1099000916571226162) (lf 1925349) (lf 1925349)) (node (lf 1958111) (lf 828753594659684372) (lf 1958111) (lf 1958111)))) (node (node (node (lf 1204363) (lf 3359035) (lf 7969795171841569341478) (lf 1204363)) (node (lf 3825541159) (lf 981902379597906006) (lf 3825541159) (lf 3825541159)) (node (lf 59929625468997) (lf 1135019264605683788) (lf 59929625468997) (lf 59929625468997)) (node (lf 13429788193594314408012) (lf 1004421478253002834) (lf 13429788193594314408012) (lf 13429788193594314408012))) (node (node (lf 7453250302387237781643) (lf 3342691) (lf 7969885250431186681906) (lf 7453250302387237781643)) (node (lf 1089971177395601554) (lf 837755296490520604) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 48933972369429) (lf 122604674187272) (lf 48933972369429) (lf 48933972369429)) (node (lf 8121147479) (lf 747672312182259720) (lf 8121147479) (lf 8121147479))) (node (node (lf 5704425477) (lf 1116982327450206224) (lf 8560262131081817030716) (lf 5704425477)) (node (lf 103916399648923) (lf 1080969471201902632) (lf 103916399648923) (lf 103916399648923)) (node (lf 9224371956382669815962) (lf 7248535572) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 16846119099) (lf 6789149493632830849036) (lf 16846119099) (lf 16846119099))) (node (node (lf 846764701413228684) (lf 12483584058) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 55531042086981) (lf 12482936890) (lf 55531042086981) (lf 55531042086981)) (node (lf 7315726437) (lf 105015709368376) (lf 7315726437) (lf 7315726437)) (node (lf 17249018097) (lf 828760191729549332) (lf 17249018097) (lf 17249018097)))) (node (node (node (lf 565253) (lf 3293509) (lf 8117414160427787976742) (lf 565253)) (node (lf 12550791339) (lf 1135043458626453624) (lf 12550791339) (lf 12550791339)) (node (lf 7449731143) (lf 1135026961187029076) (lf 7449731143) (lf 7449731143)) (node (lf 16040911023) (lf 1098997069152944216) (lf 16040911023) (lf 16040911023))) (node (node (lf 112710479126669) (lf 3424627) (lf 7969840217733447778360) (lf 112710479126669)) (node (lf 11363716799950966112276) (lf 8855274910680699322396) (lf 11363716799950966112276) (lf 11363716799950966112276)) (node (lf 64327135043605) (lf 909832137485139980) (lf 64327135043605) (lf 64327135043605)) (node (lf 66528440295513) (lf 8560117987306438590472) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 12416376969) (lf 981874339434151964) (lf 8560262135479863541828) (lf 12416376969)) (node (lf 8389107771) (lf 117653516222504) (lf 8389107771) (lf 8389107771)) (node (lf 53332555702301) (lf 1004418176765280294) (lf 53332555702301) (lf 53332555702301)) (node (lf 139105067245757) (lf 828739304498331660) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 1319067) (lf 105564055699520) (lf 1319067) (lf 1319067)) (node (lf 12027736546106338197510) (lf 9150503900445091135552) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 7986815079) (lf 1098983325056270396) (lf 7986815079) (lf 7986815079)) (node (lf 3211529) (lf 1044936275599491092) (lf 3211529) (lf 3211529)))) (node (node (node (lf 11208351879) (lf 3293521) (lf 6789203553321033809962) (lf 11208351879)) (node (lf 11142328850567594819598) (lf 95667175669776) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 7583948817) (lf 12818677855) (lf 7583948817) (lf 7583948817)) (node (lf 7986896979) (lf 134148204101727) (lf 7986896979) (lf 7986896979))) (node (node (lf 13892722831) (lf 3539325) (lf 909828287046959160) (lf 13892722831)) (node (lf 7010591510958326464662) (lf 918820091528314908) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 8191327264458147414166) (lf 1099000914021089292) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 141303956283625) (lf 8560172030501967134728) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 3959660571) (lf 1597480) (lf 972892975481421906) (lf 3959660571)) (node (lf 1135012671898730652) (lf 7527136368864564609070) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 1826911) (lf 1044957720505810986) (lf 1826911) (lf 1826911)) (node (lf 1007727) (lf 8117477196528920117260) (lf 1007727) (lf 1007727))) (node (node (lf 2214830097) (lf 1335392) (lf 2214830097) (lf 2214830097)) (node (lf 99740291233317385855918146) (lf 136353267253326) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 66528037642343) (lf 107764958199876) (lf 66528037642343) (lf 66528037642343)) (node (lf 3375389) (lf 107759387836436) (lf 3375389) (lf 3375389))))) (node (node (node (node (lf 155655) (lf 3440943) (lf 127550597431316) (lf 155655)) (node (lf 56628003282983) (lf 981897981551394894) (lf 56628003282983) (lf 56628003282983)) (node (lf 51132458688581) (lf 136355548954736) (lf 51132458688581) (lf 51132458688581)) (node (lf 7315742763) (lf 1004421477716131914) (lf 7315742763) (lf 7315742763))) (node (node (lf 2885804043) (lf 3244381) (lf 7969822200036403380274) (lf 2885804043)) (node (lf 1466419) (lf 9298077826646756917264) (lf 1466419) (lf 1466419)) (node (lf 102158438020456222074355730) (lf 909801897895477256) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 8121131093) (lf 972852292208459784) (lf 8121131093) (lf 8121131093))) (node (node (lf 5570207763) (lf 10939924496) (lf 882808888305942588) (lf 5570207763)) (node (lf 136352328261814) (lf 100062001020968) (lf 136352328261814) (lf 136352328261814)) (node (lf 138003542139091) (lf 122609103093780) (lf 138003542139091) (lf 138003542139091)) (node (lf 8389615675) (lf 828739301008375820) (lf 8389615675) (lf 8389615675))) (node (node (lf 51131384569869) (lf 13087719478) (lf 51131384569869) (lf 51131384569869)) (node (lf 17248559289) (lf 136351656640566) (lf 17248559289) (lf 17248559289)) (node (lf 1925351) (lf 1004410481391730744) (lf 1925351) (lf 1925351)) (node (lf 8658067569) (lf 972868784883023892) (lf 8658067569) (lf 8658067569)))) (node (node (node (lf 1597587) (lf 3522875) (lf 6936804525309719674918) (lf 1597587)) (node (lf 57727112241161) (lf 119857706958938) (lf 57727112241161) (lf 57727112241161)) (node (lf 121509793849541) (lf 113256140800078) (lf 121509793849541) (lf 121509793849541)) (node (lf 7584211047) (lf 122609640243282) (lf 7584211047) (lf 7584211047))) (node (node (lf 81000833945388945089052676) (lf 3309929) (lf 9002956961756329164850) (lf 81000833945388945089052676)) (node (lf 499763) (lf 85767544438812) (lf 499763) (lf 499763)) (node (lf 64327135158341) (lf 105012755857420) (lf 64327135158341) (lf 64327135158341)) (node (lf 7986798647) (lf 8560054936911655288840) (lf 7986798647) (lf 7986798647))) (node (node (lf 5838659603) (lf 819744752848519196) (lf 9003056046445689634876) (lf 5838659603)) (node (lf 138001260109995) (lf 13825065000) (lf 138001260109995) (lf 138001260109995)) (node (lf 68725987057755) (lf 134148203995156) (lf 68725987057755) (lf 68725987057755)) (node (lf 70926889558125) (lf 6936741460621285212172) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 990895282651873420) (lf 927848738104918074) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 11953940561512599404548) (lf 102261024522298) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 7852630117) (lf 1099000916973879352) (lf 7852630117) (lf 7852630117)) (node (lf 3162371) (lf 945853783786012692) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1105927) (lf 3227975) (lf 7748515307749944885286) (lf 1105927)) (node (lf 8633913991695749628042) (lf 702640712344371216) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 131405532717199) (lf 981902372954128470) (lf 131405532717199) (lf 131405532717199)) (node (lf 62129856946281) (lf 1044957723861254236) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 13758472325) (lf 3375481) (lf 9002857885863061717048) (lf 13758472325)) (node (lf 65424633258023) (lf 864776895999770652) (lf 65424633258023) (lf 65424633258023)) (node (lf 48934106587207) (lf 972854491702034444) (lf 48934106587207) (lf 48934106587207)) (node (lf 113643749955258445950943320) (lf 7305757404690416893960) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 14563942537) (lf 1080953531236483100) (lf 990899677409542212) (lf 14563942537)) (node (lf 68723839311901) (lf 136347495596072) (lf 68723839311901) (lf 68723839311901)) (node (lf 68725718556701) (lf 122606687453222) (lf 68725718556701) (lf 68725718556701)) (node (lf 141304224522429) (lf 8560136003903971360780) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 1826977) (lf 105559559266368) (lf 1826977) (lf 1826977)) (node (lf 127007486173319) (lf 13690896460) (lf 127007486173319) (lf 127007486173319)) (node (lf 6912794663) (lf 1004411581708681284) (lf 6912794663) (lf 6912794663)) (node (lf 3178765) (lf 891816085010481172) (lf 3178765) (lf 3178765)))) (node (node (node (lf 13356032135) (lf 3227987) (lf 7969822195638356869162) (lf 13356032135)) (node (lf 11745419407) (lf 819734302656217104) (lf 11745419407) (lf 11745419407)) (node (lf 7584096273) (lf 74773166194696) (lf 7584096273) (lf 7584096273)) (node (lf 16577896691) (lf 6789032397843495747592) (lf 16577896691) (lf 16577896691))) (node (node (lf 13892968591) (lf 3441023) (lf 8560235107285029503032) (lf 13892968591)) (node (lf 9076653868811560468630) (lf 927827290783072284) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1777753) (lf 93464864047124) (lf 1777753) (lf 1777753)) (node (lf 136905641238713) (lf 9002902895471056437256) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 6107389979) (lf 119857706909736) (lf 9003056058540317540434) (lf 6107389979)) (node (lf 516143) (lf 11677728814) (lf 516143) (lf 516143)) (node (lf 778319) (lf 1004403883919212594) (lf 778319) (lf 778319)) (node (lf 2105595) (lf 8560235083095773691916) (lf 2105595) (lf 2105595))) (node (node (lf 6509830161) (lf 16644333688) (lf 6509830161) (lf 6509830161)) (node (lf 99740291233317385788735498) (lf 786516) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 108807751488355205487820840) (lf 1098986069003329604) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3359007) (lf 945866977925742612) (lf 3359007) (lf 3359007))))) (node (node (node (node (lf 1138821) (lf 3375413) (lf 6789167522324991524902) (lf 1138821)) (node (lf 10847144907794660253702) (lf 117660831105108) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 51132458688525) (lf 981896874993287244) (lf 51132458688525) (lf 51132458688525)) (node (lf 16846250187) (lf 1044946171204460618) (lf 16846250187) (lf 16846250187))) (node (node (lf 10403029131) (lf 3408225) (lf 9002839868166017318962) (lf 10403029131)) (node (lf 7718002739) (lf 79171280338960) (lf 7718002739) (lf 7718002739)) (node (lf 1089990970954113218) (lf 972852292678778888) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 139104933028069) (lf 1098953083653881864) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 12013723795) (lf 927848735286345744) (lf 8117477222917199183932) (lf 12013723795)) (node (lf 67624059232299) (lf 918836583665713192) (lf 67624059232299) (lf 67624059232299)) (node (lf 138003542139035) (lf 118760074313748) (lf 138003542139035) (lf 138003542139035)) (node (lf 16980599027) (lf 909804095509004300) (lf 16980599027) (lf 16980599027))) (node (node (lf 85837127663781805736280076) (lf 107214598209590) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 581699) (lf 9150503894947532996662) (lf 581699) (lf 581699)) (node (lf 1990891) (lf 1004413779926663224) (lf 1990891) (lf 1990891)) (node (lf 8658034785) (lf 1098969576328445972) (lf 8658034785) (lf 8658034785)))) (node (node (node (lf 1409359877) (lf 3440961) (lf 8560118003799113007142) (lf 1409359877)) (node (lf 10920940896786378440712) (lf 1135026965952036954) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 120960038027460) (lf 981897974907617358) (lf 120960038027460) (lf 120960038027460)) (node (lf 7449731119) (lf 990910678095855704) (lf 7449731119) (lf 7449731119))) (node (node (lf 9887797112474236461060) (lf 3244397) (lf 9003001997752602951730) (lf 9887797112474236461060)) (node (lf 7852154901) (lf 1134992876326158364) (lf 7852154901) (lf 7852154901)) (node (lf 64327672078421) (lf 860285394758287372) (lf 64327672078421) (lf 64327672078421)) (node (lf 16712130775) (lf 7231925392399170682888) (lf 16712130775) (lf 16712130775))) (node (node (lf 1237127) (lf 13087506460) (lf 909834884116725828) (lf 1237127)) (node (lf 9224227824150620029082) (lf 786472) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 51133398294557) (lf 801731999512805414) (lf 51133398294557) (lf 51133398294557)) (node (lf 68726792364093) (lf 9002812825677532119052) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 270351) (lf 107214866743354) (lf 270351) (lf 270351)) (node (lf 125358017388738) (lf 113262583201856) (lf 125358017388738) (lf 125358017388738)) (node (lf 958565) (lf 1004418178241675324) (lf 958565) (lf 958565)) (node (lf 3227907) (lf 1098976173398310932) (lf 3227907) (lf 3227907)))) (node (node (node (lf 4764803079) (lf 3162443) (lf 9002956955159259398182) (lf 4764803079)) (node (lf 12617859212) (lf 9297861653864642740240) (lf 12617859212) (lf 12617859212)) (node (lf 1071978770998050958) (lf 1080983764853325914) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 8657969261) (lf 1098999263142862940) (lf 8657969261) (lf 8657969261))) (node (node (lf 3154239499) (lf 3539321) (lf 8117450199120411656248) (lf 3154239499)) (node (lf 93696104730989123407757334) (lf 112160655638556) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 103367511432038939215052822) (lf 1044940126306500620) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 113643749955258445145505848) (lf 8560136001704948105224) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 118757994446984) (lf 1135014318951071772) (lf 1098986069003436100) (lf 118757994446984)) (node (lf 139101174472891) (lf 119853210615848) (lf 139101174472891) (lf 139101174472891)) (node (lf 121510733389981) (lf 860288695306485802) (lf 121510733389981) (lf 121510733389981)) (node (lf 1153060609606779068) (lf 7748515293456293724172) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 1826971) (lf 1135012670153392192) (lf 1826971) (lf 1826971)) (node (lf 1035945575395639430) (lf 131955086458956) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 15638257831) (lf 1004418178778546244) (lf 15638257831) (lf 15638257831)) (node (lf 3326221) (lf 990895278289027092) (lf 3326221) (lf 3326221)))) (node (node (node (lf 22541129293829) (lf 3408215) (lf 9002839863767970807850) (lf 22541129293829)) (node (lf 131403384938639) (lf 864770299735310352) (lf 131403384938639) (lf 131403384938639)) (node (lf 1513271053890732048) (lf 860285394489851912) (lf 1513271053890732048) (lf 1513271053890732048)) (node (lf 16577880275) (lf 8559919828922833928200) (lf 16577880275) (lf 16577880275))) (node (node (lf 18143082815497) (lf 89620667195420) (lf 9002983986652628320312) (lf 18143082815497)) (node (lf 8120639543) (lf 1080949679992766492) (lf 8120639543) (lf 8120639543)) (node (lf 66526963769429) (lf 122607492284436) (lf 66526963769429) (lf 66526963769429)) (node (lf 141303956054201) (lf 7969939270536971042824) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 14698127515) (lf 136350381572136) (lf 1044953868054364248) (lf 14698127515)) (node (lf 1564847) (lf 7600977388355065577518) (lf 1564847) (lf 1564847)) (node (lf 6510321753) (lf 891817741525762098) (lf 6510321753) (lf 6510321753)) (node (lf 2105535) (lf 972854492574449676) (lf 2105535) (lf 2105535))) (node (node (lf 12953329821) (lf 927853686511222860) (lf 12953329821) (lf 12953329821)) (node (lf 129207314784459) (lf 119861129461846) (lf 129207314784459) (lf 129207314784459)) (node (lf 136905372803303) (lf 1004421477447696454) (lf 136905372803303) (lf 136905372803303)) (node (lf 3195173) (lf 972892974139195412) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 1138823) (lf 3424567) (lf 6789203551122010554406) (lf 1138823)) (node (lf 1035927981531652258) (lf 13087014996) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 5167947789) (lf 8043744298613848326220) (lf 5167947789) (lf 5167947789)) (node (lf 68727060930637) (lf 122609103372362) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 13624270987) (lf 3162467) (lf 9002857882564526833714) (lf 13624270987)) (node (lf 133603213631667) (lf 963849491537641488) (lf 133603213631667) (lf 133603213631667)) (node (lf 8929206034056095482002) (lf 1044940126038065160) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 136355885498596) (lf 7231871349203642138632) (lf 136355885498596) (lf 136355885498596))) (node (node (lf 14161436819) (lf 981874338628845584) (lf 7969939299124273365052) (lf 14161436819)) (node (lf 94905178124558541550665770) (lf 918839882200645672) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 9224371956933029675210) (lf 122610311200788) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 16846315739) (lf 1044912086343385100) (lf 16846315739) (lf 16846315739))) (node (node (lf 121508719730843) (lf 1080963977066709046) (lf 121508719730843) (lf 121508719730843)) (node (lf 1630403) (lf 8855301948771138011194) (lf 1630403) (lf 1630403)) (node (lf 1990819) (lf 1004421476508172344) (lf 1990819) (lf 1990819)) (node (lf 8657838145) (lf 972870983906312212) (lf 8657838145) (lf 8657838145)))) (node (node (node (lf 106501) (lf 3178821) (lf 7305757421183091310630) (lf 106501)) (node (lf 1342104577880973322) (lf 136352529055840) (lf 1342104577880973322) (lf 1342104577880973322)) (node (lf 990904631520952460) (lf 117654187327572) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 16175194287) (lf 1044957723592818776) (lf 16175194287) (lf 16175194287))) (node (node (lf 112710479093899) (lf 3285391) (lf 7231970454783723536440) (lf 112710479093899)) (node (lf 7852204053) (lf 7084387479601361141788) (lf 7852204053) (lf 7852204053)) (node (lf 64327403610133) (lf 882782499154460684) (lf 64327403610133) (lf 64327403610133)) (node (lf 16577781975) (lf 7231952413996934955016) (lf 16577781975) (lf 16577781975))) (node (node (lf 14429642899) (lf 927848736091652124) (lf 8560235113882099269700) (lf 14429642899)) (node (lf 4362575931) (lf 927853678659469352) (lf 4362575931) (lf 4362575931)) (node (lf 53332555767885) (lf 882796792805621798) (lf 53332555767885) (lf 53332555767885)) (node (lf 114852675792889672121417788) (lf 7453313345080875483148) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 778267) (lf 12886237248) (lf 778267) (lf 778267)) (node (lf 1026932878448541828) (lf 12885688384) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 16443547845) (lf 1004423675799896124) (lf 16443547845) (lf 16443547845)) (node (lf 3318163) (lf 909828284765110292) (lf 3318163) (lf 3318163)))) (node (node (node (lf 9597689991) (lf 3178833) (lf 9003001991155533185062) (lf 9597689991)) (node (lf 61026049810447) (lf 79170474672144) (lf 61026049810447) (lf 61026049810447)) (node (lf 7583948877) (lf 122607895044152) (lf 7583948877) (lf 7583948877)) (node (lf 140753663541480) (lf 1099005865245966440) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 5301985295) (lf 3391869) (lf 7969885253729721565240) (lf 5301985295)) (node (lf 101717107859607) (lf 10469769244) (lf 101717107859607) (lf 101717107859607)) (node (lf 119311441649815) (lf 76973062479884) (lf 119311441649815) (lf 119311441649815)) (node (lf 136905775554745) (lf 7453367386077380771848) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 118759605141640) (lf 107214866432040) (lf 972888577434910794) (lf 118759605141640)) (node (lf 12953559197) (lf 1135043453861691432) (lf 12953559197) (lf 12953559197)) (node (lf 121510666272924) (lf 972882534281707562) (lf 121510666272924) (lf 121510666272924)) (node (lf 1056887) (lf 882782500026875916) (lf 1056887) (lf 1056887))) (node (node (lf 1564815) (lf 13826023502) (lf 1564815) (lf 1564815)) (node (lf 58829174317131) (lf 117661569302606) (lf 58829174317131) (lf 58829174317131)) (node (lf 16577781927) (lf 1004423676336767044) (lf 16577781927) (lf 16577781927)) (node (lf 3195157) (lf 945863679390810132) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1188972292462395396) (lf 3211609) (lf 9002983978956046925866) (lf 1188972292462395396)) (node (lf 1974447) (lf 9664364560) (lf 1974447) (lf 1974447)) (node (lf 63228026216531) (lf 860290892048072712) (lf 63228026216531) (lf 63228026216531)) (node (lf 16309182643) (lf 765686706262409224) (lf 16309182643) (lf 16309182643))) (node (node (lf 9731956873) (lf 734172510832263184) (lf 1044936275868319800) (lf 9731956873)) (node (lf 4362543145) (lf 9298140883638609985564) (lf 4362543145) (lf 4362543145)) (node (lf 1549304248956297302) (lf 122607894986772) (lf 1549304248956297302) (lf 1549304248956297302)) (node (lf 9445854497302812229816) (lf 9002983960264349253640) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 14698111115) (lf 927848737299611694) (lf 1098999263142969436) (lf 14698111115)) (node (lf 96718788228421268288241696) (lf 105565330604086) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 876647) (lf 1004423675128807474) (lf 876647) (lf 876647)) (node (lf 2056383) (lf 9003056020057410568204) (lf 2056383) (lf 2056383))) (node (node (lf 1400995) (lf 981896879892283468) (lf 1400995) (lf 1400995)) (node (lf 8634004080183119200394) (lf 138552827412566) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 131957033582820) (lf 1044957722384859206) (lf 131957033582820) (lf 131957033582820)) (node (lf 3162407) (lf 1098993765584617492) (lf 3162407) (lf 3162407)))))) (node (node (node (node (node (lf 90117) (lf 3309867) (lf 1044956066809085972) (lf 90117)) (node (lf 1368103) (lf 1135019269370642508) (lf 1368103) (lf 1368103)) (node (lf 6241755211) (lf 16107044960) (lf 6241755211) (lf 6241755211)) (node (lf 7449976939) (lf 1099000917913403462) (lf 7449976939) (lf 7449976939))) (node (node (lf 1138699) (lf 3440987) (lf 7231952437086679138354) (lf 1138699)) (node (lf 1974417) (lf 136349106503696) (lf 1974417) (lf 1974417)) (node (lf 102157552558725185994768402) (lf 891817738707189768) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 68727597867093) (lf 891787497707831304) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 720655664502898824) (lf 878304191582781456) (lf 7969876248729490063420) (lf 720655664502898824)) (node (lf 136902151184567) (lf 12214255656) (lf 136902151184567) (lf 136902151184567)) (node (lf 104576584825608357357961242) (lf 107758515421204) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 8389615731) (lf 1098953083654602760) (lf 8389615731) (lf 8389615731))) (node (node (lf 33537050976269) (lf 837769597188259894) (lf 33537050976269) (lf 33537050976269)) (node (lf 12953559201) (lf 12214501430) (lf 12953559201) (lf 12953559201)) (node (lf 1990885) (lf 1004406083345154104) (lf 1990885) (lf 1990885)) (node (lf 1958079) (lf 846767993437601812) (lf 1958079) (lf 1958079)))) (node (node (node (lf 1335435) (lf 3391803) (lf 8560090982201348735014) (lf 1335435)) (node (lf 2751782921) (lf 117658683703382) (lf 2751782921) (lf 2751782921)) (node (lf 51132458639373) (lf 9298276018015710412876) (lf 51132458639373) (lf 51132458639373)) (node (lf 13429788191944845590604) (lf 1004423677276291154) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 1155085) (lf 3178857) (lf 9002902918560800620594) (lf 1155085)) (node (lf 1089973376418857106) (lf 864776894657396764) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 51132995625029) (lf 1098983321566609416) (lf 51132995625029) (lf 51132995625029)) (node (lf 8121147447) (lf 9002758780282980319240) (lf 8121147447) (lf 8121147447))) (node (node (lf 10182981046450943836164) (lf 1134996725959720976) (lf 9002983988851651575868) (lf 10182981046450943836164)) (node (lf 138001394393267) (lf 1116998268757737512) (lf 138001394393267) (lf 138001394393267)) (node (lf 1810525) (lf 14966161428) (lf 1810525) (lf 1810525)) (node (lf 9298289549712696230074) (lf 6936723446222775697420) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 990879889489084556) (lf 13087752250) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 46734412128261) (lf 12483035194) (lf 46734412128261) (lf 46734412128261)) (node (lf 7852597349) (lf 122607895412792) (lf 7852597349) (lf 7852597349)) (node (lf 17249018049) (lf 846774590507466772) (lf 17249018049) (lf 17249018049)))) (node (node (node (lf 9463472261) (lf 3342661) (lf 8560136018197622521894) (lf 9463472261)) (node (lf 15772016811) (lf 702640709391581200) (lf 15772016811) (lf 15772016811)) (node (lf 61028197556295) (lf 131948912312404) (lf 61028197556295) (lf 61028197556295)) (node (lf 16040714415) (lf 1098997064119607384) (lf 16040714415) (lf 16040714415))) (node (node (lf 13758505101) (lf 3539315) (lf 8117414170323392626744) (lf 13758505101)) (node (lf 1499191) (lf 9297996768450533867548) (lf 1499191) (lf 1499191)) (node (lf 102762974726248130400632900) (lf 1004413776973873164) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 66528306077785) (lf 828737105475076104) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 14563860617) (lf 89620667432988) (lf 972885278900027460) (lf 14563860617)) (node (lf 68723570860061) (lf 119852807913512) (lf 68723570860061) (lf 68723570860061)) (node (lf 68725987057693) (lf 1004421475300212774) (lf 68725987057693) (lf 68725987057693)) (node (lf 139105067049149) (lf 9002839847275296391180) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 1319063) (lf 963875884313002048) (lf 1319063) (lf 1319063)) (node (lf 12027736550504384708614) (lf 9298077853035035983936) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 7047274567) (lf 1099000917242314812) (lf 7047274567) (lf 7047274567)) (node (lf 3227913) (lf 101162317971476) (lf 3227913) (lf 3227913)))) (node (node (node (lf 13355835527) (lf 3342673) (lf 6936777505910978658346) (lf 13355835527)) (node (lf 11745452199) (lf 7527055287578597376016) (lf 11745452199) (lf 11745452199)) (node (lf 7584096333) (lf 630578720997998600) (lf 7584096333) (lf 7584096333)) (node (lf 8255332435) (lf 134155384815724) (lf 8255332435) (lf 8255332435))) (node (node (lf 13892706443) (lf 3359103) (lf 9002920936257845018680) (lf 13892706443)) (node (lf 9076653869361651925158) (lf 8043699236229295472668) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 9076798002144061571222) (lf 105014500835348) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 141303956283609) (lf 882780301003620360) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 6107144219) (lf 112161125400616) (lf 9002984000946279481426) (lf 6107144219)) (node (lf 532543) (lf 112161863598126) (lf 532543) (lf 532543)) (node (lf 794719) (lf 93465736896554) (lf 794719) (lf 794719)) (node (lf 1007711) (lf 8560199054298754662412) (lf 1007711) (lf 1007711))) (node (node (lf 4362346525) (lf 1597536) (lf 4362346525) (lf 4362346525)) (node (lf 99739700883462732043010058) (lf 138552290541646) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 62129454243881) (lf 107759388057668) (lf 62129454243881) (lf 62129454243881)) (node (lf 3391773) (lf 1098986069003108372) (lf 3391773) (lf 3391773))))) (node (node (node (node (lf 155659) (lf 3457327) (lf 1099005860212703252) (lf 155659)) (node (lf 56628540203047) (lf 113262784675918) (lf 56628540203047) (lf 56628540203047)) (node (lf 59928551710789) (lf 138554572243056) (lf 59928551710789) (lf 59928551710789)) (node (lf 7181262891) (lf 990902975072010314) (lf 7181262891) (lf 7181262891))) (node (node (lf 2885902347) (lf 3277149) (lf 8117396152626348228658) (lf 2885902347)) (node (lf 3959873587) (lf 927820693713305616) (lf 3959873587) (lf 3959873587)) (node (lf 133605361377491) (lf 1004413776705437704) (lf 133605361377491) (lf 133605361377491)) (node (lf 8389566549) (lf 990866690986377224) (lf 8389566549) (lf 8389566549))) (node (node (lf 3422740499) (lf 13087408144) (lf 9002893916859104002108) (lf 3422740499)) (node (lf 1531963) (lf 1116992771199516712) (lf 1531963) (lf 1531963)) (node (lf 121510733439131) (lf 115461539381268) (lf 121510733439131) (lf 121510733439131)) (node (lf 8255332443) (lf 846753699786293260) (lf 8255332443) (lf 8255332443))) (node (node (lf 85835946946058649289785356) (lf 918834390481076278) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 9445602264933595545760) (lf 138550679928886) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 1990887) (lf 891817741928415288) (lf 1990887) (lf 1990887)) (node (lf 8658067553) (lf 990883183660941332) (lf 8658067553) (lf 8658067553)))) (node (node (node (lf 7158066364012550996100) (lf 3350935) (lf 7231952430489609371686) (lf 7158066364012550996100)) (node (lf 3825541129) (lf 119859854442586) (lf 3825541129) (lf 3825541129)) (node (lf 112713566560397) (lf 1080977167783460942) (lf 112713566560397) (lf 112713566560397)) (node (lf 7584211023) (lf 1098993770618060882) (lf 7584211023) (lf 7584211023))) (node (node (lf 9887797105876965343236) (lf 3342697) (lf 8117540267814424346674) (lf 9887797105876965343236)) (node (lf 7852236851) (lf 963856087935942684) (lf 7852236851) (lf 7852236851)) (node (lf 46734814781461) (lf 76972189450252) (lf 46734814781461) (lf 46734814781461)) (node (lf 7986667575) (lf 9002776794681489833992) (lf 7986667575) (lf 7986667575))) (node (node (lf 3691175943) (lf 837759151358033948) (lf 1098981670956924988) (lf 3691175943)) (node (lf 138001260109979) (lf 688168) (lf 138001260109979) (lf 138001260109979)) (node (lf 53332555816989) (lf 134155384815636) (lf 53332555816989) (lf 53332555816989)) (node (lf 68727329366109) (lf 6789203536828359393292) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 990895282853224588) (lf 102265520816186) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 11953940565910645915652) (lf 1135009369000935482) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 7315693637) (lf 1004410481660166204) (lf 7315693637) (lf 7315693637)) (node (lf 3187075) (lf 972875381952888852) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1006706695) (lf 3260743) (lf 7969876236634862157862) (lf 1006706695)) (node (lf 1548459) (lf 8043483056850111528976) (lf 1548459) (lf 1548459)) (node (lf 131405532684431) (lf 1080981565830070358) (lf 131405532684431) (lf 131405532684431)) (node (lf 7584211053) (lf 120953527591004) (lf 7584211053) (lf 7584211053))) (node (node (lf 13758603405) (lf 3424633) (lf 7453367412465659838520) (lf 13758603405)) (node (lf 93694038668630720082395158) (lf 864776896805077020) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 65426915254343) (lf 1004421473555382284) (lf 65426915254343) (lf 65426915254343)) (node (lf 113643749955258445950943288) (lf 7453331357280361742344) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 14564139169) (lf 1080971123422527516) (lf 9003002007648207601732) (lf 14564139169)) (node (lf 8389107741) (lf 138546787287080) (lf 8389107741) (lf 8389107741)) (node (lf 68725718491165) (lf 1098983323579875366) (lf 68725718491165) (lf 68725718491165)) (node (lf 139104664395965) (lf 846753703007846412) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 1269911) (lf 1080969474624847936) (lf 1269911) (lf 1269911)) (node (lf 1035945575865442498) (lf 117661435084876) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 16040927463) (lf 909834883244310596) (lf 16040927463) (lf 16040927463)) (node (lf 3195149) (lf 909830483788398612) (lf 3195149) (lf 3195149)))) (node (node (node (lf 7305658333200028598407) (lf 3277139) (lf 8117396148228301717546) (lf 7305658333200028598407)) (node (lf 16040452263) (lf 102264245534736) (lf 16040452263) (lf 16040452263)) (node (lf 1513271053890732108) (lf 122604673466376) (lf 1513271053890732108) (lf 1513271053890732108)) (node (lf 16846332147) (lf 6936606350433440595976) (lf 16846332147) (lf 16846332147))) (node (node (lf 7600842263877932630150) (lf 3506559) (lf 9002956965054864048184) (lf 7600842263877932630150)) (node (lf 1515577) (lf 963856087936303132) (lf 1515577) (lf 1515577)) (node (lf 53332287348821) (lf 122606955347988) (lf 53332287348821) (lf 53332287348821)) (node (lf 136905641107641) (lf 7969903241739952013320) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 10537361555) (lf 10939531304) (lf 1098993765584830546) (lf 10537361555)) (node (lf 1581247) (lf 131953073193006) (lf 1581247) (lf 1581247)) (node (lf 1827035) (lf 860290894866645042) (lf 1827035) (lf 1827035)) (node (lf 2105591) (lf 9002956940865608237068) (lf 2105591) (lf 2105591))) (node (node (lf 6510092321) (lf 16644595832) (lf 6510092321) (lf 6510092321)) (node (lf 120410416455883) (lf 16107044948) (lf 120410416455883) (lf 120410416455883)) (node (lf 13282160193960349040680) (lf 1099000917779185732) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3440927) (lf 972888576092618772) (lf 3440927) (lf 3440927))))) (node (node (node (node (lf 1204357) (lf 3424565) (lf 6936741474914936373286) (lf 1204357)) (node (lf 10847144912192706764806) (lf 119857706909780) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 59928551710733) (lf 112156629172300) (lf 59928551710733) (lf 59928551710733)) (node (lf 16846250155) (lf 1044957722653294666) (lf 16846250155) (lf 16846250155))) (node (node (lf 11476770955) (lf 3440993) (lf 7231970451485188653106) (lf 11476770955)) (node (lf 63225610002451) (lf 1080943082922999824) (lf 63225610002451) (lf 63225610002451)) (node (lf 981902380672499858) (lf 990896930509520904) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 1135043461982863588) (lf 6272640657369000624136) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 14161207443) (lf 89619862028304) (lf 8560199080687033729084) (lf 14161207443)) (node (lf 32439015923739) (lf 102261024309288) (lf 32439015923739) (lf 32439015923739)) (node (lf 138003407855819) (lf 118753631862804) (lf 138003407855819) (lf 138003407855819)) (node (lf 16980599019) (lf 945832893064839180) (lf 16980599019) (lf 16980599019))) (node (node (lf 85837127663780156267462668) (lf 981884785264377910) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 614467) (lf 105565599039546) (lf 614467) (lf 614467)) (node (lf 1925315) (lf 945860937456959544) (lf 1925315) (lf 1925315)) (node (lf 8658034753) (lf 801734195516096532) (lf 8658034753) (lf 8658034753)))) (node (node (node (lf 73733) (lf 3506497) (lf 828753598149492774) (lf 73733)) (node (lf 1400875) (lf 131952334995552) (lf 1400875) (lf 1400875)) (node (lf 990904631520952460) (lf 8855419053356566134862) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 16175194347) (lf 990910671653404760) (lf 16175194347) (lf 16175194347))) (node (node (lf 86321394720907) (lf 3260781) (lf 1044932977333436466) (lf 86321394720907)) (node (lf 499769) (lf 95667980976156) (lf 499769) (lf 499769)) (node (lf 51133264076821) (lf 860288693293219852) (lf 51133264076821) (lf 51133264076821)) (node (lf 16712130743) (lf 7969795155348894924808) (lf 16712130743) (lf 16712130743))) (node (node (lf 1499287) (lf 918823944650850332) (lf 9002920942854914785348) (lf 1499287)) (node (lf 9224227824150619963546) (lf 16107044904) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 68725718605901) (lf 1004400584578973734) (lf 68725718605901) (lf 68725718605901)) (node (lf 114852675792889672658419804) (lf 6936804511016068513804) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 778273) (lf 1080966176089964602) (lf 778273) (lf 778273)) (node (lf 112163408068740) (lf 12885590080) (lf 112163408068740) (lf 112163408068740)) (node (lf 827461) (lf 972882535489667132) (lf 827461) (lf 827461)) (node (lf 3252619) (lf 846777889042399252) (lf 3252619) (lf 3252619)))) (node (node (node (lf 4764917767) (lf 3195211) (lf 8560262118987189125158) (lf 4764917767)) (node (lf 1433647) (lf 864770297587630096) (lf 1433647) (lf 1433647)) (node (lf 1071978770998018190) (lf 1135026961187078234) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 13577380161132323242088) (lf 1099000919389798492) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 5301723147) (lf 3187075) (lf 8560172056890246201400) (lf 5301723147)) (node (lf 101717107957927) (lf 113260167282716) (lf 101717107957927) (lf 101717107957927)) (node (lf 119311441748167) (lf 1044912086343999500) (lf 119311441748167) (lf 119311441748167)) (node (lf 113643749955257345633878072) (lf 846751503984590856) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 118759605141654) (lf 100066497314856) (lf 9002956972751445442630) (lf 118759605141654)) (node (lf 12685107357) (lf 131948912312360) (lf 12685107357) (lf 12685107357)) (node (lf 139103053766813) (lf 1004403883382341674) (lf 139103053766813) (lf 139103053766813)) (node (lf 1139548161054572732) (lf 7969876222341210996748) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 1237135) (lf 13691543628) (lf 1237135) (lf 1237135)) (node (lf 8486466157489704943750) (lf 136353133035596) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16040911047) (lf 972885278027612228) (lf 16040911047) (lf 16040911047)) (node (lf 3490065) (lf 1044938474622779412) (lf 3490065) (lf 3490065)))) (node (node (node (lf 9740061023700435124228) (lf 3424599) (lf 8560136020396645777450) (lf 9740061023700435124228)) (node (lf 8781505959233624260750) (lf 9298023783451228373008) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1728595) (lf 1004400582565707784) (lf 1728595) (lf 1728595)) (node (lf 16577880243) (lf 630578721870413832) (lf 16577880243) (lf 16577880243))) (node (node (lf 1140957193) (lf 10939293736) (lf 8560280143281303289912) (lf 1140957193)) (node (lf 35737953558569) (lf 1134992876326518812) (lf 35737953558569) (lf 35737953558569)) (node (lf 12691900407449987498068) (lf 101159298072596) (lf 12691900407449987498068) (lf 12691900407449987498068)) (node (lf 136904835801273) (lf 8560235080896750436360) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 12550627475) (lf 138549404860456) (lf 9003056061838852423768) (lf 12550627475)) (node (lf 1581121) (lf 918829987938271278) (lf 1581121) (lf 1581121)) (node (lf 106390194929471084095537184) (lf 1004411580500721714) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 2056439) (lf 9002983962463372509196) (lf 2056439) (lf 2056439))) (node (node (lf 1319057) (lf 112161125466188) (lf 1319057) (lf 1319057)) (node (lf 129207314800843) (lf 14362083414) (lf 129207314800843) (lf 129207314800843)) (node (lf 136905372803301) (lf 990900776048754758) (lf 136905372803301) (lf 136905372803301)) (node (lf 3227941) (lf 990907372917112852) (lf 3227941) (lf 3227941))))) (node (node (node (node (lf 1204359) (lf 3473719) (lf 6936777503711955402790) (lf 1204359)) (node (lf 1035923583015338118) (lf 131954482479188) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 7315628109) (lf 981896875395989580) (lf 7315628109) (lf 7315628109)) (node (lf 110016824881924623630630988) (lf 1098989367538212938) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 11476885643) (lf 3195235) (lf 7969876243231931924530) (lf 11476885643)) (node (lf 133603213598867) (lf 9150548910053085855760) (lf 133603213598867) (lf 133603213598867)) (node (lf 51133264076883) (lf 1044957718224109576) (lf 51133264076883) (lf 51133264076883)) (node (lf 138554908754148) (lf 7969741112153366380552) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 945853788618670227) (lf 981891930814890000) (lf 8560235109484052758588) (lf 945853788618670227)) (node (lf 94905178124558541550665754) (lf 927847081589604392) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 8191345281055680184474) (lf 127550328922132) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 16846315707) (lf 76973061865484) (lf 16846315707) (lf 16846315707))) (node (node (lf 121506840682637) (lf 1116992774085738550) (lf 121506840682637) (lf 121506840682637)) (node (lf 1663171) (lf 9298023806540972556346) (lf 1663171) (lf 1663171)) (node (lf 1597603) (lf 1004423675531460664) (lf 1597603) (lf 1597603)) (node (lf 17249050873) (lf 1044928579017981972) (lf 17249050873) (lf 17249050873)))) (node (node (node (lf 4630618117) (lf 3195205) (lf 7453331373773036159014) (lf 4630618117)) (node (lf 1342130966965370923) (lf 138549404860512) (lf 1342130966965370923) (lf 1342130966965370923)) (node (lf 120960037978252) (lf 1080981565829988436) (lf 120960037978252) (lf 120960037978252)) (node (lf 16040943823) (lf 118760074477656) (lf 16040943823) (lf 16040943823))) (node (node (lf 86321394720901) (lf 3482023) (lf 7305757431078695960632) (lf 86321394720901)) (node (lf 499733) (lf 102265050841116) (lf 499733) (lf 499733)) (node (lf 64327672045637) (lf 1004410478438940684) (lf 64327672045637) (lf 64327672045637)) (node (lf 16577781943) (lf 7453313342881852227592) (lf 16577781943) (lf 16577781943))) (node (node (lf 12282159239) (lf 89620667334684) (lf 945863681135755332) (lf 12282159239)) (node (lf 35738222026781) (lf 112156629106728) (lf 35738222026781) (lf 35738222026781)) (node (lf 68725987057749) (lf 1004410480183771174) (lf 68725987057749) (lf 68725987057749)) (node (lf 114852565098911132447113276) (lf 7969822179145682452492) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 188431) (lf 13087801408) (lf 188431) (lf 188431)) (node (lf 1630279) (lf 131954281152576) (lf 1630279) (lf 1630279)) (node (lf 134155989721284) (lf 1044957721713770556) (lf 134155989721284) (lf 134155989721284)) (node (lf 3326211) (lf 945857082320945172) (lf 3326211) (lf 3326211)))) (node (node (node (lf 10134560903) (lf 3211601) (lf 1044926380263669798) (lf 10134560903)) (node (lf 11142112669538808283150) (lf 79171279978512) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 5302231057) (lf 107764958093380) (lf 5302231057) (lf 5302231057)) (node (lf 1990771) (lf 1099005860212703327) (lf 1990771) (lf 1990771))) (node (node (lf 9731956875) (lf 3416479) (lf 8560181064089500958776) (lf 9731956875)) (node (lf 135802102669479) (lf 131951865233436) (lf 135802102669479) (lf 135802102669479)) (node (lf 135804116164807) (lf 122604942622732) (lf 135804116164807) (lf 135804116164807)) (node (lf 136905775456473) (lf 7748515291257270468616) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 1269787) (lf 105564055535656) (lf 9003002010946742485066) (lf 1269787)) (node (lf 16980123837) (lf 100067235512366) (lf 16980123837) (lf 16980123837)) (node (lf 138553297944732) (lf 1004421475568648234) (lf 138553297944732) (lf 138553297944732)) (node (lf 1056879) (lf 9002893890470824935436) (lf 1056879) (lf 1056879))) (node (node (lf 1826959) (lf 1597524) (lf 1826959) (lf 1826959)) (node (lf 50033081278475) (lf 119860592590926) (lf 50033081278475) (lf 50033081278475)) (node (lf 15503777959) (lf 1044942878508122180) (lf 15503777959) (lf 15503777959)) (node (lf 3227925) (lf 972885277557686292) (lf 3227925) (lf 3227925)))) (node (node (node (lf 1188972292932182020) (lf 3227993) (lf 9003001993354556440618) (lf 1188972292932182020)) (node (lf 16174817455) (lf 117657408552976) (lf 16174817455) (lf 16174817455)) (node (lf 50033618214931) (lf 1004406080123928584) (lf 50033618214931) (lf 50033618214931)) (node (lf 9224480056519836713138) (lf 801715503818244104) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 88520417976457) (lf 878287698908119056) (lf 9003056044246666379320) (lf 88520417976457)) (node (lf 8120705081) (lf 1134992876326617116) (lf 8120705081) (lf 8120705081)) (node (lf 16711885015) (lf 105015977410580) (lf 16711885015) (lf 16711885015)) (node (lf 9187586568371679461560) (lf 8560280116893024223240) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 14698373275) (lf 107214061338670) (lf 1099005860212736104) (lf 14698373275)) (node (lf 11806492703664705601568) (lf 7527136373262611120182) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 942183) (lf 1044940128856637490) (lf 942183) (lf 942183)) (node (lf 2023663) (lf 1098955282677858316) (lf 2023663) (lf 2023663))) (node (node (lf 1466531) (lf 112161125564492) (lf 1466531) (lf 1466531)) (node (lf 8634058123378647646346) (lf 14630518874) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 136355080093924) (lf 108864469827654) (lf 136355080093924) (lf 136355080093924)) (node (lf 3211559) (lf 990910671452045332) (lf 3211559) (lf 3211559)))))) (node (node (node (node (node (lf 548869) (lf 3326251) (lf 120953527566356) (lf 548869)) (node (lf 30239724216359) (lf 113262784577614) (lf 30239724216359) (lf 30239724216359)) (node (lf 7315497035) (lf 16643981408) (lf 7315497035) (lf 7315497035)) (node (lf 8255283307) (lf 945866978798223434) (lf 8255283307) (lf 8255283307))) (node (node (lf 2885787659) (lf 3490139) (lf 7305739413381651562546) (lf 2885787659)) (node (lf 16174817425) (lf 138548129792016) (lf 16174817425) (lf 16174817425)) (node (lf 102158438002440724053245970) (lf 1004411577682149384) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 8389599349) (lf 909801896485748744) (lf 8389599349) (lf 8389599349))) (node (node (lf 1204243) (lf 864780748316999696) (lf 8117450201319434911804) (lf 1204243)) (node (lf 16711622839) (lf 918834384642424872) (lf 16711622839) (lf 16711622839)) (node (lf 104576584825608357357895706) (lf 122608700391444) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 8389615723) (lf 747674506507747340) (lf 8389615723) (lf 8389615723))) (node (node (lf 51129237020685) (lf 864791194952532022) (lf 51129237020685) (lf 51129237020685)) (node (lf 17248559293) (lf 12214599734) (lf 17248559293) (lf 17248559293)) (node (lf 1876163) (lf 882810542673657912) (lf 1876163) (lf 1876163)) (node (lf 9445859000902036996286) (lf 882796790993436692) (lf 9445859000902036996286) (lf 9445859000902036996286)))) (node (node (node (lf 1597579) (lf 3440955) (lf 801732000385220646) (lf 1597579)) (node (lf 7046766631) (lf 117660831187030) (lf 7046766631) (lf 7046766631)) (node (lf 59928551661581) (lf 963883575726997582) (lf 59928551661581) (lf 59928551661581)) (node (lf 13429788193594314358860) (lf 1044957723190165586) (lf 13429788193594314358860) (lf 13429788193594314358860))) (node (node (lf 15944059559941) (lf 3211625) (lf 7969903264829696196658) (lf 15944059559941)) (node (lf 8929061901273685835922) (lf 10469310492) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 64327672045651) (lf 1098953083654496264) (lf 64327672045651) (lf 64327672045651)) (node (lf 7986896983) (lf 6789167505832317108232) (lf 7986896983) (lf 7986896983))) (node (node (lf 1237015) (lf 89620666974236) (lf 9003002003250161090620) (lf 1237015)) (node (lf 138001394393243) (lf 1135012667535654952) (lf 138001394393243) (lf 138001394393243)) (node (lf 53332555817045) (lf 134148203733012) (lf 53332555817045) (lf 53332555817045)) (node (lf 2072701) (lf 8560036924712169029644) (lf 2072701) (lf 2072701))) (node (node (lf 990895282853224602) (lf 918836589504331834) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 11953940565911115702338) (lf 131953878499386) (lf 11953940565911115702338) (lf 11953940565911115702338)) (node (lf 7047258181) (lf 1098983324787834936) (lf 7047258181) (lf 7047258181)) (node (lf 17248952513) (lf 882803388063301652) (lf 17248952513) (lf 17248952513)))) (node (node (node (lf 13221568645) (lf 3162439) (lf 846767996659007526) (lf 13221568645)) (node (lf 12550758539) (lf 7084252365015470014480) (lf 12550758539) (lf 12550758539)) (node (lf 131405532717255) (lf 136347495694420) (lf 131405532717255) (lf 131405532717255)) (node (lf 8855513644349823500462) (lf 1099000919121363032) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 10537246853) (lf 3277173) (lf 8560136028093227171896) (lf 10537246853)) (node (lf 31339772796967) (lf 105563585773596) (lf 31339772796967) (lf 31339772796967)) (node (lf 102762974726246480931749908) (lf 1004418175020449804) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 66528306077753) (lf 9002839845076273135624) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 14564139159) (lf 85768349966364) (lf 9002983993249698086980) (lf 14564139159)) (node (lf 4362575901) (lf 6443139112) (lf 4362575901) (lf 4362575901)) (node (lf 68725718556749) (lf 1004423674323501094) (lf 68725718556749) (lf 68725718556749)) (node (lf 141304224719069) (lf 7305757406889440149516) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 1319055) (lf 981890282822516800) (lf 1319055) (lf 1319055)) (node (lf 127008023109831) (lf 1135012667535818816) (lf 127008023109831) (lf 127008023109831)) (node (lf 7047274535) (lf 891820491177246788) (lf 7047274535) (lf 7047274535)) (node (lf 3293449) (lf 1098979471933243412) (lf 3293449) (lf 3293449)))) (node (node (node (lf 11208417415) (lf 3162451) (lf 8560090984400371990570) (lf 11208417415)) (node (lf 11745452175) (lf 100065222246416) (lf 11745452175) (lf 11745452175)) (node (lf 6510190609) (lf 1004379691844468744) (lf 6510190609) (lf 6510190609)) (node (lf 7718199347) (lf 630578715964833800) (lf 7718199347) (lf 7718199347))) (node (node (lf 11745222791) (lf 3383707) (lf 7969939296925250109496) (lf 11745222791)) (node (lf 9076653869361651925142) (lf 918820092333621276) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 9076798002144061472918) (lf 122606686879764) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 141303956283577) (lf 9002893888271801679880) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 3959644179) (lf 10939433000) (lf 8560280157574954451026) (lf 3959644179)) (node (lf 516155) (lf 113261375242286) (lf 516155) (lf 516155)) (node (lf 778331) (lf 1098983323848310826) (lf 778331) (lf 778331)) (node (lf 974959) (lf 909804097791148044) (lf 974959) (lf 974959))) (node (node (lf 6509830173) (lf 16107462768) (lf 6509830173) (lf 6509830173)) (node (lf 99740291179273090748661770) (lf 14362001492) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 66528037642281) (lf 122608700719172) (lf 66528037642281) (lf 66528037642281)) (node (lf 3490077) (lf 108858899480596) (lf 3490077) (lf 3490077))))) (node (node (node (node (lf 9518817189505810874372) (lf 3506479) (lf 134148204101652) (lf 9518817189505810874372)) (node (lf 10846928735012546469894) (lf 1080977173353726030) (lf 10846928735012546469894) (lf 10846928735012546469894)) (node (lf 42336231399437) (lf 138555109113976) (lf 42336231399437) (lf 42336231399437)) (node (lf 16040943819) (lf 1004423676739420234) (lf 16040943819) (lf 16040943819))) (node (node (lf 5033517067) (lf 3318163) (lf 8560118010396182773810) (lf 5033517067)) (node (lf 7717969971) (lf 963849490866536464) (lf 7717969971) (lf 7717969971)) (node (lf 120410953375891) (lf 945860934235734024) (lf 120410953375891) (lf 120410953375891)) (node (lf 112434676557187077582389332) (lf 1044909887320129544) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 5570453523) (lf 918823943845543952) (lf 8560181066288524214332) (lf 5570453523)) (node (lf 33539064487979) (lf 864793387331960872) (lf 33539064487979) (lf 33539064487979)) (node (lf 138003542139083) (lf 115455096930324) (lf 138003542139083) (lf 138003542139083)) (node (lf 8255332411) (lf 882782497342128140) (lf 8255332411) (lf 8255332411))) (node (node (lf 85837127537679366701088780) (lf 918841538581725238) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 1597507) (lf 7600977392753112088630) (lf 1597507) (lf 1597507)) (node (lf 1892547) (lf 1004411580903374904) (lf 1892547) (lf 1892547)) (node (lf 8658067521) (lf 1044926379994693652) (lf 8658067521) (lf 8658067521)))) (node (node (node (lf 1089541) (lf 3375425) (lf 7969822193439333613606) (lf 1089541)) (node (lf 7046897705) (lf 1080983770423492698) (lf 7046897705) (lf 7046897705)) (node (lf 121509793849485) (lf 963883576398102606) (lf 121509793849485) (lf 121509793849485)) (node (lf 7584210991) (lf 1098993765584724050) (lf 7584210991) (lf 7584210991))) (node (node (lf 9887797112474236461066) (lf 3178861) (lf 8560262125584258891826) (lf 9887797112474236461066)) (node (lf 417813) (lf 981870486713860124) (lf 417813) (lf 417813)) (node (lf 64327135158293) (lf 122604941901836) (lf 64327135158293) (lf 64327135158293)) (node (lf 16712130803) (lf 6789203534629336137736) (lf 16712130803) (lf 16712130803))) (node (node (lf 5838921751) (lf 864780749122306076) (lf 8117477227315245695044) (lf 5838921751)) (node (lf 7010609527555859234970) (lf 14362001448) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 51133398294605) (lf 1004396186532397094) (lf 51133398294605) (lf 51133398294605)) (node (lf 68727329366077) (lf 6936777489418304241676) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 270363) (lf 981886984287633466) (lf 270363) (lf 270363)) (node (lf 97926681115943859833552900) (lf 981886979791339578) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 893029) (lf 1004411581171810364) (lf 893029) (lf 893029)) (node (lf 3195139) (lf 1044932977064558612) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1543577607) (lf 3293511) (lf 8560172046994641551398) (lf 1543577607)) (node (lf 1400973) (lf 702640713149677584) (lf 1400973) (lf 1400973)) (node (lf 1071978770998051014) (lf 1117010363385905238) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 70926084186217) (lf 122610311331932) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 7526974222789667537028) (lf 3449251) (lf 7748515317645549535288) (lf 7526974222789667537028)) (node (lf 93696104730989123407855654) (lf 8855301932278463594524) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 48934106488855) (lf 990868890211549196) (lf 48934106488855) (lf 48934106488855)) (node (lf 113643749955258445950812216) (lf 7969840191345168711688) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 14564139145) (lf 1116982328255512604) (lf 1044942872938086468) (lf 14564139145)) (node (lf 12953559227) (lf 117654187327528) (lf 12953559227) (lf 12953559227)) (node (lf 105181121531399715726983244) (lf 1098969576328912934) (lf 105181121531399715726983244) (lf 105181121531399715726983244)) (node (lf 1153060609606975708) (lf 9002857861673805905932) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 1269903) (lf 1080971125838446656) (lf 1269903) (lf 1269903)) (node (lf 963883583311200390) (lf 119860458373196) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 16577798375) (lf 1004413780731969604) (lf 16577798375) (lf 16577798375)) (node (lf 3244301) (lf 945859281344233492) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1122313) (lf 3424597) (lf 8560118005998136262698) (lf 1122313)) (node (lf 16040452239) (lf 105562780467216) (lf 16040452239) (lf 16040452239)) (node (lf 1513262256589733904) (lf 1004393985495842824) (lf 1513262256589733904) (lf 1513262256589733904)) (node (lf 16443662547) (lf 7231754255613330292744) (lf 16443662547) (lf 16443662547))) (node (node (lf 1187857) (lf 3539327) (lf 8560262128882793775160) (lf 1187857)) (node (lf 4362543159) (lf 981870486714220572) (lf 4362543159) (lf 4362543159)) (node (lf 66526426882133) (lf 105015306240020) (lf 66526426882133) (lf 66526426882133)) (node (lf 141303956185305) (lf 909801898767892488) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 10537361547) (lf 13087014952) (lf 990910672525819992) (lf 10537361547)) (node (lf 1564859) (lf 136351119769646) (lf 1564859) (lf 1564859)) (node (lf 1827031) (lf 882810542271004722) (lf 1827031) (lf 1827031)) (node (lf 2105583) (lf 8117540246923703418892) (lf 2105583) (lf 2105583))) (node (node (lf 1319069) (lf 16912769148) (lf 1319069) (lf 1319069)) (node (lf 129206509478091) (lf 16643981396) (lf 129206509478091) (lf 129206509478091)) (node (lf 13282196222757368004648) (lf 909835982755938374) (lf 13282196222757368004648) (lf 13282196222757368004648)) (node (lf 3490079) (lf 111057922768916) (lf 3490079) (lf 3490079))))) (node (node (node (node (lf 1335429) (lf 3359031) (lf 8560054953404329705510) (lf 1335429)) (node (lf 127005338427527) (lf 119859854393428) (lf 127005338427527) (lf 127005338427527)) (node (lf 6241755205) (lf 1117004865827668044) (lf 6241755205) (lf 6241755205)) (node (lf 15772246187) (lf 111063493083210) (lf 15772246187) (lf 15772246187))) (node (node (lf 13624254603) (lf 3490145) (lf 8560136024794692288562) (lf 13624254603)) (node (lf 63225878437907) (lf 1116971880478834704) (lf 63225878437907) (lf 63225878437907)) (node (lf 1089988771729391762) (lf 990866691188293640) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 1135043461982863588) (lf 6789149491433807593480) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 12013756563) (lf 107212048072720) (lf 909830486070214716) (lf 12013756563)) (node (lf 67623924949035) (lf 1135009369000722472) (lf 67623924949035) (lf 67623924949035)) (node (lf 120410684874907) (lf 122610042732564) (lf 120410684874907) (lf 120410684874907)) (node (lf 16980599003) (lf 972854491231715340) (lf 16980599003) (lf 16980599003))) (node (node (lf 85837127663781805736230924) (lf 100066497658934) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 680003) (lf 864793388674187322) (lf 680003) (lf 680003)) (node (lf 1925283) (lf 1004418177973239864) (lf 1925283) (lf 1925283)) (node (lf 8657969249) (lf 828755793682972692) (lf 8657969249) (lf 8657969249)))) (node (node (node (lf 4630585349) (lf 3522881) (lf 9002839861568947552294) (lf 4630585349)) (node (lf 32438747488267) (lf 131954482479200) (lf 32438747488267) (lf 32438747488267)) (node (lf 112713499443340) (lf 1080977167783559246) (lf 112713499443340) (lf 112713499443340)) (node (lf 16175194343) (lf 1004423677678944344) (lf 16175194343) (lf 16175194343))) (node (node (lf 9731940491) (lf 3309933) (lf 9003056040948131495986) (lf 9731940491)) (node (lf 466965) (lf 783712102706954268) (lf 466965) (lf 466965)) (node (lf 64327403610181) (lf 1004403881369075724) (lf 64327403610181) (lf 64327403610181)) (node (lf 16577880279) (lf 9002812823478508863496) (lf 16577880279) (lf 16577880279))) (node (node (lf 1761431) (lf 918841536836894748) (lf 7969939303522319876164) (lf 1761431)) (node (lf 9224227823600260169882) (lf 16643981352) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 51133398229021) (lf 1004403883113906214) (lf 51133398229021) (lf 51133398229021)) (node (lf 114852675792889672658419772) (lf 7231952416195958210572) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 221207) (lf 1135009371618508858) (lf 221207) (lf 221207)) (node (lf 1026932878448541828) (lf 117660629778496) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 16443580645) (lf 1004421476776607804) (lf 16443580645) (lf 16443580645)) (node (lf 3285391) (lf 882806686598234132) (lf 3285391) (lf 3285391)))) (node (node (node (lf 4765048839) (lf 3244363) (lf 9002983976757023670310) (lf 4765048839)) (node (lf 25841409253391) (lf 9664004112) (lf 25841409253391) (lf 25841409253391)) (node (lf 8781650092016033906830) (lf 122606687084582) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16175194345) (lf 127556167499880) (lf 16175194345) (lf 16175194345))) (node (node (lf 3154239495) (lf 3219847) (lf 882806689282687032) (lf 3154239495)) (node (lf 101717107957911) (lf 10469670940) (lf 101717107957911) (lf 101717107957911)) (node (lf 135804250415315) (lf 1044957718492545036) (lf 135804250415315) (lf 135804250415315)) (node (lf 136905775554793) (lf 9002857859474782650376) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 118759605059720) (lf 107214597963816) (lf 9003002008747719229510) (lf 118759605059720)) (node (lf 16980091067) (lf 136347495694376) (lf 16980091067) (lf 16980091067)) (node (lf 139103053652125) (lf 882798991828877354) (lf 139103053652125) (lf 139103053652125)) (node (lf 1153060609204125884) (lf 8117450174931155845132) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 1564823) (lf 13691805772) (lf 1564823) (lf 1564823)) (node (lf 1663051) (lf 138552156323916) (lf 1663051) (lf 1663051)) (node (lf 16040911015) (lf 1004421477313478724) (lf 16040911015) (lf 16040911015)) (node (lf 3424531) (lf 103361341259796) (lf 3424531) (lf 3424531)))) (node (node (node (lf 1188959098322862084) (lf 3490135) (lf 9002857878166480322602) (lf 1188959098322862084)) (node (lf 1581231) (lf 112159850332176) (lf 1581231) (lf 1581231)) (node (lf 50033618231379) (lf 860288693024784392) (lf 50033618231379) (lf 50033618231379)) (node (lf 16846315731) (lf 9002641686692668473352) (lf 16846315731) (lf 16846315731))) (node (node (lf 10035172900632860393480) (lf 102265520676922) (lf 990893080339775544) (lf 10035172900632860393480)) (node (lf 66524816023607) (lf 981870487116922908) (lf 66524816023607) (lf 66524816023607)) (node (lf 1549291054346977364) (lf 105015708942356) (lf 1549291054346977364) (lf 1549291054346977364)) (node (lf 9445854497302812360920) (lf 9002956938666584981512) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 14698111123) (lf 11678277678) (lf 1098997064119713880) (lf 14698111123)) (node (lf 11806208975238779568160) (lf 927837187193028654) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 843877) (lf 1004418177570586674) (lf 843877) (lf 843877)) (node (lf 2056431) (lf 990868891083964428) (lf 2056431) (lf 2056431))) (node (node (lf 1581217) (lf 112163272949836) (lf 1581217) (lf 1581217)) (node (lf 8634058124478226456770) (lf 131955757547606) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 1117024664621465828) (lf 1004423676470984774) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3309861) (lf 1044950569250865172) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 1335431) (lf 3506487) (lf 7231925408891845099558) (lf 1335431)) (node (lf 1035927981061849222) (lf 136352529055828) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 6241755149) (lf 9298140910026889052236) (lf 6241755149) (lf 6241755149)) (node (lf 13429788193594314408036) (lf 1099000918181838922) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 13624369291) (lf 3228003) (lf 8560172053591711318066) (lf 13624369291)) (node (lf 837769598262853778) (lf 1116971880478933008) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 48933972369477) (lf 105012488142856) (lf 48933972369477) (lf 48933972369477)) (node (lf 138555110105316) (lf 8117315064743311228936) (lf 138555110105316) (lf 138555110105316))) (node (node (lf 5704425491) (lf 89619862126608) (lf 9002956967253887303740) (lf 5704425491)) (node (lf 94905178124558541550600218) (lf 105558753935400) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 9224371956933029675162) (lf 127558314950676) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 16846250203) (lf 1098955282677137420) (lf 16846250203) (lf 16846250203))) (node (node (lf 121508719763613) (lf 1135007172595253302) (lf 121508719763613) (lf 121508719763613)) (node (lf 1728707) (lf 112162668904506) (lf 1728707) (lf 1728707)) (node (lf 8929278100447367282850) (lf 1044940129259290680) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 17249050865) (lf 93465736462356) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 172037) (lf 3227973) (lf 7748479278952925855782) (lf 172037)) (node (lf 1342130966160039946) (lf 1117024659922944112) (lf 1342130966160039946) (lf 1342130966160039946)) (node (lf 1695823) (lf 119853210615892) (lf 1695823) (lf 1695823)) (node (lf 16040943791) (lf 118754504335448) (lf 16040943791) (lf 16040943791))) (node (node (lf 9731940485) (lf 3539313) (lf 7453331383668640809016) (lf 9731940485)) (node (lf 958525) (lf 837755298235498524) (lf 958525) (lf 958525)) (node (lf 51132995510293) (lf 891817738975625228) (lf 51132995510293) (lf 51132995510293)) (node (lf 16577650871) (lf 7969822176946659196936) (lf 16577650871) (lf 16577650871))) (node (node (lf 14429642887) (lf 107212853379100) (lf 9002956971651933814852) (lf 14429642887)) (node (lf 68723839311931) (lf 1117004865827602472) (lf 68723839311931) (lf 68723839311931)) (node (lf 53332555767837) (lf 1004411579695415334) (lf 53332555767837) (lf 53332555767837)) (node (lf 114852675792886373586534460) (lf 8117396131735627300876) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 778263) (lf 918839888039215168) (lf 778263) (lf 778263)) (node (lf 12027736550504854511682) (lf 136352327729216) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 1892455) (lf 103361341546556) (lf 1892455) (lf 1892455)) (node (lf 3457287) (lf 972878680487821332) (lf 3457287) (lf 3457287)))) (node (node (node (lf 11208302727) (lf 3244369) (lf 9003056034351061729318) (lf 11208302727)) (node (lf 11142328850567594852390) (lf 1080943082922639376) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 7584096335) (lf 122608834625599) (lf 7584096335) (lf 7584096335)) (node (lf 7852679251) (lf 1099005867393450088) (lf 7852679251) (lf 7852679251))) (node (node (lf 9731956871) (lf 3441021) (lf 9002902921859335503928) (lf 9731956871)) (node (lf 100617327796375) (lf 136349911810076) (lf 100617327796375) (lf 100617327796375)) (node (lf 118211661586583) (lf 1098983321835044876) (lf 118211661586583) (lf 118211661586583)) (node (lf 136905775456441) (lf 7969876220142187741192) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 1946378259) (lf 107215269134376) (lf 1098989367538319434) (lf 1946378259)) (node (lf 139101174472861) (lf 102266258800686) (lf 139101174472861) (lf 139101174472861)) (node (lf 1135028616763637916) (lf 1004423674591936554) (lf 1135028616763637916) (lf 1135028616763637916)) (node (lf 1056863) (lf 9002902897670079692812) (lf 1056863) (lf 1056863))) (node (node (lf 8191210140627507527822) (lf 14362894422) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 58829174300683) (lf 13825212494) (lf 58829174300683) (lf 58829174300683)) (node (lf 9076870068535266164902) (lf 1044942872669577284) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3293461) (lf 990899676335603732) (lf 3293461) (lf 3293461)))) (node (node (node (lf 9731907719) (lf 3277145) (lf 9003056036550084984874) (lf 9731907719)) (node (lf 16174669969) (lf 119856431841296) (lf 16174669969) (lf 16174669969)) (node (lf 63227757748243) (lf 882810539452432392) (lf 63227757748243) (lf 63227757748243)) (node (lf 2007157) (lf 828737101985120264) (lf 2007157) (lf 2007157))) (node (node (lf 9731940489) (lf 89619861667856) (lf 1098979471933669432) (lf 9731940489)) (node (lf 8120639529) (lf 11677319208) (lf 8120639529) (lf 8120639529)) (node (lf 16644776150) (lf 103360468844564) (lf 16644776150) (lf 16644776150)) (node (lf 9445854497302006923448) (lf 9003001974662858768392) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 8043618171440365453450) (lf 981891932828155950) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 11806492703664705568800) (lf 9150449851752004452406) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 13060808272824844976194) (lf 1044957721042681906) (lf 13060808272824844976194) (lf 13060808272824844976194)) (node (lf 2023647) (lf 765703198936973332) (lf 2023647) (lf 2023647))) (node (node (lf 335877) (lf 112163273048140) (lf 335877) (lf 335877)) (node (lf 8634058124478159274122) (lf 131956025983066) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 136355549880550) (lf 108858899685446) (lf 136355549880550) (lf 136355549880550)) (node (lf 3424553) (lf 1044953867785797652) (lf 3424553) (lf 3424553)))))) (node (node (node (node (node (lf 90119) (lf 3359023) (lf 1098999263142838292) (lf 90119)) (node (lf 25841275035655) (lf 963883583041880142) (lf 25841275035655) (lf 25841275035655)) (node (lf 5167996941) (lf 16912449632) (lf 5167996941) (lf 5167996941)) (node (lf 7315742795) (lf 1004418179181199434) (lf 7315742795) (lf 7315742795))) (node (node (lf 5033271307) (lf 3539291) (lf 7748461271151486107698) (lf 5033271307)) (node (lf 131954281660560) (lf 918813494458548240) (lf 131954281660560) (lf 131954281660560)) (node (lf 102158438020455122562727954) (lf 909832137216704520) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 8121131109) (lf 945830694041583624) (lf 8121131109) (lf 8121131109))) (node (node (lf 3422724115) (lf 878307490117713936) (lf 8560172059089269456956) (lf 3422724115)) (node (lf 16711688377) (lf 100061195714600) (lf 16711688377) (lf 16711688377)) (node (lf 121510733439179) (lf 122608834625556) (lf 121510733439179) (lf 121510733439179)) (node (lf 8389615707) (lf 801717702841499660) (lf 8389615707) (lf 8389615707))) (node (node (lf 51131384569877) (lf 12215148598) (lf 51131384569877) (lf 51131384569877)) (node (lf 12953526433) (lf 131953610063926) (lf 12953526433) (lf 12953526433)) (node (lf 1876131) (lf 882806688410271800) (lf 1876131) (lf 1876131)) (node (lf 8658067577) (lf 945847186716147732) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 1335443) (lf 3506491) (lf 9002812839971183280166) (lf 1335443)) (node (lf 57728185999399) (lf 1080981571400237142) (lf 57728185999399) (lf 57728185999399)) (node (lf 59929625468941) (lf 981897974504915022) (lf 59929625468941) (lf 59929625468941)) (node (lf 1957999) (lf 115455969452114) (lf 1957999) (lf 1957999))) (node (node (lf 42333143965709) (lf 3228009) (lf 9002920932959310135346) (lf 42333143965709)) (node (lf 466995) (lf 918820090991149084) (lf 466995) (lf 466995)) (node (lf 51132995624981) (lf 1099000913752653832) (lf 51132995624981) (lf 51132995624981)) (node (lf 7986896951) (lf 6936741458422261956616) (lf 7986896951) (lf 7986896951))) (node (node (lf 3691175955) (lf 107212853018652) (lf 1044938474891575356) (lf 3691175955)) (node (lf 102816351084699) (lf 13690830888) (lf 102816351084699) (lf 102816351084699)) (node (lf 53332555817037) (lf 134153237331988) (lf 53332555817037) (lf 53332555817037)) (node (lf 68727732084845) (lf 9002758782482003574796) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 8117414157133615939724) (lf 927843788759089210) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 11953868503918561476612) (lf 138550948364346) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 860261) (lf 1098979471933562936) (lf 860261) (lf 860261)) (node (lf 1157563659344281792) (lf 891810587452260372) (lf 1157563659344281792) (lf 1157563659344281792)))) (node (node (node (lf 13221601413) (lf 3211591) (lf 9002857875967457067046) (lf 13221601413)) (node (lf 15772115115) (lf 85771570872336) (lf 15772115115) (lf 15772115115)) (node (lf 113813078204559) (lf 138546787385428) (lf 113813078204559) (lf 113813078204559)) (node (lf 1974385) (lf 1044956066809110620) (lf 1974385) (lf 1974385))) (node (node (lf 112710479093893) (lf 3252619) (lf 846777892263657528) (lf 112710479093893)) (node (lf 30239992635415) (lf 7527136358968959959068) (lf 30239992635415) (lf 30239992635415)) (node (lf 1761367) (lf 972882532268441612) (lf 1761367) (lf 1761367)) (node (lf 70926621024345) (lf 7231970428395444469768) (lf 70926621024345) (lf 70926621024345))) (node (node (lf 12416458889) (lf 107212853477404) (lf 8560280149878373056580) (lf 12416458889)) (node (lf 8389140541) (lf 131948912214056) (lf 8389140541) (lf 8389140541)) (node (lf 51132995575837) (lf 1044957720237375526) (lf 51132995575837) (lf 51132995575837)) (node (lf 141304224719037) (lf 7969840193544191967244) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 1564833) (lf 105564055797824) (lf 1564833) (lf 1564833)) (node (lf 118211393151111) (lf 113263388508236) (lf 118211393151111) (lf 118211393151111)) (node (lf 7986798663) (lf 891820484734795844) (lf 7986798663) (lf 7986798663)) (node (lf 3326217) (lf 882808885621522452) (lf 3326217) (lf 3326217)))) (node (node (node (lf 13355901063) (lf 3195219) (lf 9002812842170206535722) (lf 13355901063)) (node (lf 16040452267) (lf 7527091316375616405520) (lf 16040452267) (lf 16040452267)) (node (lf 7583932433) (lf 105012487421960) (lf 7583932433) (lf 7583932433)) (node (lf 111830139851395719213236274) (lf 6124949611188743929864) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 13892706439) (lf 3408255) (lf 8117513249515194957880) (lf 13892706439)) (node (lf 9076653869361651826838) (lf 9298077833243826683932) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 9076798001593970114710) (lf 105014769303572) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 136905641238745) (lf 7969885227341442498568) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 3959644171) (lf 117660831105064) (lf 9003002015344788996178) (lf 3959644171)) (node (lf 516151) (lf 11677630510) (lf 516151) (lf 516151)) (node (lf 778327) (lf 1098971775352168490) (lf 778327) (lf 778327)) (node (lf 115457138689183988937637950) (lf 9002920912068589207564) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 4362346513) (lf 16107724912) (lf 4362346513) (lf 4362346513)) (node (lf 99740291233316286277107722) (lf 14630469716) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 13282196226605860044900) (lf 1098986074036666436) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3522845) (lf 1098987168514752532) (lf 3522845) (lf 3522845))))) (node (node (node (node (lf 1106053) (lf 3522863) (lf 6567806593440074252326) (lf 1106053)) (node (lf 10847144912193109426215) (lf 1135020368882270286) (lf 10847144912193109426215) (lf 10847144912193109426215)) (node (lf 59929625469003) (lf 963882476215369804) (lf 59929625469003) (lf 59929625469003)) (node (lf 16040943787) (lf 1044946177043005514) (lf 16040943787) (lf 16040943787))) (node (node (lf 9597722763) (lf 3375457) (lf 828760195219259442) (lf 9597722763)) (node (lf 3959840787) (lf 981863889644453904) (lf 3959840787) (lf 3959840787)) (node (lf 133605361344659) (lf 1004418174752014344) (lf 133605361344659) (lf 133605361344659)) (node (lf 139104933028083) (lf 74774038609928) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 82814444134824463330082835) (lf 918841536031588368) (lf 9002902924058358759484) (lf 82814444134824463330082835)) (node (lf 33539064422427) (lf 12482723880) (lf 33539064422427) (lf 33539064422427)) (node (lf 121510733373595) (lf 122609640030228) (lf 121510733373595) (lf 121510733373595)) (node (lf 8255135803) (lf 891789696731086860) (lf 8255135803) (lf 8255135803))) (node (node (lf 85837127663781805736280084) (lf 927848737836482614) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 565315) (lf 918834385984782390) (lf 565315) (lf 565315)) (node (lf 1892515) (lf 909832140437930040) (lf 1892515) (lf 1892515)) (node (lf 8658034801) (lf 91266713174036) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 872488965) (lf 3408193) (lf 8117396146029278461990) (lf 872488965)) (node (lf 7046766601) (lf 1135026963804553306) (lf 7046766601) (lf 7046766601)) (node (lf 121509793800333) (lf 8855401038958056620110) (lf 121509793800333) (lf 121509793800333)) (node (lf 7449927727) (lf 1099000918718709842) (lf 7449927727) (lf 7449927727))) (node (node (lf 9887797112474035109892) (lf 3195245) (lf 9002983983354093436978) (lf 9887797112474035109892)) (node (lf 958515) (lf 85768349745180) (lf 958515) (lf 958515)) (node (lf 51133264076869) (lf 1004393985764278284) (lf 51133264076869) (lf 51133264076869)) (node (lf 16712130791) (lf 6936777487219280986120) (lf 16712130791) (lf 16712130791))) (node (node (lf 1237139) (lf 10940022812) (lf 8560199085085080240196) (lf 1237139)) (node (lf 9224227824150620029098) (lf 14630469672) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 68725718605909) (lf 860285396503117862) (lf 68725718605909) (lf 68725718605909)) (node (lf 68727329235005) (lf 8560090967907697573900) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 270359) (lf 102265520914490) (lf 270359) (lf 270359)) (node (lf 125907840311429) (lf 112163071557696) (lf 125907840311429) (lf 125907840311429)) (node (lf 7852564549) (lf 1004413780195098684) (lf 7852564549) (lf 7852564549)) (node (lf 3219847) (lf 97863783038996) (lf 3219847) (lf 3219847)))) (node (node (node (lf 2617319431) (lf 3342663) (lf 9002893904764476096550) (lf 2617319431)) (node (lf 1548429) (lf 8855139796094808195088) (lf 1548429) (lf 1548429)) (node (lf 999912930287337614) (lf 1135024762163822678) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 7584194665) (lf 1098999268176199772) (lf 7584194665) (lf 7584194665))) (node (node (lf 3154255887) (lf 3506553) (lf 7969876246530466807864) (lf 3154255887)) (node (lf 93696104730989123407855638) (lf 9298023790048298139676) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 103367511432038939215151126) (lf 1004423672578670604) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 113643491687329514818043960) (lf 8117414143935113560072) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 101165808402568) (lf 1134996726765027356) (lf 9003056050843736145988) (lf 101165808402568)) (node (lf 106115557187741) (lf 1117010363385823272) (lf 106115557187741) (lf 106115557187741)) (node (lf 139103053766861) (lf 1099000915765919782) (lf 139103053766861) (lf 139103053766861)) (node (lf 1153060609606975676) (lf 7453367388276404027404) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 1564827) (lf 1116998271643877440) (lf 1564827) (lf 1564827)) (node (lf 1035941177349128326) (lf 13690994764) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 15638257863) (lf 945863680263340100) (lf 15638257863) (lf 15638257863)) (node (lf 3293453) (lf 972880879511109652) (lf 3293453) (lf 3293453)))) (node (node (node (lf 22541129293831) (lf 3490133) (lf 828755797172748330) (lf 22541129293831)) (node (lf 96218744414351) (lf 864770298930003984) (lf 96218744414351) (lf 96218744414351)) (node (lf 1513271052682756112) (lf 860280996443275272) (lf 1513271052682756112) (lf 1513271052682756112)) (node (lf 16443662515) (lf 7748263089678137262088) (lf 16443662515) (lf 16443662515))) (node (node (lf 1140973581) (lf 89619861889040) (lf 972878681830260792) (lf 1140973581)) (node (lf 3825655849) (lf 85768350105628) (lf 3825655849) (lf 3825655849)) (node (lf 66526963769431) (lf 97862910623764) (lf 66526963769431) (lf 66526963769431)) (node (lf 141303956185273) (lf 9002920909869565952008) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 12550643867) (lf 131952334995496) (lf 9003002018643323879512) (lf 12550643867)) (node (lf 1564855) (lf 138550143057966) (lf 1564855) (lf 1564855)) (node (lf 1827023) (lf 1004410480989077554) (lf 1827023) (lf 1827023)) (node (lf 2105567) (lf 8560262104693537964044) (lf 2105567) (lf 2105567))) (node (node (lf 10805813393) (lf 16913031292) (lf 10805813393) (lf 10805813393)) (node (lf 113813212455051) (lf 16912449620) (lf 113813212455051) (lf 113813212455051)) (node (lf 13282196226605860028456) (lf 1004418178912763974) (lf 13282196226605860028456) (lf 13282196226605860028456)) (node (lf 3178789) (lf 1098989367538040852) (lf 3178789) (lf 3178789))))) (node (node (node (node (lf 1597573) (lf 3408183) (lf 9002776811174164250662) (lf 1597573)) (node (lf 819750800901554310) (lf 10939531348) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 7315497029) (lf 1135019264605585484) (lf 7315497029) (lf 7315497029)) (node (lf 1126030764498567338) (lf 111057922941002) (lf 1126030764498567338) (lf 1126030764498567338))) (node (node (lf 11476787339) (lf 3514795) (lf 846774593728774194) (lf 11476787339)) (node (lf 102816619585683) (lf 1134986279256752144) (lf 102816619585683) (lf 102816619585683)) (node (lf 1089990970752647314) (lf 1004423672310235144) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 138555110105330) (lf 6936723444023752441864) (lf 138555110105330) (lf 138555110105330))) (node (node (lf 14161240211) (lf 963877532305375248) (lf 9002920938456868274236) (lf 14161240211)) (node (lf 67623924883483) (lf 12885426216) (lf 67623924883483) (lf 67623924883483)) (node (lf 138003407790235) (lf 120952655151124) (lf 138003407790235) (lf 138003407790235)) (node (lf 16980598971) (lf 990868890009632780) (lf 16980598971) (lf 16980598971))) (node (node (lf 121506572230797) (lf 107214598307894) (lf 121506572230797) (lf 121506572230797)) (node (lf 1614019) (lf 864793389479493690) (lf 1614019) (lf 1614019)) (node (lf 1990851) (lf 972882535221231672) (lf 1990851) (lf 1990851)) (node (lf 8657969217) (lf 846770192460890132) (lf 8657969217) (lf 8657969217)))) (node (node (node (lf 1409392645) (lf 3547567) (lf 7231970444888118886438) (lf 1409392645)) (node (lf 58827831894059) (lf 136350381572192) (lf 58827831894059) (lf 58827831894059)) (node (lf 120960038027404) (lf 981902372551442516) (lf 120960038027404) (lf 120960038027404)) (node (lf 16175194319) (lf 1044953873624399960) (lf 16175194319) (lf 16175194319))) (node (node (lf 10537246859) (lf 3342701) (lf 1098976173398786098) (lf 10537246859)) (node (lf 958521) (lf 819740899725983772) (lf 958521) (lf 958521)) (node (lf 48933972254741) (lf 1004406080392364044) (lf 48933972254741) (lf 48933972254741)) (node (lf 16577880247) (lf 6936804508817045258248) (lf 16577880247) (lf 16577880247))) (node (node (lf 12282159251) (lf 927831143905607708) (lf 8117513256112264724548) (lf 12282159251)) (node (lf 1548349) (lf 16912449576) (lf 1548349) (lf 1548349)) (node (lf 68725718605853) (lf 1004406082137194534) (lf 68725718605853) (lf 68725718605853)) (node (lf 114852675792889672658288700) (lf 7305739392490930634764) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 221199) (lf 1135014320964337722) (lf 221199) (lf 221199)) (node (lf 125357547602052) (lf 119859653066816) (lf 125357547602052) (lf 125357547602052)) (node (lf 15638241477) (lf 990895278490615868) (lf 15638241477) (lf 15638241477)) (node (lf 3293443) (lf 891813885987192852) (lf 3293443) (lf 3293443)))) (node (node (node (lf 79187223900077411688054791) (lf 3293515) (lf 8560280133385698639910) (lf 79187223900077411688054791)) (node (lf 61026049810471) (lf 918813493921382416) (lf 61026049810471) (lf 61026049810471)) (node (lf 6510207053) (lf 122607492390962) (lf 6510207053) (lf 6510207053)) (node (lf 17248952553) (lf 127558314983528) (lf 17248952553) (lf 17248952553))) (node (node (lf 5301723143) (lf 3375485) (lf 9002893914660080746552) (lf 5301723143)) (node (lf 135802102669491) (lf 119857237147676) (lf 135802102669491) (lf 135802102669491)) (node (lf 135804250415303) (lf 105012756578316) (lf 135804250415303) (lf 135804250415303)) (node (lf 136905775554777) (lf 7305793433487435923464) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 972878685320429704) (lf 102265520603176) (lf 9002956974950468698186) (lf 972878685320429704)) (node (lf 139100906021021) (lf 138546787385384) (lf 139100906021021) (lf 139100906021021)) (node (lf 138553297944780) (lf 1004411579963850794) (lf 138553297944780) (lf 138553297944780)) (node (lf 1056891) (lf 8560172032700990390284) (lf 1056891) (lf 1056891))) (node (node (lf 1826967) (lf 13825761358) (lf 1826967) (lf 1826967)) (node (lf 50033081294923) (lf 13825114190) (lf 50033081294923) (lf 50033081294923)) (node (lf 16577781959) (lf 990899676537126980) (lf 16577781959) (lf 16577781959)) (node (lf 3178773) (lf 1098981670956531732) (lf 3178773) (lf 3178773)))) (node (node (node (lf 9740061023700435124228) (lf 3178841) (lf 8560262121186212380714) (lf 9740061023700435124228)) (node (lf 1433745) (lf 113259361976336) (lf 1433745) (lf 1433745)) (node (lf 63227757764691) (lf 1004403881100640264) (lf 63227757764691) (lf 63227757764691)) (node (lf 16846315699) (lf 747672307484491784) (lf 16846315699) (lf 16846315699))) (node (node (lf 9731956877) (lf 112161125400643) (lf 9003002001051137835064) (lf 9731956877)) (node (lf 66524279136297) (lf 8855419025868775440412) (lf 66524279136297) (lf 66524279136297)) (node (lf 1549304248486510676) (lf 101161445556244) (lf 1549304248486510676) (lf 1549304248486510676)) (node (lf 9445854497302812360888) (lf 8117540244724680163336) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 12550627467) (lf 13087653934) (lf 9003056064037875679324) (lf 12550627467)) (node (lf 11806492703664705601592) (lf 7527109351664846848054) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 876645) (lf 1004421476105519154) (lf 876645) (lf 876645)) (node (lf 2056415) (lf 1044912086612508684) (lf 2056415) (lf 2056415))) (node (node (lf 1368227) (lf 963882483530252364) (lf 1368227) (lf 1368227)) (node (lf 8043708269824413548682) (lf 136353804124246) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1117024664621465828) (lf 1044943978019749958) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3326245) (lf 115455969345556) (lf 3326245) (lf 3326245))))) (node (node (node (node (lf 1597575) (lf 3522871) (lf 7453286337776762372134) (lf 1597575)) (node (lf 8486322024707295297670) (lf 138551552344148) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 7315496973) (lf 1117004865827766348) (lf 7315496973) (lf 7315496973)) (node (lf 13429734148749317144652) (lf 972892981051457618) (lf 13429734148749317144652) (lf 13429734148749317144652))) (node (node (lf 13624500363) (lf 3309923) (lf 9002893911361545863218) (lf 13624500363)) (node (lf 1089973376620322978) (lf 819740897712603164) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 64327403610195) (lf 74774039224328) (lf 64327403610195) (lf 64327403610195)) (node (lf 2023543) (lf 8560036922513145774088) (lf 2023543) (lf 2023543))) (node (node (lf 5704491029) (lf 107212048171024) (lf 8117540273311982485564) (lf 5704491029)) (node (lf 103916399648939) (lf 105559559241768) (lf 103916399648939) (lf 103916399648939)) (node (lf 9224371956933029609626) (lf 12818677780) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 16846250171) (lf 6567788564747913576460) (lf 16846250171) (lf 16846250171))) (node (node (lf 121508719730829) (lf 864793393975787578) (lf 121508719730829) (lf 121508719730829)) (node (lf 1613893) (lf 113262180548666) (lf 1613893) (lf 1613893)) (node (lf 1876069) (lf 1044957721445335096) (lf 1876069) (lf 1876069)) (node (lf 17249050817) (lf 1098971775351734292) (lf 17249050817) (lf 17249050817)))) (node (node (node (lf 4630683653) (lf 3260741) (lf 7969840207837843128358) (lf 4630683653)) (node (lf 1342130966965346314) (lf 1117024662070427760) (lf 1342130966965346314) (lf 1342130966965346314)) (node (lf 5302214727) (lf 1080983764853276756) (lf 5302214727) (lf 5302214727)) (node (lf 16040911055) (lf 122610042896472) (lf 16040911055) (lf 16040911055))) (node (node (lf 10537279629) (lf 3391859) (lf 7748479288848530505784) (lf 10537279629)) (node (lf 958485) (lf 837755299040804892) (lf 958485) (lf 958485)) (node (lf 64327672045589) (lf 1004411577950584844) (lf 64327672045589) (lf 64327672045589)) (node (lf 2039929) (lf 8117396129536604045320) (lf 2039929) (lf 2039929))) (node (node (lf 14429905047) (lf 963859940924637212) (lf 8117540277710028996676) (lf 14429905047)) (node (lf 4094124061) (lf 113255335444520) (lf 4094124061) (lf 4094124061)) (node (lf 68725987057741) (lf 1004413778718703654) (lf 68725987057741) (lf 68725987057741)) (node (lf 139105067245789) (lf 8560117989505461846028) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 86441664369572614215221262) (lf 927848738507571264) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 12027664488512300269574) (lf 138551351017536) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 7449944167) (lf 122608163848252) (lf 7449944167) (lf 7449944167)) (node (lf 3178761) (lf 990893079265738772) (lf 3178761) (lf 3178761)))) (node (node (node (lf 13355786375) (lf 3260753) (lf 1098969576329019430) (lf 13355786375)) (node (lf 11142328850567594852366) (lf 1134986279256391696) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 6510206993) (lf 122610311200831) (lf 6510206993) (lf 6510206993)) (node (lf 7852679219) (lf 134153237332076) (lf 7852679219) (lf 7852679219))) (node (node (lf 11745239183) (lf 3506557) (lf 7969903268128231079992) (lf 11745239183)) (node (lf 135801968418983) (lf 138548935098396) (lf 135801968418983) (lf 135801968418983)) (node (lf 9076798002144061571270) (lf 1098955282677751820) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 136905775325369) (lf 8117450172732132589576) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 1946378251) (lf 1335336) (lf 8117540285406610391122) (lf 1946378251)) (node (lf 16980091037) (lf 105564793733166) (lf 16980091037) (lf 16980091037)) (node (lf 138553297830044) (lf 1044940128319766570) (lf 138553297830044) (lf 138553297830044)) (node (lf 1007735) (lf 7969903243938975268876) (lf 1007735) (lf 1007735))) (node (node (lf 1318945) (lf 14631329882) (lf 1318945) (lf 1318945)) (node (lf 58829979607051) (lf 131955220676686) (lf 58829979607051) (lf 58829979607051)) (node (lf 1908841) (lf 1044957722250641476) (lf 1908841) (lf 1908841)) (node (lf 3326229) (lf 1044942872669356052) (lf 3326229) (lf 3326229)))) (node (node (node (lf 9731907717) (lf 3359067) (lf 1098971775352274986) (lf 9731907717)) (node (lf 1581201) (lf 9664462864) (lf 1581201) (lf 1581201)) (node (lf 63228026183699) (lf 882780300131205128) (lf 63228026183699) (lf 63228026183699)) (node (lf 66528306159701) (lf 846751500763037704) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 10805715085) (lf 819744752043212816) (lf 7453367414664683094076) (lf 10805715085)) (node (lf 66524816023593) (lf 918829986595848232) (lf 66524816023593) (lf 66524816023593)) (node (lf 1794139) (lf 122608163454996) (lf 1794139) (lf 1794139)) (node (lf 9445854496202495295672) (lf 1044909887589253128) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 1286173) (lf 107214061436974) (lf 1286173) (lf 1286173)) (node (lf 12953559225) (lf 112162400469046) (lf 12953559225) (lf 12953559225)) (node (lf 1892581) (lf 122607492759602) (lf 1892581) (lf 1892581)) (node (lf 2023615) (lf 801731996492808212) (lf 2023615) (lf 2023615))) (node (node (lf 827433) (lf 1080976073842098252) (lf 827433) (lf 827433)) (node (lf 1679437) (lf 136354072559706) (lf 1679437) (lf 1679437)) (node (lf 136355549880548) (lf 122608834936902) (lf 136355549880548) (lf 136355549880548)) (node (lf 3162411) (lf 118754504278036) (lf 3162411) (lf 3162411)))))))
set_option maxRecDepth 524288 in
private def p34745 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4abe31a86330b394ab61b7813305c11b262b1879124921b24955c8931197233446549598ac6079429e8572924f249c4ae896d12b20cec94b52a98ba217da953c40b084a3d9a952cfe3228a128489e52a3a00e452c2559166a5431dac3b9874c892b19e424a529f82da02dc0d0529d8f3a1d3a828cf9120a212ac827529b9a5638bc2558deaa5333f5c88e84ab2215125608c8494a52f158c3cc8573241a0dea94ac39b0c2a1672949c58d003e08721dcc04707710cc61b68330a52307040e5814e900b20ac402528f8392075c0a7528d83da072c0d2528b80ba0872944c56b0ada1242943c5d90baa1e12942c1ed029d4a0e38b8330a4031e7490052818f3e0e2a93fc39d092949f62e180510bda01e493dc8a90f8b22343e2527982660b9a93bc1f70ba2086293ac0cf04c10cce1b68332a4e70db438b8332a4e305bc0d3526f8f0e1a1439b526da4ca3d82935c6410c7a1672934c4c909ed0e9e1c783a69ec3021411f44099ec210247aa840b1ee910267b0926908123d62934c40f1ec33d947b084211e9d44b620c84072259499e3048085247e08fc932d1b30f91498e3b987690df9498609a84e2a34b0e4c30591a524b51046208840d2291497e01d9258a4bb07040e58150a4b7023411f52598b560eb292bc4250b5618241c78085007608fc8e583ac9083223442047dd911a1f7292ac6570caa1e12929c1fb0262044410e858b054149463a58696a49f210c3efc82b0fbd49362c4858b0e452df62ed8b7ca497047c0c742158ef21dd410a8272a49313c42b952478f3e1d42922c62d06d2033c12f52438f1a0de2920c38f082e16ac1d4523f810a479a91ed1b30fdd48ee90d879b0f0948e61cc856f0ada0f4a91bc6dd0dde1e1291ac08d047948ce0f9923181c2040a917c22b044640aa0acc5b10b5a45420aac15503860562916c11909310b3e1b382cea45700d41d4807524531f0441d520986c64822913c0350751086e0fb806904d6086a912c2d316f9488e04a83f6a44320b4403c8e5100d487e0e381d90205487644887e391b61f8a903c6a3240d486e38987110b3948660fb821aa42f02541fc4b7d83ee2df290ac5b50dd217da909c7150aa61d42908c62d040a0982228c56f01d21142907c09507f548364198895912e2252905c36705e648260f5837ca40f0d9c102862d04c206ec16852058e1e05a418d520386da1c7c900c6330f0947fe2b5836d0e421e128fec67902320a820d5c6690b3a1abc34c41a9835207040d551df8afa477c31151fb8b9201541e151f983e6040a8fbc22323eb080403b91d18fe21f0646a87c08107020c87685b523a147ce2028622a3e3014403c51ef9072228c1d586890bd91bfe38b87848df71bfc3b586faa3db1e743a651eb8ffe1fca8f4c22f04011ece11782010fe61ecc3e691e7805e107c8f2c0f3015522c641e864f0f6622c430f51e3908a20e28f0c57d23bf22b446988988107020c8e8d1d121e14776303861ea3b7182430f51d98e5a18828ebc1ed02a5475615e90f0a3a70ea431191cd907a1ffe46388b08f73170c3d5c64f0bd5020e87791d3010616e48678041071e43bc2cf85870b0a15fc1008225045e40b475e805d0f72086c83482530c123ef415682bb211243048e6802b0232439425583ab1072093c3d58f3b0ffe021411e51cd8c120e3c2cf85870b06004c02182a31e760c2c2128085047e0ea48e5d1cd0ffd1ee62c3857f044a472a041c5b9219e01041c790ef0b3e47541d490ef010600642dc90cf0082167c2c3857f107221043d587b90ffe1fd41008225205a086c1318253235a41a28eac40b084a437c04a8f3aa3a71fd43dc88410b72433c020838f0b3e105c1d451d1857e3ef28e7c6bd027e0b92428c851239b234c41c51cba05a098c10d51c98032004404043b9885e0ee28e3c6770e420a8a8e2c6bd027e138a8e1c85111a61f228e0c6d50dc21e121dac047076946fe0c28427016146f638a851c800b101400251ab8db61bb43c24625873646aa16cc5d105b2019410e46218c4a15dc31051b58c0e103c31151ab8c2a027c1fc47f98af217aa3aad1b50ff11146321845087670e5c1d947538ea61da43aa4005800a000c8d551bb8ade1142426c88d109946e64698850a36f0e5c1dc48458f5621128dac8d3114546861cb91a0a367234c3ff51b1908e214a8d3c609234d46be00191ad8c1208f2435c13503b91ed63da886a8003001400088a58b860f023d7c7af1149211e3d78846a357181c1f251a9872e0eda8d3c8ad0c4546961f291a390ae200a3fdc8d50ff546862dc83b890af1ee442b48018ff62354400519f91a61fe28cec139027a00aa8cdc13b026e00aa8ccc131025e00aa8cbc71502e214725bec06904391a762b583eb08a10dee1b1837a8d2f1a742c1869696172df417d82ed05f22c2a5bed19716fa0bbc591519785e20bf45804a95952a2a442778a8ca32b05b40b883faa32707140e681a6a32307dc2c58299043d3d368c9919523213cb679682af1e99465615b82a72131464e1599192a32346448c9c2bd055242428c8d081055e43228c7cbcf08d229d28c6cc0308ca2a028c5c46308b22f728c4c06100ca07728bfc04722fd461e24e84af1fe546161c784b7074d460e019803d007239928c0d1811ee2108c8b65181884a10847b6517f88560ee28bec1eb06f1) (ReplayFast.packedGroup 6 0x215c3ea5325807602ba991c61304914c8638f8332a63f058419d8190a5db0d24976531d8ef609ca922c23324894c6e384831ca63316e48d4486b8ada21aa98bc37b0e724c56460882ea6271c54988c17125c54c3e3d788aea61b011c1d9530b8fee210a984c1d3029d4c1e38783d70a094c161218616a6071c842905301817a02d401552ff8abe147a97ec13305c94bee43f87e08fcf1f9c47052f982d2141297bc1c503a6054297ac5d125e7017490c52f18c721962977c5d124314bb63c6837aa5d7176c1e852e9839a040a973c1630a6e4b963838504a5c70fac28f52e187d605ec390851ea5bf1e5c1bd52dd8fa620ca96dc79906f5487690e8190a5b30554967c13306114af6127843aa57716d42fd52a5818610ea45ec835117949e69138080a4eb18c4130525f8ba24a2a92cc5cf0bf5494e3da883ea4930d34151524391822242402c0c103451fa63048f61100a1fa291ac43b086a0fac2ad522b913a223a913c05900b60772905c7b70fa9481e0df88a0a40318dc22951f78c6e19628f7c1190cf20a8a8e9c7370b521ce28dfc5af23dd09c61b88270a34b0e3c8e951858d424aea364c4f10d9145f61b7927891db0e3c91548eb85ee481a474c03323ed239e82592a491cb1e4492448e3806e46fa46dc36d259d23662b592bc8a07159428144118826104246ac42524bd234e3899200919b02348d248c786d249d2462c13324a5230e1b1924291770e3c92c48a5871e489a44bc60b246922361c888a487d31e64905437d86c60df212fc36904bd0f0e1c983e8877b0e441de436787220f0a168c36705a109861b4826084b70da412d43e587260f92166c36705990b2e1b382ca86330d9418c425d86d20972442c36322f90de61b1837886ef0d8c1bb437586c60dd21d4c38f075120de01f9184874b0e3c1d243ad871e0eb2242c39509090efe1c883be87830e441e04481872a1202244c3950911120e1ca84828a0b15942824835906e20d2414c8371051207e41b881e901f20dc40741bf912e06fa437c89710dd1f9644b87e49057225c44247d3912e1f4a006c82b00191fde41587f68fa320ac3e847c790561f1a3dbc88d0f6d218644688608f9f22343e740579176015a405c8bb1015226e466889a821f2334087486d919a21b2409c8cd102521ce46688729133236c44c48c191b62362440c8db1101208e46d8822913b239444e47bb91ca1eea43fc8e510fd20864728820902b239440a48b991722312445c8b9111521f645c887c9113231c444485d918e217242ac8c710a91f3646387cc90f3235443c485b91aa216a3f5c8d30fd51ea646987a890cb234c432476791da1d9a45fc8e70ecd22864758766913f23a43b3489d91c61d9a333c8c30ccd226e4608666913322fc333457d913a15f23f6c89b0af91fae44c857c8fd322842be47d5913e15f20dfc7ed037d1ef63f581be8f771fa40df410f8faa043a02bc7bd00ad00363dd800c8f6f1edc00647b18f6200323d6c7ad00191ea63d4800ca5af10ec1fd431b86ca0c6a18ec3650639133e2b384ce89a3159c26843e387260f8a1f3c39307cd0f861c983e0890f0e5424345738ac615ca8c3c4b7230d4b160f592c4a56f0db495b43b7872e0eda8dec56b23794a061b59280a51707dc94543b9872e0ee2930c56d24c14a560fc9294a5070db494152258bb6489292dc79924110856305925a81cb039410a52238736488a916c6792459483e1cd920ea38f07ec8e3520586ca481290bc39b242d47ee1c891fa876b0e5c1da52cb8b6e46a28cbc553232d09ce1b8827288ab15bc22a517f873645fa28cc56b0a310ec61cb83b087fb0e6c1fe43f787360fda1fac39b07e9113e2b7844e889b15bc22644538ade114a171c36f05c50b9e1b782e685d30dbc1744491873a124219ac36d06690cbe1b6832e865b0db4196421d83ee087210cc1f70431087e0fb821e853b07ec14e42a183f60a8224cc39d0931124e1ce8492842f07dc10b43d187320f42273c56d09cd13962b684e489c715b427142e186de0b82172c36f05c90a960fd82a4853f07ec14f42a383f60a8a124c1f904910f4e1cc83d2879f0e641e743cb87320f2a1e6c39907990fe61cd83f887f70e6c1fd4497873a125a26fc56d09bd13862b684e087170dac1c552c78c6e1a72290c56b0a4114762b5851c8a3715ac28d451f8ad6147a8cac39b23294a4e1cc92caa5130c1496351fd873a4a222cdc59b252547162b691c4a39f07ec8fe505586de473a16cc1f705b1086e2ed821aa09341247c89055096e413a96ac53b252d4b4e2da85f725a3162c34a47fd919a1ff240ec81d10eb225c43a4819919a2062967c241065941460b781a09f0f3e1c82852cd8bb2174437b42718f0a09c40ee52cb80d2176c1e943ab871e0eaa964c58d003e4862963c36f0d6604cc17252c58ac61e642b9504ba096127c25c84b51fb1412e82584ad09523f6a825cff1098244d224ac39d09294126824904b09823e22824c4b9096a3e127c3d2c51f0e130482452c5895a12a47c252c38a7a4a5a960c4ad226d4afe26084ad22714af60bc80db03b94aee3c885670a0611d443f888111ca236c4478871249206bc26747e7906e1f9a94bc1eb252d140e0b4870f08ea140a95cc1f3029d4ade38b832ea56b13c42768b4c876f01141db52b38ada13f2958c5d10bf5)) (q (ReplayFast.packedGroup 6 0xdbc1b58c7519463264a06c6e90611502614185f89c9f108472751bfa80250241b6836f237e4f8469351bfa7d6342c020838f05261714112836d06de0dc432e829d053e00842c8824919ce46fc3f586091a3d5026a00804105261714112836d06de0dc415f829d053e008432d85910cde09246b28201071e1fbc3f586091cbd50061448b7796ee0afc680530f86e20dac14351eb8b860144a144ce3a3d6187a149c29319c61e0c3b894190cb20dc41b591a4a36301dc93d85eaa34b030c14340058f9e479a000c43f000a46c40004e558b8617aa707c5a10b86193c2f5930f0c3d338e671941927961e0c3b8837106d6487c32c82869bf7003c8d44df786e20dac90f82869bcf19b493f4ddb8e564692149cce328120a4a6e2d229075535ee01a83ab245201da6b8c84d0fa935b601a83a910861f1c03c4d5fa3960ea2149d411052633462d385b31bb50a4ea08829319c5324e2838490991b164434a4c71810a503a149c293190e323463882af1af531c6643940d06de0dc41578c70991b0abc6b64295a65217a2149c36d06de0dc41498295191a324c00d82a50b160862649c36f06e2085a646d40d06de0dc46b68c719ae2085c020805d18e208bca158200990f0db41b7837119070a7c14e858b18fb006c10f4b7786da0dbc6f393e11ad90a561b6836f1cb24f846bd429386da0dbc1b882951bb639541c793cb19320a4c6688425114a20e45bb8217043200642c485bd04921fac3048d5e852750346fb805100820dbc1b88c7d1c1e08641b683710b1216f41498d5f0126092263ed40d0f0607641b7837104321624229921698df02140554295852a31bc9e58c7c98df31bc9e58c9c98df37ec6439423190618246374c839bf6321c6e286651905321e9e58c86990701041b78371042e08649e58c8300321624646884507f620e428383a90842324a6e2cdfb071e37143f68847190750341b78371042e08649e58049003216246418c8707f210f44464dfb80820e3c6e2840b0c0e2ddca0087d49b8b50341b783710b7a170c10f805d19052dde1b6836f05220a345bb4c6fa79631ba14ac22f1b890a4e304838f06da0dbc205808d075220e43f587a9052a0a4c5bb4dc5a81a509c6e2942d1bf54c2e98583a8a85b010410087f510824902a15c035284950a6446807708c217aaa13c0330402509602887f50f8a01e2a11c36d06e2508630a809f04915046671836f06e250442bf8218a83f101430f541da65217aaa0dc6090fd55066a048ce2a82f003c8db54158c160f92a08d41119c5504e8e88200a8230dbc1b891b7001e085aa07c7b70fe94e0e9c18bdd08b629faa06c36f06e2502e2ed8069043d50261b7837124ed501e2c183b6a80b006406654038fde1fd43f991b90f9e1ffc1f280ab08c2187aa00c84107514d1e9a3818ea7ff170c1de53fd8a0e483a9fdc0f300ed4fe626993f780be0f429fac08d0c160f9a5d5c33b06922eaa9f9c64f0c3d4fc62dc83b8a7df162c2fd53ed8b6e0ec29f5c36d06de046433c82a4a7d301148db53e78b6e0ed29f2c7e510194f8e3ff861ca7c319bc14f53dfa66a02ba9eec085015d4f6e3048f60a7b31f343f953d781e601ea9e6c5c300a20d9a6a5c4d31a5f173c1e84ce386da0dbc9e68d2f053e19bc67182bf1a954f560bf8360a7a713a40a853d18b720eda9e7c5b7076d4f361568ce2a7970dbc1b893c980ba085a9e3c34711854f161b2870911394f0e1a0834717254f0640a882ca77b4ef49dfd3bf17ba118453f53bf88d2117453b53bd95022f7c22f8c02a6174c2c100532d8cee4cb239cc7090e714eee0e58520a77304d40a853b78132023c21a53b5809e00d403c9229074d4ece0bd87210a39490e3c59242a763036c06e802aa75f05b40b593ad80fe01f401552dda5ba0df29d5c1610e120c6a9d4c35524e54e9e35d82e8a74b150c0c853a3903220929d0c54316954e7e2d983aaa73b302422e8be0a737117456d521d83ca058c295921d0ae54e660c381891e294e5e09f84e6a72b1a84366512da25a1022089c117022607729c9c53f0a82149c57c5181a30244fa9c8c53f0a8214e4579538f86da05bc0ee538d82de0cca9c5c64301d2114a9b5c12d26d54e26411882ea70f488412f533d86ae4cf296dc1eb25b54c4e2a79312a70b3014541845f17c14e0e22b846514ed4e060b792828bff058c298924a8bfb17f42bf85fea68305bc9a0537da6fa05d414e537f809e084a9bed1cf26fa0a7a9aed35d031d4df633b851ca38f1dcc8e382e4a6f70a24174537985c21adc1515377851648129bac82124094dce09f84e4a6e304d427252438ae6490c39b536f859e207c3b3536d873a0e6c28d536b8d560b3a9b4c3eb26c54d9e345811f200d4d960ba81dca6c71da43b693618a3e4d7e0e691baa6bb1f94413535b8fa2210a9acc7af10754cbe1b6932ea6af01141d952e38e2a4b8a9aaced326a7088c82253518266054a9a7c5810b221a629a6c5b50d31069e0f681a6a6970dec9a4c191268f1f944195345a6160eaa9a1c13509cd4d061209272a637058498d533f82d605b4015531b86864c6a99ec16f24e54cee2dc8698a6731dac3b98750a66f188c99ac7d1116d49c60659271034e1d440b687132667092412853318d6a1e12997c71b06624cb63398784a65717b4994c7af0fe14c9e8ca845490af) (q (ReplayFast.packedGroup 6 0x397405187770ede07240e88e4903461d343958af2a8cf028c0ed81c903a24f4406b8c9b085239240d18103094e51960798a48a8c700dc08483950956493c46a4dbb8ad605fc0c281831c9236ec15f8e5d28c31d2c2ad539da73a301206bc56b0ade0fdc1fa80110b0246da069c0d301ae1ea2a2fc56d0ad650faa2ec66f0d35516e2648df8a8b30b9c14f54578ada2f92a27d44f1a39493e9278122a8ab13d4a29c87910754e1e9c38a7b8ade15b453d945197e6117c5ec53878506512a904c799241203643189386a89f13042558e5d289b510c71247c38f9a1f0aa25d44b0ada2fd2a25d44d0ada15bca25544d8ada2fcaa25c45d17b151263cb8376a88f07ac3cc87070a520d1c9e39315a62a1cdaa22c8430f8e47c2a21c66d23f951060d08558a87f0e749164cbf997e4a4c657543d80be0f32a1dc52915d950e6390817b06654c5e3c68707262d50de30394198b565062975c06925d550d62b1853b0d06239495586cca7374e6c56954338f421bf237fc79d0dfd50c69ac85eaa5d30704974542f8ba24dfaa16c8bf2853208c18d5425855e0afc73d5403810e181ca01541f8b9e0f3aa08c8b30c411f763ee8122801300241d853fb8f421bd49f9c77b0cb14fae8f08f5ca7af1b0c27953978e2a14628f5c58b04393c3e30a83fa8fd316843dc800ba6520802004c047008a00b40098011001e167c2c185b9075e16dc0058009095a1fa47878f03247a39d27aec41f27e53c3e0078011002600b400484ad0fd23c3c7ae8f7a9ecf098c90c4f5d895a167c117858104021fc43d7857f1eba15ec3d54f5d845e08043f788450fea1f143f887af23d63d741e884c70fe61ffc4328109091213fc1fd82131ecd3c3e0078011002600b400484ad0fd2167c11782010fea1f149eb4c71883e03cc05847e98212160c2cf839518e11ece0438413015500262c1859f001240248058e8d272e3c62004c39500121fa21ecc14b028a0772004c5830b02167c2bf83d90f6600242cf8f0e9fdb155c0b8855e9fcb155c2af8f9d82e21482787c22f04021fd43e78f0f1e23001c8f34f0f845e08043fa87c527f500268068fed0cba08bc8f483fb07f21fbc3fa84ff087a211443287c528023f941e884c7091203cc00480768f671ecc8068f0f0af2182c7ce8f1126970abc7d74f11a3d21fc43d787ef233e08bc78887fb05860a82788d00d045e17b47c786c51f860b4c1528241043d3c3e8f487ef2372197404383950fd6170c7f283cf087a101c1f247b3810e1eca1ecc5810b3e15fc78d8f1d045e4fac3f787f50fe61f143ff83d9284a3c3a1ecc8650cba08bc1e884c704263c441fd84ff0912002403c42138c0e193ca0f400b8b02167c2bf802d0026004400783952696084ca0883d91e363c7432e93eb0fde21148dc886528523c4430387eb0b863c3c1e783d1087a131c242800b080a0f92a14c3fb07f213fc21e84812802131c1e88f0ea7d708bc2cf820087b316042cf857f072a4fac806865d045e50a47f28bc907b21fbc10043d98b8621143f5940107b210f41fc8feca85308bc32e83d1098e0804a1687ef1fda2194a1483faa85b101c5e453fd810e181c9fe542989fe1202a08c3950fd33a3c7488e650cba160c2cf82af057a0adc73d8e7f1cfa0a8415182d306160c7c73b8e790b8a1fa2109c2bf042550062e1805107814dfe169821ca0ff1c5c3a747fb8b8a4dfa109c213280239d23d6c5c30bd9084e0848583005a004c1ca93eb1e0608bc15a90fd055a42dc15d82a1054644ac16182d3063e417c83f85c5009e021410987fb0f5948f615682bb1d6a3b54a0882a31d460c2c18f8225247a3aaaa08c2b505420b4c7625401845e2caa9fec41307c94fbe16982a0a697160c2cf839527de042415f8c719ef23c040168013055a0aec15a934b216a44a487d82d30546417418f8223009e41f46388200a7df402478c93eb883e2f229cbc2af057a0adc9cb8fad1fa63f0415182d306160c7c7c68f9b044648f63048201247a3d829cbc2af05423eb29a5c2ad054242d29a2c13509c146fe21283a89cb31af49cb4e4f807200cc7364ceda68a32c62d98041040132a63fd87f0993333b464c824f19620ab46544d6b8dd6494267dc1e3269533b664c8ced1ad60ab467d4ced99320aa415d8cec9c571bac34c4e1f8dd61a5a468c83511a1378621693fc9b831e4c1be4c8d8b0232325cac343172933768cf8210993332642d985ad1bc132668df94011932370466e9401237e32646e082bf195137069f78dc1057e503c72c4dc1a822387c15f83ff06da0dbc15d829d281e50ac6e0819f1c9e397a70fc2bf00824fac1b8836b1c3e0eb441e87ff281e0a1c1268e5f0c8e476c6b24e1f896e12ac70f86e71c555046a0882bf285150ae0098021019950a61b6836f056a50aaa0cc3ad239a187aa08c36f06d60c229f7d40f1a4e093c15e8cfa9a17160c9f74c99993232a4076829301fa319c474c04f11d1326615a9401237e3264685941119513376a078cdc9a17342ca1482bf281e03b49f582931c56328c2559418a853342c1b6836f28520afca15d3e11b4950a6a07814d28520afc7205429896e2caa685d3eb1a16503c69384a901da0a4c07e8c672833013c6bd4c998526088c64c8ca901fa319a64ccc992823503c15f8cdca81f0db41b793e099330a4c11182bf01fa) (ReplayFast.packedGroup 6 0x47a26abc22f0b4e012ca3d4d3d85a60c2269bc56d0ade34da65fc7bd18ab07240eb93d28f7b315465f8dbb0f7a093c6d64c559b7634f43de8dad0b4e01742ef865b1bfe092c6ab80850c123d7445691b3047a094c15682b5042e121c1698d8c8f7b315465f85df0f7931566dd8d3d10e7017430e47bd8576196a30ec04301fa0202025c5df0b7a17142e1804b190a30fc2be85c50b86012c64285bd1a7a0ab415a848729263632025c04b09d201b42f1c1d7039205422e0c2d30542006c9bf404b8bbe15f42e185c500960afc71244878ada15bca44404b8b8617146f8928f24721bac6b98e39006a31542e085750af615e42b094430d2e37bc39284ab02120eac41c8843107a21943ef87c70ffe1214243812302c6012c2f1861d10e5012e03d807903c2013402587bd09a14a3e036928e9ae7170c2e28d731b1a0ad4a424d738bbe15f42de94130b86171415f8e250dd616e434c866f18bb0ab46b94c558ada15bc62e929318a9524e02e937e9a6f36b49498d36a9231e043b78658a91335cc9498d329bdf15b42b78d41252637baa42c5df0af9504e2b6856f079532162b6856f190a4a4c6364d8d8ada15bc6c692931a6932fe2b6856f197d376e019804f19d7504c03c4cad844a08bc63647d5880238322becd231522169c32d8cad0ad615bc67594851a5615f46849223291a0ffc2168d051a3201046ed457da90a2a442d3865b195a33ac91c8d2b29120e4c2be87ff0fda1ebc202864f0bce186c3ea872b1a0a392468c548599d65212a47c56b0ade02541fe4ceb8c0e18246758d08a917011c8d45485a90a196c6568a910f021dbc2b5948b1a0a4fc468c948d1a12140432c864f17f952362b5856f0856488aa45c5a70ad615bc020948b1a12488c1ff88b191620ea2a45c5a70082102c1d4883d0ffe084a3eac57d0faa1ffc420861b0d060e92a44c56d0ad6197432f8d0f287e33c268ec43f17bd2f663c0876f0ada15bc5ec86591a39506e2d0941aa90f38642808e28a90b510c68754418a6e150c61e53598616495a6bed3590751196e32d8d2290e715b42b785c50b86510232dd485152221cc32d4d6185a6085a32dcd0f072a48e430480390b4e3d749f588ad116e196c33291b30fee33c49ed8201061608b4112829f19f20b4c6724873a90a1824042887328d200e454885a701461e043b78d6107fe3d7432c88ad116a22dc8d987cf0fee094411e8c6f0402094c076822d1afa0a1aa42c87319d751a4675541da83a0802a41c43f18814d6e9ad80aea9031684712947f842651f621f88ad23724ff2a3dc7f10f5e1eaaa3cc5c5009e08a41085477a66a479aa2dc5a10ada322c64780870c0e193c10988ad116a46e43e793fd07ce1ecc22f8c4308ea312a8f4c5a723d1513e2d38200a89b15b42b78051009e51066ff92931a914e1e0f5879906fa48349624e5da6b60ea2439cd091cba21ca66ac56b19aa1d2c2ab4e5d95221e043b7856f087e348c32c864f17bd21ce6848a911a0e3974691856f0ada4a4c6728dbb18d6013c114802f10e6343c043839324721684303847f11461eaa23fc7a908fe1faa91cc56d0ade17142e18ce52526341a72ec0a303b607242b592391a0e36ec63581031cb948e62b5856f087e2f6a72ec0f314f9395e21f8c269c7315b42b785c50b8634ec9498dc89be315b42b78d43252637c2712c56d0ade353c9498e029c2735149498df49bf346e441c83a89bbf15ac298853d183535f61bf8cf891774f749ad88ba9a3b15b45f9845d17e933569f881c903a215aca204c9b8ae230e2620c0550b920f02439c56d0ad6124c8fe801b0b1648e23dec8730f7930fe02f9238952315b42b58c41187e38e45488e25073a48b4a218d7d1cba0ac468e4a919cae2a446ef85ab19aa384c205938708f611e4a268c9b1bf220e41d24df99cae2a446ef85ab19aa384c2058607072646e41f2843f1bf2017c91c85bd0fd5513672b8a911bbe16ac66a8e130816181c1c9856d0ade00d4452883923720f9421f8df92526351c02787a89c73310466a8e130ade0f6c5eb4c419522513c6ef4a919c7231045488e498eee1dbc2b5842f0aae15640cf874e95231e043b78659289a38949c38e4908ea335470981db039215bca2d8c29188610fc2308df928ee2a42a2dc7810ede1964a268e25270e392423a8cd51c26076c0e4945b087e117422f8df9152651de6dd8102a8b715bc5eb4e49a89a389471c8e5d187e12b468e4c3f8ade15ac6138c3d0f021dbc32c8c3e988351347128e391cba395c66a8e130eee1dbc2b58e490e9a1294280872b188151362b5856d1c72397468e8397245a0ac46be4e39a89a16e4a2d8e39076e51d694794738dd64acaa2dd38703ae072427484c91bf205446ddc56d0ade50f261fc45d187d367e2c582a09ac315b42b5856f07ee0fd40108591093133562b6856b19aa38942b78d6107fa00842494d6199aa38942c891fc99ab51a46b093870ad615bc6dd8cd52446025472b83ff085a10ac1fe86091c92377c2c485810b2216ac251945b1a3a00fc1d6883d0ffe0ad415f8d9f0c46397437587250d29516e2b6856f1c720f2ca2d54718ad62bcc620852b188d51be180838aa8db0c2c1b04dbb9b763472a34c56b0ade519e04f861507f9518e33782a29b77395c6dd94631bbe519c72e84ad28d251ae21480d6a8d3)))) (q (q (ReplayFast.packedGroup 6 0x15b42b785df0cb204147118e0d1c9a193c21f84c9185d04163c0876f0bbe19642b78105290e0f7c61a8e0687bf15b4264849b1875041608287810ede177c32c856b1c52193c2b88c50820b15b42b584c9093630da069c05327e25234a218181090e15ac2b785df1c1238d47108501292238fc327843f1865014e2ef857d07be06042f18a5900a6517c08e85a5007e0eac41d87af107e21f400684870096034c93485e70c9e38a2069c1d7039211da029ca5907be04742d2803f075620fc43e88430fbe20e4069811d090e0ab402940d3820a1934427405398ae21944228391009615b42b0856b288635d42649269077a0d9c27a8bf1090a1b0406980530e161b1a52cc18114b20ab46bb4a59801a178c02e83df023a06042d2803f075620e48d9856b0ade19bc15a82bb1b3236d4169937f042e0a8414f858904a6008418f83fd1ab6225c70444778d7e11dc0a9484f8212041c6ba46638602054a326c56d0ad619b424c45e38302178a1efc3df08f3510c6e843dfa90a121c0c08dd509920474a2b418183020f7c23c8de4898719bc34a447983020f7c23c84870ad615bc2ef84c30cb632ec3f480011b9a523c911860107fe383a261c18107be003415a8d89055a1bac2618d6e87bf11e424387810ede15bc2ef866300a2213c08e803107be168432c87b90c9e22a46158c430f8a117c03b43df909e198c2dc93d108f2510c08e848703b607240e88a5902062a2c21f864d28d6068c66d83df1c9919363268cc29517012c2b7940118522a2c42284691146169c2f54a598ad615bc1dc948d1c9a3864a438e56909f121c33180510b7211e4a21856b0ade177c32d949114b2336c01983b9291a393470c9487087e50046188c33109e11a43e3807694b3198c23c85a1090e1ee445587f700660802331c5b927a2510c243856b0ade177c64786630cb631941dc948d2922328464b8c8b0c9e10fc2808c328cc74f44243811d0bbe3284a48864f03b607242b78c2b188610fc22f8c8b152652340814661967e2d1422e8b468c9b03cc52c447983020034116948508f219349e8822f18ee0dfc3758d3d0cc119361168d89045e05346404479830208bc23c93d1057636aa0c0c5df0afa0ad400685df195e0604375857d0c9a309c0a6822f0cc30ab4639464d8bbe06042be8caf045e053423cc2bb18f506062ef8479196a196c01b84870b4a04741d5883d0ffe210c3e88839236631b40848c590722012c2b082bb1b06368c212824b1aa6506c304808524ae31bc9ee86610cc6187c11e87a902c206043268649019e014c9034caf808216942ef857d023a33b2636c479288600346628caf1b2a1bac2ef8c6d0cb532be2ef82b50cb531b615684c31ae911e62ef857d08f200342ef8caf045e08b46368da2995f121c02585a5007e04741d5883b0f5e17b435f800d056a0ab4a228da31afe11dc6504cad8f22487223cc5df08f215f40068c6d090e00fc2d2811d0756210c3e3822f23e1130e3bb81d10cde0b4c69e82a1053e0dfc00d84c298db05342be86eb05760ab463d8c73184f0dfc69e447988f208b43c0876f0ade177c1178c7701fa19642be864f023a30ac621845f152511e624385a50bbe11e42be803f075620ec3d787b888f3177c08e857c801b177c2be8ce11a86121c08e800d1a76169402083ab10861f1c15a8d35029a31b465691f0801b32fc6a08cd5023a121c69693d118da00c423c8d3f001a16846a4447998da076c0e481d128d652346a281a3195e040c1efc18528c900360288391009615b42b5856f087e3094613940108f2213c423800d07be1fb2696ccbf1a820474243856f1a9e168c32e8d2d1a7e10fc5eb4d2d890e0e440259469291a34b46578d490c124faa6abc5831a67004c8d44ce18bbe15f4243856d023a32fc6a084c917c91b1e09192690d8e058c0f281bf0882228265fc56d0ad632fa66ac56d0ad604240838d41287e34ca65fc39d245a510c69982b11a9d30d62b8864f087e30d261dc64f187532162b88aee88ef1ddc0e8805d05a64dfc18482170b160a7c1bf847690df0dfc18447bf84824ea2261c21708ef098c199411d890e047423b944305760ad43df8dd11b12130c250814d1ba91efea2184b7097a12ac7108e231b6235ac6ca44c3a88600f42d38dd1190236ac253822f24fa376435f925088ef047423b82bf1bd511de08e856d0ad6130494d839d245a34da1eec01b23d50476243811d0b0647f42dc8d571c9251ac23b84ad07b904761db811c88ef169c6628e0728fe38a21eece1d19c25204731411d873e121c64283b928d6460c1ee9443023a0afc65343dda30651ac3c0876f0bbe0f746478c65095a329c66a83ff0cb2516c65043dda30651ac1cf811d80a2148c1c8804b0b4e08bc8f8927d0f7e1f1c35f8845115650041b385eb09da1a843c782bf05760ad408e86cd0f52233c43784c308ee1fac1ee8e1d24a236ba642ccbf190a129c64785a7045e00cc02880790f8e22ac3dc8e28990b325c2d3822f190a1f1c45587b91c99355e6ab8e53095a388a6abc4bf094e38ba65fc3970ada15ac9169443197e12fc69bc2ad1b0132fe72982af1af1213642687f4990b325c01891f0890f177c243857c8f7b37ec1e64487997e37c43de8c85057e0aec15a82ad1c4a363424386eb1a6e0dfc69e8d491aae1ef46428d738066) (ReplayFast.packedGroup 6 0x1dd43b685550ea1205ea148816959f0cfc1a08acea17b42e4863840b21791f7e3ef88aa9017202c40d541b8a5a506aa5dc6850f0e079c17d93c7297323449ca50819f660ab484054b782de0d4c19854b58232125aa59d49109cd52c69c18a74a93f04cca4f54af8d460bd472b54ad86b6491a528c347068a2942035c3c700d51b2634486c8a957005401180cca80b003ca0247e78eea1dec3f354a985164d72a53c0391e2938fe3c187810ef60ba40ee94a71c7d2e4e19f8b92a94f1e0c3c08111260d529687c8f3f084a434aa51c79306f1528630c917887a7174c1e94b998cde0a82566c0e1089d2b065608b99067e2b3272bc7931cad47d601991f4a93f01941fc549d8c1e0922a4dc52b0a7a2f9aa4cc5d3079552262bf948895870ce41a283471585525e3c98797181152262c08644a8cb152c29b8c1a9c1f16ac707534983c60d149a4946495830d1419c8ac087f31e0c3ba87810eda5222048c60d07f1023e048808f03b95256007801101d5524e08a83210539524603183cea91f0a2c9b55489a50e087aa43cc0909de2fd2a42c599092d02b62b180ad10d12eb63838baca7571a143c893aaa9030ab4859547f868a17faa3dc5cb0bf151ae00e83cea8cb078c1a2837896e714ec5b952ed85f64bb2a2dc1e30692230c4689402a88b162c2c88644a83715a46a1870f283550de41987e5249504ee17282e3027648620c7c549031d50963c381e5284950d60b0833f249550c695586cea84b0d2c2a1868527574eac2b9541b910222fa9aecd35068605849ae464d8c7e1932a01c7870d061b329f5c13f27d63962a00cff7093a3f829f5c67905d14fa61ce839909bd1d663b6877b026a13ec37a866d09c51b4e33686988d9f1b4c3ac86cea7c70cf438486830e6d4f660f28a44a7a71a243428b4aa757224c44888cb11821b343af926ea74b109c7a9531f89ca4c7c26f4c23981a1a245f74b758d12308a3f3c5210396139a0c7c7370fce063a5b9c34711092dc65b88b7308b62dd25b8c45f08ca2dc29b9c021003603aa267c13f05d104b609684cea6cf017c22753658f1614ec2b953418a860d24442531f8272125a988c1cb05d14c2e28f851902ea49fa168c81905a102c602880b11ca94c1e08a81dca5db0d1444252e382f605cc24b52d7827e0b9a66eccdd0fdd4a3e020930aa4f74f8c3f951af915a22dc8d987f7235e0802934cf7f055e3e4291cc1151c7d48b60f18349118545c68b88f6f084a4502915c881105d484601c921118dd487601c800324234f64100520d8de617f20cad4251d220ab475a4193832606b40ca51fd807a08028f5c523087547a6032821ca35b0c1c2fe5197885e0eca8c2d1ef05d1444602d84e6a20b153c3a64fa782f60cd27aec069243101ee914807a9cc7013c70747558eaa17aa72bc37911a21b42727c6a318ad392603384d907a138fe19082a290031e1c34286cc842320041084e39907221141b34e259936472c46a4885a58a483444240b1a4f601da056c70f2455000e05880030159383e01a8e0e9c3b017ca0f4e0f80ee48a44524e09885a485a206d15122ba10347bd4e0782220a826ffc05f079d37c6a1883a89bdf160c2bf82d326fe006c1524ddf82d6046a6e6c405280536be30692d697b3079c5ec4d9580721fa23d5c5a10f55363601d91be98af1e1c62b4c71805e31c26c0c5a11eb9356e20594369aa707949d24d4f8a924d9a6a4c4ef23092a2e08a8a8a90d30794434411d8a5604726a3c03904011bfe1b686fe8f7316843dc42138b42084a6a1c169260d23962b188e49a830da49084caf8b6632ba69fc5471bbd1fee11487fa9a7701047274d3586864eaa696c355268133860f192ec99ab153c9714cc38aa24c4246ac38f11a922163cc8884997f03849004cb58ad6465a006c00d1a8d32be02083a8936b32bc65a89b50676253a65ac33d069224aa657c99f13a20d0c4964c9b810a46b2645c4b70755321628383fa98f71af49b94c778b9617343c24c738cde1a62636c5d11ecd31662db93e898af13c4a1a4c518d460b3a626c2412871310e5fd8a7d08be2f6a61dc1710a3930d603383cc9867072c0e181a2986318341fe4c2f8ba60f3a615c06303b92fc615d82a91f552f661ba9221118d2d1e5a382af055a3f9a5a3cfa7057e428a59fcb3f216a0afc7d64b3f855e0ab48054ae9852608941108d9c95274a1c8c4821c951707440e78a59a65a0a8a46cc56f01c2077240ec12d0d560bb414584cf103a4daa444c1f70732176c90d48698a5615ca427c88910d1103e207842108164442207d105081e43fa385c5630ace3132363ceb305523b32360c28b0581193631d859c8bc7027428783fa890f1db43ba874c890b1e6c37a447983e623649d6856b26c911de0f8838a8303128425c84b708f237aa08ec163020b07940c840d383c64c7a029c487039207442ef818100a6034c0828ccb0cb6047423b81a30bbe196c71a81850f021dbc2b78aef15d2196422e8af088ef1e043b7856f0bbe51ac70484851c7d041606980532886121c3c0876f0ade177c0828477198a388c32d946b023a381c71484858cb210fc3278c2a88ef121c2ef84c917b10f7e20f8e4c820b121c082849b099215b464d41058a46034ca2181c903a2177c662865b030a04740d18c8481a7014ca2180d3090e4fc4a4687810ede)) (q (ReplayFast.packedGroup 6 0x2fcaad7c5690ace0ef42de85f8ab5b158c5e74f67810e0f8a241cd29007e490473043a7807e12ac1d392530aca159c08484829acf46e44568212877f4b5c6b991db044a32946b38d4d077e3d9aad5c5630ad22f72ad4c5690ac656a21dfc5690ace012402f83bf1c0156a665795a7ab1e11b2ac9c5690ac6564aad2c4171cc1376e1118dda811746cc045823f02ca1ea240bc555102d142e285849709261ad49b84077805e01daad1c7f71ae555e627d9578978f52c49c18bcf08be2f1aad0c68f0d221932acfc36f0d661e12787c09f1e1d56660349598ab3b17cc2f8859ca313462410f559b857e0abc7d255998bb60f3aacbc6b909c956562c485810bf5308e996829e9483308c345868517d9287650e8a1f0d12290250ec68b0d0a2872338c6750ce21e1260acc170d0a3052ac9ccaf2b1e11aaac8c5d10439563e42e883cab1b19ac3348784ab171ba492854b983ce1e4ca5c837ca4eb483c38f86150665366606c92749b2f36646cb81dcab131f8c4178374ab0f1abc356859cab0b1e6c0fa830706b60e2aac1d0e521e212a48675581860a45f28e1c7b323864ff2abfc79b0e9936162d693368047008c1fd4cb3996610646c2557d8d1e121271bc293044a38daabdd089055e43c2abcc6b109c9123e24785209177109445d5577808e4b2aabac3cb29324f4e2eb878496b34f4c5ac4ba7a7862e9aab9d25d03452d665a4868b16b155c60fb8272aadf005400e8080aadb018c1e6556b83ce0deaab4c58323512e9e5df8339174d559e099814ea28f079c4685139a28e129c89c55658afe558eaad844caac319b42485521aa42453aa35c58f28d5557e5eb8a7908c22faaaaec08100b2017c229555b87a2018c8dd512d80be020240bc35f0ea50fd630883f4835b06bc0d68816859f20c44168819104244b4167555983ea0e2aaabc7750ed219628c2c13f18f647147ae9184aaab07d41ad9280aaa752d417455518be617c490d554f82660ba2029c053152155362e785f8aa970cf45505549961e2a9419d8b16aa672a8c592834316192bde29e852515ed542e5a88b570a6e2abaa7ac53d2a154fae6038bb906922b62645c031191536362d58d8c9a9314946a453818d7a4faa96bc5ad1a8d49c635e92d69ebb176c7ae435786ae4e0291ec039247911fe1ca847ea22315549384bf780be44425c8d53329ea30142758bf6960b2c145c8954917812e4617982ff1721552617b8b7aaa8b45f45854b79aa8a0bdc17f8b78aa8f43b4112902caa8b2e241798bbcaa874e7417f88bc9ecb08b411090529e73107c2028f389e9f3d3c7b25541aa82105c20f8f34aa83435420c8f40aa7f1e442b9553da39a0e92865c405219554ee1129034aa7340bc11290f2aa6f027461849e993d253d6a9984f129e954d62e585b70bf154ce5f48bed09de2f92a98c1f904a144c611887fd8ffa20c2588caa716220cec58c4f659eca101c20c91309ecb3d642008f64aa5f41141129126aa5b2ccc5988463164d54ae22e89e48c8b172c322552991ce412c25b849d1ff1549e8908225207d54962e984451bfd548e02e94fe987b14d42a08c3c956f027428a817c956b2adc1028ab49ea312b47a85521a2d212ac805551fa2520894823551da06e0894883551ba29e08948275519a99a054274ece9d045e088c82b55178baa0862a8ad29716612c1659e8b1905ea2c12750d5150456088475055159d86088c8194f4f880a107c20b8f4e9ebf107c2028f5ea4cb48fc9328c9a9dff545482d82231dfd545611782251d41544e0f581e515452ec65d88bd0a82b0234a0a5511894212cc8b34ff3897212c424f8ff2aa1f12e47404e9d9d3a089477d550d84463c92a85c5251559542611582232069399e73382251ce1541e1118f86aa07466495c495d9f6a3f142548fba924f249c4b681eb12b953f62d3917a9d3f540ca7e822d04423a7aa7ed4fd1d81540e1159502aa0b04ec10c5503845e088c8184eed8802105c77655018b4e16b42d9914ca9ff175490c54fd844a3a5277acef5098212ac8754ef5a1ae12b48664edb80aa02349054ea99d523a0474384a91d213aa675484c109563bd2754cee5095a3b6a707c4171c1d0f9e41c91b907cd3a4e75482251d2553eea7d8ed1044a3a5aa7dc223045e410a1f2c85107c953e65f58bd708ba2fa2a7bc5e5180953d62768bf2a9e7169c47454f19d7a088c8165343a68613f2a6bc33b29ad462e8c58bcea9df2c7c557833b162553b659a92b5a56a2caaa75c63b241e2b32a74c45717bd539e59a8b2b09e22cc2a72c22f04464052a71d19902ad01ee452803500f552d633c94b4a9c300f474053378c12021499b80aaa9bf0cec4d854dd97762ebc2318bb8a9b714ac60854d983e653340a754d782c233eaa57c1e3295d53560a78155026a13f2a69cf41080e4382468c79311a20df23c0c7830f0253460898492a317462c60154cf9fe612a47ee48bd977222f45dd52df8b664a3a5d8c45d178d22f622e8bb08ca71e5c32988bd25bd53360e181d30205532e0618434a6f74dec16054c990261b02a63c35f242553163459242902f205c628482986ca1a8c178828b0ece207c41494c398a244b60da831a88231a0c278853b24851026204912d0822109c2119130a983117c5d848d191a21b3aa5fc8d1100129ce1a58a72a97b47bc72c542986be) (q (ReplayFast.packedGroup 6 0x11b61e1848307c6374c236841b083e38cc1dc8cc888db0f0c2418dd307c611b41d383c30b4617ba279c72b0c41120e32784172b2512062b28567085a141c60c43c3874e303c1e18de3184a168c6f183ff09e638f42b38563074a20e4422886527fe12046fe8e2709a630e2236c3b719210f0e4298cd90a9a0f0c71e8c0f07fe0f8c1d385690ace158c1db8c9f01e611b442c884510ca4f342408dfd0906389a429c3e3291515361f1854d291633622a6c3e3076e327c60783ff074e15a42b180f308da21648dc854d1c2e10a472d8e4a8787303c1ff83e3074e15a42b183c30962392c217842919b2385c2a6885310b637e423643c3981e0ffc1f183a70ad2158c730887710f646e442e846d1bf233642158e17078632926fcc0f3076e327a6f4c85d1091369e20e8cd8981f303c6b3c3e30761303e1d385a30aca159c6f18da7083200ec2798d671bd20ea471e8e171c4e20e460788451c964ffc2838dfd09a630626d3cde3074e168c6d380411bd1369e6d38e1708022f24612c4c11a41303e2d184f30aca148c25d83a5181e30942458c109b4f389c66c85a31b4e148c20a84bb09e60e946128c0f0b22122c9074da79c4e392c2838e011a41359e01d8df90a990f0e2b48565011a182c1e14c458b7a311241bcd671a991cbe215930c87c70f8c1d38da7106e167c70d8f670e5e4c3470d45ef845e193c2b4856308d6216c43088af115217bc2f586850af2186a705c5690ac610146a6846b1913216c429485f8c9e15a42b1841b0e5611ac42d88af0c411cbe32785690ac60ffc217842b08d6216442f88612372222c4548d4d1c1608bc39783be906f0e9c1f18da7106e322436184e90b6e158c3858d1318091c2e2b485670ac630b43858e058c6e37b63d086589a271e8435886f49913369c1d383e31ece193c2b18c02906f20dc15f8d12906f3d9c3278e1b0afe15a42b1930d07fe10bc215846b10b221148dc93ff1a9a32246f68e0b27ee20dc2698e04a36b18dcaae4f679c36158c690930d085e392c25f8be89cc3159c2b193d69cb712fc6904e1b9c3632ae15f8caa9ca301148964e1b8b3e38b470d4e43888e5242716c5690ac6193c20f846b10b6218445788a90c3e18842bc86850bcd369e1f183a70b6e369a6dec5650ac615445fd4db7915a46d26d3c2bf1a35340e2568d029ac712246e74cef883656b21f1c3e311c60e9a674c41b1bc5337e20a8e4a984b20e441d884510b64ffc66f8e4b1c4e37f420a84bb1c7a134c24885690ace303c21883eb1849337e2b48563082e193c2354c0f8ace303a279c5670ac612d436183a528a613ca397c6890bdd15362b485651ecd0f8e1d38ce90e5e15341f182bf18d10f8e291883b10b620e48dc859f0ad2158c01a8de907c6105c23680f3057a33ba1f1c5810ad215946d395a901e6336466f83e3011a32961268d628e5f167c3978035114a37a49208da68e5f327c02092408a9b20fc445854d193e325420b84bb077d15362a684bb0982345a2a6c83f1116167c2a68417077e329407982bd199a093c6db454d8b3e00d46f485650ac6369c72595a90a9a03cc3978cd9049e36f2700c4c119f933a667483a699fb15945f34ce99c36105c6748cf7907232ba674c86519d212a424043bf8aca158c1df4ce99c36105c70085832b26191c15e8cf719d233ba67bc2bf1a1933be15f8cab049e33f2674c2bd057e0adc1578cfd19ee33bc0a6837f02320a8c68982870616090425a925719d1386e15f8d209b4f10546d34de9895237a2700c0ed1c0212ec2548e1b082e56a270dc0ed0b3e15a42b180411b4e569c1d44da7883210046d34e0181da167c6528419082a105c20080411b4e37a61d592530901369e2c08cdf9c96336470b8de11c4d12062b285670cba1202652c5690ac611b4ac783a4988b4fdc2698dcf0ac6053427d8d031b0e12b43628c4481f7010c9078447012a143c0ee80fb0199238e15f8d02891319742b2856709120424681484f80ba31b241bc5650ace19742528837109e120241bc5650ac61cac252854c89f302540154093812600aa1dfc72b0a990e9e1d383bf2b4a37a21dfc3a707fe398420f930d19bd0e9e1d38da7056a34a21d3c3a71bd234a42b48565077e329427c8e5b106e216443191b90fa238b466f80f31c02238c7b38e1a91c710a472888e31cc138b67308d4d1c3610ac700c22f164d35362b485650c0e0f8241bc4f9106e396a27cc5690ac63534425884910fa217427c846b0c8e17f26a6c3a71bd216dc2b485670ac638b4323846b10be21f427c92b10bf635342e791fb1c0113e62b385630d7e1bcc27c8e429c5b56bc2fc85cf1c010efe1d38de9077e4f3c72d43bf9c5a2164422885b115e217c43e88630fee0e9c6f480451a52159c2b18e610c9e16840a68e4309ea12cc8d493571ca215fc21783bf19bd4ffe2b4856727fd38b61d38de9008a15a42b3856308d611b432380ed106e396c2db814d0bf254d4aa681412b2e557461648378ac615a4716846a874f34a401f85690ac620dc72183a70b3e0ea441d885b08d6191ca2a8e5b241a0ad46d354559a5220dc72183a70b3e0ad46d3928f045e053465248379a52159c2b184b728aa20da716c64f1cc1120e2698be4874f34a41d38e2d0ad2159c2b18483107220ec422885b08d6191c730864f1cb656bc70095b189a6) (ReplayFast.packedGroup 6 0x13ec358878509c61c7428486690861120e34b80fa88e303ec2da85b90c9e21946ee444b888a074c3bd844b09ca13ec3bd844503a6112c273848d01f619b41ce844901ce038c0e6847119aa218c349802b0b72032421a44718ef611140e9844b09ce03ec336839d089203842b18bcf0c6e158c42f864d1466119c48e4445890612042b184450ad246ea222c4710902120c43b84d301f6158c43d8bcf088a146c2a786969117010c21a487b89f611c243bc563089e15a61f58bce89070ffc24080fb109204d42b4844f08a6120c28388368ad303ec1ff8849090211c426984d710f611142b4887690f721ec8dd48638b0e1664349483790c620da43dc56110c621ec3c2850d106d21ee62d841718c121de7138de309563482431c41519d121262dc83b08cd316e48d480150b39185e2da869288e3120442491bb07d611c41d8885d109246ec1f584710c2e03ec20b88628c2f114c1e291bb07e60fac1cd80fb0ac2158c43b89d30b3a185c33481d509c521de1cd866d13f61672431d1bb07d6114c1d8856118b6374c4318dcf09b6144c3c248638ac2316cac6849b1bae14343c286b10d3111c607d85630b7216d432c885d08e237743278c0288e303ec2dc847110bb378c71e849d095e389c2838e4a909303ec2b18637109221742dc85b510c60fac2838c03179e219c66f8de290cf105c3278ddc90bb03ec424866d0ef64fa431d863f10ba1672431c0fb0b7216d442f886310ca372c6ee864f1c1521964328d4d1c22193cac94865a37233da431c0fb0b72378c71e84b71a41217e07d85b90ad2385c2008de290931dec42f884890bb158c4f046178e161e148dd86b507e616722b4c405082e372a245c58b0b1e0f1443143e3860e0a1a1d3c175005503ee2b4856317ba120407d83e3074e15843ae856310ba0e7426c848b13c22fa4326886309b60f14385859d07e611448dd8b69039a0764070851f0f0a29fc4328c0308ce2f3c6de8cd5180e1a0c60287a317724facab5882d0c2e201c92248658ac2158c46987a1180e1a0c60248638c9a113422983f303a6565c2ce48618c6e51ea42ec5670ac62fcc24080fb109221743bd885f8eea11149dd84e290bb04d407d8849078a0e6424083e30ac6138c3b986b510b246ec1f989e10b3921660e684470a41214e2fd86589093138426f81d30ef6114a011c0230b391f9e31b95510f0903ee2b2856301f62fea3dac44d089e1dec1e1c1d309cd03eead583c301f61ed41ce83e30ac613644f088488f6b159c2b195b1089903ee42995ab07860f8c2b184d90f6a0e6407d91bb0fce073451d87ed8e2a148207dd5ab0786214c28d80fb07c6158c31b8c070a9e0ec45e7947b0fd9214e2b3856317e60e9c1df86830ac613ec602451b8a32146c3ba935e909705ec9814849891619323f6ce11080237723f3c44d2376134c1e281cd0e1614823dac7e708991c2e38c871d0b3913ce31b91ba87871ed41e180fb074e158c3858e4709e6377420a84bb182513ce38580fb07c61fb41e180fb0e16391c3da83a70ac610742798c128e171ed41f183b11092212c2b187b507860e9c609870b0976345a425c3c30f6a375c6778de290931ed442484150836107466c93e71bc521263da83e307620f0c41bcdd7082e392a3f6d17f19a51ed62b4856309020fac5ee470b898212fc6eb45ef8aca2fea2a6c0e108a513ce25f8d1a89b3159c2b18bf289071dec22284e687870f0c240c5650ac62fea236c4d9088e07721e1c3a7078611b428383bf0952389c238c4172b5911b628385690ac60fac61484c1095234321e1c507074e15a42b183c308520fac6e78d0318510f0e1df850707c60e9c1d88d031b9d0efe2b18be881f70e9c2b285630bbe0f0c327848308da13cc1df854d09020ffc202841f1b9632e404a84891b9e11c42f780fb27060fcc5fd40fb89b2316c2b085631c12483c223850f03ba066c07d8c7f045e2cc22f7cdcb0bde382422285670ac630e4625870b0cb21a0c3ce8c4e8bdf15a42b385630bde0fcc61645ef8aca159c2b18c488913134c2838c850b221242238c4830c9e03b42b485630912219c42d8470890315341df84f308da0e9c1e184830bde32e441b8dcb0f6a21644328d6309a612023dac64f0ad2158c23545ef8a9a13cc23683a70786120c32785a30ad2158c235886310b621843e888af115217bc63f923f1aaa214c3d582291a721b161318f5c8bdf168c622814d0bce1b146c3454d877e0f0c1d383e3076e0ee41d883ff0a9a168c716454d8b4617bc63143bf87860f8c2a6867f0a9a0efc1e183a70b460f8c1db85ef19290efe1e183a70b4617bc1f183a7077e12fc1db8c68877f0e9c1e1864f0e560efc44594108a9b0f0c2418dd7074e217c1e144f38786120c32785690ac615342798dd71b8e106c9ff8de908d513ce1e1864f0a9a0e9c1f185690ac619fc235885910b6211445793ff09e637ca33fc3ff0836107c8db8047199915361d383c30906168c1f1867f1b8e38b42a6467f8786193c70583a70906168c1f185690ac60e442e193ff1096212442288470f6a2174451846b0bce107c33f854d1ac519fe2d1854d1b9632e42838de119fa180433f87ec8a9b0ee4655446d874e0f0c32785a30ad2158c23686c30a9a11ac42d8861115e22a42f388538af2187a2a6c3c3074e120c47183ff1acd))))) (q (q (q (ReplayFast.packedGroup 6 0x4f72087c0850f51022e37384fc800306e4548810f1bb200046fa8dbb192e35cc3f987ff0116523470682131c9900060dc82cf1522022c0878dd9291a383472680010fd10f962b6856f074d0f7e2e885f8842310fc59441b98116043cabb8dd8821f022c2d9810f192e084432381b9114a20f43ff8e4d23b609346ae4211811606e40878c970b66022c94782cf044608ac6a28d9b0ba2485472982bd049e36e20dcc56b0ade06e2087c5b30082022c2b5856f021e0b3c10087f510820ea40dcc3ff24461f52087c08b01fa043a094c1291079043e2b785b30082022c2b5810f1c1a51a49118d5d07fe39341d4883d0ffe4efc8ed410f8ade38741f28df48117333c0458c97021e37641fb803907be0b3c0dc847d093217e42da82108933333c01c83df059e043c6ec808b192e0fdc0dc847d0bfa17446a282211b361ba4108447d81da333c3238e4d084a23546ad88431c1a1f44a348c6f1ab906e62b7843b178d04a63ff91da821f022c64b83df059e316421b808b192e333c01c83df059e31641ff80450ade38746fa83910ad60f54a348d5d1c9a02142d6860908fa191c8ed88ad116a46cc3e7823f015602bc076816114f6020462180490e1e1ea428281b9051e04a423d810f110511f6a348d5d1c9a18242d68ccf010a022c64b803907be0b3c62c83ff0b6e15bc70e8df5072215b42b585f9277a16242c585bd0ba203b41fe8d450156008402a87c90932512c3d487eb08fa388a1efc08b192e0f7c6ec8d1927a20afc72943df8116325c66780390b6608043fa884107be0fde3be856f07ee394ca218e230956127432d8e351c3a1b9c9a143f7898234621efc8d51c99022e66783df1ca616c42df8e0d011600e410087f50f9e51a46ae923f1c9906f60799210811751a46ae8085037a16c42ba803918be15b42b0856f059e088c6a292931bea0e4407983f707fe13e40558e4d0f92182499b926724ca022c3f5872d0e521c9c147862f0b8e50b21fbc5d128d235742b5856f07ee393400c92190bdf094c93245bf87aa01b466780f303b607242b78103086e52c21efc3df0aeb15b42b7804f00a2384a1efcccf07be333c2df8e0d28d2357404294431c460e542ba45bf999e0e4c043857589f206e468c44f980721ec43e691e489eb229442187d123c90f96200843f195e20e442291b9188235142e8805d243250541318d5c863310041f28cae8373042408381b8859f2a4411280530423394c15f8d18837b197c32e81b99af2517c71141b5836a3ec42548fa8836b130425590a8835b10ac02380cc8247021409185770aea084411e41238402048c3f78579236608f20b3c5a7045e35cc99487ac82473374100405785e20a2c35187090f0e1a1416784f9035a204446488d711861b0440086cb0e6e1cd401e84b30b42148c0de88251a6a0c6c18c81b7036a06e40ad816502ce182462888291036207c32485bf0bde08bc11281230fae1f6c3ec87ff10f2187c29f84f50bfe1fac3d486670992015a2ffc945139207c41ac81a48bdf00f410087dd0fe906f634287090f0e0a2c17884f911ae1cd439b86a311921b2c2d085df10221b04400803d059e06b44618819059a314411285c5037a049c41486270c9217bc259854302461f7c2f545ef96a62c7c3d28658835b0bc414581ac89f3205441094c289bb0a2c69a811f2992209226cc54303ca490a245c52f0a05120629885ff25f6140a238c88110e111b61b886410f090e9e2e783ca82f305e41d343c3808613e21dfc135036707b40a8418d82e207b40d140fbab5603ec0dc875d0ac60efc3b4848108da16e40c6879d0f4a2ee40d9936310be148c5e78cc3086a2b649f580a319f506ce07d846d07860efc26c85b909021dac1f595ad106e141c930418d878611b407d85b50b7212042b18c03031a0fac5e7886710ba2fa20c6c3c308da0efc2b18c0301f616e424087690cfa1d8c0dc81b30eba4d8c42f85230e8a2f3c5f48471180e330c21a8e3d0e66378c56c80a311be12dc3f2818c88db0f0c1df876b09b24fa424085ef0eda158c24584dd08da27842ce83f323760384431446d877e17bc23680fa89bb0efc26c84810bde1db43b480fb26d20fac3a2844d2376216434984dd038a1b941e1815288db1e843ce8692878712041df80fb0dc60f0c9b487450d2d0f0e2b18bcf01f60efc37184810bde158433f87451fda1a4c42f850709fa1db43b5846d078519fe41b83bf09024d8c07d85b922fe19fc43245ef8ac617bc47183bf0ed21db407d866d10b20fac4708849106d238e1df87690eda03ec336885907d656b2470c5670ac623845f94859889a21648dd48e1877e03ec336876d0ed21dac2b083c310b246ec28783eb24c211b63a2877108da157a1e1c3c308a511b60f6846c888b0934a1c43bf888a0efa28fc70b0b3a0fcc28f48a99196500a43dc6bf0d2d21de17a945a90cb369c725456982f61c84198451b860e55621bdc8e1106a0dea222c44509b1120e2e793f6888b1114240444b8b6a1962222c44b088a120c28d8569089a0fcc1cd86b903b2158407d958d01c203ec2b189e10b3a16d432c8863979e29fc2338c028ad31dcc26d88588a3707640e985610f0a146c1cc83c5088e158c4f0870b10be2f3a28dc4e70a261132241c44503b2158407d844b2b1a074c0e683eb19aa11341cc83c50906) (ReplayFast.packedGroup 6 0x25fa4eec9dd09d6276a4eec4e91bea2772709c9470aaa27f2708c33d13753836233891e9c17286c23489149c13128425b91009c034d1cab54dfd8e0e1e3439b4df983c24d726fac399073a4d126f9c1d10f090b8e35982e290a310fc624885127f9338e0b7832c87b702041ed4c25857a0aec80047a9984a433a363c281137515de89182bf1f9d140618282a088f700cc2d68ce304010f6e1cb83db1dba11ec4b08397045e1b1c8a0447b872e165c01482a121360ab47ed43db87b6010423d87a90a020a9c15782a912c208bc11186c7072e4484876905306fe093c12592c913763dbc8b8907704a615dc1cc839d1cb2277418294b913d51ea602083db08f62584117822b04461b1c87682d320a51b1e2c2858d0bf217ec2cdc27925922322280c5850b1a14041178223215a40842fc8279259114061cc859b214111ee2cb802907320a8423d90a10a02166e8f8839b214a1f1c4218401195d1406111859b204111ee2cb8029054226242c2839b073a0aa4156828b134632947f58fcf1fe214046f48ffa87b7165c014858507360e747788eeb07b6262415086c71d660abc1458ef9134614046f48ef687b737cc75e85b300820f6c75982ad1d110f6e1cc839d1cb227741cd8eeb1de23b9c2cb8029071a0b4c1518e9b061601544d1847b08ea0eac41c88450f520f6c6204df3873a3bc42cb802907320a9c75982a10546396418589dd134611d44ed4de98e961a6a6f1c5ab0c3e47344524de18ee61da437c4ddd86b2146a1f3c08d0c160f9a6ecc397073a412c8a28dd7a00212ac8b14dd38ee61d3a060c3970aaa030421d4dcf8a4a23926e5c54f1b2d371e1cc839b15991fb61cd839d0fd936f627495289b730e641cd8d5a920f09dc4834db391c623824efc2db0439268e1cd839d1346212c4ef4da7845e54326cdc9971cb228923edc39b0fb528fe15690b09473366c51c8795147d366e3c7879114690d760f8835d2501241e13a89069b2f0e6c1ce9396939b119422d8a0a937f26fc2a48543143126fe49e853b128d241e13c8906831f047c345818e920f361c4df89cd08c2241a6c3c64307320e6c07484549af3459425590029acf457c89f84a922dd358e0b8936c9abb15142968a309ab718dc2264d5983da06926aac9911cb228426a6d46323de04548de4d458d660b8c966813a9a7319d42484d21a61a068a68dc30526a134660f6938e9a2f15245724d11867a1042686d3892459340e38a84969a03004c008819902f933f67ea82bf225533de15e88e099df53d4a854ced8f0a144c5454ce99f82434c25590e899bf0d4c8284cdd85ce33662eb86bd27ed334e1029030999f0c049564ccd961e015c59b4aed88ba2ca229cc5270a8214e45764cc98a9e0ff2663c09d07f9330e2eb86b127ed32e69a08a4298bf16cc62f4cab8cda1a6a652d001055e3eaa64fc4691495325e15b82b3224532563cd86fc9923141c2ad4c7f899e04648e24c698cda125a631c77b0eda1bf2630c68f0d22167262fc04119d90c0e3d1830297370d2c5cd4b4f89e213ac5a74c5b8f3e41fa628d0cd093e435a627cfe309623f72625cc4b1ffe12d48064c4b896e13048ba4c49883200ec1d4409383f2017c1cc804301251f563ea8c491eed311620b8c4498931f5420b8f56988b10148974c2d8d62138a614cfdf0972453a055c0870155309620b90ee983300ec60ac5a50b8a37c22bbc03b010a02ac3e487d12366210c11e857707510f4e31b83d2801300241d94c0f826a1ac427d84e28fcf1e6c3f344cf8d7a133a5bbc50729692dd60fa956696a70d04145937727464daa58fc6d709f92ae6308850d07f52a2e338849694f7162c2c185f4939316e434d495d8cda2516283849691c70abc15e82bf1f45238647082ad05764262470cfd705523ec2464c6b32b01230e27686d0878f18dc1e384528a371e8c28d4883a97a4152440c5810b221a6a433c8811b66230c71d88c91ab20214441803910ce1fd43e7841f015d219e71d829303aa07640e381cf06de0dac43392d71c82088471b940d1b2d2326440824b1b65220e4408db31106230e1278cc69107220c71881851a21220e0bf836b06da22046d983610e96219c72048818576344243ccac3159e2ae2438c0a31931219e15f8d1090cb15b49984863a65a0a9242fc2692431217630391f2906f1e340b1853719f50fc61f8930a90530fac2a7863726c1209638b9246902318b4102881104b9206e2bf858b0d3520563d181f106b20e2a02bc34100ad204640582cc86070c0c35986fc9003142424847e99dea25723ebc7d71ef6105c7ad47df982a1a2c5ba47dda96a3962160c81305811f6e1cb8f4e8fb3107420d8f588faf106420f91508fab106420f914c8f9b1deca9182e68ac3105c2b047ad822e521499f4763ab36427c1568fe28b5f16ac2d285af22f51d7672e80028e6b433c87284ab1f791cce20f84171ea51cb67af8f71080e4562360c58f0b0e17da33fc1f92ae1199e63d8f5d24e10b0617d83470d0a0b0232dc36f026e4c1c172c6b305c919262db92588c834cfc0d0462f814609422ffcb77055a34022dfc5ad19c64b5a2bac5c50bd5158620c84151ee913e637392ba893312647ff91430956458224cd401096e128489d447d82660dbc35e878505d20cac54543f78c12188a167cae1182e150c60941b9a66a)) (q (ReplayFast.packedGroup 6 0x34c05680250b2e16143498db913d60e5c2008405058a1a0c8a840d3804a36e41ff802907360e740698365109615643da80bf0fb50d964d8845713510bd62558fee858b28c41eb8a0e81831c5c1aa929c804b279c3ed802901820e641cd8025159a11644ec402587fe009400b80cd049a4cf44d884691205030605689eb0b2e16141cb839b0d260304341861922ba10048a840c181820ffc014839907360e744db884b0aba1f6c0cf8459141e11343ba824d2719030605689eb0b2e16140698693058a03044f742c587fe18ac2a287ed12a1034e1cb839b0812034c086c24f0ea5034e2c285970d31030634194a0815b03046dc8a05050602b2060ca1b07320e6c22c80d2815b116c48a402980520b1406086c70b2e16140568693143a286429f893d072e043417a9151072e0e6c30c83a11436067c708910a85eb0e6c20082f50c324a9c50d819f1c22445a17ac39b22b904361cb839b09a100a606086c70b2e16140568693061627ac014801f004a164c1c683970b1a0e641cd839d0d06151423a82a505ea241c124821f0746043217ac365140e1e1c4ee836527c6265c46e82f511510e8e06083ff015a157c36389eb0d06165c2c2869308850e8620692a72266104c7ad410da2b6459c8a59155216241ec82c8665021a0e841d185c90c163b6a221c7db072e0e74221447588ea0e641ce8e5901821b1c2a289eb0d060ffc3c380ad13ba00a428c848b13760d949f18a2511ba232c9ca82ff12d911d606086c70a8a27ac34185970b0a02b43498397073611d4268d15b2296102c8bc4475873a1b1c4f5868301820ffc2cb8585015a1a4c1cb855d0fb6110e0cf83412531030606082c513d61b1c4a3893d06ca26ec140827f129611a447d40c193c6110c6b186c713d611d450a85290182015c4c8447593d61b1c2cb8585015a1a4c1cb839d0d0614ec951444387360e7405684430aae3e744f586c713ea27f41b289bb005211d4245c1330602471a23ac44313d61b1c02b898c88870e5c1cd80cb08690d9638481eb1a2103064f586c70f0e1c241b289dd07320e7472c85650886030450c8a15142205a423a8a0509162284318897b120e0cf494b448b912a21d4415857325ca06bc21f84d088eb371c6dc8e0a88870e641ce8e590aca27ac36387870e12165c2c280ad0d260d941cd868310d228945038a2b091611d4415915722a622842218d87141636e451a486987320e7472c88690d8e1c244f58341082207a40f58e37122d21a62b286c713d60d046a486a10d061e1c38484110e6e07a40f588d71236241c9e28dc712fa18c450447ed8a46358c6ae46c7815a27ba162c0ad13de05fc4df89db0b2e161405686930e1227ac3c383430d061cdc46b88211a6a2374465817f06160e5c1ce929906c20dcc48386c7072e0e743f4828925924ab47c382c505fa2552363c373120e27746ec8397073a0bac0a686cd272a3aa496486a32a0e259a315c62b0a96151c50f462b940615244fa40ad93d627740568d970a4618ac36387ed050609fc4dd81e306760bfc94b8a07146a179472b47ed8c5602b46cb8523073a32d418589dd04fe249a363c0ad0fda07341ce8cb51b96251c49a83990736115c22789388c5702b41ce8cb51b9618ac4a3893508ca23ea315c0ad1b96365c29189eb13ba1b1c43489fd0f220794315895890d302b43f681cd07320e6c22787b5939a247c22b89108d8f02b46e58a1913ea119448a40c193d60e641ce80c081a728145668467122902b605680d3050628ac48d8db908be2822069c7b5015a034c363890f13ba4b14447887f1262350c6dc88689263243c4f589dd07320e744fa8d4913ee39644c0898c921f149429389f490d327ac4ee8a051a92263a3dac0d3015a27f43da89eb0f2636e45058e4b0c6209e44bf47b593fa26ec5108e3481a702b44f580d307fe05a41858397073610c421a85231c26155405186c70f26386c67d40d393d627741cb839b0f6a243c49e88690a5622443f184350146034c363490f872e0e6c48747b5872e0e6c3da890f8aaa10c23dac9310a4a07944ee89eb10d218ae44887e3286902b64f3890f015a28ac22e8a091b8e11a448d40ad815a278a096c475025902b64f589dd08d21ed46e380ad0c5618b450289791a921494483898f931e260617a9386815b28e423487b508ba02b2060c6a10d463552056cdc706ca27ac4ee8a051a92263c35180ad018224e23dac9eb07320e6c1ce89151a92245c22e87b51221243e4c089f113fa27fc234890e93e327ac1cc839b073a28344f88e0d143628d45168d490f6a289a706c4631c19283622c8a0c9303371c4f88e4d04ee394c31586311301394e51c8e4b08ae28aa726c9fd08ba27fa725c45706ca27ac503941b1431283622b8a3493e3282c506846313e114661cd839d0a423fb428c4e47872e0e6ca654e4189823fa271ec90b08be11a44ec8db913cd21a63c888689c773e4c1578f9e9b370bfc9a04a219b722732503c399073a1a843518d9a8acb159c2b28a20931f0e641ce898f1cb2281a71bc27f1375259e1cc839d12ce39644aa4e118502384271ac285123d38ce25091369c63126c7ec4e2d87320e6c22e8acd13b1389e127851a9c470d2441b4e1ba9be251a628cc51096a12748754e1783da06846fac1cb02a527764ee89e29b0f18ac3168a0b1b0e) (q (ReplayFast.packedGroup 6 0x27ca413c68b12251ede00e81f7002a410411180811d9d1c160af892a84bf07e438489af125609440afc0cb017e2694232890082bb0f5c332850302fe26d44f68827036e05840af815d133e255c47a89af19c2150c416882f100e230446f87610e0a098412f8207047e200c0fe87b691bf1e340fd88e30e6d209e33283d702fe26d44f681f71206209c41988df19c2267c4e387091a6a1e2c0f285430e6e0ac4a548685130a23244e749038fca19941eb817f136a27b40fc89031212271a481c7e503f2240c4d789098c5e354a481c7010a86152450b48878a06094c0fc91a504a10d962c381f70b1e07e41b2825101fa17e4a7d47018f1a05840fc85058c5e33ea1ebc66503f607e41eb832f065a240c380815b02de24244e88973133a28bc4a782f31216221c48a8504910f221c41a925b1475242e281890912e6240c4ce82050cca274417981fb03f20cb40b7894f02b60c2c12880a3068a242a48ac52b1475242e0f181f703f20dd48099045106608542d687e5236636dc0c8490983f607e4196816f0cca242448583471259244601d93dc92170d2c484c6650a0624244888205121524260fd81f9065a05bc48183d7130a264c4848928922307dc0fd890fa0360ab47c1490b83f607e4196816f07ae256c4b48925121318bc41b49078516406a481c1fb03ee07e4197832d0ee64c4247dc8e11251239e47e846912dd199614085990b0e146c360869511ce25cc4b886850cc9239e2c385990d2a07ec0fb8cf711c6547a470c1fb03ee333a46ec1f703f2088c80948a988ce258a450d4ab04a1223e4b5850303f607dc1028ccf132921fe0fa928090eb0bcc956899490d33d94aa3485783f607dc95642c9826a55e2163c315058e0b2490347ed89e24d923f3c79d0cb11f6e4a1833b135d1ed64828901067623e23abd033044a43e239ec75714521cf44a147578eae2504292893a8eaf14ac29e8a128e7b14c450b450392ea09dc4ba850304f2275c484846113c91cee0fb871d9b4e399a33fcf21044639a2281c0e90c8619fa238c4710a051b1e1128f488d270ab40c5468383f607e41aa92b68cf7032ca98466583f62382315d04704463b521ebc17b07ad166e1f593608b2f161c2cc869a8b271cf43ab873a8b1b005caa89254852f0a5c19a45858dae1b8c3c24537980e2b6429b8bfa8acb4bac2aeccd922f9147e25e84ab21cd146631c87cc873717142d382250bd904263bd876d0de9033601f8109249e0eaa013c017060a0bac07380e303b2074c0e6856f0f4218dc01380cd0b16160c2cc86ad0ce25634996867b24361c2c607811b0e3600ac1c685570736196421486f309a30e84245cbe717422fbc5f28b5317050e8682588e71b7a375a1c6c1c5039a03140d140cd819a0e341d04477808a020223ac78d262a0dda22dc24f03490e8631b87a10cb2005c31b80e101ce07642b792370be20f4422686112b3a24244f0846513a50e3600b80cd0c6e1e8407081d3038a196437985f107360fb422d40cd81c2071427d80cd2ade4ee2066c01703a655e41e28c0f0f4215bc0ec86370d621e1427d80e1038a19642f993b90e1655740098496804f18dc3d080e103b207142b7838d0d62303c27d8671074203340138477019255749dc4027804e125a066c38d0ade18dc3d081d9181e19c427d86b101c2038c0e280cd08ea274c23bc0170f4215bc0ec86370f0a0c1c32c83db2b3a1f9c1b0861304a10e8600b81d3071a55e41e2856f0c6e1e840ec8c0f0ce21ac43c284fb039a0e84284871d0a3e56742258d1288eb071407180e1071a13ec066863703a655e423a84471e9d03360668043277111d63d0865909f631649dc4459868e2b9a22bc24b06690f6e00b871b0e3e56721c6c0170c6e1e8407081d903a607142b7838d0cb21b7437984590fcd0e3631b87a10cb2005c1ed838d0c6e0c1c07081d903a607142b786f3246e17c41cd83ed08ae1c6c22dd59d08b355bc0a8445787da1c8c2cc86750cee005c1b080e92842039c07181d3039a0944064811b0055110e25a849f226d103625884af093644f21f0c5310a9214f462943db871a18dc07380e303b215bc70292370be20f44226861107f50e3600b83a1071a1c7438c959d1c090e361c686370f4207642b787850d5e0e6a1d1c1e503c6078453843a1871a0e8c1d043d783f607e439083348747005407081d3038a13ecabc912d27710e862c7839a873b078c0f08904873718dc07383d108990e3631b87a103b215bc1c692370cb10e361f983eb0c6e1e8418380e10e321c543908361071a19621ccc9bd08ca24121cbca0108ca248a1c6c0172b3a0d96a559530869f074c0a942f5868e0d145794285968a2aa458e93411695005e4f180171c5a38f213ed5071d51005e4f382f512c2005c14283991312242c65f827d13b225dc06c8631040a0984403882d07d2278a142c9bb050a242a17ac0ed1c7a278a00bc9e70b36005a096c6ab02590b1642b83e081a714f4a1a40ad8d660b9a014c78b0ae500961a78476803f1a2417d94b8802f00944ea8e4713ba007c00b802909fa0f6a014c02913c6242c23489e680530e641ce813509ce1dec3b585850b1a214a012c029004a13fc4d14025815a165c2c280d30d2627ac1cd839d004a0b141b282f522ad0d961cd839d09523902162c397073644cc34189ee804b) (ReplayFast.packedGroup 6 0x2662068c191062a194c0fd81f902ba4adc0c5892b023a03444cf827f0502209a068c1fb03f2057495b850301a208144ab40d183f607e40ae92b70a0609544d992db08c6082c41989a5036e033c06a80d10fca041a12ac1fb03f2057495b850305062404067820a823b07ec0fc815d256e24ac0c886530a0607dc3ad862d0c62095c4d989a705020a0c4cf825106ca028ca55883307fe1f94466811d20760fac4d6418b83f607dc0c5890684174b6c91082608317194c281823703220c542b1815d0e4a0da40fd82570416095412c839d0f324b6c41682c70316058418b83ff11e2227484b86a70b5a477a163d2db105a2084281820b040a0c6c386879903f6057439281f904a2425c05185ad124a23cca6b854123bd0966281820504fe0a0447342558a06081412a82570ac60da418982c70f320964140895a862b07ac0f481e5125a09fc47c42598f321e443ca89cb0a3628f20c8c105132a140c0fd81f902ba4adc4d781f712d604961028906820b07e44708105138e250c0c8891d050628cc3cb862f024a27ec0fd81f902ba4adc4d794d70a8e285a0c8c10511c2271c4a1812503f203b4450412583f607dc2678a230ace078c0fc815d256e26bc0b0850304a2028c061891d019e0494419956b06ea1e4c17582e3146d04960ae850306d207ec0fb87e5037e06440928760820b07ec0fc815d256e04140ad818b04a2030c12c892b11f205a422f894119aa24da12cc15b03f607e40ae92b702c2058c48089ad08be33544d3418b83f607e40ae92b7031626940b08932831711940c5816111f20a0c447418b83f607e40ae92b70f7504164708503020a033c0c5890505061c020d8c8870d25062e2818105019e23840c588f9050619920c5c5030ca6041496d88330fca20b43cc825501a2035406781b10ac607e4083818b0a8214120c5c1f70ca6140c12a81fb203609640fc815d256e0da44d28315113a1a7caa7410783ee07ec80d815d0e4a07e41ff8251208a028c06186090b5a062c4778623020e00f439ec7ff0f61041647081fb03f2057495b81051256267c3cc87e1134a0944051888719f61e7439e47e183f607e40ae92b708ca1eee480828308c626ca082c56311c207ec0fb84cf02ba140c1b4825303f220dc43a82870f3a094405194ab0e7a04143f081e503221eec3f18125105e0ba496d93390d66270c2a789cf138a35244e047e183f607dc267892d127e4a5c27788c9129904163f0882d020a215239ec15d0a461d4438a873c911f118c4a448758506161c0fb858f03f2094407e94fb119217da42ad2db125920de4ad87992a2624942b1815d0a060da40fd81f703f24b6c4198251037e028c09294d70ec30ba429193388ca7194c14086530ec225ac4b7827f08d223f23b0c65303f607e40ae92b70ec226bc4a1833f03ee07e444790128ec3194c0fd81f902ba4adc13f8761104f26cc23489008ec3140c0fd81f703f2146c47086c10ec20814145900e8ec307e44cd8739133217948394739867e24a2329c65313711c0644389cb0d27118c4de465387ae194c19d892e8ccb221c46f465387ae140c12981f703f2404c349894312d605840f188dd044208947538375106620b43f288210cca0c74143888714661d8407e89fb0ca6107c794469383f207dc809850304a6161c2c781eb25b620cc3f28665050e221c3498225281241ca349c96f08c6258a332c1f903f6418c14182510146199449281610d2519960fc801d002a23740408ea687af07ec0fc815d256e26821cec503040a256a1b2d2db2ad624720aec36502ba1994141888682bb0d9433d892f13da19944dc8665073a0f5c28183650cf61ce40fc8251014626d41ff815d19c220dc41987d30e02240406780f511ba182c04693f5234608fa380cce1105a208441987d30fca20dc332839d0726140c38081611a6a4c6c2a1818b011a4fd448e810710aa033c07a807100de1ec239cc665136a256c4b98957124a1c042a1896a8e0b07dc2028401208a1ce4884822518b2449a1b2c3d70e0a19944de8365120a1ede23289c686cb19944ad81f905060d92382c15d07ae1994281825303f21c141438251017e26d43db897312ae258c49284030e011ede332850304a60a1c0fc836584a202fc4da83648e7323d476947058e0a2804141892308ca28ea382c3d702ba0a0c43a81f90f1a094405194ab02fe1c1419e87b7106620bc3e988c1104e27ec48184050e71209e384833d0f1a242441387368e0b1c144d7487591fa258c232896a872f43fc20b911484bf161c2c785f882bf20ac97c415d87ae057412f815f14760cf44d7415f84be19944da81f910ea0a0c33d8251072e0cf40af48758cca140c12982870cca26d40fc8399817e094212fc665137105760ae866504be24b44e3866503f2094406580bf0731097e0ae825f129e28eca9880cb017e0e5a12fc15d0f1a1edc419882f0fa6230412f88752a62028c47180cb017e240c484c53f0a7627ca481c503123a27ec06781e701ea106c47ac1f726a5238e4a1853b127521d6492896b0a7e19ec4b147b783f607dc1bb92db05d621d44b5425f8f1a05741eb825f0e6e27840fc825103d64b6c41987d3104e1edc14180c311bf252423189328f6f2494051850303ee23e4a5580cf01ea1edc21682232075209e0fc8251019602fc41384650d16)))) (q (q (ReplayFast.packedGroup 6 0xbac1bf801d0586096418486d90dd21b9400681bb0b2e0a4c01183370a0607ec0fb81f90d061d043a587851f163e3c7bf8f051efa189c2138237007231bc1458bd9133d06ee0dd82610b2e1a0c08f89aa84c3165c011868306be24aa0ddc1f70dd2003437286d900460bac14983370a0607ec0fc81bb04c2165c392835f0e8224ec3c2828b0242189c78f9025083e403c5ec8d8484c3008c496835f0b2d06ee1858293004605fc1b087410f0a189c0dd811f138106ee01183370a06078c1ba8831105a2064403826103760a2c1654259846a0b1c11a8258803b007400a8305130d0b1e0fd81f7057e0ab4813425983f607dc934401d804600541bf8309003a096214bd23f266a187a12cc023002a0dfc2818253050e07dc0fd813305d21dac3bd86590b0e163c2fd41e5855a3df200ec1f703f6133c011824f046a03b414186c1003a079439d8eff0b5a00e4304859903f6161c0fb841f266e31bc39287d10d2a22dc6c09023055e417200ec015046a07ec0fb814d13d23e241569020802b08d40fd81f7002a0a5c177801c802b005411a81fb03ee0a0c3608259045a0a9c811429790ae005411a80230b3207ec2c381f713360a5c140835b13321b0434a85e520460abc17e90fa852f140c47f80151336008c11a833704a616640fd858703ee261414382ff03ce0dd43c9901917b220c43b2862711960abc81a86cb0d2a177c3f3401583f607dc1718015130d09660fb81fb003b40641568f80802b008c127823503f607dc0fc801505de40648088f21206600e400e82378f9246cc12c401d883e31ba00ac2ef01da007400a8081046d096614593da846f008c11a81f7049e3c840798e94846b08dc11a825900460dfc2818253050e07dc0fd85870b1e04cc46482e90ed61dec4294259846e07dc0fd813305d21dec14184cf003a163c1e8854d13ae54ac4f042578d1614ec39b4255844a3f0211bc503040a261a11ac503040a215c4c341fd849e008a0f8c5ab11d907960fb81f9037f5394749406f80de10d20dbd011044a41b20d8cf21044a3cfa0d7c1cf1be5034e0f280d2835b12c422141918b5621420c5c173052d05d633a880082d3039c1e3415f86022dd20aec095035904ae0ba848e824f1ab4abe41258b4e48f208ed4eb0a99042e2d691ae820f151c61e410589725442068c339159d01c60f1947e80df10ec2a883fc8047005c0ae80d1020a049c3ce81070b32161c2ca858f03f20944909802300de27ec4b5807107721c141cb4071802e01bc082815d01a225ac09389fb0b32163c2c385950f3a484c01181070e0a0472037c12702ba04143ce80d124260a0414183d7020e0494387806f0a4e119448288fd25b620cc382815e80df0f5c083812702ba04143ce80d124260a0c14081f904a2028c092870f02d2158c32387250a060da448689bd11ee258c06781e925b620cc41687d3037e208407a9205063a01c403788f5021608d439e8620824b246423289f8823b041c88a8587002a46dc2074105823a04ac1eb81070a0607ec0fb896f020a04944cc410591c20412095c10511c2049c095898b08c62652095c12b07ae041c28181fb03ee0a2c80d820508d225aa095c3d7020a041c28181fb03ee23f4470812511fd041e08e810681c303848dd411d83f20e640684107823a041c068812b0cf61edc4de412b86720f5a093c67b01a1047608383d706722412083c281020a041c28181fb03f2057495b8901136603440f8879f04a6444423389a4820f0414083896f023a23844cc411d8a0607ec0fb828b040a0aec7bf4107820a0574068835d0a0607ec0fb858f023a23f447088ff0516081415e9027242a041c811411d8a060344129815d020a07c43cf92132222047447084671315047600b8503019e16642c785870b2a008c0ae80d106ba0bac145811d0316049c4b1846312d5049e145850306d207ec0fb81f9040a3504698900f203e20244068237046a0c3c0ff81fd072620640df82cd0256049c35486a72415062e28180cf02ba03441ae82eb035e062c1028d4110160b2a0c5c51b12e10476351818b01f604720c5c5030e1e0c444088968823b1a8c3c785030c5a0da43b3881f101e23ac45441058a06094c14340d585523dfa068c1fb03f2057495b80d1023a041413f80d103f607e40ae92b701aa11a4480833f11f1035606a80d103f607e40ae92b713660cfc4a441078bca146c490410581aa04144e581b1138d04160fc825103f607e40ae92b701a21f6c06a8105067626cc08384690f69041e0fd81f902ba4adc0618463134904160fd81f902ba4adc06887db01aa04144a440d581aa034432981fb03f2057495b850305020a0c3da81070fb6062c4958925061a081417983e9106220b440c8807059a1d94463418b86762682083c1f902ba0a0406881fb256e064206ac0d103f607e40ae92b701aa062c0838281032324b419f899e831703440fd81f902ba4adc08ec9af067e250a083c0d501a207ec0fc815d256e041c08e833f1365047606a81b101a207ec0fc815d256e238439c8982820f23ec496410588c611a449980c30f6903560fc815d01a207ec95b80d5067224aa06ac34501a307ec0fc815d256e04140c880d1130624a406a89850f32041c3ce82510146535c291852b0ea21c544c941079332118c443898a81ab09fc14088ff08d2) (ReplayFast.packedGroup 6 0x10bc9f340a788be2c6a025c58b0d310036161886e800300342078001057e029c2be400d801a0eec00087b50096103c3be8d2b007a029c54885a726861afc0a68181045e49f2053c56d0de613f2006c7b5009615b42b781c925260f946dd800d0afa060415f81d7014e4a6c02941d78ada15bca09857f0f790726025839b1a0d06060258ca7057e31aa053c04b1bd60afc682408b84460802000c1d7039200040a840538066076c9cf400180a6345405380530096103c2b7875b084e34ac2be83950cba127c2d88e1d0f6e341c67280550b92000468280411c724e7a000c56f0afa3874683808b000231642148d231a12181c21f8504814f014c68a804b0ade109c2be84c91c3a341a029c7b5009615bc3b080a700a638740c084c907370afc701418180961ed43b084a128ad014e053804b0ede1df437a80530c61029e02582bf1c89014e3b7804b0efa1bd439e839b081e014c613800c80a70894548404b80a6012c1cd808b00021d2c2078d6b0fa616e434d866f18aa35da029c7e10ad61f4c045800128860e6c2078d6b0e162a44029804b044a169c0c080a718ca332c64581dba45201e2053c2250b4e17b40ed8ca1093251346bd80cd014e4ed22f6c42525bd06066408cbb1bca4b5c8e8807880971f840298a91044a15ac1cd840f011600046b594430302012c65d8dd11baa17b42bf8c3f1bca372496b884d093517b60c087d3009635bc337839b011637a4000404b8736103c04580011ad61f845488053044a169c025874b28861f4c92885b91b761afc34d85ed0cde228c6ba8d770eee211424d41818fc2014c54882250e160e6c0458001081e35aca2181811c4212ac62f4181873e1f840298a91044a1c2c0c08c5e8ad7022c000856b07361d2c0cf855a8e170e6c04580010e96103c3e9857d0e1633c21cdc80107360aec2be439b8fb620040298a91044a169c207880b029a1ed42b68db119fe36d46df803d094220346d583ab10761ebc95a839a901b022c00093f11b7632dc6ca8dac9017200462a857d0fb6103c15d94731b692016ad188aa90031f6c3f0c7bb081d1f6e3ed8dc3057634aa3edc2bd057e33fa3dbc05d285d01e6019804f044601e23dac4732886109a207c7b7081e36a415f8cf8881f1edc3e98d69011600040eb877d0ad615bc337840f1522014c10182e7054200843da874b044a51742c085b907fa36246d18d9108164b7a207c1d70392103c0a947d385520ab414487b70116000467f8cf90afa562c3ad47bb8dd2342c9a646318ada18c495a8b4f16a91ede175808b00021ed43db874b056a0a9c2be8cf10b6a51723dbc2b5056e34aa3dac7b519f20acc67f47b5856a0aec6c1445788ae0d823bbcc5d1a0d126e26491fa884f15ac2b6875b287e1d8468743e189de2fe20edc56d0ad635fca1f8e2883a30a1c06bc24b04e5022e04583e101ae148c3bb876f257a1d42045c1d70392076c0a88427279e2a440298225011607442b5849a8c6315b495a8b4883b7076c213449b95522d142958b4283b74f44a3a408b884e15b40ed84a7093618c40458d148c63076c253857c83b7109ca2181db1ba212f468741db884e510c68784270b720744a2193d1191e076ca458cc483b7076c0e4856b014606140798103149a149452544278ede1ddc291874d07c307441f0842728e10f862b583e10c6214942978afa8c6315ac1f08af90a762bd2213c1d10ad6109ca1d8aee884f15aca20440f8dce4aca0e8c0d70a4607240e880cb0345082e0f584ef0d42103a06cc0d90c62082a06bc777084e1dbc291875101ad109e213835f01af035c2b587ad8f5a306c610852f18251eb63d6853b0a4a30723d8c76515ce14a457147ad982e14a460847658a56150c60e4761857e38ba3adc73d1a560abc678473d857e34da213c0d70ad61cf4201c4030a7a536a201cae30a4a2b8206bc0d70836100c70c40d78ad615bc91180d70eb637942138cba8eb710842118cda8e7b15ac39e8aef15ca14b457a473d8ad634fc0838c128e7713c44ac473985460ba239bc68b0a921cda387c0cb03511c3615f934a8acf3d7463d43e788160f9c65741398ace04e4270470b8b6a1ba42614705a39e212a380cf43055e3caa360c2bf1f411ad638a91048d531ac437c46a79ff6461c7ee4693802a2592341c01512bd19ee00a89628cd34fd48dc91a68ccb08d40a846238aa205c431146538b6a1a6a326c067185519061ce81a28c5f1da43ba83db0cb1188e0f788048b3b0fec30887508b3307b494881a08b2f039c01544118ad6153c8e092a10f0902ee0f48410816702cc05d82348377031405b81ba8b2b3d7422895988acf137c63d86b50541158e13c94208a0b35c41e0447d83a211f2247c7150e9d11e63bd876d0ded11c61af81a8806300c403c44438ba64f4a096c4710259103e17d94bf278d005e00b8c6087d3005c3d643d7802e19a21e1c01707850f1e00b870a82f3005c0bc43b9802e19021cec017267d0e6600b9550872f005cac34393802e56821b4c0172b390d9600b94e2863b005ca814317802e193218ac01708f10c4e00b93ac8623005c9d7430f802e4ec2171c01724d50b2e00b9300858f005c9574261802e48ea0d5c0170355096600b921a846f005c8cd4235802e46620ddc017233900ae00b802a803b005c2ce4015804607dc11a824f002a)) (q (ReplayFast.packedGroup 6 0x88474c4a178b5654f430f4a15916a21046574a138526088c63a4a11a45e3ae2059c14f01665332507c22b04423a6a506c6bd09f9282e10182190c630a4c3184a098bfe106464c4a078d0a1c1c23a4a058886262a501c65923ee30c2500c7a10caa1b7447345678ace133a2a1cb371662150c55249ffa052089486249fd9152247a4fdd3a1155127e65e78baf17aa4d0456849f7892a0e824fac32b022a0a9244ec179113927ce2a18ad493e33afc11790f293df4ba44c349ed8b4a35f42f349eb8dee053424245398806306c609853115c9100e29c840293d31e4ca6b49bf964e26fc5b149dd979627745e949e78d7217724f2d02b044a434a4f1c22120b9278620a84191e79277e31c952293bb13bc5e749db872e239a4ecc36d03b926363b0898c919b008c00b874e8a6f14dc466949b15bd275e3b887830cb11d5611485c50eaa1fea4eac5a71241274e3b593f293a310ac90b49cf880a3d8a4e5c0410b8a272a4e6d3d10ded272e11289268163169c01980b0924308a449046c78d8e3c8a4e3c57f25a102c611780b08a1f0ff4287843a938b02740bc83fc938716cc1118e629383013c1118e0e937f08145bf49bd9bf6507a4ddc23502a526e65938baf05e623245bf49b780a2013c81c49b587fe4fb24d9cb1916762ce49048afe88df10fc9fe8c8908dd26c679c94d2935f2c5c1768b02935b2cb459584eb166126ae2ac848f0abd26a6acc83cb186a4e9a4d3c4cf2b3231ea4d2c219042e15fca0b49a3980a2e14a578ad884172f2c5ea8baf17a6082c5e749a18d6e4bf24cfc2d902a1267635b82e893372e3c5c6845f14cd1ed694895670f6926660e381d5029d1c7e19a871b0e3d265e4ac90068f6b17443da49758ef61db437c456d86da15ac2b68974932b0e5c37a4325864a144468049938e423e9a4c8c67124fd0fbe1f791ba931f2efc3428bbc931b188c391498b80020f424c4c851042d261e0f781a2930b1dcc19182e8930731f415048778d4621da4b3c74312cd260600083cc929b25347e1497f8f361e12053c0a714a525f6318821c92f70b6c2b54139a39e04e24bcc4bd104125de41084c125451236246855692eb1c6c00e486590ca1ae400e475f89823dca05dc1e901761d7c62b497395aa2e445f68be9195a2f9a4b8c01708f11c7e38f801c92df141ca33496d895613047b5496b822649fa4b4cf0d1e3a12a478949678e9215aa4b2c55f192210d24b1c963097a12fc86b4963a1a2130487b496189763efa4afc4c1097e44fa4acc4b7097212cc8a5495788860f3a35bc6bb0d6e00724aac7410ad525463cd82530a061b642368016929f18442b5494d855a423a4a5cc4b22851e3e3c787911805252636c86e50ad5251e36f86f10ad5250e33b8722928307b40d0493fa30e447c25e8fce927b2fa4a4d8ad4927717644ef49398f361d3a1cec79b0ea108de10e839d046e0772495c1cd125524de3b987690ded24d60cd819703b924ce2da866f252924c60f6886a925f432415f8fb2925b170c493429b85360072495c1c5034924a61cb8260924f16946f84925828e05040474923828e05040ee4921809e17148d8491f828605240ee491d873a077207fc0ff01ee077248dc05926cd24662dc8caa922f49b463745f5a8c60a7c09b85f4922b1e6c12c874c922708d48eb45f5815a0b9c2e685f4921b06142d6921c921716b42d8900c815700e405549098c0e16fa483cc6f021e1f22482c321064e0942481c761054124068be88c90b9a17ea47fc51711f523f632a947a91f718441fe48f98dd221ba47bca6b173e117c5d148f5840a1e34179913106f923ce52a845f165123c6532845f1701218e179820510c523be22f8b6491db530453648eb8bf656543bb836d0491239e1b683db0ad5238e21f91c291c303e40ee48df8ad61d341b6836091bb329415f82ad215d234e15682b5211123362a1852915ad22a60bb81730055228635682a0913b02741fd43e982e20fa2447c1c52611221e1b7813303b921d60f980df03b9218e11887fd24b5215e2a6955c90ab2ccc52a8b310a9a2bb2429d29508690c7e18f91ee874b16cc1d2485180ca01840ee484d823219e49f744f5806a106427a48378dd615fc34c439586e20dbc1ca8292904f1ac427d86f8904320844138ff909763f62413c4a3094a3f8a410d4cf200d193604d81dc89b31c241a184d8827f1af409f918518fe00ac187817703b90006000864c88870004221458d800216322c2c0010b09207e0008c2290230004676480f80022a2a406c0011a31202e00091aa87b300041ec48018002218a236c00108d9196e000865a8fc30004a6847db80022962047c001011d19c600086708fa70004ac647bd800255d23dac00123111ec600092788f0b0004acf477d80022a4a3bbc00118ed1dbe00092548dff000437f476180024cb23adc001271d044e00081128e7b0004997470b8002489a138c00104e1197600088d28c630004943457d800248da130c00104c115be00091c08adb0004901456b80021e120eec00103b9069e0b88553034d01c60f183452b1201c217fc2ff09e24e1a282c3970df1127e000864d079d11769c987b0884f193c8ed440f96622ca422e845f16660a0c52a43e585062f1a1cdc58b0b0617e21cacb85040a2da20edc5c90fd5075e3f887af1ca9072613182508303) (q (ReplayFast.packedGroup 6 0x325c6764b1d960e0bb458e4d4983ea1e941c54d4393a645f2479c8f31661350669b84529a7f07e467b4d378b9e262a69ac2f905fa2ef2698ce69045e3cfa695c45301ce4bba691cd051f6a12e486b4a179d42285c5084a0f941e53c268cc5b7255130d693883cb186a175c1734d0d8c86343268acb271a2729542328b309a2337843c24d0f81e62952686c0e904e53426990801c91f7025447d4851803205f4428413b827649da683c03500e9341625a84b71f89340e7e090fb056242322fbc5b50bed0a9608882a49a0343f415f8fc299ff542476240ad826e02b267dc85125dd33de37086d519ed33e697584e1a38a2df426f84e10bb247a267bc2610fa6194a333c667042e3d7410c813d2b2d33c675f872b1d8533b68ea90c099cb04441514cdba3762f1a667c317089933361d094f8999710a42904cc5996e2efc1a58ac4995732ac5f44cbf855a424a65dce3b055a0afc8334c3ba1560ab47fd46a7a30e1a9c2598e308d4f461c71986a6927f24fc8814bc5a76630ea4cbc99712b1143621d84350a1a23ea5cacbbd0bca2eea577cbcf270e2eba55ecaef157a2e545e24cb7868e0d1456f4ca199420f425dbcbbf177214a45db4cb59326092c2b44cad966e0d245524caba70e2eca5d5c8bd068a2b225d1d38717452dc6292853b18010bd617a8bb28fb308947c782ad204915862b087d895df2eac55e47d98fb2452420f8f54812319648fb809094c72dc45314107820e2bba1e9c3d30cb1329e0e581c303a6035c0d04bc385aa0c840ee4ac7857a0aa484f445988b22f0c1a58ac688b30d1422c4ca58a9e519a650d24d0885280e501843496af072c5ab4c918ac60942647c19d03320772645c22125bd1bd63bf87710de92b9e15194450fb504460888ae692f318d42ee49779606333459a482192ee208425f897899130c840cc8360990b3f04156908c9903169c995820098ff32142c8894498fb145472c4c77973219bc4ecc1150222276414f4c6b8c1a0fea61dcc3b06c1319600b855a95e32e6c657494fa88a1f4a306c60d129d29265788a4908d22bba630c55b0875317638b869a98af23ec618878498ab141c2494c4f8c12245a623c175023507be0f78cde8017169c0054c3fa87a4fdc31f80e0987b1e144be413f827e07ec2674c2b8c26183c4a44bc180822f02613cf1f083e4092611cf6d03063fea60ed27f0741214e2c485810b22214a35dc6bb25e5306e82a8b771cb1305e2c485810bf1304e8a08ffd098245ca608c53d0a762b7a5e0c039007a3c325d8c16f01352e863b987690de92e5e5cb9420973f3c3c2b494209737478c6204b978ad2519a5c7cbb1179d25be21a896f08752bce251916295934e6c56c4abd957a2bcc19e8ac8971b071c0d04b89862e114a5c0cb2717a617945e84b7ba49a18c25bad1c5296a159a5b2cb6505760aa47d64b65a12a0ab47e94b61a0ca0ab47cd4b5783860682473c7a111cd109e2d084268e7304cc39c401f89da007a39bc34b0e6d033625580cc84af1e2c12b4711838a0d3a2a5c7111a050d0e34583428773008c1dc45418a82152a4afc4b912bd2d562d683f68ecb15043b248bb807622ea51bc677146d2d4e023919690eb0dc443a473b8f221cea4fac041273d1c6633b89f482571c640954b4f8a0e10a42c083fb0042160c24b4b4b8d060072318c2030c61049615f812496930784700418f8696063a26ec6091bc50d0e1a184dc89030cfc240450b822e142a5a1c6bd23092ce60f6957296332d8458c820516f515162a28afa965b29642a58aee96370aec15e8fc48e671ccc8a184191ee10a6e20b840121c105ce0b9829a932f12bc4cb4959963625646274a17882e285a594cf99098241e258dd13f228a12fc7ed4b0196363ed425090cc95db2c045764b25a87250fa4cbc4b5132d2c8e8a1841b227d2c6e24e84b71f752c5600987b08a1f143c21a4b0d961a0bec17c8b3c961b2c6417e8bc092f3129c4bc913c9603105420d90d495ff0e845954ad78cf24b8c8f749e193c22b5c20e8f34866b091419a4af9a18e105c85c429b80460a6c1994aeda1ea105c8684ae7822a0772571d0cf21b23cec877819121bd1ece3d9933523b9256e5528b3706922c5a4a9c95305da256a570cb2316022c3402b8b2495633ae42128ec295472ac45514ad793c243424d1c9a317712afe55f8345067e2e5a55fcacb06722afa558d53306920cec58a4aa39562552c551454b8a8e152c6234acf96122d5c5aa805716252aa66038ad91772343456c931b17452a4e3a9848f0ab11e1e3c386850d950e561ca8b309523301c56c8d4f17d10a6e123829b066103460688b9a951729644424a7187324a72533cb6d040a2e2204dc09b0491230e35088c292ef4a8c4bb92c1104129669c88a588227044c4074a59859e14ec29e8ae694971ac464a486590ca15aa51ec3990af928ee3ce8750947318e4a8b4a3786460a7a51ac851243128ce2028ed8859b0c8c3ed42ab8d46206446582cd05561b32518c7910d1250c439d4a2f8fa64d32516c7750ea128aeaab8750945308ac1108e96944f289c116822b1da1289e862822f1d6d27fe4ff822d0442410a512c4c1095a4402511ce7f04463e0a510c79306ed04fe1b7813e943f48841bb4a1d8226125a189c1730625284e14982211425286e443809d062527f61b689fc9433) (ReplayFast.packedGroup 6 0x14b60f68664880708bc96f4107880614b40834d0985a636ca656c6b71659321e227844d01ce53fa196c2f501a20cb44104c19839a07140d0432183960c8417442d585aa0b5c19581af03b93056780822320b92dee606834b15b92d1611782251d452b0e7468879844a39da068c879158603422cbca55166611a459840e381c6165a55dc06108a50ce619c8aba964b2c948f74b3d8222200249fc6a7127d2cee8c78bd0965b553c18449e7878a279a095c12b05392be618285fc95e70aec15e8fe295a73e1c25494f31d512ade19e8474955b4e2c9de4aaba1260abc885432b83ba0cac67249fb89a62a522d7c7151a7116662d785b10b4e453a206cb7b243106b60d6840d13f612ec2cc49fb881a2bcc8a2454784e60a1a29cc9fb1689041e20181070a7114a62948be6865f303c8e28308865b50e4a5a832c835b359c0d6914b093a459a196c32f065a19d4971452d8a7214b42a38af48e33321c38c42cf965a0b3a553c717103d2a8e7728223209d2a86150812f02a12a7ea5a943923dd1c6610c89890e3218c208bc117156d296e54f8aab155a04b45504a2ba96a31348f74a198922511454a4a17853e511440f48658ee61dec3bf886493b3276415049b9a7162df4686498b981e4fda493cbeb14f211a45f44599894a44d22a1cd7d0c3d077e68485988123077c14085430122232474f89ae852b171414a44a9aa424afc7fa84a91fbd077e0ef80910502150c46489ae83bf28ac04881550db60a0c341865509f60a042f985f10a86284c3b7858d078e286450989b90876156c0f681df05f223b22a1c98b0a863a7c493498b94b64a1409780910be24a440aa84fb133207b44c585430b320a0c44784f90f42191c32a824b08a6264447987e9142d296e52d8999050202440aa86db0d0619542c688e706c1296e4cc809102aa1b6c2f884f911921a0c3d0865511ce207c7a64543945602441408e9f0d0634243d0815509d2360c2a14a2b933202440aa86e70db61e8446486830caa239c40f8a5a818f19544734091818e0a0454e809092db1e745154091818e3a7c04886831a12031c493496992d225b47a88f5a94af07340ec8a049383178c2794091818e350c1408b0b01211cf656c845f15a5024639e82810122031c52b83ff02aa13a460c473d818e3a7a053ca591a2e3082048c0c7014e1e74048824f1455029e39e8281014d1cf6063929105020244126824f1d3e191caab8aed06662a8c6bd4091849e024214dce9f11e502460488d49014f031c54e4091818e3a7c0538d49053602540488b27162e1e746568af885370a6c59340a7818e3a7c6a4815509d2223c94885230506191c1ff842d182a555c279824d066653bc9c380a6848f1cf412389c090ef09643a747df8002077404b802a8d932c5c59a8b03166e2a9443b8b2a8a872c5c4ad85432a29077e948888f1a81031e0aa84e90502177c3238d0b0d92031c27e934d24e22c2caa087df0e4a030414f8f4d04960d7c0ef8d55167a2cec5188aa683bf550450b8b26818f055427e927105022c2c685934d026a1b2421d8523086a13a413c86550bbe53544cc928503be35dc060942104a20cdc4b3869f018d35de21d852309d225943f48caa8d93055432b865505061b2427e9271049e1a0c4cc8d09145e50ac4818f4c8d930a040aa84fd24e22c2c685934d01960ffc127824d0caa0a0c323888f0d921c943a9842d2376355447946c982aa13f49388b0b0c8e1b24520895b2191342606280b7046a4a124d1c53d270d1b2675088510c1235da326c0970c99031e4d180c717661b245de49c18e7a3422063d297134502e606380b904691f7eaa087df1e8643f486b8ec5206a03cc4e04d9786c232426c8c4d51021362600d80eb0221361e93f87e89b0b1d042c24d838cb232e634186330c6a25c25f1c7a10d061a3c34882c70cb129ce5f18a8508be301a309c3290c25297e2b48556827b1e8434188e70fb501ae09e806a94b7093c7a6402983d200a2529c4251b05294674484c11df11d7e3af8f14948b294c52d8cb914bd01ae073806a948729445398a4492c7294c521834914bd25864b18fb512c23f12558cab11cd1360e01d94189aff1824a0c4b2381320fea20acb23082a105c8b648ed91da2ee2493c2830c8e55044938a549afb47341d441298b5604a46244c19a3d6306252bc64714ae52942d38d7d1a76080252bc2830c8e249c52b4c198506191c4938a53270e296a493cd7f124e03cc75c8c191d29249e7348f35006a249c7904d7f9d8203cc79f4d7d8fea1fc442087af0bd617148158c491e41249e2e28f3f124e3cd21fad38d28720fd260ad0c51d6e42e48148035182935ee86290b9139640a250bcea1142e18244284a199d42105c9178a189aab3a8450884171aa935de50b8d550d1633fa6bad0d3045e3ae2628c2791eb92a764e9954495373144ac14a999d8a0afc73e4a958ce21242276ca9515362a642768a9c9ae3420c15790d6848f091c00e4bd7801e0f4217dcd35162e0bec59a43a794f22fa422f8bd680c70f441d3806307da46ea6b7d55b074d2a6e27884eb15350a5e30482969ad316b48ed4d63a4f6080214dc29b219643526aed2df217135567508a11142a1882428d01104463a92391c01b10a112060f084808c27184c3914d4f8c6228d261ad599186933b662f90b8992f)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x532a545c2830bfa09fc0618b091f823cfc8188ab5030a0b2a346c06b028613f42738dcb01f21a0c03f807d13fa09fc27482830d1a2c2c59585fd19d22b74aa48a359662253e9618b1691a322f4564939d0f26078c1be88d1106622545a8468d80fe01f44fe891f02860a0c07684d3022e287442a8acd28891a1e0358517028613f42738dcb01f21a0c18a807f00fa27f448f82830bfa09fc06183ff03e603b49e883b70b02026c1288c2516160d84392870d0cc31a340d845178186144603594d8893f259c2ad432d845a08ac77041af813a145c0d742cb81ee32aa07fcbb905e62e1207bcb8305e62eca035c06b060e1bac0a2814d05d613a40f9828305960f5c57a824d049e03fca6e80f71fda0cb45458a9081ef24e407b875287af07cc9868af4859709dc03583070dd60c1437886f3029a13a40f9828307fe030c91992e91bee26241418df7117a2b241eb834529f60b2a1ebc283230609dc076833704960b2c38e8eff037e182463789170fa20c2c45b8a171b022cfa165cac9117a2cac9618b30823b1c5c49c40f78a221562035c49f028a0f5c07f86611092028c64c814d03e613f4343824f004603dc13f8277061204740888d3d00d60b2a343c28307ae34e224fc68707af253c0618661029a07cc13b827f04a248cc14184fd25d237dc184804b146a127c2678e59270231cc4b7858107ad253e13f814d018609dc9198661050635ac184869706de253c95e4b4d80261ce256ecaa515ba179456d4661969a05143308bab01ff028c9868c9901fd2eae3308687829a07cc57a46618cc20534061923304fe0a0c2748bab0d0d2d46584873b12a51a1e1418db30bfa34f4a7d88bd15922cac5a8811f1fa519860a680c324660ffc13f82830bfa0bac27480ed066e092c8c18dd71a7a22f4564939d03c62d4446886850d121a1c63e86609baf0cdc0a680c3246609fc14185fd09d222f45648b3f16a32c249618952969b2d345a8827f1a7a07340f981cf022207ec0a684fd00d60b2c0814b4d969a0a0c69c4c7d8e3a3bfc99b81be823b133c7ae8c8718fa04725a8cb5118a7093c6d94b51839a05348fc4b4d839a05340f980c302052cbe3f48b1384423e1a584cc531655139e07c93cb03ee01f418a8b09043a2df42c585d9143a139a584d3cb03ee07cc82a87dd022226642ca4a1d83e60c5450e47dd8fba4152557c7450e7e06ba386cb17154a2cac0388b2e8a631c3485b82ad201905662d98158825b2d345578b0916a22c4c298812c9bab5224a3d4dd1967e06545a385a724f936ee868851f1f7d148629087751b75286e37385fc93e3286c4f845178a2e0fea6e5d271119213f2025c57f0095371638a930a927b24f4655497b84d625ea4abc4fd12ae219643284e6963719bc58d494f8e8e253c99d4b9397262b1261fc2a9057a3ad244ed3f7187e16242c7889c9a0f341c01a8dc49b9303e44434dbf81f2247a57ac2831b7d254e57a8b308cf7005433d89532a81371e110904c9b87164439c4273a5d609cc686949893034ba490f89809b7f48c469c4afb8df6160c0a9812f026a04cc1508b0b0106340459f864f290e2bea346c039167e32ec4a685a7266d0c4e189953883fb07f416545a38b461a325d0c307174255fc1b04cef8afa17f264fcc9f22511a36361868c975b3c0415f8e8c814310a412580a08627088482b417782ee0c4a57dd4ed15eb53dc6014ae5965e14ac5524569a3fe0b5c2b44ae1882e39ca519ca331dc52b1e7c784251e0904e663d813895572b1c555490399de240a567c4a7219914d65708b0b110a2b3a236c017072e11b2299c7091759117629a845d15ca2bec2998af481eb079c96e80f49b7715ac2ee83c69b7339fc1178fd2993f0afc7e94c5ba24644642568fce9463312420c8db8943708ac1168efa932f289c6ae47b588ca4faa178c5f305e11da697a87b48ecb13a44cb43c3a80a0f0a29ac7650a690fd631283f48d4f13a435342cd8ed20b32213c41f084d09be030826e93cf18fc4f341ef817e07ba4edc35118b523fe04e88fe931b1de44c645f58cde17d211bc1f7046d10463cd841085e31e844ed42ab85e20aaa4ccc1f314351ed64cc87b48b3b02542ce42cd8eea0b324f5c4f1146123363cd88cc844f1e6c4f541898fd212a41138f86830f36d40c481871e112bde57b853d0a4a327a6dacfb3218606147994b1b85420a7c08a9272925f36d458d892e90cb1dac4324db980764d6a6dbc1e927b136d615a82b3056e3f5a0b9c2a102e60a7a6d8cfef080e3c72612c111053915de61285768a6b519429a4dad83b21e0c8dd4a57838a295a6d5cfd1057e44926d4d1bb089e18fc1e84da79cca0afc73a4a3f947e401a6d1c05d08ed360e0e6889d089d321e2288f5d190d128625084b9223935f67fd916f095a457a137c26f042d2c56a498b15053932b665683089af70dbc37a83089aef4fbc2c5937e9acf032c66f49c5839a114c4e24d5581c6114a6a1cfc7057e442a677c36d053910ce2ad843287df00ac07183ee98a72fac2f28bec8ba7174c9fb43c38d0650ac1e1498191b226021c0c3810f4d14e66778538984300cc0394535984214d462947058e0a0a7a59dcb3b231a119c2318a7e9a8312441d046cd8f221b32294c52917dd34e68c58b8f08c653a268bc0b7018a00aa296c0b7018a14b2641c2d31905) (ReplayFast.packedGroup 6 0x311a00ac1f3002a026c0ea81530506055c2b285fd01364f3c2ff839b052607641b7837103e603b437489d9193200ec0ac8a09137e0ea4a65884328461f446378cba82af159400a809b05261de40e7836f06e20dac0ab86f5281e4f4464c80a3141226fca65843b284609443a5845682af026c00a88670aca0a0c03694e705260dbc1b8836b072a299c2788188813709dc04d40b589060e6c4b585fd279e127c4ba83a110ae53e204dc09b002a07cc05a85b7279e522ca8c40b584fe026c05a92f5050617f4464801504be0e6c2ef81f301f21534241896b02ae16d4a3d8b890a224a9469c415780da0e8459580bd97d22d9c5c18863176502d600a81f302ae026c00a81f30506097c0fe80b5017a19920fec09b050607cc91881031baa33bc06d850d15e9026e13b809a825b2cac5f68b8305ee04b20bcc28301da3d9442a4177a9f204fe5808734825b2cac5b38b0919a62e0a083c2e10d764bf2061c1f3069d026e13f85650136005408386fb27a207cc03f80c302a604cc63b92632792072c341812d066a26ea096c09b002a07cc0a986fb0d0604d493181cb063a04b44ff8aa5165626b451a412d85060d843a3874b024e1a4450292a5171234e2083c27f013600540f9856500fe030c0968683020e26ea096c01503e6054c0998b0b026a01b41418c7703122e4464283391f79041e00a81f302a604cc09a812f039601b4141810715f60eda083cb0b020e0a744fb8245275204b2083cd03161255ec6828762818703e42b2409b8aca041c9ab80c304ee0a0c03f83b70b0209fc2dc85870b0615fc175807d002a04fc084817902b607340bb854d063a026c1e8825110ae2e8429194f9159222f40f1943706e904fe2b281f3020e09dc1db857f25e616e42c3858300fe01f400a8309027e07f40e6817719ca0c565c888dc83fb07f42b241078aca03f4083418996562ecc5b38b0917d2218c5c1412d96562ecc5b38ad516122fbc5c181e311e9041e13f8107004607cc13b8565025a0c140bc81cd02ee30941288db31856026a096c56503e609dc1418107004605041758015061203e40ee831502ee04b4386831d172244845488b08820f09fc1418565028201fc03e8015020e05e40e6868302ee0d843cd8127143a15340c48da90ace10ec1f6874b0b7626522b3c1cd113a360c2c08b88831334e421d874b199905e62b281f302822382083c56503e609dc14182eb00fe01f400a83090ace0734096868302f21c343f08b91031236a44cc811111ba4944952810718750626a7c904b0311159e2b2830903fb07cc6e4415783fa055a2b2c01503e605440fec12f026207f4a66454d826a287461645178df6325434d45118ca61cfc2b7449f8bfa0e6c36a85b50dc2194ca3d8954888706541178b3e8703110c1e84339823e2b7218ecb93068a0ce2096d1c515ae159a08bca7b269901ae3a48380802b01ac08b801503aa04b418e807f0f060a0c07e822709f654b469c885709062ba2113c5fd044e36746598b80863b17fc149836d06d603b490f824f142616cc4748c79193a105c5884015822e0c7403f807d093e13ec14180f9123e227428b80151a72360c31d8856863b01ac28b80150a2202d405e831c8a2f045c273c2832a59127e13b849f01fa127c03580bd016a093c011831c893f09fc035849f0a22050c27e84e71b96045c9ab868301f20c542ac810716f240bc4f089be893f045c03584fd026a04b43468510825b4d5c95c411780d609dc08b812d093e2ba43738293044233d415f8da4893f09dc08b812d00d60a0c2fe8ae88313550c468412d818609dc08b921f06da1e0c0ec836f06d613a414180ed031213ec5958855025a1a74a1e4433a79e2732165ccf51b4a12b46c94189850601ac0618277022e487c3bc878303b21dc41b7836b01da13f4595885509a606242ff822719ea12ac6c9422786de0dac585418989d24f441db857f1bfe46ec214874d0d91045e061806b09d207cc13f811709f6145c0a180f90aca005418a87e103124f3c37386db0ed245f421d8523165e0b2a0c4c1f3022e13ec28b80f90286159400a83150fc201fc03e89fd123e09fc061806b0866127c2a681892792548c32d86b3044d062600a80c303121b5c3718c608a9b01fc03e80c307fe01ac14180ed27a20edc23c857f0b02160c2a692f30136271445e8251086e48e42ad872505f2198224fd3f70d0e15fc1db44338a2e03e40a18565002a0c5448f8117018601ac27481f3093e174c4a7865b0d661f34113c999044e10ca4a7c27f254a148c16545d385064f4423c854d29f1127e07c8143002a0c5403f807d13fa247c27d827f00d6174c66193f725d615fc1db849f044e2af44ff46e381864a943478691086a2abc5c495368d0f174c97581890dc61614650873f2549127e24f92bc8acb145c07c8143022e13ec13f806b0aca1a0c595814300fe01f427489fd062a04b22b2c28301da15943e68854825b04b45728a5b2a92253a113c227155e4a9208bc517028609fc03584fd09ce372c585828309d201ac061827f0a2e03e40a18683062a13f42738dcb0d0e1a342fe811715162a44674866d14392a4656e8b951346254a545c5fd16123f0479f9031156a06140c190f328c2431208bc4e900d6145c07c81430d0613f42738dcb0d0e1a3403f807d13fa247c54587e9022e)) (q (ReplayFast.packedGroup 6 0x472c64d41d78b4e08bc0eb8d72815f0ee485a85a703ee00547ae90a30ada3ad49799523279215fc2c489a106023ec485b8287007a191c6d9824b049e419c7988085083e476c45688b523661f3c3f381fd015e0c2c9ea45d798a63cc22e0c24b20cd15b62d3822f284d0ee62e88219251217f497a8eb50caa195c32381f70ba24bbc02485c11e6242dc2d68033049e0a04126909920ce18242b3909f0b6e21dc07f822b212202fc2b683b901a1170697a8eb508de107c85b446fa16e16b42e092ef08de0124848822b0ba703cc8fa45c1a16e094c131926520cd11be00a90b70b5a1704237837f04960a1c833864728ee476a237c0a304a23d7485192ef0036003c00a90b703ee174c14386470b762e5c079846f214d174e2e8830104311706977801b001e3d742e8821903ee021c04290a720ce092c5cb85bb06020a1a2ddc6551aa9163e12982630b1d020600a808080ef03cc91f87c300ed1676129858f9936419a04dc0f30135159e2d584170a85159604e891e8a9b0c2472c91ef099d137e3b587a5165906ae2b58585269e06aa211c713260906ee171949c81f30d7c07c80c509be02dc01181bb08461ba448941bb8376286c26f4535849a151a270c76b1ba5137e00a81bb093f205c59d40f781ee2c7207cc1bb06be03e4219c0151675108e0dd85fc87d3073c5c643b9819603148db41bb83761e741af80230196155440b942923264ce43a885b50dfe096412885cf04f2508422a83b883770a0c0dd8bc687af4c7c6a041bb8c6e1e74a63835f037630641288f0f237506ee9f686370f3a0d7c0518c9903764a743bb856f257506ee1eb93ed014632640cd8197016e031429186370f3a531c140835f00461cfc55c83e903ba11540dd8d3687d30a0c3d893ed02b218dc0748cfb01220bac22692f709d227ec1f4442195e6350a1f4ccab1d52376c7c343d78c6e1e74a63835f00461d4c3a884710b6a09642ce85cf125611521dcc35f0e1e0f921d6c5ad1ac50e561d883b30afe2f5a1abc4d714090ce62db83de866b4cd44884313926e1d32188cc351cb10c3e3758c7285ef4f7499a83f685c3411c157901a85ab54e41168312835b49fc0d642cb85aa276212fc5830afe1702122d1cf27664df2031c6830cae16dc2e78671003a183426d83d100c6505a11fc64f0d9501f63ad807c844f300c9c38bba843f19bc00e41fd8c1208fa0f9c03b1cba4c920f7c4e1263a137a0bbc177230105e63b68a2c82ef05dc9d2914282ef108c2108f70825b16d437485fa820715ac16b881e81ff00cc67540f98aaa06a206fd40b1576087a06ec0130036020206dc05901d5030e1e284e4817f0b6c10c40b5816a4e6461140b59f9e3d1c0c2911e81671e6c0ab8aa7127102862bf85831305026e327892080ff1ac4242407d99ca0ba2035c7610c2615aa00ac06b039e005403e80bf128101f603581d503e601f40a8815306de0dac00a817f01da0c2403f93d10dd232642ff8cd1007628243ae407f80d607540f9815302a20dac00a817f01da35ec9e785ff1932282401d81590eb901f603e80fd002a01ac0e7898700fa05340bf80ed00fe0ffc04d93d124a232643738ae919a2487204dc01500fe188c1ff835f00d6073c4c3852300fa0534274833703b21dc41b7877f02fe07cc14180ed013613ec37b839b13b2124421985ff1932056401d80030fa2210c1d682cb054e06d204dc36d06de0dac2fe8ae90a6901fe00a835f00d6073c4c3807d029a1e0c14180ed00fe494440d84fb0dce2ba49fb885480ff01f49ab801500d6073c4c38523029a01fc274833705261e0c3b8836f0efe0dc41b58283044e282427d86f71632120c94b8857231501f600a80bf243e01ae00a80bf002a01f4035828304be0c44050809b018625040f9886b00fe02d204dc015050601ac12f807d062201fc2fe81f302820c144a0898703ba21d446c830f1baa38742be82c90135028600a828300d6097c03e83111b7d01f6141806b002a07cca66810325ee4834942406b80d603f4035807d03e6005403f83b90166036c1db93570b0e0c4432080f9123e02844dd40db80d603e403e81f3002a01fc1dc80b3050607bc13b827f06be036c34b881b2432232406e815318c604bc09a8de727ee215ca7c8177135e03fc0bc84eb05f22ed206ec0b300d600540a1891f191e0c4421d867a81b702cc03581f30506036c0a986fb025e04cc14e93c916161d8c46e8d050259036e035807f00fa00540a1891f191e0c441f488210d2502ce03581f3002a050407c81dd0d060c42035c0db00d6005494281550166163c724406b802a02fc06d801503e60a0c9188103299a27bca35959901ba524460c92f7130230bc2bf85890bae0dfc27d84d312ce01ac4ab8cad03de263457a40db802a02fc00a94cd250a460c00a89ef03e6040c97480dd12824bdc6b580df299a48c414181ef01b6188c0fe86bf060a1bc450b84431ba107f600a835f050621bc27e806b0d7a3964206955281b70f5c00a81f302064ba44a089ef25ee35ac274852306fe0bac06f9231050603b406d84fb060a1bc46558af51312188c50c8ad281b700540f9810301b64ba44a0835f050627bc97b8d6b246221bc52087d703fa532c03784fd00d61af430641fd83e60a0c9188b8e83130d5c52f41578eda1dd43a740b3802a07cc059409b946e) (q (ReplayFast.packedGroup 6 0x3c74021912c80173f8c02080872016169c323830d00163952186c647010e402c7f185c30776169c11682251f8a3e4402e893b061a32bc41d87af0bce1afc0a68141200213945c8430d810e402c1128f9100ba3f8c040804308323c72087c10f04f20c32087d00d021e17446848218821f021c748824f04963c747cf85ad0882107c079923f2422043c3e4430d9a4e09ac1318f9f08fa0c2c2008031061a3f5c8068253010e3a4412792651e3911f6806847d0ba22be410c447d84c63e7c2208f1d07be097c6294441810e499c748440185a650bc6f7801b10021bbc32b92a8821f46cc18580871d2200bc30482231f22174464180311eba163c1478fe70722043a1dec5c3108e1ebc42d83bd0bce13bc235438f88360604803431980ba0202178c045010107f62d3864f083e1fe42df4087a79e3f8c3d593cf1fc6403418c805300863c740438f9125ea1b1412981fd1f3d021e10180150632120c09a838f010e111ca92900d279e3f8c2d980410d06349c1d492df107a08843ff8fc5028e21ac2008d0d05e233bc1cd80d7065636ca178c6150cae09ec2b1847d05e20c22200cd270802191c32b91db059611bc7cf4401a35a0a1a18cc38f087a4f3c7f185b300823f9c9c592f507522e6c7c84087871e3fbc21e93cf1fc6021c7cf808d0c160c62043d00d071e3fbc21e93cf1fc6181c1268f1d010e0c621c7d3cf1fc616cc0208e1d1fce0e3c7f78401087e0ea441c88452372520ca0a8f91109e3e7a1c7d3cf1fc61eac9e78fe31c3a3f9c2d98041075220e4421883d108a1f443ff900d0f82053480087c31f22310424d8ff9071e40347f185b31e3a11047cf91db08c218ea220c96f0c490e3e9e78fe31c3a3f9c3e0814d200201042d983a91072211480687c31f2247ec2658c410882126c2e4883d0ffe0e3c3c487cb849a3e7a3c4cd291a4a18245aa91db0fd61e24381889f049e226c1448db28f874f3c7f180410b660ea441c91b325ea017463687b704a63e7c64d8c531e391f0680693cf1fc601042d983a9107246cc3e08f9125ea017463682531f3e326c4398f1c8f83322c7e247ab882e40323b4c5a71bb51d86327900c84533e4411485c5201a20143d547058abe156c214812ba39e1c14425812a8ebb080c149940500c2019449a463d839a07140d14273a5d63434ab68272884718f421147498f421be239ac76b0ee61dec0d5470d86e20dac37ac015050d1b8e00a80dc822713fca5a41018226125c08080dc8d9304e424a452d8d0614b235dc01507c51a1e00a83070d0d1a4e40d928a8a6714cc23a468d9a1a190c1268ca68d0f03a41434645819601ba224c2b5054e3e9424e8fa8831300540f68189088b05bc1b68cdf018a1ec20c4c18903da1a0c2968cde87eb104c8ee808727bd062633d84fb02de07b400a868306a6337c94f81a50312031424a8235101a11141fa884b0aae1c5c69680db12721bac44744458d0607b41a9929f19be031411a880d09f605bc0d2867b031212542248645088a155a322c16f0f36154c38b92750c8911263b6877508923f941c9874e8cf707b46b340c78db6031a256d13b22a212b47f0466190364b3232dc22d13c9191652b844c84cf099c32242cb8ec20b2a31dc03918dd188e1128d948c2718248f091da8baf508c6c745c1a8c624ba2cec8a924e5163e0038049047a094c90c40bf8ee61dac31880be880f1dac16b890286772b445ce833b175d0ed653c8bc908ca2fa206fd2eb2716037a057c5fd25620242018c031007a3ec2018c0af204e00c485a85c5044a169c85b864f283902a620c80f31385014e00a912c80633ec401880531d6a4f3c84f84b7215e053415a909080a702bc8138223009e0ed41ff80a900a6427a054c3b507fe02bc813804f04463ec420390a7015242c4217858f1e6102a67d883b5080e429c1ff80af204e013c111803d2aee3cc40798087030a02a43e587c11841101e1ff80af204e088c21585d6876b16740579027009e088c0298417216d014e2d98d6c80633ec405790270b82429c0188eb50446013c029909f0b6e184c1da8f3101e6101c03946138b6e429c309948b1e61184e1ff80af204e013c111858f81e601ca018c5c1006200542c78e51111644b22e0c0311f6202bc2e083ff0c263ad400a84831ca2131c267909f074a20fc43e82b52122053485784f70d7e21bc6d946138b820ffc7d880af204e088c029909f0b6e45fc2ebc4291e6242dc85880f3121917062c78eb500a616769f6909e80a702bc02990268b1f00c40579027002a3164241912d213e133c0218f31083242dc2c78279137d01ce01e80ab0f961f040394031815e409c85180551f62167475a8223006116767d8859d216e16b4323803d279e427c20b83ab107a1ffc6d991db0b8116762ce909f0bae428c9e78eb5015e409c02a8fb1006300c43e087f10c2616b485b4613a3fa3ec22ebc0af204e088c9e78eb48b3b005485b858f9f6200f42d983ab107246cc057902718be08846d99091049e0dfc798828704961672237c24b1b6502be85b86131d6a02bc2eb43ada51217f2057c0af216a107c23740af8c263ad41178033015e098c833825304f209d46b987ef216e46cc304858f04763cc412790990c9e2c8419e83ac8c2742dc057827700ba098c83382530102368c021909f1e620ee621281fd995e) (ReplayFast.packedGroup 6 0x3e0c17b8e7f002a3f5424185cf1c3a03748968135087a010c78585ed27fa08847e58fb32a4a111c0a3832b025a36ca195c0730656101c3b78cee85ef0bdc0368db906d50dc60398a2e86df12ec005436d84be36ca17bc06d06d608ac51182f71f650dae7ea841725bd0bde2e8812d0ba236cc169942f0432006c12f827904d6240c37792a8852716dcaa64211887e3f220eccf831f921b147cb41d584d64bba0e7c6370882356a0e3c01514f102a601c85ad05ed01ce38689d70bfe183c90f860f03aa071c1b7807318ce0aec15f814f18f223e46514073839e02a441280730bfe02a42db878303b246ec10889bd197908460ec8783237601cc2ff8cc10526088c108407380e616b41498223009e174a039c5ff0152335c4da82930446013c0e780a901e60dac2148d1f00e638521b5d3ed0151073e05493ed06e20db42ff84372842071c0e781a30c1e1a0c05487790f0607641b582510ee2284c479845307da173c324840106c11dc62ff837106da10dca108251038e073c0d187710ef21e0c1b7877f06d623e446f482588524fb2307d3cf015117feabb80a88beb005429a45d78852183a19ac5ab066a476a147c917051e241a054c01501521e0c3b88659261d0fa62d28c48832310d466d40a9993217d4438877906da1dc41b880a9104a16d40c886e9002a09445049421086a0fa447591c918f1064605485f5032231e41598c74832317d443885ff05260db43c181d906e20944a108f4f237638746458da10bae06446c548258bea24bc17585f510e20a4c1b6878303b20dbc1b8836b002a09445048233284210d48dd89b314c608144cd40a98bfe02a414945f590e217fc1b7824b193217d441288f9002a28249878647109620dc67382b51aa1212e68f82b51b4120de2d982930c12476c2df9419116a08843e78cf5023e2442412c015261e191c50485ff10e217d41258825106e211e3048476906f339c15f8d64904b397c15f8d1e87d30dac19b83e9067504ee2e8813a901b0afc784480989a6379a12ac2551f011fe609c8b248fbf1e8497847cb9f0a05341118e808f8f331c21b448989a612223e1c4ef2a7d129e0ab87e6891331540108488820b289494c4087810e041425f84a722c5142e00a912d0a161ec23e0c95912be1d9425e916e861b168418647ab86ce131c649407581e600bc3e387d11e2201d20edc39103b50b4616888088d87495c45d8df918dd168e02283188af71b0c2d1857b0bd11e261db857f27f11d8612c87508ebb02142d584f48c1f2d3c8db8011002631fa2cec3ff188a4c3420f89ce84cf008c2ce41f98c1e099a0ddc1f903750cae3bc832a880f1dec20346b9825e377a320c06110bd18fe1a8882481871ae406145f5873e2f02166c779059917ae0f580151b6d150e2da8cf6899716d42fa447d9b22264223bc5ab0a8511760fc87de848f008c12344118e2a1042195c677065511062e78d6e883b16d469f4401802e55fa0c3c1871b6a3cf40c18fbe87a707b432043c98a4610dc22e43c58b1620da1dec64f08f50eee1dd87910f262ee21ddcc050f322ef2076cbb908d22eea070c63f089a0f2430e83bb0c7e11342e783c9078a03b41de80e116750ef63d083d2814f029c16743bb8afe0edc21a438f89fa054a087c281160903b631f91bb038a073422683c50b9e03846d687b11ca2010c07684350fce2cea076c7b10086394421a8b3b050210d47a7820a812b0afc8a74087820a35f2005c0871d2240340058fe3082e0254076900a810f40340058fe3082e16ac043900b0c9e010496f88b1139608b43048f911f8a3e7c02e8263042e092c68440eda5be088c1158f91021e3f1204ac00b08063f8a005c00b002a165c04a80871d2216dc005822307be3e4204ac0951d220114805900d0c9e03b40408fef0016017c48d8d1d1fcd03b60768f1d012a3a442159356861b193c21f840504260ef445740eda01a028c1c78db11fde00e480585a70c9e37343d9944f01da0c321c7c0951d220114806838f200e10a41d9438fa01602547488045071e089418c8f90871f402c327841d0b4e4b5c2df87f10af21ebc2f5430d812a3a4480582251b463e4204ad00d2016025478e8237845e08a66b981fd8fe21ebc0fe4095812a1d848054095a0160e3c7f3830d008e349c126900d1f3e1824114822f08f6176c034840508363fbc803809502ba066c7ae8269046d0c3613b830c871f075c805430d9eba08a203bc4130f65002e0058e9100ee3f8c01a900d2482210c3fb85ab061a080203bc30d201a002c74882830c8e01dc7cf838f1e3a00bc48582010fea1fcc3e787ff18e2107c079817f0c421c94140824b12c63f5a1c7c7cb00ef4034304830d00163a4432380771e3a107c23d4077861a01dc806860900163a44323822908f60e3c8054077a01a1824186800b1d220a0c323827918a23f9c02880771e3a075c23d900b07fe106c977875d200d0c360058e91061a08ac7e2430d861a402c0058e91021e088c7c8430d801608bc748400b861a021c80583bb00ba3e4402f8fe700160124323900d044a169c2ba88a31156229c42287f70ffe22346a391dd0c3e10f478e8fef0c0227421ddc3bb1fce0bc400543bb85060c341dd84771fc50eee96f8087201608946288f90861b0eec1868fe287770ffc9ab430d85060e7c0058fe70832)))) (q (q (ReplayFast.packedGroup 6 0x2de0c480b70f361a4434780e503521cfc01189411c2e05b40d581bb8376094211ace9f0b2d039605b80e503bf008c0ef40e581fa03e40658be3167502de37486d90f36484c0118015051a031405b80cb17c6093411a884f07c6108c4a880170e7e03941b3428d83da005436c8b57051a0f8c32983e504a10a3636c879b00461a3c34882e30ad61cfc23840fb81f60a323b3c0fb0ecd22fe07d88be923b1d1c3a0856a923715bc1b8436792560d9a3e0d25f133d1d963b289590f820dbc7fd45499236301c56c854917d1246e60889f317dd245e5d38ce3198924461698a0a85970b2c6d9490d8b6a1ddc00e490b83ea4ee2045c0330115242638585fa878703f41e145658b5646fa04cc0990ac90b4616888c6851b0a34381936e91f31d6c42f48f59a7a09ac2be48eb9d86107c73448e38ade045e08b86968943018c2508c5a91c3555c8f644a5948212945f247818f024dcc24941a1849609345d881a0879b0f341e5877102de493246fd2d90365236677e856d22a919960f68683253e1992469c043032e1dba224c13f08920a9c4698faa869f07b41a743cd80020f32453c8a70cb51ab61cd86ad0e9123460218154917b04d48eb476180be355208bc1170f3a0dc2389c7130e824cca2eed3390bba1d82252cbb314f252e45f64087894a021c7f9800a9177003c6d446c18d8222e600588b3855a00c2360c2af0d8120364068f4282cf2cfc0ca8167168d12960438d7d001612947f848a985a628da2cdc6370b3506c645481b08cb7279432d8dc691570884116905a915308841168f24914f229c3ab84250361229e110822d1e4a109482d450b9e0a089478c407380e6142a451c07312450a9603982a48e6b01cc39a410180e6040244fc073124915960398564835701cc0d5435780e60d5a03ec07300f902ce03980b2820701cc081438180e60e02165c073059522760398bc28a4301cc290406b80e601aa288c0730a21226e039897a912f01cc612488d80e62c5243bc073167911f6039847c90eb01cc6c2487180e62a52437c07312691176039845c90d701cc6a7486780e632822a1c0730a85218e039899090bf01cc672485580e634da391c0730e451076039841c909f01cc635411180e60442425c073191d20de0398c2a8c1b01cc306481f80e630f2408c0731479203e0398966901701cc48f480180e625f23f8c07312911f8603989468fb701cc49847d380e624a2208c0730821000603980008b1b01cc2c6458580e616123dec073103d1ee603988108f6301cc407478380e6202a1ecc07307b11dfe03988008efb01cc3f0477980e61f6a047c073011d19c603986708eef01cc3e9477180e61ef23b7c0730f611c6e039886a8e1b01cc3be470b80e61dda34ac0730edd1976039870a8ca701cc32e457d80e615f2130c07304c115be039856e8ad701cc2b541dd80e60772326c2652929185e13595228c1f01cc3ce87150eed17fe02f861c8ba7342c30b45bb802a165a1b7c4bd06dd15ee93f8073288a19c2263c2a7056a3eb225dc2b51f4912d615a8fde89630adc005444180e62b9c0108d888817074ca5943e580e61934124439d87ca34e209ec0730caa04f21b3c07303da247217bc4472abd0b660228052851f12d425b800a848f130474642118cae195401185bb1ab6114c02181cd04a2091c2b141d98c6e4e2c6954063825a3f1c0ec8fd30b6e522c0ec8fd3025a3f1c7858063279e39fa031c07303b23f4c0368fd504224b5c511822b1f660b640968fc7051e3f242ca86490526086c97586f300c630b2147c0f31faa084496b822b1f6601b45118039025a3f1c0ec8fd30b6e0a3c7cb82f711c63f2a17bc5d105ee4a52147c051072203cc7ea841f04224b5c1158fb300da288c01c860924ce4994147830b04a6320c7d142f780e617441319277284202fc169871b1b661dbc90a42118fea1f3c7ea923f1f2e479c00385ad007237347e580f323ea01b40968fc703b23f4c2db80230456288c7d992b106721b7447e88e70ac507661088e7f1ae6177c1088db91faa0bdc7e8841b0c9e16b43f987f10ffe1ebc8ed87b90aea076217bc5df042236e473f8fd505ee08a478542f78bbe08446dc8fd50c9e0bdc096930d1f8d0bde0968fc71faa0ffc214842f1f9624247854211825a3f1c00a8fd505ee0d9c214842f1f963c2c10988ad2372394410893fc86cf04b47e3801506ce0bdc1ff8fd50b5a04b47e38fd1073a3c2c2158fcb0c0e193c205800b0e56186c45787af116622e42208fcf029a24ba220c4b10af5102e09693d11f8d0e760968fc7002a3f547288da31f92188c7c14367844a368c7c142f7825a4d5c7e3412d9faa0d9c7e9839d1e160fa441e87ff084e3e5c41d87af0c9e105c17b8e7f025a01742d585ed0c3e188411682630af21c947d992192792179c2bf858b05a61afc34a8db2873b0d9c7e98fd50c9e105c2d58caf107a1ffc8ed824d1f2d0dae2d5840b1abe225a1b3cfd505ee39fc09692f504a601746368f97077221cc785412d9f063f540968fd30657105c195412d9f0604b47e485c900aa0dac41c884506ce3104263843d29063f2c1ce82f71cfe00540a68fb3044223ca1cecfcf09363f3424a8db30cda5584329934d1926144c1ce436b808249047ea412d80823e0c7ea8417248204b47e9832b8c9e272a096c8392372) (ReplayFast.packedGroup 6 0xc6e1ca831b1e750e56877839521be104c75e802f0c8e03cc2d687b2872b0a0c75e808301e629543418a0f04f2195c32a92b10ba249dc36a8d108637020ca4542cb9b76147c56741f78b6e4ac208bc5d103ee150c08b4255a49a1c2a114cc332509087e5418a8514fe29b46cd8a4683fb227442f41db8ad60c8c3bc41b9859624ba092ceef087e3ba2089c3890f4d00260928113109200248b582bf1fed059615d82bd0015049626983948227212498683b1076600249f693570afe160c00783d109a6044c09281651cde061e0fe92d682cb08a47b582bf1e2504967b480051de5044e0098113045e39bc0928e8682273fd415f916881fb173434a40fb855a002a058c4fb24fd022e0dc91da80f72e6442c400380f63ed404580032aee3c22045cfc306363f047e185a10c9e000c784807b1f6a022c2dc800b016210ac2178fb91f7e181c395861b115e1ebc07d824d1f2a0ef473e80fd1b4503ee7e08fc30b42193c7c082550ae902c603d8fb500064c34784408b80f63ed4001948b1e11000e0458fc1000639f47e1807b1f6a011416c8fb70c460c647c0408b800639f403d93cf1f69000e7e185ad083e022c7e080f3005e01b403d8fb50006092c7ca8c4f247e4994908830b0fa2094c11188b71f02476c97792770c8e006c0328d1905ca518c0b240039f8602c47dc841f00f63ed40458fc10b6e03cc05180231f66094430a80fb0fea1f3c0018825030d03ee20282bd05523e040058fa10ba2087a058cfc3083e022c7e080f3005e01ec7da85ad0f66470c323843f05263eda045c08b01e600bc11780b113aa3edc7c08f5d18a209dc52e408b8c9e3f0a03dcfc300f6191c1cf864f0b56105c7e080fb1cfa229442187f70b8e022c4978f810b6a0f7a07dc07b0c9e3f0420b8647073e32bc41c884509863e0407d8f95049a092c49785b52a9a3edca418c411f7210f404f862503f2143447140fb882e32bc41e87ff1072211403d864f1f820054328864b0b56191c1cf8cf30c12044c5aa867d0b6a1c94aa692d31f6e1b9c62091fb03b63ef423087030d4a126c26688bf113203ec14483ad14c9130e0208683073e017430b85d125ea31b41298f9506d6044c7dc85f70dc21b5203dc4c31f2a01ec1268f08898701047e183e9882e211a03dc3e91cfa01ec7ca80ab810a16cc27a407b87d239f4079807b1f8210641cf89c3195e171c7c088431f6617443e882a9057a02ac7d0800b12663ee21f4cfc308320e7c1f4892f0226175a1f4cfc300f63f0420c803b07d211dc3048f950b6a005406e890117323e84154824b1f65009633785b50e4a0d1c1a584c306d21b842658bbb004a2b6a1f4cfc300ba4bd4636825307723e5203dc41900760e7c2d283e9107620f43d787ff00f63f0c213860b0c523e547d991d908ee188400585790e4a179c35f8263138e4bca03dce7d045e1694079841900f5182e1f4883d0ffe182a314cfb506563e02305c4270bad171e7da85c7049e092c7848f951f86109408945d784963e522e3cfb5006a01b42e386470122195c32a86831f86174448684170c0211da2e3c5b51f6a093c7848fc30bda088c1ef8f80880b16b4045431b87fe0c6c0048fbb08363efc2eb84051f710c6e20b8fb48227002c2d886c106361fa44b0811316ee3ee218dc00b1f6a01043608289125e0e94421883d0fa21ffc5aa872b0d86182a0dec24f125d044e34587e9022619a20b2c00b0b620a2473e8165037a107c7e14165810a002c2d88e7d09ea3ed4079803919e60cdc111822f1f023f044988fb7072201447e18609083e479c9339337120e1f243e886810e4e1ca40b288b70fd60c6c8ed86290b8e208c45f493198a20a4a305c24f1e110ef6305822f080a0ef248ec91d138d0d9e1b3855e8e1b28dca49870c8dab1b54306890c827b0a3c594400783f62a62002c0f30b5a351c8fa87f5000e0012056c6550d06239c32b87bd015a04f2494c68314e11d1639f87450ad524961cc8782924707046fa4921a8fa084a48fd53b21f5216680c8225211904de249943f10e2006c09b94ff05d11cf61258d0c8cc707d409986628def04d40a946e9966e0d1c58b46998dee24dc318c6b3141513969e886fa8963114c0e984e4890315ac1e3884e881300cca7043e58c6e0fac42c84d31ab50d9e963855a83f70ad4258404b8dce012c27c41d18d221a3c171897e838b0c5c06d410387ca19bc0e2891d05ae040c1aa82a3002a03740aa41c5838a00540fd824f058e19bc91c874b092a46f41aa866f054600841b3843908122e7453a8bcb15a22f342408bc8838b040c8e2835523dd040e00a866f06aa0a8c00d802106b648e43a38741038a040c1ec41c5838a19bc1aa82a300360d6c1f29239101607ec3a3874103a218c416f921904d624720e8d17d01221dec0e841c58cde0d54151801307ca48e40e2876f2acd0f961aa93e083f7093c3a5866f03f616e41aa82a3053e353400980210d3246841f284368a071cf452344238c6248621f2c7470e821e141c98c56858f0d7c16343678cde07ec6d78c310b720c5a163c66f058e0d9c14f82a3026e05ac00d80210afe02dc0f68887034a19043a2873f28de07b40819271071d040e081826d050e18dc075436782de4cf41268940858f02dc639428d8d060b1a0d5d1a10026379a05bc35f016d0396129850305c5)) (q (ReplayFast.packedGroup 6 0x10d2380c22d045639c237ecae11cd91b563848ab68d8f0dfc36342cf85a628dc47a40a794b20b3c05346d3872e1bf2361d3c90b8e041a360cb131b0d1a968fb80ea8d37338491592e68d030ab47574675910613f2334c0b723da0e6447046659e3e0894797465188f237b2312d107206e1da476344ef89de4e5495587c286bb1d6c44b435986b218941ae8ddd0d2e24ba312c1ed06b2189460c830120a2225c0d48ddd0c52155434b8db28c5300541408b3a8c4b0a0400a80cb167505460f681510cca03145ab4623a6f245f230dc8d922ed183e6038c010a4a2fba04dd029218a3adc04d90c687c71e6c1f141df86be077a19ac42506690d5e3b98356835f18340d7440980821022305c5b90da515961418564820319c4080456791561d5a1abc76b06ad00d601a856686271e6c18941078266041a288c511269917de147875e8bcf128c23184c10cb5171e48182df03b514fe1f58c868947247c11689e288c7000c11682211f19112e22590031fbe128c7fa444ba27212f46bc43f3802a118c1ce85230d062cec31b853f0e2a1e749b083f323da1ddc225801d0c1e1f9a29fc53f08ca2f5429d8bc88a7f171c29f8a848b8f2a2429d8a868a4f4fdc975809088c7118c5e685251791118e23284630a4e29f41418bfc8387070c0e9885e8b0f1c544144545a6ae05522a0c54126ae0a0c5e3888f240115061d88649050631447288e9f164d0ec69f693570a822124986802d00120ec41d9859f002624dc23c84e90d7e2f3c5e4892f000e0cdc2a2878516fe240c3608b3f168e0bbc93e45458f361e8c5ea92d5175d15069f688490df5130eabb809089071dcc48d84e0861f16e41874365869a0d92240cc5f08db009425b8002825b0ad4159812c8847251421a42cf8a821514167441d8e821d1c400889b08450f8e348846c87a7348c01242119296312c7f084b922a100f601e86db002a47249e7869507a61e8400a80dd007a13ec2f988fd0d06031c2f893f70de61b9c0ec88c90efe06460fd86c0807b00548e480dd279e17cc01e86dd11fa1a540c8821107a714345e342118dba17cc2f887a104220f4c24187b9181d06462f885f3002a1a0c01e86dd0d2a163450088fd02820c1c8e493cf0f420d840c88481178e0f4e01384f2832310ec2868027109500f61e98015124603742f985f10d0623f413c824b25ea232401e88e711421c7a01ec5f311fa005413c92f511921e8406e877f0e224f3c2f88683007a1b540c8403d802a17cc140871101ba4f3c3d086470d0614143a486ad0d5218046618c1d171200f21e9c5f30be2094447e841d125d00f647988ed05f21c046808a531ae100b6016918317820f8c2f385c727a200f41d9842923524f3c2bf847907a6130c22643d387c6460c5e093cf27a211e46f684cc807b2f048c193d107c600b41db93cf26ae15fc2c0858708f224dc200803d086e37b41e983eb09990f4e1db85870a6e13341e9801b0ec100f601e80391e2d179e27483e31782460c2728bc1279e460a2e3c03d294d0f8e1f185c71782460c9e7802d27a2042426685d7802a55721f1c14d2305039600a80e507c5174e2dc866f0519171e8c18bc10b8e4f3c016814d263204222e3d18317821e849e786588b7f301c9c38bbe8b4b4bbca7f8658813b4edc04e81dc8aeb2cec6ad8bc68acb18e431b937285570aac449452d80261ec21bdc78d06f637f228fcf5d2a2e114a27cc2832369133600a93bc89970a041844139802a0b64265814d099a4f446d9813909eb2e442bb44cda7a2132c18280452352160c06e82a11b65132e9e8892e89871e244c5442b829a27fa209c6fb07c34f3c0aa43cb80c60ad4840436583ea0e2c3b68d4900460f844688365079618741f043cb87c214b41e543e19c2e0f2a1b2c01500320d94aae93bc8797352428d83e1079600942fe9121045a16ea1e5c1f50a360f2a1f0c51b10fe2dec0fa8d4910fe005437b83e106962b64202ca4708d22b6a1f0cb37180e0bf41f0802487971bdc5c843bd8cde040c34d43b9843209ec184431b8dce13e42e98c690c1e17f2171c5cf09a6352c1e5801b24fe160c33a8d0b10c21e0a15bc6e709f2173c2e693428427173c7244117945208ac1758a2704260a9c08b8eae842708ac15b8ed4822f17442da80230cde007408b863328f507160998e06810717ac1d18aca805f1a0c17181c4804b1014012824b0779009601290ed0b4e41a479d8039005e3af4877864f0c12107c2df88b12a8e168c8674025805e3af401293cf219d00961cf87a921de00bc75e80830c8e09e497a8025049a41a40208846804b43bc79d803b004a092c83481f99afe0cd408f8002804b3cec01d90ef0b561a0c8608c4908ee0af4154883d0c0243c484487ff004a1882041c02f1d7a020caa690d9073e1ea400a8caf107221140fc827525ea40b4620843d277907e61cf87a9195e20f43ff8839236643bc00a828704a607e4126824f20d243043048b55068208ea0fcc0832a9a0054143938b04a60e7c8778f3b15c60ee483481f9013e1894125850d11c6325a017c405042643b4036831b21de3cec01790cf0aca01d44214213a1de020c01982371ae63cec3fa87f310821ffc9208213219e45fc86f409b805e168404d431b8636101612783bda1820e5615d800286370c6c79d90ef1d7a020c00283df141d) (q (ReplayFast.packedGroup 6 0x242c25741758ba2195c32a812505b61b741dc406998a204f411780b100d2044e37792a9035a044a034c21b00d224ec5be813d045e02c41d087650ad605d428483bf060a156c0d692a8827b125c7728e8109723b72039c055029a41240399225093901ce0a68072824b0e843b286710ad614241eb40b198260a3c614407387421b2424e40558406088c02a80b1024a1d941d0813d0456546c0398247086600542ff80dd0736108a123c015074203742fe839b059249fa039c3a100e61d92115c2030446049409e83a10eca089415f8fdf045601ce32a86570ce2005406e807310c61ec426d875e84570e8400a8763057a350c364831f049e3874686878880e703740a3894500e6222c2ba413d9dba543c551412582b208941118203029a1f2c13e8ee1154612fc76f920d0446089477082e31dae17241c88ee30caa195c3388125092a12446498eb109fe3b643e8865f0c0e10fc16241258446089477084d50d2a1424a5a82b11d6102c602a82030fd20f4c4b085e70162005450886550cae03741154055851e0894111820308fa091c02a920d051e1d941d08433024a093c21a8b7711b90496147857680ab010414786470caa195c02a8211082e490441e87ff1ad204f4125857680ab01041b782230406053413e867105c604942608e8f1d163a0c20b92410b9201545788839087e21143d58e84824b01047748f031dfa172402a841724822bc441c8125108a1eaa23ec20300061fa41e985e70162005426082e30122195432b84b321ba037420b847d15e210fc8714247982605341238c14892f0a3c528422b90c61ec426a875e8163179c5978825104608ac058883704423a642608e7681630e6c00a80dd086602c4388892324fe125c3b287db0d624dc42a785ff12c920de115882984423a8a411c5e7165e20941cd800307a6005441180b181ba02c2412c5fd0bcd208e50884c119fd1fce1f99296834320dc0d0474f8b161744a2c474387421bcc254411d86aa0472395c55f0e551cc6aca864910c91cae0538e9c8bf716dc2fd458d8dba0dfc500858d06c11c661bf82d31a7a49dca8b8ded0d751c0600a878887130b4c1c383890e311b9e065930c8dc337b42e993fa8c1b1e8439591f68b6b0d8409c4581856a0a9c7d745438e0234c229ac24113251446665855a895f2c2c18483d2893b1d8c14788dc86e31df4043436d8c1a10d2165c0150f76012c2da82cb02aa1c44491804310e61dbc47e81f50a6a195c1b886830be2150a165c7bb009616d416585cf0bf605542e7803d0bf10c6e3888452859700543dd804b0b6a0b2c9e788fd23921c44229831b0bf617f42e686950a1a0e7218dc015007a4ef2165c7bb0096055215bd03f206e127481e42158596000a0f1c1e703c6293a057c2150b6a0adc3738849015d0ade10a802506360adc5e9836d09e22f3a1b6c21506362f2215bc21506360ec475c846d1791085610a82b702a908561b6821486373b0c475841b082e3afc9f88eb8856f4c6415b80130635085621d8215085a12ba10acebb1d720ffc657883d0ffe20e48d98ec30b66093c126885d1d6e3a941a08214895f3afc75c85b51d86144425780250dce02ba288ceb90b563afc1ff83a5107a1ffc95e8eb70e620fdc1268ea486db16d405788fd0dc21ddc28842778ba217ec0d6c36d049e16040d680bf1eba0d6c2db8015050e076434a87d3073906b61b681ad049e09dc13c826b0b020db416d880f0b6e10ec59d41ad86da160412f835b0b6e160c2cf925f061256445be85f30036012437986dd059209ac40781ad17d22fac0ca876308d2341a2c0c5810b061d0c13c92ef00360a8c0c8474386da093c3f985b70e8627844b0843b17911d0e1b685fd0e9e1e6c3a1882504ee208a412cb7d04361e12411c5fd155a1d3a3f9c36d06b60bec3cd85f30e9e005441392eb15590db61b6892e8b0317441aa87170b02233406085fc8e9f160c3cd92ef24ee351400d82a30e2e0d543a747eb8d6649da3e9d2ef0e92006428647d19dda28ca3e4c283012203748e4879d0d6a10ec21a880f07fa1f246e587c28f931c442298cd90f870a840c847b98d060e642b745e38bc62c8c1ec47b7a3de2cb23d9c01725751ebe506880e8f53162c2c885830fa6342a3d3c0cb031911c606584708f130a1c1bf82508e470c144dc86ba815702ac65d440d8e4610323bfc2d30e311d9e35b806b13391c9e3bb8e2a8d5b017c1c0466991e22e12273c4e71a29127e05b849f0c971a0c32585550cd1192e3418669073a18dc05b86830aa60ed43f388110b1a24949f686ad0d62350222dc1ed02e2116c0c6451f8c961c9c3b34097812e027c22a412f839a4c9a08dc12f0235085e10b80610a3d1b4e3d186d28ec31e8c282475f8a121a522b2c5650f791d6e1a6851a8eaf09e49794565853a159444b47499eba0762124c59105320922367c6cf25562392395c6830dba239a394c04f19520832280c107279112ce259814d0e5512ce259872922f6005406e800b01f600c43a4905f044243f415d840722560b3434a85fd073614023a4c72922f603ec01887b70e5707ec87e472989660894116905f21fa0174040801301f635dc01844b38966011438fc0150b2e46d447944b3a2a21c7c2598c5e8e3f45443eb92de8967002c8ba821109664c3421791788e1716b4a7e4703994a) (ReplayFast.packedGroup 6 0x4de3d0830b050613ec09b8175029a1bac182814b11e61594221413789d237b431986350fbe0a0c1d387a106161a0c09b865112e219f4106861702922324334856505160a0447682ed10b2044a106c28314e6189c1d380910406527c94285030a92136453f8b6903c2231c9f29434826f13a43ef8ded05060e9c3d0830b073a05343758307060a052c47988ed0cd228e42b2827d051611cc3c08031103a1ad43458bf88263291c5368a850d3629f2017d5350211008601780150042092c39193bc824f4bdc06b4021805e0084092c2d90d764e2c2664021803a008437381a8804300bc01081250dd636ca092c021005e1aec183801524ba236c9dc84cd0e464e2c13188550b2e038e18e94fa805f008400e802f001e004c0238045029e30cc092928902aa223c94880e309f60054266845325d608d2071c4fb003a00543b6877508f20e046f3851d277a11e4341938b07260fe429b80e2824b00bc02281550042012c0c8402fa5960084944802f23524c642bf86fb09f611e400e8015277a037c071c2d50b2d00be010801d23520ecc98c857f0b060c4c23c86fb09f600bc266956307d6124435c8536805f13ec8d4857f076600549de868301c60fbc6aa869d02624fdc9428536804300740108125005e0c14379814d0de205141228127026e14dc0c4835d071a55a414f41378e9a28dc3a94127803a00549de85971d3a1aec1318722805f049401084fb002a00bc02283b70afe4fdc3b793cf08f200540e684532779045600a876e805f0074341814f252200bc0d180b91a4100be00e802109f6125444792912ace049c0888015022a00bc2db86ed28f6240a08ac111024a007408a8536824f14749d9867705490496010830f0cde4f440e2814e805f27c42cb4021802a346c09385b90cde04945cc8c7727c22a84010802f18ba1fc2092c125024f104c68d801d060e473c0438127002a1a1caaf4127803a00545f48beb0f2a473c60782450d06276444b858b0b06062448a85eb0a6e0bd45248469151e2a5c5378a69151a4c5c1bd8ce106c61aac41a851e822b1d4c166957e803b048400e8305022a062414e8d57053d04560d0801d026e0484182820d0436049c14f82a1022a1efc35d421b824200741828704841b068400e8121060a1c1436f86eb060a02cc407949307b209b435d41a182420c1400e91cf026e1e846f691f70dc2555c2e9814b16a615941ce8189023a2414288401d826e048434181a1003a37b4106401d8db21b942dc87450eee220440d801c842f16c4385420d802a08340d093bd167610a422691bb05b24bda106c137024200540a6820c83774e2c10b41a1824204dc0dd8109029a068400a820d8886165a0ddc5b92352212421485b927e2048437581a1026e003c008804524ba4bdc10681270e964a0c0dd420d826e00544e487591b524ef20eac50b055a19920d0c637073a10bc09081370c6e00540d085b927f605340ea41a1824204dc31b80150342053437581d5888623ca0d0c76d0c6e1dd409b828d0eb21dc4090802d08520ffc00a8305147218e431986350c8e1dec34181090cda0edc92e852118ca05fc0f681a111e606b638e8eff037e16b404541378b6e23f409086f3279e4bdc3778305060e0054341857d026e240c3de801b065218bcac88546826f0484341813710221a0c090857d0b6e04dc2f883c70de64f3c97b925d035a156c0dac1ed0fb621520d6c0150d0604842be85b7026e17c41e383db0de64f3c97b87bb060a0bac1648453091629cc34588b8826f048437993cf0b6e4bdc00a868307360a4c5c493bc824b16e41db81548243048409286db026e1dd434a9534826f13ec09293cf111e4b2c00793ed085236a42db8015277a1e0c44786ed00961a0c49283db0be20f1c2ad81ed2ace21dc0c8412589f605d4092888f035a04dc2298429001106b623c8849263210a445d4125a7a211e40924175802a1a0c9de87a10fbe37b44e986510ba618cc4e693190b72268400783f9053504de44791ba824b4d5c1db84292ac904860aa93cf09c900d6304803482272c5c59b8b73166103ee5dc8a7f180a52ec5f940f1972213f401240ab94ca2a0c5358057150900361d081fb0fd20dfc05580f101f6044c7c380550dea05641278bc104021fbc8cf83a104a60534754804f28f208343a1800c82270dfc1698d3d146e524c37886df0296051413886ba81f706d43b140f1855e03ea055c1fb0fd2093c4b4824b074209e4078814d1f0e3aa438c80ab0ec502fe05f811281e30bac323824f00aa05645e080f104021afc14a874282270e840a681130de609f407841139f0e0e840a68ea90c8e12a42cc827d0242171440285e8817f0e840898279017d04861d0814d0d7e03c413c827d017f02fc628934281e32cd4140830905861a24005812101f600c41698f8701e20aec08240f18742053475482eb1042148c6de824f02b225a410088e90fde03c48cf87fb228e1b3c5dc4113860a0e84140812504f249dc0898db2824b09e469e87a102961dfa089cc5109520a041d0814d1d5209e432381d7168e0b4c69e9517146e1f82082c10500c502c6407884b0ab501a60398055209204f411780b100d2174432083a10eca05d408981ad05b631ec092826b03aa04dc00d8507089e15ea0d6c17502260e8493b959104d6006c09288630dba))))) (q (q (q (ReplayFast.packedGroup 6 0x576337827f06022e6406e8aa08253045c1a28bbb0696302c19f8ba513b61eec5f58bf116ca146c60484f112a5045e5f5811f00c504467a585a104a2376c2b68f230d8a3d12077c5370ab63a7204dcf410c9e3cfa046c09b1e6501de9e8843480eb2dc42944047808e109401d8203000a01d414180771d4e098c62882811d922ebc496847714ea2d8c08b860317b101de212812880eb10945e84047884a100c0024023884a00142018523084a00ec0518203000a008c12882330d8a098c76485c31b1a11dc4f6883d0c0a1ffc00a862124de235c5408b6b100e03bc12d40238a46109401d8203000a363423b883d0af2182430286030ffe27b475386210d0a49bc131847511ae0a04403825d16bd00160028139220e008c09690c48047008c7a4804702fe001409c91070b6628c40429073056230645b291290cde0192023c0050272441c0118f490832011c5688063023e2f22032c14711460c9c42f405184ca090442f4047800a04e488382b1025a2d9489490c5000a04e4011814d224210d421d801501ba05044ae8b99080e138c1828b908047001409c91070082008c3239127082e11dc30482a2804709340028139220e010402890c5224e490441c8845029a44845b29073004644343fc88732236126c821402380a243148938609008e00140a68139220e018c89084b7002a2d9402092411072227c02185b30046017c912802b2086051c08c811122360bdc889836b07ce0234103820908fd01460028139025a441a023c0050272441c65887f5108201049209126800b449c032800529f60a8439785ad000a53ec768803304021fbc8dc804716660a8482191130b3a23a423094150545001603285ad008e3b4401980751666001412690730c1208043f791b3237201448fa846708c201da002c0051e9101d60238ed1002a289c03a8f4902ba41cc2f7878882bb0054131828707122d9203aca27049a01d203bc015282a444c373815c80eb018c5b282bf05a6097c8948b1b28b901962d68ed1220e105c45292df107220f4a7d91b3108a1ffc03290730c1235a4028807508c207c203ad4fb144e01d488683c10b7a2d9415882d326fe44a400d8b9880eb53ec513922516c90146028858f0bb64432032d107082e3b442d688a500ca210a023ced10c8e449c2d68047220e105c4528843107a1ffc8ed907300cb093403a404796ca449caab8ed104f20a040328f49008e0934839807707fe468464f40778c12191c23d8a2729f634f43d0891080cb09e489385ad2aae191c7688033002a028c079825100ee444c2b1890505c6431417694fb1eba24441698d610f4209bc10c806507b2565c276912085db028c15042e38146045c15042b1857e018a151c24d20e50a868938f49054204e40028ed085433d242f6910680eb01d47a4413f8fce0b2c0604121827e04841ff8283073a18dcaae829b008a550209fc12107fe0a3c09f81ed0506111209fc283027e09e428092f30b160374151413f850604fc09980dd0c4504fe1408b0a824307b414180dd0542111414e81330a320a0c06e82a10562048409f86230ef221cc6d187a508762c32158c1ed0f4206242b2877902661462150c12105420a0c24f828f0f4207b406581a3031a00f48fb865127a222046638438854304fc1408b0b04f2041a090c13f03da04841508281161604cc82a838e854307b414188d319be0a0c06e829d054604cc311858b0ead048614787a103da0a0c469803d239204842a88a02827f07b414182b1239204fc17185550aa2234c17682a10f4200f40908a028543050c14180dd03da1a5c0788191296a0c44150835d0b1619cc20542ed83da0a0c4698555027e050c06e86372aba011421a82f5125e0d4c17642f5809637b434b42ed8c6e24bc0c8884b0ef247bc223876b0f424d0a171c2b1027e0a0c17186372aba010c022843a85c70a0c06e91c911e6032c0a982e3031a10dc53993cf1b464f446188ded09461a149c242e383da032c66f81530346063421c88ff1b5e0ff42c882a30322161464641538aaa11c209fc28301ba47240f6868312461c440a980251226221c45e80b9186601145c885550aa200f40c486fb18d204fc24542b183da0a3c17189230e220ac2171c2d50506037417184e903da0a0417681a30a462bba176c35f0a8205fc0b881990f5a191c8688f3d21ea092c19a906a85c707b466f85c1026d0b5614d839c859b4e1c29942c989e60e72162c79d0d690af6900839c8563202c38d89dd00490a969a1848d09f90a6e02184f8851f0e7431b828f052b010c2ff8856851f00f43d0828ba3ee0e72138c3d3179109b632881bd0079091e2dc8c72831f0bbc1a1416182c21c243c5818e846b047c5a4422b950629fc5428a79068e07ac278853b275502ee00a8a6d177e02ec662867b174d086e29188ed0b362eda106c7f3179d05d60ba8beb16e6300a0bad557002a148c392837302ea27e429b859b0a0505d6291845b02ea2fa42978bfa82eb1a1405d944717cd0526447845281b329fc53b80d914c104de1e582b30729005e09b89d328660c14141839d0d0637b43198635026e4fec00b8a7306821c244e9943305d60e9c33483430a0605249e891c90c89052614186831bda18cc31a93fb002e29cc4e994330fbe0bac33e828311e60864a7d8281049e23b459c852308e9) (ReplayFast.packedGroup 6 0x28c3ce82830a9e47dc6218503049e0a040b180df11da0bec1dd934881931e7413c80f9050647dc14585a5049e093414088f30192099c07140f980ea065c0cd879d05060434090865d113e03e413c86a5114504363ce8075033e065c0cd828301f20a0413c81df01be043439f82c710d6274c596410d80ea067c07c84a681bf2f8c2534075821a093c03a408786aa1c5c51d4075859625b202ac13302424a1200fc0751509005e3ce81e706e6005c17d837d106220cc4168813112a201c043805513a6196497880df05064e141ce94290a060e9c39d801f17e5037e313837305f60a0c09a9385073a23cc0b09429118e140c1d38203040a1cec1a2811f0d124dec5c24055802e0dcc17d80870bbe1e741419385073a23cc1d3805517ba13c417f8525228e2f6c33e86b480ab021c141801703ce0dcc17d837d105a0e9c479880701be18e431a8161257617ec02a8d9881bf021c1418683002e079c1b982fb06fa20c446580df073a0e9c09a879d05961ad4621819303c21554038850283c31e7435a816923d9064e2db92cb0a5a1cc20b4c43111f610ea06fc5df05064e141d388c328a1021e0f38373002e0bec1be883111961e74341863723ee1ea40b487730e2e1c540c981cf03c22e44438808708a634bc975801b0e720c22043c2cb2b2a177c1b98b23102e13f449e80df0a46021a06fc0df270e30143508bf283c30dcc17d80f08327005c0f3837305f60df441888cb02d21e748fb82cb032624bc3ce91f7002e079c1b982fb06fa20c446581690e2a1c5c3b980bf86120b2c17d827901f209dc5a1854d0f6e078432480be83271c5438b87730f3a47dc165863706e60bec407819306120d7c13c8277168615343db81e10c9220820f0c4e91279064e3b98637101e1c543ce91f7059609dc8fb863706e60bec0c984e903c24f3c324814883c30cdc57692bd0419064e8fb8637096249843248711020202420b4c79d23ee0b2caca85df0d0618dc3d4837305f624242b5929d0e9a16dc34f8523032605a435e880103c20c2412795410f9209c20f0c4e901bd064e1b9879d23ee18dc165874d0a4615ac34f85df05f62e4406fd3870da2301200bc79d0d06005c31b91f70f72249440885f30be22454413801d0a4e0c6a00bc0df0506192c3ce86830a06310c4798163002e17c41cc81930f0615bc4bf857d0f5247b4334882709220e9c00e82f31535064e141864b0a061a0c31988cd08020e9c19b85230469005e3ce828313a61964aab80170ca618d447b83551199037e38a80df073a153c8f6868f0d220a342088dec81bf1c543ce86370b0e47dc2b7897f0afa4fb42f8828f104e037c04840758506064c3d0815314e647dc1658075258e0fac0138827039d01d60c9807517de078413c828302a61e8453991f7180e2cdc1b987491192032c5c5803d05e616fc27484eb077e2fe20f0cbef0326300414187a114e647dc59b8adf04f21d244648b8b05e601c20c9c1e706e60bec1be8833112a064c0f081eb03d22b7a0f5c5510f4d07a66068c070e762fba0f0c1e706e60bec1be8833112a3034603860f11ca2fba0c9c28302a505864778b6882a72a145ea8465180d04a6392822a81a728841ba81e71505030e9a7929c814b07a45dc407580ea2fec5f4852f180d00a6069812917d61a0c60181e1002a05845dd93bd0052302c3cd849f15b6268c27484eb17ea04d452580c3104e305c3d9402983c2300c0b08bbb24b620bc46088330fca2254418886d002a034c5408beb08ca1e64094853b005213a42758bf5181e11cc45e8adb02a6047c34587370326164c2628605014a11da0b0cc03002a2a040f480d317d607ac56d81f1181605843ad8ba483e304a4aaa41e19806034c0948beb002a07840c4849f174a302c29d81eb17760cf494b84e909d60d3c49187db17e907ae5f580d3002a127c605853b03122e943848a8103d2146c0f583372989078660181e101a6146c5f58adb0a7a005454081e9023e2ccc1778b8725120d6c1a6828918164d745d241eb83ea04a45f584e909d61bdc5fa41e197760be4599415397760d1456d40d397d630240a98adb01a62eec60184f10a7a4bb2069cc0901a60bf459940d382a62b6c604812917d607846058c030e7622443f1887f06a2034c5d241e198122fac0a98adb180613c4a12415398122fac00a8a81180613c422f8bdf02a60d646018beb044e14ec29283f318164c4c5fe415386b20bea094cbeb05d6045c60181531776496c0f58833112a078456d812918121fb41af8c0a8253078456d82eb1806054c5dd925b105e23044198895002a04a424f8c0a83c30bac60181531776496c41987e5112a07ac08b833717d605fc29e89a30e7613a42758c0917ea0054219832f277a01c408f80d324962ff40c98ba502b64b8466a80a3003a25920a9c37f022f045c56d82eb17d600545408c0303d2054c28d830118122e1c34484f11c9e1a8c60586cd0f3e233c90988951b9e2ff20a9c11715b6300c00a8a8105d62eec92d8465106620bc5e88895118204a40a98c0a825300545408c0303d22fac1a382570fda1c2460481891749045e08b8345177609fc54081e1067e2e9413a8b6b0696302c31f852313b62ccc09484e90dd60534604815f0f1e300c5c38573040a0aaa094c117068a2eec1c3833f174a0d2c60589db0252)) (q (ReplayFast.packedGroup 6 0xae03b830d0a460a04175802b073a0a1c1938551068e061c38384750d16096a015c7a1004e18dc8fb84530de649740da400180ee0a040f680010aaa154401580cb20a230645d3852305d601f690082f7050e061c503832680570004065802a80bf53ec207402b983207b482884cb02660a04015814d00be336409482510d8a1eda015c94102da30640f684cb026601dc000828124ba13f435e84d3005610a4128859504f22cb4124807c8057250492e84e903da414403b80010aaa1a5c291828105d62e9c0828caa80030a0496780e3018a030c1ce80e300ee21bc2238c87032e07b416a81b306ae01d470f930d011e0004140802b09ce2cb408c812f84fa09c2094c1ed065e33e41e8858b00f9038e60c8941073a01dc4e08941073a18dc03b95950fce3fb2061c28106120e7431b807701c6250460c812f08aa18440618fec81c704cc1ce807710de039c171807700ea04cc0f682ab036613f435e82a480ef07b40d280770352356449580e3060a04a438780c5073a09e431b816b13a609842798f5d1b864652094d28d12561eec68588f91b65038e03b81a503da132c3d0856501c6044e3dd8db281c71e8403b870f051501de13c828100ee053427481ed049e068c0b6818d0c7a0d7c102864705d605fc0b380e303fa0b4c2c88249025213cc8ca918307fe06b40898b2a82531f1c1ce40e384aa0e741ff8167060a0a0403b84e906be081419b864705d605fc34b82f7050e0c9c094817501c509560b3824f0c7a081431b8453060a3d7426f91f682cf01dc0a681ed049e068c0b58205034a132c14e87a10dd613ec8fb81ed031a1e8435f835f079a059a03bc1ed049e068c0b6818d040a095459c87a1051647dc6f68109186201da12ac24f0502237c184818d0c7a0d7c0d281ed04f22d0c34b8b9106e209c446e92bd280e07f2102c657034a07b41af824f034618f40c6816d04aa0814aca85fb257a0e741fd84f2840b00f4379925c834b07b40b781a5049e068a07cc2f70d0a0c9a041c2050bd603e40414369870a076a135c38504d6171a09dc9b9099903b6076813a83772df40dd43638cd624da1a8c14b00410a7e14e83dd053d0d3e0798f3c869740241128f8e84b311643da8258868b1a7c34a433f867e1bf420f8ee2868709e43e94341886a0274287433f88321bf219ec79d25e21692096c12d05760ad4861412d9fba04b400142c784d61bd207cc1e701f105e60bc82c6866b0aa47d240e38d0a28fa00ac01501c5007e00a801e82a700540a94129802a04a2069c01501a50cae00a84048263005409840fb802a03ea055c01501550ca600a850281b3005406c4327802a29ca0f1c01503c50c7e00a8af6863b1a0c2c643178d061b4a188c6830ec10c3e3418766861b005424f42ff802a15d217bc0152709020e00a808285eb1a0c282421f802a087a179c015124d0bb6341892483a31a0c0e842e38d06345a163c6830bb90ac600a84a48557005446942a3802a1932150c0151a250a4600a8440850f005447642838d06100213fc6830e69031e34180c684ef00546874271802a0ed206dc01501b509be34183e284cf005444642658d0632b2130c6831aa9097600a8a4484b700541d340b98d0602e212cc0151485095e3418cce846b1a0c5c4422b8d062042113c0152391086e3418a0084131a0c35b42078d06239a102c015074507c634183c683d71a0c1cc41e98d060e5a0f0c6830725077e341836883370054a4a41938d060c5a0c3c0151885060600a938282c71a0c13041618d060962075c01501d500ae341802a827700545364135802a2a1208bc01514a9043600a8a648203005454140f9802a293206fc023045e001206ec2bf21ad033e74f82cb2a1220a476240c98b022532060d0051d16400c11b8f16810f301c5dc837b17f5011e3f5813a8047008c16581348047008c06080dc804703741758047000a03240118ed30466555c1408279049a39ac07c810129f608943628ec912423b2ca108429010e3b3c06f8ecd0ae2086c5b48c0714fe033c3c68a1f04b504067698e6b030e001207cc0051da603e4a7d818681f33b4c36289a51d920b4c4908b9f1d950376513800501923b4c12681871cd5011e0028ed30c9e0a0c023828301830014769864f022d011e5138b3280473b4c7638041000a490442187f706563a5c32780c90b4e03041268e6b008e008c21d40c9800a3a9c0648ec700823b4c32783e881933b4c75380050c9e182407c810d026a040451380df0b72001476680dd1d9203241868e6b22fe3b2a06ed22501b9040600285a70c9e187c45b87f7020104d61588ed4821b00142d386090c3e22dc3fb94fb020347f403140f987fe107c9868e6a819302141c885c30191037e09c82b11daa0c3c06ec68100c5032620f864f046e169c30484270c2622b48d9823d27b6094c185829119063aba060c22d040102fe3d0943324c609e43184075817e0a0403a40bf8596032203ac0c10192177c07c80750a46028c3ce82830d06093c32a82791252123c27081810f5209dc06f80bf012201b402191c92aba036c30e80dd22fa04045fb86c10179038e5d78bb908ca29b205fc0c9049e24a413b8075030213843ce848f018203e4051831d0f6e02fc082897281bf2a9459a8b1713d22c3a064c0f90506037ca02861d0191037e07c80750a46) (q (ReplayFast.packedGroup 6 0x4662824f00bd034603a869700360a0403a87a1060a1bac32c91f72aae28e492e824d049e0ccc0a880d100bd006e0b187a102da1f7caab865923ee11e431a824d081e3a7c2d2821900364a24a31824f25220cca0b6c16d009606f20b6c1630f4205b4631865882db058c261816b8f4209e405f92770d660b2c37c4169859624ba0b1c24f125e01d434b4161938e24ba05cc001028a02e4114414580024a1208dc41f052d046621b855b07ca13f207bc7f31cae307a070d0d321f217b479f409384ea1402032cdb3125e05040a380e10d9219e48f794b502322a7c56b82d90e4203dc049806508ba4a7482882a3088e48d497f40e19b66046c8e280e0825717f45848004823724bc8e7832f01c3059407040f7989a1bd2070cdb3125e13d407b84a11b56038417940f78132148c07b928d12560c140f6835c81ef148c29b83050489038627a87a1013212846d9892f00020c144d5855b02560fac12d40af84a609d4a36823a8153000c15f82cb1e8500ee01d809f05960374001409f807200ec04f90d321aa193c014409f8242027c32d84e7081e1c7c8fb80430f3a48d204fc8730c2e3cd46f6809f10e610d421d827918a24f2460d80f0813f185c32c87a5000621ccaa08121073a2b44628831b030a13a4577403b807203dc9e88045279e168c251871e807300e4125809e807300e408d8e6880733b0c2d68ea500763afc0a2803900060614054808b19e2193c76280af1d81027e07080028077051401d8eb91d86001c9f880af1cd23b042d0864f000600dc0b080230306022c1fa8ea51d76027c30a842907f60ec456881a70d2d058601d8eb9000e16e41de8ead02af0ab4001414580763ae4761841b11d63afc9f88a9880773b0c1cf803b0237000c12780e18576008a01dc03b01c20b2c54c40f7857e000a072cc9b100646cc42088ad074a1a2c5aa40e18c9e3b0201dcab11cd23ae40708ea5007616ac125802301ca188430f91d90e4a15e476280af1d8221ec4f640e5942a3ae2070c03b03f1029e053855f13e102de2a08090816b115c19840b380221e6c882409d80220c4a04bc30d158a027418684e901320cdc00892970a46121c04b832a813b0c3456c40998022055c05980970132004449c80b30ea61e6c0ab80b7126e05140a5851b0dea007405a842d013a143407481b8816b146c05a86f4816f0044379892e8167004449c8de1060a02cc6d940b588a2133204cc0110f360c34549409785da1f9a008c2cb00220c1c04c81550022025c43a851a812f1dd4008816b295900460088175099900460ba809902d61a443cd81e100221bac43a85850e2e02d405b8179012e098c99140b79112038205ac01103c216140ba868f0d221bd40748d0d111208d2008c1e1013200443f8815480231a443a087170e2a02d4008948b0e261a44a458175013205ac07b80b7039216ec74e94fb063e2afa008c011263102d69318305037607843cd871724c60c143de809924ba4bdc34881610e8205d44f385f50b5e046c05a40e19d3e16ea05ac16b01ee02dc3cd87510a961a9c0bb80b508762b4204cc0e5009605b43f380e502da161438a93d102d602640b48d38813303940b685850e2a1a4436b816327a205ac3cd80e10132213c14a843a82db1a443478193051a1332072c17102da05c43478691051a03920b8c691076e0b2c0b887f10e2e1d0405b816b01ee1b8c183854b127e1a9c20a8197067601d421d419781ee05ac05b82cb02e21fc438b87410dc60c1c2a5893f0932112c3278ac082e31a441db816b0d221a3c28b8a4b02e203dc99c8103089105c63718de682d71a3c348817102d505cea9384b72a3905b61658c6282d71cfc3a5851b0dea07441378243027503de07b874b0d2205ac3cd81990ad61abc3f887850d1e05cc09b40f782d61e6c0cc816d0f0a03dc05b816b0f3606643f8856b0d6216143a88103004a055400181972ac20ab48459087033613243569084833730e461b852b15d5065e05b816b0f3606643f8856b0d62161449181550d1e1a440cb8dc50a3a2f241e181ab13c106663478691051a064ca7c41978d620fc40f441758d1e1a440b8c28d0f721f9a0b6c28105e505ae17981eb2aad059e0f694d482a704cc31141298f2213ba062c77b0189045621594fa81d718dc30640a583ce0292057c7bb015d038e14091ac819712cc78140c58ed6120a061c337122d01de17581ed03664bdc1df8b39026615542a8877d11be062400e84d080df00043dd81ed0bfa483418280210d761bbc3e0806f03661a34266406f982e10cc11380cb00de1cf40748643037100ae2dd80018176023c015807700020a0406188df0aa60d4c274852305d6290400a81530daa2e8a061c00100ee02ec1ce86370aae203c047802b0502132c50688de817700ac03b85550002154404783370a460a041758a4111be13a42df8cab06a60b345dc80bb1779023e0f680770002066432e82f111460534015819f05020d4c1af84cb011e03a45a180c30aa22e44399820a81870534015800109960d4c03b81991146023c0748b4306be07b432e82f10dc60a0417586971722124c1d082b0811f00040f680770332197411388a304f203aa015c077000206640f6802b1146045413c80270335000603b800103421e840f6808f055600f41138941051605c4501408f8002) (ReplayFast.packedGroup 6 0x27fc21a843b10a633246624067807a009c2658067037628e420786590fce289c3d28327068e0a1a033c03d004e132c00d8e9f081e18dc8fb87e70f4a2c2c374808c80bf009c265803d001247dc3d28b0b0c6e1f9c0dd83ff006a175c662804513fe357201ec027099605a2013c281007a009c6f6403f801200d405c402d968a3052013c027081e0a1c17c86390eea00f43d0803f00be0c9c1a3802d061601c405a8067044e1b8c4ef88c901b62e6440593fa80cf103c31c877500120ffc00d864700ce092c03b871d1dfe06fc3048f61236622b46b44077881e18e43ba801b040624442a1803901e60362038c6390eea00d4a5b835300cf289c48894fa805b017c01e8027081e0a1c193834700ce0d8401a8009007e0be43c68377105e230412580b9006a05fc01382870f1a103c31c8775007a1e8400483ff0036191c291819d0aa200b443581870e3a3bfc0df870723a6022a033c63900360944a4e822701bd017e013840f050e0be431986350eea1dec01e8009197250a40088099090a047404b82830166020c19b84e9029a148c0c38375252e01c4221882d17520a249ba4047aad238fa01fc1cb004e18cc004801b03820d04143840f0c6a1dd401e801d086e0a0c6638327031a14540bd8347178a16d406f403d8caa009c2f885f3007e1e8414380470afa07c411586dd059600f4035846e807b009c143803f008e0b2c00d803d0012094403b831c808f0b2c207801b007a17cc3d0800907fe191c0b582f5019e3a8430085a90c3e22d43e782f9125e203401c824b247e214201fc03f0de61b6c02580ad032100fe2f987a1007e09e46fd85a4807f17c42f9878303e21b6c10386f305da00fc4a18279008d00fe36d87a10012006c1b640278f4218dc8fb85f10be602dc2be81f1007e017c01380b7007e1e848fb85f10be618dc2be81f10456086c3d092cb001e303c4334027816e18dc013403f8c6e02dc01f8027804e114a01fc6370f4200248fb801b086a0fb40ef8671016e086c2f885f30afa07c42b1843b0dba390c6078d2f00ce02c401f40b780361e8400491f7007a17cc2f88637017e0bb43c180c703e202dc21a809107da07640dd894304260b9205bc0b7017f1e8400491f7059617cc35482f507da073a05bc7a123ee17c42f986370f0607c406382ed0596006c01e92cb001e209c447886708a5017e29692ca802b006c323871d1dfe06fc2d6811b1585002600484e900be4bdc00a82c88013005400d80b71e9e02fc004801505fd02fe00a80b700361cb205bc0b705022ebc1758bcf07e64e1a05bc015016e321c1ce40b78036005402f80b71362024442493ed0502194417d401580be03ac00a811518a200540ec839c802b03ac02f80151d3e139a00ac27901d6005427480bf0cce2e4200ac0eb01ee0054424892e81ef0e748fb80eb073a017c0488c51002a18dc00d87a10f4a1e7422981cd05f655044a089f8802b0484314833700be139c00a80f704190486075854501d60e7402f863700120522075c39d0c6e03ac6f6839d01d6017c31b828109ce555c3f384cb0002096406f872b0c6e31441698453039a115a07bc01b0faa08bc19f40eb873a18dc00d8281000203dc075822b1b2d03de9f6865709ce03dc3dd82eb00d209c207bc39d04f21d2400082810106005427395950f76177c1758637003613a40908561025e1a7c950825901ed04be2b581af07b2111c591851326850486aca87bb00be178c283812e822b4fb4048410f8bb24bca051c01b0c8e3cdc0eb8f3e80eb30fc011405f8036017c022807501465504140828f05f5028e0878075073a18dc18d80750146000c036803b09d22f2425e828115dd043e03a839d0c6e0a3c01a805f008a1b8c08a8143024220245e484fd09ae058c10a810f18a233720b1c7450abd048608a8bc9073a18dc147803500be011427e84d709a620842ac855f0f3a203c247411580ea01b4051808f1791028e14782811619023e236803a80eb0e7431b801b00ea00f46f6407580ea023c0518bd3050201d45d782eb270e13c45e440a380ea2f3a047c07507e62f3a03ac01b00be01147a7814d00be0114113801b00ea00f4aca87bb07f615843eb82710a0e412a03ac39d0c6e00d402f8045003615843f3855e80bf020402c8053057900fe00d8250806b0004090401b80be00d400d80430102016443980750146191c38f832705ee060408a82eb029a228c140808f02b60a1c04181630f76093c1268dc110661f940b883291c460d240c3952f00c654746a99439007e05cc6bf8aa882e3006c021931882c7006c1278139022a006c02f804305d61c7c0acc07304b504560b180358036010c127828100be0a1c03a83270e3e21cc1a38035029a0454165826c80bf0a6c00d40358086093c09c80630e3e21cc03282cb02e6096a00dc24f04f20a0401a801b049a017c3a4815924ee0b4c3dd80750c8e01bc1828181198a07dc17b86851556008c89584dd20e9056603a8326806b0a04127801b00be01bc02f95770036017c3dd815900ea33140118647049a00d49aa910902db0a8496f40359bb6404c01a9036803f0eec00f8bbe81a3269c4d4405f803600041408075198a006c140824f00be0c2416180d10c8e018c01180050b4e1d540b68d3d1b6505b615f904680bf006c14080750f420c146f691f71472)))) (q (q (ReplayFast.packedGroup 6 0x2400d801309960b6c00a81f706861a5200ac27900260a0400480bb0002009c26582d305d6006419b8f5d2aae00543ce836108ae32d40e6853700f90056aab801900260a040008f5d001202ec01384cb05a60bac19b801b0b4a47dc32c80610c6600541b08457196a331c1e4807c802b009c17b8281050e1e4c000820300320cdc00b80d880270a0400c8015006a004c1b082790002092c01280270012006c00f81f70caa00dc3e9929108ad007e009827900023d7400f40378b8e0c8c0c58a0a802709e40008013147249dc3f34013802609e400c835500023d740138674804b09e40124035804e059a012c0011eba1e7432b801f802a004c2748019004e0bec00f803901460d4c02a80f30155007e01382fb0072028c079821f022d005600984e90002006419b80270012006c11380350dc601742d18015010600943ce836104f24f247ae8501232248e440584350876036c1f5852305f6007c3ee804101f5009600c80010dc6277c13c86c2802b277c3d2827b0d85004e000802702aa1b8c02e85a313be09e490c8f5d0cce14042bf858b18e6307418d825a8003000400981550002004c048839f002a0a0401389d322fa2c2c01d8e9f081e18dc3f3955700320cdc27480250a4601da012c40f0012006c2cd803f04ba14e41a74015803200040098091002a009c2db828112022c2a00ac091002a02441cf803b0036191c750867f049616b408d8850802b0e7c01d801b022e03cc05440138002009c3718013002a342c012805f059600f4a7640258502009c17d4015804e0a040008a9d00260004013801529ce009200ac001002a148c140801300320cdc2748076802b01b401d839f0012006c21d401380da000400c800907fe006c32380670362159c1258463006e0054009803a802b019c000801510d2118c140802716160ae4938917d163e128a033c0150502009c69a805f804e342c3718001004a012c01e84fc80834a5c033403da4e21f0a00ac28100da000400c84e9007a00ec1cf80150bbe09e402086370636157404780bc8083002400d843b086a009c68584e90dc638745c88945268900561258014807b0a040138d34802b159c036800907fe191c01d80410027211c0db4001850200040138d0b09960064004801b002a0d5401e87390026195440792cb087500f600087bb004e132c00c877b0d7a0b5c95087af0629005601384cb000201bc04181330f7656542ef82eb00320cdc00483ff0036191c1b0803d003e00544c28435087610f431b83d507d6148c02f869f0d7a0b5c10484570b3e056c0e6845319b234ec3b183a91076216c235806701a620c441988cb10561e1c9728bfe80cf263c5da81291779017e01384cb000201bc00c813306c2261434a403d804e132c00c8133000201bc1b0898501fa17ea00ac02709960064099800100de0d844c280830bbe0bac19b828705ee03e43c983791062232c1a286ca8003000401e802709960064004801b02660a044e9955704960ba404b8015011a01c421b806b11c225e41b0806703160a6431b83ed00be0982038c027077600242148071050e0ca40338017023e071a046c0970032092c140803d05d6002495e85230119025e01384cb0266274c1748247012d005601e8019004e132c12582eb0502020c09989d305d20a2400a80270776006419b8b35022e2c5ca51801710620b0400f408d804e0eec046801500162cd408b8b170d0a005c00f4097804e002400c9251257902360138019066e022ca73807681170afc01640779662221458b4071aaae009c004801b0c6e13cc3f3811925ed01ae0138019099604cc4e982e9048e555c1408279007a002400d843723da0d84190806707d6111c1ec8b750a6e03bc5c88b5922dd019e20780f90059017e1d78b4a807b006c004822704f2006401384cb006a1b8c0a089d305d200f406d86370fce039c1789234807b0a040a3800903fa2274451866f06c20b140be40198012006c033803d0c6e1f9c02f8019027248d200cc067007a18dc3f391f70f4a006402f8cc5000a006ca7d802304ee044201ec0672aae274c00c803d0012006c09982e904a201ac3f384a71476174c381406b8502017c207802705ee00640338327198a1a1434b951e80bf00d402f4019803201ac6d9401980ce009c34b95570012006c3ce833d1476003c00c854f2632280a035c0672aae00f4013800905a601ac03882f7081e566417e86971476153c3ee80f080e3009c31b87e70d2d01ae01e82d3125d019e0338c510012006c01380670c92173c95d843507aa195c32a803d04a20a0413c9421027e01c4048856900de3314011806b05ae331409880f31e5901ae0358b2c80e3002401380670b9e1954324801b086a09e41289421027e390c21d803506ce37fa033c02700ce17ec2e686350b6e07dc685803d00e21bfc5a691a880e30a0432b82cb004e019c2fd86350b6e07dc9e78d0b2b2a00f403882f7081e0a1c1938685068e18aa038c0090036095c22983eb03a60c3c128406780ce1954004801b086a031437f8c9080cf002400d843504a209e4a10806702de2502033c027007a195414082fb0012006c21a827904a2508432b82cb08763314520855b0ad2432202fc01b16ae051201ec0270996002400d803d00ce01b4113803500be0a042078b0b04f2094404f93c9073e) (q (ReplayFast.packedGroup 6 0x11c00182ad00da0104047803b0002005c12980430496014c06490611c4a3caa029c04300621b8c023806d007601040478003057e0ab4000824b00a6080c15d8091118a475c06c80290c9e02c2029c1b10ace128c42c808d26b2518a020c0470dc600c400080450086000c15d82bf055a01044ff84a310b22e6408188c90d2d01060a1801700da017430b8269063207244058041087600f2020c01704d2080c27480910a46212c192938701b2010440f85850f3632240c8404780020be404840318062000400b86e300a60c1402382410539014e0188001029a011469e805500ca02e40294055800200c437180170086518c48287bf0d2d014e1758158808f0c140134031800205040a3814d05d6010c0188d1b008e19f4165805b05d2075402c869f0466094419b80550122034c41888cb002e01641198d0d0052019c129805308c208fc5f0405b828e05340188d1b008e000402e80ed083a1a5a02cc05904962d94112805b0576020a02dc0630552021202ccb6101e208940f2405586961f64a4040539936200c3e7841f0c75011e0a3814d1a3607fc000801704a6010c0228bc105d6024403280730ec614c412583ab197620e430491b3193608f4044806d00aa019c0148b3f01ea02b2018c1ff0002005c1298043008a2f040a682eb012201b418486bf006201940b280730ec614c446e824b1976182401483ab0f2e512441c883f106246cc43e8819193608ec11e84f70112523c07a810c8063000418480110596010c0188693000202e400f4031802e07241288b65048208945d3890e800307d4018814d06020dfc0718029000205745b282752792193c3ec400180620c1c1bf82eb008a0594039800080631b8c01885df044a08b400182bf055a014c023807b2069011e02986e30126367c9454031808e000c15d82bf055a016484682cb006101663718059018a00d49244059800a43ec1a69462808f1b8c11082b3054e0ad40fd806305960e147c68fad0c2e09ac3614045808a04e403685a300320e7c1bf803b045a08840594045827201141cf806d012202042d1805b00b2005c06b82f90076051c04f8047061103c6807822520c9036611887fd00c102ae9c5801e814f029c15d8cbe814f0cd4031408581f22d92041c2ad203501861ba94490105010e036824f00c203140148043014e08943278084814f03140784043849e018406288730086159c05580a680c3005c439861d00b2018405fc643003d010e1168043049e0acc002405384ea00ba021c04300a602fa053c06d007617fc05380bf8036007c9c58e27002d029e81890db082e2bc421e801e810b093c05380852a5d029e127887300460aec747408585763e3a035c81500d6093c19b8275014e03ec125808d010a0e0c0109501114e196c05f81f2814f00bc9e4406b869a56143d1827507063a7c34c840d014e01ac079830301b20862079c6d70cc25412053ce9f0a7e029a05fd58502fe093c1c18629017e007a04dc03901e6026a07dc6c7036101c67c682231d19015e00b8afd06b2015c175801516da2acc0388b6913d62d9a07cc2251efd01c65b685e50051017e6d991cf018d015e02b82cb002e07d4017819100be053c4478e07112e1d6c685405f925e0d34133405780be01c407c80172aaa2db41b28b5b16de015c5ae40f9802e07d457e87a30a36389c01092630496282c0d8865b0ace363441c91b3193602360db822d04424052038c0172aaa0d6457e80710eb62d9c5ad8b6f1566063c5ae407189d2005caaa835915fa2d6c5b68b6916de2acc177942480bf005c017c1332aaa057c08387cd0dc600bc979810f06d2146c0b0402f83ea45f40a9876b069a0e2a013c08d002d006616581010152009c02f93cf003201c404883470046018c67e89b7057e16b431580fe8033041400d80fb0dba1bbc00c85b7005e03e2082c01b01f6006402f93cf1b66005401781268203006c07d805f0132093c12580fd8176007a07dc01907c103e669981da804f00642db82cb004d00662db8019004a012c49781910b16172c07c83230f06006a07cc5cd03861d3a013c0e30036009c18840f7842e0802078c00503ea05345b2815d02c9032e06582bf1d1d03be1968d7481db21cc075c1c9002d003e70f8747263216e4305827f078a003c39393430c860f3a073c2b500c5036e0fd8d0081b315fc2c485d10baa176418b891c818f059408240c58a36006a05fc021246902f60e9864105cd02ee686807c81731cf400b40b792d2106420f84ac81633d04001806d007627d415d90c7107246cc1258481057e41bc2b380cb0192021405b830b069a02c411c40b782064f8416e91d70cc60d8205ac24b125d02ce81882b51f19025604a8fde815302a460340b184a6005a054c0a9026902b62f281008157193c01440a988d200a2000c0010255028e0008350813f0004092409780020b1a048c00101d90236000813a80530004014402f800200ba010c0010041020e00081e280fb0004380407780022cca038c001052501ae000829080cf0004a4b4061800217d202fc0010671015600083ac808300044a9403f80022b7201ec001086500de00083de806b00041cd40278002305a012c0012419007e00084cc803700042fe4019800217e200bc0010de9005600086ba802700042dd400985a60a7a000c001004e) (ReplayFast.packedGroup 6 0x22005c24b001e1eec00c807d04a60ffc001803b0ec632ec298800b01ca0abc783400f87fe092c03e800f005609cc013802d06fe024419b82eb00525124419882b0006000421a83d5077e0044054802906c214d4098846915b24b9c5fd4027849601f40158273001e0dfc1ff8003061203448e284cf0d7a190c013800111be0cdc014843b086a14fc291880f07aa04c40528469015230143428086805b303c013c041004d0046008807e8057092c055807c801f092c03e83ff004e35ac007843a804f094c12580030002065459f8217197614c41178d7302160fdc304802b0fde1c948d980ae801f1bac0074025804a000c25d9082803f000c0c882cb003d00961538156800b000c012800505523cbc84e85ed216500960018769004a4b7c61382a91e4617b4822402580060114154901c8013000c5b280070ed2000c00482bb01a90026001890e800f000c000802305760aa473d40038012000c00385b9049e012a003c009000600641278165000a010c67e864f00ed000e0128003125e002400c8217000600040b28023000a018c15f8ddb0ada411c912910e8007001c004837f0005001e00380258cde0024006c9c900224cea003c0090032001c00b81c9000205940318023000a0afc3b49046800f001c1258017001a009416980bb001200640008027005a103a013c0070496005c006802505a602ec0048019057e00cc20740258012006400091cf0612524c51b802102124bdc00e851d03da035cabf8537244a186c15f80c0801b092c00b8253001200640038217000201648c18037058600345d68025057e30547bc905d20fa013c0914025806600d2006c0012306006401282bf005a01dc07b80a30fde2cd48d9919f0bc200c4006820f004d00960009183003200cc03b80f701461fbc59a91b3233e1784012820f1f1e326c7be403781460c2201acf191f1a1ca46a340318002032ca3c905e804f326c80b40258002369c3fd8f04801b00046d387fb1e4d001e00480038032000400380db03f6000c15f8f43046e43ea004c0250012003401b8026801b003400482cb000205940328062804b002400d800d001205a418282cb00be317c2104009804a00fc0068275012200c401a80091a7a062404c8cb70087000406f40358062003400094fb057600ce000805c806300fc13a80252a020034000803102a2010c18491cf0d7e02644ad8023000a00cc6ed80ff190201242de821d056e00d2021c031007e09d4012950105860b4c1828053000200340a8803f24ba010c5158697008e1efcaa440438002102410087ef233e317c0218034806300fc13a802505d6003427480310612473c04c86eb018e00ac1424031804a052c01f82d300a619bc028803080a700fc00680551456031a012c00d004900fe006802700c2005c01f82cb00cd00fe006802700c2014c000803f05760174006802700c2014ca80803f057605b402d403f802e018c002811f002a0d6401f40678602017a030c027002e0e24006800100c20b2c0b2842100c6317c032c2bf0c5501860138017071200340009501006a0aec02d8c5f00bb01c4117887880b700047c28ddb1d0100d6000802329f6317c01a40558002059421094fb18bd014e42682d30142031c025cc7301325172023c0631c12047c88180cd2231010e15d80431fbd0116000862480873e143fd8e80806b376c81b4027801a24bc16580258002009c01c8003057642e40028a2719da265c24084ab097a0ffc2b690bf025a42f424490ba801b00941bf824f0496003469e80fc801b00941bf8017001a00d451b80bf0fe100d618280258002055400681031c3e093c012800d009619bc91c81030cfa000401a80cf0496010c1c183850e1a0b7416f81dd017a01ac4e340438002150c04882f9007208bc87c875d20d900d6006802502064b7c01480a92a82186415a84191e350096127800d0096010c02384b501c10036127805306fe015401a8025002e092c006805b04a6088c022803784be00da022c04500162b1c7828f8f01ca3df2022c2bf1e4e417c3ae9016806b00a4029837f00aa0bac19b8289008a016c01a822f00d2088c00b809104965124418881900ba2134169922504d207bc5c1936b17c90176000802d057e3e3202dc001027a005c125825300c1011602980550002016402d8045045e0172022c05518be011496f405b80020cfc5d6805b25bd018600080cb1b4e235441c91b3193639e415f8eaa80bb022c038405b805a089415f8e7680ab014c02a805c80b30dfc02d405586fe01541178223002e0254167805880bb014c02a805d001a02543b48059109a2bfa006c37f05d60cdc00d8091060a01bc03093c100190176029837f00aa009404a876900b2016e04b8d3d11521f8202cd04f057e3e1202ac0011d020afc7724035806a317a029c001000e07ec00180db057e03747a1824b0eba41c2023c00101dd01162b08f4f16ee02da021c0290c9e435415a8fe08083182c008891880770afc45940358bee17b4108400d8512473c607800d160e4dac5a0402f805e25da018cd0d081d009e15980e6803f131c64240018026000404882f9008a00ec00d803d008610ec01a82cb0bbe005c018806d032224bc05a8165004e007c0e288c901d2212c10180d8807700c40238001002e010c00182bb007607244ff403b8062))) (q (ReplayFast.packedGroup 3 0x2c1a6835b04ea00ba005c1170052006400082fb0135002600c800300020074010809d045207041c1819108ae0d8c006400580160ffc0018001001200143dd80e302ca2aac03a80eb25be088c17040058016003c04c80a900120944000801504ea072412093c30009003e004800b000f0ffc00d8006800b010c0028022800f000c0538b650806001a004c00b003200240074011800e0064001822f16c9003e005800704a2000c00782750392090c132859f0b72376c0b282e0801f002c003801900520bac001800100ae005c3168b650b4e08bc6b98117166a1fd40af87c500f203fc581804d0d460b42004c0150392) (q (ReplayFast.packedGroup 1 0x16000824f002600440034001800a0024000801e8013002400283ff25be0092004c005000604dc002801f000200240054001800208b411780388017) (ReplayFast.packedGroup 0 0xf40018001049e04dc0008005060e093c04c8013049a000c06181130085)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34745 : (runProg 6 (evenMask 217) (s34745,get4 s34745 0) p34745).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1_H4_R1.H1 := by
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
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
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
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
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
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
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
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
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
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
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
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z923 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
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
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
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
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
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
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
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
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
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
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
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
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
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
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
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
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2980 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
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
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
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
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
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
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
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
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3345 := (m.bitC 2 3 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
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
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z3895 := (m.poolC true [7] [16, 32] 1 0 (by decide))
  have Z3903 := (m.poolC true [13] [16, 32] 1 0 (by decide))
  have Z3907 := (m.poolC true [19] [16, 32] 1 0 (by decide))
  have Z3927 := (m.poolC true [28] [16, 32] 1 0 (by decide))
  have Z3939 := (m.poolC true [37] [16, 32] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4226 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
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
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5902 := (m.poolC false [24] [30, 46] 0 1 (by decide))
  have Z5906 := (m.poolC false [27] [30, 46] 0 1 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5938 := (m.poolC false [45] [30, 46] 0 1 (by decide))
  have Z5947 := (m.poolC false [53] [30, 46] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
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
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6111 := (m.poolC false [9, 20] [46] 0 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6121 := (m.poolC false [9, 27] [30] 0 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6165 := (m.poolC false [9, 57] [30] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6243 := (m.poolC false [18, 24] [46] 0 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6491 := (m.poolC false [27, 57] [46] 0 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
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
  have Z7294 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [18, 24, 43] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [18, 29, 40] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [24, 27, 40] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [24, 34, 43] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [24, 36, 43] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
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
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h18 h26 h36 h40 h74 h76 h82 h84 h86 h88 h100 h104 h106 h112 h118
  have u18 := posOk (f:=f) (i:=18) ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mpr h18)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u24 := (R u88 Z1182 88)
  have u90 := (R u26 Z1288 26)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u17 := (R u49 (R u18 (R u1 Z821 1) 18) 49)
  have good : Claims4 f s34745 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3519,(R Z7166 u74 74),(R u1 Z3 1)⟩,⟨(R (R u18 (R Z887 u17 17) 18) u22 22),Z4618,(R (R u18 (R Z887 u17 17) 18) u22 22),(R (R u18 (R Z887 u17 17) 18) u22 22)⟩,⟨(R u40 Z1925 40),(R (R Z5782 u36 36) u100 100),(R u40 Z1925 40),(R u40 Z1925 40)⟩,⟨Z2700,Z6599,Z2700,Z2700⟩⟩,⟨⟨(R (R Z190 u84 84) u100 100),Z3735,Z7567,(R (R Z190 u84 84) u100 100)⟩,⟨(R u88 (R u86 Z1223 86) 88),(R (R Z4865 u36 36) u100 100),(R u88 (R u86 Z1223 86) 88),(R u88 (R u86 Z1223 86) 88)⟩,⟨Z2104,Z5992,Z2104,Z2104⟩,⟨(R u26 Z2972 26),(R Z6738 u74 74),(R u26 Z2972 26),(R u26 Z2972 26)⟩⟩,⟨⟨(R u88 Z396 88),Z4002,Z7691,(R u88 Z396 88)⟩,⟨(R u76 Z1426 76),(R Z5236 u84 84),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨Z2300,(R Z6130 u74 74),Z2300,Z2300⟩,⟨Z3124,Z6882,Z3124,Z3124⟩⟩,⟨⟨Z682,Z4360,Z682,Z682⟩,⟨Z1645,(R (R Z5609 u36 36) u100 100),Z1645,Z1645⟩,⟨(R u113 Z2526 113),Z6448,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u127 Z3260 127),(R Z7056 u74 74),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3589,Z7327,(R u65 Z28 65)⟩,⟨(R u18 Z972 18),Z4676,(R u18 Z972 18),(R u18 Z972 18)⟩,⟨Z1941,(R Z5813 u112 112),Z1941,Z1941⟩,⟨(R Z2777 u22 22),Z6656,(R Z2777 u22 22),(R Z2777 u22 22)⟩⟩,⟨⟨Z244,Z3774,Z7600,Z244⟩,⟨(R Z1285 u90 90),(R Z5061 u84 84),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2140,(R Z6024 u118 118),Z2140,Z2140⟩,⟨(R u63 Z3024 63),(R Z6777 u118 118),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u26 Z479 26),Z4042,Z7724,(R u26 Z479 26)⟩,⟨Z1479,(R Z5265 u84 84),Z1479,Z1479⟩,⟨Z2347,(R (R Z6163 u74 74) u118 118),Z2347,Z2347⟩,⟨(R u127 Z3166 127),Z6920,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R Z718 u74 74),(R (R Z4474 u36 36) u100 100),(R Z718 u74 74),(R Z718 u74 74)⟩,⟨Z1729,(R (R (R Z5665 u36 36) u100 100) u106 106),Z1729,Z1729⟩,⟨(R u49 Z2542 49),(R Z6486 u118 118),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u127 Z3295 127),(R Z7095 u74 74),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z45 1) 18),Z3639,Z7349,(R u18 (R u1 Z45 1) 18)⟩,⟨(R u86 Z1051 86),Z4732,(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨(R u40 Z1983 40),(R Z5846 u106 106),(R u40 Z1983 40),(R u40 Z1983 40)⟩,⟨(R u127 Z2850 127),Z6686,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨Z288,Z3837,Z7638,Z288⟩,⟨(R u26 Z1311 26),Z5135,(R u26 Z1311 26),(R u26 Z1311 26)⟩,⟨Z2156,Z6070,Z2156,Z2156⟩,⟨Z3079,Z6826,Z3079,Z3079⟩⟩,⟨⟨(R u76 Z599 76),Z4170,Z7760,(R u76 Z599 76)⟩,⟨(R u26 Z1507 26),(R (R Z5292 u84 84) u106 106),(R u26 Z1507 26),(R u26 Z1507 26)⟩,⟨Z2363,Z6272,Z2363,Z2363⟩,⟨Z3210,(R Z6980 u118 118),Z3210,Z3210⟩⟩,⟨⟨(R u79 Z742 79),(R Z4526 u106 106),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R Z1788 u36 36),Z5723,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u49 Z2596 49),Z6530,(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3352,(R Z7115 u74 74),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3694,Z7411,(R u65 Z126 65)⟩,⟨(R Z1154 u24 24),(R (R Z4803 u36 36) u100 100),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R u40 Z2040 40),(R Z5947 u118 118),(R u40 Z2040 40),(R u40 Z2040 40)⟩,⟨(R u49 Z2926 49),(R Z6711 u118 118),(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨(R u79 Z335 79),Z3879,(R Z7665 u118 118),(R u79 Z335 79)⟩,⟨Z1388,(R Z5158 u106 106),Z1388,Z1388⟩,⟨Z2237,Z6100,Z2237,Z2237⟩,⟨Z3108,Z6845,Z3108,Z3108⟩⟩,⟨⟨(R u15 Z621 15),(R (R (R Z4216 u36 36) u84 84) u100 100),(R Z7835 u118 118),(R u15 Z621 15)⟩,⟨(R Z1549 u90 90),Z5455,(R Z1549 u90 90),(R Z1549 u90 90)⟩,⟨Z2401,Z6340,Z2401,Z2401⟩,⟨(R u63 Z3238 63),Z7012,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u15 Z760 15),(R (R (R Z4574 u36 36) u100 100) u112 112),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1892,(R (R Z5766 u36 36) u100 100),Z1892,Z1892⟩,⟨Z2652,(R Z6562 u118 118),Z2652,Z2652⟩,⟨Z3451,(R (R Z7135 u74 74) u118 118),Z3451,Z3451⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3539,(R (R Z7170 u74 74) u118 118),(R u1 Z9 1)⟩,⟨Z924,Z4632,Z924,Z924⟩,⟨Z1929,(R (R Z5786 u36 36) u100 100),Z1929,Z1929⟩,⟨(R u49 Z2707 49),Z6612,(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R u1 Z206 1),Z3745,Z7573,(R u1 Z206 1)⟩,⟨Z1235,Z4875,Z1235,Z1235⟩,⟨Z2109,Z5999,Z2109,Z2109⟩,⟨(R u26 Z2981 26),(R Z6743 u74 74),(R u26 Z2981 26),(R u26 Z2981 26)⟩⟩,⟨⟨(R u1 Z415 1),(R (R Z4010 u36 36) u100 100),(R Z7695 u118 118),(R u1 Z415 1)⟩,⟨(R (R Z1442 u84 84) u90 90),(R (R Z5243 u84 84) u112 112),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨Z2327,(R Z6140 u74 74),Z2327,Z2327⟩,⟨(R u63 Z3128 63),(R Z6889 u74 74),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z691,(R (R Z4432 u36 36) u100 100),Z691,Z691⟩,⟨(R u88 Z1650 88),(R (R Z5615 u36 36) u100 100),(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R u113 Z2530 113),Z6456,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u63 Z3266 63),(R Z7063 u74 74),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3596,Z7332,(R u65 Z32 65)⟩,⟨Z980,(R Z4694 u112 112),Z980,Z980⟩,⟨Z1955,(R (R Z5819 u106 106) u112 112),Z1955,Z1955⟩,⟨(R u63 Z2811 63),(R Z6668 u118 118),(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨Z269,Z3799,Z7622,Z269⟩,⟨(R u26 (R u18 Z1293 18) 26),(R (R Z5066 u84 84) u106 106),(R u26 (R u18 Z1293 18) 26),(R u26 (R u18 Z1293 18) 26)⟩,⟨Z2144,(R Z6030 u74 74),Z2144,Z2144⟩,⟨(R u63 Z3036 63),Z6790,(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u15 Z525 15),Z4138,Z7731,(R u15 Z525 15)⟩,⟨Z1491,(R (R (R Z5269 u36 36) u84 84) u100 100),Z1491,Z1491⟩,⟨Z2351,(R Z6167 u74 74),Z2351,Z2351⟩,⟨Z3188,Z6935,Z3188,Z3188⟩⟩,⟨⟨(R Z722 u74 74),Z4484,(R Z722 u74 74),(R Z722 u74 74)⟩,⟨(R Z1735 u36 36),(R (R Z5689 u106 106) u112 112),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u49 Z2546 49),Z6492,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3317,(R Z7101 u74 74),Z3317,Z3317⟩⟩⟩,⟨⟨⟨Z88,Z3645,Z7356,Z88⟩,⟨Z1075,(R Z4761 u106 106),Z1075,Z1075⟩,⟨Z2019,(R Z5853 u112 112),Z2019,Z2019⟩,⟨Z2860,Z6692,Z2860,Z2860⟩⟩,⟨⟨(R u86 Z292 86),Z3858,Z7642,(R u86 Z292 86)⟩,⟨Z1356,(R Z5141 u106 106),Z1356,Z1356⟩,⟨Z2191,Z6083,Z2191,Z2191⟩,⟨Z3092,Z6830,Z3092,Z3092⟩⟩,⟨⟨(R u76 Z609 76),Z4178,(R Z7764 u118 118),(R u76 Z609 76)⟩,⟨Z1516,(R (R Z5296 u84 84) u106 106),Z1516,Z1516⟩,⟨Z2367,(R Z6288 u118 118),Z2367,Z2367⟩,⟨Z3219,Z6989,Z3219,Z3219⟩⟩,⟨⟨(R u79 Z746 79),(R Z4539 u112 112),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1810,(R (R (R Z5754 u36 36) u100 100) u106 106),Z1810,Z1810⟩,⟨(R u49 Z2610 49),Z6536,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3372,(R Z7119 u74 74),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3701,Z7429,(R u65 Z130 65)⟩,⟨(R u88 Z1161 88),(R Z4831 u106 106),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨(R u40 Z2050 40),(R Z5959 u74 74),(R u40 Z2050 40),(R u40 Z2050 40)⟩,⟨(R u113 Z2940 113),Z6719,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u79 Z346 79),Z3883,Z7675,(R u79 Z346 79)⟩,⟨Z1393,(R Z5165 u106 106),Z1393,Z1393⟩,⟨Z2242,(R Z6111 u74 74),Z2242,Z2242⟩,⟨Z3112,Z6855,Z3112,Z3112⟩⟩,⟨⟨(R u15 Z634 15),(R Z4234 u84 84),Z7841,(R u15 Z634 15)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R (R Z5469 u36 36) u100 100) u112 112),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6404,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3248 127),Z7024,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u15 Z767 15),(R (R Z4582 u36 36) u100 100),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1897,(R (R (R (R Z5770 u36 36) u100 100) u106 106) u112 112),Z1897,Z1897⟩,⟨Z2669,Z6567,Z2669,Z2669⟩,⟨Z3460,(R Z7146 u74 74),Z3460,Z3460⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3563,Z7295,(R u65 Z20 65)⟩,⟨(R Z940 u17 17),(R Z4652 u106 106),(R Z940 u17 17),(R Z940 u17 17)⟩,⟨Z1933,(R Z5797 u106 106),Z1933,Z1933⟩,⟨(R u113 Z2743 113),Z6619,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u65 Z225 65),Z3759,Z7577,(R u65 Z225 65)⟩,⟨(R u26 Z1242 26),(R (R Z4885 u106 106) u112 112),(R u26 Z1242 26),(R u26 Z1242 26)⟩,⟨(R Z2130 u106 106),Z6011,(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨Z3002,(R Z6747 u74 74),Z3002,Z3002⟩⟩,⟨⟨(R u65 Z446 65),Z4020,Z7708,(R u65 Z446 65)⟩,⟨Z1456,(R Z5249 u84 84),Z1456,Z1456⟩,⟨Z2331,(R Z6150 u74 74),Z2331,Z2331⟩,⟨(R u127 Z3151 127),(R Z6893 u74 74),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z695,(R Z4444 u106 106),Z695,Z695⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5623,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2534 113),Z6464,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u63 Z3270 63),(R Z7067 u74 74),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3616,Z7340,(R u1 Z37 1)⟩,⟨(R Z995 u24 24),Z4708,(R Z995 u24 24),(R Z995 u24 24)⟩,⟨(R (R Z1971 u104 104) u118 118),(R Z5828 u112 112),(R (R Z1971 u104 104) u118 118),(R (R Z1971 u104 104) u118 118)⟩,⟨(R u63 Z2826 63),Z6674,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R Z273 u22 22),Z3813,Z7629,(R Z273 u22 22)⟩,⟨(R u26 Z1298 26),(R Z5072 u84 84),(R u26 Z1298 26),(R u26 Z1298 26)⟩,⟨Z2148,Z6050,Z2148,Z2148⟩,⟨(R u127 Z3050 127),Z6808,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),(R (R Z4152 u36 36) u100 100),(R Z7746 u118 118),(R u79 (R u76 Z543 76) 79)⟩,⟨Z1496,(R (R (R (R Z5273 u36 36) u84 84) u100 100) u112 112),Z1496,Z1496⟩,⟨Z2355,Z6243,Z2355,Z2355⟩,⟨Z3197,Z6970,Z3197,Z3197⟩⟩,⟨⟨(R u15 Z728 15),(R Z4500 u112 112),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R (R Z1759 u100 100) u106 106),(R (R Z5709 u36 36) u100 100),(R (R Z1759 u100 100) u106 106),(R (R Z1759 u100 100) u106 106)⟩,⟨(R u49 (R u18 Z2550 18) 49),Z6512,(R u49 (R u18 Z2550 18) 49),(R u49 (R u18 Z2550 18) 49)⟩,⟨Z3321,(R Z7106 u74 74),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3661,Z7387,(R u1 Z92 1)⟩,⟨(R (R u86 (R Z1127 u82 82) 86) u118 118),Z4767,(R (R u86 (R Z1127 u82 82) 86) u118 118),(R (R u86 (R Z1127 u82 82) 86) u118 118)⟩,⟨(R Z2027 u104 104),(R Z5863 u112 112),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u40 Z2873 40),Z6699,(R u40 Z2873 40),(R u40 Z2873 40)⟩⟩,⟨⟨(R u15 Z314 15),Z3864,Z7648,(R u15 Z314 15)⟩,⟨Z1366,(R (R Z5148 u36 36) u100 100),Z1366,Z1366⟩,⟨Z2214,Z6090,Z2214,Z2214⟩,⟨Z3096,Z6836,Z3096,Z3096⟩⟩,⟨⟨(R u76 (R Z613 u74 74) 76),Z4188,(R Z7768 u118 118),(R u76 (R Z613 u74 74) 76)⟩,⟨Z1530,(R (R Z5303 u84 84) u112 112),Z1530,Z1530⟩,⟨Z2383,Z6302,Z2383,Z2383⟩,⟨(R Z3227 u118 118),Z6995,(R Z3227 u118 118),(R Z3227 u118 118)⟩⟩,⟨⟨(R u79 Z750 79),Z4550,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R Z1815 u100 100),(R (R Z5758 u36 36) u100 100),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u113 Z2624 113),Z6548,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3380,(R Z7124 u74 74),Z3380,Z3380⟩⟩⟩,⟨⟨⟨Z153,Z3718,Z7433,Z153⟩,⟨Z1174,(R Z4855 u112 112),Z1174,Z1174⟩,⟨(R u40 (R Z2055 u36 36) 40),Z5978,(R u40 (R Z2055 u36 36) 40),(R u40 (R Z2055 u36 36) 40)⟩,⟨(R u113 Z2952 113),Z6728,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z364,Z3903,Z7681,Z364⟩,⟨(R u26 Z1398 26),(R Z5175 u106 106),(R u26 Z1398 26),(R u26 Z1398 26)⟩,⟨Z2254,(R Z6120 u74 74),Z2254,Z2254⟩,⟨Z3116,Z6869,Z3116,Z3116⟩⟩,⟨⟨(R u79 Z648 79),(R Z4246 u84 84),(R Z7846 u118 118),(R u79 Z648 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5473,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u40 Z2465 40),Z6414,(R u40 Z2465 40),(R u40 Z2465 40)⟩,⟨(R u127 Z3252 127),(R Z7029 u118 118),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u79 Z787 79),Z4592,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z1905,(R (R Z5774 u36 36) u100 100),Z1905,Z1905⟩,⟨Z2678,Z6584,Z2678,Z2678⟩,⟨Z3489,(R Z7158 u74 74),Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3575,Z7320,(R u65 Z24 65)⟩,⟨(R Z965 u84 84),(R (R Z4660 u106 106) u112 112),(R Z965 u84 84),(R Z965 u84 84)⟩,⟨(R u40 Z1937 40),Z5802,(R u40 Z1937 40),(R u40 Z1937 40)⟩,⟨Z2767,(R Z6624 u118 118),Z2767,Z2767⟩⟩,⟨⟨(R u65 Z233 65),Z3765,Z7587,(R u65 Z233 65)⟩,⟨Z1274,(R Z4890 u112 112),Z1274,Z1274⟩,⟨Z2135,Z6018,Z2135,Z2135⟩,⟨(R (R Z3015 u90 90) u106 106),Z6769,(R (R Z3015 u90 90) u106 106),(R (R Z3015 u90 90) u106 106)⟩⟩,⟨⟨(R u65 Z452 65),Z4030,Z7718,(R u65 Z452 65)⟩,⟨Z1469,(R Z5259 u84 84),Z1469,Z1469⟩,⟨Z2342,(R Z6156 u74 74),Z2342,Z2342⟩,⟨(R u127 Z3162 127),(R Z6898 u74 74),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z707,Z4458,Z707,Z707⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5660,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2538 113),Z6476,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨(R u63 Z3274 63),(R Z7077 u74 74),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z41 1) 18),Z3632,Z7344,(R u18 (R u1 Z41 1) 18)⟩,⟨(R (R Z1044 u17 17) u22 22),(R Z4716 u112 112),(R (R Z1044 u17 17) u22 22),(R (R Z1044 u17 17) u22 22)⟩,⟨(R Z1975 u118 118),(R (R Z5839 u106 106) u112 112),(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R u127 Z2841 127),Z6680,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨Z282,Z3823,Z7633,Z282⟩,⟨(R u26 Z1304 26),Z5127,(R u26 Z1304 26),(R u26 Z1304 26)⟩,⟨Z2152,Z6063,Z2152,Z2152⟩,⟨(R u127 Z3061 127),Z6819,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u79 Z551 79),Z4160,Z7756,(R u79 Z551 79)⟩,⟨(R u26 Z1501 26),(R Z5277 u84 84),(R u26 Z1501 26),(R u26 Z1501 26)⟩,⟨Z2359,Z6255,Z2359,Z2359⟩,⟨Z3201,Z6974,Z3201,Z3201⟩⟩,⟨⟨(R u15 Z734 15),(R (R Z4514 u36 36) u100 100),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R Z1763 u106 106),(R (R (R Z5713 u36 36) u100 100) u112 112),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u113 Z2575 113),Z6520,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3326,(R Z7110 u74 74),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3689,Z7394,(R u65 Z115 65)⟩,⟨Z1145,(R (R Z4777 u84 84) u106 106),Z1145,Z1145⟩,⟨(R u40 Z2033 40),Z5906,(R u40 Z2033 40),(R u40 Z2033 40)⟩,⟨(R (R Z2906 u104 104) u118 118),Z6706,(R (R Z2906 u104 104) u118 118),(R (R Z2906 u104 104) u118 118)⟩⟩,⟨⟨(R u15 Z320 15),Z3874,Z7655,(R u15 Z320 15)⟩,⟨Z1375,(R (R (R Z5153 u36 36) u100 100) u112 112),Z1375,Z1375⟩,⟨Z2224,(R Z6095 u118 118),Z2224,Z2224⟩,⟨Z3101,Z6840,Z3101,Z3101⟩⟩,⟨⟨(R u76 (R Z617 u74 74) 76),(R Z4208 u84 84),(R Z7810 u118 118),(R u76 (R Z617 u74 74) 76)⟩,⟨(R u86 Z1540 86),(R Z5312 u84 84),(R u86 Z1540 86),(R u86 Z1540 86)⟩,⟨(R (R Z2396 u106 106) u112 112),Z6330,(R (R Z2396 u106 106) u112 112),(R (R Z2396 u106 106) u112 112)⟩,⟨(R u63 Z3233 63),(R Z6999 u118 118),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u79 Z754 79),(R (R Z4560 u36 36) u100 100),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1874,(R (R Z5762 u36 36) u100 100),Z1874,Z1874⟩,⟨(R u113 Z2635 113),Z6556,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3413,(R Z7131 u74 74),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u36 36),Z3726,Z7482,(R (R Z165 u12 12) u36 36)⟩,⟨(R u88 (R u86 Z1212 86) 88),(R (R (R Z4861 u36 36) u100 100) u106 106),(R u88 (R u86 Z1212 86) 88),(R u88 (R u86 Z1212 86) 88)⟩,⟨Z2095,Z5986,Z2095,Z2095⟩,⟨(R u113 Z2958 113),(R Z6733 u74 74),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u88 Z385 88),Z3978,(R Z7685 u118 118),(R u88 Z385 88)⟩,⟨(R u26 Z1405 26),Z5186,(R u26 Z1405 26),(R u26 Z1405 26)⟩,⟨(R (R Z2267 u12 12) u36 36),(R Z6124 u74 74),(R (R Z2267 u12 12) u36 36),(R (R Z2267 u12 12) u36 36)⟩,⟨Z3120,Z6877,Z3120,Z3120⟩⟩,⟨⟨(R u79 Z659 79),Z4340,(R Z7851 u118 118),(R u79 Z659 79)⟩,⟨Z1629,(R (R Z5598 u36 36) u100 100),Z1629,Z1629⟩,⟨(R u49 Z2514 49),Z6436,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u127 Z3256 127),Z7035,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z4602,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1920,(R (R Z5778 u36 36) u100 100),Z1920,Z1920⟩,⟨(R (R Z2696 u84 84) u100 100),Z6592,(R (R Z2696 u84 84) u100 100),(R (R Z2696 u84 84) u100 100)⟩,⟨Z3498,(R Z7162 u74 74),Z3498,Z3498⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3524,(R Z7167 u74 74),(R u1 Z4 1)⟩,⟨Z917,Z4620,Z917,Z917⟩,⟨(R u40 Z1926 40),(R (R (R Z5783 u36 36) u100 100) u112 112),(R u40 Z1926 40),(R u40 Z1926 40)⟩,⟨(R u49 Z2701 49),Z6600,(R u49 Z2701 49),(R u49 Z2701 49)⟩⟩,⟨⟨Z194,Z3737,Z7568,Z194⟩,⟨(R u88 (R u86 Z1224 86) 88),(R (R Z4866 u36 36) u100 100),(R u88 (R u86 Z1224 86) 88),(R u88 (R u86 Z1224 86) 88)⟩,⟨Z2105,Z5994,Z2105,Z2105⟩,⟨Z2977,(R Z6739 u74 74),Z2977,Z2977⟩⟩,⟨⟨(R Z401 u104 104),Z4004,Z7692,(R Z401 u104 104)⟩,⟨Z1427,(R (R (R Z5237 u36 36) u84 84) u100 100),Z1427,Z1427⟩,⟨Z2318,(R Z6131 u74 74),Z2318,Z2318⟩,⟨(R u63 Z3125 63),(R Z6883 u118 118),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨Z688,Z4422,Z688,Z688⟩,⟨(R u88 Z1646 88),(R (R (R Z5610 u36 36) u100 100) u106 106),(R u88 Z1646 88),(R u88 Z1646 88)⟩,⟨(R u113 Z2527 113),Z6452,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u127 Z3261 127),(R Z7057 u74 74),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3591,Z7329,(R u65 Z29 65)⟩,⟨(R u18 Z973 18),(R Z4678 u112 112),(R u18 Z973 18),(R u18 Z973 18)⟩,⟨Z1942,Z5816,Z1942,Z1942⟩,⟨(R Z2778 u22 22),Z6660,(R Z2778 u22 22),(R Z2778 u22 22)⟩⟩,⟨⟨Z247,Z3793,Z7604,Z247⟩,⟨(R Z1286 u90 90),(R Z5062 u84 84),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2141,Z6026,Z2141,Z2141⟩,⟨(R u63 Z3025 63),Z6778,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R Z481 u12 12),Z4046,Z7726,(R Z481 u12 12)⟩,⟨Z1480,(R Z5266 u84 84),Z1480,Z1480⟩,⟨Z2348,(R (R Z6164 u74 74) u118 118),Z2348,Z2348⟩,⟨Z3175,Z6921,Z3175,Z3175⟩⟩,⟨⟨(R Z719 u74 74),(R (R Z4476 u36 36) u100 100),(R Z719 u74 74),(R Z719 u74 74)⟩,⟨Z1730,(R (R (R Z5668 u36 36) u100 100) u112 112),Z1730,Z1730⟩,⟨(R u49 Z2543 49),(R Z6488 u118 118),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R u127 Z3297 127),(R Z7096 u74 74),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3641,Z7350,(R u65 Z62 65)⟩,⟨(R u86 Z1053 86),(R Z4751 u84 84),(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨Z1989,(R (R Z5847 u106 106) u112 112),Z1989,Z1989⟩,⟨(R u127 Z2852 127),Z6687,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u86 Z289 86),Z3841,Z7639,(R u86 Z289 86)⟩,⟨Z1341,Z5137,Z1341,Z1341⟩,⟨Z2157,Z6072,Z2157,Z2157⟩,⟨Z3085,(R Z6827 u118 118),Z3085,Z3085⟩⟩,⟨⟨(R u76 Z600 76),(R Z4174 u112 112),(R Z7761 u118 118),(R u76 Z600 76)⟩,⟨Z1510,(R (R Z5293 u84 84) u106 106),Z1510,Z1510⟩,⟨Z2364,Z6276,Z2364,Z2364⟩,⟨Z3213,Z6981,Z3213,Z3213⟩⟩,⟨⟨(R u79 Z743 79),Z4530,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R Z1789 u36 36),Z5724,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u49 Z2597 49),Z6532,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3353,(R (R Z7116 u74 74) u118 118),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3696,Z7412,(R u65 Z127 65)⟩,⟨(R u88 Z1156 88),Z4804,(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨(R u40 Z2044 40),Z5955,(R u40 Z2044 40),(R u40 Z2044 40)⟩,⟨(R u49 Z2929 49),(R Z6712 u118 118),(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R u79 Z341 79),Z3880,Z7666,(R u79 Z341 79)⟩,⟨Z1389,Z5160,Z1389,Z1389⟩,⟨Z2238,(R Z6106 u74 74),Z2238,Z2238⟩,⟨Z3109,(R Z6846 u118 118),Z3109,Z3109⟩⟩,⟨⟨(R u15 Z622 15),(R Z4218 u84 84),Z7836,(R u15 Z622 15)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R Z5464 u36 36) u100 100),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z6343 u118 118),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u63 Z3239 63),Z7013,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u15 Z761 15),(R (R (R Z4576 u36 36) u100 100) u112 112),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1893,(R (R Z5767 u36 36) u100 100),Z1893,Z1893⟩,⟨Z2654,(R Z6563 u118 118),Z2654,Z2654⟩,⟨Z3452,(R Z7136 u74 74),Z3452,Z3452⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3540,(R Z7171 u74 74),(R u1 Z12 1)⟩,⟨Z935,(R Z4636 u112 112),Z935,Z935⟩,⟨Z1930,(R (R Z5787 u36 36) u100 100),Z1930,Z1930⟩,⟨(R u49 Z2719 49),Z6615,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u1 Z211 1),Z3746,Z7574,(R u1 Z211 1)⟩,⟨(R u26 Z1236 26),(R Z4876 u106 106),(R u26 Z1236 26),(R u26 Z1236 26)⟩,⟨Z2121,Z6000,Z2121,Z2121⟩,⟨(R u26 Z2984 26),(R Z6744 u74 74),(R u26 Z2984 26),(R u26 Z2984 26)⟩⟩,⟨⟨(R u1 Z420 1),(R (R Z4012 u36 36) u100 100),Z7696,(R u1 Z420 1)⟩,⟨Z1447,(R Z5245 u84 84),Z1447,Z1447⟩,⟨Z2328,(R Z6146 u74 74),Z2328,Z2328⟩,⟨(R u63 Z3136 63),(R Z6890 u74 74),(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨Z692,Z4434,Z692,Z692⟩,⟨Z1655,(R (R Z5616 u36 36) u100 100),Z1655,Z1655⟩,⟨(R u113 Z2531 113),Z6458,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u63 Z3267 63),(R Z7064 u74 74),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3613,Z7333,(R u65 Z34 65)⟩,⟨(R u18 Z984 18),(R Z4696 u112 112),(R u18 Z984 18),(R u18 Z984 18)⟩,⟨Z1957,(R Z5820 u106 106),Z1957,Z1957⟩,⟨(R u63 Z2814 63),Z6670,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R Z270 u22 22),Z3800,Z7623,(R Z270 u22 22)⟩,⟨(R u26 Z1295 26),(R Z5067 u84 84),(R u26 Z1295 26),(R u26 Z1295 26)⟩,⟨Z2145,(R Z6031 u74 74),Z2145,Z2145⟩,⟨(R u63 Z3037 63),Z6792,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u15 Z529 15),Z4142,(R Z7732 u118 118),(R u15 Z529 15)⟩,⟨Z1492,(R (R (R (R Z5270 u36 36) u84 84) u100 100) u106 106),Z1492,Z1492⟩,⟨Z2352,(R Z6168 u74 74),Z2352,Z2352⟩,⟨Z3194,Z6959,Z3194,Z3194⟩⟩,⟨⟨(R Z723 u74 74),(R Z4486 u106 106),(R Z723 u74 74),(R Z723 u74 74)⟩,⟨(R Z1736 u36 36),(R Z5692 u106 106),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u49 Z2547 49),Z6496,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3318,(R Z7102 u74 74),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3647,Z7357,(R u1 Z89 1)⟩,⟨(R u88 (R u86 Z1104 86) 88),Z4763,(R u88 (R u86 Z1104 86) 88),(R u88 (R u86 Z1104 86) 88)⟩,⟨Z2022,(R Z5857 u112 112),Z2022,Z2022⟩,⟨(R u40 Z2862 40),(R Z6695 u118 118),(R u40 Z2862 40),(R u40 Z2862 40)⟩⟩,⟨⟨(R u86 Z293 86),Z3860,Z7644,(R u86 Z293 86)⟩,⟨Z1362,(R Z5144 u112 112),Z1362,Z1362⟩,⟨Z2197,Z6084,Z2197,Z2197⟩,⟨Z3093,Z6831,Z3093,Z3093⟩⟩,⟨⟨(R u76 Z610 76),Z4180,Z7765,(R u76 Z610 76)⟩,⟨(R u26 Z1519 26),(R (R Z5297 u84 84) u106 106),(R u26 Z1519 26),(R u26 Z1519 26)⟩,⟨Z2368,Z6290,Z2368,Z2368⟩,⟨Z3222,(R Z6990 u118 118),Z3222,Z3222⟩⟩,⟨⟨(R u79 Z747 79),Z4542,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R Z1812 u100 100),(R (R Z5755 u36 36) u100 100),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u113 Z2621 113),Z6539,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3373,(R Z7120 u74 74),Z3373,Z3373⟩⟩⟩,⟨⟨⟨Z139,Z3703,Z7430,Z139⟩,⟨(R u88 Z1162 88),(R (R Z4839 u36 36) u100 100),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨(R u40 (R Z2051 u36 36) 40),(R Z5960 u74 74),(R u40 (R Z2051 u36 36) 40),(R u40 (R Z2051 u36 36) 40)⟩,⟨(R u113 Z2943 113),Z6720,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨Z349,Z3885,Z7677,Z349⟩,⟨Z1394,(R Z5172 u106 106),Z1394,Z1394⟩,⟨Z2243,(R Z6112 u74 74),Z2243,Z2243⟩,⟨Z3113,Z6858,Z3113,Z3113⟩⟩,⟨⟨(R u79 Z645 79),(R (R Z4238 u84 84) u112 112),(R Z7842 u118 118),(R u79 Z645 79)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R (R Z5470 u36 36) u100 100),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6406,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3249 127),Z7026,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u15 Z768 15),(R (R Z4584 u36 36) u100 100),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z1899,(R (R (R Z5771 u36 36) u100 100) u106 106),Z1899,Z1899⟩,⟨(R Z2670 u36 36),Z6568,(R Z2670 u36 36),(R Z2670 u36 36)⟩,⟨Z3463,(R Z7147 u74 74),Z3463,Z3463⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3566,Z7296,(R u65 Z21 65)⟩,⟨(R Z941 u17 17),(R Z4654 u106 106),(R Z941 u17 17),(R Z941 u17 17)⟩,⟨Z1934,(R (R Z5798 u106 106) u112 112),Z1934,Z1934⟩,⟨(R u113 Z2744 113),Z6620,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3760,Z7578,(R u65 Z226 65)⟩,⟨Z1251,(R Z4886 u106 106),Z1251,Z1251⟩,⟨(R Z2131 u106 106),Z6014,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R Z3012 u106 106),Z6764,(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4022 u106 106),Z7709,(R u65 Z447 65)⟩,⟨Z1464,(R (R Z5254 u84 84) u112 112),Z1464,Z1464⟩,⟨Z2338,(R Z6151 u74 74),Z2338,Z2338⟩,⟨(R u127 Z3152 127),(R Z6895 u74 74),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z696,Z4450,Z696,Z696⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5653 u36 36) u100 100),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2535 113),Z6470,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u63 Z3271 63),(R Z7069 u74 74),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z38 1) 18),Z3618,(R Z7341 u118 118),(R u18 (R u1 Z38 1) 18)⟩,⟨Z1023,(R Z4710 u112 112),Z1023,Z1023⟩,⟨(R Z1972 u104 104),Z5829,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u127 Z2834 127),Z6675,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨Z275,Z3814,(R Z7630 u118 118),Z275⟩,⟨(R u26 (R u18 Z1299 18) 26),(R (R Z5092 u36 36) u100 100),(R u26 (R u18 Z1299 18) 26),(R u26 (R u18 Z1299 18) 26)⟩,⟨Z2149,Z6054,Z2149,Z2149⟩,⟨(R u127 Z3051 127),Z6813,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),Z4154,Z7747,(R u79 (R u76 Z544 76) 79)⟩,⟨Z1497,(R (R (R Z5274 u36 36) u84 84) u100 100),Z1497,Z1497⟩,⟨Z2356,Z6244,Z2356,Z2356⟩,⟨Z3198,Z6971,Z3198,Z3198⟩⟩,⟨⟨(R u15 Z730 15),Z4502,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R (R Z1760 u100 100) u106 106),(R (R (R Z5710 u36 36) u100 100) u106 106),(R (R Z1760 u100 100) u106 106),(R (R Z1760 u100 100) u106 106)⟩,⟨(R u49 (R u18 Z2551 18) 49),Z6514,(R u49 (R u18 Z2551 18) 49),(R u49 (R u18 Z2551 18) 49)⟩,⟨Z3322,(R Z7107 u74 74),Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3663,Z7389,(R u1 Z103 1)⟩,⟨Z1129,(R Z4773 u84 84),Z1129,Z1129⟩,⟨(R Z2028 u104 104),(R Z5865 u112 112),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R Z2881 u24 24),Z6700,(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨(R u15 Z315 15),Z3866,Z7649,(R u15 Z315 15)⟩,⟨Z1369,(R (R Z5149 u36 36) u100 100),Z1369,Z1369⟩,⟨Z2217,Z6091,Z2217,Z2217⟩,⟨Z3097,(R Z6837 u118 118),Z3097,Z3097⟩⟩,⟨⟨(R u76 (R Z614 u74 74) 76),(R Z4202 u84 84),Z7786,(R u76 (R Z614 u74 74) 76)⟩,⟨(R u86 Z1534 86),(R (R Z5307 u84 84) u112 112),(R u86 Z1534 86),(R u86 Z1534 86)⟩,⟨Z2384,Z6304,Z2384,Z2384⟩,⟨(R Z3228 u118 118),Z6996,(R Z3228 u118 118),(R Z3228 u118 118)⟩⟩,⟨⟨(R u79 Z751 79),(R (R Z4554 u36 36) u100 100),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1817,(R (R Z5759 u36 36) u100 100),Z1817,Z1817⟩,⟨(R u113 Z2632 113),Z6551,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3397,(R Z7125 u74 74),Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3719,Z7441,(R Z162 u12 12)⟩,⟨Z1181,Z4858,Z1181,Z1181⟩,⟨Z2083,Z5980,Z2083,Z2083⟩,⟨(R u113 Z2953 113),(R Z6729 u118 118),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u40 Z366 40),(R Z3907 u84 84),Z7682,(R u40 Z366 40)⟩,⟨Z1399,(R Z5177 u106 106),Z1399,Z1399⟩,⟨(R Z2263 u36 36),(R Z6121 u74 74),(R Z2263 u36 36),(R Z2263 u36 36)⟩,⟨Z3117,Z6871,Z3117,Z3117⟩⟩,⟨⟨(R u79 Z656 79),(R Z4250 u84 84),Z7847,(R u79 Z656 79)⟩,⟨Z1606,(R Z5477 u112 112),Z1606,Z1606⟩,⟨Z2477,Z6416,Z2477,Z2477⟩,⟨(R u127 Z3253 127),Z7030,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u79 (R u76 Z789 76) 79),(R Z4594 u106 106),(R u79 (R u76 Z789 76) 79),(R u79 (R u76 Z789 76) 79)⟩,⟨Z1911,(R (R (R Z5775 u36 36) u100 100) u112 112),Z1911,Z1911⟩,⟨Z2684,Z6587,Z2684,Z2684⟩,⟨Z3491,(R Z7159 u74 74),Z3491,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3577,Z7321,(R u65 Z25 65)⟩,⟨(R Z966 u84 84),(R Z4664 u106 106),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u40 Z1938 40),(R Z5807 u112 112),(R u40 Z1938 40),(R u40 Z1938 40)⟩,⟨Z2774,Z6627,Z2774,Z2774⟩⟩,⟨⟨(R u65 Z237 65),Z3767,Z7592,(R u65 Z237 65)⟩,⟨Z1280,Z4892,Z1280,Z1280⟩,⟨Z2137,Z6020,Z2137,Z2137⟩,⟨(R (R Z3016 u90 90) u106 106),Z6774,(R (R Z3016 u90 90) u106 106),(R (R Z3016 u90 90) u106 106)⟩⟩,⟨⟨(R Z455 u74 74),Z4032,Z7720,(R Z455 u74 74)⟩,⟨Z1470,(R Z5260 u84 84),Z1470,Z1470⟩,⟨Z2343,(R Z6159 u74 74),Z2343,Z2343⟩,⟨(R u127 Z3163 127),(R (R Z6899 u74 74) u118 118),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z712,Z4462,Z712,Z712⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5662,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2539 113),Z6480,(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨(R u127 Z3291 127),(R Z7079 u74 74),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3633,Z7345,(R u1 Z42 1)⟩,⟨(R (R Z1045 u17 17) u22 22),(R Z4718 u112 112),(R (R Z1045 u17 17) u22 22),(R (R Z1045 u17 17) u22 22)⟩,⟨(R (R Z1976 u104 104) u118 118),(R Z5840 u106 106),(R (R Z1976 u104 104) u118 118),(R (R Z1976 u104 104) u118 118)⟩,⟨(R u127 Z2846 127),(R Z6682 u118 118),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨Z284,Z3830,Z7634,Z284⟩,⟨(R u26 (R u18 Z1305 18) 26),(R (R Z5128 u36 36) u100 100),(R u26 (R u18 Z1305 18) 26),(R u26 (R u18 Z1305 18) 26)⟩,⟨Z2153,Z6064,Z2153,Z2153⟩,⟨(R u127 Z3062 127),Z6821,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u79 Z555 79),(R Z4162 u106 106),(R Z7757 u118 118),(R u79 Z555 79)⟩,⟨Z1503,(R (R Z5281 u84 84) u112 112),Z1503,Z1503⟩,⟨Z2360,Z6256,Z2360,Z2360⟩,⟨Z3202,Z6977,Z3202,Z3202⟩⟩,⟨⟨(R u15 Z735 15),(R (R Z4516 u36 36) u100 100),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1765,(R (R Z5714 u36 36) u100 100),Z1765,Z1765⟩,⟨(R (R Z2593 u82 82) u118 118),Z6524,(R (R Z2593 u82 82) u118 118),(R (R Z2593 u82 82) u118 118)⟩,⟨Z3327,(R Z7112 u74 74),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3690,(R Z7395 u118 118),(R u65 Z116 65)⟩,⟨(R Z1150 u24 24),(R (R Z4780 u84 84) u112 112),(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨(R u40 Z2034 40),Z5915,(R u40 Z2034 40),(R u40 Z2034 40)⟩,⟨Z2912,Z6707,Z2912,Z2912⟩⟩,⟨⟨(R u79 Z328 79),Z3875,Z7657,(R u79 Z328 79)⟩,⟨Z1376,(R (R Z5154 u36 36) u100 100),Z1376,Z1376⟩,⟨Z2229,(R Z6096 u118 118),Z2229,Z2229⟩,⟨Z3105,Z6842,Z3105,Z3105⟩⟩,⟨⟨Z618,(R Z4210 u84 84),Z7814,Z618⟩,⟨(R u86 Z1541 86),(R (R Z5433 u36 36) u100 100),(R u86 Z1541 86),(R u86 Z1541 86)⟩,⟨(R (R Z2397 u106 106) u112 112),Z6332,(R (R Z2397 u106 106) u112 112),(R (R Z2397 u106 106) u112 112)⟩,⟨(R u63 Z3234 63),Z7000,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u79 Z755 79),(R (R (R Z4564 u36 36) u100 100) u106 106),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1886,(R (R Z5763 u36 36) u100 100),Z1886,Z1886⟩,⟨(R u113 Z2636 113),Z6558,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3415,(R Z7132 u74 74),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R (R Z167 u12 12) u36 36),Z3727,Z7485,(R (R Z167 u12 12) u36 36)⟩,⟨(R u88 Z1217 88),(R (R Z4862 u36 36) u100 100),(R u88 Z1217 88),(R u88 Z1217 88)⟩,⟨Z2096,Z5988,Z2096,Z2096⟩,⟨Z2961,(R Z6735 u74 74),Z2961,Z2961⟩⟩,⟨⟨Z390,Z3980,Z7686,Z390⟩,⟨(R u26 Z1407 26),(R Z5189 u112 112),(R u26 Z1407 26),(R u26 Z1407 26)⟩,⟨(R u76 Z2278 76),(R Z6126 u74 74),(R u76 Z2278 76),(R u76 Z2278 76)⟩,⟨Z3121,Z6878,Z3121,Z3121⟩⟩,⟨⟨(R u79 Z660 79),(R Z4344 u106 106),(R Z7852 u118 118),(R u79 Z660 79)⟩,⟨(R Z1630 u24 24),Z5599,(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u49 Z2515 49),Z6438,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u127 Z3257 127),(R Z7036 u118 118),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z4606 u112 112),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1922,(R (R (R Z5779 u36 36) u100 100) u112 112),Z1922,Z1922⟩,⟨(R (R Z2697 u84 84) u100 100),(R Z6594 u118 118),(R (R Z2697 u84 84) u100 100),(R (R Z2697 u84 84) u100 100)⟩,⟨Z3500,(R Z7163 u74 74),Z3500,Z3500⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3525,(R (R Z7168 u74 74) u118 118),(R u1 Z7 1)⟩,⟨Z922,(R Z4624 u106 106),Z922,Z922⟩,⟨(R u40 Z1927 40),(R (R (R Z5784 u36 36) u100 100) u112 112),(R u40 Z1927 40),(R u40 Z1927 40)⟩,⟨(R u49 Z2705 49),Z6607,(R u49 Z2705 49),(R u49 Z2705 49)⟩⟩,⟨⟨(R u1 Z200 1),Z3739,Z7569,(R u1 Z200 1)⟩,⟨(R u88 Z1228 88),(R (R Z4867 u36 36) u100 100),(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨Z2107,Z5996,Z2107,Z2107⟩,⟨(R u26 Z2978 26),(R Z6740 u74 74),(R u26 Z2978 26),(R u26 Z2978 26)⟩⟩,⟨⟨Z406,Z4006,Z7693,Z406⟩,⟨(R u76 Z1430 76),(R Z5238 u84 84),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2319,(R Z6132 u74 74),Z2319,Z2319⟩,⟨(R u63 Z3126 63),(R Z6885 u74 74),(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨Z689,Z4426,Z689,Z689⟩,⟨(R u88 Z1647 88),(R (R (R Z5613 u36 36) u100 100) u112 112),(R u88 Z1647 88),(R u88 Z1647 88)⟩,⟨(R u113 Z2528 113),Z6454,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u127 Z3263 127),(R Z7058 u74 74),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3593,(R Z7330 u118 118),(R u65 Z30 65)⟩,⟨(R u18 Z974 18),(R Z4680 u112 112),(R u18 Z974 18),(R u18 Z974 18)⟩,⟨Z1943,(R Z5817 u106 106),Z1943,Z1943⟩,⟨(R Z2779 u22 22),Z6664,(R Z2779 u22 22),(R Z2779 u22 22)⟩⟩,⟨⟨Z258,Z3794,Z7607,Z258⟩,⟨Z1287,(R (R (R Z5063 u36 36) u84 84) u100 100),Z1287,Z1287⟩,⟨Z2142,Z6027,Z2142,Z2142⟩,⟨(R u63 Z3030 63),Z6781,(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩,⟨⟨Z512,(R Z4122 u84 84),Z7729,Z512⟩,⟨Z1483,(R Z5267 u84 84),Z1483,Z1483⟩,⟨Z2349,(R Z6165 u74 74),Z2349,Z2349⟩,⟨Z3177,Z6929,Z3177,Z3177⟩⟩,⟨⟨(R Z720 u74 74),Z4478,(R Z720 u74 74),(R Z720 u74 74)⟩,⟨(R Z1733 u36 36),(R (R Z5669 u36 36) u100 100),(R Z1733 u36 36),(R Z1733 u36 36)⟩,⟨(R u49 Z2544 49),Z6490,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨(R u127 Z3299 127),(R Z7097 u74 74),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3642,(R Z7351 u118 118),(R u65 Z65 65)⟩,⟨(R u86 Z1057 86),Z4757,(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨Z2015,(R (R Z5848 u106 106) u112 112),Z2015,Z2015⟩,⟨Z2855,Z6688,Z2855,Z2855⟩⟩,⟨⟨(R u86 Z290 86),Z3847,Z7640,(R u86 Z290 86)⟩,⟨Z1343,(R (R Z5138 u36 36) u100 100),Z1343,Z1343⟩,⟨Z2161,Z6080,Z2161,Z2161⟩,⟨Z3086,Z6828,Z3086,Z3086⟩⟩,⟨⟨(R u76 Z601 76),(R Z4175 u112 112),Z7762,(R u76 Z601 76)⟩,⟨(R u26 Z1512 26),(R (R (R Z5294 u84 84) u106 106) u112 112),(R u26 Z1512 26),(R u26 Z1512 26)⟩,⟨Z2365,Z6280,Z2365,Z2365⟩,⟨Z3215,Z6983,Z3215,Z3215⟩⟩,⟨⟨(R u79 Z744 79),Z4534,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1808,(R Z5737 u106 106),Z1808,Z1808⟩,⟨(R u49 Z2598 49),Z6534,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3357,(R Z7117 u74 74),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3697,Z7420,(R u65 Z128 65)⟩,⟨(R u88 Z1158 88),(R (R Z4828 u36 36) u100 100),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨(R u40 Z2045 40),Z5956,(R u40 Z2045 40),(R u40 Z2045 40)⟩,⟨(R u49 Z2932 49),(R Z6713 u74 74),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u79 Z343 79),Z3881,Z7673,(R u79 Z343 79)⟩,⟨Z1390,(R Z5161 u112 112),Z1390,Z1390⟩,⟨Z2240,(R Z6108 u74 74),Z2240,Z2240⟩,⟨Z3110,Z6847,Z3110,Z3110⟩⟩,⟨⟨(R u15 Z630 15),(R (R Z4226 u84 84) u106 106),Z7837,(R u15 Z630 15)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z5465 u36 36) u100 100),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6346,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 Z3241 63),(R Z7014 u118 118),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u15 Z762 15),(R (R Z4578 u36 36) u100 100),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1894,(R (R (R Z5768 u36 36) u100 100) u106 106),Z1894,Z1894⟩,⟨Z2665,(R Z6564 u118 118),Z2665,Z2665⟩,⟨Z3456,(R (R Z7143 u74 74) u118 118),Z3456,Z3456⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u17 17),Z3542,(R (R Z7172 u74 74) u118 118),(R (R u1 Z18 1) u17 17)⟩,⟨(R Z938 u17 17),Z4640,(R Z938 u17 17),(R Z938 u17 17)⟩,⟨Z1931,(R (R Z5788 u36 36) u100 100),Z1931,Z1931⟩,⟨(R u113 Z2738 113),Z6616,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u1 Z213 1),Z3756,Z7575,(R u1 Z213 1)⟩,⟨(R u26 Z1239 26),(R Z4883 u106 106),(R u26 Z1239 26),(R u26 Z1239 26)⟩,⟨Z2122,Z6006,Z2122,Z2122⟩,⟨Z2986,(R Z6745 u74 74),Z2986,Z2986⟩⟩,⟨⟨(R u1 Z426 1),Z4014,Z7702,(R u1 Z426 1)⟩,⟨Z1452,(R Z5247 u84 84),Z1452,Z1452⟩,⟨Z2329,(R Z6147 u74 74),Z2329,Z2329⟩,⟨(R u63 Z3137 63),(R Z6891 u74 74),(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨Z693,Z4436,Z693,Z693⟩,⟨Z1659,Z5617,Z1659,Z1659⟩,⟨(R u113 Z2532 113),Z6460,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u63 Z3268 63),(R Z7065 u74 74),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩⟩,⟨⟨⟨Z35,Z3614,Z7338,Z35⟩,⟨(R u18 Z985 18),Z4700,(R u18 Z985 18),(R u18 Z985 18)⟩,⟨Z1959,(R Z5824 u112 112),Z1959,Z1959⟩,⟨(R u63 Z2815 63),Z6671,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R Z271 u22 22),Z3810,Z7624,(R Z271 u22 22)⟩,⟨(R u26 (R u18 Z1296 18) 26),(R Z5068 u84 84),(R u26 (R u18 Z1296 18) 26),(R u26 (R u18 Z1296 18) 26)⟩,⟨Z2146,(R Z6032 u74 74),Z2146,Z2146⟩,⟨(R u127 Z3045 127),Z6806,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u15 Z531 15),Z4146,Z7744,(R u15 Z531 15)⟩,⟨Z1494,(R (R (R Z5271 u36 36) u84 84) u100 100),Z1494,Z1494⟩,⟨Z2353,Z6236,Z2353,Z2353⟩,⟨Z3195,Z6960,Z3195,Z3195⟩⟩,⟨⟨(R u15 Z726 15),Z4494,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1737,(R Z5698 u112 112),Z1737,Z1737⟩,⟨(R u49 (R u18 Z2548 18) 49),Z6500,(R u49 (R u18 Z2548 18) 49),(R u49 (R u18 Z2548 18) 49)⟩,⟨Z3319,(R Z7104 u74 74),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3649,Z7359,(R u1 Z90 1)⟩,⟨(R u88 (R u86 Z1105 86) 88),(R Z4764 u112 112),(R u88 (R u86 Z1105 86) 88),(R u88 (R u86 Z1105 86) 88)⟩,⟨(R Z2024 u104 104),(R Z5858 u112 112),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨Z2870,(R Z6696 u118 118),Z2870,Z2870⟩⟩,⟨⟨Z295,Z3861,Z7646,Z295⟩,⟨Z1363,Z5145,Z1363,Z1363⟩,⟨Z2198,Z6087,Z2198,Z2198⟩,⟨Z3094,Z6834,Z3094,Z3094⟩⟩,⟨⟨(R u76 Z611 76),Z4182,(R Z7766 u118 118),(R u76 Z611 76)⟩,⟨(R u86 Z1528 86),(R (R Z5299 u84 84) u112 112),(R u86 Z1528 86),(R u86 Z1528 86)⟩,⟨Z2369,Z6291,Z2369,Z2369⟩,⟨(R Z3224 u118 118),Z6991,(R Z3224 u118 118),(R Z3224 u118 118)⟩⟩,⟨⟨(R u79 Z748 79),Z4544,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R Z1813 u100 100),(R (R Z5756 u36 36) u100 100),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u113 Z2622 113),Z6540,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3375,(R Z7122 u74 74),Z3375,Z3375⟩⟩⟩,⟨⟨⟨Z141,Z3710,Z7431,Z141⟩,⟨(R u88 Z1165 88),(R (R Z4849 u36 36) u100 100),(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨(R u40 (R Z2052 u36 36) 40),Z5968,(R u40 (R Z2052 u36 36) 40),(R u40 (R Z2052 u36 36) 40)⟩,⟨(R u113 Z2946 113),Z6721,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨Z353,Z3886,Z7679,Z353⟩,⟨(R u26 Z1395 26),(R Z5173 u106 106),(R u26 Z1395 26),(R u26 Z1395 26)⟩,⟨Z2245,(R Z6118 u74 74),Z2245,Z2245⟩,⟨Z3114,(R Z6861 u118 118),Z3114,Z3114⟩⟩,⟨⟨(R u79 Z646 79),(R (R Z4240 u84 84) u112 112),(R Z7844 u118 118),(R u79 Z646 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z5471 u36 36) u100 100),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6410,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3250 127),Z7027,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u79 (R u76 Z785 76) 79),(R (R Z4586 u36 36) u100 100),(R u79 (R u76 Z785 76) 79),(R u79 (R u76 Z785 76) 79)⟩,⟨Z1900,(R (R (R Z5772 u36 36) u100 100) u106 106),Z1900,Z1900⟩,⟨(R Z2671 u36 36),Z6571,(R Z2671 u36 36),(R Z2671 u36 36)⟩,⟨Z3465,(R (R Z7150 u74 74) u118 118),Z3465,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3572,Z7304,(R u65 Z22 65)⟩,⟨Z962,(R Z4656 u106 106),Z962,Z962⟩,⟨(R u40 Z1935 40),(R Z5800 u106 106),(R u40 Z1935 40),(R u40 Z1935 40)⟩,⟨(R u113 Z2745 113),(R Z6622 u118 118),(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3762,Z7585,(R u65 Z227 65)⟩,⟨Z1254,(R Z4887 u106 106),Z1254,Z1254⟩,⟨(R Z2133 u106 106),Z6015,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R Z3013 u90 90),Z6767,(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4024 u106 106),(R Z7710 u118 118),(R u65 Z449 65)⟩,⟨Z1465,(R Z5257 u84 84),Z1465,Z1465⟩,⟨Z2339,(R Z6152 u74 74),Z2339,Z2339⟩,⟨(R u127 Z3153 127),(R Z6896 u74 74),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z697,(R Z4454 u112 112),Z697,Z697⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5656 u106 106),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2536 113),Z6472,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R u63 Z3272 63),(R Z7070 u74 74),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3619,Z7342,(R u1 Z39 1)⟩,⟨Z1037,(R Z4712 u112 112),Z1037,Z1037⟩,⟨(R (R Z1973 u104 104) u118 118),(R Z5832 u112 112),(R (R Z1973 u104 104) u118 118),(R (R Z1973 u104 104) u118 118)⟩,⟨(R u127 Z2837 127),Z6676,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u86 Z276 86),Z3816,Z7631,(R u86 Z276 86)⟩,⟨(R u26 (R u18 Z1302 18) 26),(R Z5095 u106 106),(R u26 (R u18 Z1302 18) 26),(R u26 (R u18 Z1302 18) 26)⟩,⟨Z2150,Z6056,Z2150,Z2150⟩,⟨(R u127 Z3056 127),Z6817,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),Z4156,Z7754,(R u79 (R u76 Z545 76) 79)⟩,⟨Z1499,(R (R (R Z5275 u36 36) u84 84) u100 100),Z1499,Z1499⟩,⟨Z2357,Z6248,Z2357,Z2357⟩,⟨Z3199,Z6972,Z3199,Z3199⟩⟩,⟨⟨(R u15 Z731 15),Z4510,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R Z1761 u100 100),(R (R Z5711 u36 36) u100 100),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u113 Z2569 113),Z6516,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3324,(R Z7108 u74 74),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3665,Z7391,(R u1 Z104 1)⟩,⟨Z1141,(R (R (R Z4774 u36 36) u84 84) u100 100),Z1141,Z1141⟩,⟨Z2029,Z5890,Z2029,Z2029⟩,⟨(R u88 Z2892 88),(R Z6702 u118 118),(R u88 Z2892 88),(R u88 Z2892 88)⟩⟩,⟨⟨(R u15 Z317 15),Z3868,(R Z7650 u118 118),(R u15 Z317 15)⟩,⟨Z1370,(R (R (R Z5150 u36 36) u100 100) u106 106),Z1370,Z1370⟩,⟨Z2218,Z6092,Z2218,Z2218⟩,⟨Z3099,Z6838,Z3099,Z3099⟩⟩,⟨⟨(R u76 (R Z615 u74 74) 76),(R Z4204 u84 84),Z7793,(R u76 (R Z615 u74 74) 76)⟩,⟨(R u86 Z1535 86),(R (R Z5308 u84 84) u112 112),(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨Z2394,Z6311,Z2394,Z2394⟩,⟨(R Z3229 u118 118),Z6997,(R Z3229 u118 118),(R Z3229 u118 118)⟩⟩,⟨⟨(R u79 Z752 79),(R (R Z4556 u36 36) u100 100),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1871,(R (R Z5760 u36 36) u100 100),Z1871,Z1871⟩,⟨(R u113 Z2633 113),Z6552,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3405,(R (R Z7126 u74 74) u118 118),Z3405,Z3405⟩⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),Z3722,Z7443,(R (R Z163 u12 12) u36 36)⟩,⟨(R u88 (R u86 Z1210 86) 88),(R (R Z4859 u36 36) u100 100),(R u88 (R u86 Z1210 86) 88),(R u88 (R u86 Z1210 86) 88)⟩,⟨Z2084,Z5982,Z2084,Z2084⟩,⟨(R u113 Z2955 113),Z6730,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R Z374 u24 24),Z3927,(R Z7683 u118 118),(R Z374 u24 24)⟩,⟨Z1401,(R Z5183 u112 112),Z1401,Z1401⟩,⟨(R (R Z2264 u12 12) u36 36),(R Z6122 u74 74),(R (R Z2264 u12 12) u36 36),(R (R Z2264 u12 12) u36 36)⟩,⟨Z3118,Z6873,Z3118,Z3118⟩⟩,⟨⟨(R u79 Z657 79),(R (R Z4330 u36 36) u100 100),(R Z7848 u118 118),(R u79 Z657 79)⟩,⟨(R Z1627 u24 24),(R Z5484 u112 112),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u49 Z2509 49),Z6428,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3254 127),(R Z7032 u118 118),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u79 (R u76 Z790 76) 79),(R Z4596 u106 106),(R u79 (R u76 Z790 76) 79),(R u79 (R u76 Z790 76) 79)⟩,⟨Z1918,(R (R Z5776 u36 36) u100 100),Z1918,Z1918⟩,⟨(R Z2694 u100 100),Z6588,(R Z2694 u100 100),(R Z2694 u100 100)⟩,⟨Z3495,(R Z7160 u74 74),Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3578,Z7322,(R u65 Z26 65)⟩,⟨(R Z967 u84 84),(R Z4668 u106 106),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u40 Z1939 40),Z5810,(R u40 Z1939 40),(R u40 Z1939 40)⟩,⟨(R Z2775 u22 22),Z6628,(R Z2775 u22 22),(R Z2775 u22 22)⟩⟩,⟨⟨(R u65 Z238 65),Z3769,Z7594,(R u65 Z238 65)⟩,⟨(R Z1282 u90 90),(R Z4899 u112 112),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2138,(R Z6022 u118 118),Z2138,Z2138⟩,⟨(R (R Z3017 u90 90) u106 106),Z6775,(R (R Z3017 u90 90) u106 106),(R (R Z3017 u90 90) u106 106)⟩⟩,⟨⟨(R u26 Z469 26),(R Z4034 u112 112),Z7722,(R u26 Z469 26)⟩,⟨Z1471,(R (R Z5261 u84 84) u106 106),Z1471,Z1471⟩,⟨Z2344,(R Z6160 u74 74),Z2344,Z2344⟩,⟨(R u127 Z3164 127),(R Z6900 u74 74),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z713,Z4466,Z713,Z713⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5663 u36 36) u100 100),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2540 113),Z6482,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨(R u127 Z3292 127),(R (R Z7080 u74 74) u118 118),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z43 1) 18),Z3635,Z7347,(R u18 (R u1 Z43 1) 18)⟩,⟨(R (R Z1046 u17 17) u22 22),Z4722,(R (R Z1046 u17 17) u22 22),(R (R Z1046 u17 17) u22 22)⟩,⟨Z1977,(R (R Z5843 u106 106) u112 112),Z1977,Z1977⟩,⟨(R u127 Z2847 127),(R Z6683 u118 118),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u86 Z285 86),Z3832,Z7635,(R u86 Z285 86)⟩,⟨(R u26 (R u18 Z1306 18) 26),(R Z5131 u106 106),(R u26 (R u18 Z1306 18) 26),(R u26 (R u18 Z1306 18) 26)⟩,⟨Z2154,Z6066,Z2154,Z2154⟩,⟨(R u127 Z3063 127),Z6824,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u79 Z556 79),(R Z4164 u106 106),Z7758,(R u79 Z556 79)⟩,⟨Z1504,(R Z5283 u84 84),Z1504,Z1504⟩,⟨Z2361,Z6260,Z2361,Z2361⟩,⟨Z3203,Z6978,Z3203,Z3203⟩⟩,⟨⟨(R u15 Z737 15),Z4518,(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R Z1786 u36 36),(R (R Z5715 u36 36) u100 100),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨Z2594,(R Z6527 u118 118),Z2594,Z2594⟩,⟨Z3345,(R Z7113 u74 74),Z3345,Z3345⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3691,Z7396,(R u65 Z117 65)⟩,⟨(R Z1151 u24 24),(R Z4781 u84 84),(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨(R u40 Z2038 40),Z5918,(R u40 Z2038 40),(R u40 Z2038 40)⟩,⟨(R u49 Z2920 49),Z6708,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u79 Z331 79),Z3876,Z7659,(R u79 Z331 79)⟩,⟨Z1381,(R (R Z5155 u36 36) u100 100),Z1381,Z1381⟩,⟨Z2230,Z6098,Z2230,Z2230⟩,⟨Z3106,Z6843,Z3106,Z3106⟩⟩,⟨⟨(R u15 Z619 15),(R Z4212 u84 84),(R Z7817 u118 118),(R u15 Z619 15)⟩,⟨Z1542,(R (R Z5444 u36 36) u100 100),Z1542,Z1542⟩,⟨(R Z2399 u106 106),Z6336,(R Z2399 u106 106),(R Z2399 u106 106)⟩,⟨(R u63 Z3235 63),Z7008,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u79 Z757 79),(R (R Z4568 u36 36) u100 100),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1887,(R (R (R Z5764 u36 36) u100 100) u112 112),Z1887,Z1887⟩,⟨Z2645,Z6559,Z2645,Z2645⟩,⟨Z3418,(R Z7133 u74 74),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u76 Z172 76),Z3729,Z7487,(R u76 Z172 76)⟩,⟨(R u88 Z1218 88),(R (R Z4863 u36 36) u100 100),(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨Z2099,Z5990,Z2099,Z2099⟩,⟨Z2965,(R Z6736 u74 74),Z2965,Z2965⟩⟩,⟨⟨(R u88 Z391 88),(R Z3982 u84 84),(R Z7687 u118 118),(R u88 Z391 88)⟩,⟨(R u26 Z1409 26),(R (R (R Z5212 u36 36) u84 84) u100 100),(R u26 Z1409 26),(R u26 Z1409 26)⟩,⟨(R (R (R Z2289 u100 100) u106 106) u112 112),(R Z6127 u74 74),(R (R (R Z2289 u100 100) u106 106) u112 112),(R (R (R Z2289 u100 100) u106 106) u112 112)⟩,⟨Z3122,Z6880,Z3122,Z3122⟩⟩,⟨⟨Z669,Z4352,Z669,Z669⟩,⟨(R Z1631 u24 24),Z5606,(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u49 (R Z2524 u17 17) 49),Z6440,(R u49 (R Z2524 u17 17) 49),(R u49 (R Z2524 u17 17) 49)⟩,⟨(R u127 Z3258 127),(R Z7053 u74 74),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u26 (R u18 Z878 18) 26),(R Z4608 u112 112),(R u26 (R u18 Z878 18) 26),(R u26 (R u18 Z878 18) 26)⟩,⟨Z1923,(R (R Z5780 u36 36) u100 100),Z1923,Z1923⟩,⟨(R (R Z2698 u84 84) u100 100),(R Z6595 u118 118),(R (R Z2698 u84 84) u100 100),(R (R Z2698 u84 84) u100 100)⟩,⟨Z3510,(R Z7164 u74 74),Z3510,Z3510⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3536,(R Z7169 u74 74),(R u1 Z8 1)⟩,⟨Z923,Z4628,Z923,Z923⟩,⟨(R u40 Z1928 40),(R (R (R Z5785 u36 36) u100 100) u112 112),(R u40 Z1928 40),(R u40 Z1928 40)⟩,⟨(R u49 Z2706 49),Z6608,(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R u1 Z201 1),Z3741,Z7572,(R u1 Z201 1)⟩,⟨(R u88 (R Z1233 u84 84) 88),(R Z4869 u106 106),(R u88 (R Z1233 u84 84) 88),(R u88 (R Z1233 u84 84) 88)⟩,⟨Z2108,Z5998,Z2108,Z2108⟩,⟨(R u26 Z2980 26),(R Z6742 u74 74),(R u26 Z2980 26),(R u26 Z2980 26)⟩⟩,⟨⟨(R u1 Z414 1),Z4008,Z7694,(R u1 Z414 1)⟩,⟨(R u76 Z1439 76),(R (R Z5240 u84 84) u106 106),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨Z2326,(R Z6136 u74 74),Z2326,Z2326⟩,⟨(R u63 Z3127 63),(R Z6888 u74 74),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z690,(R (R Z4430 u36 36) u100 100),Z690,Z690⟩,⟨(R u88 Z1649 88),(R (R Z5614 u36 36) u100 100),(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨(R u113 Z2529 113),Z6455,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u63 Z3265 63),(R Z7062 u74 74),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3595,Z7331,(R u65 Z31 65)⟩,⟨Z979,Z4684,Z979,Z979⟩,⟨Z1944,(R Z5818 u106 106),Z1944,Z1944⟩,⟨Z2806,(R Z6667 u118 118),Z2806,Z2806⟩⟩,⟨⟨Z262,Z3795,Z7611,Z262⟩,⟨(R u26 (R u18 Z1290 18) 26),(R Z5064 u84 84),(R u26 (R u18 Z1290 18) 26),(R u26 (R u18 Z1290 18) 26)⟩,⟨Z2143,Z6028,Z2143,Z2143⟩,⟨(R u63 Z3031 63),Z6782,(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R u15 Z524 15),(R Z4124 u84 84),(R Z7730 u118 118),(R u15 Z524 15)⟩,⟨Z1490,(R (R (R Z5268 u36 36) u84 84) u100 100),Z1490,Z1490⟩,⟨Z2350,(R Z6166 u74 74),Z2350,Z2350⟩,⟨Z3182,Z6931,Z3182,Z3182⟩⟩,⟨⟨Z721,Z4482,Z721,Z721⟩,⟨(R Z1734 u36 36),(R (R Z5671 u36 36) u100 100),(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R u49 (R u18 Z2545 18) 49),Z6491,(R u49 (R u18 Z2545 18) 49),(R u49 (R u18 Z2545 18) 49)⟩,⟨(R Z3316 u112 112),(R Z7098 u74 74),(R Z3316 u112 112),(R Z3316 u112 112)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3644,Z7352,(R u65 Z68 65)⟩,⟨(R u86 Z1058 86),(R (R Z4758 u36 36) u100 100),(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨Z2016,(R (R Z5849 u106 106) u112 112),Z2016,Z2016⟩,⟨Z2859,Z6691,Z2859,Z2859⟩⟩,⟨⟨Z291,Z3854,(R Z7641 u118 118),Z291⟩,⟨Z1355,Z5139,Z1355,Z1355⟩,⟨Z2189,Z6082,Z2189,Z2189⟩,⟨Z3088,Z6829,Z3088,Z3088⟩⟩,⟨⟨(R u76 Z608 76),(R Z4176 u112 112),Z7763,(R u76 Z608 76)⟩,⟨(R u26 Z1513 26),(R (R Z5295 u84 84) u106 106),(R u26 Z1513 26),(R u26 Z1513 26)⟩,⟨Z2366,Z6284,Z2366,Z2366⟩,⟨Z3216,Z6987,Z3216,Z3216⟩⟩,⟨⟨(R u79 Z745 79),(R Z4538 u112 112),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1809,(R (R Z5753 u36 36) u100 100),Z1809,Z1809⟩,⟨(R u49 Z2608 49),Z6535,(R u49 Z2608 49),(R u49 Z2608 49)⟩,⟨Z3359,(R Z7118 u74 74),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3699,Z7422,(R u65 Z129 65)⟩,⟨(R u88 Z1159 88),Z4829,(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨(R u40 Z2046 40),(R Z5958 u74 74),(R u40 Z2046 40),(R u40 Z2046 40)⟩,⟨Z2935,Z6715,Z2935,Z2935⟩⟩,⟨⟨(R u79 Z344 79),Z3882,Z7674,(R u79 Z344 79)⟩,⟨Z1392,Z5164,Z1392,Z1392⟩,⟨Z2241,(R Z6110 u74 74),Z2241,Z2241⟩,⟨Z3111,Z6851,Z3111,Z3111⟩⟩,⟨⟨(R u15 Z632 15),(R Z4232 u84 84),Z7839,(R u15 Z632 15)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R (R Z5466 u36 36) u100 100) u106 106),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6347,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u63 Z3247 63),Z7015,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u15 Z766 15),(R (R Z4580 u36 36) u100 100),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1896,(R (R (R Z5769 u36 36) u100 100) u106 106),Z1896,Z1896⟩,⟨(R Z2668 u36 36),Z6566,(R Z2668 u36 36),(R Z2668 u36 36)⟩,⟨Z3458,(R Z7144 u74 74),Z3458,Z3458⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3543,Z7294,(R u65 Z19 65)⟩,⟨(R Z939 u17 17),Z4648,(R Z939 u17 17),(R Z939 u17 17)⟩,⟨Z1932,(R Z5796 u106 106),Z1932,Z1932⟩,⟨(R u113 Z2739 113),Z6618,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3758,(R Z7576 u118 118),(R u65 Z221 65)⟩,⟨(R u26 Z1241 26),(R Z4884 u106 106),(R u26 Z1241 26),(R u26 Z1241 26)⟩,⟨Z2128,Z6008,Z2128,Z2128⟩,⟨Z2992,(R (R Z6746 u74 74) u118 118),Z2992,Z2992⟩⟩,⟨⟨Z429,Z4016,Z7704,Z429⟩,⟨Z1455,(R (R (R Z5248 u36 36) u84 84) u100 100),Z1455,Z1455⟩,⟨Z2330,(R Z6148 u74 74),Z2330,Z2330⟩,⟨(R u63 Z3140 63),(R Z6892 u74 74),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z694,Z4440,Z694,Z694⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5621 u112 112),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2533 113),Z6462,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u63 Z3269 63),(R (R Z7066 u74 74) u118 118),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3615,Z7339,(R u1 Z36 1)⟩,⟨(R u18 Z986 18),Z4706,(R u18 Z986 18),(R u18 Z986 18)⟩,⟨Z1968,Z5825,Z1968,Z1968⟩,⟨(R u63 Z2824 63),Z6672,(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨(R Z272 u22 22),Z3811,Z7626,(R Z272 u22 22)⟩,⟨(R u26 (R u18 Z1297 18) 26),(R (R Z5069 u84 84) u112 112),(R u26 (R u18 Z1297 18) 26),(R u26 (R u18 Z1297 18) 26)⟩,⟨Z2147,Z6040,Z2147,Z2147⟩,⟨(R u127 Z3049 127),Z6807,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),(R (R Z4150 u36 36) u100 100),Z7745,(R u79 (R u76 Z539 76) 79)⟩,⟨Z1495,(R (R (R Z5272 u36 36) u84 84) u100 100),Z1495,Z1495⟩,⟨Z2354,Z6242,Z2354,Z2354⟩,⟨Z3196,Z6968,Z3196,Z3196⟩⟩,⟨⟨(R u15 Z727 15),(R Z4498 u112 112),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1757,(R (R Z5708 u36 36) u100 100),Z1757,Z1757⟩,⟨(R u49 Z2549 49),Z6504,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3320,(R (R Z7105 u74 74) u118 118),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3651,Z7361,(R u1 Z91 1)⟩,⟨(R u88 (R u86 Z1116 86) 88),Z4765,(R u88 (R u86 Z1116 86) 88),(R u88 (R u86 Z1116 86) 88)⟩,⟨(R Z2025 u104 104),(R Z5859 u112 112),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u40 Z2871 40),Z6698,(R u40 Z2871 40),(R u40 Z2871 40)⟩⟩,⟨⟨(R u15 Z308 15),Z3863,Z7647,(R u15 Z308 15)⟩,⟨Z1364,Z5147,Z1364,Z1364⟩,⟨Z2212,Z6088,Z2212,Z2212⟩,⟨Z3095,Z6835,Z3095,Z3095⟩⟩,⟨⟨(R u76 (R Z612 u74 74) 76),Z4186,Z7767,(R u76 (R Z612 u74 74) 76)⟩,⟨Z1529,(R Z5301 u84 84),Z1529,Z1529⟩,⟨Z2382,Z6292,Z2382,Z2382⟩,⟨(R Z3225 u118 118),Z6993,(R Z3225 u118 118),(R Z3225 u118 118)⟩⟩,⟨⟨(R u79 Z749 79),Z4546,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R Z1814 u100 100),(R (R (R Z5757 u36 36) u100 100) u112 112),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u113 Z2623 113),Z6547,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3378,(R Z7123 u74 74),Z3378,Z3378⟩⟩⟩,⟨⟨⟨Z147,Z3713,(R Z7432 u118 118),Z147⟩,⟨Z1167,(R Z4852 u106 106),Z1167,Z1167⟩,⟨(R u40 (R Z2053 u36 36) 40),Z5970,(R u40 (R Z2053 u36 36) 40),(R u40 (R Z2053 u36 36) 40)⟩,⟨(R u113 Z2947 113),Z6725,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u40 Z357 40),Z3895,(R Z7680 u118 118),(R u40 Z357 40)⟩,⟨(R u26 Z1396 26),(R (R Z5174 u106 106) u112 112),(R u26 Z1396 26),(R u26 Z1396 26)⟩,⟨Z2248,(R Z6119 u74 74),Z2248,Z2248⟩,⟨Z3115,Z6862,Z3115,Z3115⟩⟩,⟨⟨(R u79 Z647 79),(R Z4242 u84 84),Z7845,(R u79 Z647 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z5472 u36 36) u100 100),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6412,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3251 127),Z7028,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u79 Z786 79),(R (R Z4588 u36 36) u100 100),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1901,(R (R (R Z5773 u36 36) u100 100) u106 106),Z1901,Z1901⟩,⟨(R Z2673 u36 36),Z6580,(R Z2673 u36 36),(R Z2673 u36 36)⟩,⟨Z3488,(R Z7151 u74 74),Z3488,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3574,Z7306,(R u65 Z23 65)⟩,⟨(R Z964 u84 84),(R (R Z4658 u106 106) u112 112),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u40 Z1936 40),(R Z5801 u106 106),(R u40 Z1936 40),(R u40 Z1936 40)⟩,⟨(R Z2750 u118 118),(R Z6623 u118 118),(R Z2750 u118 118),(R Z2750 u118 118)⟩⟩,⟨⟨(R u65 Z232 65),Z3763,(R Z7586 u118 118),(R u65 Z232 65)⟩,⟨Z1273,(R Z4888 u106 106),Z1273,Z1273⟩,⟨(R Z2134 u106 106),Z6016,(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R (R Z3014 u90 90) u106 106),Z6768,(R (R Z3014 u90 90) u106 106),(R (R Z3014 u90 90) u106 106)⟩⟩,⟨⟨(R u65 Z450 65),Z4028,Z7711,(R u65 Z450 65)⟩,⟨Z1467,(R (R (R Z5258 u36 36) u84 84) u100 100),Z1467,Z1467⟩,⟨Z2341,(R Z6155 u74 74),Z2341,Z2341⟩,⟨(R u127 Z3154 127),(R Z6897 u74 74),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z706,(R Z4456 u112 112),Z706,Z706⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5659 u112 112),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2537 113),Z6474,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u63 Z3273 63),(R Z7071 u74 74),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3620,Z7343,(R u1 Z40 1)⟩,⟨Z1038,(R Z4714 u112 112),Z1038,Z1038⟩,⟨(R (R Z1974 u104 104) u118 118),(R Z5838 u106 106),(R (R Z1974 u104 104) u118 118),(R (R Z1974 u104 104) u118 118)⟩,⟨(R u127 Z2840 127),Z6678,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u86 Z281 86),Z3817,(R Z7632 u118 118),(R u86 Z281 86)⟩,⟨(R u26 (R u18 Z1303 18) 26),(R Z5120 u106 106),(R u26 (R u18 Z1303 18) 26),(R u26 (R u18 Z1303 18) 26)⟩,⟨Z2151,Z6060,Z2151,Z2151⟩,⟨(R u127 Z3057 127),Z6818,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u79 Z550 79),Z4158,Z7755,(R u79 Z550 79)⟩,⟨Z1500,(R (R (R Z5276 u36 36) u84 84) u100 100),Z1500,Z1500⟩,⟨Z2358,Z6252,Z2358,Z2358⟩,⟨Z3200,Z6973,Z3200,Z3200⟩⟩,⟨⟨(R u15 Z732 15),Z4512,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R (R Z1762 u100 100) u106 106),(R (R Z5712 u36 36) u100 100),(R (R Z1762 u100 100) u106 106),(R (R Z1762 u100 100) u106 106)⟩,⟨(R u113 Z2570 113),Z6519,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3325,(R Z7109 u74 74),Z3325,Z3325⟩⟩⟩,⟨⟨⟨Z113,Z3668,Z7392,Z113⟩,⟨Z1142,(R Z4775 u84 84),Z1142,Z1142⟩,⟨(R u40 Z2032 40),Z5902,(R u40 Z2032 40),(R u40 Z2032 40)⟩,⟨(R u88 Z2903 88),(R Z6704 u118 118),(R u88 Z2903 88),(R u88 Z2903 88)⟩⟩,⟨⟨(R u15 Z318 15),Z3873,Z7651,(R u15 Z318 15)⟩,⟨Z1371,(R (R Z5152 u36 36) u100 100),Z1371,Z1371⟩,⟨Z2223,(R Z6094 u118 118),Z2223,Z2223⟩,⟨Z3100,Z6839,Z3100,Z3100⟩⟩,⟨⟨(R u76 Z616 76),(R Z4206 u84 84),Z7807,(R u76 Z616 76)⟩,⟨Z1536,(R (R Z5309 u84 84) u112 112),Z1536,Z1536⟩,⟨(R (R Z2395 u106 106) u112 112),Z6316,(R (R Z2395 u106 106) u112 112),(R (R Z2395 u106 106) u112 112)⟩,⟨(R u63 Z3232 63),Z6998,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u79 Z753 79),(R (R Z4558 u36 36) u100 100),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1873,(R (R (R Z5761 u36 36) u100 100) u106 106),Z1873,Z1873⟩,⟨(R u113 Z2634 113),Z6555,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3412,(R Z7127 u74 74),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3725,Z7480,(R Z164 u36 36)⟩,⟨(R u88 (R u86 Z1211 86) 88),(R (R Z4860 u36 36) u100 100),(R u88 (R u86 Z1211 86) 88),(R u88 (R u86 Z1211 86) 88)⟩,⟨Z2086,Z5984,Z2086,Z2086⟩,⟨(R u113 Z2956 113),(R Z6732 u74 74),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u88 Z382 88),Z3939,Z7684,(R u88 Z382 88)⟩,⟨Z1403,Z5184,Z1403,Z1403⟩,⟨(R (R Z2266 u12 12) u36 36),(R Z6123 u74 74),(R (R Z2266 u12 12) u36 36),(R (R Z2266 u12 12) u36 36)⟩,⟨Z3119,Z6874,Z3119,Z3119⟩⟩,⟨⟨(R u79 Z658 79),(R (R Z4332 u36 36) u100 100),Z7850,(R u79 Z658 79)⟩,⟨(R Z1628 u24 24),Z5589,(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u49 Z2510 49),Z6432,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u127 Z3255 127),(R Z7034 u118 118),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z4600,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1919,(R (R Z5777 u36 36) u100 100),Z1919,Z1919⟩,⟨(R Z2695 u84 84),Z6590,(R Z2695 u84 84),(R Z2695 u84 84)⟩,⟨Z3496,(R (R Z7161 u74 74) u118 118),Z3496,Z3496⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3579,Z7324,(R u65 Z27 65)⟩,⟨Z969,(R Z4672 u106 106),Z969,Z969⟩,⟨(R u40 Z1940 40),(R Z5812 u112 112),(R u40 Z1940 40),(R u40 Z1940 40)⟩,⟨(R Z2776 u22 22),Z6654,(R Z2776 u22 22),(R Z2776 u22 22)⟩⟩,⟨⟨(R u65 Z239 65),Z3773,Z7596,(R u65 Z239 65)⟩,⟨(R Z1283 u90 90),(R Z5060 u84 84),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2139,(R Z6023 u118 118),Z2139,Z2139⟩,⟨Z3018,Z6776,Z3018,Z3018⟩⟩,⟨⟨(R u26 Z478 26),(R Z4036 u112 112),Z7723,(R u26 Z478 26)⟩,⟨Z1478,(R (R Z5264 u84 84) u112 112),Z1478,Z1478⟩,⟨Z2345,(R (R Z6162 u74 74) u118 118),Z2345,Z2345⟩,⟨(R u127 Z3165 127),Z6919,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z717,Z4470,Z717,Z717⟩,⟨Z1712,(R (R Z5664 u36 36) u100 100),Z1712,Z1712⟩,⟨Z2541,Z6484,Z2541,Z2541⟩,⟨(R u127 Z3294 127),(R Z7081 u74 74),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3637,Z7348,(R u1 Z44 1)⟩,⟨(R (R Z1048 u17 17) u22 22),Z4724,(R (R Z1048 u17 17) u22 22),(R (R Z1048 u17 17) u22 22)⟩,⟨(R u40 Z1978 40),(R Z5844 u106 106),(R u40 Z1978 40),(R u40 Z1978 40)⟩,⟨(R u127 Z2849 127),(R Z6684 u118 118),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u86 Z287 86),Z3835,Z7637,(R u86 Z287 86)⟩,⟨(R u26 (R u18 Z1308 18) 26),(R Z5134 u112 112),(R u26 (R u18 Z1308 18) 26),(R u26 (R u18 Z1308 18) 26)⟩,⟨Z2155,Z6068,Z2155,Z2155⟩,⟨Z3071,Z6825,Z3071,Z3071⟩⟩,⟨⟨(R u79 Z557 79),Z4166,Z7759,(R u79 Z557 79)⟩,⟨(R u26 Z1506 26),(R (R Z5285 u84 84) u106 106),(R u26 Z1506 26),(R u26 Z1506 26)⟩,⟨Z2362,Z6264,Z2362,Z2362⟩,⟨Z3209,Z6979,Z3209,Z3209⟩⟩,⟨⟨(R u15 Z741 15),Z4524,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R Z1787 u36 36),(R (R Z5716 u36 36) u100 100),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u49 Z2595 49),(R Z6528 u118 118),(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3351,(R Z7114 u74 74),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3692,(R Z7397 u118 118),(R u65 Z118 65)⟩,⟨(R Z1153 u24 24),(R Z4783 u84 84),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R u40 Z2039 40),Z5938,(R u40 Z2039 40),(R u40 Z2039 40)⟩,⟨(R u49 Z2921 49),(R Z6710 u118 118),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u79 Z334 79),Z3878,Z7662,(R u79 Z334 79)⟩,⟨Z1382,(R (R Z5156 u36 36) u100 100),Z1382,Z1382⟩,⟨Z2236,Z6099,Z2236,Z2236⟩,⟨Z3107,Z6844,Z3107,Z3107⟩⟩,⟨⟨(R u15 Z620 15),(R (R (R Z4214 u36 36) u84 84) u100 100),Z7833,(R u15 Z620 15)⟩,⟨(R u86 Z1546 86),(R (R Z5454 u36 36) u100 100),(R u86 Z1546 86),(R u86 Z1546 86)⟩,⟨(R (R Z2400 u106 106) u112 112),Z6338,(R (R Z2400 u106 106) u112 112),(R (R Z2400 u106 106) u112 112)⟩,⟨(R u63 Z3237 63),Z7011,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z758,(R (R Z4572 u36 36) u100 100),Z758,Z758⟩,⟨Z1891,(R (R Z5765 u36 36) u100 100),Z1891,Z1891⟩,⟨Z2647,Z6560,Z2647,Z2647⟩,⟨Z3420,(R Z7134 u74 74),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u76 Z178 76),Z3733,(R Z7488 u118 118),(R u76 Z178 76)⟩,⟨(R u88 (R u86 Z1222 86) 88),(R (R (R Z4864 u36 36) u100 100) u112 112),(R u88 (R u86 Z1222 86) 88),(R u88 (R u86 Z1222 86) 88)⟩,⟨Z2102,Z5991,Z2102,Z2102⟩,⟨Z2968,(R Z6737 u74 74),Z2968,Z2968⟩⟩,⟨⟨(R u88 Z393 88),Z3998,Z7689,(R u88 Z393 88)⟩,⟨Z1412,(R Z5213 u84 84),Z1412,Z1412⟩,⟨Z2295,(R Z6128 u74 74),Z2295,Z2295⟩,⟨Z3123,(R Z6881 u118 118),Z3123,Z3123⟩⟩,⟨⟨Z671,(R Z4356 u112 112),Z671,Z671⟩,⟨(R u88 Z1643 88),(R (R Z5608 u36 36) u100 100),(R u88 Z1643 88),(R u88 Z1643 88)⟩,⟨(R u113 Z2525 113),(R Z6444 u118 118),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u127 Z3259 127),(R Z7055 u74 74),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u26 (R u18 Z879 18) 26),Z4612,(R u26 (R u18 Z879 18) 26),(R u26 (R u18 Z879 18) 26)⟩,⟨Z1924,(R (R Z5781 u36 36) u100 100),Z1924,Z1924⟩,⟨(R (R Z2699 u84 84) u100 100),(R Z6596 u118 118),(R (R Z2699 u84 84) u100 100),(R (R Z2699 u84 84) u100 100)⟩,⟨Z3517,(R (R Z7165 u74 74) u118 118),Z3517,Z3517⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34745 ok34745)
