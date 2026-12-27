import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H4_R1_H4_R1_H1_R1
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
private def s31317 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3408241) (lf 155653) (lf 155653)) (node (lf 1315073083908046852) (lf 1135039055815114776) (lf 1315073083908046852) (lf 1315073083908046852)) (node (lf 13893165199) (lf 1098983321835044876) (lf 13893165199) (lf 13893165199)) (node (lf 1675403390463279188) (lf 945830694041813000) (lf 1675403390463279188) (lf 1675403390463279188))) (node (node (lf 79791760605869319544422404) (lf 1008895937198424092) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 10994736874783047434250) (lf 927833887450136616) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 16577650887) (lf 860285396503117862) (lf 16577650887) (lf 16577650887)) (node (lf 14020102025499227619388) (lf 747678905225494548) (lf 14020102025499227619388) (lf 14020102025499227619388))) (node (node (lf 1204243) (lf 123158389325896) (lf 1204243) (lf 1204243)) (node (lf 65424633258007) (lf 8855392018564662329398) (lf 65424633258007) (lf 65424633258007)) (node (lf 1925349) (lf 882803389875388466) (lf 1925349) (lf 1925349)) (node (lf 3244301) (lf 134155183489060) (lf 3244301) (lf 3244301))) (node (node (lf 1286173) (lf 837748700360425488) (lf 1286173) (lf 1286173)) (node (lf 1613893) (lf 74773166424072) (lf 1613893) (lf 1613893)) (node (lf 13355992209000575352874) (lf 1098987168514957382) (lf 13355992209000575352874) (lf 13355992209000575352874)) (node (lf 3260741) (lf 7453367412465659838520) (lf 3260741) (lf 3260741)))) (node (node (node (lf 1335435) (lf 3416479) (lf 1335435) (lf 1335435)) (node (lf 100616656707719) (lf 8855220867485170778140) (lf 100616656707719) (lf 100616656707719)) (node (lf 63227757748243) (lf 1004410478975811604) (lf 63227757748243) (lf 63227757748243)) (node (lf 2023543) (lf 120955406352392) (lf 2023543) (lf 2023543))) (node (node (lf 11476770955) (lf 1008898686447255592) (lf 11476770955) (lf 11476770955)) (node (lf 11142049619144025096206) (lf 8265105207707556298792) (lf 11142049619144025096206) (lf 11142049619144025096206)) (node (lf 120410684874907) (lf 122610311807014) (lf 120410684874907) (lf 120410684874907)) (node (lf 1056863) (lf 8560117993903508357140) (lf 1056863) (lf 1056863))) (node (node (lf 10182728842672787832836) (lf 1008923977362178134) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 3825541145) (lf 8265105217603160948794) (lf 3825541145) (lf 3825541145)) (node (lf 7047258181) (lf 909828286174543928) (lf 7047258181) (lf 7047258181)) (node (lf 3375389) (lf 7305793449980110340134) (lf 3375389) (lf 3375389))) (node (node (lf 990879889489084556) (lf 9298239956233342550032) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 98530627489893313900199942) (lf 945860934235734024) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 2072805) (lf 1044957723190165586) (lf 2072805) (lf 2072805)) (node (lf 3244363) (lf 909834881834975292) (lf 3244363) (lf 3244363)))) (node (node (node (lf 9463472261) (lf 878304191582781456) (lf 9463472261) (lf 9463472261)) (node (lf 57727112241189) (lf 8265069172313467502620) (lf 57727112241189) (lf 57727112241189)) (node (lf 64327135158341) (lf 105014500835364) (lf 64327135158341) (lf 64327135158341)) (node (lf 2023657) (lf 666609713080860684) (lf 2023657) (lf 2023657))) (node (node (lf 10537246853) (lf 954858789453594670) (lf 10537246853) (lf 10537246853)) (node (lf 3288670225) (lf 7822257252446690033710) (lf 3288670225) (lf 3288670225)) (node (lf 139103322218653) (lf 120959098241066) (lf 139103322218653) (lf 139103322218653)) (node (lf 2023615) (lf 990907376675209236) (lf 2023615) (lf 2023615))) (node (node (lf 5838921751) (lf 927820693310210064) (lf 5838921751) (lf 5838921751)) (node (lf 138001260109979) (lf 7896161339924160348238) (lf 138001260109979) (lf 138001260109979)) (node (lf 7986798663) (lf 134148203995196) (lf 7986798663) (lf 7986798663)) (node (lf 3326247) (lf 97860561813552) (lf 3326247) (lf 3326247))) (node (node (lf 1269911) (lf 1008898681950502936) (lf 1269911) (lf 1269911)) (node (lf 57729259970569) (lf 76972189581324) (lf 57729259970569) (lf 57729259970569)) (node (lf 16040911023) (lf 7305541231908302716936) (lf 16040911023) (lf 16040911023)) (node (lf 3424597) (lf 8560235113882099269700) (lf 3424597) (lf 3424597)))) (node (node (node (lf 13355835527) (lf 113262784528408) (lf 13355835527) (lf 13355835527)) (node (lf 57728185999369) (lf 9297942731852075089960) (lf 57728185999369) (lf 57728185999369)) (node (lf 14832803989) (lf 111063492804644) (lf 14832803989) (lf 14832803989)) (node (lf 8389615675) (lf 7305739392490930634764) (lf 8389615675) (lf 8389615675))) (node (node (lf 9346855575561) (lf 981891933365026870) (lf 9346855575561) (lf 9346855575561)) (node (lf 16308986035) (lf 8265105211006091182126) (lf 16308986035) (lf 16308986035)) (node (lf 193522637217886) (lf 111063492804656) (lf 193522637217886) (lf 193522637217886)) (node (lf 17248952545) (lf 101159096746020) (lf 17248952545) (lf 17248952545))) (node (node (lf 1269787) (lf 756683907067609104) (lf 1269787) (lf 1269787)) (node (lf 3825606689) (lf 8855446079352376918102) (lf 3825606689) (lf 3825606689)) (node (lf 62129453998121) (lf 1098986074036666436) (lf 62129453998121) (lf 62129453998121)) (node (lf 3359031) (lf 1098986069003108400) (lf 3359031) (lf 3359031))) (node (node (lf 270361) (lf 954865381221548056) (lf 270361) (lf 270361)) (node (lf 1053962173398212802) (lf 882810539720867852) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 7852679219) (lf 891787497707962376) (lf 7852679219) (lf 7852679219)) (lf 3490145)))) (node (node (node (node (lf 155659) (lf 3506545) (lf 155659) (lf 155659)) (node (lf 1315106069256880132) (lf 756690504137375772) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 16174932113) (lf 122605478903828) (lf 16174932113) (lf 16174932113)) (node (lf 16443662549) (lf 7748434226463977652232) (lf 16443662549) (lf 16443662549))) (node (node (lf 79174032212100) (lf 783718705078321192) (lf 79174032212100) (lf 79174032212100)) (node (lf 15772016811) (lf 1080956277062434856) (lf 15772016811) (lf 15772016811)) (node (lf 1761493) (lf 105014501015590) (lf 1761493) (lf 1761493)) (node (lf 1711438235534524476) (lf 765693304540315668) (lf 1711438235534524476) (lf 1711438235534524476))) (node (node (lf 10134659219) (lf 954876383787122766) (lf 10134659219) (lf 10134659219)) (node (lf 101717107957927) (lf 8855446061760190873654) (lf 101717107957927) (lf 101717107957927)) (node (lf 1925351) (lf 945860937054306354) (lf 1925351) (lf 1925351)) (node (lf 3490065) (lf 828753594659766310) (lf 3490065) (lf 3490065))) (node (node (lf 10478020867438799962132) (lf 963849490866438160) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 5704818693) (lf 860288693024784392) (lf 5704818693) (lf 5704818693)) (node (lf 1925291) (lf 120959835824202) (lf 1925291) (lf 1925291)) (node (lf 3211591) (lf 9002893914660080746552) (lf 3211591) (lf 3211591)))) (node (node (node (lf 7158066364012550996100) (lf 3359103) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 127005875364007) (lf 7822239228152575868956) (lf 127005875364007) (lf 127005875364007)) (node (lf 102158438020455122562727954) (lf 909832138022010900) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 2023667) (lf 7748515291257270468616) (lf 2023667) (lf 2023667))) (node (node (lf 11476885643) (lf 1134999476013858856) (lf 11476885643) (lf 11476885643)) (node (lf 11142328842320922066958) (lf 8855446054063609479208) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 8191345281055680184474) (lf 1098983323579875366) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 909407) (lf 909808493555843092) (lf 909407) (lf 909407))) (node (node (lf 10182981046451145187332) (lf 1008926176385433690) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 1515689) (lf 1135020364117164104) (lf 1515689) (lf 1515689)) (node (lf 6778560549) (lf 120958627864632) (lf 6778560549) (lf 6778560549)) (node (lf 3359007) (lf 8560181054193896308774) (lf 3359007) (lf 3359007))) (node (node (lf 270351) (lf 954848888546885656) (lf 270351) (lf 270351)) (node (lf 127008023109831) (lf 120955406639112) (lf 127008023109831) (lf 127008023109831)) (node (lf 7584211047) (lf 127558113624159) (lf 7584211047) (lf 7584211047)) (node (lf 3408207) (lf 120959567183932) (lf 3408207) (lf 3408207)))) (node (node (node (lf 13221601413) (lf 963877532305375248) (lf 13221601413) (lf 13221601413)) (node (lf 31338833174537) (lf 8265105201110486532124) (lf 31338833174537) (lf 31338833174537)) (node (lf 1531287650685304852) (lf 6375735332) (lf 1531287650685304852) (lf 1531287650685304852)) (node (lf 2105589) (lf 7231790286609372577804) (lf 2105589) (lf 2105589))) (node (node (lf 5301739535) (lf 981891932828155950) (lf 5301739535) (lf 5301739535)) (node (lf 11216124826914795094032) (lf 927837185985019950) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 1135030266232520860) (lf 105015306240048) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 2105473) (lf 91262686642212) (lf 2105473) (lf 2105473))) (node (node (lf 14429642887) (lf 1008885487810838544) (lf 14429642887) (lf 14429642887)) (node (lf 1126004372998078618) (lf 8265105228598277226574) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 15638257863) (lf 909834889686761540) (lf 15638257863) (lf 15638257863)) (node (lf 3260715) (lf 909828284765110320) (lf 3260715) (lf 3260715))) (node (node (lf 1237135) (lf 95662343831576) (lf 1237135) (lf 1237135)) (node (lf 1663051) (lf 1004393985764278284) (lf 1663051) (lf 1663051)) (node (lf 1657395039200723048) (lf 6789068426640514777096) (lf 1657395039200723048) (lf 1657395039200723048)) (node (lf 3490135) (lf 990902981984075846) (lf 3490135) (lf 3490135)))) (node (node (node (lf 7305658333200028598407) (lf 123158389325848) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 128104447402121) (lf 7822239234749645635624) (lf 128104447402121) (lf 128104447402121)) (node (lf 134705007206597) (lf 115455096930340) (lf 134705007206597) (lf 134705007206597)) (node (lf 16980599027) (lf 990899679556829196) (lf 16980599027) (lf 16980599027))) (node (node (lf 10035244958226898321416) (lf 1135014320695902262) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 12416606357) (lf 9298167915131978907694) (lf 12416606357) (lf 12416606357)) (node (lf 1843421) (lf 115455096930352) (lf 1843421) (lf 1843421)) (node (lf 3260675) (lf 1044936275599491108) (lf 3260675) (lf 3260675))) (node (node (lf 3959644179) (lf 9297915697060171284496) (lf 3959644179) (lf 3959644179)) (node (lf 1441222253529727008) (lf 860264503768612872) (lf 1441222253529727008) (lf 1441222253529727008)) (node (lf 13282128667113555558440) (lf 909835982755938374) (lf 13282128667113555558440) (lf 13282128667113555558440)) (node (lf 3391803) (lf 120960372588592) (lf 3391803) (lf 3391803))) (node (node (lf 794657) (lf 123151745351704) (lf 794657) (lf 794657)) (node (lf 8634058124478159274122) (lf 891789698409218060) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16443662547) (lf 747672308155727880) (lf 16443662547) (lf 16443662547)) (lf 3195235)))) (node (node (node (node (lf 1204357) (lf 3309941) (lf 1204357) (lf 1204357)) (node (lf 56628540203047) (lf 8264898035527627112476) (lf 56628540203047) (lf 56628540203047)) (node (lf 16107815056) (lf 105013292957716) (lf 16107815056) (lf 16107815056)) (node (lf 16980549861) (lf 7231952413996934955016) (lf 16980549861) (lf 16980549861))) (node (node (lf 92368641532036) (lf 837761900606865448) (lf 92368641532036) (lf 92368641532036)) (node (lf 8633913991695749628042) (lf 8265069178910537269288) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 1794139) (lf 1004410480183771174) (lf 1794139) (lf 1794139)) (node (lf 17249050869) (lf 945837291111579668) (lf 17249050869) (lf 17249050869))) (node (node (lf 12013723795) (lf 1080977173353726030) (lf 12013723795) (lf 12013723795)) (node (lf 7010591510958326464662) (lf 1008908577555415098) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1990891) (lf 1044957721042681906) (lf 1990891) (lf 1990891)) (node (lf 3293461) (lf 909818389160394790) (lf 3293461) (lf 3293461))) (node (node (lf 121506572230797) (lf 1134986279256653840) (lf 121506572230797) (lf 121506572230797)) (node (lf 125357547602052) (lf 882780300131205128) (lf 125357547602052) (lf 125357547602052)) (node (lf 16846250155) (lf 1044957722653294666) (lf 16846250155) (lf 16846250155)) (node (lf 3342663) (lf 8560181064089500958776) (lf 3342663) (lf 3342663)))) (node (node (node (lf 2483101701) (lf 13086818339) (lf 2483101701) (lf 2483101701)) (node (lf 8486322024707362447522) (lf 7822257242551085383708) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 120410953375891) (lf 1004418175557320724) (lf 120410953375891) (lf 120410953375891)) (node (lf 16577880279) (lf 990900778800037896) (lf 16577880279) (lf 16577880279))) (node (node (lf 1140957195) (lf 837765192095219747) (lf 1140957195) (lf 1140957195)) (node (lf 855780147877691534) (lf 819750794525327406) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 123709890978005) (lf 93464864096298) (lf 123709890978005) (lf 123709890978005)) (node (lf 2105583) (lf 7305793440084505690132) (lf 2105583) (lf 2105583))) (node (node (lf 10537312389) (lf 1135030262339436640) (lf 10537312389) (lf 10537312389)) (node (lf 33539064422427) (lf 1008923970718318664) (lf 33539064422427) (lf 33539064422427)) (node (lf 2007269) (lf 1099000916973879352) (lf 2007269) (lf 2007269)) (node (lf 3195173) (lf 9002956955159259398182) (lf 3195173) (lf 3195173))) (node (node (lf 188431) (lf 783718697226534936) (lf 188431) (lf 188431)) (node (lf 1035945575865442498) (lf 1044957718224109576) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 7449731119) (lf 134155385667700) (lf 7449731119) (lf 7449731119)) (node (lf 3539279) (lf 134155183489084) (lf 3539279) (lf 3539279)))) (node (node (node (lf 2617319431) (lf 1135014318145765392) (lf 2617319431) (lf 2617319431)) (node (lf 26940786647049) (lf 6715398561528040243240) (lf 26940786647049) (lf 26940786647049)) (node (lf 16443416787) (lf 105015708942372) (lf 16443416787) (lf 16443416787)) (node (lf 2007225) (lf 882782497342259212) (lf 2007225) (lf 2007225))) (node (node (lf 11745239183) (lf 1080971124630487086) (lf 11745239183) (lf 11745239183)) (node (lf 11289668611578869858322) (lf 1008901980485648430) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 778331) (lf 12818284592) (lf 778331) (lf 778331)) (node (lf 8657969249) (lf 120957419438116) (lf 8657969249) (lf 8657969249))) (node (node (lf 31337759301641) (lf 6420169578360718196752) (lf 31337759301641) (lf 31337759301641)) (node (lf 8389107771) (lf 8265105231896812109908) (lf 8389107771) (lf 8389107771)) (node (lf 16577781959) (lf 945863680263340100) (lf 16577781959) (lf 16577781959)) (node (lf 3440943) (lf 1098979471933243440) (lf 3440943) (lf 3440943))) (node (node (lf 1826959) (lf 1008901980485435416) (lf 1826959) (lf 1826959)) (node (lf 7181393995) (lf 76972189679628) (lf 7181393995) (lf 7181393995)) (node (lf 13577380161132323209264) (lf 7748299118475156291592) (lf 13577380161132323209264) (lf 13577380161132323209264)) (node (lf 3473755) (lf 1098999268645961798) (lf 3473755) (lf 3473755)))) (node (node (node (lf 22541666164741) (lf 878294296783290396) (lf 22541666164741) (lf 22541666164741)) (node (lf 127554691580040) (lf 8855256902879259574312) (lf 127554691580040) (lf 127554691580040)) (node (lf 9003002017000365523092) (lf 14967078948) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16846315739) (lf 1044956069225103372) (lf 16846315739) (lf 16846315739))) (node (node (lf 79724190736521) (lf 1008913531397734458) (lf 79724190736521) (lf 79724190736521)) (node (lf 12349489300) (lf 8855274924974350483510) (lf 12349489300) (lf 12349489300)) (node (lf 843877) (lf 14967078960) (lf 843877) (lf 843877)) (node (lf 3350935) (lf 1044942872669356068) (lf 3350935) (lf 3350935))) (node (node (lf 12550643867) (lf 7822203192758487072784) (lf 12550643867) (lf 12550643867)) (node (lf 565315) (lf 666607518017028104) (lf 565315) (lf 565315)) (node (lf 132506789404841) (lf 1004418178912763974) (lf 132506789404841) (lf 132506789404841)) (node (lf 3408193) (lf 7305793456577180106802) (lf 3408193) (lf 3408193))) (node (node (lf 123156108116112) (lf 1135020364117164056) (lf 123156108116112) (lf 123156108116112)) (node (lf 22280699916) (lf 945860934504169484) (lf 22280699916) (lf 22280699916)) (node (lf 16846315731) (lf 7231889363602151653384) (lf 16846315731) (lf 16846315731)) (lf 3342691)))) (node (node (node (node (lf 1204359) (lf 3187075) (lf 1204359) (lf 1204359)) (node (lf 88859811120682653817520134) (lf 6862972507520915324956) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1728595) (lf 1004403881905946644) (lf 1728595) (lf 1728595)) (node (lf 2007269) (lf 8560117987306438590472) (lf 2007269) (lf 2007269))) (node (node (lf 5033517067) (lf 954870334661230632) (lf 5033517067) (lf 5033517067)) (node (lf 26941189349415) (lf 8043735271623384268840) (lf 26941189349415) (lf 26941189349415)) (node (lf 138003542139091) (lf 945860936248999974) (lf 138003542139091) (lf 138003542139091)) (node (lf 1153060609606975708) (lf 7305739396888977145876) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 14161436819) (lf 1008922877850550356) (lf 14161436819) (lf 14161436819)) (node (lf 9076653868811560468630) (lf 8265069188806141919290) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1990819) (lf 1004410481391730744) (lf 1990819) (lf 1990819)) (node (lf 3424537) (lf 7231952430489609371686) (lf 3424537) (lf 3424537))) (node (node (lf 121506572181645) (lf 9298113855443775946768) (lf 121506572181645) (lf 121506572181645)) (node (lf 47834058006599) (lf 1004411577682149384) (lf 47834058006599) (lf 47834058006599)) (node (lf 2072811) (lf 120960372695122) (lf 2072811) (lf 2072811)) (node (lf 3490121) (lf 9002956965054864048184) (lf 3490121) (lf 3490121)))) (node (node (node (lf 4630618117) (lf 878294295977984016) (lf 4630618117) (lf 4630618117)) (node (lf 1384489) (lf 1008892084880998428) (lf 1384489) (lf 1384489)) (node (lf 8929188018558074372242) (lf 1044916484390510612) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16577650871) (lf 9002956938666584981512) (lf 16577650871) (lf 16577650871))) (node (node (lf 9731940491) (lf 95668450951214) (lf 9731940491) (lf 9731940491)) (node (lf 3288719401) (lf 8264961095818015064110) (lf 3288719401) (lf 3288719401)) (node (lf 121510733455517) (lf 909832139498405930) (lf 121510733455517) (lf 121510733455517)) (node (lf 2056431) (lf 990900779605344276) (lf 2056431) (lf 2056431))) (node (node (lf 954848892909928580) (lf 783705503086870544) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 11585104750433446281242) (lf 1080983764853276744) (lf 11585104750433446281242) (lf 11585104750433446281242)) (node (lf 7449944167) (lf 122608834625596) (lf 7449944167) (lf 7449944167)) (node (lf 3326245) (lf 7305793452179133595690) (lf 3326245) (lf 3326245))) (node (node (lf 1319063) (lf 927833887449874456) (lf 1319063) (lf 1319063)) (node (lf 8486466157489704943750) (lf 860268902083624972) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16175194287) (lf 5460866824533992112136) (lf 16175194287) (lf 16175194287)) (node (lf 3277139) (lf 8560181070686570725444) (lf 3277139) (lf 3277139)))) (node (node (node (lf 10134560903) (lf 107214061027352) (lf 10134560903) (lf 10134560903)) (node (lf 57727112224777) (lf 7822203205952626606120) (lf 57727112224777) (lf 57727112224777)) (node (lf 121510330785941) (lf 107758515421220) (lf 121510330785941) (lf 121510330785941)) (node (lf 1908921) (lf 828739301008605196) (lf 1908921) (lf 1908921))) (node (node (lf 11745222791) (lf 107214598111286) (lf 11745222791) (lf 11745222791)) (node (lf 12550856883) (lf 7896161322331974303790) (lf 12550856883) (lf 12550856883)) (node (lf 1827035) (lf 122608700391472) (lf 1827035) (lf 1827035)) (node (lf 17249050865) (lf 107756703318052) (lf 17249050865) (lf 17249050865))) (node (node (lf 10330428900450345598996) (lf 7822122127965194256400) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 1564855) (lf 8855446078252865290324) (lf 1564855) (lf 1564855)) (node (lf 1908841) (lf 122610312052804) (lf 1908841) (lf 1908841)) (node (lf 3162419) (lf 891820483057057840) (lf 3162419) (lf 3162419))) (node (node (lf 2214830097) (lf 954863182198259736) (lf 2214830097) (lf 2214830097)) (node (lf 58829979607051) (lf 860288693293219852) (lf 58829979607051) (lf 58829979607051)) (node (lf 1974505) (lf 747672307484622856) (lf 1974505) (lf 1974505)) (node (lf 3375457) (lf 1044956073922723922) (lf 3375457) (lf 3375457)))) (node (node (node (lf 40134926016521) (lf 837759151358033948) (lf 40134926016521) (lf 40134926016521)) (node (lf 1400875) (lf 7822257249148155150376) (lf 1400875) (lf 1400875)) (node (lf 12618104422856248573974) (lf 134148203995172) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 16846119099) (lf 81367887282196) (lf 16846119099) (lf 16846119099))) (node (node (lf 9731940489) (lf 116561319460936) (lf 9731940489) (lf 9731940489)) (node (lf 16376021140) (lf 1080963973643829302) (lf 16376021140) (lf 16376021140)) (node (lf 942183) (lf 134148203995184) (lf 942183) (lf 942183)) (node (lf 3260681) (lf 120959835652132) (lf 3260681) (lf 3260681))) (node (node (lf 12550627467) (lf 9297942718657935556624) (lf 12550627467) (lf 12550627467)) (node (lf 1614019) (lf 860278797419986952) (lf 1614019) (lf 1614019)) (node (lf 16175145129) (lf 1044943978019749958) (lf 16175145129) (lf 16175145129)) (node (lf 3522881) (lf 891813885987225656) (lf 3522881) (lf 3522881))) (node (node (lf 417827) (lf 1008923970718318616) (lf 417827) (lf 417827)) (node (lf 13893198023) (lf 122610311593996) (lf 13893198023) (lf 13893198023)) (node (lf 2007157) (lf 828737101985349640) (lf 2007157) (lf 2007157)) (lf 3342697))))) (node (node (node (node (node (lf 286725) (lf 3441009) (lf 286725) (lf 286725)) (node (lf 1315106069458231330) (lf 6420223628153316507676) (lf 1315106069458231330) (lf 1315106069458231330)) (node (lf 8781650092016033906830) (lf 1098955282677751820) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 13724936101522781798484) (lf 120955406254088) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 92918464454791) (lf 1008913529384468508) (lf 92918464454791) (lf 92918464454791)) (node (lf 10994736881380117200906) (lf 954855485617012776) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 14430036119) (lf 1004400584578973734) (lf 14430036119) (lf 14430036119)) (node (lf 14020102025499227619388) (lf 6789149498030877360148) (lf 14020102025499227619388) (lf 14020102025499227619388))) (node (node (lf 3422724115) (lf 131952334995528) (lf 3422724115) (lf 3422724115)) (node (lf 11437233557518980268054) (lf 9298113876334496874550) (lf 11437233557518980268054) (lf 11437233557518980268054)) (node (lf 1990885) (lf 1004410480989077554) (lf 1990885) (lf 1990885)) (node (lf 3293453) (lf 1099005860212703268) (lf 3293453) (lf 3293453))) (node (node (lf 33537050976269) (lf 8855274904083629555728) (lf 33537050976269) (lf 33537050976269)) (node (lf 5704851525) (lf 122604673695752) (lf 5704851525) (lf 5704851525)) (node (lf 1958123) (lf 1099000917913403462) (lf 1958123) (lf 1958123)) (node (lf 3293509) (lf 7748515317645549535288) (lf 3293509) (lf 3293509)))) (node (node (node (lf 1597579) (lf 3441021) (lf 1597579) (lf 1597579)) (node (lf 127005875314855) (lf 9297942725255005323292) (lf 127005875314855) (lf 127005875314855)) (node (lf 102158438020456222141603906) (lf 891817739512496148) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 7986896983) (lf 1044909887320457224) (lf 7986896983) (lf 7986896983))) (node (node (lf 13624254603) (lf 1008913530189774888) (lf 13624254603) (lf 13624254603)) (node (lf 11142328842871013457958) (lf 8855401018067335692328) (lf 11142328842871013457958) (lf 11142328842871013457958)) (node (lf 138003407855771) (lf 1044940128051331110) (lf 138003407855771) (lf 138003407855771)) (node (lf 1007735) (lf 9002839851673342902292) (lf 1007735) (lf 1007735))) (node (node (lf 10182981046451145187346) (lf 1080981571400237142) (lf 10182981046451145187346) (lf 10182981046451145187346)) (node (lf 12416639145) (lf 9298167921729048674362) (lf 12416639145) (lf 12416639145)) (node (lf 7047258149) (lf 945860937456959544) (lf 7047258149) (lf 7047258149)) (node (lf 3391773) (lf 990899681301659686) (lf 3391773) (lf 3391773))) (node (node (lf 990878240020267148) (lf 756690501989793816) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 98531217785703672605851654) (lf 945830694914506760) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 138554573144292) (lf 1098993770618060882) (lf 138554573144292) (lf 138554573144292)) (node (lf 3342667) (lf 120959432949820) (lf 3342667) (lf 3342667)))) (node (node (node (lf 10000343173) (lf 107212047974416) (lf 10000343173) (lf 10000343173)) (node (lf 31339370061863) (lf 8265096193911231774748) (lf 31339370061863) (lf 31339370061863)) (node (lf 46734814781461) (lf 122606686879780) (lf 46734814781461) (lf 46734814781461)) (node (lf 16577798329) (lf 666609713886167052) (lf 16577798329) (lf 16577798329))) (node (node (lf 702640716170477700) (lf 954870335063883822) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 7583703081) (lf 8264979110216524578862) (lf 7583703081) (lf 7583703081)) (node (lf 139103053717661) (lf 1044940128319766570) (lf 139103053717661) (lf 139103053717661)) (node (lf 1958111) (lf 1044956069761974292) (lf 1958111) (lf 1958111))) (node (node (lf 12282159251) (lf 954842291477086224) (lf 12282159251) (lf 12282159251)) (node (lf 138001260044443) (lf 8265096221399022469198) (lf 138001260044443) (lf 138001260044443)) (node (lf 6912794663) (lf 891820491177246788) (lf 6912794663) (lf 6912794663)) (node (lf 3424553) (lf 101159096746032) (lf 3424553) (lf 3424553))) (node (node (lf 1269903) (lf 1080956277062172696) (lf 1269903) (lf 1269903)) (node (lf 1477220814650114056) (lf 122604942032908) (lf 1477220814650114056) (lf 1477220814650114056)) (node (lf 16040714415) (lf 990868892962357256) (lf 16040714415) (lf 16040714415)) (node (lf 3359063) (lf 1044956072983199812) (lf 3359063) (lf 3359063)))) (node (node (node (lf 11208417415) (lf 116561319460888) (lf 11208417415) (lf 11208417415)) (node (lf 89464347826477860678582280) (lf 6863008542915004121128) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 16443416773) (lf 111057050353700) (lf 16443416773) (lf 16443416773)) (node (lf 8255332411) (lf 990893082486964236) (lf 8255332411) (lf 8255332411))) (node (node (lf 26939175854089) (lf 1008913531129298998) (lf 26939175854089) (lf 26939175854089)) (node (lf 102816619585683) (lf 8855401021365870575662) (lf 102816619585683) (lf 102816619585683)) (node (lf 1585337444088922144) (lf 111057050353712) (lf 1585337444088922144) (lf 1585337444088922144)) (node (lf 3162371) (lf 882806686598234148) (lf 3162371) (lf 3162371))) (node (node (lf 1946378251) (lf 7822176171160722800656) (lf 1946378251) (lf 1946378251)) (node (lf 8657510449) (lf 9298167937122211463254) (lf 8657510449) (lf 8657510449)) (node (lf 13282160193960349040712) (lf 1098986069003329604) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3424567) (lf 120959567183920) (lf 3424567) (lf 3424567))) (node (node (lf 6509830169) (lf 1080966172666970136) (lf 6509830169) (lf 6509830169)) (node (lf 981897982089117834) (lf 882782499154460684) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 7718199347) (lf 909801896485879816) (lf 7718199347) (lf 7718199347)) (lf 3514795)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3539313) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1368103) (lf 7600815248872875294748) (lf 1368103) (lf 1368103)) (node (lf 16175079569) (lf 860278798225293332) (lf 16175079569) (lf 16175079569)) (node (lf 2007283) (lf 990889783683596296) (lf 2007283) (lf 2007283))) (node (node (lf 756683911430455428) (lf 878297596123529256) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 12550758539) (lf 1134999473396187176) (lf 12550758539) (lf 12550758539)) (node (lf 1843415) (lf 122606687060006) (lf 1843415) (lf 1843415)) (node (lf 16980599029) (lf 828743699055116308) (lf 16980599029) (lf 16980599029))) (node (node (lf 10403094675) (lf 963883583041880142) (lf 10403094675) (lf 10403094675)) (node (lf 101717107859607) (lf 9298167919530025418806) (lf 101717107859607) (lf 101717107859607)) (node (lf 1990887) (lf 120958225211442) (lf 1990887) (lf 1990887)) (node (lf 3522833) (lf 91263492030502) (lf 3522833) (lf 3522833))) (node (node (lf 10478020867438799962124) (lf 981863889644355600) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 97926681115941660810297348) (lf 1004403881100640264) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16040943819) (lf 122610312101962) (lf 16040943819) (lf 16040943819)) (node (lf 3227975) (lf 7453376419664914595896) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1089541) (lf 3383707) (lf 1089541) (lf 1089541)) (node (lf 127005338427527) (lf 8264961085922410414108) (lf 127005338427527) (lf 127005338427527)) (node (lf 102158438020456222074355730) (lf 909808494965243924) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 2023655) (lf 990899679288393736) (lf 2023655) (lf 2023655))) (node (node (lf 13624369291) (lf 1135014319756378152) (lf 13624369291) (lf 13624369291)) (node (lf 96218744414351) (lf 9298167911833444024360) (lf 96218744414351) (lf 96218744414351)) (node (lf 9224371956933029675162) (lf 1098969576328912934) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 14093889000144529899614) (lf 945837291111677972) (lf 14093889000144529899614) (lf 14093889000144529899614))) (node (node (lf 10537312403) (lf 1080983770423492698) (lf 10537312403) (lf 10537312403)) (node (lf 1531963) (lf 1008922871206674504) (lf 1531963) (lf 1531963)) (node (lf 1908965) (lf 1044940129259290680) (lf 1908965) (lf 1908965)) (node (lf 3490079) (lf 8560199068592405823526) (lf 3490079) (lf 3490079))) (node (node (lf 778273) (lf 1008892084880637976) (lf 778273) (lf 778273)) (node (lf 118211393151111) (lf 122610311561224) (lf 118211393151111) (lf 118211393151111)) (node (lf 7584211023) (lf 127558315901032) (lf 7584211023) (lf 7584211023)) (node (lf 3440975) (lf 1044943972181000252) (lf 3440975) (lf 3440975)))) (node (node (node (lf 13221666949) (lf 981891930814890000) (lf 13221666949) (lf 13221666949)) (node (lf 57728185999399) (lf 8265123215508996046876) (lf 57728185999399) (lf 57728185999399)) (node (lf 1531287650685190164) (lf 105015306240036) (lf 1531287650685190164) (lf 1531287650685190164)) (node (lf 17248985273) (lf 9002677717688710758412) (lf 17248985273) (lf 17248985273))) (node (node (lf 5301985295) (lf 1008901984982138926) (lf 5301985295) (lf 5301985295)) (node (lf 1466419) (lf 954858784151896110) (lf 1466419) (lf 1466419)) (node (lf 1135028616763703452) (lf 122607492284464) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 8658067569) (lf 828753594659684388) (lf 8658067569) (lf 8658067569))) (node (node (lf 14429905047) (lf 1080943082922508304) (lf 14429905047) (lf 14429905047)) (node (lf 1126004372998013082) (lf 9298122896727891165262) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 15638257831) (lf 909834883244310596) (lf 15638257831) (lf 15638257831)) (node (lf 3309867) (lf 945857082320945200) (lf 3309867) (lf 3309867))) (node (node (lf 1564823) (lf 954858784151683096) (lf 1564823) (lf 1564823)) (node (lf 6107553867) (lf 860280996711710732) (lf 6107553867) (lf 6107553867)) (node (lf 13577380161132323209264) (lf 666607515668217864) (lf 13577380161132323209264) (lf 13577380161132323209264)) (node (lf 3359067) (lf 8560199086184591867974) (lf 3359067) (lf 3359067)))) (node (node (node (lf 1122313) (lf 131954482479128) (lf 1122313) (lf 1122313)) (node (lf 128105521160329) (lf 7896026211044618059816) (lf 128105521160329) (lf 128105521160329)) (node (lf 121510330671253) (lf 122609640030244) (lf 121510330671253) (lf 121510330671253)) (node (lf 16980599019) (lf 8560172032700990390284) (lf 16980599019) (lf 16980599019))) (node (node (lf 10035244966473436872716) (lf 107214866546746) (lf 10035244966473436872716) (lf 10035244966473436872716)) (node (lf 16443187379) (lf 9298239972726016966702) (lf 16443187379) (lf 16443187379)) (node (lf 17248821469) (lf 122609640030256) (lf 17248821469) (lf 17248821469)) (node (lf 3285391) (lf 14764441636) (lf 3285391) (lf 3285391))) (node (node (lf 6107389979) (lf 6715398548333900709904) (lf 6107389979) (lf 6107389979)) (node (lf 1441222253529661472) (lf 630578720997998600) (lf 1441222253529661472) (lf 1441222253529661472)) (node (lf 13282160193960348811304) (lf 1004413780866187334) (lf 13282160193960348811304) (lf 13282160193960348811304)) (node (lf 3506491) (lf 1098993765584617520) (lf 3506491) (lf 3506491))) (node (node (lf 10805813393) (lf 131948912115736) (lf 10805813393) (lf 10805813393)) (node (lf 5033730061) (lf 1004411577950584844) (lf 5033730061) (lf 5033730061)) (node (lf 16443662515) (lf 6789149491433807593480) (lf 16443662515) (lf 16443662515)) (lf 3228003)))) (node (node (node (node (lf 1335429) (lf 3342709) (lf 1335429) (lf 1335429)) (node (lf 88858040197222780681601030) (lf 8855193845887406506012) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 131956429406352) (lf 122605479002132) (lf 131956429406352) (lf 131956429406352)) (node (lf 16980549845) (lf 7305739390291907379208) (lf 16980549845) (lf 16980549845))) (node (node (lf 1138699) (lf 878304193193394216) (lf 1138699) (lf 1138699)) (node (lf 1400973) (lf 8855364989270316662824) (lf 1400973) (lf 1400973)) (node (lf 12765696389844703002650) (lf 891817740720455718) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 141304224719069) (lf 120956211560468) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 14161207443) (lf 1135020368882270286) (lf 14161207443) (lf 14161207443)) (node (lf 9076653869361651925158) (lf 1080966172667084858) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1925315) (lf 105015708975160) (lf 1925315) (lf 1925315)) (node (lf 3326229) (lf 1044926379994775590) (lf 3326229) (lf 3326229))) (node (node (lf 88521223348365) (lf 7896161305839299887120) (lf 88521223348365) (lf 88521223348365)) (node (lf 1026937276495052932) (lf 1004410478170505224) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 15772246187) (lf 1098989372571549770) (lf 15772246187) (lf 15772246187)) (node (lf 3375433) (lf 9002902921859335503928) (lf 3375433) (lf 3375433)))) (node (node (node (lf 4630585349) (lf 131954482479139) (lf 4630585349) (lf 4630585349)) (node (lf 8486285992611741450374) (lf 8264979100320919928860) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 133605361344659) (lf 120956211945492) (lf 133605361344659) (lf 133605361344659)) (node (lf 16577880247) (lf 9002902895471056437256) (lf 16577880247) (lf 16577880247))) (node (node (lf 1946263563) (lf 837765199141748782) (lf 1946263563) (lf 1946263563)) (node (lf 1071961176664260774) (lf 7822239238048180518958) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 139103322218715) (lf 882810541734133802) (lf 139103322218715) (lf 139103322218715)) (node (lf 2105567) (lf 990899680093700116) (lf 2105567) (lf 2105567))) (node (node (lf 117108525670533) (lf 1135030264486920288) (lf 117108525670533) (lf 117108525670533)) (node (lf 67624059232299) (lf 1080981565829988424) (lf 67624059232299) (lf 67624059232299)) (node (lf 1876165) (lf 107764957872188) (lf 1876165) (lf 1876165)) (node (lf 3227941) (lf 9003056034351061729318) (lf 3227941) (lf 3227941))) (node (node (lf 778255) (lf 819747494782369816) (lf 778255) (lf 778255)) (node (lf 963883583311200390) (lf 1098983321566609416) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 16175194347) (lf 1099005865245966440) (lf 16175194347) (lf 16175194347)) (node (lf 3162451) (lf 7453376426261984362564) (lf 3162451) (lf 3162451)))) (node (node (node (lf 4764803079) (lf 107212852920344) (lf 4764803079) (lf 4764803079)) (node (lf 57727649128485) (lf 6862972514117985091624) (lf 57727649128485) (lf 57727649128485)) (node (lf 14295916693) (lf 12818284580) (lf 14295916693) (lf 14295916693)) (node (lf 2105577) (lf 120955674591244) (lf 2105577) (lf 2105577))) (node (node (lf 13892722831) (lf 1135002774548742190) (lf 13892722831) (lf 13892722831)) (node (lf 11289920815357227327522) (lf 1080959575597318190) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 778327) (lf 6375833648) (lf 778327) (lf 778327)) (node (lf 1056881) (lf 1044926379994693668) (lf 1056881) (lf 1056881))) (node (node (lf 31337759285257) (lf 6715317483540607893520) (lf 31337759285257) (lf 31337759285257)) (node (lf 68723570860061) (lf 8855401042256591503444) (lf 68723570860061) (lf 68723570860061)) (node (lf 16577781927) (lf 1004418178778546244) (lf 16577781927) (lf 16577781927)) (node (lf 3457327) (lf 107756703416368) (lf 3457327) (lf 3457327))) (node (node (lf 8191210140627507527822) (lf 1080959575597105176) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 6107521035) (lf 122604942131212) (lf 6107521035) (lf 6107521035)) (node (lf 1657395039200673840) (lf 990873291008933896) (lf 1657395039200673840) (lf 1657395039200673840)) (node (lf 3490139) (lf 9003056051943247773766) (lf 3490139) (lf 3490139)))) (node (node (node (lf 40133852209157) (lf 783715955829489692) (lf 40133852209157) (lf 40133852209157)) (node (lf 1044936279962468488) (lf 9297978760649094119464) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 1761367) (lf 127556167467044) (lf 1761367) (lf 1761367)) (node (lf 16846315707) (lf 1098999264753647628) (lf 16846315707) (lf 16846315707))) (node (node (lf 9731956877) (lf 1080971125435793466) (lf 9731956877) (lf 9731956877)) (node (lf 16376070322) (lf 954863182198407222) (lf 16376070322) (lf 16376070322)) (node (lf 876645) (lf 127556167467056) (lf 876645) (lf 876645)) (node (lf 3482023) (lf 1098986069003108388) (lf 3482023) (lf 3482023))) (node (node (lf 14698127515) (lf 7895990169053459496976) (lf 14698127515) (lf 14698127515)) (node (lf 581699) (lf 1004384089891045384) (lf 581699) (lf 581699)) (node (lf 15638257833) (lf 120959568175174) (lf 15638257833) (lf 15638257833)) (node (lf 3440961) (lf 1044956071775240242) (lf 3440961) (lf 3440961))) (node (node (lf 303139) (lf 1008922871206674456) (lf 303139) (lf 303139)) (node (lf 1695823) (lf 945832893937762316) (lf 1695823) (lf 1695823)) (node (lf 16846315699) (lf 7305676339897124077576) (lf 16846315699) (lf 16846315699)) (lf 3178857)))) (node (node (node (node (lf 1335431) (lf 3219847) (lf 1335431) (lf 1335431)) (node (lf 100617059377319) (lf 783712101901647900) (lf 100617059377319) (lf 100617059377319)) (node (lf 50033618231379) (lf 105013293056020) (lf 50033618231379) (lf 50033618231379)) (node (lf 2007253) (lf 9002839845076273135624) (lf 2007253) (lf 2007253))) (node (node (lf 80396297311661228071944203) (lf 963877533915988008) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 26941189349391) (lf 8265096200508301541416) (lf 26941189349391) (lf 26941189349391)) (node (lf 121510733439131) (lf 1004418176765280294) (lf 121510733439131) (lf 121510733439131)) (node (lf 1056891) (lf 7453313349478921994260) (lf 1056891) (lf 1056891))) (node (node (lf 1220629) (lf 1080980466318344259) (lf 1220629) (lf 1220629)) (node (lf 1515577) (lf 8265096210403906191418) (lf 1515577) (lf 1515577)) (node (lf 8929278100447367282850) (lf 891817741928415288) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3473689) (lf 7305739406784581795878) (lf 3473689) (lf 3473689))) (node (node (lf 720662262378037388) (lf 8265105194513416765456) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 56630687899719) (lf 909832137216704520) (lf 56630687899719) (lf 56630687899719)) (node (lf 16980517093) (lf 122610312167506) (lf 16980517093) (lf 16980517093)) (node (lf 3539273) (lf 1044956072177893432) (lf 3539273) (lf 3539273)))) (node (node (node (lf 2483200005) (lf 783715955024183312) (lf 2483200005) (lf 2483200005)) (node (lf 26940786663461) (lf 1080949679992668188) (lf 26940786663461) (lf 26940786663461)) (node (lf 8929206032956583854226) (lf 1044957719029415956) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 16577896681) (lf 1044956068956667912) (lf 16577896681) (lf 16577896681))) (node (node (lf 10537246859) (lf 107214061240366) (lf 10537246859) (lf 10537246859)) (node (lf 3288719377) (lf 8855256906177794457646) (lf 3288719377) (lf 3288719377)) (node (lf 139103053766813) (lf 909820589593149482) (lf 139103053766813) (lf 139103053766813)) (node (lf 2056383) (lf 8560181044298291658772) (lf 2056383) (lf 2056383))) (node (node (lf 1237015) (lf 819734300642705424) (lf 1237015) (lf 1237015)) (node (lf 11585104750433446215706) (lf 1080987063388209224) (lf 11585104750433446215706) (lf 11585104750433446215706)) (node (lf 7047274567) (lf 14764728380) (lf 7047274567) (lf 7047274567)) (node (lf 3162407) (lf 990899681570095146) (lf 3162407) (lf 3162407))) (node (node (lf 1319055) (lf 954855485616750616) (lf 1319055) (lf 1319055)) (node (lf 57729259987013) (lf 666609717040283660) (lf 57729259987013) (lf 57729259987013)) (node (lf 16040943823) (lf 630578717038575624) (lf 16040943823) (lf 16040943823)) (node (lf 3293523) (lf 9002902928456405270596) (lf 3293523) (lf 3293523)))) (node (node (node (lf 11208302727) (lf 107214597963800) (lf 11208302727) (lf 11208302727)) (node (lf 31339370061833) (lf 7895990182247599030312) (lf 31339370061833) (lf 31339370061833)) (node (lf 134704470319253) (lf 122608700391460) (lf 134704470319253) (lf 134704470319253)) (node (lf 1153056760913526968) (lf 120955674689548) (lf 1153056760913526968) (lf 1153056760913526968))) (node (node (lf 13892706439) (lf 927848737836482614) (lf 13892706439) (lf 13892706439)) (node (lf 12282388627) (lf 8265096203806836424750) (lf 12282388627) (lf 12282388627)) (node (lf 1827031) (lf 108864469516336) (lf 1827031) (lf 1827031)) (node (lf 17249050849) (lf 14764343332) (lf 17249050849) (lf 17249050849))) (node (node (lf 10330428896601853558792) (lf 6420223621556246741008) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 1564847) (lf 9298167936022699835476) (lf 1564847) (lf 1564847)) (node (lf 62129454243913) (lf 1044942878508122180) (lf 62129454243913) (lf 62129454243913)) (node (lf 3195187) (lf 945863679390810160) (lf 3195187) (lf 3195187))) (node (node (lf 270365) (lf 1008906378532012056) (lf 270365) (lf 270365)) (node (lf 99740291233317385788735498) (lf 828739303625916428) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 2105585) (lf 74770012209160) (lf 2105585) (lf 2105585)) (node (lf 3408225) (lf 1098999269451268178) (lf 3408225) (lf 3408225)))) (node (node (node (lf 40134926082057) (lf 107212853280796) (lf 40134926082057) (lf 40134926082057)) (node (lf 58827831861259) (lf 8264979106917989695528) (lf 58827831861259) (lf 58827831861259)) (node (lf 14430134471) (lf 134155384815652) (lf 14430134471) (lf 14430134471)) (node (lf 9298289549712696230074) (lf 882786895388770324) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 10805715085) (lf 117660831105096) (lf 10805715085) (lf 10805715085)) (node (lf 16376070292) (lf 1135007169977581622) (lf 16376070292) (lf 16376070292)) (node (lf 942187) (lf 134155384815664) (lf 942187) (lf 942187)) (node (lf 3293449) (lf 1044946171204288548) (lf 3293449) (lf 3293449))) (node (node (lf 14698111115) (lf 6863008529720864587792) (lf 14698111115) (lf 14698111115)) (node (lf 1630403) (lf 1004393985495842824) (lf 1630403) (lf 1630403)) (node (lf 1080992019110461608) (lf 1044943972181205062) (lf 1080992019110461608) (lf 1080992019110461608)) (node (lf 3547567) (lf 120958627577912) (lf 3547567) (lf 3547567))) (node (node (lf 1368227) (lf 1135024762163740696) (lf 1368227) (lf 1368227)) (node (lf 16040714443) (lf 1044940126306500620) (lf 16040714443) (lf 16040714443)) (node (lf 68727329415253) (lf 74770817613832) (lf 68727329415253) (lf 68727329415253)) (lf 3539307))))) (node (node (node (node (node (lf 90119) (lf 3457393) (lf 90119) (lf 90119)) (node (lf 10773348921001831055364) (lf 6715371533333206204444) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 16175079631) (lf 105013292859412) (lf 16175079631) (lf 16175079631)) (node (lf 1675407238955302996) (lf 1044909887320358920) (lf 1675407238955302996) (lf 1675407238955302996))) (node (node (lf 92918464454789) (lf 1080971123422527516) (lf 92918464454789) (lf 92918464454789)) (node (lf 12550791339) (lf 981877083783888936) (lf 12550791339) (lf 12550791339)) (node (lf 9076798001593970114710) (lf 860288695038050342) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1711438235534573628) (lf 747678906030800916) (lf 1711438235534573628) (lf 1711438235534573628))) (node (node (lf 5570207763) (lf 131954482479176) (lf 5570207763) (lf 5570207763)) (node (lf 11437512781245968695318) (lf 8265105215404137693238) (lf 11437512781245968695318) (lf 11437512781245968695318)) (node (lf 1876163) (lf 1004411580500721714) (lf 1876163) (lf 1876163)) (node (lf 3375377) (lf 765703199339659302) (lf 3375377) (lf 3375377))) (node (node (lf 85835946946058649289785356) (lf 927820693310603280) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 6778593349) (lf 860285394489851912) (lf 6778593349) (lf 6778593349)) (node (lf 2056427) (lf 945866978798223434) (lf 2056427) (lf 2056427)) (node (lf 3342661) (lf 990899682509619256) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1335443) (lf 3506557) (lf 1335443) (lf 1335443)) (node (lf 127004935774343) (lf 6863008536317934354460) (lf 127004935774343) (lf 127004935774343)) (node (lf 102157552558725185994768402) (lf 891794096455729172) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 7986798679) (lf 7305793433487435923464) (lf 7986798679) (lf 7986798679))) (node (node (lf 11476787339) (lf 1080956280485314600) (lf 11476787339) (lf 11476787339)) (node (lf 11142328842871013457934) (lf 9298122875837170237480) (lf 11142328842871013457934) (lf 11142328842871013457934)) (node (lf 138003407790235) (lf 1044926379995160614) (lf 138003407790235) (lf 138003407790235)) (node (lf 1007727) (lf 882786895388966932) (lf 1007727) (lf 1007727))) (node (node (lf 10182981044251920580612) (lf 1135024764781297750) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 1515703) (lf 9298239979323086733370) (lf 1515703) (lf 1515703)) (node (lf 7852564549) (lf 1004418177973239864) (lf 7852564549) (lf 7852564549)) (node (lf 3490077) (lf 8560172046994641551398) (lf 3490077) (lf 3490077))) (node (node (lf 990879889489035404) (lf 783712100156669976) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 98531217821732469624815622) (lf 1004418174752014344) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1957999) (lf 1098993765584724050) (lf 1957999) (lf 1957999)) (node (lf 3391821) (lf 1044942872669356092) (lf 3391821) (lf 3391821)))) (node (node (node (lf 13221568645) (lf 927848735286345744) (lf 13221568645) (lf 13221568645)) (node (lf 26940786663433) (lf 8855392004271011168284) (lf 26940786663433) (lf 26940786663433)) (node (lf 64327135158293) (lf 105014769303588) (lf 64327135158293) (lf 64327135158293)) (node (lf 2023609) (lf 6789068428839538032652) (lf 2023609) (lf 2023609))) (node (node (lf 1171471) (lf 963877534318641198) (lf 1171471) (lf 1171471)) (node (lf 62125695639569) (lf 8855274920576303972398) (lf 62125695639569) (lf 62125695639569)) (node (lf 1135030266232520916) (lf 1098983323848310826) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 1958079) (lf 1098999265290518548) (lf 1958079) (lf 1958079))) (node (node (lf 14429642899) (lf 963849490866044944) (lf 14429642899) (lf 14429642899)) (node (lf 855786745484361882) (lf 8855392031758801862734) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 16040927463) (lf 891820484734795844) (lf 16040927463) (lf 16040927463)) (node (lf 3162411) (lf 882806686598234160) (lf 3162411) (lf 3162411))) (node (node (lf 1564827) (lf 1134999473395925016) (lf 1564827) (lf 1564827)) (node (lf 1477237857281687560) (lf 860278797688422412) (lf 1477237857281687560) (lf 1477237857281687560)) (node (lf 8855513644349823500462) (lf 8559919828922833928200) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 3408215) (lf 1098999268511744068) (lf 3408215) (lf 3408215)))) (node (node (node (lf 13355901063) (lf 117658683621400) (lf 13355901063) (lf 13355901063)) (node (lf 101716168335497) (lf 819747495990444072) (lf 101716168335497) (lf 101716168335497)) (node (lf 14295802005) (lf 122609103093796) (lf 14295802005) (lf 14295802005)) (node (lf 8255266875) (lf 8560117989505461846028) (lf 8255266875) (lf 8255266875))) (node (node (lf 26939175837705) (lf 1080971125167358006) (lf 26939175837705) (lf 26939175837705)) (node (lf 133603213598867) (lf 8265123225404600696878) (lf 133603213598867) (lf 133603213598867)) (node (lf 1585337444088922144) (lf 122609103093808) (lf 1585337444088922144) (lf 1585337444088922144)) (node (lf 3187075) (lf 891813885987192868) (lf 3187075) (lf 3187075))) (node (node (lf 3959660571) (lf 8264898028930557345808) (lf 3959660571) (lf 3959660571)) (node (lf 1441184869865881632) (lf 9298167939321234718810) (lf 1441184869865881632) (lf 1441184869865881632)) (node (lf 13282160193960349040680) (lf 1099000917779185732) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3506487) (lf 1044943972181000240) (lf 3506487) (lf 3506487))) (node (node (lf 270353) (lf 1135009369000722456) (lf 270353) (lf 270353)) (node (lf 1053955576127045770) (lf 1004410478438940684) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 16577896691) (lf 120955406155784) (lf 16577896691) (lf 16577896691)) (lf 3539297)))) (node (node (node (node (lf 1106053) (lf 3178869) (lf 1106053) (lf 1106053)) (node (lf 30239724216359) (lf 7822176177757792567324) (lf 30239724216359) (lf 30239724216359)) (node (lf 16107962574) (lf 1004393986301149204) (lf 16107962574) (lf 16107962574)) (node (lf 139104664576213) (lf 9002812823478508863496) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 92368171745412) (lf 819747502097350696) (lf 92368171745412) (lf 92368171745412)) (node (lf 15772115115) (lf 7822347321140702724136) (lf 15772115115) (lf 15772115115)) (node (lf 1843413) (lf 882810541465698342) (lf 1843413) (lf 1843413)) (node (lf 139105067245789) (lf 81367887380500) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 12013707411) (lf 981897981551394894) (lf 12013707411) (lf 12013707411)) (node (lf 100617327796375) (lf 9298239977124063477814) (lf 100617327796375) (lf 100617327796375)) (node (lf 1892547) (lf 122610311905330) (lf 1892547) (lf 1892547)) (node (lf 3178773) (lf 882796790993518630) (lf 3178773) (lf 3178773))) (node (node (lf 86322065875085) (lf 1008885487811231760) (lf 86322065875085) (lf 86322065875085)) (node (lf 125358554259650) (lf 105012487749640) (lf 125358554259650) (lf 125358554259650)) (node (lf 16040943787) (lf 1044946177043005514) (lf 16040943787) (lf 16040943787)) (node (lf 3260743) (lf 7748524324844804292664) (lf 3260743) (lf 3260743)))) (node (node (node (lf 872488965) (lf 3506559) (lf 872488965) (lf 872488965)) (node (lf 127005875298439) (lf 8855256896282189807644) (lf 127005875298439) (lf 127005875298439)) (node (lf 120410953392339) (lf 1004413777510744084) (lf 120410953392339) (lf 120410953392339)) (node (lf 2023639) (lf 9002893888271801679880) (lf 2023639) (lf 2023639))) (node (node (lf 13624500363) (lf 819750800632234030) (lf 13624500363) (lf 13624500363)) (node (lf 131403384971431) (lf 9298239969427482083368) (lf 131403384971431) (lf 131403384971431)) (node (lf 9224371956933029609626) (lf 1099000915765919782) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 2105595) (lf 120956211658772) (lf 2105595) (lf 2105595))) (node (node (lf 117108525670547) (lf 1135026963804553306) (lf 117108525670547) (lf 117108525670547)) (node (lf 33539064487979) (lf 1080980466318344264) (lf 33539064487979) (lf 33539064487979)) (node (lf 16443580645) (lf 1044936275599810616) (lf 16443580645) (lf 16443580645)) (node (lf 3522847) (lf 9002920926362240368678) (lf 3522847) (lf 3522847))) (node (node (lf 221207) (lf 1080949679992307736) (lf 221207) (lf 221207)) (node (lf 127007486173319) (lf 1044940126038065160) (lf 127007486173319) (lf 127007486173319)) (node (lf 7584210991) (lf 134155184103540) (lf 7584210991) (lf 7584210991)) (node (lf 3457359) (lf 120960372588604) (lf 3457359) (lf 3457359)))) (node (node (node (lf 882786900221427845) (lf 1008913528579162128) (lf 882786900221427845) (lf 882786900221427845)) (node (lf 57727112241161) (lf 9298167905236374257692) (lf 57727112241161) (lf 57727112241161)) (node (lf 14832804051) (lf 97862910623780) (lf 14832804051) (lf 14832804051)) (node (lf 2007273) (lf 747674506507878412) (lf 2007273) (lf 2007273))) (node (node (lf 9731956875) (lf 1008913530592428078) (lf 9731956875) (lf 9731956875)) (node (lf 32439284424723) (lf 963865983540854830) (lf 32439284424723) (lf 32439284424723)) (node (lf 1135030266232471708) (lf 105015708942384) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 8658067553) (lf 882796790993436708) (lf 8658067553) (lf 8658067553))) (node (node (lf 963870385950048390) (lf 1134986279256260624) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 9224227823600260169882) (lf 8855419053356566134862) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 16040911047) (lf 1004413780731969604) (lf 16040911047) (lf 16040911047)) (node (lf 3326251) (lf 120958627545136) (lf 3326251) (lf 3326251))) (node (node (lf 1826967) (lf 963865983540641816) (lf 1826967) (lf 1826967)) (node (lf 7181295691) (lf 765688908842614796) (lf 7181295691) (lf 7181295691)) (node (lf 1657386792662138928) (lf 7231790284410349322248) (lf 1657386792662138928) (lf 1657386792662138928)) (node (lf 3391835) (lf 990907380030652486) (lf 3391835) (lf 3391835)))) (node (node (node (lf 22541666164743) (lf 138551552344088) (lf 22541666164743) (lf 22541666164743)) (node (lf 101166412513416) (lf 8043600163634562908200) (lf 101166412513416) (lf 101166412513416)) (node (lf 134705007206549) (lf 14765514788) (lf 134705007206549) (lf 134705007206549)) (node (lf 16980599003) (lf 8560181039900245147660) (lf 16980599003) (lf 16980599003))) (node (node (lf 10035244966473436872712) (lf 927848738104918074) (lf 10035244966473436872712) (lf 10035244966473436872712)) (node (lf 16443138197) (lf 7822257256844736544822) (lf 16443138197) (lf 16443138197)) (node (lf 2105569) (lf 14765514800) (lf 2105569) (lf 2105569)) (node (lf 3293443) (lf 891820483057057828) (lf 3293443) (lf 3293443))) (node (node (lf 10537361555) (lf 6862972500923845558288) (lf 10537361555) (lf 10537361555)) (node (lf 1441222253261226016) (lf 1004379691844468744) (lf 1441222253261226016) (lf 1441222253261226016)) (node (lf 13282160193960214593576) (lf 945864786217418822) (lf 13282160193960214593576) (lf 13282160193960214593576)) (node (lf 3350935) (lf 127558113624112) (lf 3350935) (lf 3350935))) (node (node (lf 15100813469) (lf 138546787188760) (lf 15100813469) (lf 15100813469)) (node (lf 22280749124) (lf 909832137485139980) (lf 22280749124) (lf 22280749124)) (node (lf 16577880275) (lf 7231871349203642138632) (lf 16577880275) (lf 16577880275)) (lf 3260771)))) (node (node (node (node (lf 1597573) (lf 3252619) (lf 1597573) (lf 1597573)) (node (lf 88859811120685952419553314) (lf 9297915703657241051164) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 131956429406352) (lf 1004400583371014164) (lf 131956429406352) (lf 131956429406352)) (node (lf 2072821) (lf 7748461248061741924360) (lf 2072821) (lf 2072821))) (node (node (lf 2885787659) (lf 107213658587176) (lf 2885787659) (lf 2885787659)) (node (lf 1392780) (lf 9298086847040151207976) (lf 1392780) (lf 1392780)) (node (lf 12765696389844702937114) (lf 1004411579695415334) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 17249050845) (lf 1098959680723877908) (lf 17249050845) (lf 17249050845))) (node (node (lf 12013756563) (lf 963886881576763476) (lf 12013756563) (lf 12013756563)) (node (lf 9076653869361651925142) (lf 1135009369000837178) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1925283) (lf 882810542673657912) (lf 1925283) (lf 1925283)) (node (lf 3375385) (lf 1098969576328527910) (lf 3375385) (lf 3375385))) (node (node (lf 121506840682645) (lf 8265096187314162008080) (lf 121506840682645) (lf 121506840682645)) (node (lf 1026937276495052932) (lf 891817738707189768) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 16980517099) (lf 1098989367538212938) (lf 16980517099) (lf 16980517099)) (node (lf 3424585) (lf 990902981044551736) (lf 3424585) (lf 3424585)))) (node (node (node (lf 1409392645) (lf 107212047581200) (lf 1409392645) (lf 1409392645)) (node (lf 8486322021408760414342) (lf 8855274910680699322396) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 8929206034056162730178) (lf 122610311659540) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 16577781975) (lf 8560199052099731406856) (lf 16577781975) (lf 16577781975))) (node (node (lf 1946296333) (lf 837765192699297838) (lf 1946296333) (lf 1946296333)) (node (lf 1071961176664260750) (lf 7896026214343152943150) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 123709890977949) (lf 882798991828877354) (lf 123709890977949) (lf 123709890977949)) (node (lf 2105535) (lf 8560172037099036901396) (lf 2105535) (lf 2105535))) (node (node (lf 14295474325) (lf 702640708586242064) (lf 14295474325) (lf 14295474325)) (node (lf 32439015923739) (lf 1135024762163740744) (lf 32439015923739) (lf 32439015923739)) (node (lf 16443547845) (lf 107758515421244) (lf 16443547845) (lf 16443547845)) (node (lf 3260709) (lf 93462515286058) (lf 3260709) (lf 3260709))) (node (node (lf 10551960966120767406094) (lf 837761893560287256) (lf 10551960966120767406094) (lf 10551960966120767406094)) (node (lf 1035941177349128326) (lf 1098953083654496264) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 16175194343) (lf 1099005860212703327) (lf 16175194343) (lf 16175194343)) (node (lf 3195219) (lf 7748524331441874059332) (lf 3195219) (lf 3195219)))) (node (node (node (lf 4765048839) (lf 107213658325016) (lf 4765048839) (lf 4765048839)) (node (lf 31338833158153) (lf 783718698971414568) (lf 31338833158153) (lf 31338833158153)) (node (lf 121510330785989) (lf 6375833636) (lf 121510330785989) (lf 121510330785989)) (node (lf 17248886969) (lf 1044912086343516172) (lf 17248886969) (lf 17248886969))) (node (node (lf 11745222795) (lf 1135014320159031342) (lf 11745222795) (lf 11745222795)) (node (lf 11289920813158002606098) (lf 1135002771931070510) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 778319) (lf 107764957872176) (lf 778319) (lf 778319)) (node (lf 1056865) (lf 101158828245028) (lf 1056865) (lf 1056865))) (node (node (lf 31338296188937) (lf 6862891436130552741904) (lf 31338296188937) (lf 31338296188937)) (node (lf 8389107741) (lf 8265123246295321624660) (lf 8389107741) (lf 8389107741)) (node (lf 15503777959) (lf 120959433957444) (lf 15503777959) (lf 15503777959)) (node (lf 3506479) (lf 14764441648) (lf 3506479) (lf 3506479))) (node (node (lf 1318945) (lf 1135002771930857496) (lf 1318945) (lf 1318945)) (node (lf 58829979639883) (lf 860285394758287372) (lf 58829979639883) (lf 58829979639883)) (node (lf 16175194345) (lf 8559955857719852957704) (lf 16175194345) (lf 16175194345)) (node (lf 3539291) (lf 990907380299087946) (lf 3539291) (lf 3539291)))) (node (node (node (lf 22541666230281) (lf 819744752848519196) (lf 22541666230281) (lf 22541666230281)) (node (lf 1044936279962468488) (lf 837761894499958824) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 12617996332616565440534) (lf 127550328922148) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 16846250203) (lf 81367081975828) (lf 16846250203) (lf 16846250203))) (node (node (lf 9731956873) (lf 1135009371618508858) (lf 9731956873) (lf 9731956873)) (node (lf 134152768077972) (lf 963870381587365942) (lf 134152768077972) (lf 134152768077972)) (node (lf 942181) (lf 127550328922160) (lf 942181) (lf 942181)) (node (lf 3178761) (lf 120959567183908) (lf 3178761) (lf 3178761))) (node (node (lf 12550627475) (lf 8264925050528321617936) (lf 12550627475) (lf 12550627475)) (node (lf 614467) (lf 105012487553032) (lf 614467) (lf 614467)) (node (lf 16175145189) (lf 120959567388742) (lf 16175145189) (lf 16175145189)) (node (lf 3473729) (lf 1098999267303784498) (lf 3473729) (lf 3473729))) (node (node (lf 319523) (lf 1080980466318344216) (lf 319523) (lf 319523)) (node (lf 12322920488879339945998) (lf 120959097995276) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 16309182643) (lf 990885385637019656) (lf 16309182643) (lf 16309182643)) (lf 3211625)))) (node (node (node (node (lf 1597575) (lf 3375485) (lf 1597575) (lf 1597575)) (node (lf 96218610196615) (lf 7822203199355556839452) (lf 96218610196615) (lf 96218610196615)) (node (lf 63227757764691) (lf 882810540257738772) (lf 63227757764691) (lf 63227757764691)) (node (lf 16980549861) (lf 882780298319200264) (lf 16980549861) (lf 16980549861))) (node (node (lf 9597722763) (lf 981877088682983464) (lf 9597722763) (lf 9597722763)) (node (lf 26941189316623) (lf 8855392010868080934952) (lf 26941189316623) (lf 26941189316623)) (node (lf 138003542139083) (lf 120959098208294) (lf 138003542139083) (lf 138003542139083)) (node (lf 1056887) (lf 7748461254658811691028) (lf 1056887) (lf 1056887))) (node (node (lf 15944596496403) (lf 1080980471888609364) (lf 15944596496403) (lf 15944596496403)) (node (lf 3825655849) (lf 8855392020763685584954) (lf 3825655849) (lf 3825655849)) (node (lf 1876069) (lf 891813887665029176) (lf 1876069) (lf 1876069)) (node (lf 3490073) (lf 8560118003799113007142) (lf 3490073) (lf 3490073))) (node (node (lf 8117288054694580748428) (lf 8855401004873196158992) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 47833655336967) (lf 909801897895477256) (lf 47833655336967) (lf 47833655336967)) (node (lf 1974501) (lf 1044950575089516626) (lf 1974501) (lf 1974501)) (node (lf 3162443) (lf 1098999267706437688) (lf 3162443) (lf 3162443)))) (node (node (node (lf 4630683653) (lf 878297594512916496) (lf 4630683653) (lf 4630683653)) (node (lf 31338833174565) (lf 1134992876326420508) (lf 31338833174565) (lf 31338833174565)) (node (lf 8929206034056095482002) (lf 1098983322371915796) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 2023669) (lf 1098999264485212168) (lf 2023669) (lf 2023669))) (node (node (lf 9731940485) (lf 927837191689322542) (lf 9731940485) (lf 9731940485)) (node (lf 7583703087) (lf 9297978763947629002798) (lf 7583703087) (lf 7583703087)) (node (lf 139103322218709) (lf 945860936517435434) (lf 139103322218709) (lf 139103322218709)) (node (lf 2023663) (lf 9002902902068126203924) (lf 2023663) (lf 2023663))) (node (node (lf 3691192343) (lf 837748699420622864) (lf 3691192343) (lf 3691192343)) (node (lf 102816351084699) (lf 1135030259721961544) (lf 102816351084699) (lf 102816351084699)) (node (lf 7047274535) (lf 14967078972) (lf 7047274535) (lf 7047274535)) (node (lf 3211559) (lf 8560172049193664806954) (lf 3211559) (lf 3211559))) (node (node (lf 1564833) (lf 963862685005709336) (lf 1564833) (lf 1564833)) (node (lf 40136939708425) (lf 1004384090159480844) (lf 40136939708425) (lf 40136939708425)) (node (lf 16040943791) (lf 630578717843881992) (lf 16040943791) (lf 16040943791)) (node (lf 3342675) (lf 990902981849858116) (lf 3342675) (lf 3342675)))) (node (node (node (lf 13355786375) (lf 107214866432024) (lf 13355786375) (lf 13355786375)) (node (lf 57728186064937) (lf 8264925063722461151272) (lf 57728186064937) (lf 57728186064937)) (node (lf 14832804037) (lf 108864469516324) (lf 14832804037) (lf 14832804037)) (node (lf 2056315) (lf 1044912086343614476) (lf 2056315) (lf 2056315))) (node (node (lf 13892968591) (lf 954870335600754742) (lf 13892968591) (lf 13892968591)) (node (lf 16308953267) (lf 8855392014166615818286) (lf 16308953267) (lf 16308953267)) (node (lf 1827023) (lf 108858027065392) (lf 1827023) (lf 1827023)) (node (lf 2105585) (lf 127550328537124) (lf 2105585) (lf 2105585))) (node (node (lf 10330428900450345598984) (lf 6715371526736136437776) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 4094107697) (lf 9298239993616737894484) (lf 4094107697) (lf 4094107697)) (node (lf 57731273269289) (lf 1044942872669577284) (lf 57731273269289) (lf 57731273269289)) (node (lf 3277107) (lf 120959432949808) (lf 3277107) (lf 3277107))) (node (node (lf 6509830173) (lf 1135007169977434136) (lf 6509830173) (lf 6509830173)) (node (lf 129207314800843) (lf 105012756185100) (lf 129207314800843) (lf 129207314800843)) (node (lf 1990771) (lf 828737101985251336) (lf 1990771) (lf 1990771)) (node (lf 3440993) (lf 1099005867192123496) (lf 3440993) (lf 3440993)))) (node (node (node (lf 79790579942186610048679940) (lf 927848736091652124) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 10994520702000933650442) (lf 8855274917277769089064) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 16577650899) (lf 860280998456541222) (lf 16577650899) (lf 16577650899)) (node (lf 2072701) (lf 120956211462164) (lf 2072701) (lf 2072701))) (node (node (lf 10805715081) (lf 119859854393416) (lf 10805715081) (lf 10805715081)) (node (lf 1499191) (lf 7896161326730020814902) (lf 1499191) (lf 1499191)) (node (lf 106994141370981130044981282) (lf 105015306321970) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3326217) (lf 120960372588580) (lf 3326217) (lf 3326217))) (node (node (lf 14698373275) (lf 819734301850910736) (lf 14698373275) (lf 14698373275)) (node (lf 1663171) (lf 860280996443275272) (lf 1663171) (lf 1663171)) (node (lf 1925227) (lf 1044957722384859206) (lf 1925227) (lf 1925227)) (node (lf 3178821) (lf 1044936275599523896) (lf 3178821) (lf 3178821))) (node (node (lf 1400995) (lf 1080987063388209176) (lf 1400995) (lf 1400995)) (node (lf 13893197967) (lf 1044912086343999500) (lf 13893197967) (lf 13893197967)) (node (lf 1675407238955417700) (lf 882780298319101960) (lf 1675407238955417700) (lf 1675407238955417700)) (lf 3285391))))) (node (node (node (node (node (lf 155655) (lf 3482023) (lf 155655) (lf 155655)) (node (lf 10773348921001831055364) (lf 6862945485923151052828) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 15101190289) (lf 81370236092436) (lf 15101190289) (lf 15101190289)) (node (lf 16980549875) (lf 1098953083654111240) (lf 16980549875) (lf 16980549875))) (node (node (lf 756683911430455428) (lf 1134996726765027356) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 11745452171) (lf 1008898681950765096) (lf 11745452171) (lf 11745452171)) (node (lf 15101255893) (lf 1004403883113906214) (lf 15101255893) (lf 15101255893)) (node (lf 1711436586065756220) (lf 9002758786880050085908) (lf 1711436586065756220) (lf 1711436586065756220))) (node (node (lf 5570453523) (lf 138551552344136) (lf 5570453523) (lf 5570453523)) (node (lf 11437512781245968597014) (lf 9298122883533751631926) (lf 11437512781245968597014) (lf 11437512781245968597014)) (node (lf 1876131) (lf 909832140035276850) (lf 1876131) (lf 1876131)) (node (lf 3457297) (lf 801731996492890150) (lf 3457297) (lf 3457297))) (node (node (lf 10477894764999764770828) (lf 954842291477479440) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 4899512325) (lf 801715506838388744) (lf 4899512325) (lf 4899512325)) (node (lf 1925323) (lf 120959836610634) (lf 1925323) (lf 1925323)) (node (lf 3162439) (lf 8560172056890246201400) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1597587) (lf 3539325) (lf 1597587) (lf 1597587)) (node (lf 100617059360903) (lf 819740898920677404) (lf 100617059360903) (lf 100617059360903)) (node (lf 102158438002440724053245970) (lf 1004411578487455764) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 7986667575) (lf 7453367386077380771848) (lf 7986667575) (lf 7986667575))) (node (node (lf 13624270987) (lf 1080971124227833896) (lf 13624270987) (lf 13624270987)) (node (lf 11142328842871013425166) (lf 8855419032465845207080) (lf 11142328842871013425166) (lf 11142328842871013425166)) (node (lf 9224371956933029675210) (lf 1044957720237375526) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 974959) (lf 891794094777925652) (lf 974959) (lf 974959))) (node (node (lf 10182981046450943836164) (lf 1135024766928781398) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 12416639145) (lf 1080977167783411784) (lf 12416639145) (lf 12416639145)) (node (lf 7852564517) (lf 120959098355768) (lf 7852564517) (lf 7852564517)) (node (lf 3522845) (lf 9002893904764476096550) (lf 3522845) (lf 3522845))) (node (node (lf 270359) (lf 837755296490422296) (lf 270359) (lf 270359)) (node (lf 98531217821735768159698950) (lf 120959097962504) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7584211051) (lf 127558114336872) (lf 7584211051) (lf 7584211051)) (node (lf 3359055) (lf 945864778902454332) (lf 3359055) (lf 3359055)))) (node (node (node (lf 10000375941) (lf 954870333050617872) (lf 10000375941) (lf 10000375941)) (node (lf 57727649128487) (lf 9298113862040845713436) (lf 57727649128487) (lf 57727649128487)) (node (lf 64327135043605) (lf 12818186276) (lf 64327135043605) (lf 64327135043605)) (node (lf 17248985321) (lf 666609714691473420) (lf 17248985321) (lf 17248985321))) (node (node (lf 3154255887) (lf 981880387217866798) (lf 3154255887) (lf 3154255887)) (node (lf 7583703057) (lf 9297996778346138517550) (lf 7583703057) (lf 7583703057)) (node (lf 1008927827197329564) (lf 1098971775352168490) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 9445859000902036996286) (lf 9003056024455457079316) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 12282159239) (lf 981863889643962384) (lf 12282159239) (lf 12282159239)) (node (lf 1126004372998078634) (lf 8043744299713359953998) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 16577798375) (lf 1004411581708681284) (lf 16577798375) (lf 16577798375)) (node (lf 3195179) (lf 891813885987192880) (lf 3195179) (lf 3195179))) (node (node (lf 1826971) (lf 837765192095219736) (lf 1826971) (lf 1826971)) (node (lf 1477237857281671176) (lf 747674510333100044) (lf 1477237857281671176) (lf 1477237857281671176)) (node (lf 1974385) (lf 666607514057605128) (lf 1974385) (lf 1974385)) (node (lf 3424599) (lf 9003056050843736145988) (lf 3424599) (lf 3424599)))) (node (node (node (lf 13356032135) (lf 117660831105048) (lf 13356032135) (lf 13356032135)) (node (lf 128105521160359) (lf 7600878305864728363048) (lf 128105521160359) (lf 128105521160359)) (node (lf 16443416725) (lf 115461539381284) (lf 16443416725) (lf 16443416725)) (node (lf 8255135803) (lf 7305793435686459179020) (lf 8255135803) (lf 8255135803))) (node (node (lf 10035172900632860393480) (lf 1135007172595253302) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 8929061901273685835922) (lf 8855446057362144362542) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1585337444088922144) (lf 115461539381296) (lf 1585337444088922144) (lf 1585337444088922144)) (node (lf 3219847) (lf 120958627545124) (lf 3219847) (lf 3219847))) (node (node (lf 6107144219) (lf 8855193839290336739344) (lf 6107144219) (lf 6107144219)) (node (lf 1441222253529727024) (lf 127556167467103) (lf 1441222253529727024) (lf 1441222253529727024)) (node (lf 108807456308923179341512744) (lf 909835989198389318) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3359035) (lf 120959835652144) (lf 3359035) (lf 3359035))) (node (node (lf 6509830161) (lf 116553870278680) (lf 6509830161) (lf 6509830161)) (node (lf 1053962173196812426) (lf 891817738975625228) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 16846332147) (lf 1044909887320260616) (lf 16846332147) (lf 16846332147)) (lf 3162467)))) (node (node (node (node (lf 1138821) (lf 3277173) (lf 1138821) (lf 1138821)) (node (lf 30239724199943) (lf 7895963154052764991516) (lf 30239724199943) (lf 30239724199943)) (node (lf 15034073232) (lf 1004396185324437524) (lf 15034073232) (lf 15034073232)) (node (lf 16980549875) (lf 828737102253850632) (lf 16980549875) (lf 16980549875))) (node (node (lf 92368641532038) (lf 878301994170105896) (lf 92368641532038) (lf 92368641532038)) (node (lf 102816082649227) (lf 8043708250025619996712) (lf 102816082649227) (lf 102816082649227)) (node (lf 15034138836) (lf 882796792805621798) (lf 15034138836) (lf 15034138836)) (node (lf 16980599005) (lf 882786895388868628) (lf 16980599005) (lf 16980599005))) (node (node (lf 14161191059) (lf 1008919579315667022) (lf 14161191059) (lf 14161191059)) (node (lf 135801968418983) (lf 954865381221662778) (lf 135801968418983) (lf 135801968418983)) (node (lf 1892515) (lf 1044932977064927282) (lf 1892515) (lf 1892515)) (node (lf 3277077) (lf 891803990382477350) (lf 3277077) (lf 3277077))) (node (node (lf 121506572230805) (lf 1080943082922901520) (lf 121506572230805) (lf 121506572230805)) (node (lf 116561454579844) (lf 882810539452432392) (lf 116561454579844) (lf 116561454579844)) (node (lf 16846250187) (lf 1044946171204460618) (lf 16846250187) (lf 16846250187)) (node (lf 3293511) (lf 990900782021263416) (lf 3293511) (lf 3293511)))) (node (node (node (lf 1409359877) (lf 107214597963811) (lf 1409359877) (lf 1409359877)) (node (lf 6715398561535624495238) (lf 837755297430192156) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 133605361377491) (lf 945860935041040404) (lf 133605361377491) (lf 133605361377491)) (node (lf 2023607) (lf 7453376393276635529224) (lf 2023607) (lf 2023607))) (node (node (lf 1155085) (lf 878301994572759086) (lf 1155085) (lf 1155085)) (node (lf 131403384938639) (lf 6863008546213539004462) (lf 131403384938639) (lf 131403384938639)) (node (lf 9224371956382669815962) (lf 105014769352746) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 2105591) (lf 1044916484390223892) (lf 2105591) (lf 2105591))) (node (node (lf 14295408787) (lf 1080987068958376032) (lf 14295408787) (lf 14295408787)) (node (lf 33539064487963) (lf 1135023662652096584) (lf 33539064487963) (lf 33539064487963)) (node (lf 15638241477) (lf 1098983324787834936) (lf 15638241477) (lf 15638241477)) (node (lf 3178789) (lf 8560235097389424853030) (lf 3178789) (lf 3178789))) (node (node (lf 221199) (lf 1134992876326060056) (lf 221199) (lf 221199)) (node (lf 127008023044231) (lf 1044909887320743944) (lf 127008023044231) (lf 127008023044231)) (node (lf 7449960527) (lf 134155183489119) (lf 7449960527) (lf 7449960527)) (node (lf 3490127) (lf 127558113624124) (lf 3490127) (lf 3490127)))) (node (node (node (lf 1105927) (lf 1080971122617221136) (lf 1105927) (lf 1105927)) (node (lf 31339370061861) (lf 9298239962830412316700) (lf 31339370061861) (lf 31339370061861)) (node (lf 14295916741) (lf 122607492284452) (lf 14295916741) (lf 14295916741)) (node (lf 16443580601) (lf 76969035464716) (lf 16443580601) (lf 16443580601))) (node (node (lf 9731956871) (lf 1080959579020197934) (lf 9731956871) (lf 9731956871)) (node (lf 63225878437907) (lf 981880382318772270) (lf 63225878437907) (lf 63225878437907)) (node (lf 794719) (lf 101161445556272) (lf 794719) (lf 794719)) (node (lf 1056893) (lf 909818389160312868) (lf 1056893) (lf 1056893))) (node (node (lf 13745439023113) (lf 6198808649475800924176) (lf 13745439023113) (lf 13745439023113)) (node (lf 4094124061) (lf 9298167932724164952142) (lf 4094124061) (lf 4094124061)) (node (lf 16040911015) (lf 945863686705791044) (lf 16040911015) (lf 16040911015)) (node (lf 3359023) (lf 1044936275599491120) (lf 3359023) (lf 3359023))) (node (node (lf 1564815) (lf 981880382318559256) (lf 1564815) (lf 1564815)) (node (lf 5302214667) (lf 105012756086796) (lf 5302214667) (lf 5302214667)) (node (lf 1657395039200722992) (lf 7305577260705321746440) (lf 1657395039200722992) (lf 1657395039200722992)) (node (lf 3440987) (lf 1044956073117417542) (lf 3440987) (lf 3440987)))) (node (node (node (lf 40133852209159) (lf 756694358065217564) (lf 40133852209159) (lf 40133852209159)) (node (lf 127555698237606) (lf 8264961092519480180776) (lf 127555698237606) (lf 127555698237606)) (node (lf 134704470204565) (lf 14764728356) (lf 134704470204565) (lf 134704470204565)) (node (lf 16980598971) (lf 990907376138338316) (lf 16980598971) (lf 16980598971))) (node (node (lf 10035244966473436856328) (lf 963877535123947578) (lf 10035244966473436856328) (lf 10035244966473436856328)) (node (lf 16443187349) (lf 8264979114614571089974) (lf 16443187349) (lf 16443187349)) (node (lf 1843361) (lf 14764728368) (lf 1843361) (lf 1843361)) (node (lf 3326211) (lf 120959432949796) (lf 3326211) (lf 3326211))) (node (node (lf 10537361547) (lf 783705504831881232) (lf 10537361547) (lf 10537361547)) (node (lf 1597507) (lf 860268901815189512) (lf 1597507) (lf 1597507)) (node (lf 16175145191) (lf 945864779774967878) (lf 16175145191) (lf 16175145191)) (node (lf 3375425) (lf 134155183489072) (lf 3375425) (lf 3375425))) (node (node (lf 15100813457) (lf 1008919572671741976) (lf 15100813457) (lf 15100813457)) (node (lf 22280749068) (lf 909804096918732812) (lf 22280749068) (lf 22280749068)) (node (lf 16577880243) (lf 8560036922513145774088) (lf 16577880243) (lf 16577880243)) (lf 3309923)))) (node (node (node (node (lf 1138823) (lf 3449251) (lf 1138823) (lf 1138823)) (node (lf 88859811084653856798556166) (lf 6715398554930970476572) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 16107962512) (lf 860288693830090772) (lf 16107962512) (lf 16107962512)) (node (lf 16443547861) (lf 990893082218528776) (lf 16443547861) (lf 16443547861))) (node (node (lf 5033271307) (lf 927848736896958504) (lf 5033271307) (lf 5033271307)) (node (lf 1433647) (lf 7896161319033439420456) (lf 1433647) (lf 1433647)) (node (lf 121510733439179) (lf 909832139229970470) (lf 121510733439179) (lf 121510733439179)) (node (lf 16980549853) (lf 7231952420594004721684) (lf 16980549853) (lf 16980549853))) (node (node (lf 14161240211) (lf 1008922875703066708) (lf 14161240211) (lf 14161240211)) (node (lf 9076653869361651826838) (lf 7896134307331279798330) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1990851) (lf 882806688410271800) (lf 1990851) (lf 1990851)) (node (lf 3408153) (lf 990889785696862246) (lf 3408153) (lf 3408153))) (node (node (lf 121506840682637) (lf 8855391997673941401616) (lf 121506840682637) (lf 121506840682637)) (node (lf 1630279) (lf 891787499385962504) (lf 1630279) (lf 1630279)) (node (lf 1974507) (lf 120960373481554) (lf 1974507) (lf 1974507)) (node (lf 3457353) (lf 990907379091128376) (lf 3457353) (lf 3457353)))) (node (node (node (lf 2483134469) (lf 756694357259911184) (lf 2483134469) (lf 2483134469)) (node (lf 8486322024707295297670) (lf 954848888547246108) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 8043744303020015894674) (lf 1044940126843371540) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 16577781943) (lf 990907375869902856) (lf 16577781943) (lf 16577781943))) (node (node (lf 9887580933094851559428) (lf 878304193596047406) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 1071961176664227982) (lf 8043600166933097791534) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 139103053766869) (lf 1004411579963850794) (lf 139103053766869) (lf 139103053766869)) (node (lf 2056439) (lf 9002893894868871446548) (lf 2056439) (lf 2056439))) (node (node (lf 14295408773) (lf 756683904919994384) (lf 14295408773) (lf 14295408773)) (node (lf 11585104750433446281258) (lf 1008926169741606984) (lf 11585104750433446281258) (lf 11585104750433446281258)) (node (lf 1892455) (lf 122608700391484) (lf 1892455) (lf 1892455)) (node (lf 3309861) (lf 990893084500230186) (lf 3309861) (lf 3309861))) (node (node (lf 1319067) (lf 92363808899096) (lf 1319067) (lf 1319067)) (node (lf 1035945575395639430) (lf 1099000913752653832) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16175194319) (lf 1099005867393450088) (lf 16175194319) (lf 16175194319)) (node (lf 3227987) (lf 990900782826569796) (lf 3227987) (lf 3227987)))) (node (node (node (lf 9597689991) (lf 95668450738200) (lf 9597689991) (lf 9597689991)) (node (lf 57728185999397) (lf 7600842277067709333544) (lf 57728185999397) (lf 57728185999397)) (node (lf 134705007206611) (lf 107764957872164) (lf 134705007206611) (lf 134705007206611)) (node (lf 2105529) (lf 8560036924712169029644) (lf 2105529) (lf 2105529))) (node (node (lf 13892706443) (lf 878304194132918326) (lf 13892706443) (lf 13892706443)) (node (lf 11289920815357025861650) (lf 7822347324439237607470) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 1843423) (lf 107758515421232) (lf 1843423) (lf 1843423)) (node (lf 2105597) (lf 4026925092) (lf 2105597) (lf 2105597))) (node (node (lf 10330320810210796666888) (lf 702640711539064848) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 1564859) (lf 8855419056655101018196) (lf 1564859) (lf 1564859)) (node (lf 9076870068535266164902) (lf 120959433171012) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3244337) (lf 127550328635440) (lf 3244337) (lf 3244337))) (node (node (lf 2214830105) (lf 100060390408216) (lf 2214830105) (lf 2214830105)) (node (lf 58829174300683) (lf 801717705861644300) (lf 58829174300683) (lf 58829174300683)) (node (lf 1974511) (lf 9002677715489687502856) (lf 1974511) (lf 1974511)) (node (lf 3318163) (lf 1044956073385853002) (lf 3318163) (lf 3318163)))) (node (node (node (lf 40133852274697) (lf 878301993364799516) (lf 40133852274697) (lf 40133852274697)) (node (lf 127555698237576) (lf 7600896320263237877800) (lf 127555698237576) (lf 127555698237576)) (node (lf 12618104422856248672278) (lf 134153237332004) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 16846250171) (lf 828743699055018004) (lf 16846250171) (lf 16846250171))) (node (node (lf 88520417976457) (lf 113262784528456) (lf 88520417976457) (lf 88520417976457)) (node (lf 134152768077972) (lf 1008906378532159542) (lf 134152768077972) (lf 134152768077972)) (node (lf 876647) (lf 134153237332016) (lf 876647) (lf 876647)) (node (lf 3211529) (lf 1044943972181000228) (lf 3211529) (lf 3211529))) (node (node (lf 14698111123) (lf 8855220860888101011472) (lf 14698111123) (lf 14698111123)) (node (lf 680003) (lf 122604673597448) (lf 680003) (lf 680003)) (node (lf 15638241449) (lf 122610312069190) (lf 15638241449) (lf 15638241449)) (node (lf 3506497) (lf 882806686598266936) (lf 3506497) (lf 3506497))) (node (node (lf 352291) (lf 1135023662652096536) (lf 352291) (lf 352291)) (node (lf 12322920488879339913230) (lf 120955675074572) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 9224480056519836713138) (lf 8560054936911655288840) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 3309929)))) (node (node (node (node (lf 1204363) (lf 3391869) (lf 1204363) (lf 1204363)) (node (lf 127005338443943) (lf 8264925057125391384604) (lf 127005338443943) (lf 127005338443943)) (node (lf 63228026216531) (lf 882786897200971796) (lf 63228026216531) (lf 63228026216531)) (node (lf 16980549845) (lf 891787497708158984) (lf 16980549845) (lf 16980549845))) (node (node (lf 10403029131) (lf 981891932425502760) (lf 10403029131) (lf 10403029131)) (node (lf 61026049810471) (lf 9298113868637915480104) (lf 61026049810471) (lf 61026049810471)) (node (lf 138003407855819) (lf 120957419905062) (lf 138003407855819) (lf 138003407855819)) (node (lf 1056879) (lf 990893083023835156) (lf 1056879) (lf 1056879))) (node (node (lf 46731190542357) (lf 981902379597906006) (lf 46731190542357) (lf 46731190542357)) (node (lf 3825655833) (lf 9298113878533520130106) (lf 3825655833) (lf 3825655833)) (node (lf 7852597349) (lf 1004411580903374904) (lf 7852597349) (lf 7852597349)) (node (lf 3522841) (lf 120957419618342) (lf 3522841) (lf 3522841))) (node (node (lf 990879889489084564) (lf 8265123208911926280208) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 98531217821735768226848834) (lf 1004413776705437704) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 2072817) (lf 1044950569250971730) (lf 2072817) (lf 2072817)) (node (lf 3195211) (lf 891820483057057852) (lf 3195211) (lf 3195211)))) (node (node (node (lf 4630814725) (lf 878301992559493136) (lf 4630814725) (lf 4630814725)) (node (lf 22542605918217) (lf 7896134290838605381660) (lf 22542605918217) (lf 22542605918217)) (node (lf 1744981) (lf 1099000914557960212) (lf 1744981) (lf 1744981)) (node (lf 16577896633) (lf 9003056017858387312648) (lf 16577896633) (lf 16577896633))) (node (node (lf 10537279629) (lf 927848737299611694) (lf 10537279629) (lf 10537279629)) (node (lf 62125695688721) (lf 837765193034842158) (lf 62125695688721) (lf 62125695688721)) (node (lf 123709890928797) (lf 945849386612178986) (lf 123709890928797) (lf 123709890928797)) (node (lf 2023647) (lf 9002920916466635718676) (lf 2023647) (lf 2023647))) (node (node (lf 5838675991) (lf 79169669234704) (lf 5838675991) (lf 5838675991)) (node (lf 138001260109995) (lf 1135039055815114824) (lf 138001260109995) (lf 138001260109995)) (node (lf 7449927751) (lf 127556167467068) (lf 7449927751) (lf 7449927751)) (node (lf 3309863) (lf 8560181056392919564330) (lf 3309863) (lf 3309863))) (node (node (lf 1826977) (lf 981877083783626776) (lf 1826977) (lf 1826977)) (node (lf 57729259986953) (lf 105012755988492) (lf 57729259986953) (lf 57729259986953)) (node (lf 16040911055) (lf 7231754255613330292744) (lf 16040911055) (lf 16040911055)) (node (lf 3391829) (lf 990907379896434756) (lf 3391829) (lf 3391829)))) (node (node (node (lf 11208351879) (lf 13086818328) (lf 11208351879) (lf 11208351879)) (node (lf 57727649128457) (lf 8855220874082240544808) (lf 57727649128457) (lf 57727649128457)) (node (lf 16443482325) (lf 122608834625572) (lf 16443482325) (lf 16443482325)) (node (lf 8389615707) (lf 7231952416195958210572) (lf 8389615707) (lf 8389615707))) (node (node (lf 1187857) (lf 963877534855512118) (lf 1187857) (lf 1187857)) (node (lf 12550824083) (lf 9298113871936450363438) (lf 12550824083) (lf 12550824083)) (node (lf 1843297) (lf 122608834625584) (lf 1843297) (lf 1843297)) (node (lf 2105569) (lf 134148203610148) (lf 2105569) (lf 2105569))) (node (node (lf 10330428900450345582600) (lf 6862945479326081286160) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 8657543217) (lf 8265123247394833252438) (lf 8657543217) (lf 8657543217)) (node (lf 62129454227529) (lf 1044957722250641476) (lf 62129454227529) (lf 62129454227529)) (node (lf 3326259) (lf 1044942872669356080) (lf 3326259) (lf 3326259))) (node (node (lf 2214797329) (lf 102259413696536) (lf 2214797329) (lf 2214797329)) (node (lf 120410416439435) (lf 76972189777932) (lf 120410416439435) (lf 120410416439435)) (node (lf 7852679251) (lf 882780298319003656) (lf 7852679251) (lf 7852679251)) (lf 3473761))) (node (node (node (lf 79791760605864921497911300) (lf 963877533110681628) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 10994736881380318601250) (lf 9297996775047603634216) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 14430134423) (lf 105014500917286) (lf 14430134423) (lf 14430134423)) (node (lf 1711438235534573684) (lf 1098959680723779604) (lf 1711438235534573684) (lf 1711438235534573684))) (node (node (lf 720655664502898824) (lf 123156241842248) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 31339772796967) (lf 8265096208204882935862) (lf 31339772796967) (lf 31339772796967)) (node (lf 1892581) (lf 882810542271004722) (lf 1892581) (lf 1892581)) (node (lf 3522827) (lf 127558113624100) (lf 3522827) (lf 3522827))) (node (node (lf 8043618171440365453450) (lf 9297978747454954586128) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1728707) (lf 105012487651336) (lf 1728707) (lf 1728707)) (node (lf 7181262891) (lf 1098987173548294214) (lf 7181262891) (lf 7181262891)) (node (lf 3195205) (lf 7305793459875714990136) (lf 3195205) (lf 3195205))) (node (node (lf 1466531) (lf 1135030259721961496) (lf 1466531) (lf 1466531)) (node (lf 16040714439) (lf 1044957718492545036) (lf 16040714439) (lf 16040714439)) (node (lf 1675407238955417684) (lf 891787497708060680) (lf 1675407238955417684) (lf 1675407238955417684)) (lf 3375473))))))
set_option maxRecDepth 524288 in
private def p31317 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x427e1ab909ea15f0dfc85750f983ce1392823c6d5208d42062bf9080a0cb0df483250678bea419a827c37d209d43de02e902aa0ab0df482a439186f20e42808c35b202143d60249000a00b14bc802475b80961d6a159c35b0565100e26e8402894f1364253438f86f20e3a1c6c37907190fa61be83e887c70df41f143e186fa0f82189c35906250c5e1ac831686330d6418c443586fe10d21a6c35706990d1e1ab8346868b0d5c1a2423583f608d2118c1fb046108de0fd8236887b0dfc21e443786fe10da117c1fb045d0ede1bd83b6890b136c242431186b20c4218ac35906290b9e0ff82e6852307f414843b586f60ed21d8c37b07610ece1bd83b287cb0df41f243e786fa0f9a21dc37f087512be26c84ae8957136425544a989b212a2256c4d909593fb61be8fec87730dec1dc50a786fe429a812c359204943ce024900688df012c23750f182b243be3ee8719902e1c62876c03d07151d0e40b8742a1d71d943e4c7e30f911d8e40b8762a1d30a141a250e780ea37e2872c1710335438e30090e187161e0c40850df820641f286ec7111021436e2a9854b0cb543662ca859b0a35435e0bd8090a1ab1b1c15781d28773019c2aa83b8a1a707fc337866905cd434606c80d500510e2e1b8838aa19f143400e823289c7133c36a84e2a19b1b5408f90bb20ba43224ebc9d7136e0c7c53249d78642275a25dc66d09761a6221cc37f0871432e1ad80d1202143260ed834f02ca0622863c4451f7d3f0622384451f8143160ee87e503121c9e3bd8726a18707a485950c182d6199c20d8492a17f19bc1a3509da13a3bba273c4cf09cd0e4e0228392a17b16d42d9851aa177133c0ee84e2a17302fc0d14dc39c42374c0c18dc2a16f3b147e284431fb541f61b8803d024a41f41c544398bea10e285ac16f0176066a7b5cf611d2a110c7b54439823210e2859c4cf0daa138c826836aa1630df42c9851a86930d5c1a4474d8eda1d32857c10f087542b600a801d010d42ae85290a980b608d2853c4d909b610d2852c5530a9e1b1a851c285068d0b560fc82d4a1430dfc0878438a13f19bc1a4509d9cfa110c77e509b86fe10e24ebc31d13ad426629d80530ad202043fb86fb8fae1bea84bc8970642218284ad0730b06146a849c043011942461bd854907691e760fd854b04611d3e3ce874ea11f031c153434b86ae0d2a846c3570cde0d2a845c17103410ade1ad82b6a11314842b45087856642162e085bd0a35420e1e08521071542060fb809905051e0e3eb8782a0ff041401d8445203a405409247118fae1c4283ec7850e271db438950459c6e38f42208e2a8fc31424285867a8e471b541a781db02d61f643ed87e1105620843f187670e461ddc82281891fbe0b2c08d831b05e93fde2aa8ff6a0f714ac2a59056a0f316b415f80c705492006365865f0d0a173c40f8821100141de367836889cb133c36884e48e8302fc05d874100be00a283ac7450e5d41ce82b86d70d8d41c61bd84dd09b60ee2837c6430caa1b1a836c099050141ae143828907cd1d6640c8758a0d3146c30385a2a0cf046421e46f78dee1dfa832c0a307c5418e3b7906190561d3a82fc4cf09ca061c82ec7db20b7208439150598f3a1e9a82bc66b0cd2146a119c1fb0465415605183e49fef07ec7fb5053835e03aa828c1670929413e05183e6a09b1ddc825c7e30fc1412618e904783d20db2822c66702d60ce2821c3570cee16cc363504189b20d5c33c86c68723012c1c841a58c261a620d1c1a3036e069281fc4470206049a103c523040d40f611f903b840a40e603f881b8e621bde40d86f6a06f03e406150358cde1b1a819c7c310561c52818c259040940be372877ca05b094c102502b8a0a13fc1da420983e600dc10450298302049a813c1f30411409631c814b0629408e2e38410a04303e4044501f888a0414093501d8a4e082280dc1dd203306d4271872910561f6280bc127202b1cd4387c7fd0e1d18ee31d86470d8d404e0dd81b9056e1af418b50118b720ada048c66d0955023e048800d011d403e32086530d8d402e1be8593015a0f92804c10b0212074a73ac0e3006200bc73a900b20110ad61ad82b49b8f13742e184028e8306340c980bb03a604240fd80c3005206340c98dc68de31bc43a0473f8e7e1e3e3eb878ea01700ac3ad479d90561ffa3c3c8190f391b9637287868007000c000900aa01b1e1c40c87f288df0de4237474590321d123dcc7890f3d1bae37587b88feb14ec1d146e78dce1fd2805c32d0bc20b5a3aec6eb0eb91e2637387888eb70de4232838e8e7b1cf440d875aa01300cc0188ed888df14d4237500786f214bc1c8446f88de0e4a158c35b05611d1e39e881b0e8d4016232900386f20e4a39dc8190e7540061bc83909fff14f42b44ffd8fbe1c1e4038706828b05140a480289ff7051c0a180289ff3031c15d80ec9fef019c11a4ff58ece20ac40e46f38fbe1bcc40285ce9fe7020c04280289fe3398c0728e169fdf06e40e081a09f2b3e141f58f949fdb05bc0b983e69fd707ec00e850d046d3fa60dd81c3034108160f982049fcf1ad4356817106913f8e7f188d10576213a7f2c2bd058e25b27f1c2bd058e20f27f0c05f1b8f018c0e9439580920e526dccfe11b7200b40188e409b733f846e380371b713f860178035007636ea7efc1e906d1) (ReplayFast.packedGroup 6 0x2d40ec90691ffa03aa8fbc2850695203e2e1910301ba0adc407821d043e0edc20151f581b2089c15b5019899e04fc80c51f380a208628eec5c323b947c603b815ca3df197c34251ed857e173a8f5c76b031147a635b86330c72428425551e7808602223d6c7ad0fbd04b60b6812d033947960f184e721561a0a8f1c43d08e1430636690c0a3c3434415b51df86fe0df425451dd81ba0ada8edc171033d47663138304a2db45b43d551d78dfe1ec28eac17703a5442688480eca3a71c9c0c5476b8e4a1daa89bc1650cc244dc0c5472980a214f439451d18e4e1a0a8e7c287056947363b386ef067204ec16583148fcf1b9c3f351cb84360acc15886bd03920c5a0b4c16906714726142910381ba440a8e3c06b0416156413a51c58d9e45741b6428d8cee0a341a5519786ae465a8e1c04320fe00a28e0d0ab09cd46fe022838ea37b1c643b9836ca33b077408f919d217546ee26c817303a546e60b984b5034146de0be8348a36b1f1c3ee51b3823e061a8d8c7cd0fb546be1b5818b235b1c943bb5165a2ca0e2a8d5c6b9227d05be0b6816f1fe546a62748e02a2f705948bd51a782da05bc014517b86a645ea8d2c13d02b91ea63e687a8a3471ffc2e751a18ac201e4385519f89ce4676877815e8c6318c4363519b879646662d883f4a32f19cc1a485ef8bde1b1a8cac5b10549464e2b491918dce1cc28c1c17123053d9e7ae83eb1ecd463e2c88290a31b1b8c3979026a3170a1489f81c3211946261aa86cf06d5461e3ca83c4a29b0d4c8a65185818e0aec0755183850a460689f917f8d720d2a8bec16522f7198419d51798d9e45de1b591758d0a45ce3f78770a2e31e5c3ef516f84360c5c0e49010a2db1f1c23c45d3818a06bc2e9516b83ce01dc8b4c4e721de05728b3c049071d44f6369913ca28b06bc8a2513389b644ca8b2c7390f09458e7fe84e6a2c3418438246678cce0f2c24a515f86d24576889815ca2b73fec18b515981960fda8abc679095d45562ce851aa2a702f405c8028885b12bc256842d09994546313914f828211e28a6c16503ba1f6c82d80b50315452e16390b2a29303241fb83bf0ba1451e02380c2a28b0dac88f80eaa28716b415e913ca283034489fc285056944f689191170b9d44ee36581670cbe0f2c3429127092944e63e58720a26f1a14393c727104d44d602d8232a0a7414c0c551338c721b1a898c533071944be09f815ca25b05cc256512b8aaa0eda894c65f0929449e3cc8824a22b44542e7512582fa19e4256469f823e06222e9c33b04f20ad22e6c5d30d3e1732891c1db224141468288776a2431b4c1b5511f8e121dda88ec0d1056944160689104a2371fc42e851198b560e641fb51178ef2202a88ad10b09cd444e38e8776a2230e641e2510f8cbe443620d8492a217412c40451098f4e1c12883c0d1050a44162dc82b4a207170c15a51018b620a9a87fc52f07191c2e076870b0ba143a63758780a1ab197c24950c189ce1a14855c7ef0fb5428e7fe80eca133093476e50878eee412c87d5083827e056283fc05700b2074a394c6ed0e511aae0da86aa8e171c2c405507b802e021a836c52521c541ae32f88069dbf3b642928edea0d31b342734e8f88823a3a82fc76b0d9a414682584e6a09316e41594741808e1d0281fc35b21a940f62989068a037133c80d502d86b6421a80ec3bf2131404e0fd90aa9ff3077482f482d806240f2415c35721d120a626890c0904300cc841481f86b6428a40cc1fb20f5205e0f9907e902b15fc836480f86fa41aa403c4d120a120160de90128feb0dcc3fa47fd807640723fdc527204d081e0f982068fc71b5482447d7807a40fa0d2c6d703491f4e291902c85a307e4168420183e6080213fc1f704fd0a0e0fb8282850307dc14043db86ea0f6a3bdc1e51ff10e7e1b9839e874b0dcc1d2421983ea086210ac1f50429085e0fa8216842707d4109420383e6080a13ec1f704f90b5e0fc82d685a707e4169442786ee109a1d0c37307410e8e1b983a2874f0dcc1d3442386ee108a215c377085510961bb8424892b134424a43f589aa0fd237fc77b0dfd026e3bd809a8ef31dec3bc471f8ef61c7a385c77b0e1506d63f181b48e4b1f8c39247af8fc61eba3ccc7e30fa51c263f187088edb1f8c3cc471d8fc61c72005c76d00151ce63b687388dfb1db437e475f8eda1d7a376c7d70dd91c0e3eb87028f771f5c3dd47f1900e20123d6c8070f591e5e40387968ea7201c3a947c1902e1f023e3c8170f8d1e5640b87948fdf208440f47cd90421f323dfc8210f7d1e9641087a48ed320843b447eb90561faa377c82b0ddd1f2e41587ca8f8720ac3e147a790561e9a3b3c82b0ecd1d8641587608fdb1ff440747a1902a1e823abc8150ead1c0640a87008e5b206439646e390321b8a3d9c8190f651aae41686aa8fd720a435545818ff6160227ec7ed09f91fa63f584fc8fcf1fa427e472d8fce13f2395c7f109f91ca63f784fc836b1cac0da46ff8e5a06d2377c7290369026e37f809a80171bbc00546ed8dda002a374c6e900151b8e371800aa1fb012c235900289271344249447789a611da23ac4d308e911e6269847887ef13541fb442986ee10a2270c4cf09c1435e26c90d6a1f707a427150bf86ae42fa1c9c3790725024626c8090a15307ec854439586f20e52858c1fd2161)) (q (ReplayFast.packedGroup 6 0x2dc6368181099909ee2748c6c81370eec29d83710066014c130901d24aa054c3f987f7180a1b943ac86fb05da0e8c1d2807f1896314c064847303f2428463385e3020e1cb416b86e30b5e09ec1eb8665065e02c404d8580a1bf111c86f5293807e49e4102529180a60202947c03b02a6095440d528d81ca01fa945c5e9021e116c84d528984ca48f2943c203250746442b252798e621b9c92a5165a2ca081264cc35706b20d6c117823100323262926c0a1052146fe07c8b9b89d2105a3facc7f06b20d6c1178231247a013c00b8509172a2e6c1f283bb07e61fd287ecc7f06b20d6c29b853b046e016c5ca502386ae0d6c80ac593015a0a426b3c7850e72081a684c031040d30a62998c289a0f1cb4397820299731f9c2b44ca9a322159a651c0112005327628483e49933142c1734c298bfa0e3461490009927148c8c98206991b135406581b49903040c80a4c2998fe0d5c1ac835b001a003c008802b00960114024822f046e08e4284850b0a6e152c1738c8d185211746b94c29985230dc5b78c050a460efc02982050e5e1cdc39886e50df61b9c1d1807f0ace0fcc06f9022985330a422e8ba698530d5c1ac82e706b60a4464083e71852025c64c8c93077e11746d34c9383e6014c1b9835706b20b9c64986e50dc60e94082810308e610f46844c9988ba31b2646c35706b60a445fd8be716d22efc64683bf00a60f9410383f30e5e1b943fa47bb8f761cda64bc5e30e59324e3979232985330a46b38cb917363184683837303ee02540298103190a48ca646cbfb17722f9c5ea8bed16d22efc5e5837303f2040c0298099040e3216376873699031aec0e2844f08ba12aa63fc35906b631f62aa8067046d310601d81532029302e2c3904e978b02245bcc017018517f664e8c7f1816072c3608b79194632046468c7d08c213a4247848524da17f463f8c0b08c2043c8578bc5092e325a2fecc7f181632046468c41007e14a481384610e6a1fb435d86c10bba193465485f7021e2f1464b8497098a19f42fe4c7d98fe302c63e845924f131f65bc8ca30d760714642909107f2325c2578c7c990b2de465184e90d76071400b8c85095e0fe4644c5d90819321663e8c9707f20f8a640c52f21f931f663f8c0b08c213a43ad84c7191a06648df4b7998fe302c62086bb038a148c9268c9906ee1184274875b191a00fc813872f0e6e1cc43ac87830dce2de42208ca905de0bb46428c891902095c08385e305ae0cb463e92551926497c257926f8c2a131292fc3f920152de6620803f0a46156463f8c0b10420e2c5bc83bb19260174849832904dd4936620852318fe302c92690fd191a00fc813872f0dca1164087925f178a325c24b90af086e1444239847b07c2324c1f992658a760e7a92fcc7f18160eec1e08c9316f2494c2859282978b31fc60583eb178a011c92dc1990271493663f8c0b08b2310429186c5039e140c85090af092e325c3ad8c8d007e409c39786e524a6496c2018b79246a03e48dfc3eb178931fe932843f24be32a42238445191a326463f872f0dca49bc651924d0a060e3c8df801116f2496c84d5285892e413a926d26524be4934654525f8a62194492f52838776324c940c47b24fb01741db525fa4ca046c93e925f24c949fe29a838ca4fb32342218c9924f749b4178527988f649c6274848ea4cb49c463f87350fda310401d87370e22049c93c926524f632a2932d2650c060d54644527b993a1a5c9388c410076327463f87370e22049c0c0845f24c149e66208c9d0a3a14a42938c8d08d232a263fcc410076409c28e8529191a49145bc8c4118fe48ca810c05d204149ce29a9272a4ef11741c752758e6a1fb42fe446988d20e32939c469072949962f09265190149c60828103193249b4640526f887e111c87f8c8ca4db0d5c1ac926b823217d417352698b0e168a933c52f248949961ab83590bba177c1738119193140160259004a4c7049486e8600a4c313a426647018e021cca92fc43f071949769248204a02b049480a8206a4b711cc23d8c9324b30efc29d805307490e4e29a8392a4af00ec0929015040949561dd853b2111494e23d90a0a4a315241db524f8a6a118c1c9524d887e111c1c68c8ca497409c924c601248f1fb439a5245808a400263fc25118fd490e8758478a48317a4857523f8ef63ff490e523d86b20d6c91dc05b045d47b62d691ec8fd719843f5523983fa07ec15945ef8be617ba91bc6610d0948d6274840ea39f00a486891cea46700ec1005231816a07640c5522f8a6a43d2916c2b5056e0a2410f851aa45716b415f85d0a45316242d1519981964662913c03104aa149c40dc08110360812912c17d0cf212aa911c0cd019e00a2910d11f06d9058e059816303150ce60b286610671487e36a921d83ce139a90dc62702820c1a7b2cf65077a3d7a90cc2551db9485e294838aa42b485490b8ee904a23d3a90bc25f04b23b5290acdf91c32094c6ee513786a644da909c661218148467fd802905b60c52907c14b0909483632f90c0a41705b40cd4113822e044c0e9520994fa2ab48be8a12a40f0114046520588061032901c135033548060078017011945a60f19168a2ef1b3c32f9176a3ff0d5c0b881d2a3fb05c41a551fb80ee46928ecc14123b11da63b48770a3471fac8d1505383b21c243929052a3f3) (ReplayFast.packedGroup 6 0x2fc45b48be7020a177c02e872d084e10a423983d107660fe45f64541807e020412082070e6e1e0c1b8855924da082c1ab83590a822fc460084430bd620841738b6900220064175826f0119150601f80810482081c39b87830e2215043fa837124da0d5c1ac8cbd198a041422185eb024e2084173818116fa004400f90368a8300fc0408241040e49b45c285411b46004400c82eb1a4630a45d0805107824a3a614c5590102082c5cac0f904de022a5c2c7370f061c441b880810a7a15641ab8359020a110c093882103022e141738011003e030c61482eb172930a607c8bb2972b00640088081041609bc0468b89171a0d745bf4b858bba17ac1b8808103ea1cbc3d9872d085215fc2488c0b1b251cce040824104062f8439787330e8a1cec3ab8b85171e01043fa8cb3172a3354040853d04820a6410b82c9009e037c0444b958fea32cc040853d048207d42e38cd50532085c40a80f900aa35246a183f908212e16397873b17c2020429e824100a2085c3fa8cb3053233523fac35706b6162492645fd8776336a199c50b046d09fe29d856684f7016c8f3409b86ae0d6c1af40818bfa0d641ad8c2901361e74134827f01020ccc3fa827b007e00cc5ba427b84f62e143268cf6970b14a41ac835b0f3a08e410287370f061bec5c2835906b61e74134835d17192e161ac835b0a9608dc00c804f001a1e7411c8c7f0c9a35fc1de807f0716039421f8c0116cf04e40cc8dac8feb09fc94c8cd48e1f14441484333810209fc19986f78c9a358229fc1050a810cce1ac835b0f3a09a4133854b046e006400b804f001a08e463f853f0666193461e4333807e14a410287370e221bec37b870f024a04a40818105030215041998b848e1f054c37cc64d17651bde22182f10a830d5c1ac926d05ce17ac6d14333866601f406f80c28a7f0d641ad879d04d2099c11c8c7f18ba2dd460283bd0066054c94886f90e1e0484092844324f6319a090c103020a312c9368c66810309fc1ac835b0a9608dc00b804f001a1e7411c826704d231fc2a081210a4a020462e8b75180a0ef40198153088e4a4437b838a810314942fc803f040a1cdc39a87830fda02043fa815318460ef41c584410a7e30ba3fac52516de111c3fa8ba1102f177c30047f58bf214fe93682f68103149401f82050e6e1bec388808101be01f45b78447024a040c0828b8524da2e82040c525007e081439b86fb0e22020429f8ba68103020419983bd0186308c0c084470251048662b8b8f19aa3074293803102a6081439b87110df601f406f80e517c2030c0c088170242353c081926d19fd15062fc827f06b20d6c3ce826718fe072c36085411aaa1184274848f254212122a0c5f906b20d6c3ce823904ce09a463f85410fea11049508d968feb14945d380330fea0e2c3c28739040a09ea3fac3bd1ae515061ac835b0a9608dc00c800d0f3a09a42a086ab8332118409c4541839e06f407f853f89d2176420b435f852a16241484333810201f41de8cdb01ca2f9a13fc35906b6152c11b8017009e00343ce823904ce09a463f8c511a2a2e2468d8529007e0ef410287370df61e0c03f827f0716037c061864d1a5e111c60b81991a4d09fe68d8ccd17b2014c946409b9852026c071c0e30a46148462b40e39ab614a4639409b985217f463f809b03e61fd46ad8d79007e2e549448bad00a60ef487e82050e5e1cdc37d808100fe33cc37287450bfa31fc6bc8c291ab64a245d683bd00a6038c0728bfb0526330c69f81df16ce0aec1af88151b1a161c82a83f307460e8427b853f0a8204fc13f833306621aaa87ecbad04a233ca5cacd2b19e60d7469f47f58bfa30a404d8c7f0d6a0d64360835b0fea196c298861523262e546a19297253e0efc2848b8f00b608da5cad19318fe0d641ad803f040a4a4c39886e7172a01ac952853704ee08c25cacc7f06b20d6c87e8b950aca016c2e38237254f14242d151938472095c12c923d17111fd62fe8c290fea31fc1ac835b25120ca4118853723264a9412c865117654a9601f92a4a32717f49448c2918fe350c5c78259077e4a5a3facc7f0d6a0d64360835b0bf2196c9448329046214dc3fa8d43171e09641df91931a111fd663f803f0fea4a9610292930e622e5437392a387824222950d26d05e51fd601f837103e60d5c1ac835b047209641178231247a326487e80170a122e1414885e116fa409c39786e50e5a15fc3fa501da03a204a94fcc7f1a8614ec10185a30e62171c3738564a53b335494dcd1525330d7469952978bfa31fc6148d430a764a568c98202a03b1ce41014c9786ba3452332c35706b216be08682e68b030afc8f6874f211d026e04d8c5687af171c2b3432f98a209ee629835d188d07e62c39054813731fc62e8c7307760d641ad809b25120ca45ba822f04623264019800d002e0064284850b189607e421f861b071631dc3c085e10fda18020fcc35706b60a4462281f900a60eec29d837104f61df437283a3074a0fcc23983e521363184633857f192d09ee1b8882104f6194463b427b8882111c6368c67180a10ec09c8497033231841f58bbe813731fc62e8c73077614ec35a86c118a2196c30d86150c16026c5ba923d00b608e492a87f30fee1b94381827b005600e404480f9177d09ee13d848f08e60e941cf800507e6103c06f80f9177e))) (q (q (ReplayFast.packedGroup 6 0x16ac0f28d979b2e0db26d1d10b0ba1367688b85c89b2f446c3ba4d93a2e61a0a6bcc3b3076235b600684ff2001359e14c821697a7136c26c8d788ad3359c5ff8bd317fe14842b48d6d0ff135fe2f490a69af3043c21b4d7386fe419a5e9cbc304a62f4a6b6c7391ad91aae2b386ab00fd35b61028bc297932fac1dc8bc89acf00fc5e14d4389b21374697c58707c1349e02e83b28ad3148426d84dd24aa2fac1dc8bc90a7a15a41e083b300ba2db2691c6cd0d11346e05a81d90d960d541639145235d336e33c817d069533167b38e5a998707ec1374c7780ce44aa636c6d9206931768988c6d18ba149c898843f18ee07cc2ef92490ff932f602a821698ef44c4022804b08ba374a636c04508ba379262ec04518ba44c2633c5d90b4616142c1906e98bb117471e4c4b824e10a43d9870c988b060c80f4c378cda129a617c183202e409a614c58707c9308e2c983e6983713a42064c0597ce1b743634c01898a05cc2664bf5898a13345f8c173095d2f9e316848e97bb096468443a38a760efc02983a297b30c2411a4bd58a7a47ca5e7c53b077e15a25e5d17d0d9e1da41b44bb98c72483a5d9c50109fe0fe41da8b95802e0f925b4c037006236fa5b3c28b02f20d1210ac10705ae0854813428380760cb408182830e921d143ae872f05ae13d481342d185a22f523fac23b04090b465ee82ef007e14a4813872f0e8a1d643fa82d117961cec0408bd905fe08f45b382d509f217742f1821917e201549298be696cf07f40408007020e08645f885370a7a0dfc2f48bfb0a5a162428d42d181020cb416882ff05de2f62168c2d305a213ec00482828feb11b45fa42158eb21cba090c1210e5e081427a84f105aa1cf410a41218e761d64090475f803e0a423a5c1db235d084608382108df314a401f90268423178c214420f810207d41ab835b0422083c39586e30afa024c148466580fa199417846f780120b5a355c2bf042d199632882f88a831d7c39544fd821e04e2197c31b05e504960a989b28243085427c82d480fb01f40908c7705d60cba090c07d177e04843fa8c44824301f49368125177e315c090835706b20b9c080801918ce11042ef86010882177c1b8808103ea20343f687450f66109c2148473092213f48278c610a82205227ec08103ea15f428484fd076e150c62e4121a4da319c22085df0a222d9c62281210d56180c40687b3085212448278c61013215fc33246aba4da319c220851116ce3114040835706b6311c14c8c5318da1aac04c8c6118160d441aa8ac109722862355c08105320d741a8835518a209f4174874b180a1c4401e81268243048460282e9065d19963a28b67188a020414085418532311a29fc73b042d049603e81250a4a315a092c07d18ae31dc290864d18e501f603e80e30a52149c37b407da4da02041ab83590a8219945ca803f00fa14fc5f88bb9020a110c3558c010bd60bac1738bd90022006411e82050e6e1c44092815301122da2355cb950cca150403e853f177249b45f8803f1896020411d8bce8a7f49b404086f90a7e36743558bb3047633ca5d9c03f18951aae9368d9d0886041401f808106ae0d646d985eb05d60b9c6958011003208f410287370e2204940a98089175914fe0408c230a7e08ec35582eb19ed14fe9368c1b0a7e00fc1ab8359040a1cdc3888125024e060460b8bc505ce17ac5d981530cb234ba611c03f24da0d5c1ac84471846081439b87350e221fb430085dd05ce04048148c16984702040fa823b18461ff260dc4430c9a368a5e2c0411789305e008801f01851aae35580808df330dc37c8c1680fb1994614807d0df3306c1ae8c1080fb30a45ca86650a8230bc65e8081007e037c11e82050e6e1bec03e86f88a7f040429f46f981f21be45d64cbd8bf231fe18d82fa985f020401f823d040a1cd43f6926d17e2110c6178817180130be1ab83590bd60b9c00f809a98532e543328541185230bc01f926d18fe34ac6918c4b0c9a34ba63fc03f24da0bac32c8d9d1b66312e5f68204985f30dc60bc659182d30a6040823b1822020411d8c2919ee0bac6664c29810208ec01f926d204e308e5f68ce6972b19945ca8c1c97db177c222924880fb01440a9807c972b020466a823b007649b46a782050e6a1fb439b87110e5e1ecc0828b95088a177c80f86030852060433e84911aaa2e8627484c8972b33546b082eb253519962a082e9253a0ba4040803f0cca204c39c82050d5708ec11e8ccc8ccb199428185110bba0bb493686ab17f62fc460084410c0619f45bec5d90b452d9e1ab835b24991aae93682ed021a2d9c33285dd0c0236b402386aa96cf011c21f8b67087e011c220925b1b2d1cce2ec857a8a8349b404082410a7a1ccc01f854105da19942ee82e9040e1cd439887ed0dce2fb45ca92a317422df45d94bed97e22df46004b958ab20204105826f16dd2df6220860096df03e404745418e6600fc04082410ab249b4105835706b215046178bb916fa110461e85eb05ce004400c82eb040e1cc43738bed172a2dba5f6c0810a7a4a8a5bec03f06e202041208b7d16de359c4104b7d808200fc0408241040e1cdc3c1838b0776408461145418e6600fc1b880810a7a090493682070e5e1cdc39a87830fda1504223882107160eec5be8817174235b45c2c04120412df63d9808103ea) (ReplayFast.packedGroup 6 0x429c65685dd21c50e4e01f8c42829f07cc3fe9075102904063c787368143028426d84dd251902868f984372546040465085df01422dec01882590a4610fc92e4101886e4a8c0508b7b04b2148c5cc8559020230ec606920f17920ddc5bd803103e6136c26c84dd08ce194461a827715322a3454b8205083e1cbc1c9872d06ba15f41ea92a119c904069078101086e4a8c0508b7b006209642918c411946304c6408205029e1cbc3ac87b31915328e0508b7b04b2040462082eb18692f4e83a9080886f10dc94d8ca0886f136c26c837f20ce304c5e98cdf087e111c21b90a7194632da66fc0a116f6096468487350fda1784291860097a715645e98c0c996f136c26e8da0872b14d41ca4c8b8bc60b54213921b0c4e490a080c1050206040495185f518250e4e26d84dd1915073612c85231882001c94740a1a256028428484ff09b213740e680f917920f849228d6b07d6351a0e6c4d709ba103a080c4db09b20404082843d254502868388c5f039a304c69c8c3504ae148c0f9902125460ddc8388b990ab2028465b8cdf1a8e0e4c5e483d31ad615fc8b28ca10bbe341a1c9d07119be351c0e68c131a7230d412b852320424a8c2ac8037040a1cd43f691650726328421f881699bf41c42b48bc9192b0fac6a18d6a8ad3135c26e9276814341c42ac8569187630345e48d77033202822b4d071209e35ac0e68c131a7230d412b852320424a8c2ac803b020a081439b8711192a351c2218127030202841f58568814301040509036992b07346099021254634e461a90710ab232548b285df194132561bc82570a4600ec10287350fda1cbc0f9902125460ddc64a81fb17321cb42be85330a3617ac9578ca0839b41c464a805b0d8607440e686bf0596337c18a8237056a341408d82f09a0b30ec1498bc899bf41c464a8c2d18be357c64a826500b6136c26c85230076337c12982050e5e1d6468285dd0bc64a8c21e80110119357e64a85591b22303269cd0711a71304e26d84dd25492e6629d853d0a6e156494892ab1b562e6464a8d5f16f6304c7b38c0c9abf01146af4c138a7614f49568ca1255636ac27884f909b613640178c1320621cd43f692af20524a8a957c4450c014ab63289290a55714ec29e92ab255a10fc2238443194235fc95152ada52214ec29e92ad0ca23282682c2fd0612341408182d4a55b4aac01e8c130abb13c427c855ca55714ec29e929109e213e42ac8c0d18262f4c328803f25463284220855da1c613c427c855d24b94aa692382049a733254132805b17b1322e69c83b919154a9668283b919054a8e26d84dd19360ee46b852918d661afc2ac87d70cb5464e12b8204a2fb186c247516588c60e4e35986bf0726196a5ccc4db09ba0ec25bdc4db09ba2e641dc8b7a986b136c26e8d1f0772321a5e4c4db09ba2f22616c26521511bd639d86f4982b00fc8b24c1389b613749484c0f8dfa1e4240dc051103515a62b48be4981b30ec0058bbd1812303c6068523181e48bc610803f182a1e1439c87d3182530561c5843f22fa30d2607d19321ba3082606cc3b177a002c6d98c21181200fc61f8c1509b2148c26d8c0d07161104618837f20ce0be2606c4d9181630b41ba852303e630343be872d0afe0a4c60752a189b2137405183e8982b136c26c85df0bc230c46b98c14a53f066426b84d908c2131a94dc4511afd115e22b8d7e905b01444165193a3260eec6134c3b9a8630ea832c0370fa530ee61d9065253311848f952978a7a01441268216a52314f429d928d98860ee462f528983d21b54843d08706d949ee22e9144a0cb30ec8328c2ca327136c26e83c1076601745b95065815e06fc0e3819b20ca0fac610506589ae136422e84c6987730ec61a4c0d89b6137429e853b181a0ee46135029889e464a7b3c46523e536de8eb83f49b57136c26e853d0a76368664883b91a8d36460218d5f84ca344602d808c9943136c26e8cad0772360a61dcd8b23e611941f58d5897ff012c1c74bb199420ee46bb400b80161f5e30d91f287a7136426e90648017135c26d84d91b6e36cc6af8d430a4a36441f58dab17fe002c81484c7098a06040cc867d187600f41e98da106fe419c8538d110bba1f5a1e9c5df1ece407a005cdb31abe36ac6db8525087e11346d085df0c024a2461d8db31abe350c6c88dab24f62ec42268da1020a36dc2ef8033087e14941b8880d1022204c3d9878308520e2c1e983bd00154a262308daaa4f736cc6af8d431b22137426b83eb17fe49de07c840ea4df012493b4db389ae13746d9840e8dd31bac374525b89ae136c926c45d091d483e21f91f389ae35f626d848e8017002c6be5035830240d28d7d0f109cd2f4e2298bd28017136c26e83b90766329c02781f5001541c602e9070a053111c22090291875465622784d909b6464e21b90a71947140c651512b89b6137469350dd8a6643d23ebc4d709b2459c89584c5098e357c33e81810a4a180c86e87d6a2fb135c26c926ea28b135c0df81c709b2066c263512b89b6136421f8447088a357c6d0838f002210da88dc53321fb11741c6506f8a2210f2827c4d909ba02b42c983e8a06b19f4264502997a636826d6c2c71b59408626d84d91ae53d9e86e86029c7b0c5418b82dd0446146a6f2c0cb2329374e6b984709b6707440df8533248a43d407f4dad8da6)) (q (ReplayFast.packedGroup 6 0x1634148535f83d602fc07f535d8a9a0ec28fdc1b923f54d6e067814700d14d4e27f9352a6b30af4558535793fa0af44e84af5827e04f457a5349a6922cea9aac2bd14354d4e28085c4a6a31ae43588c1b0d314d1636286b90d861ac49a2534f8b160f927e2cfc51fba0eec7e8534d9f9e0ef47e1534b81a610329a4c2bd15a1027e04f809d03a54d1e03083b4a68b429411b509f85b2427c9a1c1c10629406e00f81389feb3fd491b47e982ce406a3abc7570fd14d0626f840ca33f0b848cf533f863609b299ec06b02ad4cee1cc813f22b21eac38c87950f8e055c1e1844308e94a362a6928c8f5b0e6427387ad22b14ce600d83b4a66f07ec13652b983ae4ae41b45335823e07841aa907725731dcc3bb87190e4a4ae2976c61f25d946de17091b6a6670c54189814704654cc627492d2a0eb198483a532f82e24cb616c8348a65707ec0ff8312a5734ae40ac532986720d4c0b291eaa64f13a474f44498bf211225e4c5bf179143be8778156a6430c8c10d9320a64b011c09c473d8e7a0b5a991c21b064e09d2990c2dd06254c7e0ff837f0bea146a98ec2dd0629106631381410d721af43e38763083143c60f1811f21e242ea77bcef7077a3bc298dc1fd03f6465220cc47723b2106416585f69ecf3d9c12d92149f9738bc7e583c11f654c660b9843aa62f1b3427053158cce1ea63d49030a62712bc0e08484a623078c09e92fea61f032c8b6c14122d91c9e3938188a61b082c137516d8732189c8b6530b889a12ba984cc8b1e4937be129823b1bdd45a63669168886f041421b530783c6348a769c25f048a0944769530580b60222921c32924854c0e2db840ea6030c6c13b52ffa1e2138a97ec2d920494706257844d0999348e8e08d22a5f7050423b50c5a18a139a97cc13d027e29aa97bc21b04dd4bd6607807ea2db45b41fb52f387963ef2978c41b08ed40ce819815ca5df0d5444352ed89861a62975c32305f54ba62e4876d22214b9e1c183c6a5cb086c971c32304dd4b8616c909ea5bf070418c52dd895a129c0bb909aa5b70e0c1f852d9a226310a96bc13d02b14b5636884e08fcf0f343f352d38706047c75952d189d21a62967c3c1077e3bb2966c53b1925464e368919309cd4b2e36a9168a59304540e952c78a860e9a962c4e91f914b0e0188bdd077e014c81c52c18e3a057295fc14b062d1e4e3d38792a57b00fc102453f8a7e1cba95dc01901111db63b68808997b150c65e529383b6474e1aa9076834f4a4c07f415f82ce474c8f7415b82be069c0ad52b9835a062295bc3b501b20ac295ad29b00ce170c66f52b395f20c7c4f552b184ba090c76952ad80c608d2955d2ab1c32091c6f552ab84be091478e52a593860c7c53852a382720bda6ecc25b048637628afc1e122bd4a860228088a537019c1194e3f9bb2091c6f3430b80c60c2a719ce331c7e0eec7165051a0a22aa2949c1ef08194a460f184e6a51f04f48b442178e8e085a185c30b04694a361ff8067076949de3b1921aa30b003c8c25187a30e1eaa929c399222211e43e18792a4871ac435e86190aee196a920c47f03a548f6888922da2e2139a90cc39908f147ee0e480fe910f43ec8268886a0a31b548288886a3cb044c21e51d587f6402a8e7c2e9033546e602e9090a33f05c41a4519b87fe10328cac0d10561464e3ef87f10b91462615685c4a30b005c04441b7836e070c07f46f580660f0402892970dea01fa8b2c1eb033541561fd9054a29701741da46fd83d603fa355c0510efa1e143bf873b0dfa1b9c3555149857e159a5ecc50309fe0c245ec801905cd1d060fd8740842b178c10a5143a472473a876d085245943ae0f1919ea033078c80c50e38a3e1802168c07d05a1157601f855c985f00dc61745818b5a1602853c521252541d636691e4a0e3077c8fd50678da6450a809d23d202534162a28d04a09f00dc1025037807608122bec5210af931b61ab8c6c988b00d462250318196466a333c16b0ccd40a60f29184a02f079c8a54ca3828e328a5eac24d17a92da601f8b6886730d4c19c4fdf88a6494a653c1db231123d60f691b890430774834481586e220820fbc1f710291ff60f987fc910f1b547ef445b88b649021c9c393194d21e643c88f5069e221a43cc35106aa21e27b3d215049e09746f34dab892e0f9a6d0c05d212535fe290803f2325151e2a285470d8d357e1428cda9a73139c3d683f69a57007c00880fb032e030a684c0650765341e0e081b9033934162c1852b0a35337e2a683b4995b01840e94ca384420c5a650c25b04c2486264dc325065208c2648c53d042d322e1e083bd1e51321e0408241047a34aa168c2d117c1320e040823f04762dfa640c4dd01a6074a621c1e102b1310623b90eb23b1219e0fd837b0aaa415a432c86510ce146a61ac1db03ca078449a4c138b5603243bb87750e121ebc3f8914901d92f262dd851a96f703242d583f6952f13648ea4817a1f60b0c3f28779208d1e3e2f082d48afb0eec87644378076405c102441f8b8e10321eac25319e10e4e1ea8cad241e02846d98c9107760e4c290838b0efe1b9c3289255190e095c62143d5a41e02846d98c9107760e4c290838b0f021fb41ea881719350f5690780a1232a324429083930776465464884db09b20dfc8338c8307aa114465685e121c50f568ca8c911afe) (ReplayFast.packedGroup 6 0xa5224dc6b90d621a6420c80f501fa466c20683fb09354d462e19350a7c314cc92253c982ba444c1b250e180b64f227e0cac1069e28727b5cfc11f8d3d6e292803d088e43843024ab99eb62ae47b54ed79dae3d5a9efc0f908314f7615c82c315b93b5e76b82411e1510662eb8418a5a3076c36144198832101c96846f38da21bcc96a53c581a203fa20cc9fd277e4ed430a89fd277e106419293510b8637bc9dcc54f0461172e2e59192a1af0ae41618ae6a1334a24361892e9bdf37bc84c5095869e221a531ca63069e281220cc9fd08324efc9da4dc593860af44d84c8194a20af453846c3a1ae464a20cc9fd277e168418d84190d8a1b0c35e81b723f64eac206919b1902170c2df81d503d637142fb909506f222544018f649b8b16949e28dc525124ee28c4c54f23114f6e6fc8f4f049a3c2297fc1dd023e4bfa9ecc54d07fe17129ebc1e325fd172e88b85caa7ab435c89053d39e9e41467a283c11bf138fe03d815c9b8b38fc8284dc19b820eec6e24fd387820ef47e950d7a22e2932769d0d7185138fe89e93b714211bd614c86f49bdf3b4c6f78e3ea073296415e8a9c9e0714947814ea384a240e274ece971d46110474e53d184aa37a283ec105088641f29e7c2fb27760bca184c2fb06120be29e6c44120d94f262a782329f3309046494f61806641b276fc45309f938b676f85270a523d8237ac24d0de938a6714844708863e62714cf89088a3e0a704c5df0bc238226e8ce291b9a37442208dd69c5338a422384431c7138a671684451c51426684c8e052792376a84cd3cd21323b229e6c259047e3c4a9e5ce0504ae376a7adcf6b088a111c7ad53c984b209046f453c78bbe180a20cc59f13fa10649dfc54525cf14ac2bd44198b061ae435893bf01e603ec206905507fe168405e80b9017e43d420c92e713fa126c34b85c3100616fc9da8c9b0636118417c81ff26e22f2403485f702764f1476982c30572274c9658ae6a78b4ea444393c3057a280c1a78a52a78729f41a78a12a7532aa415e8a5c9007200c16182b911a1200e45382bd111510662df86b90d623d9497385a10d8a1b0c2d286bd0d2e126c9da83250636118424489ab27520be49db81ff12022cc457b9095149a106440153c182720be29dfc6151d1d3d967b28e051bfe0eec6fe4f659eca0efc1e08f58a77b295415e8a88a77328441a78a7aa7534a2459d537183fe4dc29c9c03d088e41b22fac5f527254e6e3808200a6af3d147a383bd1bf149061a788f089371b1436186bd091e131c24d92412625368e3688da2a63f0c7c513449b8382123c263849b09094bb60f481e113d12bc676084411d65278e578831f13c54b9e30a869893fb27f42e185b925a318549a851938da60db27a4c3290c2a0bea748c07302b93a3e35c86b125a127f62cf89fc9cb31ae435892ec95733a3c74849fd8d621b1435c85a5263e07ac05f939b065218549dc82fb09761a642ac811b026a1d6c0c79351275e1304640813b23f601ac72c8f4906c227f487d9193275127f69ab89fd063e2ae27a4cf4903d243ec97f91930fba27ac4fa879525cd3d269ab934902b61c6c3cb87f1078e3d2436985c89e930e0c5ac4e599e923962885d10b0b993d267a481e90daa139c88a93a98fba1c643ca8b0913d64b9c4fa4f4993fa1b4c2e788030e321e5458489e925ce27ca584c1e102ad27f6584831f13f939667a28f4907d6396298fc5830d721ac42d083290c2a4ee434c82fb05e615149a884e908c24c7c1fd83ff091e4c4c263539b852a4eac9d4939b00464d829ddc10d02714ee635886bd065238f2736c3bd1cd94ede3689114a367075c8d945cb8da6172a9dac6b10d7a38f630a865a96470c8c9958e3c949b1b4c2e749ab83d207840ed89aa946729341a8835514652936591834f149947f614291fc8e4f19840b28726a7670a1417090be8e4f1c9c34253b187de1e943ed53af8b160fec1f0522d8d8a1b0c2c68291245a02940e953a3858e4e8a893c50305cd417e0ee905f22f5199e36783510cce449c91b53ad903a1a129d5c1fd0529086602a8218a7530c8c9c8539b8d8a1ae436186b106464dcc9cd8d05214a4b8a9d3c351110d3fd67fa917aa6db12f434c51b7821604e22fbc6b90d62183c34c86bd236e0b849b685f6a25b12d489653a58082030a4aac35106aa25529d0c2c727414e8e15d8aeaa7430aec56e539f932e0af44b8539d8b06168a154c27905514e6e2c193998b42146a9cbc7ef0cfd4dc69b88028a72b09bc982c04126094e4e08c843a9c37386c1de8f88a7231ae435e934385b24d0c1a4538f82360bea963c055258d4e360208088a7170aec45d43ab875601a29c4c979057a26829c0c2c727012b8e9c4898e933b2b8c4ce897295c70aec1638ae2933b0af44ce5389857a25ba9c3d387058e0af449c538792960aec4e9538580260084061538395a20aec4c64b79801a2de29c0c2bb15a54dfe095819aa6271ae435e9312a6fb0d540af537b81960aa29bcc3bb04fd4dde16c8b66a39f05c48e7834895730af455c53758a62168a9b9c60f05ba0bca9b8c6c50d860444964536f8da60da2916c0a926c10f1691683c4a6db1a5c263845905f10c0e09e8302945f0d44517536b857a2b6a9b4c0cf00d110ce21985f6a6cf014c9b2c031207540e6018903904014d8e6519210a6c3)))) (q (q (q (ReplayFast.packedGroup 6 0x35846a785270bc2041c10782d4859b315c01b835b06ae2fe480a8d49012e02dc06f80e5230a2e3a13ec35b06ae2fe480a8d49012e30740c182bb016d084e1ab835924d60bac1748d4f1ac2311460e412199aa315c699835706b609f465990150b120a4c6a4829117c20dd404b82130242325a109c037010208ec1ab81bd06b6307485a8183040228641a886f714460b1c2cf8a2082432f8401b8cd5010208ec1748cff059a0804090872f000e1cec10942cd97c200dc66a808104760804397873b0eb20b3416b82ef0bc23582166c081047600dc10082cd27e62e3c37b80df23091bde39b8703069e02da16bcbe119aa02041ab81cf037a0d6c52982d7000e32446ad826b171e03fc072896c84fb33540408c5704760d5c1ac835b04f20a54057807d0cca33fc1968aaf05fe34541778d610a4e1784101872f0e8a1d6437b827c995314ac9fa4c718a4e49d41024bf981020a646594bb183c207944a44bab8b624c3a1eac31d041a3c220dfc1bf18e1074626d84dd28a906fe0df81d121ba35620e8cbb10bb22ec42e381d1175635dc294800b07aa2e646548bdc976307445d58d77176214a401f84d709ba104c06f8cf104a240ea0e8c569037f06fc5d581d11ab22fe4293924f1b612fe65fc8c3b241e34346178d3c83a32fe41f58d431b1506fe03581d109ae06fc26e80ff081d2ec626d84dd00a2014c5d84d7789b613741e083bd001651546bb4d9b8a4e4aa49e34d0d820a040c68643d587aa002a686cd0d2042366a691c6cd1a45413608284450bbe10a2140c53324d1085e82684f309e2085c140504d840a14fc39784f70e8a0a023e6c52304b22f748c88bce8a7f14fc10247c5a0aa03746f34617a1f24134a08449382e607b425a819e88ef1a7434d841b08ee124c3e687c48c13185c304851aa8b30d6c2e086c6a8af07ac05f81a0a8ab15241d8417782f605da8b9d17306d51d2e05a874aa8a719c428d83dd095951460be944f8cf20d22a26c54924f947468e8869ea8870df4298944282ef05dc014544ba2ea0da2a24d1ad06d10086010851aa88f072424251578cda12ba393c17d22ad19d61a987268ce319c433a851aa88b161c05583e6a037003c80d54438b0e146aa20c44f226150fe26a84d1013215fc1ed543d8bbe50dc3d9880d21c550ee00c8138a873305c09c42d38bc20b4a3c7c10305fe1e3aa1bc4d109a6177c2115435a0ca3162932c4d509a64992a19c257206d43a6874943189a2134c0828424a85f014c1d042d58bc60b523fac5290fe950b6016807ea36b13948da84788253032c094539f86b218bc36351558b2e4552967c2c10da64e7a611c0ad184544e620480d12022379e0338de69fc315d42b7851a9e7b18b432d4f399fc208da77bcf391e7a0efc6f84de19bc24b3c77b4de78aaa0ed26f0cde71bbe0eec6f048078cbe0f2c0b38807227248c23b5c16522f61dac918524b8a4e492a8f5c16523d645eaa15c0d9046917b62f885ed0d8d50a62208efca84f14cc80054259852402c06a82b4a847115489854218a9608d22f2c5e70bca1b1aa0fc265011d5076095813121a144060659100a10f1b4c843541b8c5618a428d541983ca0c7c8de9070a82f16b484753998b324e62a0ac32904ed436636e90d90c52181c32d522183ca4882385c1e501921b4c2d5870aa827079403a82c1244348840765411858e464a8f8c1df23e1444e8899192a81f15e413b43df87be100a010c02107cd4e7e2d680c72341256e4ad8a5f0576259a9a8d3a1273d3c4e9a88f1304ae092c764535d87624d747c9c5510d8d2b8e9c08ae29c37386c7c9495b858e0af44ad540d98ee0adc2e1935ca81748e401490d100b60ada78ec23b049e3c72a04c0130036022aa03c4ff200550160f2836a8e9f16b42e7874f054d04a62d8919902520a9aa01d22101d53bd677a83bb1dfd4ce62879338a803142c9a34e939eba3dbc2238e92a7ff0bec17885eb05cd4d467a793511da94ff67ae83c11c0517f62fe8cf2a7f73d747b484431d254fe60dd81c3017e45949bf813124450f862c783e0a10f07a484353f78aea15bc82b41298f5e1d52091c1290002048a9fac5490af54fce0f9823f00a24fc66428200a7df0f2c2d586cb0cbe172440487990f5e12540d783f4a7db280c15e8a12a7d7110c73753e986a2281a9f3cc0122ca13329f2c5330b454f8e53a834f14114ea6190831d13b5293e1a88a4ea1c30ab487050d7a1ae4ea29dacf6d1ec60eec7ae5321967a0d5451c51898b1a462298ec63326394afe3199320a2b316c48ac519f8ce6467a94dc639257d41562aa929a9b6f162c82a4c6789aa36da4fec52b18cd10664fe93bd08324ed26d1cda309c93c4e789823d1db94ad62a792b4a7bf0ffc66f53bd8baa4efa9d9c69705f54d461208f08a1df078c877519b8022006404644198b3e10623a1c5450a5e15ea131c2630e861dca84cc9231256106c48e4e59a7664212569c013003602322fbc05d19bd106630a841889374ef416182b915a5106635c86b10d3213a44fe84190d721ac434c935124024f7c2c185a10936396423082f903fe42644018295052217dc5e48c1aa1331ae435886990936118417c81ff083239644d585a126a227f490093df0b060c6c2d2840d21320a545e485f70521126e4fe84190d724d4490093df0b06126c0f591cf0522) (ReplayFast.packedGroup 6 0x1b4c15e85d0a96316ac2d694af921e520c466467f8d9e19faa56c5ad122141ae1e5906aa95723bc393891ea953076c0b38188a94f197c3678682838f071c36354a58636528295ec5292579528e95e8441249152863178312a31b05c41a2442b89a61344215439d83e600dc04b918c8737177c29381f300761ff4082872f0e721ecc213842907360e7439583d90dc5527ea41840911760af4482549d883244723dfc89b0732225a188c2d906260c4435b87be9b2f1b4c42288350b5607846cb42198a860862a4dc21b04d93c4e72a8f12a2af0df41bf9156a93312cca465497891e2f9c242549584f20a52a49c37d06fe23ac39388fca9230dec1bf813d027e238c5dc8920a91f20fc5dc88489f9f0dec7e7548d86fa0dfc61b4c818cc23202a45c13508e1522616c82f2a90f12d4a3a54858e0e1f7c87c54838b860dec1be80dd080552067c28f9708823e72a3fd47f05820ae441e547f90720aec445547d9fb2110c761547b9f360f0470b547986f60df42db84029f7f0de41bf838328ee4bcc486890b08363efa979c38306f20df41cc92f3123d51de1bc837b1f6d3f561be837f11ee23f41e58fd50836122c47d547582e6477aa39c38306f20dec7e18e2b28e30efc7db546f86f20dec7d18fa9077a3882a36c2e705e551ae35c8402a8cf0dec1bf813d027e519a6e3c0dd1b8d51a616c827ca8cf23745dc8914a8bb18bc18990db26654fae0b6812b033d46c68988fbe8be317c421a4bffa2ce2ffc0ce47c58f8a0ad23b4c7692525337e19292fc87870f0c02e808f01a2337c7fb83250786023c068940d00ba337c7fb814b1bce440c04680431fee0a248d885310611337e8ee8cdf056d4ac6363849f22d149f634a868f0d8d498e29893d09feb0d4c7fa5207864a09f28c3d2ef14890f0e1e1808ea2e30fe461451698bda10ea895c2bb14a943de15d8a5ca18b0b6418c476d8eda172278ec2d906bd3b360ee90c48f2b461c8ac43c3878632a43ca442d885a1322640c1dd21811e563ca8ecd078641540358dc51e3a349c94d8c8128ce122c86b4f1d8f2a0f0c6e2905500d6101c86b8f1d253651a278ec4071cae0174767c3b709fe14242d186138dae196c309848e9d9b1e54726831b01f2480476786571d993b3e1ab835e9d9b48040fe8e57078603d407e805d27be44ac03586c70b220a441a1945d1b8a074c09d92cb21ae101c87b85a29caf1544316927c9c9b03e414a4795a0aa1e547268ece9cab3c7495892629c9b01741fc83b50a1248041f24795a0aa39343ca8ecc9c9b0174903479581f21e526c3cecd1d9e1e561f58795047639523cace5704a639321e1c40921ee491420580f901ea03f41e1479387d6361a1e1cd270912017404680432402349c8dc9055225601ac1cb859f22d21e4c52a8a5d14c229641e19171262d1e4e3ca8a8715222a6c8ac879307851e5636a81e91a72139c5408a8d0fba1e541e1516998523b3c76682b922d2120c23d83eb0706199456a89c915a2074c367832118024fac87551698572272c56f8adb064245a4931813d064a2aca1e1c383078551a66409467827a0c7c96545f78b6e17daa32c8a5057a2222a31c5830b0a1b1a69cc0cb0b6234e2a30d2ef129d517e41b82bb11115176337837b232e1b1c2a89398a54f13fc95352ad85864ab2a2dc2c113414fd61428294a7a3421428d858905694b0e96189c2964b29145ac92ef16b9293e2c18589223928d65278a3506aa2c92527c34f149d4b268ee934f25914c3e3d39158a067189c09f9033229d4b2680582b2a5870b044a552ad926e0b1c4e146118c0e184428d52a9932e0b0454e529da3ba402a795c6b905653bee15c82c112e13b3677d8ecd048e3bc277dc25304763c92767cecf04a608ec7954ecf9df6091c76750598a22416272ac2471ca949d616182b9058225da939c0d3019a0f928d8c37b03f615548d88ff6a4c73c7476582471dd13c761298f1ca41f17a4a2151bd8176406a8d8d31d0a35448e1278c158a5230521dcd0551fee440c81283b8a2131a5c9ba50b581a20ada82cc2892059108602983770dca1b8c2109258a077163c24e83e6a0630fe46f34f03814e0ff41f143e1893a0f8274ecbb307f24004006800f193a0ed272cd11f01d136c61a791229b170c7c15e86c29aef0c7c8d24d6184b24b0a6adc2c3058e25a26acc19f24e6066a5bec52b16f918c626d86309aab17bc1734d4f8a06168a6a4c5a11cb134f61a992369a670d4491b4c4b8bbe041493140ef820a30bc27a8c4a81d303a40d480ee9a2b04f437f4b7581022dd41228c468f7f07041a4444b89ce112c3df87da9a1b0f2c6864b7b83ca0b1c064910916f5343627391b1092933fe365923699e303448ca82b503a617049564cd5a21643e2659d0592061325e11e823f1bf1315e9e88f08983b38a474e4bf982b62f860f091bc85ab041c16a4bbf8a46080a5c7c58707cd0f5615c83d48e0715cc2bb851a85a30b445df47018d6e121237bc5290a463e1a22cc5211e050bae01b90270e0202da16dc5150a0e168a16bc5130a0a168a166c35902864b2413ec62f0629084e16d8310841f469c0cd41219a6633541ab835b02422fe42c4829305222f8494e8c57006e2fe4040823b04021cbc39b87390e221c0c1098cff04fa0b340c08d550eb20d6c1ab90151a920dd480d82ef08b2)) (q (ReplayFast.packedGroup 6 0x3d942ac86530c9a52cc40487ff1016412c830877909ca44041539121109a2114062835109d2100c42887d18d721a623e0c3c11e7d1eae2bc9300857f1d1c105815102aa0dec1bf83f517720864475884311f6031c26982bf120a1d3c37f81b50fca1d549c5910111ee10142cf8901262e241a3a7c16b02ca23f443d9475290e123a15fc0c7057e16b41538755209606d487c816b02ca240447e948710f51d1e18d801d002a022413644758e0a03b21fac219063e078446b94d9107e22bc88a877b0553078438287070fbe487c471848b11be134c09f86ef02d60594470948710ed08661be837f0e4e0c7c15488e1043220fc15188af07ea238c36a94d9247d11267fe877a87eb0c7c154848b11be0864a6c883f06fe0df439388e1054622bc15d801d002a022424688dd08363802151c01d002a0dec1be948311b60a8c24594d911be2364044839929890a8ea41840e84330dfc1be8727063e0aa447084d106420a8c0f0835706560c6c013801d0892236c10c80d1220e23941fa88e309ae122c0f7814d11be23640e9813f223205848eb43f5863e0aa41bf837d0e4e238422488db06360c8419582a30432441c47285ab03c213943ec87a707960fd210cc88f003a143411b88af043223942bc826e8433112446d81e10432238c24588df11b204fc1cc91190f561f1c86a847484330af427287d920c21e9c8808de522b2466410c874721011126a41840929aa101c45788e50b4a238c15e86f285531f0431782a306420dfc1be872706360deca34909f027607040dc81c9113e0aa422494bf2722100c4229129121a243c3f4887c88930c6c224946903920dec1be87d11089112618d862f05b2528410d820b213e101c48988bf0d9e101c2058911057a1d3a154c31b06420a8c3e0889f0c5e427c1bf837d0e4e0aa42248883109511263e0831b0c5e427c19082a3113e0aa42468847063e220c18d82d92942086c1bd837f291e20f4421841b07323e9c1ae84489107102c16b42a985b2528410d862f213e0dec1bf8bb903c20df4393832b297e0aa4464892929561eb4a4942a985b2528410d820b28d20704441883d109a16c487d87d920c20aa41a248838c5e427ca5f94690372070409d837f06fa1c9c1bd8bb9123e078488789330cbe44a4441816706aa1bbc9d6512986fe0df439380bf28ae480c262510f8c5e427ca5f84e105b251a409d81e10fba1c64a6682f30c9a046c99e8276913f0c6c16c946903820cac41594a48f830c6c3e0946905b2070441547c186420cac18d94a505b2037c00e801505e619343a9c08904ed112616c94a1041651a40e0834504f20a843a894cd05e61f0408d844885470c840f0831f06360a8ca4187530192236c44b821b06211d4e3a9831f03c20c84151948311b60dfc1be872711c20dec46c889f11c6122c46f839907964b1286ac48d0836237244fc753063e078419082a3107e441ca4193408ea70c7c0f083210546520c0d7837f06fa1c9c18d862f05b2427ca50821b212e22ac44f88390d9e197c3a9840b1a1a228a3a9c37b06fe2ee416c94a104360df4393889f0c5e427c4559483002a1d4c68888950f7e0f2c7e54753914e15649f742a3863644543178753213e0a8a3a9c0c506f60df406380c90fa222fa151d1150c5e0dec1bf8bb9035e03141be8727063651ac15186dd28f21d4c86a84df221e032c44b857922fa196a887c6dd1192222c462857921f6196c3ec861b0f96443c46150d5a1aa102c46650d5818a51e4065840b121d1d4e41e80cb10890a8e88a80c506360dec1be91290ea620f442794e505461f469c884028ea744541bf837d0e4e0deca7d94ad054622fc46688c9118a123445d88c30732106c2748fcc854706bc1bf837d0e4e032c487890d29862444a3482d9091a0af40e094a11212082c20d90d50fa21d4c1518279068951ae46a8851019653ec4895129a22a0c6ca35912911a2032c48894fba7225352a35c62f018a0dec1be883d01962114a359342a25306bc1bf837d0e4e53ec46490fb0fb21f2c89490fb0fbe1fc490683cb06ba22fc52685a529a953ee15e94f98b5a4eda88ac8af018e032c41f88db0812535420388e50b4a1064a5f88e3057a4452a7bc62f062d53d61058310a9570df41bf94aaa94b433c44982d9294953c61bd837f29e253ce2208fcca9e30dec7e854ef9f2a398aa76c37906fe3da67b78f6908823d72a75c37b06fe23bc5dc88d6a9c31adc34c50ab9a6642ac87d54ada9c252b445f484785ae102c42354e99eca2252a73c41b25f553962d585ad108a520c41e54e38b5616b4a619483118953862d585b111a1537e7158e31077638eaa6ec4e928e5536e20c90b4a9b3236403b883ea35f078c8d754d7877e11e2a6ac37b06fa52e2a46c4b72919522e261837906fe187ca4554d383d602fc9e254d18b5a16ac42c948310c1533e09f8c42a99b0b6417847ad8b621eb2a65d4830812200a8d0c2c5234151d625c9474923f134c268891ea9934e7420154c790c204fc4854fcb86f20dec1be8fcaa98b0f2c71754af8192031ca5754c386f60dfc46d8bb91215523e1bd837f291d23161bd837f115e2ee446254c186f60dfc44d8bb9111d4e5e27393970fb552fe36a86cf126552f646682bd125d49069208882a977103420b94b981a6100aa5bc6cf244152d61cc9158a967) (ReplayFast.packedGroup 6 0xaf443584090af221841378feb177221943d6840b10d108665dc886482af210c0f286d509ce0a8c3ef88f70e0e520c3bd88ba81db217c011c02301da0c8444a40ed8046055c154848d0a0a1434076857b09d20c84a39889881db1074154402381da0aa40ab831b0046503c48284071222122c4918399091a247413b864d02a1008e07681e1063e0aa4203848b02ae086418d802311d6236447d88f70e9e04fc2d5949b11760af40658c8d0eaa0a9c105826c804703b40ab82a9091a086418d8517004e008c068949b05ce0bf2011c0ed02ae0aa424684070636009c1bc801506fa0dfc0118909117e0af413b864d09d22ae466280bf0271008e154831f02ae123418d82770c9a008c46288c30732054627494f128ed008e0ab831b04da082c07682a9080e171ca5680230432144c14881e10472122c15e82d702a220f217ec027002a09dc9af864d25450b5e15e8379019644043aa90610f5e32343b787ff07ee446489094b3077e0eec47783311be10aa610c831b0a2e009c15482e7063e1502154c2a90b8e03b410c831b0a0a14341bd837f05fa2ee4317848f0c36078419082d7114615eca60889511260afc32d84e511561ac43ec83510cc253543b387a72166425c40185d322310b5e18d815704ee03b4154831b0432055c0f082d706f60dfc5dc848f0ab209b410d83c706ba0af445d861b05f61184a3743c7a216139216bc90105ae1564a5885c704da082c10d88cd297a52cc3ff880b20c21de41539121018a4d7c92042d78b8e0de41bd9323297a3d92154c31b06f60dfc1548bb90c5e123c30d82d7064224bc16a88a285af078c1bd837f05522ee417e815701da086418d83210daa0b5c45394c1112a224c204813f0f7e425c3d684e111161f743ec80d10b721f1c3b387a724324d7c35186a710e20fdc1a785d285af0dec1bf8bb9091e186c31782d505ae18bc30d82d511e61b54a46948b1256221439190ba85ab1b742bc865a8553055c18d831f0552503c472415781da0c6c18f82190a2e009c00e8015011a055c13782d5078e11d497282e70a830b24179447583c20074286837b06fe08dc5dc862f0c2652fc164865b0d621b74a6a89051246244446887ad125d0f1e16a8157002a007404680ed063e0f1c972840b11c90f1e24680ed080e122c16a81e100d60f1c20e89231222247446894ad2675107620580ec878f102c48242d582ae0c6c00a801d011a0864076831f078e11d424684070916145c013836f06f20dec1be837f25ca0b9c46c882f11be236c46e839907063ed47d98fb91ee210741e6855b0abe150416a44758dbe171c00a801d011a09bc289850d046e18bc15f93750cb50f1e2e38157002a0074046831b03c20c7c10c837b06fe0f1c47888e329622ee431792e50c2652f4499835127a90f1e10c80ed06360c7c16486d30b8e07841bd837f078e2ee431792e50c26196c35894d5295a139c3ef87f108ea0d742e74475a1660af445b921311a90f1e10c831f05920c6c28b802728d90b261bd837f0bf2185430d848f08e62ee4a7588e311d20d4483a4157802a007404680ed06360c840f0831f00d6086428b802706f60dfc2ac857904d2193416486d3078e11d417982fb05ce046c5dc94f70276055c38d87190f2e1fc43ee862309ce52c42e8462383c2139c49094bd2906444448744758da6078446c890129ee139c09d87dd0e32188a1e3c31b043203b418f8015003a023413481e1064215642bc864d0592009c24683c711b253dc0e092eb027213a4a2b43c7891a122c369831f00d611d448a94e307061db41e34475891a03b4203831b00d604fc23a890907060f1c3cd871f0c474e3c58444758da601ac2d592e8859301ac06f836f06f20dec1be837f120a23944198bb929ee248c09d8475125e101c2468911123a0e641c1879524a63d647768fb31f76188c31282c9079a149c3ab447580d6008c28986d508ea0a44a41923d122111d62828513232a23443d6891129aa0fd620c85a2857f1b5c71e42a9863e0c8444742a38192428c90e4155992e315a076c0ed02aa0c8441c8077112905560aa80ed003a0054044850506f214341bd82a30af6200c19094e8854703b40aa90cf003a0054044831b06f60dfc18f832128fe223c44a8dff177253dc3df81c928f10556076801d002a02241bd9483063e0c8484b94c1107222541cc80771bfe0d7470f40ed803a00540448219063603b418f8155293653620aac01d002a0224289837b06fe0554a4782a9177218b424281c1054623848ab8b7d04ed0aa6a4188df121618bc8b78923058e1c2c2ac932282ab0554a4182a91082235c476862f22de0e645bd88f2855305540f09483003a0054044837906f60df415f88db107e03241cc82a91c4a38bc1f580e6857f007400a8089293505560f0948306f60dfc47588d9108623dc5dc862f22de135406488fb0e9e241409f86ef058e11d2076c21906f60dfc1fa8bb902aa0afc4758843117623ec3a781df018e134c09f86ef0e0a4e2c07642bf82aa007400a80890f560c6c3268239057e20f61bc837f1c0237f47038ddb1c5a1fa62ef94a28f57007400a808906360de41bd82bf1ec91d1e3bd9161211d0afe13b85791fc505560aa883d00ee22ea0aac747003a005404482bf0f563f8c03b87ab109e082c0aa85ad043221041bc837b06fa))) (q (q (ReplayFast.packedGroup 6 0x8d4151883f0046188ca3f88452092404426a8285018a070c4208835027a07840ae92cb0e2a213437784e902d61892151c01d0a1a08d401190cb057222bc20588cd0daa4a3c15142a780464692045c2fd02ae0e94036801d083a143411a8379002a0dec153842101160f3a210c01d0a1a08d420490cb0816108403888e28843157c10684208abf01c4466442180e22334011837b06fe243c88087510e321d8c90d89210c5a1214434813b03c20572153c02311b2210c20490cb11ee22ec06585b1041a0a9c3a890610ec61dbc90d87e311f6122c48042fd8a0a14342bd8905003a0de400a837b05f9055e06f83a500da007420e8379002a0dec045815711b20b041e7c3cd0cb23d921e6c0231bf1055e00a801d01be022c1d2806d083a008c1e682c11bf20b043288015003a037c0458023004e0de41bf815703ca2404245848d10be23ec47c8af502ba189c6e8871502721f0ca4394e711f90f3600a801d01be022c1d2837906f60f3432c82c11ec90f360368015003a037c045850d004614141bc837b1c22384c1dd87331c310e96036841d114e223c1d28839112a008c42a813d03be1bcc451848b080a226c3df9032874b102c42a813d00464b2c451407180464a22036c41d00460de41bd855b00da157c03883a51efe17641e343a5803a143411a90cb074a1d54035821906f610240118379077a0efc3df8f87091619343a98e1a874b008c1bc837b1e360ef478c4071803a143411a90cb112a23641ea88ba80db156c00e841d0a1a08d41bd86510cb21c6c482889510be2364865807100da22ec10683a51e52097c78743a5920a432c45d840911ee107446c820d10620de41e683cf1e4a147c1d243cf883a2364106837f0a4a0e943858f2e874b0834011853b0ac6097c3f991010dca1d4493b83a4879b0dbc1bc837d06fe3cb47988f331e4e0f341e7853b0a42158c3f984210e591c6e32c8651003a1074286823500460de41bd837f0e361024865840b0e3e1d5442a88971146223c4458bab1136122444c83830e9e4c441df8f6a8eab01ec42c820d10b51d4e01188550f7e228c447848911321114988474f80d619641bd801d083a143411a83790e3e07d4328836f06fe3f2c7da8fb91f76177c126853d0a3e225c3f385648e3f4c2464583bf1e411c6e435807b114d1076192841c8ab7156c42a871b10bd188ea41840928fd156e2ad884300ea22522adc07b00ee20e220ec55b083a157e453886b0046007428283790a1a00541bd8905011a15ec03d85411c2110762ad837b06fe2ee420e862329ee433ca41855e8e3701e441a4623839251e41bd837f1772157e856802306f61c6c2af8855107222543df86228abf008c1bd82c1109220d4422855f10851c6e856802306f20dec9ab8df91086225403a885e883b0dec1bf8bb90816123c36e862f0c3610722afc07b0abd1c2e2ef93cc8c4b477c425462380ee384a2adc37b06fe2ee42ad886b0c4a1a74311870b1221188e311892f0c5e008c06994d526be1ae44428887069e4d0c479470b8ab621ac482837b06fe2ee449186250d3a188c49786d503c21eb4a4d88d08c470dec1bf8bb91246008c0138379002a12342038905123a244410c83992132188c7bf469d924604fc0f0802306f60df41bf806b02ba241438a87c30de624bc246840712220e6490c8f8d0d3a42648af8727290e526451a46f380464b2a312c55b003a005442780890ab621ac1bd837f1772248c09f80230c4a24bc36a916b12091896435837b06fe2ee4011802706f200542468905123a086403b90991c22188ea43844302724c9a2afc3991c25156e00e8015281e02241bd837f177218bc16a861b0816123a2a0ce13077638621e3c02306f60f161de83c11f210866011837906f60dfc7c68f83077a3852076c62729cd008e10c80ed004600741bc801506f60f1c1e285791eca0224205840901f221a443086d509c20aa43ec885920c252546f243c58432008c43594d1078a1bcc43443c5803a00541e2808901f208641bc837d08eb13a466243c5878a19342ac802310d6534436982190ba2202423a904b09c221a223ac2190046123427494ed10c50f1e10c80ed003a14141bc850d002a0dec04683c70af63d921e3c02310aa0c7442d862f06f60dfc5dc83c7091e186c18d86dd083b176432d43c78a26143401185050a2e0dec1bf8855063a216c5dc886501da005400e808d06f21234431841d08ea10144308399078d11d620e802310aa03b400a801d011a1414286857b10d615842748e3a883b008c289850d0a0a145c1bd837f10aa0c7442d8bb910ca03b41308079106a101c4308399081615ec2748fce878f0e0c71243c5843203b41bc837b1ec90d862ac8f64866316b46598a4c85fb02347b2421984320cc401182c110a9086610c82fc8663086401183310af20c6c00e80150ea50cc641a82c710d50bf601188348547215415c885884330a8c011821908162154161886a84330a8ca65836306c203b401185170a0a144c286837b06fe2154430886904ba096c18e83c510b60e6410c42a386ba03b401185170a0a144c1bc850d06f60a8ca41886105fa122c246886510c60e641c18f9e85fb008c1b182a305520b5ea41840c8553441c205885d0b3e21a4855886c85470d8c1b080ed00460c6c28b85050a2614341bd837f10b2) (ReplayFast.packedGroup 6 0xbcc08d831b06d21ddc392855a8a2f19b434c450d91a6145c439835503b614140ff850d23a61ddc39282f90236157c45982192952231a2afc35503b605942adc185015e4eaa286c1ff03f60c6c42b831f0a19145e28281ff065e234c22488b30cc20d4446786d310ae0784a254513907602fc14a450da94222b2282c61505b511260ff81fd2319108605f93aa843305f410c441f83fe07f485f43f791122294448886f069e419a1e7c6d5058248821e6c6890d361a1a1e3c0151a910e961cc87a70f860fdc353921886ff112490f437da53a46521bdc47b18ed0de631e86490d8d0dbe051914686c3175c2ed85e4869b14a42908edc85fb18ac2ab42d78d9e364c1b342739c1238342f18e38843307fc0fe8679069906a69c293aa82a349d44ad40ef895e12a433684cc8117060c0774071953628349778a9e80db4aa416382c312c5009e95692c2804714ac2d1401d803a38741df8fa4803b0ef41dd8e22802b0dec28683790a26141428b802300da007404582c3002a009c246840710be218442a886306520e0c245836f10c9009e0388026802b01c400a802780da022c2e382d7297900560d48219002a521c00e8407091601b404582c300460de41bf80271216225c48683830652106c7c140278352086400a9487003a101c2458273004e19440a8427380da171c60d92f2804f008c1bd802684330074203848d091601b404582c300460dec48a890911320e64194802789d23e3a00ac027091a005409c801d080e122c0d4806d01160b0c011837906f60dfc10c887f10fa21c41cc83291d323e342218f7e843306a40119335023e0074203848b00da171c10c949918363efa10cc01d080e122c036808b0586008c1bd8913124e22ac1cc83291d3106a6036808b058601c4011802706f200541bf8901112a123419488f9035204e443d8c1d266a185448341a9803a01c4480808b091a23e4a4f948709d23f52045c01d00e201b42e38023011606a4480848b091a23ec42f88f9027e07848c987730e32056408d811f10f6306c85c41a98432122c045801d00da008c28b85050a260de4286837b06fa09cca68886110ca0e6417e91930352076c8b6885310b602fc1928e611f160fac7bf42fd84e601b4a6886d30eea1fc42e8856105fa2152139c06d004607848c987730e320864246848b003a1b4c1398bf902ba046c09f9467023e21fc27490b884e7008c10c837906f601ac03d9357091a196419494dd1131086603686d300e2008c1bc837b296221a40f0949123261dcc3ba87190fe205742e8807b077e0f0445183291efd022e00e807100da008c20394b10d860784434401d80e201b42e38023003a00541bd808b058e3f8c161884d1086520c41c848b108a0ca4424808904ee0e6432682191c25022e03686d3004609cca418361108623dc0648dad10be4884a0985590ab60ca4045436184e6520c03686d300e2008c1b0884d121e07941cdcc1328210d86139948300da008c00e8379002a0dec044839b06c2365a1cdc48b00da1b4c01181e528221dcc6098719298e47c443042a780ee4882139c06d0da601c4011827312022134a57922100ee21a2139c06d004600741bc801506fe122c24680890736156c19482730c9a086442f88fb11f2210c0f0813f1c524b64a08421980460de41bd82191c36177c1d28f7f1dca00cc153924a874b008c1bc83bd09d23e12139c55b003a0054044802306f20dec139820b074a0f1c6f08f870f9a3dfa1d2c06d0046217c45d884303c216b4847906328210e6e1bc850d06f60f3432c8329064a326c7b28de9112a236410688ba80e301c426f806d0b8e0e6a038c071079e107ca4183a4883f01b415e85c70a0a22fca6a841d88324e721e7c4df079d0e9626f83a4879f0fcc1d2c41f00d90dbe1cc8f7e85fb08e4194808b06f2008c7a2837f1e9608e43268f511c5a1fa476a42c98a4a0e2a154c6d1235d0a8e1df8f7e82af07ac901406d80da1074011832902ae0a8c48288d904de09dc7f5806b0b3e241c1b786cf08160aa49478900854701b417e841d0652055c1378feb0b3e09dc01182a3078e145c013836f0816441ca5f82e705520bcc164928f0c360e0c48c436f803a005404442fd85fa0dbc497839b882a520c7f1807086df0bf40ab82a300da0ca41e38023003a005427480891c2d0bf620e88e5004601b4194815705460f1c13b886b027a4b2c34e848b125d0a8e011837b06f201b41948f7f02ae3e1c29d82391dc61bdc943415780da0ca401183790af2193448281571f120a8c17e8e9706f20ca4011837f1f060df47c0837b1efe0dbc1cd8ee285fb01b42bc82a3123a055c194802306f211847c242a386f201b4194802306fe055c7c1864d0af210fc60e8e29004e00544358139054624bc24594872131055e036864d0652055c17942a780460de41bd8e1b08820862151c41d11ca008c988415780da15e4482841d11ca008c1658157123a12242468923125e21ac31391d903c61d943e4871d229e0ef4153415780da15e4320864d00460de41bd837f087e38a40ab848b090a24bc435813b27ad055e1bf837d083a009c28b82e70e4e0b2c47280231246426431381411881022e011837906f63d3c7a28f47214e3b52036c01d002a023420e806d074a055c04582a3003a143411a85050af637ba151c01d0a1a)) (q (ReplayFast.packedGroup 6 0x135c26c84c50ca219f47ad8c7a90c74a7c0df4413837e316c29083c120fa31ac22b902118f6219462743d387a606fc93784d709ba2e7c6a68c6507ae002c0e8840f1ad6339406f8053077a3a8a1ebc529014209641e0936501be14a426b84dd173209645ee87310dce0f5c209427f8e621b9c13f485fa06a4f1a427c1671d99178626d84d919f6217c2f085df109d206e5c581bf09ae136c247845f10c508fe018823f1035219629290de90c734c40df86b30d7e11342308d251832117432d85df1a3207449c983bd1a3d21868a281be90bf33648368cfa8d57091c1e086ab1029217622f84c490b72edc6b283bd1b0500ce42d803d00662dca42dcc21005e2e4a42cc54b0af50fa683783e890af00dc92548558bbe17846359021189d213e4278cca90a728bc51e485180763e62075c7df0e0e03aa427cd7319d502860288053014121362ef85e11aa64084681484b8c5618a43a9484986ae135c36d866f0a99211e1c7838d001a40aa39ec62723b2210c23c85e30e7a32f228ccc870a3121161aa8351134d210e31392fa90831864305851a907f09bc047483d82a6312a41dccdb05cd20e62fc82f6906f1b2c8f64835827a156a419c65104dd03ae0f380ea90630f2409e8c668f531ea4835406580ca32b2417c0b520a505f60be8679265920660be8679244a10e41a4480381b600a23ffc0c1017605123fac52704ae407487147eb820a10a23f4d0610fcf16c49bd47e38d9647ba3eac6bd0d62196a2b6c1f327e115ae2a582690af513c62b684f10ad515362a68f928e7f150c02a8299074e1cfc65e4015802a4f423e7c01524c5184600a86108f9300548f047bf802a4162381c0150e05182600a86088f5b00549cc47ab802a514a338c0150ce105de00a8176841f005410747a7802a502a3cdc015234d1e5e00a93f88f2b00549fb476d802a43623b2c01528351d7600a941c8eaf00548ad4755802a3f823a9c01522a91d4600a93708e9f0054591416f802a05ba3a4c01526c51d0600a8bc88e670054682472d802a450a38fc01524451c7600a90ec8e370054908470b802a4212379c01523851bbe00a91528d3f005485e469d802a40b234dc0150e811a2600a88188d0f00548394625802a40f2311c01520ad185e00a8ffa828b00540a245cb802a3fca014c0150051146e00a851a8aff04fc965455f83fe07ec19294a08ab707849e4439381020e4c0e94519810231cc1258c50838f07140e345158d9e42aa14fc1e5053d0cbe163832e865b1b3c196431986325192289c23b192d143e01f87f48a1b07949674507864a51a2282cc8316e9116629484588977148ca19449588c649fa210c1e917610fde0f294108427050c10943d5802a0a5c01090d086cf1b3498341a983ae1a7a0b6c16d26fd021e0aa8ec91daa09246ed4003800610840d440038006167c043429f85760db2043c367053e07fc0018021052e05440438837114a07942d6861505e60c6c3614087803607ec00980871bdd0d9e00181ff0c2a0d1e19482f2853f07fc00186150cb20bca0d4c1a9053e0d1c9d580f901110d1e1a3829f000607fc0fe90bf00420a5c1fb93ab03f603e41384347a75608e414f81fb066a03e46f743358a0e143c2bd431985720082180c5ad057a4f5214fc59f00050a0e6428bdc843300c49f9400380060ca42838515198615e42d140038006008428a81fb04320ae414193ab017e21e45be8ed68507086416d81fb050508660018021052e07fc0fd81fd1152224410c86cf068e517c41b8f0b19a63cd47a080c703ca0cb414f83350eee1dbc0da87eb02760c04310831911190d1e9d580af0d9e02fc43781db226d0a0ea0485d91bdd086645483511121057e3678d32800700840ff81fd04320d1c1a284bb0cba05840af88a911ce24b415c831d041a000c24a87cf0faa1d8c3bc921b208e249424589308007057c45484bb11ce0cac010820d057207fc0fd81fd07aa000c785415f83fe07f41a2817109760cac01081fb02be0d9c282820d05724eac28683d500073b247828f07210215fc04c82830e921d14740875d0e5e0bbc0018f148a1b008415c8219041a07ec6058f108007000c3fd450586aa21d21b3c35510dd057e0af81ff03fa0d140b883470cba12ec010888d0a0a21d20afc36703fe07f41a281710432227443786cf03b6057a1b3c1ff03fa0d1c32e802105721b3c18e917506cd141615c81db22f112ee0ff81fb03fa0d1c1a286b725bd11263d79158873715840f083210b950cbe0f286d307350cb61a894048113141c0fd850f0af6196413640218042009698d81fb23ba07f48248410804307f4010887303b6009446986cf06aa0a540af80af118e0864044415f83fa0a54057815e811344dc45940258b3e0092010c44911660094210883b03ca008446586d509ce1f6c3f7859f1a66234a010c0150a32141c28a850f0026022425f84c1096a230480188d3118e00841a888b907063e8420283cb1179022645c80df03fe006c0fe801310ae022403b8df51c420cb470540258a3207fc012801b0a0e004c282850d0ab621cc17c813510ae2304801832f11961b6c26084bb0876144c41d91e7208a01dc45c45138ab61084439432f8ab621cc4678505065e215c0f081fd0c2e144a197c1ff065d156e286841f1166141446786d303fe076c0b2834f05f2) (q (ReplayFast.packedGroup 6 0x22864a7807714112246483826c90df224445488a1190221ba485c5850825242607883d90b95028e0518402920f152c3594905855a09b2480c6730cee1c0a464c35707ae10a621488c8825f04bc01448fd8fae210247dd0db0cb618bc11b48f9822610f247bd26b08e123ce3eb867a915f005c45748f18bda426a477c1bd039e03fa476c85b045d23ae26d86b291d3117426548e781f603cc0e948e58c660f5a471c3251082196a468c8d11b820f0473648e18916002c1d948df899a1324226872691bb221c54348db8c5e0c9415f48d98dae1a6a46ac8d5126d235e2dc829700420d6c36e876507ad235618f895c91a70c7c53948d19cce39ac1df8dbe919f206c22390b6919b24f418f897a91971614464c6730a3518c631886350a35231e1e09470918b19dc28d48c38226426a460c9f5063e2c0245fcf85088e3e721dac54d076922f645e8eb51baa0ef475d48bd917a0f041dd8dce917b37341df8eb08c6718dc319851a8b1f163c1eb48bba1de4a4245cc84105ed22de7718ee907763b92459c5890a3522be00f814c915b191432b83d6915704845c683c11a7d1f0677b88ab0f8237ca455c3bb077a37da453c6dd10821b663b2865a803b007436c8f9e914b04ac38f48a3836e459244fc6b7057d2276317865a9137000c44cc1c303761d740cd430f841602042f7830f0fae146a44bc4c9099a19c498541978d6e1ab432d4191832e06440e946878d0e410426248958bca17bc17c4883829a074a36ccfab0782387a2cdc59b0db20d84345888291270d6c156854b111f1d94235488d8d221792445c483076522261918c7c910b21043ea488389b6146a43fc10d005121f60a2848490f7106423544a78ce2129a43bc111029921d635d84ac90e7149c81b487185762622436c96f05722582251c4a3038d21ae33884ac90d319b40bf4865864e472a431ccdb0be9218603a81df064245741fb428f851e05e48c0485f8bb232a242dc06300be074a42ac51f1ffd1dfe164877f0dce422427c906c8f8b4ad43e29054909b06340e9412786b60d64093808090372bc476248118152074a3a4c0c90b564682255c3230e910f8e1f283e30b1e12aa032c6890045002e00580648a9b002c2a6436180160d821bcc00b06f11f5e00594628f0b002c9584781801645a2395c00b24f91bce0058d548ddb002c67846c780165162166c00b0599027e005809e8bdb002c2f645e58016179235fc00b26b91ace0058f388d37002c9cf45478016151a343c00b18d918ee00589fc8c07002c60245ef801617ba2f0c00b23fd044e00581128ad3002c37945638016465a290c00b20fd1376005903e89b7002c85244d98016404a26bc00b0d3511ae005868688af002c31d44298016410a209c00b201d0f66005900887af002c36341d38016074a141c31b19423d9c9e541bf83b60d3ca2490c88143002c2f691e480672a0452a8a75262a2a12005c3d7050606fc00580a109ba136c0198d27077632545f541bf8fae0a0c0df84d709b60f64247843f08c211342098c31187e02842ef8bbd007241b2209c283070200f420993930bbe34942f0912310a9104e14183811a6217848918c7a87b30c6c141803300d606fc26b84db091e196421f8461001630345cc8521007a0e2c3bf86e72112158c40b89e925da1b4c161836d0eee2cc409f92c087af137426b8c8887a7083409442839b6602845f2828318421f5c6b281bf228a11346a983d310221c446228d3687a70a0c0df80a1228a10fc1e987d71aca213430043d389ae137420687d71aca147c2ec800a85074a640df423f83060baa0e8c50b0a0615ea093caf7041a2b42050c56900671f5c0df84d709b649340df929901422e4c0938bb70a4e00cc0df84d709b62dcc24783d3089a2e942ef860110261ce495e824f170502860938033063606fc35986bf006209543eb80a123e610fc22e844d0cb6074442d852724ba21342ef83bd1ae1028626b8d7d0fae00cc0938255037e10fc230845d182a30846b281530066049c12a843f182a06fc2939227047e001c050805324ae002c65b81d108d6309a093cb77006606fc093815324b6316c209800b03a2193462f8c7b077a21549c941279812046c61d8863178500ce093828318b600cc5e18c3b02360f5a141c033024e2f0c5bb881b0cb219440058c3b18f60f0442a84471ec1049e40d8127050600c432c800b173209641cec3c119250a0e019881b037e0a0c32c8c3b181a2f9423591f28507049c01881f3006606fc26c84dd023634bc1eb8be51a9a0dd404b83d908be11346b28d530a4e04141ce800b01420a0a1cec4dd09b234bc6a6837503a2351c029839c87b300cc08d886087af49ec0df4127806606fc1eb811b024e49ec5c941278066049c5b643d7806630ec5b6412787d6350c5cf4033837e135c26c926f00662ddc5c98529007e218c5b983d323e6117c2268bb7174a04141eb87370e6a1c443f6885f024d0f5e01981bf24de2e4c37c8b7687a706fc2238443176e115c5d2403390360f4c32c800b01422e640df926f09ae136c4318033181a180c0f9852317ba0f5c39787370e721ecc2478375037e10fc22f844d1aca354c426810508521cac1ec86ec8c0706fc26b84d918b614841e08865087e117c226881518f631ac3c2878110aa041438987ed0c0640d40934865837e) (ReplayFast.packedGroup 6 0x5ee194817a88cb0d44536443d94da2cf20bdc03306361b7432c86510ab62214477817b220a16e4883913904f228cc3b4801d22621194a13876d05f105ee44291fb036e23bc204855b0c8a194432c86dd0066175c45689f9087e12244838927052a37bc8058ff7045e08c448c80170032142c1af817b11be0cfc21e891111a201ec6f08e3304e6215a4fcc31b091e133446b82951bde27e48058ff7045e44945348484910b194436e919b110a0d6c2dc9107173d221691d92010812156c32286510cb200cc9f08c29110a1224693835f0b3a000c36e85d705fa2322442c13927ce22124efc8d70912249e4938a8691af2aac4e08a9b266a2842442c911099a289c6628a0725a6277a2adc003174a480403581eb0812191436e80330636175c5319203091223cc0b881c70a16197461690cb120e07842ad88d706a22d3c5748b63110a2cf246bcb1116322bbc5618bab1641156e0f0855b11ae29b6367944a920f241c4f44a6383d62bc2513c9c113a227cc15c8e92940f287c15c8a108ed32cf451c8769140d28963678d9320ed281e51c917b1621277e54d82b915b524465688a8705723312093c127150d235e57482b91555233e9b080172689225e47b82f88233046471044a78bda129a429c9ed274e277a40dc85306aa0d3c58a457f810a172c0a28113090900ce194859f006502a60548290868342dc46790c7103500ce001803282b7470426441199f5e3bac3e68fa88143044c3c0403397262e9436e85970bae16743b2803306b64414883913901a2432c46b829301fe082c32e91fb03aa0c6c27187dd0e321d8c0508651112e04641a08a148233056c08d82f905961bcc08c8303090a2bec583807b0afd225e4f288870deb0d3c488415ba622056c03d8afa8143138c3ed87ef0fba1d8c38c90c11762211405085f90dea046c17c82cb0606057c9778a248deb4c440ad807b06aa289a1a0d09514fd02860af92ef140d00ce0198293017a02e42ce90f501e603ec05786dd17262e942cb85d90eca175c0f486510812137c18d80df09c61f6c82d87a507e20d0424486f50ac60f5c32e888714c6336c050847102360ba41a28161030e225c5368a14912f0c6c94488970572288a531c1e909c61f6c82d87dd0e322a5c5318b9902364c4442289c497330be423881190de52a5e0578def045e23b400c81610de60be408d818710a6244403d815a8deb1324230904105f219943798111152d0d0626f848f099a05140f484e30fb61e9405784df01be0fc42b183d711ce221c37a817506824f0237ac4a31bde01c496d93e289473fdc118848509461f822b1c081174e369c67686f5198100ce36e8b93174a17642eb85970b3a1d940f484e30fba1c6447783d70cba102414a900b23f606dc32884df0636158c244803320820cfc5d082f902361d6c662889717324c44a678b06912f0c6c536889704be094477f48978d9a0c6c87592ef05722692019c489087e0a54805859d0bae17641af800f002e509c11783b31bde0bf43a98671112e17740198de111a2215c7e2456387ae197414a81e909be123c4fc856320820cfc17c811b215e12141cb8de71bde29b45308a950daa34e2536c1e90d9a2edc8d79311035a29b46868a66976f4bbc4d149f986be007c80d89f8974b1e5c9af4b938cb22e4a5ccc9f113da27ec4ea8bab13b92e4e5c99201233603d407c84090dba175c61493e1173219442448139174a0d6c89f89f8974b04e490084df099a165c2ce87650dba026c44a8ba50ea52ec63669396974b48ec2ab83c319892e662eb919b01ea1b743288b9906b644fc5cfd0cb0de6364417c4b9981f2175c20492010b2e16743b286dd1a4e48ec2ab88c906bd2e4e32284df01f2480407e86dd0bae2e4c2448af195e22e2c6c890cb06bd2e4e2eb864501f203f436e84df091e480c09a81c5112a23ca5c5d3e7217116d62bc8cc30b692e0e165833896f751ec7c24b7787763e6a5bac0fd01ea074a318c63107ad2dce1a98c8096db159c591d1912579144e0aa8ed51bba0914765415582aa144c128824f1bd52c16666823b18a123ce0b988f295eb126426248a58006229417d488581962212578c68721152ae60958aa1826200a2479c1c5038e05c44794885827e05741d287148273010c8cd81388edb004437945b58eda18ac15f45b38b6616d44424a91841608c426dc08109b529a600c8780914b04c44524a2f800606840d180430f3521d60e2887493fb3bac71082591f5d27e637982f891fb18fc47e49db8682045417349af9ef2383c7708d611ef90b46168866482f719e4256417982f605e433d49a78ad20be24c4c01f185125ee17382f092b70be487282e6926718bc3eb88e2906b12248f1455b906a276c2ad8b0492634a0c103492f8762247431688fc925b270418f8a6e92570c7c53449298a42220a493ca6f14ba2a845d58a9085070a0c90a403d807a390231ac6350aad12b625684af089a426a2adc13f0ab520f6017883c924b4a245434923864a45f4a2e43d387960f4a490c5352001247e19f88ac9117002c44581d2923b065c79e86be82530f2c0944919846235b411749159eae37ec1e08f529227052c31c90c4922321144d7490f82422dfc1e08cf280d301a43cd490d8be60bca484c2df0b95241e4ed89ef13a22eac4fc48a981ee24223aac5ef0ea9)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xaf44fcca51063e26c24f7d0d70daa43ac6e249e98faa170442047cfa33648040478d1100860bc417d860b0f9d27964dc831f14cd277e1a88a7a936b26d41a889c493b71b5487549d992f6221c54d47e7857a2982038d3ed21ae01c436a87e68ac7438491d91410de50ebe1d785628f9f0a5487087cf2476450417347cf852a0b643e7835e93a30cf41af497b94f20d4454f4933953e0d5450648d38136106485a88d3115924be31e86490fae4dd2495c58926e90c66012831880e34f7403849278c2a208a491ca3106a2291a232c53d0482119464980371c852466305875691fb192c47e4911a01a4952483ca13155a2aa45b98a7c91af1c2c15b48d38cde0d7a1faca4f07ea4472436d1f50e59214e9f682b9144121460eb811f0ce91f3e11487ce907b08a428d4823a6ea162414a47e98a22353a3f3d19d176e27123e7c2ab0ead1f2600d808e8f7f094c649463f9df23bbc1f58e528c1318fc3eb86088ed7111441e4015804a00523abc0250f9d199e0f08666841f000c10740658b0a01921e3c41f078d1c7691c87c88d3b14043df428f804a1c7211ec0250d39028611e80a081ab03541474755807e485a2f9c5f313b5136e10584da8e8f154c1eb471b83ae4742198c2bd06611bb61ad86ec8ccf16b46c541a78036069a2f5c2bb0e8d022e01d808a86a70d4c8f545d586a61daa2dad32b0e35119629e8850887b167400187530d3e155a205cefb12c60aec52c4409858221b216ec00f20f5006e205801a859b2a1453a8a8b0cce2a0200dc01b0c5e0b3416e80bd01720c9417542dd80360b7416691fb240d0b762ec801b059a0b7456980f50dba0d6449983250b6a409449142eb862a4cac30b42cd88ca006c1ac859708121b7417580b903fe02f430b859d0c660c5c36c85eb01f603cc3a982cd045a1bba204c6dd03fe17543aa42eb8812167400d81ff0b2e18cc2cf82dd08ca17643cb85f90bd61d4c34f849505b2186c176843d0eae123c9f38295050626ac94d900b02f61554114801d05d624423abc2dd003603d4900835f0b6b08a4808457f868201c2232c32500350b7600d832300360d642ec8cc308ca088c3a982dd06c20bca232c5d925c5112e995875681df43cc13b40339f0a3e3c1de8e168037006c01985791986212c16a85b501de0d6c06890cb06c2087c3e740ef803600cc2bc80ef02f303e413b40ef803600cc2bc827701de006c03580330af2330c42582d50b2e17e420486dd0b66186c305826f01fa03d4247820b1bce02041eb857f0cba007c0bc81d302760a5413c828b05ce0bc408d846508961f9c33f89ff063e2c2a3f3c823103a1c648308b0913a21f9c4f7444b83d21b545d888530706112a232c46503d243ec5d887d916521fa456a48b7863e2bfa429c9f70def0c7c581446595ee0c7c4f442eb9a462c544f68a3d219a2cba077c01b006615e4661884b05aa12542ce8597081208e406f88a70b66186c305826f01fa03d4247820b1bce0204301857f0cba024c00f817903a604ec23f829520160a2c3f082e701de0bc40c0811b08ca22dc37b82eb1cca397c8538e6088cb214c59e8b1125da1192429d3d710a5006e2cf801a822b04540e948858bde0bca2b1c92b1375128e14a856306bd08f6040823d0486311a1d7c321063a2762050cb050101006e2ec86dd0006006c1d780f9017a02e405f910706ae00cc2cb859d05261d9436c828319b617e420480fb01e6175c87a83d70cba128c30d83d70cba028424781451109128e26485f91356277c5d88f851c2e3e6c1e08a8a875f006c0199107094610242eb8283075e0a542ed83570b3a165c001876507ae0cfc32e86d90bf241048fd843d05e2186c22d8885925a26ac24784e3090a2ec43ec8397152a4c3c53043af8006128c01982830bb6175c2ce85970812006c3b286d9208234bc24a843d0c3613241d78f7b10f328241aa8a8a8f2f1b7432d4563867e0bc2251c0330036441c91d86dd06ae000c14a85b30b2e1674453840901fa03d417e854d0686222a106d2ab27b505ee106817a875f13340388f950706397a00dc59700661b742ce801b00061b641499105017a02e405f80df0c3613348b380fb01f203cc36e86d90c36123c0a283af0ac604821d7c8a70b661d9436e83d703a61f842518177075e1e5a37ac6f513c9006e00d8033050623bc2eb843d0b3a165c36e89ab10f207ec3b286d907ae17e430d865d07a62ec44e28a7f142a433454f48798066175c21e801b11de06dc204859d0b2e1b743cb9339125e24742a6850b0c3619ec247847b01de21be92f829490af234c4e2401b8066175c21e801a8f2f0bf478988a710f221ba00dc0330dba165c2ce801b0c36182c8cd813912f5006e36c801b03fe424c17b443d8b3a165c36e80030eca1b6445387970c364d7c5c590931b42016c2ab43d3925a235a019c59f081600ca106c355069e29fa0bdd3e9142904a60ba86ee80670ca432c8032824f0b7c1a2403382f610242eb80f90b3a43d41499105017e02bc019831b1356049c1ab8cdb115a197421e888507a60d545858aab169e2ba45b2820d057204a21e9ca2b1422290450f8a0707a6292a21ed3210879049e18d8a33024e22b432e8857110b007463e8def14da2aaa42bcb3d162228e43679136824f22ac093417b881605ea3b6c15b11be463a2adc1db14d9) (ReplayFast.packedGroup 6 0x445c2e649279c8e0fac75448dd8d6e1af4360863090c7218c93548698462136c337820b010208c411788ed09b6005c00c886890230edc00e476b9c663f4c7dd83bf1f8d1aae5438a751516417c50444af8ce212ba2fac3830815154643c88dc8a8319745d8439389d2287c26643859eba380c1de8f62854749ac33c85f4848702944084051800629ac37085d900a2165c13a859d09161b643b2848d080a175c274824306b21e742f2843c8487006c00189d7075e21041c182fd1c563d7412183b311aa003400c8077124e274210bc51f0ed508361d883b30a122e52030c48b076501462ec8a6b080a014403084e909de53bc61480ab014e51ec151406180a229ac2eb84050bb209d400d84e929de50942048f4c80a317641068a6b0bae101413a859f0dc2006c14981f914d241249e9893709d213bc79b806108160e0c7088f1900a23e0477180730532026410b4061878a10fc24383b11a120ecc28585370aa201845bc88f30546002c1c98da7070a0e1c3558b88878b294c1e28540854704847c38e1111160a8a3c2c47d0f0929ae00186dd0bb216742cb86d90036000c2d988410c360bf4207890d8752123a457c9ed063e2bea06dc029091e052406d40a3921a092204fc8af013d027604e80a294d3006c2e3829314d241242044a699e8a3c247a78ed5069a14f45b6496592ca253c4b48b7312bd298e0568a6887572594a30896881b7036c1d548bf917e3a7a529cf8705463842520c29f223e40a2028ce1100a23c62515c4610999287e230845f05f527e64f2915913f127fe06080bb089527be0f8809f018524de4e88936881310244f745af8bda10d2124c2f30b5e0bea121c2490486096c6f642499bfa092478649efa25625824e8c2bb1361269e09584d69253019c22549278b721c72422c00d076d1bd642286f490af0064302431d863a215a491c13505f51e766f3879c91f330547bb458d83fa1634420485b8036103a289d421010d05568a68820810f021c28981551bb11e7694d83b11a12154418b4605802e05fc42d4591a6661e722c6c58d0b22115a2ffc3d9264914d630284f50bfd04de0f09192825f04dc09744698a6a11a2469c45f0999217e26488f908e11b1e36383b6906b2cbc1aa8a368f9f248c1aa834f163d1f263eb80228f4f39a40c18eb28d8f1f842a6407196de01c232ac853023e289a325cdc505860ae44e9411582220452321c61f05f5182634584db0c49163e36086b50cb5162e832825324f115ee1aa90c289b313641f34563910e270226ec6d70cb513662c5858e86fb07ac87241398d8e0c2c26e40f586b218bc3eb408d8c961822038d3e10f9201c4047808d0ac6126c90084d90c860df472a80f503de371424684e9144e15ec4298139266115ee845835e86fb14ac2bd86530c9a026c1af829505e60cfc2a340f5811e0df41e18ad305fa395407a840d0806161c31286548e1f168436c465580d60bec08d909313de27fc51546439e3a52822b4c2bd14a5158e04780d100e21f241be87cf056d13660388ad3011e1f2468891352476010c2848a4105f5080e01f8a1e80e30c94900808f0f92249c03884190dae080c91d88d28407466c900808f06b61e9c85a911d0086158c17c40718f92249c046919b24022b4c047807103de101c614820301360a541af85890b464d4c456833f0686269a19ec4e906810b3628080228407101c1928297149e03442d1802309fe147428190a9056e46546c386b9091a0a14274848b14c618fc96e909304060b34027872f0e760cf44bd83831f863244791433d9f5e324478f40718f92249c0469201067a026c14a835f0b12168c01180712016308c33c83fb115901c6281832524760c6c8cd9201011e01ac6c389ef02360be4387833f22ca056c038912510690cf63e48325011e293c2d184ff2152477420640fd8d4a45e2046c7c9011e0cf41be808d01ea48045788b8f01fa194c320852b208215ac85a835e81fb1f2404780f5011a2b4c19e837d15e2161c53580fc88cb1b5c36c40fd811e48043e480f5011a2b4c19e837d15e2161c07e919b26ea1f3c04d829505f60bcc85a89d10ad10df62c18a96811b0cf43e4805d1cae217c04682bf0086208c17d433d864a13649008c2907f6023c5c78587067a466c3e4892906fa11943228657115a41043368a6286fb30a41fd8b8f0c861954295856b20820df41af4af7965a279c565866715e524a61748d9114d20a5226cc325198a023c07e920112521ac435c841909b213a457b91dd06be473c46f49298f92331419e808f01ea24a257bc7c918363312578ccc51253100c60d442d87f232748a5433d80ba023402193df011e03f407a919b24021f248b88cc5064a249c7fb90b509d2234c1af829505f2026c19e90e5067e10b44944aef8fae168a54bd3bd08324dd43ea4a858dae1a62472c35911c90c76190831d13b929fe4ff92a494d716843b282be94d34b245034a639046168c89382f8949751446114a478b3218cc523485390a60b0c9f64a4788321caa520c3590a62208c348868b0c6610641eb49bd873229ac18f89bc8e1f0cf438782e6907b0a2441e4a318c5e16d2515c05900b653dc78992a48a031424280857a944f4f7481c403d807200f250fc037007639222fec171015111960408cf3024217f42328c46940f308ca28901493ff)) (q (ReplayFast.packedGroup 6 0x4d1c148801d11a2060c45e82e9025e514451390af09960b4e57f88c7208908560338003174a0ca40db82950b12029437a864b013e435c36a8853064a47ec18d92a70fd218942d1840d193614746f788670516085400e88d126d2060c32288bd27ae0ba409792f928a242bc242421587f20cac3b6831b163e29a43d3863f0e5e046c1748fdf16d21cec3ac90eb262208541698bd51e2d219e0bd88868deb019c0018ba5013e256c192832900060c6c95386250b4610348ee8ff717b2007417c86f5146605ec08d807b13b502960338003064a0ca414a8589036e23bc18d85a1083218543b28c1d115a1cac337866d1846219c0f784071542238405248678832103406984031fee24341d488671bde225c32590d70236226697c93d6829f053c4998251113130c610c8c7c97873ef47eb83bb1f91256e8a0828522fd23f60578c3121ae0f249d884e2913338bc71a83bb1c4d019e32c8067013e105c194815110d313a411e44e1a7464e2210cd10304310c2ea0680d901ba0eca033c41709c207b447e895b06b6000c95387e90822440c8ee80dd05260a1418580150eae21a45ec806718ee0be444c8bc292b70c9462048fd83da0c8c138821d043e30fc00187e90822440c06e82930eae256a270c41706520c94620835b00064a9c3f4841111fa440c142848d09c1310636f86150822219c2748ff70d3219b41124c3f843e0d6c00185a10b321b6c5e48623169e1044259880f0b8618c261dc35114f908f69fe8f6c843308f46f384ff256d040e0818218813f196404f450586ae14140bd4c2d9d7e0fac7254899850e22646164c3181e64812616c131028a063a613d29d2029303635293b698130f541584beb912e44945c44af7847a415254bd00b052921a606e91bb0449138654b8a53203608d48a3886881d703ac2704a9785f20b9c00f8019182e08d4434d1dd06bd218659f82bd15a91da62748e92813f027c18d8769052609c46f78af7232a21a23b4c09f0ed20c6c4308af715422a5a57bc86117d6027c57b4bf985d251425f5c09f23ba1042430c271013f218404f8c0c965317841484b078342422c05448618ca22182550c1ef278921863b4848d15420ca404f8325160e2fac17c886310c2534c5944beb852a269c5fc4b07864a191410580810ed21b7c3eb848b091a2a84194809f05260a1415688ad18322fac40d8b0717f3294c953823495df13ac5774beb91ea1fa433d4bc385260ab46044aa189d21da24adc29512b605b41438aa096db477485a841095ef0c6c54b43c7878e462a302cb6d05820b0c4c7409f813e1da418d860510ce2a5e6f78869893626dc5448a9714a9219e8ee94db0821181627784e900061b6c2cc820b179202045a786990aaa19bc336848d064a181424d886911da2bdc749818d01520a52302c5a1044a10441fa8293278908968818c231b8d027e3b4886704e22f0c0018bc90646082c04082930db613a42778b4f0d320894337866d1816181444b8487013e04ba302caf710c60be45f580f30c092f0e2d088670526440c1fa841094d72cb4163898690cf219c3b4827100062f245e180a5852a1b6c27484ef0d321f44337835f202a029420180ff0821219e1ad85990b4209c461382948ed32fe414984170ed24d2c37e47698ed20ca418d89ab093629aa3b4cbf90526105c47782790636534c14282870ed2168420691dd0b8622b43368867171e371a3b4c81b110e1da2613c1fd043e0ab44474c21977a3f0a60ec58903fa16844474889911209c2604cc090345306621c8b1105f1304e0c78a52981304ac098872c97f30c6c206910317f23024606d2a71935302618d8295082e10348818bf9041602045e180f30832100c605866d115930163f492a70a62510ca644bf984e237bc24d892497d7011c4d3943897cb02ec06080288c0b02fc05e820b0102000c1748edf07b242fc37793250c0a118461b4bc98d161a443078194934f082c04089a69787222482a4b6d92c20b1c5444b0796da2c1a15cc853069e2f0c9e182b915892f0e1618568977b3edc6b08e2a946b1b4c0df4955a20603440d342c5946a05ec6ad82c512a908f68818de7047a500415844c38986068a0cdc1c30376066a5dbc20b01012e9e1ea82b49743029c6144b9f967e0d5451d4449889220225ccca35210e28ca568d055045e4ee402f840294d74a2459d8a6b15a12e56401840292b705b44ad480381ae200a5c9c74116c51f4635887d0971704543794b899ba60be25b7c6af29c12db67d68ead08863e8a5b2ced31a5d2d8e1d48634931310d484d898925b9295e2d685ab14ad065626d87ac831f06540c781d292b326641aa8958948f0d642d08a4685af0d4416b4b4f8006168431186988be319b42f84b29906a2c1a3d3cdc316161e9c1e08ec3030639c2590c4590a4e148c7e34b1f8c7e2da437c90270a463f0a58cca65136e2a243338a5495e74114582825915fd21865798b2d1506279c4308986962317b48504b0b9c423e8c1e08fae960f27f47758c151f452c1678094291ddd08567ba82151fb52bfe7ee8fc308823f6257dc5cd23252bc64f38a8300ea261a569ca4306aa2d6a4efc9df15552a5e0f08a6b8b5a1b0a534cfc31ce20fac7eb4a1f9932287a430c13d10c1294e006943a90c70ba44318340943f08c447685f309b5274605a80e88b9b) (ReplayFast.packedGroup 6 0xa41388def0016122c60c87cd120508ae02380c3091a46f2100c2e90636000c3ad80670b3e176c2eb85970b3a0a544ad840f0686080411c8def064a19144568ff710ce281c61180ad093e292c3388af3045604bc2478b3b090a3fbc3e7434388c20ca424784c50c060c94338849d10ce1cf2100c75b00ce167c2ed85d70b2e16744ad840f052a171c22c82e902360c6c0018329064a19141a1813502563fa47f7848f0dfa298c39e8403119211ec4ec890315fe2c148228b6904020f0439886e70aca14f479146fd9fee219c3c28484868722b413c80670b3a167c18d800303e20eac53d86fd050a292c339834311da33145c990f7113224da4adc2950b8e1d6c27784e9080a402c194848d09162c444ad848b12062ef48458b0706161f3600e87cd12f52ef65298061003a1f34499490392062a0a53dc17b14f5195e32b891f17152aae9448aa894f726ac4438aab14f62f2c5084ba1a1ba019a5ccc53300cd21fe337887e908f211c2438d7881ab03540144b89a6d62d625b1c501066a14ac9de82cd0eca1caa324c28b052916fe3f48248876f15341db45698c9218f43eb8625125e16fc3458378894b15a453e40ff81fe2e8466241c7880602ac25281c68e1f1a5c3874b3b803a2cea5a4c3b307620034a034b3b910e2caa448c89104ed1a4e349868d038d21d67d48faf10ea3baa591d0c3167523de8618b3c894b12941f347bb8006188c54246338c6612123b6c30b044908463dd821085eb23dc17a43e9851602b43b64117822e0fa2590c01b16410fa605584a107d12c869a580fe963f1bbc8fd4ad18dde03fa1a6c34d1db2148c7af4aa584364772256c4c518022fd423d84ac87c70f8c254490388b22c14822803112060812518c5370a35283e18684a693b7133c26984d516912476507855b15491f4e39c87d28b6b08b42da47e1841602042ed85d7123a1bca3a3c23127721f843a34333866609224adccc50c7e094c534492787ae155c338491d84460c3a48ac7650f2d240e39886e709e22bfa47ec599111d23e66dd8de307d6377a471c229294113f680d84fd01222e3a46fc5232529230e4938ea4832b1834345869103291f36582904515fe1f347db94f31fa11c3e2cc86950e1d166e2af88c28b2b16542cd48d783f62f2220ec01b083922ce1928a3090ff1b6c9b642ab804a235a02fc05f05551cf62df8b6286fb02fc1be469d804a1a720ffc1ff10fd15fe0fe88b288e311c42bf414182821cf246ec6cd1a79224e0fd889291a3163c48e48c38c5e238a2cdc1fb0b350c3e0ff830e883f107c3d6489780061eb243acd611c41145e1ac913289671b6c25985169047086c94d40699fd23fbc03481a08d5f47d411386bd0895135e105808109ad18ce35788dc898723e477044a78c661d3a1bac22304dd0a0610f8b4e820714cc1c884c28133142c43a84a6802b04e419288230006019c29980150cae19148008011112e0a049ce85a3254e1fa437e85890fae0b9c0408caf16fe33846088c4719920dd404c8102912f0c94033853305f2434c87e8a84802b0c9419488230006019c299815106b6005436b83c72002004417c86f322361f42444c2c7278500562d192a70fd21a74a15801490cf3fdc6e38ad090ab356ca2d8aac85570aac1174849843a1cb2411c75b00cd1e9e3e8939c8edb48b4201475f9dea3bba3abc0112575116659084591de6147c77846fd86ae232c456419b85660adc149819a8deb1d7c173453f9ebe305476e451d94c60a5215cc35526aa2e7a10ac177095d05fe1438c08829f302c14a406780ce04e61948070814b148c617409f80420af4481408d810204846798c4719ee2c8c42a407387d63182033c65900e6019c04f8f650cae243c04681ef080e122c03083b10d7e005c00c80cf00164a9c424866d26be05fa046c09f00e619147b28067011a0a4c05f80b9043224548b8888920aa37bc0528f65081a0ffc487872b047902360338073013e24540468f65081a034c1fc86fd198a0c6c46f8b98811b019c4778073013e19147b2840d07f20ffc04640a582f6237c11e408d8e563312039c65900ce037c04f80a5052602fc05e80fb01e601cc95387e9011a101c0fc832909160ec400e8de10a0a04e432884e9091a289c4618383177a2bfa09cc40707621f0436f8297223a46543ab86bd0d7212342748139131246dc3b588bd0682053a046c0a500e64a9c03380bf052602bc04f840d22060ca486b88530daa077427387db0f4a4b6c1f78a270792326c86b831b1bde023458588df10cd02366f790d70daa000c18d850502f6023466d84c9064a192c24492f91712046c8d7407380ce029414980df013e0854246832900e6378415c8a27070613a461042b9a23a194474740738652019c0528215091a101c2d086d70526027c10c8af7144e37bc27483830ca201845a78f3b1dde38ac7918b210c96013c29b8073053214fa10ac0a500ce02fc149840d22060ca486b885303ba085420c88fc842b0294149809f081a440c19490d700ce02fc42981dd0b42000c2cc87650dae02bc9ec865109c61f6c3d292db144e122410a88ab0e562c2a10ad0d710a6077427187db20b6085484682b8842b05840e281c7030e1cac336811b1711029614a85890006019c04f8329174a029410a81ef080e2a8441180ff254e1fa442980cf019a))) (q (q (ReplayFast.packedGroup 6 0x4c4c5f884030d6e511a28cc2011fb20efc7e6422b845618c2207d38d178a015c02c8190881b038c332414f9846053a187d025061e4a6a0a2c1450c65038e071875b081a02bc03e8562881b103400d8081041600543ad80a300a110362bc8081041612a4802865900a1038e17686090c9a038c17785ff0a321aec1ab86b50d820d6c15f86190c3605ec0cc840f00e210340a88cec8bff1464040835918a634fc6898cfd0a7a235417f88df136601dc0478b8c81c7182430d82ef0c9a1b0415f851901be02041ab80bf02f617fc2378c531156038c5c646098c9a0bbc9868080859f01cc1678b748bff03dc07885ff059f2edc05141698cc60b3c0b445f5a71a016c05140e381c620b22f9c41911090b9e17385a28bdb46ac40f43098bbe4aba131c07b03c21b4c2b08263061115c62b882768bab037c377804f26c9114e22990a08b27149c01882550409163629e850f0e621b9c397873b0a5208ec1e09297229220b22bfc0431dbd158e03382f28ab741542a6c2930431141602983bd28591306134807084ff148c12c8bdd077e09fa254c073011d120e24b8c2284cb099403843b78c620eda21ec2c71cb20fda110c9ff1fde0c5a0b7c0031749040e21e859f09060884081845900ce000c0b7870f28ad120e038822085cf1b5c3048464844301a42cf841700d207ac05f8b20805300a411082e688e310841b6445980d210f40f580bf00e62c82081c103226110f603484338b3e105a081d0dd0205103e0609002881b0d641778a9100a110064238de700a10eb61c6838f09fe2112034c4c100d20eb485c859f08210eb6200806909de1b6c26084050006068c0cf81c3038a03043cd83ad000615a21d6c5a10f4e0eb2200c06909de13042c38fed033d0eb65a783ad0805028e137807080d3103427786db098210040988615057e1a645a786890cde15242b9807100d227fc0514069800601a2206c75b0271100631e8b6e821304244734037806e00c46de43e9847201c4141404d826201321d5c16722190dbe42d840c860f0c1c10591dc868724042cd433f91b219a4335870311b50c26161832106d90b9609f91f084e304fc71f42158b561b0a05bd3e100cd00f6101803c80e701c40428577200201ca049c0031196028a039ce4d00e209a400d8271081a47742bb857301060214135823903fa0b943628357204652e4a26857f0b120a443f4801b0c4a1ad49408073169e122410a84c680e7024c09080df03020bcc03e80b700e50b960fe80710aee15cc17286bd10f6006c9ce42e580e2021404182690ae615dc00d8271081a07f41728e5708d60c22172c1fd2972163405685932162309c61180290eca19cc172843286131fa42bf42e991fa242c01142dd8c5a21f2138c40700e2006c2b985770dbe393460d864d048f16245a785a2816f00dc9cd80b682b7006c981409b8a56223a046c4e910b6306a00ac0190bb2193c00a40198032026c86e80af0102082c09c866505de0ca40388def02b6243c046415b82420ba409a815a813700641ab835b0136509c0e7c00f06bd056e040835706b61024455817b048a091c5d6409b8612103c09c801904e2072c35d81cf037a07141ad809b052a0b7405683e902b6480c247847b17e90c2600c812104e213a42468ced05d30d6c2fa840885bb02041058357037a071404d829503420b7413c85051bde22ac06d427180320204105835706b609c48c2835e803300642ec80670c7643fc30f80148273167c033401982720062139c47b0c69089656a82bb1321066e4388acc8033194400c40db94ea28244b085d51515017e4e482bb127d0066194805f01b6437403385db0bae225400185970b3a146c2cf82f905260c6c0cd830915ee136c32e85f30032103c91a84ef091a067c43182e9044a0b044ac8874844b3d9441a8f548033219c8818c0b045e006441d419b864a036c02f90dd00ce176c2eb88950006165c2ce851b015e0a4c6f7819b081e2e4c17e82f908020fe42a683ad0be6123c43b8beb03a606440f8419b80ce175c159859f05f213a4192831b091a218c54f8a5912c61b3c520418d9b8e100c0e181bb03921c04475405f8652036c00a85db0bae0634001819b04e6103c45683250b3e08940d181f100bd0896433849d20760894324874684e7036c00a85d7031a13bc02fc32505f20a5402f86568337175c2ed8555112a1d4a0c6c0db002a165c2eb85db031a066c19288ad052a0be444a833f0de9063606d818d002a09c42ce85d70bb6167c18d8273064a1914456865d0b3a175c2ed859f000601346f78343081e07c423885ed0ea610f45c9890d08020eb442f811302ee220a1a1c5d70bb6167c202848d09160ba419e85ed11e210f400c806085d324cc506855b153d09ce18d800309d248d426684c9089a07c421f83250c8a22b42449041124e197424e839708022e2c4d58db91bde0eac2a8817b123a158c03b88f904e640cc9258a6f1a4629ca115c73d0ce1080662e8e36831b036c00a94270022175c2ed829505f22254192891f05cd036e00182e904024374033859f0bb6175c2ce818d081e0d0c1158047026a04ac4d380bb01b508ae207804706de27bc0618b791dbe07040e48b670952100c24186c6831b080486e80670bae176c2cf85c7008e0a4c174800309de13a411581350256269c05d918d031a) (ReplayFast.packedGroup 6 0x35c1ef412782ea049a042c01b010905060c980e3109903fe0a0921a81df1e1447840cd85b6301204fc08507e9020e0fe883c80bf4e5413b402981061b5c02f801b013e126c0668329068e0bec0ab810d01c602f405c88a90be609dc136839d0051033630a808380be006c4308083269203bc2fc80ff06ce0332077c05f0036126c19480ff019a08e404f834705f604341128157017a02e499285cb03d210fc077824282af006c0ab42258036089207fc05f003603fc112c0bf02af021414a40ff80be006c15c88608107020c32680ff00be006c0418073093615cc136822502ad090e26192b3063e4d62112c0bd017e083e24693ce83d318bc25541578416020403986df03de006c0db86b30c5e1f2207fc6590107017c00d849b0652020a066c9c9057a27aa054c01b254d020e36f805f0036126c13b808304de23ec1058081003624ba02fcae301fe4e0c066800315c6102407f938300be15e44258329091a0b5413b826f0bea44c420280a90c3213a413d85971a5e229c0d194ef04464c7a07fcae3081215e4001884b0dba07a42cf8329044a0b5413785f90c32165c453854109b5033620280cd01fe0aec2cf8ad481ff2b8c20280cd0b3e2642066c0a9019a25bc4c287a9131503361aa82bb1592201c56740b786465332056c579065216ca054c40915c61b84001884b0af20ca42d9904104ee46142fa835e812712d440c4085810a125c2c4809303de02a41498285278a02dc3f4802300e24bdc12440a981261b6c0f78085092e0a4c9e280b709d201cc03882810145024e04280a9010a0ab40668293036e024c2d080d106b6125c2c481fd034e1d94449872b08ca1684033838d089e1224048876c812716249f28067010a125c14285bf092e0bec0498293019a02149e28287050a16249f280ad04f207f44028227045204bc973926107d205ec58586aa819b01cc04293e1019a0ab421d40cd810a034415b8265012601c2054d1dd06dd024e042828706b6125c0fe82fb05e604342e5827704da2414295821f0436024c20940858b1202b404280a927ca019c1c940a9810a162401180cd052602a403891fb0a0e125c0568293010a055c054858927ca033412183e9041e4a940388a7f051624b40f7840701fd0a2e0f486cb09ce1f943bc94f9194e280a121c071036e065c1a483e91ef60b64107824306aa28444299288848701c447781b703de101c47080ff078a126a107ca73138a2ab43338a60819b02142c4829301524f9403891fb11de055c056849704f20a440078017048607bc01183e902f60fa403880cd29ee415408c40cda79e0924244850b10221aaa054c157092e16240fe82f301520b84066870304ed02a6149858903fa0a440548017041e47ec13b826d0a56129c199420f85e601cc05182cf061a0cca0abc0850b122e642d140cd83fa0a2c4844085892e16240ab85a1010a019c800800f019a0a42042c49702ae0214066c66f1509021624b8293010a055c2d08589202a0a4400b80cd23f61f445b781a70806083c1368ca909b9083e82a874f066502162d080ad092e16240fe807300e24f84042808300ce10ec9e782fb05e604bc1458a0f0665072e7bd8e6303063a7a0abc15703fa291a0abc29302ae07140e588ef016e0b3a0abc15708c2117403393b282af16842c481fd0eca13a489880670e5602b42c481fd098e123c387807316c61c0c136842f23aa1c9c46740ad820602b4068835b03d607f4149935f050e01c42e583d9241502b624b858902ae02b42d18b99114a4d7a0abc5890bfa0a4c0ab40ad852607ac2c480ad09d22c1a056c5c5071e01cc14981eb092e1624247855b0a7a083c00f80cd015a019c58381970faa1fa41b784ad0805083e0fe85c50f3601c414981eb0b12172c148820f021a513a2e2c589001e010c1be82908ab707ac00b80cf02922ca229ec29303d616242628b06892f1854495443b80ce028a1cec8d70a960bcc17087ac85d3160c2e24113a50a125c2888f03087634ac089407f87f2023200cc39d1d6e01fc76382e907763af400c80671d2a0f046eb83c304de40c475f83eb1c9646fc76242e980fe3b1c1ce8eb71cfe00fc2948645040a1cc437382e924aa3af2174c39d1d6e39fc03f8ec70032019c1748dd704ee14f42ad903118590ba61ce8eb71cfe00fc2948e950c8a081439b87830eaa01fc00c8067078609bc818837b1d7e0d041f591bf1c9501fe31d8dd70a5600641ce80671d6e30f4044807f077a3af4654854904da4a34174407f8c76375c00c8e9500fe037c07284111c960a4c881938080ff0e7475b86451cfe18ec6eb803f0a52081439b86fb003230f4416807f1d0e013c02980651d7a4f7c20946238c46104a322ce7f1d2a094412986448caf0fe48a545f781be105a1dbc23900e1006673f80190bb23b1a00cc3b71bae156400c43b7a7c23adc00d83810cae3af402e85f7076e4e3472543b78006176c1db46579cfe3adc31d8ec70b8e3a54327c03f0a46094c103919126f10ede61e83eb1d8a3afc5d9858707f20f841db40199d8e171c13f853d1d7a0e74035801b1d6e40c475f83eb1c96156c00c82768c8b375c763863b895209ae13582fa8a7b3a1c1268eb7073b14cc87e8ec4849b093429e8031073918d61fc81f88c13161c24b8dab275e007c21d87810a061a542ed92688bff)) (q (ReplayFast.packedGroup 6 0x4a611289ab004a1b4c9b787770ee2412c3f784e514862d6c69e8b1a813f03440f78329013e0a242048129022a0f6418490b482f30f7c194817902ad0f7e194802108b22b6c2de86db07bd16f622c8adb13962b7c2de831f156618bc36f801b0a0916f600d8add080e2b5c2d585590da6089450e8d9d2525116622c8adf0b7a4bbc1128a1c8b7b272c18f8ab321f61f6c3f7822507ea287446e8ac088b311640ab80bd0c2a4f3a078c01b226202145278067223a170431287d501e22df22dac085293916be068821b06464b9485a82b100e62412261c3a300a64bd2089c4ef098500ee01d8112869300ec1a44109807604222cac03b0c1108ae01d822a8b2300ec311409b8076026a0c6c03b0319163e01d8b628ad300ec2b44563807622422adc03b125d151e01d89268a8300ec609453d80762bba0c7c03b031d03be01d80ee8a4300ec2d7419180760642282c03b0f91137601d885689b300ec26c411580760452263c03b0c61130e01d888a876b00ec1da44ad80762232255c03b0b29002e01d800a86c300ec1b0437980760de224dc03b0fad125e01d86f2890300ec2f2446b80761afa232c03b0a8d118e01d860288af00ec2f7444b80761482222c03b08d510ee01d845687b300ec1ec43d780760f5a0e9c03b03a5104e2958549007619c4209443383c235da217c5530b6910a616187e6882b00ec209440f8d6e10a2085c03b021510360eb92d682ff003c0bf41298036170c8c4890500e609ba012c0d1004a04a2204c287004a172c9e28905017a03da04fd11d2486027a184c21f11710b8e10d91cb050e112a0bfc01f02fd03de424871c81e316f430887d081c700ec00180e301e203dc184401180220b8c17543f5865209021efc03b0652185420c85990b4223f42b986d8873b09ec02f91850945078e70184e903c62cbc1b78e03099a13141ce80d326bd0e7659586cd130e079c27387db0fbe1fbc383815f0ef62c3c6af8aca83c746a4219836f1656279c0f1801b165a021488194f9159508361fc820c86b708e40388dee85570744155815086b34774185848b08290d5e1de93668613172c08a82f88103122404042d182ae105a145c587080e49cc0fc81a682733ab401d830905a219f41458dcb27c23a9434b868f0d2a006409c854716c639e444b8239007e1774638413980060a2c6e593e105a204e438743098b3e0b467568e790516372c9f082d10612230c2c38b7c861300ec1458dcb00e6103a168c28b1b963abc18485c7254e1fa48df8e8d04a60a2c6e593e11d4a000c461865728863a9c00c83bb05a10c26757828b1b964f847528e8d0c9e3a9c184807f11850c261458dcb03d300ec0f4428b861214cc145838c86133a3418482511cf10c26752830900760a4c7448e8d1cf24af4397873b0dca1d141ab8ea7077a091474283591d5207e46db83f307463abc2ec806508250d663a281f7052e00a21abc2931d123a3431a8ea903ee3ab414c838f1d0a30c497587c486133a347528e79257a1cdc37d8e47052a230c072850520160fe475342d180763a9460a88c3087e11043048eaa84eb186c491424b80061b5c46d80f50e050906001862f062252249a182230c32182c4624129850a0ad4158821d0d724fd4094834a838b198436781c5063629b20e2d2370cea207408d876717060bda0dec1df222647c20adc285068a070c2f64125843a3022090c15b082d028601d8697125d020623d807f09d20e3c0cb84dd17e901f65f08c428077028401d807d0102082c9f0801504d9028603e93e1024100ee1ad803b024a054400180a100fa14cc2ec859708c6005448a412580e2048603e90dd11dd0286898807c80770284666803b0ca233da01dc07d0076339ca118cec80770204623812519e609040908c110076081c39b87110e5e1ecc03e85df088a366c3f5901f0cfa12440c088e919d904960508659199904863ad807c81430484679812519ee01f418d90051822020462380a10a4e21cc39787350eb21fb41848ce724da1e3c6644125824219346794121863601f4040820b06ae06f40e2855904960484664812504ea09bc6688d590c2a05ea13ac559024233240928c1124da339c67b851f0612204c39c84bb188d049618d82ed0b1d048603e812108de156418d858e8243020417f82cb0636048409282f682433044040824b0ab20c6c0904125a49e01f2090c20b06b209d40928b7e80fb01f404082d1072615641058c4701460b44090807d010209345bf42d1873a0b441c9c06700360052168c07d0ab2020410580a300fa1564040820b06b609d402888ef02a101f6090835706b601f41ce8bfb07d6363480a829480fb01f41ce839302420d5c1ad8295202a17645cd879280fb01f416885d90ac50e76057840c872701cc47742d1881a0b421c7c4e908be123c04683ff00fe13a422f847b09020ea41c7839306f2000c34684c50a6212ba1c9c45f0d7618545fa438f8d2630021b3c54b0b210d26298869f06f109861308bce868f303c28243338036270a186c95f003629f2170c4e91f4509160298543048a359a167ca830582261a15cc2c111110a2e22e8eac850306b43ed905b2365099619294f68487029c40183e483d303e4207410ba64a04260858109182d027e00d809e81c7038c45441958abe07a20c9c1fb032900f61c0803c82eb) (q (ReplayFast.packedGroup 6 0x1274231841686eb02142c484d109a6133c27482c9882e048459b8b310b3a176c24c84c685870eec164824da05e499204cc099049a015212bc43f088202c46cc810f09da03ba126cc4919de446c66b824d1736176467a85c70e621b9c2938015199e095c278856507061572126d11b0df2335a04cc157007f0154149824d1962312401f80f9170200c43fd872f0dca1e1ca1f8ce30c6a337486e839b19ad00fe1268c4900aa0a4c658809921ba00fc20b8cd719ea1be4295872f0f0e50fc6718c0b04e712cc934424d81320a4c269824d082e1044881848b1339093604c8293099e03e4126941504e60dbc88190d684e703e41269415017e026414980af09aa13440d586a1080e43740338f67151e282c66d84b314ee44dc54a424d81320a4c26a84d1099e09341398b4d0586098c5474273899e0a4c04c824d06de12cc13182cc849b440c203826321ad02c62238c3281330a4c02a85d9013232c467a803fa1ba312466b803f0ff61cbc3728787287e338c31a8cdd013b0eec9324099852602641b7910321ba176c2ec85d70036134c267859d0b2e167c0588cdb013a266c15d8ae0813b006c00184c7045619c42aa809d0052093406081450862127c5ca424d94664e9400e40b180361344267899f05762b9204cc4d509a2134c202809909162d1a04cc59f0b3a10140fc85db0bb2175c0018293015e13540d586a109a6336c04c848b147e2c5c89b8b4a813302ec25a817309260f8c435809908a6043c26b8272811719e489640558116300c1498cc718f2022c6018cf921ba358c02a8bb50a52094408092bd1b021cbc31a8787287e3652045c08b18f102ae1b783e109d60ed2045c08b1b2a161c02a8bb503e60934663808524be308c6c083751ac602ac0588d611b6a17645be84b3082d0dd60458d95049a331c92f8d8100aa2ed4294839c849b02540f9808b1b2a01545da80ab1ac614a41ec8055176a40c48b883f91956005c848824d1b690dce22685948157022c6ca8055176a00b43ad91311d3a006421f8d8106e6014c1ba9431020a1ba2045c4d107d6358c3ad9131003210fc63c8daf284636940458d4080ab102402a83df1b6a02ac6ca93e11ac631e401f8293198e50fc67c87d30f45102660180ab1b2a4f841f58d6287bf01cc2ec944d0227122c20b40ab80aa029e8b883f9014e02ac089836e80ab31e46c093e11ac6135426983df1b6a14ac2ec856b195601542a183a70f221ce42878cf887bf36049f08d63077649943c586e50f421df43aa83df1b2a0faca1f8c030526331a1efcdaf27c2358c21f84d109a6133c04684e90b2a0fec5988b3711fe36940ba84430032010c16e43d99b020e760808cf8873713542698053077a0e821bac44f1b490c268c2842c820300fc26a84d304a2014c1de820502020e8211dc4d509a608ec39f42f7a23a5054118418d9772063216ac32113d90ac636b91030512477444986d884cf1c3c30a8b6f057d098e039801b0a564374033826d00ca107420a418b8bb201cc295858724d2104420b83fb0db6461404d8b8f0cda11920bcc45705ed05de001875281e30794a0140e380160eca036ca2700da0a5c07840ad81c6102c01080e3004a4d4442586dd02ee0ca4056827704de0e741eb417781c60094205857926a1038e01289711396077c010817706360c7c1908ab314b218bc0bc8add0da6062c2ac85730aee098c56f909f088a16946d185d115b6202c07187792809098e0c5855902f22b740128971139605dc1908a59063e2acc1fa8ac10b9a0cb20c5c9cb02ee0c7c55988db15be05e456e86d306422964012897107ea2b041a8832d0cc21dc43f7818b0bf21a020c5c17915ba05dc4e5831f156618bc18d802512e2196c36f901715b505e60bb89cb063e2acc317832114b20c6c010857905aa182c1ba875282ef05dc9448ada82ef05dc3b98719004a25c44e58acb05ca122c56c4177804a25c44e581df026e0db456e86cf0b3e2b7a094d05506b5038e5608fc106a201a456f402581e2009400d8a2701c6272c1908add026e1dcc38c81e1159601ec131815d0866082c09d8265156503c62da80e301a20094038935f004203c4094801b02ee27d41908b2482ef038c161817713ee15ec4d4417781c60c8440b412980362d6456982c3099a3d52078c12900e203449af87cf1abe132c078412980e203449af801b010a0ad409485a5146e29144d482c3073504a6068807126be07bc0948aa1017a02e405782b102f2062c30b822702ee074a0c5c1db00360ebc37681610316416c3b8936f20ee2d720bcc0d1056a17041588071154202f405c81ef26be13744598234825301c414285ed19b60b6426583af13fa19647bd40e3804a006c52c8a9d1376034436981e100e24d7c50680e302522a6c2038aa1151a02bc2da8a9f227644dc54c8d5f14f104a6068807126be038c50689bb03c2006c54e86d309ca1f6c3f287ef0ef20da41d785b5153e1f8c5b98a9902fa29e2071ca0d12660d3c1e38a78813f208c247402582f2027c01280d1044a1f3c0ab94db017202f409493cf01c6099ca0a41298c3a183c147409f82f216d411281790b5e006c010809f02522304592412982f2008404f8225135600942d7812906121b4c27387db0fde0f644fb89a911ba27821ecc7db0fde0c7c37b8a291a7a2bb2184c8b713e5) (ReplayFast.packedGroup 6 0x2341fd807f0b0e02841c1824c8533134c267838316a109ce176803884bb119c01c407f8072125403f42098a5a161c93486470c4a1a2c232407f9aae00e4298869700fe44249ce81758b0a0de203fc5db0bae00e4104807f0d2e097435b845f09d202341c784c50d0e371c0ba835e84d3176400d801504dd09762eb8379007101fe01c86970a6249a400d85d70bb2357403f8b91230a40ec1bc40ab87f20174055407f877e01fc6a24209841206cc60f803904ba039c3268d5d1a8a49943c887390072194468b84bb18b109760d98d5684af1eac3a08509080618cc24f8378841302c412b80e70411095e01c846f1aad082601c820908de3512104c03904ae09742968269041217646a5858724d24424345869100061194907944316ca0fec256426989aa134c02a809b0742323c5c8804f04d2424a12ec2571aba49943c8873904b908263c587a10f221ce426a84d1012e0f6c279820918b109766ae943519ad095e237803883fb499404d8bae816300e40588bbb03fa11bc5f1424f8bc6041c215424d807213442678b37093a0de20fec1fd007214c41c48383049a19342ad8bfd0bb60d840018bd10c7a2f043df849b14610936127803883fb09340fe424f8d2e2fda126c0b1177600e4945847b17d2119c267864d17fa122c1dd8b2a83fb00e429880b11776119c26981fd17de161c050824d0d161a445b2800307f6239426384ad07ae2bf417694430aa60bbc5eb8bc705fe2f6a126c0390a6202c45dd84670c9a49a45fe836105da000c5e8944317822f7c14a851d1496094c4bd821f140d028601c853109aa134c26780a109d21a5c2eb85d90bb6245c2628b4301de2d420fec0390a6202c45dd846709aa134c26783c917ee0284274869717ea175c2ec85db122e13145a18b5103ef161407740b1816200e422f8bf6816302c45fb41b3892a00e2058c039016211a45f140b18162110c5f98039033313a434b855b15ea175c1bc40b1807202c45f180e717d219345fe8141877609342be41178b0a10ea073c38f007102c6234803881371354269942e8133016402b814080cf0664230810a80ab135426992c6801711ec1fc83b313b6045c277800a807f35741df8b90807300fc01c8533248a019ca139131001e2e3c22e844f00aa006c0db809124d1015602a803f013200e4033809b0a6649142c38e9d284e44c422780e701ca003c5c7845d244a30a41fd80130eb6134c26780b1082e167c2ed899b131a18cc26389491a0e19c403d8965002a15c2073cc5d174502c62028272813707f4299924516d63a745f480530b0e135426994270eb6003c5dd8bc118521ff41fd872f0dca49641d38bfd0a6e026c5be40678072015401f875b226210fc0338bbb17821ff439787b3286e113c5f9406780720154898843f0eb6019c6158c630ffa1cbc3d99437089e3612033c03900aa026489894270a6649140338c5d174611545d440678a661d6c898843f00ce113c87e8d9880cf025c26a84d1286e1ef43db87130e721e841ed84f300ce301c128904e80cf31143fe8c5480730e4c033809900aa039c0d980b100720fac0fb8d8f1a4209741618d69287a36143bf83c1173a0dec13783c283ef095c05880e700aa019c01c81b3072607dc69682c3049d07de12b805500ce02c429281b303ee0dcc6cf94370bbe1ecc406860083ef095c02a80670162026412e81f700fe50f41b98d6e84af02c4073809907d606cc1c9803f1b5234a46c4825d03ee21bc6ba424f80fe3472058c0550132039c1c98d1703663574033803f09aa13446ab8c59052a02c43fa872f09f6177c3c38d510906352c04b83da836700fc2ec81b31aae13a416841b38132019c07383930bb2134426984cf0366023427484170c82194c04291030a0a2e2424484b716bd06ce00183eb0bb214ac6948d8924d2062c3e88591175215241648d748357161420a40e7807e0264033824f0bb207f407381ab09a2134c267825709122d7c0d989da84af135426884cf16aa2d0c0d9c3ff0825039e01f809900ce093c2ec8be301ce06ae26a84d3091a122c5a98b41058e101c4c940e797d217642ac86a9035606cc35084d3099e095c2448b61166217241de880916d61c2403980e71335095e2ac86a9035606cc35084cf16562d641de85c916d62024039870901ce2652127c03f07262f6c5f1809917fa097412785870b122fbc5e6943f0f461ce495e8bc0849f015401f806717c60e4c5ed8bfd0132097412b824f178235fc39a87ed0b4619f429a425783ee2fa427f8bc1182a1fd41e085df16d64a045f941fd83fa07ec0108bcd05322f1a127c3930b3a165c2ed80030db107de1dd891124c906361dd83c11aea0c245d440ef898e08ac24e8671093215540c640678726026402a803f00ce345c1ae8d348163149c127904e80cf07dc5fb84411b3202c4087843f07d636242c3820d1aea03bc03383471a52095c16483fb17520f942bf8225230903be2eb85db01dd0d1e1f58d89041a35d40338d2905922ea42bf8225082d0b2612d80e5068e0e6a106c47b041907de220843f06ea2fcc274859517de0e0c1648bcd287e1e8c3cf874d0f1207dc14c8bc706f62fa4932839b17fa13045b542c989a2134c26781fd010a16241644375888210fca4a838307d60dd465f859519750dd6001808506ea36140a791d509d2))))) (q (q (q (ReplayFast.packedGroup 6 0x7bc203854500e6006c9e282e8802f005c49440e789d2023493881f70989030e32d81970c5e2a42058c3d70ce21362017c02f17890286a4280e880430a5c010870a800300048d1409d8002345204dc0012399026600081b480ff000437f405583fe0baa024c26f04f609da01fc05923cd00ee57881e280734004028400b801614c487a800b0ca200e42ec800b0a621b7400d829307d201c402884ab15ee00ec01f861b05e24984024848b080a10e40fc8119126621e40bd909d0f8222f45e1832b17a648ca024c2f100e20fa41b781f12206046450f94cd02f500fe005803900e20144001859700760d841a485310eca0a4c57b87530956175c36e80bb018223cc30d82f1085e0a8c16e9271091e13bc0cf403b88ce269c08540398bb2002c00d865100bd002e00d80030b3a165c36e85d9002a1b62000c18d0002002c01c8049007648bc6a2403b800201246bd803f001600e46ba845f00ce309401d81991add01260738da900aa039c02480b1007e01ac005829304ee33bc3e2858d193d01560738c6e809306cc0738d56807f0124000800b007e07a46ba404980022e5c0738ba8808303e42fa403f970a002a01dc44321d22052017c09923cd0016002800700061cca002c2db254e0012003c68b08750016399852d022e146a000c18d000a06cc005802f0526000466b8cb518b208ec0038c8e800300e40008451000a06641dd8da8805f00bc1dd83bd175d00be0d9803e800f002c07c9304800300140d980011aa20eec0c68d9e800b06cc000800b000a35440038d850526063465f8d9f287e1ee404e4007801600140008c6903663544674852902022e8c07c9185000601041cb803909a614c42c381f905260514881819a800b06cc00280071722026c3c886f10f161e840d980390bd2002c66b8293196a0914a1f8c8f1a9607ec60585872886127c12684da800f00140d9800b01f24614020803908a217a4061800709de4e343ab93190895001e005804101f24614061800309a2134c2678b3106de2cdc23f84311aae200c0c8400580721934017803b076e31d401c845109aa134426992bd0e5e1b943c383a1073e001427b83db000d00ee01780390ca2193469681fd175e1e4439c803b04b633d201dd2bd18e900be017809d0dca1fcc29d83b7211100be017809d0f221ce401c845117ba0664637402f807211440cc8ba8800f002c6c7803b1b51000600580010092248401c40018002001c03f8c1e800f001c000800b09aa50c43da8789031a00bc6ae80f907462e42017c18d00aa323c00584d51aba0e8c5c8941f0be9001e000800b087e01fc00381051aae07a40508b910f221e3401787390dd610ac27a902718b10286005803909a607a40508b9080ff0004005807f049e1ed43c48055191e05040778b90828300e426980a1a4b219346ae407f80720bb46804007801600e41ca8c1e800300042218007049e1ed43c480a0800f001c1cd87910e72050403f8bdd180d01fe03f800a8283002c0a7807f80ce00e41768d0a800f05d403f872f0dca0274003407f82ea002c0a0807e82eb002c5b880671751001e005800700ff07a46194007807206341768d0e800300043be86e50f6650c405040018072135426884d300fe50c412784250846000400384f509f20e2c1d383bb077a1e4439c817516e20bb45c341758282053e0c68c38828300e403882ed04724af4626407f8f6a1e2403f80a1813a015401c80a10c9a002c61c8ca501df03e413d40a1873606345d783bb03f901fe3da87890736050403f818d175d01fe0a087bd0e72063463a80710a5208e481b400b81de13a40054061863e0a9a005c00b029e028403f8c3302ea01846ba81411b52000c0c5406181de053c1fc805d00c105d65d48c6f014230cc03f852902ea02c46948255206d05d60508c330016053c03f872f0dca1ecc1cd94311aea08346cc40b18ca200e2005c07f02ea110c6cc800b1aea06346d483bb24ca1e4439c80b118de4194677418d8c9a00e20bac0a11865002e005814f84ae13a4077c07f09a2133c0778b370706134426780ef16aa03bc26884cf09a612245af40ef829e03bc01c869711a5053e077807f099e053c00d819302ea063451c4193803601fc267898d031b095c0c685d91b5105d605a80b0829f03bc03f803909a6133c1b7814f149228e4440825707060f741fd82090a62290c1269375032608aa0a7cd3b014202c40c18c3281df02840d180390d2e217401c853106de028403f84b9038e053c2ed85b70c9a000c0ba80ee829f1a5c9f384168143053c1b7825d029e028412b803900fe1a5c60084cd04e6071c0018531033212bc1d485fe84e7028401c827308da095a139c4d1099e053c5aa807f07062cda12bc07f01620fac6c4414f814201fc05883eb09d23622050c03908ce00e42c3824d0a6202840a785e92142116c24f84a10006131c1fd869f269e4e74007810309f9053e01c8587029e093629886910bb6168a0a7c07f00722a5c1fd824d038e161c298814f0d16000c26341c789a6133c14c8b30829f00e40508a9707f609341fc83fd0b0e14c413984cf0b462df400d85db06c2000c17788a7029e14743b28295244a09ec0e3901504ee0a0c247825711c63fbc1e9424d8b0e00e42988273080a4dd400186db0d1612b428d84db0a390286274803908da) (ReplayFast.packedGroup 6 0x479c02d8071002a028c2ec852b00b200bc3298573048d00be0178294807351f47e1400f8b0e003c1f3803900a200242ec85b700061d942ed85468073176400d883e801f006c00791850071080e0018379122907e62ed84da83ef1204a2140fd81fa4f520fac88702360c6c32141dd8daa42ec3f28779023e077426f919d08e203940d6c7dd0fb61c6482d8159035a061a0e7d2ff0502138a0e6c9c312ce01dc54441a98c161864147414b85f6004c9e7412f994e0d548d681a8822705c416c882a810304d41be404ba6e6427c31b841e808f1dd43f8876f20c21ddc38486d30b5a423c91591c70ef5010e1df81cc802707e4003c0130a56010c003940f04da152c101852b273a019420a4007801e004c02380070bb2163a003c02b277a14ac2cf8599000e2a1414a88590cde2db4148402b8bb20b32009c00d0026003c55c80470096010c00e828304ee00ac72781131412052c05a896080570034009800f025e011c0258043003a020401580430506012c00e834d040a1cc4373800d0026003c55c804704ee28240a58961016a396c72e8a090e1e324c27888790a7244f20a5c04702ad02067b29171198a13a49388be70101044e76c8ddb07823b7200ec04702ae07e40068013001e2ae40218047023607d408981f7003a073c3ce830b0432526c8ee814b075209e498e80830b424b9c7b38c35041a215200ec04700860034007801303f207d40898ab900960072106c20906a6284c163894e8413257c1638a7c83fb123c0f8c6df113900760fb835f2936007427f8637045217040f88556803b4b9c0fe8605058a00720fed3730f5907de9fa83f502a107c642c81f729ed073e02381ce8227011c006804303f207d40f893f503fa044c5cd8ff08227046c0068013001e2ae40fa8047008607e40f893f503fa083402581130412105a106c98112ae28d44c7420989d200ca089c113061507f6006804303f207d4009800f157230d408d81fd06c6082416082c7254a09dc2b985770406083418f8a2d0cea2c32106c9ad0cea2802104c363186a0824013893504ee15cc2bb82030cea2532104cc35063e0c844ae895304ee15cc2bb82030cea25fa101c61502421eea0fec9e3058e23320fac5d903f2004c2cb859d03ea010c0258051114e08a42aa8029078a0d7400e41f58b3e010c0fc940f009601440068013001e2ae402381f5284208d47fb822f0aa61e5c176829502b609e40bd801d01b507e60238157002907de0e482aa83eb144c7b341f182a209dc136854b046d02c61fd80b0806b080c72880351cf507a600d8ba102ad078e7fb886d20a9075600d92a514fe071e4eb8a5713ca0c6c1b7808d09161b7c0e3831d0d96173c40487af137a27e20e3c615032e1a620c8c19129ed06d655493c3110d06ce3679173294d06ae4d891591371066e365867480f7253403d89908333023c950805b04dd016623080588327153c17441778d1605da0c5c31f12f9060e01184148243000c387868f09d210540118120828718943ea4123855e1af40fd8227062a06e40914005800a181c3f4412382862b4208bc54b25cd029629790010026029439985d9022e06ac9f241178a5e400400980a50e660e342ec818b001e43cc3d6854b16da055c1af887f082d0296297838d0bb24004009850b0c521fa42228117091a048204bc9a70eba0ada004d0dd223600243ad93e10326066c24a83770a6640040078db9226210fc10080a51ca63bac73e8f011dfe311408285df0a3e1c343d9904d084e12442398b8f18ee3be4768809707a20662052c0a5027227f47d888730a4e2fb2052c12300323f7473981050149048e6dc85df24950026898843f0a6640049f081930eb6066c24a8fdb1dfa3f641008ec10a3e2f7439b87111f5a39bc0c18c2f024600240a9823f1f2e037c00a4193832643fa0cdc47b089e0eb20ccc1f50e51064e803800d091249420c8d35b02862c7a07dc52b04ed00ee03882cf0075039e1298523126102ae74f80ab22363a5a055ce8b1cee14a407d8e450156372407280e707d60d5c74d80a71d3103ee05583811cee064475080fb0b8e014474582770c9e0a4c2ce8af71d3103ee73b80ab1b9206447508259078214a40018e8b04ee163474182930c0a037c07d80f30baa0d5c08a83b91d3106462ec8e9f264e105c131858e8317001430687e882ef1a441eb40aba7c23a5c0c58ea102ee03e47458e4507d63a7c74d80ab1d32162c73b417782ee4f8474b8003031616742cb9185011e017c72283eb1d3e3a6c2ed85d720761d941eb418d82fe4b220c5c0730bb205de993841681cf094412d8e7680930124001831b0bb2140c288850b114d012636e85d90006040c18d85d702ee13fc284862b0db20f5c024845f01cd0126024800b0345012618d85d90316006c024418b80060c6c2ec86dd0b2e167436c85f90eca002c08185b30c36182c1bc80e711e619740d18fef1fd2074c17681d503da09f40ba8bb1063905d69d4892c82bb04fc978414f8f2a10520a2c13f03c20c7c31381370ee61c643e394d702b90506042911c823301c4702405980ae01642a040238036106408c85bb00450466077836e822f1934077807321e647ec00d87430a5e1ac435e832909361d3c99b86b10d7a126c2d1942704da0dbc158800d268903be2a280ef0203006c13192e681df)) (q (ReplayFast.packedGroup 6 0x59404d415983ca1984196809b0edd04ce460813313ea04e6001831b0642020497291cb257e0a243814133844a265c0f2810316ba4d444fa8321010204cc58e866106a245e2099c31b04822302096d28916b1044e42984a5033610a200ac1e9002903fe0388f64818b19ac3348703032d02762ec807380e601c4017800504d502064e180ff14e204f404e92a5018a270c04086cf039a457a07fc0c501fe2aa404e812d1426020486181510226145453e412f818202ec45940ff813a04b450980c50102259c4e181df00061b3c07f8a7d0cc204bc18d862f026617e430586190d06207441387670ef250140a880210ba6026c0b58aa711ea025c24941338dbe020432d84a9039a13a4710412f818a1984367808112ce270c0ef90770ee21fbc34185f9064a18bc36f865b0952073470740ff813a04b450980c50cfa02040898151025e0c947a1409d825a284c062867d1386027454e808112ce1b3c1a88a7d01fe044c0be82d914be0544553918d018e09e4097829f0ee61dbc3e39061054a0a84353820b02ba244c551412fa65e1adc16c811306364a9c99940ff938629c409e92a5018a0d4453e86cf025a284c04e808112ce2a248f894190e2a054415d87610f86056c8c1828523fa03fc15181c904321adc2428aa2825b03141aa89c3013a2a7408f813903020314040812d14fa04cc0978167154e05f45fc92a51e8504ce0a8801d2776056a096c0c51386027454e86cf0302406c529811f02ca06fc09792a5003a22ca062caad0206284c4e1809d153a02044b380c5155243340ee8a7d0636012c95240c5955a185404e8a9d010212cc55380c509162a8c20d8251039a023c21a92711c6d03160408014813b02740408416813b027404081cd0189027625f84bd0139031603880c4813b027450940c5818a284c0f68069155a04d48ed8c3b1c4103160408e0302a2027471081810102259c1e382b8813b2ab40628aa709620272062c08112ce2ab41aa818102ce095491887210ece1f2c8358a9301ba170c881913f04f2482204ec08106aa259c04e8a7d1abe05447aa409d816a1b3c0ec913681030314040819d15520274040866d026605640d28a9c810302045098333155a031455492ef254a06d40968aa6836b0d540f0920c833b03140408a13155206742bd8aac833b2aa4099808102b22a7486193c30cde0692099c0811426056454e833303c204cc0ce8aa91556430c18d92a527860d5418892fd0c5e0b649c89141155a0d9c309419d897a12c45568aa7030f0d548bb4133818a056454e8aa9026612dc04ecaa70102284c36a833321f6056454e861f0e4629f41e38a5f02ce1f743b187190fca07840ce835d030e046c17c82cb05b229c404e829d0605061e0388333081a061c7fc419d8daa07d442741338102284c55490fb0fca1de45569293254a1324096c17d120d0206081808114fa000c0ac8a9d036a07ac05f812d00e206dc9af819d02661c7a0dacaad0cc21b3c0ac8a9d0666078425f84b915522a9c0b58d0d1526034c038935e810305640408a9c82b305640628aa882b30ccc36a81b506364a941128a13219a42ec53e87dd0fb24bf43e387cb02b22a8a0dac33309be07840388225142606d408f92ef039e4c445568187815e29c40db92e082b30ccc09f86d5219a089c8788a7d154e05f495240c5818a1234245807115462a745448333080e13a4549839907060564952879d1c623edc0a9875b1d7105667c78b491f090316038831b06660784203848b1546094c5448333027e2a4c1128a13023e056438a8717074a416c06281af030e02bc0d3425581be0544367874a84a7123454e42518a16093e36b824d82422d3a122d0c920ba43ea0e3cbbf0df248cc75a41ab9fca2b1415d898282871b7c2ad865a8277006c0a08a4f0b82050a088d0dd02ad038e00d808504320e5c08889c314be078409d840703de1e745498a71019645643d8809d02c2122c071413b8036021410c8111138601c482a8ca915521b5494887dd0f8e04ec9528a71048a0024556812116f504ee00d89c319520e5c94d8aa3027e11e431080171d9d04460428219003632a409d8397010a08640d581e100e2415400d8319057a071c3ce929b01a6101c52d90d7027e46d43108317002e0c4c0dc811115a1071e15e8397010a08640d58071003629fc528813d038e435c87d82a90fba046c3e3915114b6122432a80bf1145071e00d8ca9080e122c36f817587622344235868b254d04ee1cb81ab03c2415409d840714ae1e740e386c2827706ac09d81e114ba16b418081750c5e0afc18889de8277078487d94f925124edc3ee831f0d4e1f1c52894f7253604ec23c8a5a8357006c4d8864b0b5a2934404904b0f5e06ac20392d5138105d6526844902e9091600d89c301be1454977928926220c34429811b06f905d615e85ad149a202c3bc880920961b4c9488667026e05d42038a66847f106419f422386220b6499782231fce19dc1a1423b8cc20b5a11ac7c702b908be8b189d0832b06c48514107a03600740ca40ffa3b2210c08380fe8457048434c422787561a8c0ae42018cf60f5a006c00d0d5d0496356840e807b003409240358a3e098200fc03d0069005e00680168023007c00840ad804a02b2022c045040108362ec80598c82194c282402f802a479c02d80a30c9a) (ReplayFast.packedGroup 6 0x40c02994db0cde01b4654812103222c6417a811b070a214c86b82450949014e20c81fb00a6152c295859080a71b5c20c86150086236c00a808521b60bda025c0150472010c04384190c2a006c08b86d70282030a011c0230fa900ce18f8abc800b010c002801500a600cc025801b0306019499f405380865054025c0150036012c07781d100a6193420a82cd0cde0922029c01b0096010c203801501c21b7c077869b066a01940c8404b8222014c05c80150096101c021801b091613a424680bf019618bc0fe932b017a05dc0c981908197123400d83af0196037e00182668197123424587e90286156c35b898905a502fe20380150dbe122c00d817480a7005400284070222014a019c0a5006502e6025802900da02e205ec2cd028502e60028043051611d2036c4950031012e00281ef00864f12002c0150196101c02180bf00da00141f4804b01c60392025c01b010228244db8a8103c216ac9ea92d127c621e402589d6800b02fc00d8005017a083a036c0bf21ba032c00d80b925ce0b3400286df0916123423285f100d902e606583e90172153407180288173032c1f480bf21ba021402180df01720f1401489af293a21e205cc0cb07d2006c18c8407017204ec0ea40b981960fa400d8081017a02e418c80bf21ba03cc0f780430c2e03a4014864b10a613a40eb94df02a6099c283811281d302140a09195001a1d4409140e5a1ba3d92070c48b28a901b6036810b0679032e00a8043016709dc136854b020102ae1ea879b03a501be03b806e813f004c0ff4059a77a0a4c29582b300162162029c08d013d010e07c815680671764016812100b100b6a778053013e010c01685d908220fe4019402d8086014ca3d802c8087010c04f800300a653bc2c38f4d01f602ac20b84110b460fec1fe86db00520ad40c6821f03ee091a055c053281e010e04f805329de3d34055802d0c0a171c0289031008502ae2ec8604813f3d34a77858724e6021402981a712aa0fe4019802880a7055ca77803129de0fe402980731f0a027c5bb8f8e813f53bc2c3918507ce014c20b88f51e9a00bc0e5809b94760b1c4ab40538bb2171ca7783f9008b3e14021cf4d1dce3e3c3278f9a80634614614402da9de397c708802d008a00c402885d71e8a40c407283c50086509401440459cbe384401694ef0b0e037c93981a7008738447c383f307f23dfc1e284c304be3d12018ce111f0e104401887910e722f74771403187e60fe41d18f7e8033446c00c9131284e113c0224019a262029400c875b002a113c22e8ee71cfa3c0477e82171dfd0066a20913108ba006400a804300a600c40528fdc80a702947ec4043814a3e6a018c5df0a4e10fc9248592803300c49f0875b0012437400a855904b2148ca209131087e117400c94270136014c2ef80430b26491c87140438156398c059843680333e747e880430031014e04d80531d720efc966405383e621cc029872e813714649668fcc80a70ddc08282170dc6014c7c74091a51610e4179407f81c20612012c07f0102009407489f480ff024418d807f148a00944cb89f511820574317813907ea4e8404d8b1d0ae60d3c0b2815916ba185412740918652000c04886d70c2a0314115409180fe27d40488b53148a00944cb8b5d25261dcc38c82e516590246316809116ba1b5c19482bf0c2a15cc12640918cfa02442458b5881232d748c3807f93ea040c5ae86cf004a265c596807701d2020403f8b5925220dfc3ee80ad0e3210cc5808323013d01fe01280e901022cb44cb807702062d7436780030652122c5a9813f00fe088c58e83510266457a03fc13f165a00944cb807702062d7436781e516022304819941922be0e649a88351168a472458e406f83ce4a440ca88ba804b01fc11c809116ba1b3c4fa81e1004a2cb448d8225065229141aa92930ee61ddc38c872502c62c940658b53027e44bc95c8e9100de04742b684e91dcd032e0488025044a122c592407f965a02445ae802500da4a245ac808113ea0784367836d0ee61c64138815a804b27d419088c10102009403f8b58804b02445ae86cf004a27d498b87e50ef208941fa8a45163a329c096905f02ca2d4c14d901880ff27d40f08b2d004a122c5a98407027e2d1406594b50f6201fc11283f5148a059458e409193ea000c0488321118208fc0404091820629144fa81e101222d6436a928909ce01b40ab80af035a046c7a44091965a040c52289f503c200942038b45019613a40488b53027e52d45d587b11602066c03f4091804a032c2d886db083227d40f0819d16ae19b41eb847d0c72024461b8b0102c220c20cec025019616c420c89f503c2059c1e5931518ce2c7409e813f0cde2c0428b8b52825b208497787d90ece0c6c460902519be0b2c19c8b1c81d3265c1608321025a06740748a45132e01d419082c103ca01a48e28b5c833b03a4522899700ea0c8416081b1079e2d6403494b716b903a64cb80b50642265c16081e501d21c1c3ba8ca706ca0db45ae834f0d922c7430a866f002a08aa074c99700ea0b04074419b82c205949708b1c82bb031c06480ad154a2d1204dc09b26a2265c0f2800304ce2d74367836d0ee61c644fa8b2d05ca04b40adc48b16a5026e4cb80ad018e4d440f28003063604cc522826716ba0d5465388c10ede18bc1fa8b1d0cc2))) (q (q (ReplayFast.packedGroup 6 0x5400d803b167e1b3c36f800709162ccc09f8043256618bc282865a80874e3c03e403b93d6006c00a8031004a001c0348a3b023e18542458b33027e09442598b3902ce11dc03e92b30642092c0404039800e23d40348b3903662cfa018c48d0053001420b401f83b6061a00dc5f7000a263a007c00714760784367867d173e0dac3bb8005105e263a005c1f113ad00262cf80290b6e00240078403039210142ed85d9000600542ce85970016004c401810f292e119c36c400b805216dc2ed80030b2e16743b283d700160054004800f0806035c6e384a2801f00c400a940f002a00a42ce800f00da00c411c85870bb617642db80090036000c2e3802f230a0f9c02f87650eae124400f83d7208202c481d849f0fc214dc01c93fb007500e600f80070ebe039c0e38f731fb200e4108403ba76a0d3429f85670fee1fe43c187390716081c76c403180e200a420285d900120054036803b078a00c402180491455010e00485d9007601b400a83c5009200242ec803b00da00a400a803100a210142db8003099212740fc80428077161c01484050bb216dc00d80150b3a080c0cb865d0bf20a0c4b08a8b150e079c5d84031a9be231c9a64029805200c400380090b8e17640468edb1c063db413f8f62806301b401480090b8e17641b78de109d2537c9a683c104fe3eda014c5d927c2006c00a8029011a00c42fa8cc48053175c2ec93e10036000c2e38015005200bc046801f006218fc53480e70a6e010a014c5d9002a006c2fa4009802a00a46f3800900a246e40514029805200ec2db8555003601748f38003002a010a01dc02904d201c2014c0290bb25052014c015005241540368050805316dc00a830b23ba0ea47fb85db0b3a0c3a011c97f063e2532003c005002a008c02580710046012c003804506b600a48248279050a00ec06d90110376070c00180510eba356417d40458046012c0038071014a014201dc59f0045001e00384210046012c04780290b72000c36e803b0b3e01cc2cb859d04061b6432e85f905062ec4543403b8052008c00385b90096000c2b78575082a053c092807300760124042804500b102164b08321127d01661608a86808b008c02582c11412055453a403b804600a42dc8415000615d42b78671029e001c025803b09121db41b7403ba262131402c802c800f008c025808f005216e400186e10916123401d9131008a15bc2ba864d082a19040a786710a42001c02ac4e92901001e2dc804913ae132c8fa8341000e406c02a40458dc201142cb89d70452166a022c5c7080a1004274806d008901ce011804b15160b044c84065850a3cac8fe4023800600a4302808703ca0b1c04280730112025459f80af00461d9c3b7907701320a240544023815e021c16386050052008c04b8099120a0ab40324097800600a43028087058e026c0578023010a01cc0448095167e025c04cd1cb2565025e330827922f60cdc51d82cb012e0bc2011c087010a01cc1638095167e1984044802901660cec13c9103164e03240148605015e021c0428073058e022404a8b3f0cc202cc0f286cf06d21ddc04c8022816702cc20b409981320cec09e827923962be2059c0af010e0b1c0428073011205940b58a3b167212d47bd40af8652181204dc087010a01cc1638095167e198404486050052000c14a8289013602a695992e5257e1c0a04dc1e514d9025630280a9005102261a8834f167e040c51d40878052263c04386d30112026c04a8981078e357c9fa8991131602bc9be40958c0a00a404a899101530054090861505e60bec3e8810d003a03da04ac08901360d3c011898f0da6021c4288a6b0c360712044c6050052000c04a8089130102569fa80c10079022600a810313220d443308023010e18140148089003a04ac07b86bd05c6062c5364089820626441a886610046263c36980870c0a00a417d82f10bf20b2c3408a25103a0c7c3b3897d066e09e4432408783c2008a01ec285024e00f406a4085805247242084073858e2c4a032c07304dd012e00a804a809f059404c404b8bb200a42dc800304ee09bc02d91e7043e010e2ed875306c205e2011c9eb058e24fa00bcc0d17610016025801700360b3400240178086055c00a80b2800b005400b804f008600142af8190800b005c027835b0086505403680050036019418c8023216a1a744f440238036010ca0a800500da013c1ad801700ca02040b7804b085200a442990d7078a02140ea8b7301a603342528023032e336c2019445069501967b289d71249005e0219415009e0d6c0b7804b002a019400b80e313ad005e2af862f0426099400b8b1e80cb00140718550809f010ca0a804f251a050482a404f8086012c036804f1eca0014021816f1356006c00a808704ee4a9c119823100c6141c40d8b2301fa23da027c005008605bc4d5804b0036005413b808721ae1b5427387d90fb61d9c3d280a90466033c021801504ee0194043808900da021401487c102de001400d82330462013c283836f297603341e4876b07da0fbc1b88387070602541f48de1249615b40bd81690949022635885832772153c2cd4087802a03440a087d50b822462032c1fb008605bc0dc91fb00c61bbc084811505e1012e0258053802a037a025c6590c2a040c0a5804b0036196430a8419082a010c04480c5000a) (ReplayFast.packedGroup 6 0x1b2c2f08029018202ec06b80cb00fa024c03986270092197c000402983da0d4405e85e1018a16b436588f50092197c0148149028e01f40398627000100a60f690e50c9203e2012c17123ee1ae441582df050a460c5d380c11135000e0b8828d01a2009c001801500ca0bec10f80da8047031404280e909c9001e4f6800700520b5445783f51515001e014809b03be006c59e800f000e2c540188a3d05aa22bc40d8db115161dcc3bb876f091a1c648308b2f004a047c59a813f00462c22018c01b00262cf2014c09b001e0fdc3b9871903be006c59e848b091a2cd45979083023e004c51e40258136003c00383272536208c105941715a9008e392816500fe013a00dc4df0041004e246801302060014597801b00da46a41c98034803701ac0818029002a034c13682770c9a0bec4d380bf052900162468103000a006c4fb80770119006e081800500261234014802503da1b7c03580d30036008c03b80670da6005413682772262082c326804d0b02122c3b489d5025608740a680aa8037005431780f50035009600a806b004a01dc02c81e12262414457d402580ce02941fb832f0ee6011c4f8876313aa4774552820b0916277490d89fa800b004c01880052351006e06c80e70382006a002c029065212340098103000a010c01a8025011a1b4ca0c8b03013a07c2018c029091a004c08189f70062010c1948019006b010c245848d0ed2033401f8057031e02447b44031820612344fb801300da0e0c6fe40298dbe004c0818071006a011402a802901d60c74317805f00ce029436985610a1a07940188749023227544f8810b021a440c2e182850401017e0818071008a00d402a8029064203aa02ac0710026040c4e2806900ee46a2022c013006a040c18d80450072271403486d300ee48840d88080808b00d400980710cb2122c1ad8c7700da3d9201ac0710026040c545809b13da0054008402980f201ea009c10301de038c0098487026a124c40780748027040c07180ef006a004c022821b00510116087831f00460b1c02f40138652122c02280130256035404880f70352490c1c88054821f019c16380a4806b00d401240458206005402282fa80130024087402580120092088c009028503be00480ee81c7002407140d980120362086c00903a1042e0048500804f002401340d180120342062c0090189040600489d280b3002402c40518012014207dc009158903b60048ae6814f0024510409f80122aea033c0091401017e0048b0c809700245754035858e0232005c009006a019c00a8021005e012c01b8f4d00be002a01bc0530419002e13b823d001500d60178037002a008427484751e9a161c05380ed069a00d430a809e81db014c5be4035850608143988e031eda3dbc7b186e7006900b6016809d01d500b60768f45001a0084274802c800b499c00240eda7c203ae70b80df89d20082029c0530cb2040c30a8021091a052a06cc53d00410136060804c81a7005407d40bf801248a204fc00926e9020e00492a6808f0af40234081858e06f202fc00901d9000e0098002805b017c01640639ff206bc0754029802a09b4137802f022100860048028803b0024069400d8012034c00a800d003a182c30c802106f1003600e800d0d72018c34e808105fa036a040c0090202018e03180758012012a031d103003a179c03180090c32020c934886680c7003444f401d813e002400680df01de1f541f4808105e60bec165811b003a04340f1886d174e1cb41428063021649ac24b86df01d201d413a949680eb4ca403a409f801a1f540bf82b701b20bcc04f82fa801b002405f8111003a043400693bf174d003605f811105da00241438285013e00340e882488223193417d40bf8c9a0bca03ac2c7017d00f64f68a8b00ea026a002c0050331008e00280228007000c01e40ab800602aa087c005035500be002802e821700141044109800a228203dc00500f500fe002803e820b001461a4101800a0d6207cc003157103ce001824280bf001402f40ef800a2152076c0030ad103a6002842081cf000c25340e5800a1d5a071c00509c10386001880281b7000c42040d780061ffa013c005004d0356001875c81a700140a840d1800a4e1a067c0052309033600291e68197000c30b40c9800a250a062c0051295030e002896c817f00144a740bd800a24f205cc00512a102ce002896a816300144bc40af800a25d2054c00512810296002894c813700144c84099800a258204bc005127d0256002896e811f00144b1408d800a2662044c00512e5021e0028938810b00144a4407d800a2512039c005127501a6002896880bb001449a4059800a2682028c00512ed012e0028410809300144a340458012156a021c005011e000c36f864d0ca218f402180090a62126c17340438c9a20ca01dc009000a2e6c710400f8012003a01cc009010100c60f68173096a006c0cf813523d1006e0d0819f27d6135c11040118642439a007c03b167e005400d89eb0006001c00781ed008617e43058619007208ec5898171051a146c3b2803115f20c440089377045a2f9455c90e4806327ac0f0803b167e1b3c003836d0ee61f1c00d8031004a122c599809301da2ce201cc0430bf227ac00a801b00762cfc00781e100064acc190862f0102088c6518b13025e0d4401c404393d6)) (q (ReplayFast.packedGroup 5 0x14c00780170162038c574800703ca44843bb89d50e1201dc4e880051445005e0298ae900a6001c4ea800500a6001c0588077001e00440188a23016a0d3c21e800907ea00ca007c00f00a6012a007c017091a00440188329015a0074053801703da040402880110062007c04f83f50c5e00246518351001e04bc03b803b145e122c938401f802e0404028831f001e01dc075802d070200bc2748043117d0076080801d013e0c7c94987730e320144838800e803b007c00d80ed003a0d540c081010d9e01440f2801100621234056811f07ea041c004866102ca4ca438d82cb1071007e008832300610076653877706aa20bc0284017803603b2004c00900a62b1a004c0fb003e2b0c36880c303ce22d4458801100620ca400493b719aa007400b85a70b5228642fc851f05f609d44e3811b015a01bc2fd8cb8803f00440188053158e0ca44e380c303ca002407d801f155e0c7c09e81370d861dcc3b886a70d4a1d8c3f783050cfe0b2c2fc82f2803f014c563801f1432123405680c3002200c419489c70c5e328c0978abf00ee0e0c27481ed034628bc3ad8e2a803f03ec68d80c2803b1b3401491f91cea02d403181e720d21f6c3d28cd5002e0fc400f84470efd004611c80310022014c036801d0069004601b8031003a01c400a8011139100de04a801d00da00c40298035805604a407f4031803629740388053003a01b4015886914a9002e0058015005e006601b827680170034018801908de002a00cc0310032002a018c0df1db500a60f3822e804712342458092803f0f04050400380a6029406280290092000c02e8355003e44ec0688023015100a602980a50006017401480d1194e1dc43f7876f20c21ddc39287730ec60d5408280c50d96021c2d68031017a336c0be945104f201cc16582a5035e06c41e681890d0a17e408d86a305f60c6c182403180a60294001805d0052034465387710fde0d5467f80c4805300a402980a4805300a46af80bc8053000c02e80c50d963fd413c910300e9008e2e180dd018a1b2c001805d220644fc13c8ff50179000e00181030149000e014808500461f6c3f7815f017a00c406481350c3631fc00192888053014c052848d0192122c03e8031017a00a40f6843f018a33fc41287991052012425a8173012e2ffc1c18fa28063009401480c5010e03442d68031006a20040244035896a3d52018c0c5010e16b4068808501d24eda014c02106a202f406281ed0006009404380290062439447a816d026201240708331015100c60b8828d018a030401880e101e602a4198808b009100c614981268053031421f8351017a009404385ad03da) (q (ReplayFast.packedGroup 4 0x401c8a15063a02d421e80770079000e007800d00721b4c0298001000a031c00b817b0036285405a80f120520c7438290610005006e006835502f6031c01c85ad0da621e408480610bd652dc502831b29e9005e0078005001a00040f08053007244843bb87750fe200e441b8011905e2852007c02101321234047800d00da0e0c2748f5c8007000c004c2d90a0e07041a2400384f20a1483c8004800300840298027001226d44e280390006346c4d186cb004626fc012865f000a16b40008015005618840884009800607944e2800781fa00e2002c01b000e02bc00b8007000a02bc00480b90006003c36980110062214499a80c3063e0fd405940098012025424681ed015a0e0c00e913105c10076008803106a20d74061832902e20fd4016806b0ac500260078095002200c400181e101fa0d4406183f501660c7c2458afb028a0222003c021001e001468d82c703ca004401880071436123405689c901fa0d4400483f500462ac4567831f09160fdc3618acd0ee61a9c11a4017891a02b2003c005000e003c68d82c703ca1b4c008803101fa0d4400483f5142e50644d24007801e0b1c0f2801100621234056838301fa0d4400483f50046467c2458435002e273c00389cc802f02b400782c70da6506455b8ab5000f106c93891b0800b) (ReplayFast.packedGroup 3 0x150016000c00082fa8007000c00c40018006000432682828007002c00a8053013a0edc00080e5019e028c020805b000602dc9fa8083046d000e1af92e527fd000600081e1001a0024003800906a2000c00780390da600040088a75004a0014333858114ca082c00a83108023014c006807100421234898802b10d1002601080130007003c006800103c2014c01c800322421ddc008800103c2003400380038006003400081e100a600e40bd82850012005c1aa8a05063e04f43619193042a1a9c3b98a0b0ec60c1a00bc05302f6000c1428009001e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31317 : (runProg 6 (evenMask 217) (s31317,get4 s31317 0) p31317).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H4_R1_H4_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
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
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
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
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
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
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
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
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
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
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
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
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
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
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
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
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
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
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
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
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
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
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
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
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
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
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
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
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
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
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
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
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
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
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3370 := (m.bitC 4 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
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
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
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
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3922 := (m.poolC true [26] [16, 32] 0 1 (by decide))
  have Z3934 := (m.poolC true [35] [16, 32] 0 1 (by decide))
  have Z3962 := (m.poolC true [55] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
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
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4321 := (m.poolC true [22, 28] [16] 0 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4323 := (m.poolC true [22, 28] [32] 0 0 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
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
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4663 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [22, 35, 44] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 23] [46] 0 0 (by decide))
  have Z5976 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5979 := (m.poolC false [3, 24] [46] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6039 := (m.poolC false [5, 18] [46] 0 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 23] [46] 0 0 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 27] [46] 0 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6179 := (m.poolC false [17, 23] [46] 0 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6183 := (m.poolC false [17, 24] [46] 0 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6191 := (m.poolC false [17, 29] [46] 0 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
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
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6279 := (m.poolC false [18, 45] [46] 0 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6295 := (m.poolC false [20, 23] [46] 0 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6319 := (m.poolC false [20, 36] [46] 0 0 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6327 := (m.poolC false [20, 40] [46] 0 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6352 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6355 := (m.poolC false [23, 27] [46] 0 0 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6359 := (m.poolC false [23, 29] [46] 0 0 (by decide))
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
  have Z6379 := (m.poolC false [23, 40] [46] 0 0 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6435 := (m.poolC false [24, 45] [46] 0 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6439 := (m.poolC false [24, 51] [46] 0 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6459 := (m.poolC false [27, 34] [46] 0 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6463 := (m.poolC false [27, 36] [46] 0 0 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6479 := (m.poolC false [27, 45] [46] 0 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6531 := (m.poolC false [29, 57] [46] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6614 := (m.poolC false [36, 45] [30] 1 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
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
  have Z7328 := (m.poolC false [18, 24, 45] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [27, 34, 40] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 40] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 45] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  intro h32 h38 h46 h76 h82 h86 h88 h90 h94 h100 h102 h104 h108 h118 h124
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u26 := (R u90 Z1288 90)
  have u96 := (R u32 Z1606 32)
  have u40 := (R u104 Z2030 104)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u54 := (R u118 Z2753 118)
  have u60 := (R u124 Z3071 124)
  have u63 := Z3230
  have u127 := Z3231
  have u31 := (R u63 (R u32 (R u15 Z1563 15) 32) 63)
  have good : Claims4 f s31317 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3827,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R Z885 u22 22) u26 26),(R Z5055 u76 76),(R (R Z885 u22 22) u26 26),(R (R Z885 u22 22) u26 26)⟩,⟨(R u104 Z2010 104),Z6098,(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R (R Z2989 u26 26) u60 60),(R Z6800 u88 88),(R (R Z2989 u26 26) u60 60),(R (R Z2989 u26 26) u60 60)⟩⟩,⟨⟨Z165,Z4174,Z165,Z165⟩,⟨(R Z1046 u22 22),(R Z5269 u100 100),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨(R u108 Z2223 108),Z6242,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R Z3199 u54 54),(R Z7054 u88 88),(R Z3199 u54 54),(R Z3199 u54 54)⟩⟩,⟨⟨Z406,(R Z4576 u100 100),Z406,Z406⟩,⟨Z1357,Z5635,Z1357,Z1357⟩,⟨(R u113 Z2526 113),Z6411,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3375,(R (R Z7289 u46 46) u82 82),Z3375,Z3375⟩⟩,⟨⟨Z671,(R Z4839 u100 100),Z671,Z671⟩,⟨Z1712,(R Z5975 u88 88),Z1712,Z1712⟩,⟨(R Z2724 u54 54),Z6599,(R Z2724 u54 54),(R Z2724 u54 54)⟩,⟨Z3637,Z7644,Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3875,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z951,Z5099,Z951,Z951⟩,⟨Z2099,Z6132,Z2099,Z2099⟩,⟨Z3018,(R (R Z6835 u46 46) u94 94),Z3018,Z3018⟩⟩,⟨⟨(R u65 Z226 65),Z4238,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R Z1150 u31 31),Z5299,(R Z1150 u31 31),(R Z1150 u31 31)⟩,⟨Z2339,(R Z6280 u46 46),Z2339,Z2339⟩,⟨(R u63 Z3235 63),Z7115,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R Z480 u26 26),Z4680,(R Z480 u26 26),(R Z480 u26 26)⟩,⟨(R u32 Z1411 32),Z5694,(R u32 Z1411 32),(R u32 Z1411 32)⟩,⟨(R u49 Z2544 49),Z6463,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3451,Z7353,Z3451,Z3451⟩⟩,⟨⟨(R Z721 u94 94),Z4902,(R Z721 u94 94),(R Z721 u94 94)⟩,⟨Z1787,Z6006,Z1787,Z1787⟩,⟨(R u118 (R u86 Z2797 86) 118),Z6664,(R u118 (R u86 Z2797 86) 118),(R u118 (R u86 Z2797 86) 118)⟩,⟨Z3665,(R Z7689 u94 94),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4004,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z974,Z5168,Z974,Z974⟩,⟨Z2144,(R Z6170 u82 82),Z2144,Z2144⟩,⟨(R u124 (R u108 Z3105 108) 124),(R Z6884 u82 82),(R u124 (R u108 Z3105 108) 124),(R u124 (R u108 Z3105 108) 124)⟩⟩,⟨⟨(R u86 Z290 86),Z4342,(R u86 Z290 86),(R u86 Z290 86)⟩,⟨(R u32 Z1199 32),Z5447,(R u32 Z1199 32),(R u32 Z1199 32)⟩,⟨Z2390,(R Z6334 u46 46),Z2390,Z2390⟩,⟨(R u127 Z3259 127),(R Z7159 u46 46),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u15 Z531 15),(R Z4743 u76 76),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1492,Z5817,Z1492,Z1492⟩,⟨(R u49 Z2608 49),(R Z6531 u94 94),(R u49 Z2608 49),(R u49 Z2608 49)⟩,⟨Z3506,(R (R Z7490 u88 88) u94 94),Z3506,Z3506⟩⟩,⟨⟨(R u79 Z747 79),(R Z4933 u76 76),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1834,(R Z6035 u82 82),Z1834,Z1834⟩,⟨(R u127 Z2850 127),Z6722,(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3710,Z7756,Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4092 u76 76),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z990,Z5221,Z990,Z990⟩,⟨(R u108 Z2175 108),(R Z6202 u82 82),(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨(R u63 Z3128 63),Z6973,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z354,Z4452,Z354,Z354⟩,⟨(R u90 Z1268 90),Z5495,(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨(R (R (R Z2475 u40 40) u44 44) u46 46),(R Z6370 u88 88),(R (R (R Z2475 u40 40) u44 44) u46 46),(R (R (R Z2475 u40 40) u44 44) u46 46)⟩,⟨(R u127 Z3298 127),(R (R Z7227 u82 82) u94 94),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨Z618,(R Z4774 u100 100),Z618,Z618⟩,⟨(R u32 Z1623 32),Z5857,(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨Z2666,Z6566,Z2666,Z2666⟩,⟨Z3572,(R Z7530 u88 88),Z3572,Z3572⟩⟩,⟨⟨(R u32 (R u15 Z764 15) 32),(R Z4995 u76 76),(R u32 (R u15 Z764 15) 32),(R u32 (R u15 Z764 15) 32)⟩,⟨(R Z1918 u102 102),Z6062,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u49 Z2921 49),(R Z6755 u82 82),(R u49 Z2921 49),(R u49 Z2921 49)⟩,Z3762⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3831,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R (R Z889 u22 22) u26 26),(R Z5063 u100 100),(R (R Z889 u22 22) u26 26),(R (R Z889 u22 22) u26 26)⟩,⟨(R u104 Z2066 104),(R Z6104 u82 82),(R u104 Z2066 104),(R u104 Z2066 104)⟩,⟨(R u124 Z2994 124),Z6812,(R u124 Z2994 124),(R u124 Z2994 124)⟩⟩,⟨⟨(R (R Z189 u76 76) u100 100),Z4194,(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨(R u86 Z1053 86),(R Z5274 u100 100),(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨(R u124 (R u108 Z2271 108) 124),(R Z6250 u94 94),(R u124 (R u108 Z2271 108) 124),(R u124 (R u108 Z2271 108) 124)⟩,⟨(R (R Z3203 u46 46) u54 54),(R Z7071 u94 94),(R (R Z3203 u46 46) u54 54),(R (R Z3203 u46 46) u54 54)⟩⟩,⟨⟨(R u65 Z434 65),Z4624,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1369,Z5647,Z1369,Z1369⟩,⟨(R u113 Z2530 113),Z6426,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3397,(R Z7308 u88 88),Z3397,Z3397⟩⟩,⟨⟨(R Z694 u46 46),(R Z4862 u100 100),(R Z694 u46 46),(R Z694 u46 46)⟩,⟨(R u38 Z1730 38),Z5982,(R u38 Z1730 38),(R u38 Z1730 38)⟩,⟨(R u118 (R u113 Z2733 113) 118),(R Z6615 u46 46),(R u118 (R u113 Z2733 113) 118),(R u118 (R u113 Z2733 113) 118)⟩,⟨Z3644,Z7651,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3880,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z961,Z5120,Z961,Z961⟩,⟨Z2108,Z6138,Z2108,Z2108⟩,⟨(R u127 (R u124 Z3045 124) 127),Z6842,(R u127 (R u124 Z3045 124) 127),(R u127 (R u124 Z3045 124) 127)⟩⟩,⟨⟨(R u65 Z237 65),Z4250,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R Z1155 u31 31),Z5307,(R Z1155 u31 31),(R Z1155 u31 31)⟩,⟨Z2343,Z6290,Z2343,Z2343⟩,⟨(R u63 Z3244 63),(R Z7120 u94 94),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R Z485 u26 26),Z4696,(R Z485 u26 26),(R Z485 u26 26)⟩,⟨(R u124 (R u90 Z1435 90) 124),(R Z5767 u100 100),(R u124 (R u90 Z1435 90) 124),(R u124 (R u90 Z1435 90) 124)⟩,⟨(R u49 Z2551 49),(R Z6479 u46 46),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3460,Z7367,Z3460,Z3460⟩⟩,⟨⟨(R u15 Z728 15),(R Z4914 u76 76),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1808,(R Z6015 u46 46),Z1808,Z1808⟩,⟨(R u63 Z2811 63),(R Z6691 u46 46),(R u63 Z2811 63),(R u63 Z2811 63)⟩,⟨Z3682,(R (R Z7701 u46 46) u94 94),Z3682,Z3682⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4028,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z978,Z5179,Z978,Z978⟩,⟨(R (R Z2159 u44 44) u46 46),(R (R Z6179 u82 82) u88 88),(R (R Z2159 u44 44) u46 46),(R (R Z2159 u44 44) u46 46)⟩,⟨(R u124 (R u108 Z3109 108) 124),Z6891,(R u124 (R u108 Z3109 108) 124),(R u124 (R u108 Z3109 108) 124)⟩⟩,⟨⟨(R u15 Z309 15),Z4352,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R Z1205 u22 22),(R Z5465 u100 100),(R Z1205 u22 22),(R Z1205 u22 22)⟩,⟨(R Z2398 u102 102),(R Z6350 u88 88),(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨Z3264,(R (R Z7174 u82 82) u88 88),Z3264,Z3264⟩⟩,⟨⟨(R u79 Z556 79),(R Z4747 u76 76),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R Z1496 u94 94),Z5824,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u113 Z2623 113),Z6538,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3522,(R Z7504 u88 88),Z3522,Z3522⟩⟩,⟨⟨(R u79 Z751 79),(R (R Z4956 u76 76) u100 100),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1871,Z6040,Z1871,Z1871⟩,⟨(R (R Z2880 u40 40) u54 54),Z6736,(R (R Z2880 u40 40) u54 54),(R (R Z2880 u40 40) u54 54)⟩,⟨Z3722,(R Z7772 u46 46),Z3722,Z3722⟩⟩⟩,⟨⟨⟨Z139,(R Z4108 u76 76),Z139,Z139⟩,⟨Z1006,Z5240,Z1006,Z1006⟩,⟨Z2179,(R Z6211 u82 82),Z2179,Z2179⟩,⟨(R u127 Z3151 127),(R Z6997 u46 46),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R Z376 u40 40),Z4468,(R Z376 u40 40),(R Z376 u40 40)⟩,⟨(R u90 Z1317 90),Z5505,(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨(R u108 (R u104 Z2491 104) 108),(R Z6379 u88 88),(R u108 (R u104 Z2491 104) 108),(R u108 (R u104 Z2491 104) 108)⟩,⟨Z3323,(R Z7235 u82 82),Z3323,Z3323⟩⟩,⟨⟨(R u15 Z630 15),Z4783,(R u15 Z630 15),(R u15 Z630 15)⟩,⟨(R u32 (R Z1629 u31 31) 32),Z5954,(R u32 (R Z1629 u31 31) 32),(R u32 (R Z1629 u31 31) 32)⟩,⟨(R Z2671 u60 60),Z6571,(R Z2671 u60 60),(R Z2671 u60 60)⟩,⟨Z3591,(R (R Z7553 u46 46) u88 88),Z3591,Z3591⟩⟩,⟨⟨(R u32 (R u15 Z768 15) 32),(R (R Z5017 u76 76) u100 100),(R u32 (R u15 Z768 15) 32),(R u32 (R u15 Z768 15) 32)⟩,⟨Z1923,Z6067,Z1923,Z1923⟩,⟨(R u113 Z2946 113),(R Z6765 u88 88),(R u113 Z2946 113),(R u113 Z2946 113)⟩,Z3767⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3848,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z935,Z5069,Z935,Z935⟩,⟨(R u104 (R (R Z2079 u100 100) u102 102) 104),(R Z6114 u88 88),(R u104 (R (R Z2079 u100 100) u102 102) 104),(R u104 (R (R Z2079 u100 100) u102 102) 104)⟩,⟨(R u124 Z3002 124),Z6819,(R u124 Z3002 124),(R u124 Z3002 124)⟩⟩,⟨⟨(R (R Z193 u76 76) u100 100),Z4206,(R (R Z193 u76 76) u100 100),(R (R Z193 u76 76) u100 100)⟩,⟨Z1075,Z5288,Z1075,Z1075⟩,⟨Z2295,Z6256,Z2295,Z2295⟩,⟨(R u118 Z3214 118),(R Z7089 u88 88),(R u118 Z3214 118),(R u118 Z3214 118)⟩⟩,⟨⟨(R u65 Z446 65),Z4640,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1388,(R Z5668 u100 100),Z1388,Z1388⟩,⟨(R u113 Z2534 113),Z6440,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3418,(R Z7312 u88 88),Z3418,Z3418⟩⟩,⟨⟨Z706,(R Z4867 u100 100),Z706,Z706⟩,⟨(R (R Z1761 u100 100) u102 102),Z5991,(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨(R u113 Z2744 113),Z6620,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3651,Z7657,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z3934 u100 100),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z965,Z5131,Z965,Z965⟩,⟨Z2122,Z6148,Z2122,Z2122⟩,⟨(R u127 Z3056 127),(R Z6852 u46 46),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u38 Z251 38),Z4321,(R u38 Z251 38),(R u38 Z251 38)⟩,⟨(R Z1176 u88 88),(R Z5433 u100 100),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2375,(R Z6295 u88 88),Z2375,Z2375⟩,⟨(R u127 Z3250 127),Z7128,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u90 Z502 90),Z4718,(R u90 Z502 90),(R u90 Z502 90)⟩,⟨Z1455,(R Z5775 u100 100),Z1455,Z1455⟩,⟨(R u118 (R u113 Z2572 113) 118),Z6492,(R u118 (R u113 Z2572 113) 118),(R u118 (R u113 Z2572 113) 118)⟩,⟨Z3489,Z7387,Z3489,Z3489⟩⟩,⟨⟨(R u15 Z735 15),(R Z4922 u76 76),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R Z1812 u100 100),Z6020,(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u63 Z2826 63),(R Z6700 u46 46),(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3688,(R (R Z7729 u46 46) u94 94),Z3688,Z3688⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4048,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z982,Z5209,Z982,Z982⟩,⟨(R u108 Z2165 108),(R Z6186 u82 82),(R u108 Z2165 108),(R u108 Z2165 108)⟩,⟨(R u124 (R u108 Z3113 108) 124),(R Z6907 u82 82),(R u124 (R u108 Z3113 108) 124),(R u124 (R u108 Z3113 108) 124)⟩⟩,⟨⟨(R u79 Z334 79),Z4360,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R Z1256 u26 26),(R Z5469 u100 100),(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R (R Z6358 u88 88) u94 94),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 Z3272 63),(R (R Z7184 u46 46) u82 82),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨Z573,Z4753,Z573,Z573⟩,⟨(R u32 Z1504 32),Z5839,(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨(R u113 Z2634 113),Z6547,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3539,(R Z7511 u88 88),Z3539,Z3539⟩⟩,⟨⟨(R u79 Z755 79),(R Z4962 u76 76),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u38 Z1879 38),(R Z6047 u88 88),(R u38 Z1879 38),(R u38 Z1879 38)⟩,⟨(R Z2884 u40 40),Z6742,(R Z2884 u40 40),(R Z2884 u40 40)⟩,⟨Z3738,(R Z7793 u46 46),Z3738,Z3738⟩⟩⟩,⟨⟨⟨Z155,Z4124,Z155,Z155⟩,⟨(R (R Z1019 u82 82) u88 88),Z5244,(R (R Z1019 u82 82) u88 88),(R (R Z1019 u82 82) u88 88)⟩,⟨Z2187,(R (R Z6220 u46 46) u82 82),Z2187,Z2187⟩,⟨(R u127 Z3162 127),(R Z7031 u46 46),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z380,Z4500,Z380,Z380⟩,⟨(R (R u90 (R Z1335 u82 82) 90) u94 94),Z5595,(R (R u90 (R Z1335 u82 82) 90) u94 94),(R (R u90 (R Z1335 u82 82) 90) u94 94)⟩,⟨(R u49 Z2509 49),(R (R Z6388 u46 46) u88 88),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3328,(R Z7254 u82 82),Z3328,Z3328⟩⟩,⟨⟨(R u79 Z647 79),Z4806,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5959,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2680,Z6580,Z2680,Z2680⟩,⟨Z3615,Z7588,Z3615,Z3615⟩⟩,⟨⟨(R (R Z810 u76 76) u96 96),(R Z5035 u76 76),(R (R Z810 u76 76) u96 96),(R (R Z810 u76 76) u96 96)⟩,⟨(R (R (R (R u38 Z1950 38) u40 40) u46 46) u54 54),Z6078,(R (R (R (R u38 Z1950 38) u40 40) u46 46) u54 54),(R (R (R (R u38 Z1950 38) u40 40) u46 46) u54 54)⟩,⟨(R u113 Z2955 113),Z6783,(R u113 Z2955 113),(R u113 Z2955 113)⟩,Z3774⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3866,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z941,Z5090,Z941,Z941⟩,⟨Z2083,Z6124,Z2083,Z2083⟩,⟨(R u124 (R u90 Z3006 90) 124),Z6826,(R u124 (R u90 Z3006 90) 124),(R u124 (R u90 Z3006 90) 124)⟩⟩,⟨⟨(R u1 Z213 1),Z4228,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1130,Z5293,Z1130,Z1130⟩,⟨Z2327,Z6270,Z2327,Z2327⟩,⟨(R Z3226 u94 94),Z7109,(R Z3226 u94 94),(R Z3226 u94 94)⟩⟩,⟨⟨(R u65 Z452 65),Z4660,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1393,Z5683,Z1393,Z1393⟩,⟨(R u113 Z2538 113),Z6456,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3434,Z7333,Z3434,Z3434⟩⟩,⟨⟨Z715,Z4888,Z715,Z715⟩,⟨Z1770,Z5996,Z1770,Z1770⟩,⟨(R u118 (R u86 Z2788 86) 118),(R Z6659 u46 46),(R u118 (R u86 Z2788 86) 118),(R u118 (R u86 Z2788 86) 118)⟩,⟨Z3658,Z7677,Z3658,Z3658⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3984,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z970,(R Z5153 u100 100),Z970,Z970⟩,⟨Z2133,Z6159,Z2133,Z2133⟩,⟨(R u127 Z3063 127),Z6873,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u86 Z276 86),(R Z4330 u100 100),(R u86 Z276 86),(R u86 Z276 86)⟩,⟨(R u32 Z1187 32),Z5439,(R u32 Z1187 32),(R u32 Z1187 32)⟩,⟨Z2381,Z6318,Z2381,Z2381⟩,⟨(R u127 Z3254 127),(R Z7141 u46 46),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R Z507 u76 76),(R Z4736 u76 76),(R Z507 u76 76),(R Z507 u76 76)⟩,⟨(R Z1470 u31 31),(R Z5780 u100 100),(R Z1470 u31 31),(R Z1470 u31 31)⟩,⟨(R u49 Z2595 49),(R Z6500 u94 94),(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3496,Z7444,Z3496,Z3496⟩⟩,⟨⟨(R u79 Z743 79),(R Z4929 u76 76),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1817,Z6030,Z1817,Z1817⟩,⟨(R u127 Z2841 127),Z6713,(R u127 Z2841 127),(R u127 Z2841 127)⟩,⟨Z3703,Z7738,Z3703,Z3703⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4064 u76 76),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z986,Z5215,Z986,Z986⟩,⟨Z2169,(R Z6195 u82 82),Z2169,Z2169⟩,⟨(R u124 (R u108 Z3117 108) 124),(R Z6947 u88 88),(R u124 (R u108 Z3117 108) 124),(R u124 (R u108 Z3117 108) 124)⟩⟩,⟨⟨(R u79 Z343 79),(R Z4432 u100 100),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u90 Z1262 90),Z5488,(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6364 u88 88),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3292 127),(R (R Z7205 u82 82) u88 88),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R Z588 u44 44),Z4761,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5847,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2647,(R Z6556 u46 46),Z2647,Z2647⟩,⟨Z3553,(R Z7522 u88 88),Z3553,Z3553⟩⟩,⟨⟨(R u15 Z760 15),(R Z4984 u76 76),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1891,Z6054,Z1891,Z1891⟩,⟨(R u118 (R u104 Z2897 104) 118),(R Z6748 u82 82),(R u118 (R u104 Z2897 104) 118),(R u118 (R u104 Z2897 104) 118)⟩,⟨Z3758,(R Z7837 u46 46),Z3758,Z3758⟩⟩⟩,⟨⟨⟨Z160,Z4142,Z160,Z160⟩,⟨Z1023,Z5251,Z1023,Z1023⟩,⟨(R Z2214 u44 44),(R Z6231 u82 82),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u127 Z3166 127),(R (R Z7042 u82 82) u94 94),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u104 Z392 104),(R Z4564 u100 100),(R u104 Z392 104),(R u104 Z392 104)⟩,⟨(R (R u90 (R Z1339 u82 82) 90) u94 94),(R Z5614 u100 100),(R (R u90 (R Z1339 u82 82) 90) u94 94),(R (R u90 (R Z1339 u82 82) 90) u94 94)⟩,⟨(R u49 Z2515 49),(R Z6399 u88 88),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3355,(R (R Z7268 u46 46) u82 82),Z3355,Z3355⟩⟩,⟨⟨(R u79 Z658 79),Z4812,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5966,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u124 Z2691 124),Z6590,(R u124 Z2691 124),(R u124 Z2691 124)⟩,⟨Z3619,(R Z7634 u94 94),Z3619,Z3619⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z5043 u76 76),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u104 Z2004 104),(R Z6088 u46 46),(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨Z2965,(R Z6794 u88 88),Z2965,Z2965⟩,Z3800⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3828,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R (R Z886 u22 22) u26 26),Z5058,(R (R Z886 u22 22) u26 26),(R (R Z886 u22 22) u26 26)⟩,⟨Z2029,Z6099,Z2029,Z2029⟩,⟨(R Z2990 u26 26),(R (R Z6802 u46 46) u88 88),(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨Z173,Z4176,Z173,Z173⟩,⟨(R Z1048 u22 22),(R Z5270 u100 100),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨(R u108 Z2224 108),Z6244,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R Z3200 u46 46),Z7056,(R Z3200 u46 46),(R Z3200 u46 46)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4578 u100 100),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R Z1362 u31 31),Z5637,(R Z1362 u31 31),(R Z1362 u31 31)⟩,⟨(R u113 Z2527 113),Z6412,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3378,(R Z7291 u82 82),Z3378,Z3378⟩⟩,⟨⟨Z688,Z4846,Z688,Z688⟩,⟨(R u38 Z1723 38),(R Z5976 u88 88),(R u38 Z1723 38),(R u38 Z1723 38)⟩,⟨(R u118 (R u113 Z2727 113) 118),Z6600,(R u118 (R u113 Z2727 113) 118),(R u118 (R u113 Z2727 113) 118)⟩,⟨Z3639,Z7646,Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3876,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z952,Z5101,Z952,Z952⟩,⟨Z2104,Z6134,Z2104,Z2104⟩,⟨(R u63 Z3030 63),(R Z6836 u94 94),(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩,⟨⟨(R u65 Z227 65),Z4240,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R Z1151 u31 31),Z5300,(R Z1151 u31 31),(R Z1151 u31 31)⟩,⟨Z2340,Z6282,Z2340,Z2340⟩,⟨(R u63 Z3237 63),Z7117,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R Z482 u26 26),Z4684,(R Z482 u26 26),(R Z482 u26 26)⟩,⟨(R u90 Z1422 90),Z5704,(R u90 Z1422 90),(R u90 Z1422 90)⟩,⟨(R u49 Z2545 49),Z6470,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3452,(R Z7358 u46 46),Z3452,Z3452⟩⟩,⟨⟨(R Z722 u94 94),(R Z4904 u76 76),(R Z722 u94 94),(R Z722 u94 94)⟩,⟨Z1788,Z6007,Z1788,Z1788⟩,⟨(R u118 (R Z2800 u102 102) 118),Z6670,(R u118 (R Z2800 u102 102) 118),(R u118 (R Z2800 u102 102) 118)⟩,⟨Z3670,(R (R Z7693 u46 46) u94 94),Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4012 u100 100),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z975,Z5174,Z975,Z975⟩,⟨Z2145,(R Z6172 u82 82),Z2145,Z2145⟩,⟨(R u124 Z3106 124),(R Z6887 u88 88),(R u124 Z3106 124),(R u124 Z3106 124)⟩⟩,⟨⟨(R Z295 u102 102),Z4344,(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R u32 Z1200 32),Z5450,(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨Z2393,Z6338,Z2393,Z2393⟩,⟨(R u127 Z3260 127),(R Z7167 u46 46),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u79 Z550 79),(R Z4744 u76 76),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1493,Z5819,Z1493,Z1493⟩,⟨(R u49 Z2610 49),Z6534,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3510,(R (R Z7501 u88 88) u94 94),Z3510,Z3510⟩⟩,⟨⟨(R u79 Z748 79),(R Z4934 u76 76),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R (R Z1840 u40 40) u44 44),(R Z6036 u82 82),(R (R Z1840 u40 40) u44 44),(R (R Z1840 u40 40) u44 44)⟩,⟨(R u127 Z2852 127),(R Z6727 u46 46),(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3716,(R Z7763 u46 46),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4096 u76 76),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z995,Z5235,Z995,Z995⟩,⟨(R u108 Z2176 108),(R Z6203 u82 82),(R u108 Z2176 108),(R u108 Z2176 108)⟩,⟨(R u63 Z3137 63),(R Z6978 u46 46),(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨Z359,Z4456,Z359,Z359⟩,⟨Z1273,Z5496,Z1273,Z1273⟩,⟨(R (R Z2477 u44 44) u46 46),(R Z6371 u88 88),(R (R Z2477 u44 44) u46 46),(R (R Z2477 u44 44) u46 46)⟩,⟨Z3317,(R Z7228 u82 82),Z3317,Z3317⟩⟩,⟨⟨(R u15 Z620 15),Z4777,(R u15 Z620 15),(R u15 Z620 15)⟩,⟨(R u32 Z1624 32),Z5859,(R u32 Z1624 32),(R u32 Z1624 32)⟩,⟨(R Z2668 u60 60),Z6567,(R Z2668 u60 60),(R Z2668 u60 60)⟩,⟨Z3575,(R (R Z7535 u46 46) u88 88),Z3575,Z3575⟩⟩,⟨⟨(R u15 Z765 15),(R Z4999 u76 76),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R Z1919 u102 102),Z6063,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u49 Z2932 49),(R Z6756 u82 82),(R u49 Z2932 49),(R u49 Z2932 49)⟩,Z3763⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3832,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z917,Z5065,Z917,Z917⟩,⟨(R u104 Z2076 104),Z6106,(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨(R u124 (R u90 Z2995 90) 124),(R Z6814 u46 46),(R u124 (R u90 Z2995 90) 124),(R u124 (R u90 Z2995 90) 124)⟩⟩,⟨⟨(R Z190 u100 100),Z4196,(R Z190 u100 100),(R Z190 u100 100)⟩,⟨(R u86 Z1057 86),(R Z5276 u100 100),(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨(R u124 (R u108 Z2274 108) 124),(R Z6252 u94 94),(R u124 (R u108 Z2274 108) 124),(R u124 (R u108 Z2274 108) 124)⟩,⟨(R u118 Z3208 118),(R Z7083 u88 88),(R u118 Z3208 118),(R u118 Z3208 118)⟩⟩,⟨⟨(R u65 Z437 65),Z4628,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1375,Z5649,Z1375,Z1375⟩,⟨(R u113 Z2531 113),(R Z6435 u46 46),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3399,(R (R Z7309 u88 88) u94 94),Z3399,Z3399⟩⟩,⟨⟨(R Z695 u46 46),(R Z4863 u100 100),(R Z695 u46 46),(R Z695 u46 46)⟩,⟨Z1736,Z5984,Z1736,Z1736⟩,⟨(R u113 Z2738 113),(R Z6616 u46 46),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3645,Z7652,Z3645,Z3645⟩⟩⟩,⟨⟨⟨Z35,Z3881,Z35,Z35⟩,⟨Z962,Z5123,Z962,Z962⟩,⟨Z2109,Z6139,Z2109,Z2109⟩,⟨(R u127 (R u124 Z3049 124) 127),(R Z6844 u46 46),(R u127 (R u124 Z3049 124) 127),(R u127 (R u124 Z3049 124) 127)⟩⟩,⟨⟨(R u65 Z238 65),Z4252,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1167,Z5309,Z1167,Z1167⟩,⟨Z2344,Z6291,Z2344,Z2344⟩,⟨(R u63 (R Z3247 u31 31) 63),(R Z7122 u94 94),(R u63 (R Z3247 u31 31) 63),(R u63 (R Z3247 u31 31) 63)⟩⟩,⟨⟨(R u90 Z491 90),Z4700,(R u90 Z491 90),(R u90 Z491 90)⟩,⟨Z1447,(R Z5770 u100 100),Z1447,Z1447⟩,⟨(R u118 (R u113 Z2568 113) 118),Z6482,(R u118 (R u113 Z2568 113) 118),(R u118 (R u113 Z2568 113) 118)⟩,⟨Z3465,Z7374,Z3465,Z3465⟩⟩,⟨⟨(R u15 Z730 15),(R Z4917 u76 76),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1809,(R Z6016 u46 46),Z1809,Z1809⟩,⟨(R u63 Z2814 63),(R Z6692 u46 46),(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3683,(R Z7702 u94 94),Z3683,Z3683⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4032,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z979,Z5183,Z979,Z979⟩,⟨(R (R Z2162 u44 44) u46 46),(R Z6182 u82 82),(R (R Z2162 u44 44) u46 46),(R (R Z2162 u44 44) u46 46)⟩,⟨(R u124 Z3110 124),Z6900,(R u124 Z3110 124),(R u124 Z3110 124)⟩⟩,⟨⟨(R u15 Z320 15),Z4354,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1235,(R Z5466 u100 100),Z1235,Z1235⟩,⟨(R Z2399 u102 102),(R Z6352 u88 88),(R Z2399 u102 102),(R Z2399 u102 102)⟩,⟨(R u63 Z3266 63),(R Z7176 u82 82),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u79 Z557 79),(R Z4748 u76 76),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R Z1497 u94 94),Z5827,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u113 Z2624 113),Z6539,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3524,(R Z7506 u88 88),Z3524,Z3524⟩⟩,⟨⟨(R u79 Z752 79),(R Z4959 u76 76),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u38 Z1873 38),Z6042,(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨(R Z2881 u54 54),(R Z6737 u94 94),(R Z2881 u54 54),(R Z2881 u54 54)⟩,⟨Z3733,Z7773,Z3733,Z3733⟩⟩⟩,⟨⟨⟨Z141,(R Z4112 u76 76),Z141,Z141⟩,⟨Z1016,Z5241,Z1016,Z1016⟩,⟨Z2180,(R Z6212 u82 82),Z2180,Z2180⟩,⟨(R u127 Z3152 127),Z6998,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R Z377 u40 40),(R Z4476 u100 100),(R Z377 u40 40),(R Z377 u40 40)⟩,⟨(R u90 Z1318 90),Z5507,(R u90 Z1318 90),(R u90 Z1318 90)⟩,⟨(R u104 Z2494 104),(R Z6380 u88 88),(R u104 Z2494 104),(R u104 Z2494 104)⟩,⟨Z3324,(R (R (R Z7244 u46 46) u82 82) u94 94),Z3324,Z3324⟩⟩,⟨⟨(R u15 Z634 15),Z4800,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u32 (R Z1630 u31 31) 32),Z5955,(R u32 (R Z1630 u31 31) 32),(R u32 (R Z1630 u31 31) 32)⟩,⟨(R Z2672 u60 60),Z6572,(R Z2672 u60 60),(R Z2672 u60 60)⟩,⟨Z3595,(R Z7556 u88 88),Z3595,Z3595⟩⟩,⟨⟨(R u79 Z786 79),(R (R Z5018 u76 76) u100 100),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u38 Z1931 38),Z6068,(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨(R u113 Z2947 113),Z6767,(R u113 Z2947 113),(R u113 Z2947 113)⟩,Z3769⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3849,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z938,Z5070,Z938,Z938⟩,⟨(R u104 (R Z2080 u102 102) 104),(R Z6116 u88 88),(R u104 (R Z2080 u102 102) 104),(R u104 (R Z2080 u102 102) 104)⟩,⟨(R u124 Z3003 124),Z6820,(R u124 Z3003 124),(R u124 Z3003 124)⟩⟩,⟨⟨Z194,Z4208,Z194,Z194⟩,⟨(R u118 (R u86 Z1112 86) 118),Z5289,(R u118 (R u86 Z1112 86) 118),(R u118 (R u86 Z1112 86) 118)⟩,⟨(R Z2318 u46 46),Z6258,(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨Z3215,(R (R Z7091 u46 46) u88 88),Z3215,Z3215⟩⟩,⟨⟨(R u65 Z447 65),Z4648,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1389,(R Z5669 u100 100),Z1389,Z1389⟩,⟨(R u113 Z2535 113),(R Z6450 u94 94),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3420,(R Z7317 u88 88),Z3420,Z3420⟩⟩,⟨⟨Z708,Z4883,Z708,Z708⟩,⟨(R Z1762 u100 100),Z5992,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u113 Z2745 113),Z6626,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3652,Z7659,Z3652,Z3652⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3962,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z966,Z5134,Z966,Z966⟩,⟨Z2128,(R Z6155 u46 46),Z2128,Z2128⟩,⟨(R u127 Z3057 127),Z6855,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u38 Z256 38),Z4322,(R u38 Z256 38),(R u38 Z256 38)⟩,⟨(R Z1177 u88 88),Z5436,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2377,Z6310,Z2377,Z2377⟩,⟨(R u127 Z3251 127),(R Z7133 u46 46),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z503,Z4720,Z503,Z503⟩,⟨Z1456,(R Z5776 u100 100),Z1456,Z1456⟩,⟨(R u118 (R u113 Z2573 113) 118),(R Z6494 u94 94),(R u118 (R u113 Z2573 113) 118),(R u118 (R u113 Z2573 113) 118)⟩,⟨Z3491,Z7396,Z3491,Z3491⟩⟩,⟨⟨(R u15 Z739 15),(R Z4924 u76 76),(R u15 Z739 15),(R u15 Z739 15)⟩,⟨(R Z1813 u100 100),Z6026,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u127 Z2834 127),Z6706,(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3697,Z7733,Z3697,Z3697⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4052 u76 76),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z983,Z5210,Z983,Z983⟩,⟨(R u108 Z2166 108),(R (R Z6190 u82 82) u94 94),(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨(R u124 (R u108 Z3114 108) 124),(R (R Z6913 u46 46) u82 82),(R u124 (R u108 Z3114 108) 124),(R u124 (R u108 Z3114 108) 124)⟩⟩,⟨⟨(R u79 Z335 79),Z4366,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R Z1257 u26 26),(R Z5470 u100 100),(R Z1257 u26 26),(R Z1257 u26 26)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R (R Z6359 u88 88) u94 94),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u63 (R u32 Z3273 32) 63),(R Z7185 u82 82),(R u63 (R u32 Z3273 32) 63),(R u63 (R u32 Z3273 32) 63)⟩⟩,⟨⟨Z579,Z4755,Z579,Z579⟩,⟨Z1510,Z5840,Z1510,Z1510⟩,⟨(R u113 Z2635 113),Z6548,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3540,(R (R Z7512 u88 88) u94 94),Z3540,Z3540⟩⟩,⟨⟨(R u79 Z757 79),(R Z4963 u76 76),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u38 Z1880 38),(R Z6048 u88 88),(R u38 Z1880 38),(R u38 Z1880 38)⟩,⟨(R (R Z2885 u40 40) u54 54),(R Z6744 u46 46),(R (R Z2885 u40 40) u54 54),(R (R Z2885 u40 40) u54 54)⟩,⟨Z3739,Z7795,Z3739,Z3739⟩⟩⟩,⟨⟨⟨Z156,Z4130,Z156,Z156⟩,⟨(R Z1020 u82 82),Z5246,(R Z1020 u82 82),(R Z1020 u82 82)⟩,⟨Z2189,(R Z6222 u82 82),Z2189,Z2189⟩,⟨(R u127 Z3163 127),(R Z7033 u46 46),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u104 Z383 104),Z4504,(R u104 Z383 104),(R u104 Z383 104)⟩,⟨(R (R u90 (R Z1336 u82 82) 90) u94 94),(R Z5610 u100 100),(R (R u90 (R Z1336 u82 82) 90) u94 94),(R (R u90 (R Z1336 u82 82) 90) u94 94)⟩,⟨(R u49 Z2510 49),(R Z6390 u88 88),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3335,(R Z7256 u82 82),Z3335,Z3335⟩⟩,⟨⟨(R u79 Z648 79),Z4807,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5960,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u124 Z2682 124),(R Z6586 u46 46),(R u124 Z2682 124),(R u124 Z2682 124)⟩,⟨Z3616,(R Z7627 u46 46),Z3616,Z3616⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z5038 u76 76),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1977,Z6079,Z1977,Z1977⟩,⟨(R u113 Z2956 113),Z6784,(R u113 Z2956 113),(R u113 Z2956 113)⟩,Z3793⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3868,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z948,(R Z5092 u100 100),Z948,Z948⟩,⟨Z2084,(R Z6126 u94 94),Z2084,Z2084⟩,⟨(R u124 (R u90 Z3007 90) 124),Z6828,(R u124 (R u90 Z3007 90) 124),(R u124 (R u90 Z3007 90) 124)⟩⟩,⟨⟨Z218,Z4232,Z218,Z218⟩,⟨Z1132,Z5294,Z1132,Z1132⟩,⟨Z2328,Z6272,Z2328,Z2328⟩,⟨(R u63 Z3232 63),Z7110,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z459,Z4663,Z459,Z459⟩,⟨Z1394,Z5689,Z1394,Z1394⟩,⟨(R u113 Z2540 113),Z6458,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3436,Z7334,Z3436,Z3436⟩⟩,⟨⟨(R Z718 u94 94),Z4890,(R Z718 u94 94),(R Z718 u94 94)⟩,⟨Z1773,Z5998,Z1773,Z1773⟩,⟨(R u118 Z2790 118),(R Z6660 u46 46),(R u118 Z2790 118),(R u118 Z2790 118)⟩,⟨Z3660,(R Z7682 u46 46),Z3660,Z3660⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3990,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z971,(R Z5154 u100 100),Z971,Z971⟩,⟨Z2134,Z6160,Z2134,Z2134⟩,⟨(R u124 Z3099 124),(R Z6878 u46 46),(R u124 Z3099 124),(R u124 Z3099 124)⟩⟩,⟨⟨(R u86 Z281 86),(R Z4332 u100 100),(R u86 Z281 86),(R u86 Z281 86)⟩,⟨(R u32 Z1190 32),Z5440,(R u32 Z1190 32),(R u32 Z1190 32)⟩,⟨Z2384,Z6319,Z2384,Z2384⟩,⟨(R u127 Z3256 127),Z7142,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z512,(R Z4738 u76 76),Z512,Z512⟩,⟨(R Z1471 u31 31),(R Z5783 u100 100),(R Z1471 u31 31),(R Z1471 u31 31)⟩,⟨(R u49 Z2597 49),(R (R Z6519 u46 46) u94 94),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3498,(R Z7449 u46 46),Z3498,Z3498⟩⟩,⟨⟨(R u79 Z744 79),(R Z4930 u76 76),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1821,Z6031,Z1821,Z1821⟩,⟨(R u127 Z2846 127),(R Z6714 u82 82),(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3704,Z7740,Z3704,Z3704⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4072 u76 76),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z987,Z5216,Z987,Z987⟩,⟨Z2172,(R Z6196 u82 82),Z2172,Z2172⟩,⟨(R u124 Z3119 124),(R (R Z6955 u46 46) u88 88),(R u124 Z3119 124),(R u124 Z3119 124)⟩⟩,⟨⟨(R u79 Z344 79),Z4440,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R u90 Z1264 90),Z5490,(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6366 u88 88),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3293 127),(R (R (R Z7211 u46 46) u82 82) u88 88),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R Z589 u44 44),Z4769,(R Z589 u44 44),(R Z589 u44 44)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5849,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z2653,Z6558,Z2653,Z2653⟩,⟨Z3555,(R Z7525 u88 88),Z3555,Z3555⟩⟩,⟨⟨(R u32 (R u15 Z761 15) 32),(R Z4987 u76 76),(R u32 (R u15 Z761 15) 32),(R u32 (R u15 Z761 15) 32)⟩,⟨Z1897,Z6055,Z1897,Z1897⟩,⟨(R u118 (R u104 Z2899 104) 118),(R (R Z6750 u82 82) u88 88),(R u118 (R u104 Z2899 104) 118),(R u118 (R u104 Z2899 104) 118)⟩,⟨Z3759,(R Z7839 u46 46),Z3759,Z3759⟩⟩⟩,⟨⟨⟨Z161,(R Z4152 u100 100),Z161,Z161⟩,⟨Z1043,Z5254,Z1043,Z1043⟩,⟨(R u108 Z2217 108),(R Z6232 u82 82),(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨Z3175,(R Z7043 u82 82),Z3175,Z3175⟩⟩,⟨⟨(R u104 Z394 104),(R Z4568 u100 100),(R u104 Z394 104),(R u104 Z394 104)⟩,⟨(R (R u90 (R Z1340 u82 82) 90) u94 94),(R Z5616 u100 100),(R (R u90 (R Z1340 u82 82) 90) u94 94),(R (R u90 (R Z1340 u82 82) 90) u94 94)⟩,⟨(R u49 Z2518 49),(R Z6400 u88 88),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3357,(R Z7269 u82 82),Z3357,Z3357⟩⟩,⟨⟨(R u79 Z659 79),Z4826,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5968,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R Z2696 u100 100),Z6591,(R Z2696 u100 100),(R Z2696 u100 100)⟩,⟨Z3620,(R (R Z7639 u46 46) u94 94),Z3620,Z3620⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z5046 u76 76),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u104 Z2006 104),Z6090,(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨Z2971,(R (R Z6795 u88 88) u94 94),Z2971,Z2971⟩,Z3809⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3829,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R Z887 u22 22),Z5060,(R Z887 u22 22),(R Z887 u22 22)⟩,⟨(R u104 Z2064 104),(R Z6102 u82 82),(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨(R (R Z2991 u26 26) u60 60),(R Z6803 u88 88),(R (R Z2991 u26 26) u60 60),(R (R Z2991 u26 26) u60 60)⟩⟩,⟨⟨Z179,Z4180,Z179,Z179⟩,⟨(R u86 Z1051 86),(R Z5272 u100 100),(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨Z2241,Z6246,Z2241,Z2241⟩,⟨(R (R Z3201 u46 46) u54 54),(R Z7057 u94 94),(R (R Z3201 u46 46) u54 54),(R (R Z3201 u46 46) u54 54)⟩⟩,⟨⟨(R u1 Z415 1),(R Z4580 u100 100),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R Z1364 u31 31),Z5639,(R Z1364 u31 31),(R Z1364 u31 31)⟩,⟨(R u113 Z2528 113),Z6416,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3392,(R Z7293 u88 88),Z3392,Z3392⟩⟩,⟨⟨Z692,(R Z4860 u100 100),Z692,Z692⟩,⟨(R u38 Z1724 38),Z5978,(R u38 Z1724 38),(R u38 Z1724 38)⟩,⟨(R u118 (R u113 Z2731 113) 118),Z6607,(R u118 (R u113 Z2731 113) 118),(R u118 (R u113 Z2731 113) 118)⟩,⟨Z3641,(R Z7648 u46 46),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3878,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z953,Z5115,Z953,Z953⟩,⟨Z2105,Z6135,Z2105,Z2105⟩,⟨(R u63 Z3035 63),Z6839,(R u63 Z3035 63),(R u63 Z3035 63)⟩⟩,⟨⟨(R u65 Z232 65),Z4242,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1153 u31 31),Z5302,(R Z1153 u31 31),(R Z1153 u31 31)⟩,⟨Z2341,Z6283,Z2341,Z2341⟩,⟨(R u63 Z3238 63),(R Z7118 u94 94),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R Z483 u26 26),Z4690,(R Z483 u26 26),(R Z483 u26 26)⟩,⟨(R u124 (R u90 Z1424 90) 124),Z5706,(R u124 (R u90 Z1424 90) 124),(R u124 (R u90 Z1424 90) 124)⟩,⟨(R u49 Z2549 49),Z6472,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3456,Z7359,Z3456,Z3456⟩⟩,⟨⟨(R Z723 u94 94),(R Z4906 u76 76),(R Z723 u94 94),(R Z723 u94 94)⟩,⟨Z1789,Z6008,Z1789,Z1789⟩,⟨Z2806,Z6671,Z2806,Z2806⟩,⟨Z3672,(R Z7694 u94 94),Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4020,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z976,Z5175,Z976,Z976⟩,⟨Z2146,(R Z6174 u82 82),Z2146,Z2146⟩,⟨(R u124 (R u108 Z3107 108) 124),Z6889,(R u124 (R u108 Z3107 108) 124),(R u124 (R u108 Z3107 108) 124)⟩⟩,⟨⟨Z300,Z4348,Z300,Z300⟩,⟨Z1201,Z5451,Z1201,Z1201⟩,⟨(R Z2395 u102 102),Z6346,(R Z2395 u102 102),(R Z2395 u102 102)⟩,⟨(R u127 Z3261 127),(R Z7169 u46 46),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u79 Z551 79),(R Z4745 u76 76),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R Z1494 u94 94),Z5820,(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨(R u113 Z2621 113),Z6535,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3517,(R Z7502 u88 88),Z3517,Z3517⟩⟩,⟨⟨(R u79 Z749 79),(R Z4936 u76 76),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R (R Z1843 u40 40) u44 44),Z6038,(R (R Z1843 u40 40) u44 44),(R (R Z1843 u40 40) u44 44)⟩,⟨Z2855,Z6728,Z2855,Z2855⟩,⟨Z3718,(R Z7765 u46 46),Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4098 u76 76),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1004,(R Z5237 u100 100),Z1004,Z1004⟩,⟨(R u108 Z2177 108),(R Z6204 u82 82),(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨(R u63 Z3139 63),Z6979,(R u63 Z3139 63),(R u63 Z3139 63)⟩⟩,⟨⟨Z365,Z4460,Z365,Z365⟩,⟨Z1280,Z5499,Z1280,Z1280⟩,⟨(R (R Z2478 u40 40) u46 46),(R Z6372 u88 88),(R (R Z2478 u40 40) u46 46),(R (R Z2478 u40 40) u46 46)⟩,⟨Z3318,(R Z7229 u82 82),Z3318,Z3318⟩⟩,⟨⟨(R u15 Z621 15),Z4780,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u32 (R Z1627 u31 31) 32),Z5865,(R u32 (R Z1627 u31 31) 32),(R u32 (R Z1627 u31 31) 32)⟩,⟨(R Z2669 u60 60),Z6568,(R Z2669 u60 60),(R Z2669 u60 60)⟩,⟨Z3578,(R Z7536 u88 88),Z3578,Z3578⟩⟩,⟨⟨(R u32 (R u15 Z766 15) 32),(R Z5001 u76 76),(R u32 (R u15 Z766 15) 32),(R u32 (R u15 Z766 15) 32)⟩,⟨(R Z1920 u102 102),Z6064,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u113 Z2940 113),(R (R Z6760 u46 46) u82 82),(R u113 Z2940 113),(R u113 Z2940 113)⟩,Z3764⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3842,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z922,Z5066,Z922,Z922⟩,⟨(R u104 (R (R Z2077 u100 100) u102 102) 104),Z6108,(R u104 (R (R Z2077 u100 100) u102 102) 104),(R u104 (R (R Z2077 u100 100) u102 102) 104)⟩,⟨Z2997,Z6817,Z2997,Z2997⟩⟩,⟨⟨(R (R Z191 u76 76) u100 100),Z4202,(R (R Z191 u76 76) u100 100),(R (R Z191 u76 76) u100 100)⟩,⟨(R u86 Z1058 86),Z5285,(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨(R u124 (R u108 Z2280 108) 124),Z6254,(R u124 (R u108 Z2280 108) 124),(R u124 (R u108 Z2280 108) 124)⟩,⟨Z3209,(R (R Z7084 u88 88) u94 94),Z3209,Z3209⟩⟩,⟨⟨(R u65 Z440 65),Z4632,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1381,Z5651,Z1381,Z1381⟩,⟨(R u113 Z2532 113),(R Z6436 u46 46),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3412,(R Z7310 u88 88),Z3412,Z3412⟩⟩,⟨⟨Z702,(R Z4864 u100 100),Z702,Z702⟩,⟨(R (R Z1759 u100 100) u102 102),(R Z5986 u94 94),(R (R Z1759 u100 100) u102 102),(R (R Z1759 u100 100) u102 102)⟩,⟨(R u113 Z2739 113),Z6618,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3647,Z7654,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3885,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z963,Z5124,Z963,Z963⟩,⟨Z2110,Z6140,Z2110,Z2110⟩,⟨(R u127 (R u124 Z3050 124) 127),Z6847,(R u127 (R u124 Z3050 124) 127),(R u127 (R u124 Z3050 124) 127)⟩⟩,⟨⟨(R u65 Z239 65),Z4318,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1168,Z5311,Z1168,Z1168⟩,⟨Z2345,Z6292,Z2345,Z2345⟩,⟨(R u127 Z3248 127),(R (R Z7124 u46 46) u94 94),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z492,Z4706,Z492,Z492⟩,⟨Z1452,(R Z5771 u100 100),Z1452,Z1452⟩,⟨(R u113 Z2569 113),Z6483,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3467,Z7376,Z3467,Z3467⟩⟩,⟨⟨(R u15 Z731 15),(R Z4918 u76 76),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1810,Z6018,Z1810,Z1810⟩,⟨(R u63 Z2815 63),(R Z6698 u46 46),(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3684,(R (R Z7719 u46 46) u94 94),Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),Z4036,(R Z87 u82 82),(R Z87 u82 82)⟩,⟨Z980,Z5189,Z980,Z980⟩,⟨(R u108 Z2163 108),(R Z6183 u82 82),(R u108 Z2163 108),(R u108 Z2163 108)⟩,⟨(R u124 (R u108 Z3111 108) 124),(R Z6901 u82 82),(R u124 (R u108 Z3111 108) 124),(R u124 (R u108 Z3111 108) 124)⟩⟩,⟨⟨(R u79 Z328 79),Z4356,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1247,(R Z5467 u100 100),Z1247,Z1247⟩,⟨(R Z2400 u102 102),(R Z6354 u88 88),(R Z2400 u102 102),(R Z2400 u102 102)⟩,⟨(R u63 Z3267 63),(R Z7178 u82 82),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R Z562 u76 76),(R Z4750 u76 76),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1499,Z5829,Z1499,Z1499⟩,⟨(R u113 Z2632 113),Z6540,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3525,(R (R Z7508 u46 46) u88 88),Z3525,Z3525⟩⟩,⟨⟨(R u79 Z753 79),(R Z4960 u76 76),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u38 Z1874 38),Z6043,(R u38 Z1874 38),(R u38 Z1874 38)⟩,⟨(R (R Z2882 u40 40) u54 54),Z6738,(R (R Z2882 u40 40) u54 54),(R (R Z2882 u40 40) u54 54)⟩,⟨Z3735,(R Z7783 u46 46),Z3735,Z3735⟩⟩⟩,⟨⟨⟨Z149,(R Z4120 u76 76),Z149,Z149⟩,⟨(R (R Z1017 u82 82) u88 88),Z5242,(R (R Z1017 u82 82) u88 88),(R (R Z1017 u82 82) u88 88)⟩,⟨Z2181,(R (R Z6218 u46 46) u82 82),Z2181,Z2181⟩,⟨(R u127 Z3153 127),Z7006,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R Z378 u40 40),Z4484,(R Z378 u40 40),(R Z378 u40 40)⟩,⟨(R u90 Z1324 90),Z5591,(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨(R u108 (R u104 Z2497 104) 108),(R (R Z6386 u46 46) u88 88),(R u108 (R u104 Z2497 104) 108),(R u108 (R u104 Z2497 104) 108)⟩,⟨Z3325,(R Z7248 u82 82),Z3325,Z3325⟩⟩,⟨⟨(R u79 Z645 79),Z4801,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u32 (R Z1631 u31 31) 32),Z5956,(R u32 (R Z1631 u31 31) 32),(R u32 (R Z1631 u31 31) 32)⟩,⟨(R Z2673 u60 60),Z6578,(R Z2673 u60 60),(R Z2673 u60 60)⟩,⟨Z3613,(R (R Z7561 u46 46) u88 88),Z3613,Z3613⟩⟩,⟨⟨(R u79 Z788 79),(R (R Z5020 u76 76) u100 100),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R (R (R (R u38 Z1945 38) u40 40) u46 46) u54 54),Z6070,(R (R (R (R u38 Z1945 38) u40 40) u46 46) u54 54),(R (R (R (R u38 Z1945 38) u40 40) u46 46) u54 54)⟩,⟨(R u113 Z2952 113),Z6769,(R u113 Z2952 113),(R u113 Z2952 113)⟩,Z3771⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3854,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z939,Z5072,Z939,Z939⟩,⟨(R u104 (R Z2081 u100 100) 104),Z6120,(R u104 (R Z2081 u100 100) 104),(R u104 (R Z2081 u100 100) 104)⟩,⟨(R u124 (R u90 Z3004 90) 124),Z6823,(R u124 (R u90 Z3004 90) 124),(R u124 (R u90 Z3004 90) 124)⟩⟩,⟨⟨(R u1 Z200 1),(R Z4216 u100 100),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R (R (R u86 (R Z1123 u82 82) 86) u88 88) u94 94),Z5291,(R (R (R u86 (R Z1123 u82 82) 86) u88 88) u94 94),(R (R (R u86 (R Z1123 u82 82) 86) u88 88) u94 94)⟩,⟨(R Z2319 u46 46),Z6260,(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨(R u118 Z3217 118),(R Z7094 u88 88),(R u118 Z3217 118),(R u118 Z3217 118)⟩⟩,⟨⟨(R u65 Z449 65),Z4652,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1390,(R Z5671 u100 100),Z1390,Z1390⟩,⟨(R u113 Z2536 113),Z6454,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3432,(R Z7319 u88 88),Z3432,Z3432⟩⟩,⟨⟨Z710,Z4885,Z710,Z710⟩,⟨(R Z1763 u102 102),Z5994,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u118 Z2781 118),Z6627,(R u118 Z2781 118),(R u118 Z2781 118)⟩,⟨Z3654,(R Z7663 u46 46),Z3654,Z3654⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z3976 u76 76),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z967,Z5135,Z967,Z967⟩,⟨Z2130,(R Z6156 u46 46),Z2130,Z2130⟩,⟨(R u127 Z3061 127),Z6860,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u38 Z262 38),Z4323,(R u38 Z262 38),(R u38 Z262 38)⟩,⟨(R Z1179 u88 88),Z5437,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2378,Z6311,Z2378,Z2378⟩,⟨(R u127 Z3252 127),Z7134,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u90 Z504 90),(R Z4733 u76 76),(R u90 Z504 90),(R u90 Z504 90)⟩,⟨Z1464,(R Z5778 u100 100),Z1464,Z1464⟩,⟨(R u113 Z2575 113),(R Z6495 u94 94),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3493,(R (R Z7400 u88 88) u94 94),Z3493,Z3493⟩⟩,⟨⟨(R (R u15 Z741 15) u31 31),(R Z4925 u76 76),(R (R u15 Z741 15) u31 31),(R (R u15 Z741 15) u31 31)⟩,⟨(R Z1814 u100 100),Z6027,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u127 Z2837 127),Z6707,(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3699,Z7735,Z3699,Z3699⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4056 u76 76),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z984,(R Z5212 u100 100),Z984,Z984⟩,⟨Z2167,(R (R Z6191 u82 82) u94 94),Z2167,Z2167⟩,⟨(R u124 Z3115 124),(R Z6914 u82 82),(R u124 Z3115 124),(R u124 Z3115 124)⟩⟩,⟨⟨(R u79 Z340 79),Z4368,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R Z1259 u26 26),(R Z5472 u100 100),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6362 u88 88),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u63 (R u32 Z3274 32) 63),(R (R Z7203 u82 82) u88 88),(R u63 (R u32 Z3274 32) 63),(R u63 (R u32 Z3274 32) 63)⟩⟩,⟨⟨Z582,Z4756,Z582,Z582⟩,⟨(R u32 Z1516 32),Z5843,(R u32 Z1516 32),(R u32 Z1516 32)⟩,⟨(R u113 Z2636 113),(R Z6554 u46 46),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3542,(R (R (R Z7518 u46 46) u88 88) u94 94),Z3542,Z3542⟩⟩,⟨⟨Z758,(R Z4965 u76 76),Z758,Z758⟩,⟨Z1885,Z6050,Z1885,Z1885⟩,⟨(R u118 Z2886 118),Z6745,(R u118 Z2886 118),(R u118 Z2886 118)⟩,⟨Z3741,(R Z7804 u46 46),Z3741,Z3741⟩⟩⟩,⟨⟨⟨Z158,Z4138,Z158,Z158⟩,⟨(R Z1021 u88 88),(R Z5248 u100 100),(R Z1021 u88 88),(R Z1021 u88 88)⟩,⟨(R Z2211 u44 44),(R Z6223 u82 82),(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨(R u127 Z3164 127),(R (R Z7039 u82 82) u88 88),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u104 Z386 104),Z4510,(R u104 Z386 104),(R u104 Z386 104)⟩,⟨(R (R u90 Z1337 90) u94 94),(R Z5611 u100 100),(R (R u90 Z1337 90) u94 94),(R (R u90 Z1337 90) u94 94)⟩,⟨(R u49 Z2511 49),(R Z6391 u88 88),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3351,(R (R Z7261 u46 46) u82 82),Z3351,Z3351⟩⟩,⟨⟨(R u79 Z656 79),Z4809,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5962 u82 82),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u124 Z2684 124),(R Z6587 u46 46),(R u124 Z2684 124),(R u124 Z2684 124)⟩,⟨Z3617,(R Z7629 u46 46),Z3617,Z3617⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z5039 u76 76),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R Z2001 u40 40),(R Z6086 u46 46),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u113 Z2958 113),(R Z6789 u46 46),(R u113 Z2958 113),(R u113 Z2958 113)⟩,Z3794⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3873,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z949,Z5095,Z949,Z949⟩,⟨Z2086,Z6130,Z2086,Z2086⟩,⟨(R u90 Z3009 90),(R Z6829 u94 94),(R u90 Z3009 90),(R u90 Z3009 90)⟩⟩,⟨⟨(R u65 Z221 65),Z4234,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1135,Z5295,Z1135,Z1135⟩,⟨Z2329,(R Z6278 u46 46),Z2329,Z2329⟩,⟨(R u63 Z3233 63),Z7112,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z460,Z4664,Z460,Z460⟩,⟨(R u32 Z1399 32),Z5690,(R u32 Z1399 32),(R u32 Z1399 32)⟩,⟨Z2541,Z6459,Z2541,Z2541⟩,⟨Z3437,Z7340,Z3437,Z3437⟩⟩,⟨⟨Z719,Z4891,Z719,Z719⟩,⟨Z1774,Z5999,Z1774,Z1774⟩,⟨(R u118 (R u86 Z2792 86) 118),Z6662,(R u118 (R u86 Z2792 86) 118),(R u118 (R u86 Z2792 86) 118)⟩,⟨Z3661,(R Z7684 u46 46),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3992,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z972,(R Z5156 u100 100),Z972,Z972⟩,⟨Z2135,Z6166,Z2135,Z2135⟩,⟨(R u124 (R u108 Z3100 108) 124),(R Z6880 u46 46),(R u124 (R u108 Z3100 108) 124),(R u124 (R u108 Z3100 108) 124)⟩⟩,⟨⟨(R u86 Z285 86),Z4338,(R u86 Z285 86),(R u86 Z285 86)⟩,⟨(R u32 Z1191 32),Z5442,(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨Z2386,Z6326,Z2386,Z2386⟩,⟨(R u127 Z3257 127),Z7144,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u15 Z518 15),(R Z4739 u76 76),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1490,(R Z5785 u100 100),Z1490,Z1490⟩,⟨(R u49 Z2598 49),(R (R Z6520 u46 46) u94 94),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3500,Z7450,Z3500,Z3500⟩⟩,⟨⟨(R u79 Z745 79),(R Z4931 u76 76),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1822,Z6032,Z1822,Z1822⟩,⟨(R u127 Z2847 127),(R Z6717 u88 88),(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3706,(R Z7744 u46 46),Z3706,Z3706⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4076 u76 76),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z988,Z5218,Z988,Z988⟩,⟨(R u108 Z2173 108),(R Z6198 u82 82),(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨Z3124,(R Z6956 u88 88),Z3124,Z3124⟩⟩,⟨⟨(R u79 Z346 79),Z4444,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R u90 Z1265 90),Z5491,(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6367 u88 88),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 (R u124 Z3295 124) 127),(R (R Z7212 u82 82) u88 88),(R u127 (R u124 Z3295 124) 127),(R u127 (R u124 Z3295 124) 127)⟩⟩,⟨⟨(R Z590 u44 44),Z4771,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R u32 Z1617 32),Z5851,(R u32 Z1617 32),(R u32 Z1617 32)⟩,⟨Z2657,Z6559,Z2657,Z2657⟩,⟨Z3559,(R (R Z7527 u46 46) u88 88),Z3559,Z3559⟩⟩,⟨⟨(R u15 Z762 15),(R Z4990 u76 76),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1911,(R Z6058 u94 94),Z1911,Z1911⟩,⟨Z2912,(R Z6752 u82 82),Z2912,Z2912⟩,⟨Z3760,(R Z7850 u46 46),Z3760,Z3760⟩⟩⟩,⟨⟨⟨Z162,Z4160,Z162,Z162⟩,⟨(R Z1044 u22 22),Z5255,(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨(R u108 Z2218 108),Z6234,(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨Z3177,(R (R Z7049 u46 46) u82 82),Z3177,Z3177⟩⟩,⟨⟨(R u104 Z397 104),(R Z4572 u100 100),(R u104 Z397 104),(R u104 Z397 104)⟩,⟨Z1341,Z5632,Z1341,Z1341⟩,⟨(R u49 Z2524 49),(R Z6406 u94 94),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3359,(R (R Z7279 u46 46) u82 82),Z3359,Z3359⟩⟩,⟨⟨(R u79 Z660 79),(R Z4828 u100 100),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5970,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2700,Z6592,Z2700,Z2700⟩,⟨Z3632,(R Z7640 u94 94),Z3632,Z3632⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z5051 u76 76),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u104 Z2007 104),Z6091,(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R (R Z2987 u26 26) u60 60),(R Z6796 u88 88),(R (R Z2987 u26 26) u60 60),(R (R Z2987 u26 26) u60 60)⟩,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3830,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z888 u26 26),Z5061,(R Z888 u26 26),(R Z888 u26 26)⟩,⟨(R u104 Z2065 104),(R Z6103 u82 82),(R u104 Z2065 104),(R u104 Z2065 104)⟩,⟨(R u124 Z2992 124),(R Z6805 u88 88),(R u124 Z2992 124),(R u124 Z2992 124)⟩⟩,⟨⟨(R Z188 u76 76),Z4186,(R Z188 u76 76),(R Z188 u76 76)⟩,⟨(R u86 Z1052 86),(R Z5273 u100 100),(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨(R u108 Z2269 108),Z6248,(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨(R (R Z3202 u46 46) u54 54),Z7067,(R (R Z3202 u46 46) u54 54),(R (R Z3202 u46 46) u54 54)⟩⟩,⟨⟨(R u1 Z426 1),(R Z4588 u100 100),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R Z1366 u31 31),Z5642,(R Z1366 u31 31),(R Z1366 u31 31)⟩,⟨(R u113 Z2529 113),Z6418,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3395,(R Z7307 u88 88),Z3395,Z3395⟩⟩,⟨⟨(R Z693 u46 46),(R Z4861 u100 100),(R Z693 u46 46),(R Z693 u46 46)⟩,⟨(R u38 Z1725 38),Z5979,(R u38 Z1725 38),(R u38 Z1725 38)⟩,⟨(R u118 (R u113 Z2732 113) 118),(R Z6614 u46 46),(R u118 (R u113 Z2732 113) 118),(R u118 (R u113 Z2732 113) 118)⟩,⟨Z3642,Z7649,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3879,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z960,(R Z5117 u100 100),Z960,Z960⟩,⟨Z2107,Z6136,Z2107,Z2107⟩,⟨(R u63 Z3037 63),Z6840,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u65 Z233 65),Z4244,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R Z1154 u31 31),Z5304,(R Z1154 u31 31),(R Z1154 u31 31)⟩,⟨Z2342,Z6284,Z2342,Z2342⟩,⟨(R u63 Z3241 63),(R Z7119 u94 94),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R Z484 u26 26),Z4692,(R Z484 u26 26),(R Z484 u26 26)⟩,⟨(R u124 Z1429 124),(R Z5765 u100 100),(R u124 Z1429 124),(R u124 Z1429 124)⟩,⟨(R u49 Z2550 49),(R Z6478 u46 46),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3458,Z7361,Z3458,Z3458⟩⟩,⟨⟨(R u15 Z727 15),(R Z4909 u76 76),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1791,(R Z6014 u46 46),Z1791,Z1791⟩,⟨(R u63 Z2808 63),(R Z6690 u46 46),(R u63 Z2808 63),(R u63 Z2808 63)⟩,⟨Z3680,(R Z7699 u94 94),Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4024,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z977,Z5177,Z977,Z977⟩,⟨Z2156,(R (R Z6178 u82 82) u88 88),Z2156,Z2156⟩,⟨(R u124 Z3108 124),(R Z6890 u94 94),(R u124 Z3108 124),(R u124 Z3108 124)⟩⟩,⟨⟨(R u15 Z308 15),Z4350,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R u32 Z1202 32),Z5453,(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨(R Z2396 u102 102),Z6347,(R Z2396 u102 102),(R Z2396 u102 102)⟩,⟨(R u127 Z3263 127),Z7171,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u79 Z555 79),(R Z4746 u76 76),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R Z1495 u94 94),Z5823,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u113 Z2622 113),Z6536,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3519,(R Z7503 u88 88),Z3519,Z3519⟩⟩,⟨⟨(R u79 Z750 79),(R Z4954 u76 76),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R (R Z1844 u40 40) u44 44),Z6039,(R (R Z1844 u40 40) u44 44),(R (R Z1844 u40 40) u44 44)⟩,⟨Z2859,(R Z6731 u82 82),Z2859,Z2859⟩,⟨Z3719,Z7767,Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4100 u76 76),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1005,Z5239,Z1005,Z1005⟩,⟨(R u108 Z2178 108),(R Z6210 u82 82),(R u108 Z2178 108),(R u108 Z2178 108)⟩,⟨(R u63 Z3140 63),Z6992,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R Z375 u40 40),Z4466,(R Z375 u40 40),(R Z375 u40 40)⟩,⟨Z1287,Z5503,Z1287,Z1287⟩,⟨(R (R Z2479 u40 40) u44 44),(R Z6378 u88 88),(R (R Z2479 u40 40) u44 44),(R (R Z2479 u40 40) u44 44)⟩,⟨Z3320,(R (R Z7234 u46 46) u82 82),Z3320,Z3320⟩⟩,⟨⟨(R u15 Z622 15),Z4781,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u32 (R Z1628 u31 31) 32),Z5943,(R u32 (R Z1628 u31 31) 32),(R u32 (R Z1628 u31 31) 32)⟩,⟨Z2670,Z6570,Z2670,Z2670⟩,⟨Z3589,(R (R Z7542 u46 46) u88 88),Z3589,Z3589⟩⟩,⟨⟨(R u15 Z767 15),(R (R Z5014 u76 76) u100 100),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R Z1922 u102 102),Z6066,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u113 Z2943 113),(R Z6761 u82 82),(R u113 Z2943 113),(R u113 Z2943 113)⟩,Z3765⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3847,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z934,Z5067,Z934,Z934⟩,⟨(R u104 (R (R Z2078 u100 100) u102 102) 104),Z6112,(R u104 (R (R Z2078 u100 100) u102 102) 104),(R u104 (R (R Z2078 u100 100) u102 102) 104)⟩,⟨(R u90 Z2998 90),(R Z6818 u94 94),(R u90 Z2998 90),(R u90 Z2998 90)⟩⟩,⟨⟨(R (R Z192 u76 76) u100 100),Z4204,(R (R Z192 u76 76) u100 100),(R (R Z192 u76 76) u100 100)⟩,⟨Z1063,Z5287,Z1063,Z1063⟩,⟨(R u108 (R (R Z2290 u76 76) u100 100) 108),Z6255,(R u108 (R (R Z2290 u76 76) u100 100) 108),(R u108 (R (R Z2290 u76 76) u100 100) 108)⟩,⟨(R u118 Z3211 118),(R Z7085 u88 88),(R u118 Z3211 118),(R u118 Z3211 118)⟩⟩,⟨⟨(R u65 Z441 65),Z4636,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1382,(R Z5665 u100 100),Z1382,Z1382⟩,⟨(R u113 Z2533 113),Z6439,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3417,(R Z7311 u88 88),Z3417,Z3417⟩⟩,⟨⟨Z704,(R Z4865 u100 100),Z704,Z704⟩,⟨(R (R Z1760 u100 100) u102 102),Z5990,(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,⟨(R u113 Z2743 113),Z6619,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3649,(R Z7656 u46 46),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3922,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z964,(R Z5128 u100 100),Z964,Z964⟩,⟨Z2121,Z6146,Z2121,Z2121⟩,⟨(R u127 (R u124 Z3051 124) 127),Z6848,(R u127 (R u124 Z3051 124) 127),(R u127 (R u124 Z3051 124) 127)⟩⟩,⟨⟨Z247,Z4320,Z247,Z247⟩,⟨Z1174,Z5431,Z1174,Z1174⟩,⟨Z2347,(R Z6294 u88 88),Z2347,Z2347⟩,⟨(R u127 Z3249 127),(R Z7125 u94 94),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u90 Z495 90),Z4712,(R u90 Z495 90),(R u90 Z495 90)⟩,⟨Z1453,(R Z5773 u100 100),Z1453,Z1453⟩,⟨(R u113 Z2570 113),Z6490,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3488,Z7385,Z3488,Z3488⟩⟩,⟨⟨(R u15 Z732 15),(R Z4920 u76 76),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1811,Z6019,Z1811,Z1811⟩,⟨(R u63 Z2820 63),(R Z6699 u46 46),(R u63 Z2820 63),(R u63 Z2820 63)⟩,⟨Z3686,(R (R Z7727 u46 46) u94 94),Z3686,Z3686⟩⟩⟩,⟨⟨⟨Z88,Z4040,Z88,Z88⟩,⟨Z981,Z5191,Z981,Z981⟩,⟨(R u108 Z2164 108),(R Z6184 u82 82),(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨(R u124 Z3112 124),(R (R Z6903 u82 82) u88 88),(R u124 Z3112 124),(R u124 Z3112 124)⟩⟩,⟨⟨(R u79 Z331 79),Z4358,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1254,(R Z5468 u100 100),Z1254,Z1254⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z6355 u88 88),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u63 (R u32 Z3268 32) 63),(R Z7180 u82 82),(R u63 (R u32 Z3268 32) 63),(R u63 (R u32 Z3268 32) 63)⟩⟩,⟨⟨Z567,Z4751,Z567,Z567⟩,⟨(R u32 Z1503 32),Z5834,(R u32 Z1503 32),(R u32 Z1503 32)⟩,⟨(R u113 Z2633 113),Z6546,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3536,(R Z7509 u88 88),Z3536,Z3536⟩⟩,⟨⟨(R u79 Z754 79),(R Z4961 u76 76),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u38 Z1875 38),(R Z6046 u88 88),(R u38 Z1875 38),(R u38 Z1875 38)⟩,⟨(R (R Z2883 u40 40) u54 54),Z6739,(R (R Z2883 u40 40) u54 54),(R (R Z2883 u40 40) u54 54)⟩,⟨Z3737,(R Z7791 u46 46),Z3737,Z3737⟩⟩⟩,⟨⟨⟨Z150,Z4122,Z150,Z150⟩,⟨(R (R Z1018 u82 82) u88 88),Z5243,(R (R Z1018 u82 82) u88 88),(R (R Z1018 u82 82) u88 88)⟩,⟨Z2182,(R (R Z6219 u46 46) u82 82),Z2182,Z2182⟩,⟨(R u127 Z3154 127),(R Z7023 u46 46),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R Z379 u40 40),Z4492,(R Z379 u40 40),(R Z379 u40 40)⟩,⟨(R u90 Z1330 90),Z5594,(R u90 Z1330 90),(R u90 Z1330 90)⟩,⟨(R u108 (R u104 Z2498 104) 108),(R (R Z6387 u46 46) u88 88),(R u108 (R u104 Z2498 104) 108),(R u108 (R u104 Z2498 104) 108)⟩,⟨Z3327,(R (R Z7253 u46 46) u82 82),Z3327,Z3327⟩⟩,⟨⟨(R u79 Z646 79),(R Z4803 u100 100),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1659,Z5958,Z1659,Z1659⟩,⟨(R u124 Z2678 124),Z6579,(R u124 Z2678 124),(R u124 Z2678 124)⟩,⟨Z3614,(R (R Z7563 u46 46) u88 88),Z3614,Z3614⟩⟩,⟨⟨(R u79 Z793 79),(R Z5032 u76 76),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R (R (R (R u38 Z1948 38) u40 40) u46 46) u54 54),Z6071,(R (R (R (R u38 Z1948 38) u40 40) u46 46) u54 54),(R (R (R (R u38 Z1948 38) u40 40) u46 46) u54 54)⟩,⟨(R u113 Z2953 113),Z6776,(R u113 Z2953 113),(R u113 Z2953 113)⟩,Z3773⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3861,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z940,Z5089,Z940,Z940⟩,⟨(R u104 (R (R Z2082 u100 100) u102 102) 104),Z6122,(R u104 (R (R Z2082 u100 100) u102 102) 104),(R u104 (R (R Z2082 u100 100) u102 102) 104)⟩,⟨(R u124 Z3005 124),(R Z6825 u46 46),(R u124 Z3005 124),(R u124 Z3005 124)⟩⟩,⟨⟨(R u1 Z201 1),Z4224,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1129,Z5292,Z1129,Z1129⟩,⟨Z2326,Z6262,Z2326,Z2326⟩,⟨(R u118 Z3220 118),Z7108,(R u118 Z3220 118),(R u118 Z3220 118)⟩⟩,⟨⟨(R u65 Z450 65),Z4658,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1392,Z5681,Z1392,Z1392⟩,⟨(R u113 Z2537 113),Z6455,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3433,(R Z7328 u46 46),Z3433,Z3433⟩⟩,⟨⟨Z712,Z4886,Z712,Z712⟩,⟨Z1765,Z5995,Z1765,Z1765⟩,⟨(R u118 (R u86 Z2783 86) 118),(R Z6658 u46 46),(R u118 (R u86 Z2783 86) 118),(R u118 (R u86 Z2783 86) 118)⟩,⟨Z3656,(R Z7674 u46 46),Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3982,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z969,(R Z5150 u100 100),Z969,Z969⟩,⟨Z2131,Z6158,Z2131,Z2131⟩,⟨(R u127 Z3062 127),(R Z6870 u46 46),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R Z268 u22 22),Z4324,(R Z268 u22 22),(R Z268 u22 22)⟩,⟨(R Z1180 u88 88),Z5438,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2380,Z6316,Z2380,Z2380⟩,⟨(R u127 Z3253 127),Z7136,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u90 Z505 90),(R Z4734 u76 76),(R u90 Z505 90),(R u90 Z505 90)⟩,⟨(R Z1469 u31 31),(R Z5779 u100 100),(R Z1469 u31 31),(R Z1469 u31 31)⟩,⟨Z2594,(R Z6496 u94 94),Z2594,Z2594⟩,⟨Z3495,(R Z7430 u46 46),Z3495,Z3495⟩⟩,⟨⟨(R u79 Z742 79),(R (R Z4927 u76 76) u100 100),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R Z1815 u100 100),Z6028,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u127 Z2840 127),Z6708,(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3701,(R Z7737 u46 46),Z3701,Z3701⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4062 u76 76),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z985,Z5214,Z985,Z985⟩,⟨Z2168,(R Z6194 u82 82),Z2168,Z2168⟩,⟨(R u124 (R u108 Z3116 108) 124),Z6929,(R u124 (R u108 Z3116 108) 124),(R u124 (R u108 Z3116 108) 124)⟩⟩,⟨⟨(R u79 Z341 79),Z4424,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R Z1260 u26 26),Z5481,(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z6363 u88 88),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u127 (R u124 Z3291 124) 127),(R (R (R Z7204 u82 82) u88 88) u94 94),(R u127 (R u124 Z3291 124) 127),(R u127 (R u124 Z3291 124) 127)⟩⟩,⟨⟨(R Z587 u44 44),(R Z4758 u100 100),(R Z587 u44 44),(R Z587 u44 44)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5844,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2645,(R Z6555 u46 46),Z2645,Z2645⟩,⟨Z3547,(R (R Z7519 u88 88) u94 94),Z3547,Z3547⟩⟩,⟨⟨(R u15 Z759 15),(R (R Z4981 u76 76) u100 100),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1887,Z6051,Z1887,Z1887⟩,⟨(R u118 (R u104 Z2888 104) 118),Z6747,(R u118 (R u104 Z2888 104) 118),(R u118 (R u104 Z2888 104) 118)⟩,⟨Z3756,(R Z7812 u46 46),Z3756,Z3756⟩⟩⟩,⟨⟨⟨Z159,Z4140,Z159,Z159⟩,⟨(R (R Z1022 u82 82) u88 88),Z5250,(R (R Z1022 u82 82) u88 88),(R (R Z1022 u82 82) u88 88)⟩,⟨(R Z2212 u44 44),(R Z6230 u82 82),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u127 Z3165 127),(R Z7041 u82 82),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z390,(R Z4560 u100 100),Z390,Z390⟩,⟨(R u90 (R Z1338 u82 82) 90),(R Z5613 u100 100),(R u90 (R Z1338 u82 82) 90),(R u90 (R Z1338 u82 82) 90)⟩,⟨(R u49 Z2514 49),(R Z6398 u88 88),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3352,(R Z7262 u82 82),Z3352,Z3352⟩⟩,⟨⟨(R u79 Z657 79),Z4810,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5964 u82 82),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u124 Z2688 124),(R Z6588 u46 46),(R u124 Z2688 124),(R u124 Z2688 124)⟩,⟨Z3618,(R Z7633 u94 94),Z3618,Z3618⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z5041 u76 76),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R Z2002 u40 40),(R Z6087 u46 46),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨Z2961,Z6790,Z2961,Z2961⟩,Z3799⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3874,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z950,Z5098,Z950,Z950⟩,⟨Z2095,Z6131,Z2095,Z2095⟩,⟨(R u90 Z3010 90),(R Z6830 u94 94),(R u90 Z3010 90),(R u90 Z3010 90)⟩⟩,⟨⟨(R u65 Z225 65),Z4236,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1142,Z5297,Z1142,Z1142⟩,⟨Z2338,(R Z6279 u46 46),Z2338,Z2338⟩,⟨(R u63 Z3234 63),(R Z7114 u46 46),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z472,Z4676,Z472,Z472⟩,⟨(R u32 Z1400 32),Z5692,(R u32 Z1400 32),(R u32 Z1400 32)⟩,⟨(R u49 Z2543 49),Z6460,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3439,(R (R Z7349 u46 46) u94 94),Z3439,Z3439⟩⟩,⟨⟨(R Z720 u94 94),Z4894,(R Z720 u94 94),(R Z720 u94 94)⟩,⟨Z1786,Z6000,Z1786,Z1786⟩,⟨(R u118 (R u86 Z2794 86) 118),Z6663,(R u118 (R u86 Z2794 86) 118),(R u118 (R u86 Z2794 86) 118)⟩,⟨Z3663,(R Z7688 u94 94),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4000,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z973,Z5166,Z973,Z973⟩,⟨Z2136,Z6168,Z2136,Z2136⟩,⟨(R u124 Z3101 124),Z6882,(R u124 Z3101 124),(R u124 Z3101 124)⟩⟩,⟨⟨(R u86 Z287 86),Z4340,(R u86 Z287 86),(R u86 Z287 86)⟩,⟨Z1192,(R Z5444 u100 100),Z1192,Z1192⟩,⟨Z2387,Z6327,Z2387,Z2387⟩,⟨(R u127 Z3258 127),Z7151,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u15 Z519 15),(R (R Z4741 u76 76) u100 100),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1491,(R Z5787 u100 100),Z1491,Z1491⟩,⟨(R u49 Z2606 49),(R Z6522 u94 94),(R u49 Z2606 49),(R u49 Z2606 49)⟩,⟨Z3505,Z7458,Z3505,Z3505⟩⟩,⟨⟨(R u79 Z746 79),(R Z4932 u76 76),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1828,(R Z6034 u82 82),Z1828,Z1828⟩,⟨(R u127 Z2849 127),Z6721,(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3708,(R Z7755 u46 46),Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4084 u76 76) u100 100),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z989,Z5219,Z989,Z989⟩,⟨(R u108 Z2174 108),(R Z6200 u82 82),(R u108 Z2174 108),(R u108 Z2174 108)⟩,⟨(R u63 Z3127 63),Z6972,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z353,Z4448,Z353,Z353⟩,⟨(R u90 Z1267 90),Z5493,(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨Z2454,(R Z6368 u88 88),Z2454,Z2454⟩,⟨(R u127 (R u124 Z3296 124) 127),(R (R Z7214 u82 82) u88 88),(R u127 (R u124 Z3296 124) 127),(R u127 (R u124 Z3296 124) 127)⟩⟩,⟨⟨(R Z591 u44 44),Z4772,(R Z591 u44 44),(R Z591 u44 44)⟩,⟨(R u32 Z1621 32),Z5853,(R u32 Z1621 32),(R u32 Z1621 32)⟩,⟨Z2659,Z6560,Z2659,Z2659⟩,⟨Z3561,(R Z7528 u88 88),Z3561,Z3561⟩⟩,⟨⟨(R u15 Z763 15),(R (R Z4992 u76 76) u100 100),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1912,(R Z6059 u94 94),Z1912,Z1912⟩,⟨(R u49 Z2920 49),(R Z6754 u82 82),(R u49 Z2920 49),(R u49 Z2920 49)⟩,Z3761⟩⟩,⟨⟨⟨Z164,Z4168,Z164,Z164⟩,⟨(R Z1045 u22 22),Z5257,(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨(R u108 Z2219 108),(R Z6238 u88 88),(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨(R (R Z3198 u46 46) u54 54),(R Z7052 u82 82),(R (R Z3198 u46 46) u54 54),(R (R Z3198 u46 46) u54 54)⟩⟩,⟨⟨(R Z400 u88 88),(R Z4574 u100 100),(R Z400 u88 88),(R Z400 u88 88)⟩,⟨Z1343,Z5634,Z1343,Z1343⟩,⟨(R u113 Z2525 113),Z6410,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3370,(R (R Z7287 u46 46) u82 82),Z3370,Z3370⟩⟩,⟨⟨Z669,Z4837,Z669,Z669⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5974 u88 88),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2719 49),Z6598,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3633,Z7643,Z3633,Z3633⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z5053 u76 76),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u104 Z2009 104),Z6092,(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R (R Z2988 u26 26) u60 60),(R Z6797 u88 88),(R (R Z2988 u26 26) u60 60),(R (R Z2988 u26 26) u60 60)⟩,Z3826⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31317 ok31317)
