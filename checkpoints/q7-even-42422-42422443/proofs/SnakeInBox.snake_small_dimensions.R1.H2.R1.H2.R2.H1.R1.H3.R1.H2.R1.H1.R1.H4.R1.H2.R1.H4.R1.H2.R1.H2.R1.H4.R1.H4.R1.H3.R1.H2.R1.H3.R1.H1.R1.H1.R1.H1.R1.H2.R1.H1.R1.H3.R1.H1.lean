import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1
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
private def s30065 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3441023) (lf 7969822195638356869162) (lf 57349)) (node (lf 1053944579064422562) (lf 5637472280) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 50033618214931) (lf 9298167918430513791028) (lf 50033618214931) (lf 50033618214931)) (node (lf 7852679219) (lf 101164197019656) (lf 7852679219) (lf 7852679219))) (node (node (lf 1138699) (lf 112161125400616) (lf 1062970465587003460) (lf 1138699)) (node (lf 7852171301) (lf 1080987063388209176) (lf 7852171301) (lf 7852171301)) (node (lf 138003542139091) (lf 8265060189303468556360) (lf 138003542139091) (lf 138003542139091)) (node (lf 16846250203) (lf 93463052107788) (lf 16846250203) (lf 16846250203))) (node (node (lf 83418980840616371656237060) (lf 119859854393408) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 138001260109979) (lf 1116978477548601372) (lf 138001260109979) (lf 138001260109979)) (node (lf 123709890961569) (lf 105012488208392) (lf 123709890961569) (lf 123709890961569)) (node (lf 3260681) (lf 93468420816916) (lf 3260681) (lf 3260681))) (node (node (lf 1564827) (lf 810727101253746704) (lf 1564827) (lf 1564827)) (node (lf 1646665) (lf 1080976068271767592) (lf 1646665) (lf 1646665)) (node (lf 8255266859) (lf 14966898758) (lf 8255266859) (lf 8255266859)) (node (lf 3359055) (lf 7969822192339821985828) (lf 3359055) (lf 3359055)))) (node (node (node (lf 1597579) (lf 1008913528579162128) (lf 1062942977796407338) (lf 1597579)) (node (lf 11142328850567594819598) (lf 100059853537304) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 46734814781461) (lf 927843783054721082) (lf 46734814781461) (lf 46734814781461)) (node (lf 112434676557187077582389332) (lf 120955406614536) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 1171471) (lf 1008913530592428078) (lf 945866980207509578) (lf 1171471)) (node (lf 101717107957927) (lf 1134992876326158364) (lf 101717107957927) (lf 101717107957927)) (node (lf 53332555816989) (lf 9298167929425630068808) (lf 53332555816989) (lf 53332555816989)) (node (lf 1056891) (lf 990893079265738764) (lf 1056891) (lf 1056891))) (node (node (lf 31337759285257) (lf 1135017068199903304) (lf 31337759285257) (lf 31337759285257)) (node (lf 8389091357) (lf 927840484519739432) (lf 8389091357) (lf 8389091357)) (node (lf 1876131) (lf 860280998322323492) (lf 1876131) (lf 1876131)) (node (lf 3359007) (lf 108861583835156) (lf 3359007) (lf 3359007))) (node (node (lf 10805813393) (lf 79169132494864) (lf 10805813393) (lf 10805813393)) (node (lf 1663051) (lf 1080987063388209192) (lf 1663051) (lf 1663051)) (node (lf 8389533805) (lf 1062972121699680338) (lf 8389533805) (lf 8389533805)) (node (lf 3490139) (lf 111061680865316) (lf 3490139) (lf 3490139)))) (node (node (node (lf 11074084997) (lf 10939449368) (lf 108863999754296) (lf 11074084997)) (node (lf 63225610002451) (lf 5771886616) (lf 63225610002451) (lf 63225610002451)) (node (lf 53332287348821) (lf 918844280247222336) (lf 53332287348821) (lf 53332287348821)) (node (lf 16577880247) (lf 801722100888010764) (lf 16577880247) (lf 16577880247))) (node (node (lf 1224996691971784716) (lf 107214598225974) (lf 8707836095766389784658) (lf 1224996691971784716)) (node (lf 35737953558581) (lf 7527109337371195686940) (lf 35737953558581) (lf 35737953558581)) (node (lf 68725718491165) (lf 9150666036628746534988) (lf 68725718491165) (lf 68725718491165)) (node (lf 2023663) (lf 1062958370958917644) (lf 2023663) (lf 2023663))) (node (node (lf 12550627475) (lf 113262784593998) (lf 12550627475) (lf 12550627475)) (node (lf 516143) (lf 1116992771199516712) (lf 516143) (lf 516143)) (node (lf 7047258149) (lf 105014367256612) (lf 7047258149) (lf 7047258149)) (node (lf 3277107) (lf 972858890352525332) (lf 3277107) (lf 3277107))) (node (node (lf 125355399856260) (lf 900799095949033488) (lf 125355399856260) (lf 125355399856260)) (node (lf 51132458688581) (lf 8855274923874838855732) (lf 51132458688581) (lf 51132458688581)) (node (lf 1135039063399366860) (lf 1062924286097981448) (lf 1135039063399366860) (lf 1135039063399366860)) (node (lf 3211625) (lf 990882084955062308) (lf 3211625) (lf 3211625)))) (node (node (node (lf 22541666230281) (lf 927848736091652124) (lf 14093533252) (lf 22541666230281)) (node (lf 8929061901273685835922) (lf 981896874993221656) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 53332287234073) (lf 131948912214080) (lf 53332287234073) (lf 53332287234073)) (node (lf 141303956054201) (lf 11006148620) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 12013723795) (lf 1008913531397734458) (lf 12013723795) (lf 12013723795)) (node (lf 35737953443865) (lf 900805693018800156) (lf 35737953443865) (lf 35737953443865)) (node (lf 1135028616763637916) (lf 1080987063388209238) (lf 1135028616763637916) (lf 1135028616763637916)) (node (lf 17249050873) (lf 120954064437260) (lf 17249050873) (lf 17249050873))) (node (node (lf 120957017759898) (lf 131954482479190) (lf 120957017759898) (lf 120957017759898)) (node (lf 97926681115941660810297348) (lf 123151745286184) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16577781927) (lf 122607492825138) (lf 16577781927) (lf 16577781927)) (node (lf 3547567) (lf 747687705881919524) (lf 3547567) (lf 3547567))) (node (node (lf 22542605918217) (lf 85764591550488) (lf 22542605918217) (lf 22542605918217)) (node (lf 15839371466) (lf 9298059832039456702516) (lf 15839371466) (lf 15839371466)) (node (lf 16040911023) (lf 8707601867903835865096) (lf 16040911023) (lf 16040911023)) (node (lf 3252619) (lf 111061815083046) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 77978150488493595035746308) (lf 107212047581200) (lf 11409063978) (lf 77978150488493595035746308)) (node (lf 352293) (lf 131948911853592) (lf 352293) (lf 352293)) (node (lf 119860928987282) (lf 918834384642506806) (lf 119860928987282) (lf 119860928987282)) (node (lf 16846315731) (lf 828737106011947016) (lf 16846315731) (lf 16846315731))) (node (node (lf 11476787339) (lf 119859854393384) (lf 115462009143366) (lf 11476787339)) (node (lf 101716973740181) (lf 1135043453861691416) (lf 101716973740181) (lf 101716973740181)) (node (lf 138003407855819) (lf 927851480038883400) (lf 138003407855819) (lf 138003407855819)) (node (lf 2072701) (lf 972870983906312204) (lf 2072701) (lf 2072701))) (node (node (lf 85771907383428) (lf 131954482479168) (lf 85771907383428) (lf 85771907383428)) (node (lf 1126004372998078618) (lf 9150666010240467468316) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1153045214564941984) (lf 105014769303564) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3375377) (lf 101165002326036) (lf 3375377) (lf 3375377))) (node (node (lf 8191210140627507527822) (lf 79170608758800) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 57730333745223) (lf 1117005965339246632) (lf 57730333745223) (lf 57730333745223)) (node (lf 15906726091) (lf 1004418179181199434) (lf 15906726091) (lf 15906726091)) (node (lf 3539279) (lf 891802890871013412) (lf 3539279) (lf 3539279)))) (node (node (node (lf 1089541) (lf 1135014318145765392) (lf 11945934898) (lf 1089541)) (node (lf 11745419407) (lf 1080963973643681816) (lf 11745419407) (lf 11745419407)) (node (lf 51133264076821) (lf 1116994970222854202) (lf 51133264076821) (lf 51133264076821)) (node (lf 112434676543674628493180980) (lf 7969939270536971042824) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 5301985295) (lf 1135014320159031342) (lf 129756465823826) (lf 5301985295)) (node (lf 135802102669479) (lf 7527082315773431414812) (lf 135802102669479) (lf 135802102669479)) (node (lf 68725718605901) (lf 112155958083660) (lf 68725718605901) (lf 68725718605901)) (node (lf 1007727) (lf 108856349327372) (lf 1007727) (lf 1007727))) (node (node (lf 84628054144109948558278664) (lf 112163272949836) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 532509) (lf 1008905279020367912) (lf 532509) (lf 532509)) (node (lf 1892515) (lf 105014366863396) (lf 1892515) (lf 1892515)) (node (lf 3195173) (lf 115458653700116) (lf 3195173) (lf 3195173))) (node (node (lf 319523) (lf 1116971880478474256) (lf 319523) (lf 319523)) (node (lf 99740291233316286277107722) (lf 1135039055815114792) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 139104396091627) (lf 129755190755432) (lf 139104396091627) (lf 139104396091627)) (node (lf 3408225) (lf 118758262374436) (lf 3408225) (lf 3408225)))) (node (node (node (lf 4764803079) (lf 131954482479128) (lf 12348883000) (lf 4764803079)) (node (lf 92487031319405306755432466) (lf 136347495432216) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 53332287348809) (lf 1117002666804314176) (lf 53332287348809) (lf 53332287348809)) (node (lf 66528440393833) (lf 909808493555515404) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 10805715081) (lf 1135014320695902262) (lf 990907374527807570) (lf 10805715081)) (node (lf 35737953558569) (lf 8855274910680699322396) (lf 35737953558569) (lf 35737953558569)) (node (lf 123709890977949) (lf 123151745466452) (lf 123709890977949) (lf 123709890977949)) (node (lf 1958079) (lf 1062960569982205964) (lf 1958079) (lf 1958079))) (node (node (lf 14698373275) (lf 1135020366734786638) (lf 14698373275) (lf 14698373275)) (node (lf 11806492703664705568800) (lf 918836583665713192) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 7852564549) (lf 860285396771553322) (lf 7852564549) (lf 7852564549)) (node (lf 3424567) (lf 990873289667346452) (lf 3424567) (lf 3424567))) (node (node (lf 30239724216359) (lf 8265060158517142978576) (lf 30239724216359) (lf 30239724216359)) (node (lf 59928551710733) (lf 918833285130879028) (lf 59928551710733) (lf 59928551710733)) (node (lf 7584211023) (lf 7748299118475156291592) (lf 7584211023) (lf 7584211023)) (node (lf 3285391) (lf 6789167522324991524902) (lf 3285391) (lf 3285391)))) (node (node (node (lf 79791760605864921497911300) (lf 1008913529384468508) (lf 15838576708) (lf 79791760605864921497911300)) (node (lf 3557187621) (lf 1135019264605519896) (lf 3557187621) (lf 3557187621)) (node (lf 136354476007624) (lf 136347495612480) (lf 136354476007624) (lf 136354476007624)) (node (lf 136905708208312) (lf 1062939679260966924) (lf 136905708208312) (lf 136905708208312))) (node (node (lf 14161436819) (lf 109962102112320) (lf 14161436819) (lf 14161436819)) (node (lf 94300641405253634983526424) (lf 7600977378459460927516) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 778327) (lf 108864469721158) (lf 778327) (lf 778327)) (node (lf 17249018081) (lf 90169885884436) (lf 17249018081) (lf 17249018081))) (node (node (lf 270359) (lf 1080983770423492698) (lf 270359) (lf 270359)) (node (lf 56630687948871) (lf 918844280247222312) (lf 56630687948871) (lf 56630687948871)) (node (lf 66528037642313) (lf 1062972119954849848) (lf 66528037642313) (lf 66528037642313)) (node (lf 3260741) (lf 93469494558756) (lf 3260741) (lf 3260741))) (node (node (lf 57727112241161) (lf 918820090991050776) (lf 57727112241161) (lf 57727112241161)) (node (lf 61028197556295) (lf 9150503893848021368884) (lf 61028197556295) (lf 61028197556295)) (node (lf 62129856946281) (lf 7969741112153366380552) (lf 62129856946281) (lf 62129856946281)) (node (lf 3473785) (lf 129753513033766) (lf 3473785) (lf 3473785))))) (node (node (node (node (lf 1335429) (lf 89619861864464) (lf 8707755008982864412714) (lf 1335429)) (node (lf 892971) (lf 95661806960664) (lf 892971) (lf 892971)) (node (lf 51133264076883) (lf 1135007169977516086) (lf 51133264076883) (lf 51133264076883)) (node (lf 68727597867123) (lf 972852292208853000) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 13624500363) (lf 138549404860456) (lf 13288505414) (lf 13624500363)) (node (lf 101167217918116) (lf 85766202261532) (lf 101167217918116) (lf 101167217918116)) (node (lf 8191345281055680184474) (lf 1080973869248577608) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 139105067180253) (lf 97861098684428) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 1237015) (lf 918844286085726280) (lf 1237015) (lf 1237015)) (node (lf 532539) (lf 95661806960680) (lf 532539) (lf 532539)) (node (lf 876647) (lf 1826828) (lf 876647) (lf 876647)) (node (lf 3178773) (lf 909808493555908628) (lf 3178773) (lf 3178773))) (node (node (lf 4362346525) (lf 6641530507245635469328) (lf 4362346525) (lf 4362346525)) (node (lf 57729259970569) (lf 131948912214056) (lf 57729259970569) (lf 57729259970569)) (node (lf 16846250187) (lf 14497079384) (lf 16846250187) (lf 16846250187)) (node (lf 3408215) (lf 972867685371641892) (lf 3408215) (lf 3408215)))) (node (node (node (lf 4630585349) (lf 107214597963800) (lf 11946229810) (lf 4630585349)) (node (lf 16174669969) (lf 900822184887795736) (lf 16174669969) (lf 16174669969)) (node (lf 64327672045637) (lf 8855355991966666555450) (lf 64327672045637) (lf 64327672045637)) (node (lf 8121147495) (lf 972852293282758664) (lf 8121147495) (lf 8121147495))) (node (node (lf 13892722831) (lf 107214463991860) (lf 14496464984) (lf 13892722831)) (node (lf 135801968418967) (lf 9150395794262824747036) (lf 135801968418967) (lf 135801968418967)) (node (lf 68725987057749) (lf 1117004865827668044) (lf 68725987057749) (lf 68725987057749)) (node (lf 2105591) (lf 118753161936908) (lf 2105591) (lf 2105591))) (node (node (lf 84628054252200188107194376) (lf 981896882039767116) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 1024053) (lf 837769590141796392) (lf 1024053) (lf 1024053)) (node (lf 1990851) (lf 12819136548) (lf 1990851) (lf 1990851)) (node (lf 3162407) (lf 129752305074196) (lf 3162407) (lf 3162407))) (node (node (lf 1368227) (lf 810727103401459728) (lf 1368227) (lf 1368227)) (node (lf 120410282221707) (lf 95663149285422) (lf 120410282221707) (lf 120410282221707)) (node (lf 132507057823949) (lf 747672307484426248) (lf 132507057823949) (lf 132507057823949)) (node (lf 3514795) (lf 11006804004) (lf 3514795) (lf 3514795)))) (node (node (node (lf 11208302727) (lf 837759151358033948) (lf 972878681561825336) (lf 11208302727)) (node (lf 102816485367955) (lf 109956934729752) (lf 102816485367955) (lf 102816485367955)) (node (lf 48934106505241) (lf 1117004865827602496) (lf 48934106505241) (lf 48934106505241)) (node (lf 66528305946681) (lf 990873288056143884) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 5570207763) (lf 918836589504331834) (lf 1062968266563846232) (lf 5570207763)) (node (lf 66524279136297) (lf 918820090991345692) (lf 66524279136297) (lf 66524279136297)) (node (lf 139103322218701) (lf 1008926169741606996) (lf 139103322218701) (lf 139103322218701)) (node (lf 8658067553) (lf 851980) (lf 8658067553) (lf 8658067553))) (node (node (lf 1946329101) (lf 13086933076) (lf 1946329101) (lf 1946329101)) (node (lf 614467) (lf 1116994970222805032) (lf 614467) (lf 614467)) (node (lf 15839568036) (lf 12819185706) (lf 15839568036) (lf 15839568036)) (node (lf 3522875) (lf 6789149506826970382372) (lf 3522875) (lf 3522875))) (node (node (lf 127005875364007) (lf 1008885487811330064) (lf 127005875364007) (lf 127005875364007)) (node (lf 59929625468941) (lf 981883680853590068) (lf 59929625468941) (lf 59929625468941)) (node (lf 7449731119) (lf 6567779555349635563528) (lf 7449731119) (lf 7449731119)) (node (lf 3457393) (lf 97867675353126) (lf 3457393) (lf 3457393)))) (node (node (node (lf 110510650499207) (lf 107214061027368) (lf 115455700910148) (lf 110510650499207)) (node (lf 64324987412517) (lf 123151745450008) (lf 64324987412517) (lf 64324987412517)) (node (lf 136354476007624) (lf 1135030259721961536) (lf 136354476007624) (lf 136354476007624)) (node (lf 8389615675) (lf 91264028819468) (lf 8389615675) (lf 8389615675))) (node (node (lf 29139004497941) (lf 113260637044800) (lf 29139004497941) (lf 29139004497941)) (node (lf 16644513974) (lf 8265060165114212745244) (lf 16644513974) (lf 16644513974)) (node (lf 1827023) (lf 860288693024784392) (lf 1827023) (lf 1827023)) (node (lf 3187075) (lf 738671710534139924) (lf 3187075) (lf 3187075))) (node (node (lf 86441664369572614215221262) (lf 1117015865977405536) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 127007486189767) (lf 1008916274136809512) (lf 127007486189767) (lf 127007486189767)) (node (lf 108807751488355205487820872) (lf 1826884) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 3211591) (lf 765702104391434276) (lf 3211591) (lf 3211591))) (node (node (lf 57728185999369) (lf 1134992876326060056) (lf 57728185999369) (lf 57728185999369)) (node (lf 113813078204559) (lf 98961818550324) (lf 113813078204559) (lf 113813078204559)) (node (lf 1657395039200723048) (lf 7305676339897124077576) (lf 1657395039200723048) (lf 1657395039200723048)) (node (lf 3219847) (lf 8707836071577133973542) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 1335431) (lf 89619862028304) (lf 129753781469226) (lf 1335431)) (node (lf 7315169293) (lf 918833285130780696) (lf 7315169293) (lf 7315169293)) (node (lf 51132995625029) (lf 9150503894947532996662) (lf 51132995625029) (lf 51132995625029)) (node (lf 68727597867061) (lf 108860778528776) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 5167521805) (lf 95668450885678) (lf 120959835799626) (lf 5167521805)) (node (lf 1499191) (lf 981870486713860124) (lf 1499191) (lf 1499191)) (node (lf 1810525) (lf 1117002666804428872) (lf 1810525) (lf 1810525)) (node (lf 140754468946140) (lf 891813885987192844) (lf 140754468946140) (lf 140754468946140))) (node (node (lf 5838921751) (lf 981894683016511560) (lf 5838921751) (lf 5838921751)) (node (lf 3959857181) (lf 837768490630152232) (lf 3959857181) (lf 3959857181)) (node (lf 1892581) (lf 105013293121556) (lf 1892581) (lf 1892581)) (node (lf 3424537) (lf 990873288056537108) (lf 3424537) (lf 3424537))) (node (node (lf 6509830169) (lf 702640712344371216) (lf 6509830169) (lf 6509830169)) (node (lf 14497161414) (lf 136347495612456) (lf 14497161414) (lf 14497161414)) (node (lf 1941613) (lf 1826920) (lf 1941613) (lf 1941613)) (node (lf 3539287) (lf 90167738662948) (lf 3539287) (lf 3539287)))) (node (node (node (lf 2483200005) (lf 112161125400600) (lf 12348588088) (lf 2483200005)) (node (lf 16107552912) (lf 109955995140120) (lf 16107552912) (lf 16107552912)) (node (lf 47834326425623) (lf 1116994970223018042) (lf 47834326425623) (lf 47834326425623)) (node (lf 7986667575) (lf 74774576168968) (lf 7986667575) (lf 7986667575))) (node (node (lf 13892706439) (lf 878304194132918326) (lf 15838576744) (lf 13892706439)) (node (lf 9076653869361651925142) (lf 819740899725983772) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 68725987057693) (lf 8265123241897275113548) (lf 68725987057693) (lf 68725987057693)) (node (lf 2056439) (lf 7785185292) (lf 2056439) (lf 2056439))) (node (node (lf 10537361555) (lf 1117004870861127756) (lf 10537361555) (lf 10537361555)) (node (lf 1564735) (lf 927841584031383592) (lf 1564735) (lf 1564735)) (node (lf 1876069) (lf 990896932388569124) (lf 1876069) (lf 1876069)) (node (lf 3359023) (lf 945837292588253204) (lf 3359023) (lf 3359023))) (node (node (lf 3557105701) (lf 79170474868752) (lf 3557105701) (lf 3557105701)) (node (lf 8634004080183119200394) (lf 837768491032854580) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 1135039063399416036) (lf 891787497707765768) (lf 1135039063399416036) (lf 1135039063399416036)) (node (lf 3260771) (lf 8117540260117842952228) (lf 3260771) (lf 3260771)))) (node (node (node (lf 13355901063) (lf 900809546141335580) (lf 13288128580) (lf 13355901063)) (node (lf 6863008549520194945170) (lf 1117002666804314136) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 66526426865737) (lf 1135020364117164096) (lf 66526426865737) (lf 66526426865737)) (node (lf 113643491687329514818043960) (lf 747687700647411724) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 10134659219) (lf 107214866645050) (lf 1062970466124005468) (lf 10134659219)) (node (lf 66524816023605) (lf 1080949679992602652) (lf 66524816023605) (lf 66524816023605)) (node (lf 1135030266232520908) (lf 1135030259721961556) (lf 1135030266232520908) (lf 1135030266232520908)) (node (lf 8658034753) (lf 115455700910092) (lf 8658034753) (lf 8658034753))) (node (node (lf 85837127537679366701088780) (lf 136352529055828) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 1728707) (lf 113254932676648) (lf 1728707) (lf 1728707)) (node (lf 6912794663) (lf 891817741525762098) (lf 6912794663) (lf 6912794663)) (node (lf 3440961) (lf 7748380198661611896868) (lf 3440961) (lf 3440961))) (node (node (lf 1035923583015338118) (lf 8265123208911926280208) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 12249124504285601103884) (lf 1135006070465888308) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 16175194287) (lf 90169080578056) (lf 16175194287) (lf 16175194287)) (node (lf 3178869) (lf 11140628518) (lf 3178869) (lf 3178869)))) (node (node (node (lf 900799099506311300) (lf 107214866432040) (lf 118754235842628) (lf 900799099506311300)) (node (lf 31339638464533) (lf 123151745466392) (lf 31339638464533) (lf 31339638464533)) (node (lf 104576584825608357357961290) (lf 7600977402648716738632) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 16980599003) (lf 91266444738572) (lf 16980599003) (lf 16980599003))) (node (node (lf 83418980732527781374738436) (lf 5637693504) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 67623924949035) (lf 85767679016988) (lf 67623924949035) (lf 67623924949035)) (node (lf 106390194929471084095537184) (lf 12818907144) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 3293443) (lf 7748380189865518874644) (lf 3293443) (lf 3293443))) (node (node (lf 1564833) (lf 1135039060579942512) (lf 1564833) (lf 1564833)) (node (lf 927851487757353094) (lf 927853678659469352) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 108807751488355205487591464) (lf 129755190755396) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (node (lf 3162443) (lf 801730900605157412) (lf 3162443) (lf 3162443))) (node (node (lf 102816082649227) (lf 4295295000) (lf 102816082649227) (lf 102816082649227)) (node (lf 1071978770998018190) (lf 8265123228703135580212) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 140753663541484) (lf 97865662087176) (lf 140753663541484) (lf 140753663541484)) (node (lf 3441021) (lf 828755794488393770) (lf 3441021) (lf 3441021)))))) (node (node (node (node (node (lf 155653) (lf 3506559) (lf 828755796904312874) (lf 155653)) (node (lf 1053937981793255562) (lf 5771690008) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 102158438002440724053245970) (lf 9298276004821570879540) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 7718199347) (lf 7748461248061741924360) (lf 7718199347) (lf 7718199347))) (node (node (lf 2885787659) (lf 113262784528424) (lf 120954064437316) (lf 2885787659)) (node (lf 7852171285) (lf 1117015860944044056) (lf 7852171285) (lf 7852171285)) (node (lf 138003542139083) (lf 8855355999663247949896) (lf 138003542139083) (lf 138003542139083)) (node (lf 16846250171) (lf 891806189405683724) (lf 16846250171) (lf 16846250171))) (node (node (lf 99516339626131) (lf 123156241842240) (lf 99516339626131) (lf 99516339626131)) (node (lf 138001260044443) (lf 1134992876326518812) (lf 138001260044443) (lf 138001260044443)) (node (lf 1153045214564942040) (lf 122604674252808) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3293449) (lf 6789203541226405904404) (lf 3293449) (lf 3293449))) (node (node (lf 1826971) (lf 79169132363792) (lf 1826971) (lf 1826971)) (node (lf 48933166964805) (lf 1117004865827602472) (lf 48933166964805) (lf 48933166964805)) (node (lf 7181262891) (lf 945864786217418822) (lf 7181262891) (lf 7181262891)) (node (lf 3408207) (lf 828752498369429540) (lf 3408207) (lf 3408207)))) (node (node (node (lf 1335443) (lf 1080971122617221136) (lf 93466273841194) (lf 1335443)) (node (lf 11745452199) (lf 900819985864507416) (lf 11745452199) (lf 11745452199)) (node (lf 64327135158293) (lf 102260219052090) (lf 64327135158293) (lf 64327135158293)) (node (lf 112434676557187077582389300) (lf 9127657480) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 3154255887) (lf 1080971124630487086) (lf 118761349382226) (lf 3154255887)) (node (lf 101717107957911) (lf 6862999529118679597084) (lf 101717107957911) (lf 101717107957911)) (node (lf 51133398294605) (lf 9150666034429723279432) (lf 51133398294605) (lf 51133398294605)) (node (lf 1056887) (lf 101162049536012) (lf 1056887) (lf 1056887))) (node (node (lf 48929945329673) (lf 1135017070347386952) (lf 48929945329673) (lf 48929945329673)) (node (lf 532533) (lf 98961684070440) (lf 532533) (lf 532533)) (node (lf 1925351) (lf 1004396186398179364) (lf 1925351) (lf 1925351)) (node (lf 3490079) (lf 7748542319452104507412) (lf 3490079) (lf 3490079))) (node (node (lf 15100813469) (lf 900799095143464976) (lf 15100813469) (lf 15100813469)) (node (lf 50033081294923) (lf 1117015860944044072) (lf 50033081294923) (lf 50033081294923)) (node (lf 7584194637) (lf 122609640308818) (lf 7584194637) (lf 7584194637)) (node (lf 3277149) (lf 7969903257133114802212) (lf 3277149) (lf 3277149)))) (node (node (node (lf 11074183301) (lf 13086933016) (lf 111063023042616) (lf 11074183301)) (node (lf 63225878437907) (lf 119852807749656) (lf 63225878437907) (lf 63225878437907)) (node (lf 48934106603593) (lf 109956800512064) (lf 48934106603593) (lf 48934106603593)) (node (lf 16577781943) (lf 828743699054886924) (lf 16577781943) (lf 16577781943))) (node (node (lf 1224996691971784712) (lf 981891933365026870) (lf 972892976018292818) (lf 1224996691971784712)) (node (lf 31339772813353) (lf 7600896313666168111132) (lf 31339772813353) (lf 31339772813353)) (node (lf 105181121531399715324264476) (lf 9298276018015710412876) (lf 105181121531399715324264476) (lf 105181121531399715324264476)) (node (lf 2023647) (lf 108859436351500) (lf 2023647) (lf 2023647))) (node (node (lf 14698111123) (lf 1008919579315667022) (lf 14698111123) (lf 14698111123)) (node (lf 1564859) (lf 1135007169977434152) (lf 1564859) (lf 1564859)) (node (lf 7852630117) (lf 122606553301028) (lf 7852630117) (lf 7852630117)) (node (lf 3309875) (lf 8707836061681529323540) (lf 3309875) (lf 3309875))) (node (node (lf 1026919682161262724) (lf 9298059812248247402512) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 59928551710789) (lf 9150422829054728552500) (lf 59928551710789) (lf 59928551710789)) (node (lf 1957999) (lf 6051198663690790535176) (lf 1957999) (lf 1957999)) (node (lf 3309929) (lf 990882085760368676) (lf 3309929) (lf 3309929)))) (node (node (node (lf 40133852274697) (lf 107212853379100) (lf 14496235588) (lf 40133852274697)) (node (lf 1482805) (lf 1008918473160097816) (lf 1482805) (lf 1482805)) (node (lf 66526963769369) (lf 136347495596096) (lf 66526963769369) (lf 66526963769369)) (node (lf 140754200477912) (lf 945846087204503564) (lf 140754200477912) (lf 140754200477912))) (node (node (lf 14161207443) (lf 1080966176089964602) (lf 14161207443) (lf 14161207443)) (node (lf 66524816023593) (lf 8855337961075482624028) (lf 66524816023593) (lf 66524816023593)) (node (lf 1135030266232406172) (lf 1117015860944044118) (lf 1135030266232406172) (lf 1135030266232406172)) (node (lf 17249050865) (lf 129749620686860) (lf 17249050865) (lf 17249050865))) (node (node (lf 120956816408724) (lf 136352529055830) (lf 120956816408724) (lf 120956816408724)) (node (lf 97926681115943859833552900) (lf 131948912050216) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 15503777959) (lf 105015709040696) (lf 15503777959) (lf 15503777959)) (node (lf 3178821) (lf 6789167521225479897124) (lf 3178821) (lf 3178821))) (node (node (lf 57727112241189) (lf 837755296490422296) (lf 57727112241189) (lf 57727112241189)) (node (lf 129757137707210) (lf 918833285667848244) (lf 129757137707210) (lf 129757137707210)) (node (lf 16040714415) (lf 738665113464373256) (lf 16040714415) (lf 16040714415)) (node (lf 3375481) (lf 118758396592166) (lf 3375481) (lf 3375481))))) (node (node (node (node (lf 1106053) (lf 734172510832263184) (lf 1062942977796112426) (lf 1106053)) (node (lf 2885984269) (lf 136347495235608) (lf 2885984269) (lf 2885984269)) (node (lf 133055068520594) (lf 100061195796534) (lf 133055068520594) (lf 133055068520594)) (node (lf 16846315699) (lf 891787497708224520) (lf 16846315699) (lf 16846315699))) (node (node (lf 13624270987) (lf 123158389325864) (lf 118760544075846) (lf 13624270987)) (node (lf 99517816152213) (lf 810733698323644444) (lf 99517816152213) (lf 99517816152213)) (node (lf 120410684874907) (lf 9150512912042392404040) (lf 120410684874907) (lf 120410684874907)) (node (lf 8389566573) (lf 93465468026892) (lf 8389566573) (lf 8389566573))) (node (node (lf 98966516703378) (lf 136352529055808) (lf 98966516703378) (lf 98966516703378)) (node (lf 1126004372998013082) (lf 9298239962830412316700) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 1153045214564909216) (lf 105015708942348) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 3457297) (lf 7748461254658811691028) (lf 3457297) (lf 3457297))) (node (node (lf 1318945) (lf 1008885487810838544) (lf 1318945) (lf 1318945)) (node (lf 57729259986953) (lf 5772050472) (lf 57729259986953) (lf 57729259986953)) (node (lf 15906726059) (lf 1004421477716131914) (lf 15906726059) (lf 15906726059)) (node (lf 3162451) (lf 909817289648930852) (lf 3162451) (lf 3162451)))) (node (node (node (lf 872488965) (lf 13086556184) (lf 111062620389426) (lf 872488965)) (node (lf 16040452263) (lf 1116992771199516696) (lf 16040452263) (lf 16040452263)) (node (lf 64327403610181) (lf 1135009369000771642) (lf 64327403610181) (lf 64327403610181)) (node (lf 112434676557187076642734132) (lf 8117513223126915891208) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 9731956875) (lf 98966985769012) (lf 14093811794) (lf 9731956875)) (node (lf 135802102669463) (lf 810733700471226396) (lf 135802102669463) (lf 135802102669463)) (node (lf 51133398229021) (lf 981896874993287244) (lf 51133398229021) (lf 51133398229021)) (node (lf 974959) (lf 111055641018380) (lf 974959) (lf 974959))) (node (node (lf 84628054252200188107210772) (lf 112161125482572) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 1024065) (lf 1080962874132037672) (lf 1024065) (lf 1024065)) (node (lf 1990891) (lf 122606552907812) (lf 1990891) (lf 1990891)) (node (lf 3260709) (lf 118757188632596) (lf 3260709) (lf 3260709))) (node (node (lf 352291) (lf 810727102059282448) (lf 352291) (lf 352291)) (node (lf 120410416455883) (lf 1135043453861691432) (lf 120410416455883) (lf 120410416455883)) (node (lf 132507057873101) (lf 129757338304620) (lf 132507057873101) (lf 132507057873101)) (node (lf 3440993) (lf 120957285662756) (lf 3440993) (lf 3440993)))) (node (node (node (lf 4765048839) (lf 136352529055768) (lf 129754720993336) (lf 4765048839)) (node (lf 102816619602099) (lf 138546787123224) (lf 102816619602099) (lf 102816619602099)) (node (lf 66526963769431) (lf 1135017065582231616) (lf 66526963769431) (lf 66526963769431)) (node (lf 70926621122665) (lf 9932275724) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 87970662170760) (lf 102265520652346) (lf 1062964968028962898) (lf 87970662170760)) (node (lf 35737953558553) (lf 9150422815860589019164) (lf 35737953558553) (lf 35737953558553)) (node (lf 139103053766861) (lf 131948912230484) (lf 139103053766861) (lf 139103053766861)) (node (lf 9445859000902036996286) (lf 14093533196) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 8043618171440365453450) (lf 1135020368882270286) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1597507) (lf 102260219002920) (lf 1597507) (lf 1597507)) (node (lf 7852564517) (lf 860288695306485802) (lf 7852564517) (lf 7852564517)) (node (lf 3506487) (lf 81371645935636) (lf 3506487) (lf 3506487))) (node (node (lf 88859811084653856798556166) (lf 8855355968876922372112) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 59929625468997) (lf 927840484519837748) (lf 59929625468997) (lf 59929625468997)) (node (lf 7584210991) (lf 8117233999950018412552) (lf 7584210991) (lf 7584210991)) (node (lf 3375473) (lf 7305676356389798494246) (lf 3375473) (lf 3375473)))) (node (node (node (lf 79791760605869319544422404) (lf 1080971123422527516) (lf 950340) (lf 79791760605869319544422404)) (node (lf 3557187605) (lf 113255335444504) (lf 3557187605) (lf 3557187605)) (node (lf 15034163400) (lf 1135026961187029056) (lf 15034163400) (lf 15034163400)) (node (lf 140754200232120) (lf 90167738400780) (lf 140754200232120) (lf 140754200232120))) (node (node (lf 7748434236364146507923) (lf 109964249595968) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 136901614297269) (lf 918820091528314908) (lf 136901614297269) (lf 136901614297269)) (node (lf 778319) (lf 860277697908342792) (lf 778319) (lf 778319)) (node (lf 17248952545) (lf 7748371182666264117268) (lf 17248952545) (lf 17248952545))) (node (node (lf 270351) (lf 1117012567442522202) (lf 270351) (lf 270351)) (node (lf 47834057990151) (lf 927851479636181032) (lf 47834057990151) (lf 47834057990151)) (node (lf 66528037642281) (lf 108864469516356) (lf 66528037642281) (lf 66528037642281)) (node (lf 3293509) (lf 7748398213060121411620) (lf 3293509) (lf 3293509))) (node (node (lf 31338833158153) (lf 85767544340504) (lf 31338833158153) (lf 31338833158153)) (node (lf 12322848423038629232654) (lf 9298077846437966217268) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 13577380161132323242088) (lf 8117315064743311228936) (lf 13577380161132323242088) (lf 13577380161132323242088)) (node (lf 3506553) (lf 11141021734) (lf 3506553) (lf 3506553))))) (node (node (node (node (lf 1597573) (lf 107212047908880) (lf 118758665027626) (lf 1597573)) (node (lf 7315218445) (lf 819754091852234776) (lf 7315218445) (lf 7315218445)) (node (lf 48933972369477) (lf 7527172402059630149686) (lf 48933972369477) (lf 48933972369477)) (node (lf 66528306159701) (lf 990866690986770440) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 909820593553129611) (lf 138551552344104) (lf 972886378143219782) (lf 909820593553129611)) (node (lf 101167217918100) (lf 900805692213231644) (lf 101167217918100) (lf 101167217918100)) (node (lf 9224371956933029675162) (lf 1117002666804412488) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 141304224653533) (lf 891810587452260364) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 3691192343) (lf 927851487487967304) (lf 3691192343) (lf 3691192343)) (node (lf 4362559517) (lf 900815587817930792) (lf 4362559517) (lf 4362559517)) (node (lf 942183) (lf 12818645004) (lf 942183) (lf 942183)) (node (lf 3293461) (lf 9932668948) (lf 3293461) (lf 3293461))) (node (node (lf 6509830173) (lf 6715317483540607893520) (lf 6509830173) (lf 6509830173)) (node (lf 57730333745161) (lf 136347495596072) (lf 57730333745161) (lf 57730333745161)) (node (lf 16846250155) (lf 14967046232) (lf 16846250155) (lf 16846250155)) (node (lf 3424599) (lf 990882084149559332) (lf 3424599) (lf 3424599)))) (node (node (node (lf 1409392645) (lf 107214866432024) (lf 129754318340146) (lf 1409392645)) (node (lf 1425552) (lf 102260219002904) (lf 1425552) (lf 1425552)) (node (lf 51132995510293) (lf 9150503897146556252218) (lf 51132995510293) (lf 51132995510293)) (node (lf 8121147479) (lf 990866691792273416) (lf 8121147479) (lf 8121147479))) (node (node (lf 11745222795) (lf 107214464008244) (lf 14764802140) (lf 11745222795)) (node (lf 135801968320663) (lf 9297969746852769595420) (lf 135801968320663) (lf 135801968320663)) (node (lf 53332555767837) (lf 1135019264605585484) (lf 53332555767837) (lf 53332555767837)) (node (lf 2105583) (lf 120952453627916) (lf 2105583) (lf 2105583))) (node (node (lf 1269787) (lf 1008918479804039244) (lf 1269787) (lf 1269787)) (node (lf 8389042205) (lf 100059853537320) (lf 8389042205) (lf 8389042205)) (node (lf 1990819) (lf 945860936114782244) (lf 1990819) (lf 1990819)) (node (lf 3309863) (lf 9933062164) (lf 3309863) (lf 3309863))) (node (node (lf 1400995) (lf 8264952072126085890064) (lf 1400995) (lf 1400995)) (node (lf 120410416439435) (lf 7527172397661583638574) (lf 120410416439435) (lf 120410416439435)) (node (lf 139104396091597) (lf 765686706262343688) (lf 139104396091597) (lf 139104396091597)) (node (lf 3539297) (lf 7969939285930133831716) (lf 3539297) (lf 3539297)))) (node (node (node (lf 13355786375) (lf 878304192388087836) (lf 1062950674377801784) (lf 13355786375)) (node (lf 133603213615283) (lf 981894675969933336) (lf 133603213615283) (lf 133603213615283)) (node (lf 66526426882073) (lf 1135019264605519936) (lf 66526426882073) (lf 66526426882073)) (node (lf 66527500640313) (lf 81370839941132) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 3422740499) (lf 918841538850160698) (lf 118755041280088) (lf 3422740499)) (node (lf 66524279136281) (lf 927827290380304412) (lf 66524279136281) (lf 66524279136281)) (node (lf 123709890863261) (lf 1135026961187029076) (lf 123709890863261) (lf 123709890863261)) (node (lf 8658067521) (lf 15838576652) (lf 8658067521) (lf 8658067521))) (node (node (lf 51129237020685) (lf 119859854393428) (lf 51129237020685) (lf 51129237020685)) (node (lf 680003) (lf 1135009369000722472) (lf 680003) (lf 680003)) (node (lf 1892455) (lf 105014769811498) (lf 1892455) (lf 1892455)) (node (lf 3326269) (lf 747687702660694052) (lf 3326269) (lf 3326269))) (node (node (lf 127005338427527) (lf 1134986279256752144) (lf 127005338427527) (lf 127005338427527)) (node (lf 12249124504285601153092) (lf 1008905279020466228) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 16175194347) (lf 6789140484234552836104) (lf 16175194347) (lf 16175194347)) (node (lf 3482023) (lf 101166210285606) (lf 3482023) (lf 3482023)))) (node (node (node (lf 110510650499205) (lf 107214463729704) (lf 1062964968028782660) (lf 110510650499205)) (node (lf 64324987412501) (lf 131948912214040) (lf 64324987412501) (lf 64324987412501)) (node (lf 136354476007624) (lf 1117024657037197376) (lf 136354476007624) (lf 136354476007624)) (node (lf 8255135803) (lf 891803990382395404) (lf 8255135803) (lf 8255135803))) (node (node (lf 46731190542357) (lf 113262784528448) (lf 46731190542357) (lf 46731190542357)) (node (lf 16644513972) (lf 8855355975473992138780) (lf 16644513972) (lf 16644513972)) (node (lf 1843297) (lf 105012487815176) (lf 1843297) (lf 1843297)) (node (lf 3219847) (lf 747678906567671828) (lf 3219847) (lf 3219847))) (node (node (lf 1319067) (lf 1135030262339436640) (lf 1319067) (lf 1319067)) (node (lf 113812943986823) (lf 1080973869248479272) (lf 113812943986823) (lf 113812943986823)) (node (lf 108807751488355205487820840) (lf 115461539381316) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3424585) (lf 6789203550022498926628) (lf 3424585) (lf 3424585))) (node (node (lf 10920940896786378424328) (lf 98959536488472) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 1071978770998051014) (lf 981883680853753908) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 1657395039200706664) (lf 93467615510536) (lf 1657395039200706664) (lf 1657395039200706664)) (node (lf 3375485) (lf 990883184466690086) (lf 3375485) (lf 3375485))))) (node (node (node (node (lf 1597575) (lf 107212048072720) (lf 11409457194) (lf 1597575)) (node (lf 892941) (lf 98961684070424) (lf 892941) (lf 892941)) (node (lf 64327672045651) (lf 100061330178102) (lf 64327672045651) (lf 64327672045651)) (node (lf 66528306045013) (lf 7969885227341442498568) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 5167489029) (lf 107214061174830) (lf 13556842570) (lf 5167489029)) (node (lf 31339772796967) (lf 1008892084880736284) (lf 31339772796967) (lf 31339772796967)) (node (lf 53332555817045) (lf 9298140907827865796680) (lf 53332555817045) (lf 53332555817045)) (node (lf 1153060609606910172) (lf 12348489740) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 12282159251) (lf 1008916280780783688) (lf 12282159251) (lf 12282159251)) (node (lf 8389091381) (lf 98960341893160) (lf 8389091381) (lf 8389091381)) (node (lf 1925349) (lf 891817739512496148) (lf 1925349) (lf 1925349)) (node (lf 3473689) (lf 81370840334356) (lf 3473689) (lf 3473689))) (node (node (lf 4362346513) (lf 8264843985735028801552) (lf 4362346513) (lf 4362346513)) (node (lf 118760746303624) (lf 138546787303464) (lf 118760746303624) (lf 118760746303624)) (node (lf 7584194667) (lf 15839256684) (lf 7584194667) (lf 7584194667)) (node (lf 3359067) (lf 108862657576996) (lf 3359067) (lf 3359067)))) (node (node (node (lf 4630683653) (lf 112163272884248) (lf 945857082321043512) (lf 4630683653)) (node (lf 16107552912) (lf 112155286831128) (lf 16107552912) (lf 16107552912)) (node (lf 103367511432038939215151126) (lf 1135009369000935482) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16712130803) (lf 738671705165299724) (lf 16712130803) (lf 16712130803))) (node (node (lf 13892968591) (lf 107214598045750) (lf 950376) (lf 13892968591)) (node (lf 9076653869361651826838) (lf 9150404801462079504412) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 68725718556749) (lf 9298140910026889052236) (lf 68725718556749) (lf 68725718556749)) (node (lf 2056431) (lf 909835981346619404) (lf 2056431) (lf 2056431))) (node (node (lf 10537361547) (lf 1135019267223158860) (lf 10537361547) (lf 10537361547)) (node (lf 532543) (lf 100061195714600) (lf 532543) (lf 532543)) (node (lf 7315726437) (lf 105014367158308) (lf 7315726437) (lf 7315726437)) (node (lf 3440943) (lf 8707809040083765051412) (lf 3440943) (lf 3440943))) (node (node (lf 88255274414891845003001860) (lf 1008885487811166224) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 8634058123378647646346) (lf 7379535397975390371892) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 1080994218402152652) (lf 9126903816) (lf 1080994218402152652) (lf 1080994218402152652)) (node (lf 3309923) (lf 972867686445547556) (lf 3309923) (lf 3309923)))) (node (node (node (lf 13356032135) (lf 900827138327379996) (lf 972886377069330500) (lf 13356032135)) (node (lf 8929061901273753084066) (lf 1135017065582231576) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 48933972287513) (lf 5772050496) (lf 48933972287513) (lf 48933972287513)) (node (lf 113643749955258445145505848) (lf 828752495148040204) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 10403094675) (lf 107214866661434) (lf 129750157590632) (lf 10403094675)) (node (lf 31339638497305) (lf 1116978477548437532) (lf 31339638497305) (lf 31339638497305)) (node (lf 1008927827197264028) (lf 1117024657037197396) (lf 1008927827197264028) (lf 1008927827197264028)) (node (lf 8657969249) (lf 115456506216460) (lf 8657969249) (lf 8657969249))) (node (node (lf 121506572230805) (lf 138551552344148) (lf 121506572230805) (lf 121506572230805)) (node (lf 46734412161093) (lf 5637668904) (lf 46734412161093) (lf 46734412161093)) (node (lf 16040911047) (lf 12819251250) (lf 16040911047) (lf 16040911047)) (node (lf 3473729) (lf 7969741127546529169444) (lf 3473729) (lf 3473729))) (node (node (lf 1035927981061849222) (lf 9298140877041540218896) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 130306960629963) (lf 900818887158333492) (lf 130306960629963) (lf 130306960629963)) (node (lf 16040943823) (lf 7969732104954111623176) (lf 16040943823) (lf 16040943823)) (node (lf 3277173) (lf 945847186716393510) (lf 3277173) (lf 3277173)))) (node (node (node (lf 109960357789828) (lf 10939269160) (lf 1062968266563715140) (lf 109960357789828)) (node (lf 64325255864357) (lf 131948912230424) (lf 64325255864357) (lf 64325255864357)) (node (lf 104576584825608357357961242) (lf 918844280784126024) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 16980598971) (lf 1062940778772611084) (lf 16980598971) (lf 16980598971))) (node (node (lf 83418980840616371656237074) (lf 13086916672) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 94905178124557991190806554) (lf 981870486714220572) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 12987084341976450695200) (lf 945860934235734024) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 3350935) (lf 747678909788897300) (lf 3350935) (lf 3350935))) (node (node (lf 1826977) (lf 1135043458626453624) (lf 1826977) (lf 1826977)) (node (lf 8486430125394151096454) (lf 112155823800360) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 108807751488355205353373736) (lf 12818743364) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (node (lf 3375437) (lf 801730901410463780) (lf 3375437) (lf 3375437))) (node (node (lf 129205167055019) (lf 109955994943512) (lf 129205167055019) (lf 129205167055019)) (node (lf 8781650092016033906830) (lf 9298140896832749518900) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1990771) (lf 801715508247674888) (lf 1990771) (lf 1990771)) (node (lf 3506557) (lf 7305739408983605051434) (lf 3506557) (lf 3506557)))))) (node (node (node (node (node (lf 286725) (lf 3539327) (lf 8707691958588081111082) (lf 286725)) (node (lf 1053944578863022218) (lf 119852807553048) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 102158438020455122562727954) (lf 7527109351664846848054) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16577880275) (lf 7969822176946659196936) (lf 16577880275) (lf 16577880275))) (node (node (lf 5033271307) (lf 13086916648) (lf 129749620686916) (lf 5033271307)) (node (lf 64324987297813) (lf 1117024657037197336) (lf 64324987297813) (lf 64324987297813)) (node (lf 121510733373595) (lf 9150503904843137646664) (lf 121510733373595) (lf 121510733373595)) (node (lf 16846119099) (lf 11408850956) (lf 16846119099) (lf 16846119099))) (node (node (lf 99516339626117) (lf 123158389325888) (lf 99516339626117) (lf 99516339626117)) (node (lf 855786745484361882) (lf 8265123215508996046876) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1013431976714764448) (lf 105013292728332) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3326217) (lf 97866467393556) (lf 3326217) (lf 3326217))) (node (node (lf 1237135) (lf 918813493921251344) (lf 1237135) (lf 1237135)) (node (lf 57729259987013) (lf 1135019264605519912) (lf 57729259987013) (lf 57729259987013)) (node (lf 16040960235) (lf 13557555274) (lf 16040960235) (lf 16040960235)) (node (lf 3457359) (lf 8707691955289546227748) (lf 3457359) (lf 3457359)))) (node (node (node (lf 1597587) (lf 1116999919636250640) (lf 101167015591986) (lf 1597587)) (node (lf 11745452175) (lf 918834384642424856) (lf 11745452175) (lf 11745452175)) (node (lf 51133264076869) (lf 1008908577555349562) (lf 51133264076869) (lf 51133264076869)) (node (lf 112434676557187077582258228) (lf 129751499767816) (lf 112434676557187077582258228) (lf 112434676557187077582258228))) (node (node (lf 5301739535) (lf 1116999921649516590) (lf 120960372670546) (lf 5301739535)) (node (lf 135802102669491) (lf 810733699129049116) (lf 135802102669491) (lf 135802102669491)) (node (lf 68725718605909) (lf 9298239987019668127816) (lf 68725718605909) (lf 68725718605909)) (node (lf 1056879) (lf 1062950674377408524) (lf 1056879) (lf 1056879))) (node (node (lf 48932092846101) (lf 927853684363739212) (lf 48932092846101) (lf 48932092846101)) (node (lf 4362510365) (lf 98961818288168) (lf 4362510365) (lf 4362510365)) (node (lf 1990887) (lf 860285396368900132) (lf 1990887) (lf 1990887)) (node (lf 3522847) (lf 7969903248337021779988) (lf 3522847) (lf 3522847))) (node (node (lf 15100813457) (lf 918813493921382416) (lf 15100813457) (lf 15100813457)) (node (lf 58829174317131) (lf 1135030259721961512) (lf 58829174317131) (lf 58829174317131)) (node (lf 8389501005) (lf 1062972122102333528) (lf 8389501005) (lf 8389501005)) (node (lf 3318163) (lf 8707773020082839044132) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1105927) (lf 119859854393368) (lf 118759604551736) (lf 1105927)) (node (lf 92487031319406406334308386) (lf 123151745286168) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 66526426882133) (lf 1008916274136809536) (lf 66526426882133) (lf 66526426882133)) (node (lf 1117028513516142774) (lf 81368424022028) (lf 1117028513516142774) (lf 1117028513516142774))) (node (node (lf 1224996691971768328) (lf 1008913531129298998) (lf 990907373722501202) (lf 1224996691971768328)) (node (lf 31339772813337) (lf 837755298235498524) (lf 31339772813337) (lf 31339772813337)) (node (lf 123709890977997) (lf 113255469711438) (lf 123709890977997) (lf 123709890977997)) (node (lf 2023615) (lf 13556596748) (lf 2023615) (lf 2023615))) (node (node (lf 12550627467) (lf 1080977173353726030) (lf 12550627467) (lf 12550627467)) (node (lf 1564855) (lf 102258876825640) (lf 1564855) (lf 1564855)) (node (lf 7315693637) (lf 12819152934) (lf 7315693637) (lf 7315693637)) (node (lf 3326259) (lf 972858891157831700) (lf 3326259) (lf 3326259))) (node (node (lf 1026919682161262724) (lf 918813494458548240) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 42336231399437) (lf 9297996781644673400884) (lf 42336231399437) (lf 42336231399437)) (node (lf 7584211051) (lf 666607516205088776) (lf 7584211051) (lf 7584211051)) (node (lf 3342697) (lf 1062939679261524004) (lf 3342697) (lf 3342697)))) (node (node (node (lf 40134926016521) (lf 107212853395484) (lf 14764703812) (lf 40134926016521)) (node (lf 3825639475) (lf 1080976068271767576) (lf 3825639475) (lf 3825639475)) (node (lf 66526426767385) (lf 138546787287104) (lf 66526426767385) (lf 66526426767385)) (node (lf 140754200477880) (lf 972867685371379724) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 12013756563) (lf 1116999922454822970) (lf 12013756563) (lf 12013756563)) (node (lf 66524816023577) (lf 9150485866255372320796) (lf 66524816023577) (lf 66524816023577)) (node (lf 794719) (lf 9150666047623862812768) (lf 794719) (lf 794719)) (node (lf 17249050849) (lf 7785480204) (lf 17249050849) (lf 17249050849))) (node (node (lf 120957017759892) (lf 138551552344150) (lf 120957017759892) (lf 120957017759892)) (node (lf 1630279) (lf 136347495432232) (lf 1630279) (lf 1630279)) (node (lf 1108016365720617126) (lf 12819300408) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3195205) (lf 765702101170208804) (lf 3195205) (lf 3195205))) (node (node (lf 31338833174537) (lf 85766202163224) (lf 31338833174537) (lf 31338833174537)) (node (lf 15839494349) (lf 918833285802065972) (lf 15839494349) (lf 15839494349)) (node (lf 8855513644349823500462) (lf 6272640657369000624136) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 3424633) (lf 120957419880486) (lf 3424633) (lf 3424633))))) (node (node (node (node (lf 1138821) (lf 107212047712272) (lf 108863060230186) (lf 1138821)) (node (lf 7315218469) (lf 138546786926616) (lf 7315218469) (lf 7315218469)) (node (lf 1089990970752647314) (lf 1080963973643763766) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 16309182643) (lf 9127362568) (lf 16309182643) (lf 16309182643))) (node (node (lf 11476885643) (lf 131954482479144) (lf 13288407110) (lf 11476885643)) (node (lf 101716973625493) (lf 819740897712603164) (lf 101716973625493) (lf 101716973625493)) (node (lf 138003407790235) (lf 109956934828104) (lf 138003407790235) (lf 138003407790235)) (node (lf 8389566557) (lf 93466273333260) (lf 8389566557) (lf 8389566557))) (node (node (lf 98966046916740) (lf 138549404860480) (lf 98966046916740) (lf 98966046916740)) (node (lf 9224227823600260169882) (lf 810743593928343592) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 843877) (lf 12818350092) (lf 843877) (lf 843877)) (node (lf 3490065) (lf 8117396136133673811988) (lf 3490065) (lf 3490065))) (node (node (lf 2214830105) (lf 1116971880478343184) (lf 2214830105) (lf 2214830105)) (node (lf 57730333745221) (lf 119852807913512) (lf 57730333745221) (lf 57730333745221)) (node (lf 16040943819) (lf 122609103437898) (lf 16040943819) (lf 16040943819)) (node (lf 3293523) (lf 11006410788) (lf 3293523) (lf 3293523)))) (node (node (node (lf 1409359877) (lf 107214061027352) (lf 115460666966066) (lf 1409359877)) (node (lf 16040452239) (lf 1135007169977434136) (lf 16040452239) (lf 16040452239)) (node (lf 48933972254741) (lf 8265042167208377647162) (lf 48933972254741) (lf 48933972254741)) (node (lf 2023543) (lf 945830695518486536) (lf 2023543) (lf 2023543))) (node (node (lf 9731956871) (lf 107214463828020) (lf 14496366680) (lf 9731956871)) (node (lf 100617327796375) (lf 8264952078723155656732) (lf 100617327796375) (lf 100617327796375)) (node (lf 68725718605853) (lf 1008918473160163404) (lf 68725718605853) (lf 68725718605853)) (node (lf 115457138689183988937637950) (lf 557068) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 84628054252196339615170568) (lf 112163272966220) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 8389140509) (lf 1116991671687872552) (lf 8389140509) (lf 8389140509)) (node (lf 1925315) (lf 891817740586237988) (lf 1925315) (lf 1925315)) (node (lf 3309861) (lf 120956211920916) (lf 3309861) (lf 3309861))) (node (node (lf 417827) (lf 7379508356586416799760) (lf 417827) (lf 417827)) (node (lf 129206509478091) (lf 9150395804158429397038) (lf 129206509478091) (lf 129206509478091)) (node (lf 139104127639757) (lf 666607512983797768) (lf 139104127639757) (lf 139104127639757)) (node (lf 3473761) (lf 11006705700) (lf 3473761) (lf 3473761)))) (node (node (node (lf 9597689991) (lf 138551552344088) (lf 12348981304) (lf 9597689991)) (node (lf 100617462112403) (lf 918844280247222296) (lf 100617462112403) (lf 100617462112403)) (node (lf 53332287348761) (lf 112155823800384) (lf 53332287348761) (lf 53332287348761)) (node (lf 66528306077785) (lf 945837291111350284) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 1812111379) (lf 107214866481210) (lf 115456506396754) (lf 1812111379)) (node (lf 66524816023607) (lf 9297996768450533867548) (lf 66524816023607) (lf 66524816023607)) (node (lf 121510733389981) (lf 136347495612500) (lf 121510733389981) (lf 121510733389981)) (node (lf 8658067577) (lf 14496235532) (lf 8658067577) (lf 8658067577))) (node (node (lf 1286173) (lf 5772050467) (lf 1286173) (lf 1286173)) (node (lf 565315) (lf 1008908577555300392) (lf 565315) (lf 565315)) (node (lf 6778560549) (lf 105014769516586) (lf 6778560549) (lf 6778560549)) (node (lf 3522871) (lf 6272640672762163413028) (lf 3522871) (lf 3522871))) (node (node (lf 88859811120682653817520134) (lf 79170609250320) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 51132458639373) (lf 98961684168756) (lf 51132458639373) (lf 51132458639373)) (node (lf 7449960527) (lf 666607519426314248) (lf 7449960527) (lf 7449960527)) (node (lf 3408241) (lf 93469628776486) (lf 3408241) (lf 3408241)))) (node (node (node (lf 79791760605869320014209030) (lf 1116999920441557020) (lf 972892974139195460) (lf 79791760605869320014209030)) (node (lf 7852171315) (lf 1117005965339246616) (lf 7852171315) (lf 7852171315)) (node (lf 16644833497) (lf 1080987063388209216) (lf 16644833497) (lf 16644833497)) (node (lf 2056315) (lf 765703198936973324) (lf 2056315) (lf 2056315))) (node (node (lf 1220629) (lf 112161125400640) (lf 1220629) (lf 1220629)) (node (lf 12416630964) (lf 918820091662532636) (lf 12416630964) (lf 12416630964)) (node (lf 1843423) (lf 860280996443275272) (lf 1843423) (lf 1843423)) (node (lf 1157563659344281824) (lf 8117306064141126238228) (lf 1157563659344281824) (lf 1157563659344281824))) (node (node (lf 221207) (lf 1135026965952036954) (lf 221207) (lf 221207)) (node (lf 98531217785703672605851654) (lf 109956800512040) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 62129453998121) (lf 111063492804676) (lf 62129453998121) (lf 62129453998121)) (node (lf 3342661) (lf 7969759141945038684196) (lf 3342661) (lf 3342661))) (node (node (lf 57728185999397) (lf 1008892084880637976) (lf 57728185999397) (lf 57728185999397)) (node (lf 12322920488879339945998) (lf 8265069185507607035956) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 1657386792662171752) (lf 8707610875103090622472) (lf 1657386792662171752) (lf 1657386792662171752)) (node (lf 3539321) (lf 945847188998209574) (lf 3539321) (lf 3539321))))) (node (node (node (node (lf 1138823) (lf 900827137522073616) (lf 120957688315946) (lf 1138823)) (node (lf 303117) (lf 98960341893144) (lf 303117) (lf 303117)) (node (lf 64327403610195) (lf 900819986669961270) (lf 64327403610195) (lf 64327403610195)) (node (lf 68727597867109) (lf 74773770567688) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 1946296333) (lf 878301994572759086) (lf 115462277578826) (lf 1946296333)) (node (lf 99517749035156) (lf 918820090991149084) (lf 99517749035156) (lf 99517749035156)) (node (lf 9224371956933029609626) (lf 1135017065582329928) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 1153060609606910172) (lf 11945787404) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 5838675991) (lf 109964249694280) (lf 5838675991) (lf 5838675991)) (node (lf 8389140539) (lf 918829986595848232) (lf 8389140539) (lf 8389140539)) (node (lf 942187) (lf 129755190755340) (lf 942187) (lf 942187)) (node (lf 3326229) (lf 945837291111743508) (lf 3326229) (lf 3326229))) (node (node (lf 2214797329) (lf 7379400270195359711248) (lf 2214797329) (lf 2214797329)) (node (lf 12101532535098123534344) (lf 138546787287080) (lf 12101532535098123534344) (lf 12101532535098123534344)) (node (lf 15772246187) (lf 1564776) (lf 15772246187) (lf 15772246187)) (node (lf 3473751) (lf 90166933356580) (lf 3473751) (lf 3473751)))) (node (node (node (lf 2483134469) (lf 13086752792) (lf 11946328114) (lf 2483134469)) (node (lf 1966254) (lf 1116994970222805016) (lf 1966254) (lf 1966254)) (node (lf 64327672045589) (lf 9298077849736501100602) (lf 64327672045589) (lf 64327672045589)) (node (lf 8121147447) (lf 990866692597579784) (lf 8121147447) (lf 8121147447))) (node (node (lf 13892706443) (lf 1008913530995081268) (lf 129757136912476) (lf 13892706443)) (node (lf 7010591510958326464662) (lf 6863008536317934354460) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 68725987057741) (lf 1008918473160179788) (lf 68725987057741) (lf 68725987057741)) (node (lf 2105567) (lf 6979878924) (lf 2105567) (lf 2105567))) (node (node (lf 6107144219) (lf 1080976071694614604) (lf 6107144219) (lf 6107144219)) (node (lf 1024029) (lf 900819985864507432) (lf 1024029) (lf 1024029)) (node (lf 1597603) (lf 1004418176631062564) (lf 1597603) (lf 1597603)) (node (lf 3326247) (lf 7969939277134040809492) (lf 3326247) (lf 3326247))) (node (node (lf 1466531) (lf 9150395787665754980368) (lf 1466531) (lf 1466531)) (node (lf 8634058124478226456770) (lf 819754092523339828) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 139104127590605) (lf 828737101985054728) (lf 139104127590605) (lf 139104127590605)) (node (lf 3162467) (lf 8117513238520078680100) (lf 3162467) (lf 3162467)))) (node (node (node (lf 11208351879) (lf 89620667170844) (lf 101162855235640) (lf 11208351879)) (node (lf 102816619585683) (lf 1008916274136809496) (lf 102816619585683) (lf 102816619585683)) (node (lf 66526963769429) (lf 113255335444544) (lf 66526963769429) (lf 66526963769429)) (node (lf 113643749955258445950943320) (lf 1062930883167813644) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 5570256915) (lf 927843788759089210) (lf 1062968267100749912) (lf 5570256915)) (node (lf 35737953542185) (lf 85767544635420) (lf 35737953542185) (lf 35737953542185)) (node (lf 139103322218653) (lf 1080987063388209236) (lf 139103322218653) (lf 139103322218653)) (node (lf 8658034801) (lf 950284) (lf 8658034801) (lf 8658034801))) (node (node (lf 6241361941) (lf 123158389325908) (lf 6241361941) (lf 6241361941)) (node (lf 1630403) (lf 109955995140136) (lf 1630403) (lf 1630403)) (node (lf 7047274567) (lf 122606955954218) (lf 7047274567) (lf 7047274567)) (node (lf 3350935) (lf 7305658340891777351716) (lf 3350935) (lf 3350935))) (node (node (lf 819750800901554310) (lf 1008885487811346448) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 12249052438445024641036) (lf 1080962874132135988) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 16175194343) (lf 738665110243147784) (lf 16175194343) (lf 16175194343)) (node (lf 3506545) (lf 7969822193439333613606) (lf 3506545) (lf 3506545)))) (node (node (node (lf 79174032212100) (lf 107214597963816) (lf 115456506216516) (lf 79174032212100)) (node (lf 3825639461) (lf 136347495596056) (lf 3825639461) (lf 3825639461)) (node (lf 1794139) (lf 1135039055815114816) (lf 1794139) (lf 1794139)) (node (lf 16980599027) (lf 11140382732) (lf 16980599027) (lf 16980599027))) (node (node (lf 46732801155093) (lf 5637668899) (lf 46732801155093) (lf 46732801155093)) (node (lf 1531963) (lf 9150503880653881835548) (lf 1531963) (lf 1531963)) (node (lf 12987084341976450695256) (lf 891817738707189768) (lf 12987084341976450695256) (lf 12987084341976450695256)) (node (lf 3260675) (lf 7305658332095684329492) (lf 3260675) (lf 3260675))) (node (node (lf 1319063) (lf 1135030264486920288) (lf 1319063) (lf 1319063)) (node (lf 127007486173319) (lf 1117002666804314152) (lf 127007486173319) (lf 127007486173319)) (node (lf 108807456308923179341512744) (lf 122610042732612) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3457353) (lf 97867541135396) (lf 3457353) (lf 3457353))) (node (node (lf 1400875) (lf 100059182333976) (lf 1400875) (lf 1400875)) (node (lf 999912930287337614) (lf 1008905279020630068) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 16175194349) (lf 765686710423339016) (lf 16175194349) (lf 16175194349)) (node (lf 3391869) (lf 1062940778773151782) (lf 3391869) (lf 3391869))))) (node (node (node (node (lf 1204363) (lf 89619862044688) (lf 8117540263416377835562) (lf 1204363)) (node (lf 1433647) (lf 1008905279020367896) (lf 1433647) (lf 1433647)) (node (lf 51132995624981) (lf 900822184887844922) (lf 51132995624981) (lf 51132995624981)) (node (lf 66528305913909) (lf 115457848393736) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 5167620109) (lf 900827139535339566) (lf 129755928952906) (lf 5167620109)) (node (lf 93696104730989123407855638) (lf 1080949679992406044) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 53332555817037) (lf 8855446071655795523656) (lf 53332555817037) (lf 53332555817037)) (node (lf 139105000063196) (lf 945857082320945164) (lf 139105000063196) (lf 139105000063196))) (node (node (lf 12282159239) (lf 1080973874818842696) (lf 12282159239) (lf 12282159239)) (node (lf 483357) (lf 900818886352863272) (lf 483357) (lf 483357)) (node (lf 1990885) (lf 14966489108) (lf 1990885) (lf 1990885)) (node (lf 3490073) (lf 1062930883168206868) (lf 3490073) (lf 3490073))) (node (node (lf 6509830161) (lf 810727101253877776) (lf 6509830161) (lf 6509830161)) (node (lf 13490503816) (lf 1008926169741606952) (lf 13490503816) (lf 13490503816)) (node (lf 7584194661) (lf 1826932) (lf 7584194661) (lf 7584194661)) (node (lf 3391835) (lf 891802893152731172) (lf 3391835) (lf 3391835)))) (node (node (node (lf 4630814725) (lf 113262784528408) (lf 1062950674377506872) (lf 4630814725)) (node (lf 1966224) (lf 113254932676632) (lf 1966224) (lf 1966224)) (node (lf 103367511432038939215052822) (lf 9298167921729048674362) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 16712130791) (lf 747678904554258444) (lf 16712130791) (lf 16712130791))) (node (node (lf 1187857) (lf 900827140072210486) (lf 15838642284) (lf 1187857)) (node (lf 9076653868811560468630) (lf 837755296893321244) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 51132995575837) (lf 9150593979034708475980) (lf 51132995575837) (lf 51132995575837)) (node (lf 2056415) (lf 13288128524) (lf 2056415) (lf 2056415))) (node (node (lf 12550643867) (lf 1135019269370642508) (lf 12550643867) (lf 12550643867)) (node (lf 516155) (lf 1008906378532012072) (lf 516155) (lf 516155)) (node (lf 7852597349) (lf 1062954526426628132) (lf 7852597349) (lf 7852597349)) (node (lf 3506479) (lf 945837293393559572) (lf 3506479) (lf 3506479))) (node (node (lf 98967120789636) (lf 1116971880478670864) (lf 98967120789636) (lf 98967120789636)) (node (lf 8634058124478159274122) (lf 837768492375031860) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1135039063399416012) (lf 990866690986311688) (lf 1135039063399416012) (lf 1135039063399416012)) (node (lf 3342691) (lf 8707836070477622345764) (lf 3342691) (lf 3342691)))) (node (node (node (lf 1122313) (lf 918823944650850332) (lf 108859436351556) (lf 1122313)) (node (lf 8929043885775664726162) (lf 112155823800344) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 66526426865689) (lf 119852807913536) (lf 66526426865689) (lf 66526426865689)) (node (lf 113643749955257345633878072) (lf 90164517175308) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 12013707411) (lf 981891933633462330) (lf 12013707411) (lf 12013707411)) (node (lf 66524279119913) (lf 1134992876326354972) (lf 66524279119913) (lf 66524279119913)) (node (lf 1135030266232520860) (lf 1135039055815114836) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 8657969217) (lf 990910671452045324) (lf 8657969217) (lf 8657969217))) (node (node (lf 121506840682645) (lf 119859854393430) (lf 121506840682645) (lf 121506840682645)) (node (lf 97926681115943860034904130) (lf 5771886632) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 16040911015) (lf 1004418177570586674) (lf 16040911015) (lf 16040911015)) (node (lf 3506497) (lf 8117315080136474017828) (lf 3506497) (lf 3506497))) (node (node (lf 8486322024707295297670) (lf 9150593946049359642640) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 129757137707210) (lf 8265042163909842763828) (lf 129757137707210) (lf 129757137707210)) (node (lf 16040943791) (lf 8117306057544056471560) (lf 16040943791) (lf 16040943791)) (node (lf 3309941) (lf 91267250290726) (lf 3309941) (lf 3309941)))) (node (node (node (lf 109960827576454) (lf 13086752808) (lf 118755041148996) (lf 109960827576454)) (node (lf 64325255864341) (lf 136347495612440) (lf 64325255864341) (lf 64325255864341)) (node (lf 104576584825608357357895706) (lf 918844280918343752) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 16846315739) (lf 91267250044940) (lf 16846315739) (lf 16846315739))) (node (node (lf 83418980840614172431630340) (lf 13086933056) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 102816351084699) (lf 1008892084881096732) (lf 102816351084699) (lf 102816351084699)) (node (lf 12987084341976450662432) (lf 990896930509520904) (lf 12987084341976450662432) (lf 12987084341976450662432)) (node (lf 3178761) (lf 765693305077186580) (lf 3178761) (lf 3178761))) (node (node (lf 1269911) (lf 702640708586242064) (lf 1269911) (lf 1269911)) (node (lf 1035937878814244998) (lf 981896874993221672) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 7315742795) (lf 14966227012) (lf 7315742795) (lf 7315742795)) (node (lf 3391821) (lf 828752495953510436) (lf 3391821) (lf 3391821))) (node (node (lf 129204361715851) (lf 112155286634520) (lf 129204361715851) (lf 129204361715851)) (node (lf 50033618231379) (lf 8855446060660679245876) (lf 50033618231379) (lf 50033618231379)) (node (lf 8255348851) (lf 828737102790721544) (lf 8255348851) (lf 8255348851)) (node (lf 3359103) (lf 101166478721066) (lf 3359103) (lf 3359103)))))) (node (node (node (node (node (lf 155655) (lf 13086916643) (lf 828755797709619242) (lf 155655)) (node (lf 8633913991695749628042) (lf 123151745089560) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 133055538421954) (lf 900819985864589366) (lf 133055538421954) (lf 133055538421954)) (node (lf 16577880243) (lf 8707691939896383438856) (lf 16577880243) (lf 16577880243))) (node (node (lf 5033517067) (lf 13086933032) (lf 7785480260) (lf 5033517067)) (node (lf 101716973740197) (lf 1135039055815114776) (lf 101716973740197) (lf 101716973740197)) (node (lf 138003542139035) (lf 9298077857433082495048) (lf 138003542139035) (lf 138003542139035)) (node (lf 9298289549712696230074) (lf 945849385739436044) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 810733704834072708) (lf 131952334995520) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 1126004372998078634) (lf 9298167905236374257692) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 9445746397716005191840) (lf 105014366601228) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 3326221) (lf 828743699860488212) (lf 3326221) (lf 3326221))) (node (node (lf 1564815) (lf 79170474541072) (lf 1564815) (lf 1564815)) (node (lf 40136939708425) (lf 113255335444520) (lf 40136939708425) (lf 40136939708425)) (node (lf 16846266603) (lf 14966931530) (lf 16846266603) (lf 16846266603)) (node (lf 3490127) (lf 828752499174735908) (lf 3490127) (lf 3490127)))) (node (node (node (lf 7158066364012550996100) (lf 1134996725959720976) (lf 828760195756130354) (lf 7158066364012550996100)) (node (lf 16040452267) (lf 100061195714584) (lf 16040452267) (lf 16040452267)) (node (lf 64327672078421) (lf 1080966172667019322) (lf 64327672078421) (lf 64327672078421)) (node (lf 112434528969722038816768052) (lf 9127755784) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 5301723147) (lf 1135002774548742190) (lf 14093713490) (lf 5301723147)) (node (lf 101717107859607) (lf 7379508363183486566428) (lf 101717107859607) (lf 101717107859607)) (node (lf 51133398294557) (lf 9298276015816687157320) (lf 51133398294557) (lf 51133398294557)) (node (lf 1007735) (lf 101162854842380) (lf 1007735) (lf 1007735))) (node (node (lf 48932092846089) (lf 112161125466188) (lf 48932092846089) (lf 48932092846089)) (node (lf 8389140533) (lf 981883680853491752) (lf 8389140533) (lf 8389140533)) (node (lf 1892547) (lf 860288694903832612) (lf 1892547) (lf 1892547)) (node (lf 3178789) (lf 8707773011286746021908) (lf 3178789) (lf 3178789))) (node (node (lf 303139) (lf 79170474672144) (lf 303139) (lf 303139)) (node (lf 58829979639883) (lf 1117024657037197352) (lf 58829979639883) (lf 58829979639883)) (node (lf 110016824881924623630630988) (lf 122610042962008) (lf 110016824881924623630630988) (lf 110016824881924623630630988)) (node (lf 3375457) (lf 115459727441956) (lf 3375457) (lf 3375457)))) (node (node (node (lf 2617319431) (lf 123158389325848) (lf 120958627840056) (lf 2617319431)) (node (lf 92487031301390908245950482) (lf 131948912050200) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 48934106603545) (lf 1080973869248479296) (lf 48934106603545) (lf 48934106603545)) (node (lf 2039929) (lf 891794094777597964) (lf 2039929) (lf 2039929))) (node (node (lf 9731956873) (lf 1080971125167358006) (lf 8707854110164899299410) (lf 9731956873)) (node (lf 66524279136309) (lf 8264979100320919928860) (lf 66524279136309) (lf 66524279136309)) (node (lf 139103322218715) (lf 1008919572671791182) (lf 139103322218715) (lf 139103322218715)) (node (lf 1958111) (lf 945866977925742604) (lf 1958111) (lf 1958111))) (node (node (lf 14698111115) (lf 1117005970372755534) (lf 14698111115) (lf 14698111115)) (node (lf 1564847) (lf 900822184887795752) (lf 1564847) (lf 1564847)) (node (lf 7315693605) (lf 14966636582) (lf 7315693605) (lf 7315693605)) (node (lf 3359031) (lf 990873288862040084) (lf 3359031) (lf 3359031))) (node (node (lf 1368103) (lf 918813494592765968) (lf 1368103) (lf 1368103)) (node (lf 51132458688525) (lf 900818886352961588) (lf 51132458688525) (lf 51132458688525)) (node (lf 7584211047) (lf 81372987424776) (lf 7584211047) (lf 7584211047)) (node (lf 3244397) (lf 90167738957860) (lf 3244397) (lf 3244397)))) (node (node (node (lf 40134926082057) (lf 981891931620196380) (lf 852036) (lf 40134926082057)) (node (lf 64325255864371) (lf 1117004865827602456) (lf 64325255864371) (lf 64325255864371)) (node (lf 136904298930377) (lf 123151745466432) (lf 136904298930377) (lf 136904298930377)) (node (lf 1153058410315055288) (lf 90166933094412) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 14161240211) (lf 1135014320964337722) (lf 14161240211) (lf 14161240211)) (node (lf 66524279021593) (lf 9298059818845317169180) (lf 66524279021593) (lf 66524279021593)) (node (lf 778331) (lf 9298276037806919712880) (lf 778331) (lf 778331)) (node (lf 17249018097) (lf 738671707312914452) (lf 17249018097) (lf 17249018097))) (node (node (lf 270363) (lf 1008926176385433690) (lf 270363) (lf 270363)) (node (lf 47834058006599) (lf 138546787123240) (lf 47834058006599) (lf 47834058006599)) (node (lf 66528037642343) (lf 105015709335608) (lf 66528037642343) (lf 66528037642343)) (node (lf 3227973) (lf 7453250307880231714852) (lf 3227973) (lf 3227973))) (node (node (lf 57728185999399) (lf 900805692213133336) (lf 57728185999399) (lf 57728185999399)) (node (lf 1695823) (lf 8265060178308352278580) (lf 1695823) (lf 1695823)) (node (lf 1974385) (lf 91268592222216) (lf 1974385) (lf 1974385)) (node (lf 3449251) (lf 11140923430) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 1204357) (lf 837759150552727568) (lf 891806191687614506) (lf 1204357)) (node (lf 352269) (lf 819750793317302296) (lf 352269) (lf 352269)) (node (lf 1089990970752647314) (lf 1116992771199598646) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 1126035163082014898) (lf 945830694041976840) (lf 1126035163082014898) (lf 1126035163082014898))) (node (node (lf 13624369291) (lf 136352529055784) (lf 129755660517446) (lf 13624369291)) (node (lf 828761849185206420) (lf 837755296490520604) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 9224371956933029675210) (lf 1008916274136907848) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 114852675792889672658419804) (lf 828760191729549324) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 98966516703364) (lf 138551552344128) (lf 98966516703364) (lf 98966516703364)) (node (lf 4362559541) (lf 837765192095219752) (lf 4362559541) (lf 4362559541)) (node (lf 942181) (lf 1564684) (lf 942181) (lf 942181)) (node (lf 3522833) (lf 828743703081713684) (lf 3522833) (lf 3522833))) (node (node (lf 2214830097) (lf 702640709391581200) (lf 2214830097) (lf 2214830097)) (node (lf 48933166948361) (lf 123151745450024) (lf 48933166948361) (lf 48933166948361)) (node (lf 16040943787) (lf 14966997074) (lf 16040943787) (lf 16040943787)) (node (lf 3359063) (lf 945846087204765732) (lf 3359063) (lf 3359063)))) (node (node (node (lf 2483101701) (lf 107214463729688) (lf 120958225186866) (lf 2483101701)) (node (lf 8781505959233624260750) (lf 102258876825624) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 64327403610133) (lf 9298059835337991585850) (lf 64327403610133) (lf 64327403610133)) (node (lf 8121147507) (lf 945830696323792904) (lf 8121147507) (lf 8121147507))) (node (node (lf 11745239183) (lf 900827139937992756) (lf 129756868477016) (lf 11745239183)) (node (lf 135801968418983) (lf 8855247889082935050268) (lf 135801968418983) (lf 135801968418983)) (node (lf 53332555767885) (lf 1080976068271833164) (lf 53332555767885) (lf 53332555767885)) (node (lf 2105595) (lf 115454224400396) (lf 2105595) (lf 2105595))) (node (node (lf 84628054252200188107210760) (lf 981896879892283468) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 434205) (lf 1135006070465789992) (lf 434205) (lf 434205)) (node (lf 1925283) (lf 909832139095752740) (lf 1925283) (lf 1925283)) (node (lf 3326245) (lf 9932963860) (lf 3326245) (lf 3326245))) (node (node (lf 1351843) (lf 7527082309176361648144) (lf 1351843) (lf 1351843)) (node (lf 113813212455051) (lf 819750793988456494) (lf 113813212455051) (lf 113813212455051)) (node (lf 139104396091621) (lf 738665108095467528) (lf 139104396091621) (lf 139104396091621)) (node (lf 3490145) (lf 129753378816036) (lf 3490145) (lf 3490145)))) (node (node (node (lf 10134560903) (lf 85764591607836) (lf 945857084602859576) (lf 10134560903)) (node (lf 133602945179827) (lf 109956800512024) (lf 133602945179827) (lf 133602945179827)) (node (lf 66526426882121) (lf 1080976068271767616) (lf 66526426882121) (lf 66526426882121)) (node (lf 66528306077753) (lf 972858889278226444) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 3422724115) (lf 900827140340645946) (lf 990910673062690904) (lf 3422724115)) (node (lf 31339772715033) (lf 900805692213428252) (lf 31339772715033) (lf 31339772715033)) (node (lf 139103053766813) (lf 138546787303508) (lf 139103053766813) (lf 139103053766813)) (node (lf 8658067569) (lf 14764703756) (lf 8658067569) (lf 8658067569))) (node (node (lf 1946378261) (lf 5772050499) (lf 1946378261) (lf 1946378261)) (node (lf 581699) (lf 1080966172666970152) (lf 581699) (lf 581699)) (node (lf 15906676901) (lf 891817740988891178) (lf 15906676901) (lf 15906676901)) (node (lf 3277113) (lf 6567788577942053109796) (lf 3277113) (lf 3277113))) (node (node (lf 100617059360903) (lf 981863889644453904) (lf 100617059360903) (lf 100617059360903)) (node (lf 59928551661581) (lf 98961818386484) (lf 59928551661581) (lf 59928551661581)) (node (lf 7449927759) (lf 6272631650169745866760) (lf 7449927759) (lf 7449927759)) (node (lf 3441009) (lf 765703203097755686) (lf 3441009) (lf 3441009)))) (node (node (node (lf 79791760605869320014209028) (lf 1135014318951071772) (lf 990907372917112900) (lf 79791760605869320014209028)) (node (lf 29140480991253) (lf 5772050456) (lf 29140480991253) (lf 29140480991253)) (node (lf 16644776136) (lf 1117015860944044096) (lf 16644776136) (lf 16644776136)) (node (lf 8389615707) (lf 828753594659684364) (lf 8389615707) (lf 8389615707))) (node (node (lf 15944596496389) (lf 112163272884288) (lf 15944596496389) (lf 15944596496389)) (node (lf 136351858475188) (lf 8043699236229295472668) (lf 136351858475188) (lf 136351858475188)) (node (lf 1827035) (lf 860285394489851912) (lf 1827035) (lf 1827035)) (node (lf 3162371) (lf 738671709728833556) (lf 3162371) (lf 3162371))) (node (node (lf 188431) (lf 1080987068958376032) (lf 188431) (lf 188431)) (node (lf 98531217821732469624815622) (lf 981894675969933352) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 66527500509225) (lf 1564740) (lf 66527500509225) (lf 66527500509225)) (node (lf 3162439) (lf 765702103586127908) (lf 3162439) (lf 3162439))) (node (node (lf 57727112224777) (lf 1116978477548142616) (lf 57727112224777) (lf 57727112224777)) (node (lf 12322920488879339913230) (lf 9150512901047276126260) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 1657395039200723052) (lf 6789167505832317108232) (lf 1657395039200723052) (lf 1657395039200723052)) (node (lf 3187075) (lf 972868785957175334) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 1204359) (lf 918823943845543952) (lf 11409358890) (lf 1204359)) (node (lf 892965) (lf 900818886352863256) (lf 892965) (lf 892965)) (node (lf 48933972369429) (lf 900819986804178998) (lf 48933972369429) (lf 48933972369429)) (node (lf 68727597867093) (lf 74774575874056) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 42333143965709) (lf 837765199141748782) (lf 118760812511306) (lf 42333143965709)) (node (lf 101167217803412) (lf 85767544438812) (lf 101167217803412) (lf 101167217803412)) (node (lf 9224371956382669815962) (lf 1008916274136924232) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 140754468946156) (lf 101159633616908) (lf 140754468946156) (lf 140754468946156))) (node (node (lf 5838659603) (lf 109964249710664) (lf 5838659603) (lf 5838659603)) (node (lf 483381) (lf 819754091852234792) (lf 483381) (lf 483381)) (node (lf 106994141370981130044981282) (lf 14966226956) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3375385) (lf 972858889278619668) (lf 3375385) (lf 3375385))) (node (node (lf 4362346521) (lf 7526974222785304559632) (lf 4362346521) (lf 4362346521)) (node (lf 119310502125705) (lf 123151745466408) (lf 119310502125705) (lf 119310502125705)) (node (lf 9224444023324234301610) (lf 852063) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3490135) (lf 1062939679261229092) (lf 3490135) (lf 3490135)))) (node (node (node (lf 4630618117) (lf 109964249595928) (lf 97864320352306) (lf 4630618117)) (node (lf 16107552912) (lf 1135009369000722456) (lf 16107552912) (lf 16107552912)) (node (lf 64327135043605) (lf 1008908577555513402) (lf 64327135043605) (lf 64327135043605)) (node (lf 7986896983) (lf 1062924286098735112) (lf 7986896983) (lf 7986896983))) (node (node (lf 11745222791) (lf 1135014320561684532) (lf 14764900444) (lf 11745222791)) (node (lf 9076653869361651925158) (lf 819740898383806492) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 53332555702301) (lf 1117004865827684428) (lf 53332555702301) (lf 53332555702301)) (node (lf 2105535) (lf 129749620391948) (lf 2105535) (lf 2105535))) (node (node (lf 6107389979) (lf 1117004868713644108) (lf 6107389979) (lf 6107389979)) (node (lf 11658900736126495391772) (lf 918834384642424872) (lf 11658900736126495391772) (lf 11658900736126495391772)) (node (lf 8929278100447367282850) (lf 1004421475165995044) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3424553) (lf 8117513229723985657876) (lf 3424553) (lf 3424553))) (node (node (lf 1351717) (lf 7379535378184181071888) (lf 1351717) (lf 1351717)) (node (lf 8043708269824413548682) (lf 9150404814656219037748) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 9298240007368016167116) (lf 74771354189832) (lf 9298240007368016167116) (lf 9298240007368016167116)) (node (lf 3195235) (lf 945846089486581796) (lf 3195235) (lf 3195235)))) (node (node (node (lf 13355835527) (lf 107212853215260) (lf 1062950674914705464) (lf 13355835527)) (node (lf 133603213631667) (lf 1080973869248479256) (lf 133603213631667) (lf 133603213631667)) (node (lf 53332287332377) (lf 1117005965339246656) (lf 53332287332377) (lf 53332287332377)) (node (lf 113643749955258445950812216) (lf 81371645247500) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 5570453523) (lf 927848738104918074) (lf 120954064535644) (lf 5570453523)) (node (lf 35737953542169) (lf 1008892084880932892) (lf 35737953542169) (lf 35737953542169)) (node (lf 139103053652125) (lf 1117015860944044116) (lf 139103053652125) (lf 139103053652125)) (node (lf 8658034785) (lf 990907372917112844) (lf 8658034785) (lf 8658034785))) (node (node (lf 6241361933) (lf 131954482479188) (lf 6241361933) (lf 6241361933)) (node (lf 1663171) (lf 112155286831144) (lf 1663171) (lf 1663171)) (node (lf 7047274535) (lf 105015306387506) (lf 7047274535) (lf 7047274535)) (node (lf 3375425) (lf 91270471270436) (lf 3375425) (lf 3375425))) (node (node (lf 1035927981531652258) (lf 1116971880478851088) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 12249124504285601153036) (lf 1116991671687970868) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 16175194319) (lf 7305649318299359805448) (lf 16175194319) (lf 16175194319)) (node (lf 3539313) (lf 8707691956389057855526) (lf 3539313) (lf 3539313)))) (node (node (node (lf 900799099506311300) (lf 102265520603176) (lf 990910671452045380) (lf 900799099506311300)) (node (lf 7852204085) (lf 138546787287064) (lf 7852204085) (lf 7852204085)) (node (lf 51133398278219) (lf 1135043453861691456) (lf 51133398278219) (lf 51133398278219)) (node (lf 16980599019) (lf 945847186716147724) (lf 16980599019) (lf 16980599019))) (node (node (lf 46732801187861) (lf 10939433024) (lf 46732801187861) (lf 46732801187861)) (node (lf 3959840811) (lf 9298077833243826683932) (lf 3959840811) (lf 3959840811)) (node (lf 12986944728738600517664) (lf 909832137216704520) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3285391) (lf 91269397528596) (lf 3285391) (lf 3285391))) (node (node (lf 1319055) (lf 1117024662070427760) (lf 1319055) (lf 1319055)) (node (lf 1035941177416278210) (lf 1135017065582231592) (lf 1035941177416278210) (lf 1035941177416278210)) (node (lf 108807751456828358694338600) (lf 12818645060) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3490121) (lf 7969795170742057713700) (lf 3490121) (lf 3490121))) (node (node (lf 3959808043) (lf 102258474024984) (lf 3959808043) (lf 3959808043)) (node (lf 1071978770998050958) (lf 1135006070466052148) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 17248952557) (lf 8707628889501600137224) (lf 17248952557) (lf 17248952557)) (node (lf 3416479) (lf 801734199140040746) (lf 3416479) (lf 3416479))))) (node (node (node (node (lf 1335435) (lf 981874338628845584) (lf 8707836073776157229098) (lf 1335435)) (node (lf 11142328850567594852366) (lf 1116991671687872536) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 64327135158341) (lf 918836583665762362) (lf 64327135158341) (lf 64327135158341)) (node (lf 68727329169461) (lf 118756383326216) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 81000833945388945089052676) (lf 107214061338670) (lf 13556940874) (lf 81000833945388945089052676)) (node (lf 93696104730989123407757334) (lf 1116978477548240924) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 68725987057755) (lf 9150593976835685220424) (lf 68725987057755) (lf 68725987057755)) (node (lf 140754468831452) (lf 972878680487821324) (lf 140754468831452) (lf 140754468831452))) (node (node (lf 100065692762246) (lf 1117002671837872200) (lf 100065692762246) (lf 100065692762246)) (node (lf 1024059) (lf 918833285130780712) (lf 1024059) (lf 1024059)) (node (lf 1876163) (lf 122605479559188) (lf 1876163) (lf 1876163)) (node (lf 3391773) (lf 81371645640724) (lf 3391773) (lf 3391773))) (node (node (lf 6510092321) (lf 819734300642836496) (lf 6510092321) (lf 6510092321)) (node (lf 14497161352) (lf 1117012562409111592) (lf 14497161352) (lf 14497161352)) (node (lf 68727060930637) (lf 1004421478253002834) (lf 68727060930637) (lf 68727060930637)) (node (lf 3473755) (lf 8707755005684329529380) (lf 3473755) (lf 3473755)))) (node (node (node (lf 10000343173) (lf 13086916632) (lf 101162854940728) (lf 10000343173)) (node (lf 1466419) (lf 5637668888) (lf 1466419) (lf 1466419)) (node (lf 1777753) (lf 9298239979323086733370) (lf 1777753) (lf 1777753)) (node (lf 16712130743) (lf 765693303332175884) (lf 16712130743) (lf 16712130743))) (node (node (lf 1224988445433233416) (lf 918834390481076278) (lf 8117540285406610391122) (lf 1224988445433233416)) (node (lf 1515577) (lf 7379535384781250838556) (lf 1515577) (lf 1515577)) (node (lf 68725718556701) (lf 9298167931624653324364) (lf 68725718556701) (lf 68725718556701)) (node (lf 2056383) (lf 108858631045132) (lf 2056383) (lf 2056383))) (node (node (lf 14698127515) (lf 113262784577614) (lf 14698127515) (lf 14698127515)) (node (lf 516151) (lf 1080963973643681832) (lf 516151) (lf 516151)) (node (lf 7047258181) (lf 1062972118612672548) (lf 7047258181) (lf 7047258181)) (node (lf 3162419) (lf 8117540251321749930004) (lf 3162419) (lf 3162419))) (node (node (lf 125356406513826) (lf 7527172381168909221904) (lf 125356406513826) (lf 125356406513826)) (node (lf 1679437) (lf 8264979113515059462196) (lf 1679437) (lf 1679437)) (node (lf 1135037413930598604) (lf 74773770108936) (lf 1135037413930598604) (lf 1135037413930598604)) (node (lf 3178857) (lf 972867687250853924) (lf 3178857) (lf 3178857)))) (node (node (node (lf 22541666164743) (lf 918841536836894748) (lf 13556596804) (lf 22541666164743)) (node (lf 8929061900174174208146) (lf 112155958018072) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 66526963769417) (lf 123151745450048) (lf 66526963769417) (lf 66526963769417)) (node (lf 136905775325369) (lf 909817289648668684) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 14161191059) (lf 1008908582051905594) (lf 14161191059) (lf 14161191059)) (node (lf 66524279119897) (lf 7527172387765978988572) (lf 66524279119897) (lf 66524279119897)) (node (lf 9298167940976811278492) (lf 1135043453861691476) (lf 9298167940976811278492) (lf 9298167940976811278492)) (node (lf 8657838145) (lf 1062968266563715084) (lf 8657838145) (lf 8657838145))) (node (node (lf 87971467575444) (lf 123158389325910) (lf 87971467575444) (lf 87971467575444)) (node (lf 97926681079912863791333380) (lf 119852807749672) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16577781959) (lf 1062954527366152242) (lf 16577781959) (lf 16577781959)) (node (lf 3522881) (lf 8707610890496253411364) (lf 3522881) (lf 3522881))) (node (node (lf 31338833174565) (lf 9298167898639304491024) (lf 31338833174565) (lf 31338833174565)) (node (lf 14765629642) (lf 8855337974269622157364) (lf 14765629642) (lf 14765629642)) (node (lf 16040911055) (lf 738665112659066888) (lf 16040911055) (lf 16040911055)) (node (lf 3342709) (lf 891803992664358950) (lf 3342709) (lf 3342709)))) (node (node (node (lf 109960827576452) (lf 109964249595944) (lf 120953259130948) (lf 109960827576452)) (node (lf 3557072917) (lf 138546787303448) (lf 3557072917) (lf 3557072917)) (node (lf 121510733439179) (lf 8043699260418551283784) (lf 121510733439179) (lf 121510733439179)) (node (lf 16846315707) (lf 828755793682972684) (lf 16846315707) (lf 16846315707))) (node (node (lf 83418980840616371454885892) (lf 119857706909760) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 138001260109995) (lf 1080949679992766492) (lf 138001260109995) (lf 138001260109995)) (node (lf 141302345474265) (lf 1062954524547579912) (lf 141302345474265) (lf 141302345474265)) (node (lf 3211529) (lf 7453250299084138692628) (lf 3211529) (lf 3211529))) (node (node (lf 1269903) (lf 79167521751056) (lf 1269903) (lf 1269903)) (node (lf 1035941177349128326) (lf 1008918473160097832) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 7315742763) (lf 13289119814) (lf 7315742763) (lf 7315742763)) (node (lf 3457357) (lf 101166076067876) (lf 3457357) (lf 3457357))) (node (node (lf 837765199679471754) (lf 113254932480024) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 63228026216531) (lf 9150593965840568942644) (lf 63228026216531) (lf 63228026216531)) (node (lf 7852679251) (lf 7305739390291907379208) (lf 7852679251) (lf 7852679251)) (node (lf 3383707) (lf 7748461266753439596586) (lf 3383707) (lf 3383707)))))))
set_option maxRecDepth 524288 in
private def p30065 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1d263f38748a39f04f40af51cd8c4e472e1b08efb8ed61f7256dc0cf15b53be677c8efa844b08940448202a3931c4c3ee51c78ac219928e2c5a90b5e14da8e1c05b0ac60dfa8e0c1b50cf619d413051bf816e02cc0134361869a0d828dec0130a3e07028ddc527003644ea8c0c4e50dbe13e2603cc07082a10bc2158f14980f301c211841f1e2d301e79a843720d92cd6603918113f60b2c59a518185c246027edc679099e1a62603ca39180e0b3c5aa440b86b2102a77cd1bb1df210dc7ed51bb8846107c77951b9835e01048c68519038146de211906ea36b10dc2119070a367051c0558188a3631b5c27491ad07fa1e6c3ce87ff0fee1e9c3c8916302d210ea8d7c21b02b146b609b867307fa11ea8d5c67b060d3bb67768f8f1dce10747c944fd89ca13f28d4c45d08aa111453c51a78baa174c29b47e58fce1f928d2c4e5032612cc27c51a3a34646944fc82cd13e9469617282d31665468e17382d105c628828d0d1a110560b9443e51a185ce0b8c41a4dcb86262d2a6decdbd02aa055c6d64dbd9b9605446de519f80a23fb601f80749fbb3c7c83e841720e930e67a49083084243225a0c6b10d721a5256dc34d007603f47158360881718342054a2b968228aa565cc3915b60c445654efb9df63fb42108fdc9a3f347c6d184211af9102e074840aa33b29241888a34911f223c48582e11095466e293801b03b50c261a18308981f010402880749683303c17082cb1681303e5b282cf181d28ae5158a0b059229228ccc013003601d28cbd1892319465601f81092327005c03a519189da11b28c7c261004e07e40a2830aa31b01440ed518b89de101a8c4c5610aba1b2a123c1ad048d30e618e832918512c065808c390626318a8c3c35901be102a8c2c67b06113bb68c28eeb08323bb28c2c43308423ed2619cc5115ea0c4c61951258dc644928c1c3590815460651182c9147145fe2a781c0a2fb1554024857700d645ee3e187038f4a1c0a8bcc03f00f51de615d811d00f51ce63bc8738a2ef028c11051758342135c8b8430b86860c2a8b9c3430cf60c2a8b8c13d02c145be2ca8091040945b629f8576a12717842ee85368a171bac28549bf937e025456f505ba12641e41c5905aa1270e441c39092a2d7119464b516988a611342288c9e976f0e4429f8360858f0b1c8b4916b176a0b945db516b85960b4c5eb5169858e287c50982cd142938d62a283628ed71e943b547138f4a1c4a715c76d0e2b1d5438a4e139c5638d420f8e12a2cf148c2928686a2cb146c28e8686a1d7158c87541d38d7e1aec0e9822ea2c7115427c43f789da02c41fb51618b960d04051821ea2bf139436d84faa2bb1cfc388515ba27a1b843655159845e022c05d83b88e7f1fbc39f41c3835e0a3402181c2a2af02c40655153a2a641a48aac5492179454e2a1854520d5103e074840e853b0cfc14e51518dfe1d928a7c441089a2972893c33b224d4536018835ea2970d5402b80bb06fd07660d8805b045607628a4c2a121d5451e220844d14ed451683183cf1d99450e09f813b076d45063ab913f8ffe1ce20c3c179030e032a38fc7f70e3d44f633b86750a6d44ee0d881d8a1d706c48755133a27241a4899905ea27344e41e283c31da544e684e83cf1d8944de33c84cf0d3544d609a847ca2670f241e18eaca21b13c405d910c87a30f4483483cd1da50f461e583d11d5944c67f483cf1ce944be76790b5079e4192896c4e5033e449c27d912b8eba1ebe3d887aea2530cfc1649127833e0d22341c3430d0644962e986ca82cb13bc1a186850d95058e0b1817302c9448e1398437019e03fa890c2e1059e302288fc5410375447603487f18e521bfe3f886fea237053423a868909c119ae33d86ca8cd319ac3588668a2331e3c3ff87168fc31d9c3e3c7e10f8d445e290851b0405445634586288def1bdc3ed8628a227152401d843706c5444621180d101fd1fae0c9817109f21c843ff87a6821f0454319812f0cb6042e38e87b10fd501fe087800f021501f603f800b00f9443e276850aa20b0d5c882510981b2041a882c59501220ee206dc683060d001600280032211036606d80d90311440e2ab91050aee1cc68818730a21b178c1fb510b84223da234fc4f10bc60fea34ec69d0d5e1a7a884c601048d1cd627883f68df71bec39a51078d5a17c43fe87798ffe1f2a3b7c7ef0ef11bc6378876ea20b001400085570395440e3f787be8eff1f4c3bf51018aaa0db23e0c5770de71bcc3e047418dee1d0287fc02b00623ab23b8c6f30ee106f60d7828d037943f62a79084a1f706bc0de41c1835e070287cc7ef0e6107160d781c4a1ef155c2bb50f5818a1c2e3d685c18fa61c2a2dec5c10a3616f2879c11d0236009a878c679027e124a877c0a3018543b62d283d781320f5a875c05b03b543a614480dd04b90b1e87490eb05be0b1c51050eba1d2303c1628a48a1d30b6416082d71455439e22b8455088229f2872c3171845438e0ba817d02c132f65338cbd089a32da870c13b027e0eea812d0e1204a09b482650e184ee099481a50df82ee05fc0b04f7b870a0e441c68e1a9c7738ec13b826504ea3dea86ec931125b0ff44964f738d6e1abc09e83089c7738ec13682811ee538ee7c38269204d370e86e8dc3005600bc71d4dc3a1ba370c01a8daca1bb00b401980391b5d) (ReplayFast.packedGroup 6 0x2ac40d08bc3165a2f5c5588c0323be2ffc36f8499143e223a5e1d1711785498601f810ca483082473051b3827e13240b04befa1f606fc006911697870c445e14be98f261eaa5d6d1b307d926d61b983f883f72f5c1888bc3180619ec0fd823d0dc61a620fdcab11806477c5ff86df136a067424c84d7099e13ec5f483110f5a02645e185c1248204f433d830b01822eb40fd81f9014a0eec8868beea4bf3b3c10a8faa9807300c1958bd6a4bb388c6ec81e31bcd2ac6558832917ad496e268850882b303cc0ac52598f3a1ea292bc1a309a6488a92ac0a50181494e2f3823aa4a3485c1b051df8dca477a927c78f0f4e13f2926c6070c8904e609c813b004d287e1708a1ea497044c097524988f61054347524783120ab411752458f3a1e0a921c7cb0bdd44d62b68065226949060ce80a301821c242e0913f0f5a13ec35286d1043e300c0fa81f7178648fe09e9172a467475c09851618b96028c3d387ad227e17043e891612466030291ec3a3247717441f652398cfe0c2491bc6070d9548d62e8821ea467084c2f7523180860712917c577245b1bcc394522b8eba1ebc27e51b3a3660302914c0a30181489e360822ea44b12e436884faa4471bac28452218b16080290fc35b20bd1dd63ba87aca43b1e4c21e51e1a3c217ba90dc4fd23ae04ba90cc6e509a2478a90bc72f0ed91c2e38584fca42b44fc38452138ce60e8c23e5211a3ba04ba907d0f3057548363428496a41718e408c843ca413086474252079d12086480f5205826e11f212ac2550569480e028913aa403045409751ff8a9e06fa8fec13f092947ee2e483eca3f3158c1be51f782fe032a8fac66f08f947ce1d78092a3e30eac88651ef8346134c28445f382921a1424a45ed8be61a942f651ed899214228f5c5d90bf11c36386875ca3bf13548ef51e98fa217c28f3c75f0fad47963778762a3c7069428451e1a38613f28efc1a30a11477638e875ca3b717242f851cd89f6470e3d787d4a3671e0438451b18ba2088289ac0c3226a17c28d6c66f08f5468e1e28f8ca343068c88751978ed61c8a8c7c7b90f4d45f604480910e6943d60ce809921ea13ea8bbc04d009e06228b1d0f522bd45660b887bca29b03042f791358e1e1f5a897c5d707f144b62a491cc8a2f1f2428b51298bae17e2892c0a50185448e02090fa8ea31d443d9511f836a463a3f5c4e50fd5440631991b08ef30d143bc50ef871645f27eec1b1232d38d61ab9158821f114c0874bb7980e3f72515c6d722c5223e19d912c87a30f44897480589de46ca401c4e7235920060188bb68cef19dc89247ffa342223a3fec34122ed1fde8d18a2a8feb0d3471a47ef869a45323f3c4e722691f4e1a791008f63069c88f47a58dbe44a23d0c03b22450d2619d8348843f0d0410f4761833643ba27dc4e509f50dbe1a7836e853f0cfc14f41cd835207320e5c1a9039508861a082208377069c0dd4249835a0922122c1ad04890d7e1a6835e86bb0d341ae4363869a0d8a201c35308050db61a7836c88fb139c23e43ed89d60fb223cc4e708f11c863b087208ebf1d843af47518ec21d423a6c7610e991c3e3b0870e82e31ec40b847878f621e1a3bbc7b10f411c363d8870c8eab1ec43bb471d8f621c723a9c7550ea51cbe3aa872e8e0f1d5438347058eaa1c123a2c7550e8900263d280088f1b1e943c647d18fa61f423c2c7d30f091dd63e987748f271f9c3c947738fce1dca3edc7f70fe91e763fb879c8efb1fdc3be47b98ffe1ee237cc7ff0df11e6e3ff879a8f1f1ffc3c747818ffe1e023a3c7ff0e8d1f263e487da8f471f243d1474f8f921d3a3dac7ef0f691bbe3f786ee8f171fbc3c546ad900a1ab23dec8030d591eee40086ac8f731ff435645178f72145a3dbc7b70a2d1ed63da85168e4b1ef428b47238f76145a0b8c72302e11c8639281708df31c840b840098df2002237ac6f500111bbe377800885f70cf417d447b89ce11ea21dc4e9087510f6274843c87d713ac1f543ef89d60fba1d4c351075110161a9840489f3139427c44f589ca13d227bc4e509ed08960d98224a303067c8c051ab868646aa285c4ed0a1546360d8918ca30b0d0c8c251498ac645228afc19d22bd074e36f9126816f02dc0e9514386ae450a207c60d081d444e1a6911281b70d0c06d50f1899e43c20dec043037908be1a3822e837f06bc0df43fb89e20fea0ffc1b303fd080e0d98202840306cc100448f89de123a1dec35707790ede1ab83b6876b0d5c1da50e9836a43a21fac4f107e90fce27883f287f313c41fc42b7868a0ada15dc34505750af61a282bc880f0d64203430d86860c32183c343060d0c161a1830483b706c40ed41d78362075a0eec1b103b908160d9820484b306d412c425d836a0972204c359081107560d881d486fb0d541be42b5868a0ad215cc345057109860da826084b706d412d425f836a097a103c1b3040d0dfe1aa837e86f70d541bd437786aa0dda1bcc35506f10ee61ab83b887770d5c1dd440d86b21032283c4ed0a0d125e2778496892713bc249449189de124224ac4ef092943861ab90e08a0b13b4282450389da140a284c4ed0a11466e1aa91c2a3170d648c5516f836645ba29ac5352335476609591d78f561c663f3871883b3158c0ec51d580760d828e9c0ff23a338ac1b047378fce1cda3cbc7b10f2d)) (q (ReplayFast.packedGroup 6 0x7540eb92c1002a148c1a18347040e082467642419a8a15fc6a282410b0606ea120c7290de6351496f8d6b0aaa090412185768f8b0a5c3fe829084830d1432782f11ac507766a292df048207722bfc1ef0afd07766a283e7010e099450781dd0f8a1cbc0dd803d25a21f2a507c34503da07bc96082f119e107760ee8d7a8f9708246a64583805e15fa0eecd4507ce021c96f81dd25a208246a741dd9a8a0f9c01e808704ca06ec396876b06c21c9c37885550ee215d42c18421085a1b542f38d45010e16641a28347175e0774022836d06de172431985ef0f9e1f2c3c9913f08764a740b781190442283a5d7c5190a4616ea2c1cd45010e09941f387710aaa00f40dd872d0ed60d8438187270de216642c192c119f11ff61a183450e73037413045838daa01243e9806906da0dbc22381950b92160c39c82e5175d1ce608a928d0217042c0954583a57a1ce43fe43e79a524b7c6968d3b068a0d1c9608ceb03aa075c2cb8015002e148c2928d2506860d1c1038d21035a01241c28555069a30143b186f106da0f9c1dc91831a5e34cc2c192e0980b0d3440087ef1a8210c420f8d391a66103423f8d2f078a341a5d6c47f080d2c5e9638b1695b710dc56d42c7868a0bb41634771807a1dc40dd47d3809201aa163c6b7068a1b1433282c71ac91ede680864f19e1099613182590f6e349413292c51a4d1ede131826904b24b441048d488ae748b42b947718e521bcc96645e9a4a206ea2cbc343068a0d1c3b881d4810f0d0c1a28347010e165c2f48771802e098429281d68bd30d141a381d48b2f0d141a38d251abe07542cb852306860d1c00a8207041a35222cbc345068e075a12cc343068a0d1c12d82590a4a005c0ee4241848235ac121c38b0afd090696f838507222eb2043c0871a7636a410c8d12810f021c12082430aff4b04679424384864b0467f42438b2e1edc97485e90afe090a2f4c5970f6e17a430187708f6f4b0467b4771807a4b7c1a2834703aa075c96087d3002a148c67a8cfb0de20eec1c2876308fe0d7c1e58cfc8bd3165c1a685e9035a1edc3b887d3a5be0d141a381d503ae4b0402280150a4633d467b83b9070a0f9c3e945978742165a2f4d2df068a0d1c2a9855503ba014467a45978d7e0d0c3648345068e17a4291859703ba00540ff4bada58233d22f4c343068e08341008243a58233b2120c087258233aa043d2df06860d141a385e903de07540eb8d291a5a34f402280150a46154c0188391040e34840438d2f07720f9c3e986f10ec62eb43f740878afe0d340d68343068a0f0c043835f0ec61ed43778243048230122f4c5e925be35fa2f4c5e91a612eb61e78d068bd335bc5d6838b0bd21fba5d6c02f0aaa0e2c02483470eda1d9438286f300d2494c2ba45e9805e366c1e783c325d615541c580490e4e1cb439486f10e061bcc3e9806b00d215d40ca80a50bd22eb2975c2690f614ba61a183470b2a024410352e78a32075a972c02f04e21ec2945d22d0ae932f665e8cb52516297a971c3450fed32f665e844b08a6298a4eec541245e1ec24eac45308c627524ebc9d7131a11344ee417189d602a40b852e18c061ed296fc345068e158c02d81dca5bb014c03d52db80a60df261dc313065a30ea96cc5f904692ebe1a28347175e0b4c50852d786860d14074c0e90c1a098296ac20103fe146c00681c0a5a71adc3628664a5a30d0c1a39220a59f19340fd52cd870a15548b652cb81be0432964c343068a096c12c851d001e0712929c0bd24a54b1e96382c9059e2852963c9f305962c6a962c34505d94b0e35b83450d8a0bb433252c1868a0d1c95fc05103a94af62e585eea53b114c94e52bb867a19c43dc52378c1648da95ccf09209a0a147bf52b78dd6478a95ac1a50a151c46377871101f948ee054923aa56706840b052b1805e07ac2a5827b0fe301ac3f881baa55f05243428492a55b02ac0568026a4b71b9492d470d8e1a0d22955c64305794aa6368849f09f54a9e24e83a321314a960d18506a54706948875255833a4952950c19d09f94a7e31c8119053d4a7608a863308754a6e25c8b94a53315341b05297a1e6009c12682b8a51f15ac8295057a0ae414c32890daa0af19343299056a2d7114c22e8cc8a2d315a45d04a79a2d22a0c52a844f14f145a68b4916b19c51126224928ea52b45bc0d98497011a050c102852d004d4a4e2b591da88931184224521b8332486a948c199025d4a3e9478c9908c62942947c44b089a2962224c45f089229f2946c6330cad4a2e2318cbca513039c0718188a50f15b41ca4a878b462a1a942c16122e204ec1025283807e0422940c343027a06224dac0b90bae26d293fc13d0615487608c8639243a1d6293ec5e301760fe293dcefb0c4149e609d91f3816a47ca93bc3af07bd49d608f8188a4e7098c9348e3aa283162c101421fa282087a902c673240949c609e91848eaf1d5c1a452438f72490a937c047039949b6031812e80ef00fc03b526b8b920fb43c287aca4d3037412c526786b20d5c2485265875649928a6c0952299499635786b3092a05fc39a52638de61d92919c16321be058491980caa473068c9115233807e01c409c5211a4220d22601c34324712ffe01f9177004d2f5e8bb807497871c64596c75906912ac60c9845701e648cc8d24a1f8b6617e20fdcbd703f6) (ReplayFast.packedGroup 6 0x45e26d5c53f007a36aa14ec6350539382626492389c07068c2824dfd9c12380c20f8dfca5eb01641bc52f38b1a0ef2978c4cd08194bbe2ad837a9e8f015c0c440ad834202b40c44e19886210dc7a34e0b9c163864977838b20cd386670c8e0c9c174bc470c8e0aa5e34bbc82c4271870a3e6a137c27104de0a1481a427184e23cca977c391070e423270cce23070a38626b3c08703c6077c6b352ed83060604975d23704bd4b9e27880b103114b960cb812aa5c306c41aa85632279210e25084f8908321044218536a5bf4b7c9708bcd01e228fa970c0f701e6285296fc9e5154a03d456a50e7861e0c4c5564ce3a1ce2a0c873844719c549962ed8536875713141d592650a1205cc0bb84950d761cd2447c6df111d4b5e2d086cf0bdd4b36047848507754b263708662a24f06848ab4d8d80720a148934d7f9b1a35fc6aa52c78c02091a927c6d70332493c94e526f870a4752934c5230401494e3c787e2a4a309e40dd4d9f803a0ef26c0c4ed1b3d351e2788d472336360291aca071406110450051c9a51606ea8cec0410381458e175846ca27f07bc0dd51158ece1f1c2d345e9807a0e342f44dab83da06ea6d3d0f90df9369601e85e88fe3011c3f84d118c423442691c19d22c51af602181c08c4313bc27886211afe085435e8589077a0034107917f1a45368600e800d021135d62ff86269ad3010c87d4d3fa27e1d9269bc03f2326043269ac3910fdd34ae2ab804703d2072a310c6210d7b34746a08d990d7a1ad40c186c30436368410a8d3f037a36ac6b4866504ee193c0fd828b061246448ce8da5082a4452310cd1d0c4200d46d346219b0e34ac10a8d411a6a36648e48d751a861da420f85ff0f9234dc31383310c4134de323864d232234da695cd87042a34aa8e4c53f0a7a35f26d3c029006e45fc6954d898b1608126c3c04322fd35d66c38d751b12107c6c64d759b321ad427686c3078a35d41af86631b3f0e042354d879b2a361a6bac3c51b3e0d7c8e48d749b3f0f141c6835e9b17067c36f8349225646026bacd751b16369c6cf841f1b291c2e38580c2a463018404f522f8a9e070a8fcc03f23ef014403d51e981ba097a8e4c4ed070211c28b6c58b0b7145ae8e185eea27f1bcc2b847bb8caa1f943dd5115a27e13b488a8ccca27f13b47824b3b96b60b2c59d51278bfe356c8885115889a335a782c46322d536a608a8199089a1b448ec84f89b37146c10246f78dee1da2120c519048136561e283629b0714ac2064d7f89de13c46b7c0910b2a0ef26b6c6a509f535ae277840e9abf03740864d5ba39218a26acc0a9246903e671580f8843f1b7c89380a90ba2087a6a7cd4f069117c68e185f09a9f47a43ad4d49873201ea6a2c2a105d9350627780df81be10223c2c601019e0d843b1876d0ed21cfc38a8784881f0d642074d3d808245fa69cc54f246134ce2c483b49a5f014c1bc4d2d8dca13549524d258d0a05241854d21865a0c8451740058a921f643ee873f0ed600141b04d1b80b647e2335c6e30cd503f6067860104e603f48ae82489a2b498c2ba4d138ca6079c2bb4d0982e647da4ebc6e923c527564ea89d69a0f012c0e54d01841637da67fc6e70cc633f636085f899f7119c2854cf98cf2123a67bc58b0b7533d6111914099e3179c2dd4cef8b120ee2676c2030a4644ea675c595077533a60068202980b136409f84e2956b04fc24b4a0f8dc211ca138c2711e091ff610c8e2484b30a0c12c81510fba1c4c88847cb8aae49ba3dbc555071615da3d8c6b90d621a5a3cac37706fe014c1cf47858f921d3612487a1064218a20b8c1710f791cbe6988209042e34249688d148d5b1d7c3f6464b84921d143924649956a072454745c58ebe0d222cbc6d90691160e06f81088b031bec3b6457f8642308a1f3c28725910e961a18345051649a212cc4230bfe4452121c51d0a5616fa0eec41f0c4d021e04382431b2a07746a281ef2582165c677408783ba3514043803d0b05021e6a2824303ba36542a08087077e356c12c82630f624b043968d6f19f21dac1c8835e86db01a48bd857484873514960836d1ade35140ee8d950a82021c1df92df04860d7c67c876d0e5e0db40ee8d9503de4baa1b6cd45258207740178cf8867315542ba41dd9a6207746a242c78376485c1af4265810602146a692e91ad9091613d81ba810f351404381dd868a0d1c0ee4243870a0e4467a41dda5ce0772120c5230b7d07761a2834703aa069e00581c081a71c0c3e94087810e034c2a0853f1a51034e6bb854d1a75021e6ca8d4507ce021c13280d31a8a077432392df068a0d1c96081d70aa635ec0d381ef1a01069e01e81a683bb191c96f8345068e4b040eb85970aa607746b58cf31aae07bc1c5922f25c9077696f803d0486069e0dd87710e5233d4379839122d9034e6a283e7034e0b1c043826503ba09041a6803d048606ec393872d0e521bc439f87030ed61bcc2bf83910fde200421b841f0f6e1f2c8b685750c92192c30987b50b8a034c02487d306da0dbc03483a5014a4a741f687850f29034e15f8d4525be0ce467492d11a36353c14485811ab21ab417b874d04920914069829e8f970d141a3855303ad1ede96f87b70aaa360c96b82908f6f0e448b6864f1ac915fe043826507ce090c96092df068a33d43b882f10f6d090e1a2834703de))) (q (q (ReplayFast.packedGroup 6 0x48ac0e9540d81ba0422a05c3871d7d4d6e9d9935b036a49929adc2532765309e5248c7318de06649ad940895b32b6418e8c26a8131b6c8f05407a3864da261ecb070b861b0461e89eea80b0ca41888ac6a8071acc3608664999b33342268a74a3533c148d48a6f94de29c2a00c14b03114ece8d593b323093ee61058fb8998305d40c280ca987b1d6c3e8940328021b7c2f78cc1161127be5838c3d057e27bc9e38aca93df0ca44f754038eba1d6c3d787d128021b7c27d540199ca4ffe36e85ee987b0d2436e8c3c8bd310ac2f453fda72e0a5a61ec32916110e6e1aa839a960f1d440cb819113d92aee55d8315065a2b1a55dcc3d06262c1a4f7cabb059627ba9fdd3e104c1410e3be87a88d5b0f1482146598d5a19629fcc3a31d894fde3199158a3fb13248fe53f584fe3cca9f9d0490c9a41329f8d04527df42c432790aca7db16142db53eb8fb61a3a9f4d3e1004d4f9e0b98508a7cb11bc95a53e3889241129f0c6c90d8e03849ac53df88e641123bac77507294ebe1aa93aea7bb2b5c612832118e14f6e81a82691f614f662ad837e9e3b0f1478e53af86ae4ebc9ebc0b107e92abe5578bd5184e0c6456c4c6d8dae1b646364751833e064c0cc89e485f71d4417d53d588ba114c6464fa5949e29442228a5894fb29f4228846508b6333253ecfa514ea110c53e53d39c3e418c1c890aca7a3156c1bb53cf834a141a2f2c5190bc9409e135902694f331d456c8321184d11262248a78982f04540898c16978329140c68ad68bcb146c2f24aafa79e2abc1898bc0a79f0c941878ac8a75f149c9d753cd8b1a0ee242dc8eb10b60c94457458f8b1e080a9e5c4b716f54f26046818894df112c53753c7849646140be82b8a7774eec38b53c5894204d43f5509d8b1e08023cbc7970eb91f8e1d1909c8e97013c08f410b88ba042a38ec29d0e961d1c3d7871d0fc628ac09584350cad4f0e3ca8398a783072494f53bf80320dea9decd2509b54eee09a86f8a77305d428453b785ae07ea08ec2b9056e047489d53b5860e4c1e9838308a767051410142578d761b0412b93aba7560af29d8c0f306b63c4a9d7c52d0bc94eb623392a2a3af475c27c53ab82fa0c329d4c5850b714e9e09e93a584960c229d1c1b1036a0ada9d0c5850b7549962ef9264a73f094c184539d8d9a185c32b539b896603cc27b91d702513cee79d84131e394e6626991e2a72f1b2436380d90211042e07a861d02154cb612782b6a51b093c15c51d988ae066407991d92349493e17586649f3b115c08a924f251a108c996465d9f3a0e1c7ca46598cba1a8c32c53958da212d427a539383923be29c8c08904054e3e8c184969987330c30e8beaa11742b4831838521154916909924524794e1e0cc8113270d4e3630f81faa0834124820838520714e2e1fe90aaa713133c8fe410b8216195a9c3d1d909ed4e1680b839120114e0e25b9381812e3b3a9bfc11908754dd635986c126e909be1378fb11dd209cc7ba537d9da2193c76a537b9b763b441c88eaca6f31b4425884f8a6774cec64e846519c94dde1388faca6eb119c3315119a23204ba806d00d070a4022138c2711f194dce1259184a6e3092c8c2817d05794dbe24a848f0286460a9b6c31d1689330625b8cc0a6d718cc21e53698db613f29b3c6db09e9145e28b8628a0b7131c24a4f7ba0b63dea7c4c39107163e229b2cdd91f1a0e447d653638aaa27729b0c44d19954d7e01e8362867301249928338a6bb036408f535b88c2118c624535981ca06229abc149028210329aac03d006a3ada9a9c03d03751d563aa87d4a6a34084805838520214d3e7718eb7070a3b02683ce2521720e2c84745598ab2341a0b4d009201a0e1c6f941318d761acc34b412d826205a4096534d85ce291a59fca0916c60b2c59f4fa5889e11645374e699f2e39a41e28fa4a69728245c8845717414d262d08c52a68f16842d18c86a68b0ff4927533da67a2a1466d845719c94d0e02d913aa2a3454403753418b42168c5c2533f808e3e2a2bac5571a561cc42ba533da67a2a0422a8a72a67b118c22e8cd49ef738c47bd8e10a67711842318ca29c333c6c70c8f4aa673080c99bc00d266b005403d533380a2013c15e53318dae066423184fc9f3f3f147cf83851f2d4cbe3a4929e8eeb1dd427e532da3b213f2995c63926530d9c21e532781ba0972992d17b00d1435632790d4a6474a242064f8b806201a48a887ee9cbf397c7c583c91cb9397e1e783c31cbd4c867c683cf1cc1369e0188391008e34ac6d38068a63f06840af531d970216945d4531b96ce4c6618f8b44a62f068426e5315843a34aa989c05306f54c4630080cf0491345668a835ea61f2d9c19a8a90a61b0a1c184530b819e4b1a984c01504054c1e04682028bd314fc2f442598a8609623b8c53f0ee1440622591009fbb4b047ee4e35868e38d2976c0e525d9210e0c9884299c746a4671513f8a8244fa927c44b249d494601c92509b2b00dc6ca526f8a7e49ba335c3430cd548f6054923ca42704dc9094a2b89ca28aa97fc54d25fd4c1614692c48f9707a43e551ed834647b28d9c1a3236548960c9922490030d34400530381da3442980c0b1225d43c627790f0a5ff00f41af52fd827a0c3297dc0110026469a69ac53f1a6936362118d8ca5f311fc1dd5233834248ca97bc053072e) (ReplayFast.packedGroup 6 0x16ec1df8dc31ba6362c97f8bc1063a308a97fd27525fe3bc677594551de13bae20f84371dd54bfe2a692ff0ed21f2431182151dc949d6a2882152831370e2e18dc29de71b24363829501b211b49cb82eb02b649d2773cee71de6078c78d4ee59cfa39ac0f18ee4a8573e347ec81e320cd50667388e5d03c63ad27b6c549007610dc8e5862a97832b546c58afc88ab2f0422a4e379eda38da541c2e31505011602285f5026140668859018a7ff06443eb516b834a455a7f9c0f31e470e8c5a7c3fd1e4517162e281910fae2d3a2e2ca9d0b8a27827aec6db22d64d9a6e5cdcb1eba07bc0f08ff2a6c35134a229361188a50643eb5361833237f22aec55d03ad30366068a7314f7110453d4c0d88ae4d82523cc0d059e291a8e6d1cd120a1f5c4b751cd9b1650244844dfd8db647342f74b7596aa2dd417289fa8faf37f4a0845c5a7fe1b740cb85c50fad501612591aaa6db111c5cb520999c628045c98463171d442e885820d241144765aa888f16e136fe2a0838b00924472022c045026136c66df81e71b612cde4fe8b5705962cda903cb8316ae0b3459b51e7844e08d28f0cf851d4a082c8024dcf9b9e50c27b6d2071eda084c7324dcf842608646e74e37a03e3b7c1058fbc9bdb37b47fa8fc503c238da6f6d1e11bc2078c6f651e183de516a6e9d4051ba5408e10a8ecc9f9308d47b8c0af01953dae5b0832915353d465aa8329152539be5d38b6305ca2822736c5e52741399e033812e808b08d42f185e1008a399c7364dc39b86511c6c5936c9cdb08d405780cb03421aec1138d09061601145834e6786ee382a719cdb9070a36fa717c56f0ada336a6fed1e727fd0116022839e9beb3d941078e5c9bdf08541048e6c9bd708246d94de59ee23d9420f8f6a9bbb10c420c8e2e9b9737ac6ee81e31c65370e4f08a9b23c22a7237fce6703c239e2022c235008a178c8bf800b0c1b4f641ce40458d8250e46608045057634241c08263017a1aec11a821d015e089c065830b03420a5c14880dd04c2183435986c10cca4ec43fb8dcb1bfa1bfc7c18f511b4e3df237fc6ff1b6a082c6f746ffa04650ac737820b1f9101162c28045035e45fc8de854f050e504c00785bb09961aec3608235212610243074045a872342405e86bb1bea0bac11a821d0bc602bc11380cb061606841ce93d9002e01140058108808b098c14a840b008a371492e8dca8dfb37946d781cb841e373a022c40b1b860e042c2839d27b2011400b82610a3a16ec1df925d1b9601a477c86fd0dfe43e439481cb0a1a06ec7c594509bcb518c1058de4a8c736c40f18dbe9f83399c0f48e589ebb3f040f48f5ca04715042a58ee50416408a777cef903c23bba6fac23528c20afca1c8d0919821aec36080af044e032c185818b034a068417882bd036a093c6fa546186aa0e726fac6bb0d661a6424c85c3212616d421f925d1be9517e2a48fc6a8bb27f45c182e516ad516e7af81e91f893c2e0238ef89e0f3c1c787841f1e15503614b940d0521516614b82a1052942162a2853f1f89151e2a085470a9a4212a2bc55d2275413e35d8696a07f1574115913aa077155c0f189dc9b9b00c48964da783d2369a6e4cdc9086e10848274dc9a07e108c81d4dc5a8ae37146e4841f1b99515ea2b8437084238baa2bce170846383aa2ac4211f6d372e54b8dcb16b550ae0f0942a9beb511c6c58ad91f4a2d5a6f2cdf503c63792a29c5ff0c513bbe77c81e91f8e46d477754519f1e3b9c2118f98a89f0ff40798f28a89b29544478a388cb315ac32c4b4f969e0c4c54e54018d921b1c9cb8295052e4f84178824b0546500264bcc97088e2952a25c5e30469512636d91d8a88f2d8454d831316995116623888f193950fe70f8fa903c23f8a9d8d3b1287d510ea2181f103ca3f9aa21d04903d23f4aa20cc4105c229329d8d44127623762a20c1e503d63d5aa1fcfd31efe0784700543da0923f4c0f48e00a8772b7c1948c40a763077c6f34c3da07238041c89048984f2e045048b9127622a724f7c5c30d822dcc61389ef187a32742b590ac97832f0422f846114152f06503846517452dce5ba8b7316e227ec36b8bc088ab2dd45b6845516e150e61158234a86f2d545b993ff0faa1ebc8c0832916e2477c5495393982631ec9c98bb2a4bb50d492e4f6f9ede07a40f78f4c9edf3dbc0f08fcea86b50d40f481ef1ead50d67d681e11fcd50cea199385a70a37caa19c20926c950c66d9820d1b5d50be1098f68a85b082c8104d019b8234046f0542b808e4472903c20d240d50a62a0911c8ccf1acc3608666a23b00bc88e81baa2a31fbc0189150a7d306d49f45425807610dc8964dd3a8522b5a64ccdef041a374a583d425159e0c7460e4a7d94fa32623a8cb070ea117c636d85f0a8530c746125427894232aaa12c32906222afa7d2c6db1f49478636d8bc1833247823a8c7511781508e575845713d15086769820f2031196636c86590691507e18e8c1ea83b1b24363941ba51210229eac32906222b224f7d4190dbe46043d9875f13de0d24172832913cd309e6138c45188228e462386d703323e962d191e099333e949ea8c93088e3262a0cc19f032e2952613cc2718a2168c63954178d921b1c9914f379e6e107c78c541582120a5aa09c6bb0d661a62a08c6dd0691470e9b391c30bd9503e0cb8128a457)) (q (ReplayFast.packedGroup 6 0x114c32d470d8e1a030a8eec061252247740e95451822a18cc36c83490eb21c643c987e525ca4a742118656a6d70454229936aa4db0654936544da3ba5042351c6a306914a8636d92a09b230b940e9406d8dc6175c50f80b12602449c029806d0bae1cd437185f90b5243846b2d179263d1b1600f83ba89e30684065406d8bae1b8c2fc930106e226d41aa85d701621cd427886e3034216cc2d485af1b2210fc0368537227a1b14365834525920bc43fb8d64a8970d1417887f71ace349a6c8c6e30bae06842d785a90b664c041b889b506aa02c439a84f100da14dc89e80cb03420e5c3628d910d951b1687086c50c0a19040c490f1023e01be00e83ba80db175c2d980b10e6a16a400f83bb21e214cc0119182800301bc000806ca88f15243d086011ab551160828162a87316241de523ba4762db2a1bc37727a250c62af86caa19b106421890cc9c33458c8da8e18965715a4595542d836208baa0bd16f045d489e91382bca82b134c701405780ae0de29a1d3431e5d43961ab852d0a3e16e41ee4bbda1ca0c8c1888bbca1cb43945e65163a2c6421a9dfc529277d2f86a0a8bc706562f82a0ac3230662312aa07c633089e4ca29fec5190a4616e29f1c079009a014c1fc53dd86ee0df402b8734a75b014c03c523b972615a45c8465985c619623c3c5870b711cf635d86af0bf104066ac923b0f0e1cf207dc6e9221d000e080800301f52a3e18a8a8ea713301498f84e2a6873c4c1c28f20a51b0d549fe524795a630841908c58a40f2a445b3832116892c2e18a8b0a95772aec9ee51e78db61b4463a513f8ada17b2880cb732081421681c838d209136362a58d8c84b300cc12c505b893644027c0c54d210931b636a8c6c9d5f19e482d4e9f8c824a32628c02f227d302637493ac8ccf19e49c4464b8ac64d0a2f0c1ad0c9517161a39246808b01147c085e10b8a4cdc1f283e10996306497945c598121acc95180451f024cdc2e28c090cce178460c93cd2266338c9f14c198bc6175c11a4c099f0217146044b73a40e30645b98c5098330b241718c189813500c2374b7385a230222f8c5f126d117863598eaf25463abc2e28f81008a17d411a91e72872178c2f09313280634f42cc85c31d3e1124845940116e53a7e69e940308923a7a757c0451f021714a018d3d018e032423991df1d5e0a5aa00d40103da079c7ad54019f76077c7f753ff85c20b8c53a53fd8ab614da9f0d13319c751749f08ce318a14f8617182e714754ebe8248fd303c63dfa8f0d04b1d360f3c81c5019a21647827c0c1310bea1714a018f80a00304fc9594f81808a34f403985c51f0206948ef8235015e4ff27c0c0451a7a161403985c50d761acc23682910d320a5c06e8f810b76135ca0a4f818a3208d41cc85e30f293a7e7c08e9f041640027f8ce9b1ffa082c7bf4fbd9fce077c7d64f05879a3a6a671c2e114cd3336007801700f529be6718a6f199a335a537cf0514dd171609885f50b893d9680c8ed304163eba72ed0d11f7a078c7f8420d841a08641098f64841b3a041068e5ca6c34d8454a4c31989e30c41898af2a6c32d241898b568b8b1714098535b9f8a50b477152e7a2165082846c1e31da10e2684690590712419a846c38d070642324f7d063079a3b322e2c6c10b8a4b9c9648585008a27bc90c85b526c2178c9d7935b213a4f829fdc011003201ea9f4c1e322c54f8669e844920254d8697389ef24321b042e292c9008a4f542248599057e170ca09849926c14f5602992eea72f3ea47f1cfe303c642b24f7d3a10d82171497392c90b32011435d86b313de34b434c84992896146415f85c3262611249b0d08b26c127bea2586bb0d664e8434c849925ce011428c93130b8a166495186c12592112484589eea12f3b3484b83c520c5404e7d48ecd0416404a97fcbb7180e10b42098f3c981b303466a52e7808a01c42e282350bc64f641cc527598be2b542508c5ca39b45bc1ef45c5808a34f42e282349ecf50448ee940e9d0f37d4613cf69041e39822e2c5c5008a17842f19313015e1aec3598699087e16142cc82bf0b863a1c0d2921909aa131c11582270b761474a0b8eaf1ece4ddc6f28df5184e2a5c9ff8b5a9ecf1aec359869909321a2413185c30d8250dc583937105e2191ca158df51f623db47744eaf807e4e5a743c5c508d539b6028945687830f047624e6b895612dc6684de5978239b46f2820f1cc6107c7354e6d842a0824743841f1d190b1e2a6803d058d1b1e2118eae8b8b011469e82bf008a01cc1cb86c7034a4864359846723be14242638071207e1b0417893710b8a1b2473680b107ea4e5ca00808f052a0a8c97345c58b0a166402285c30bc602bc1da941d272e34f411385c5239a2f046fa8f4d1cc2083c1e28f669e9b31341948aea9cb339641078f4c9beb08541048def03c63a2a5e0cbc11be9473677c92751dce2b2c8b1856b15b34f5456c5163a19a10847a545c59dd617145ad4eeb9dd63bc4779c209042a3a12775d4511783082410a8e808d8f011469e80c9018e01cc038943928263bcc14486c709ae4c7c9d0813b0a3e4fa2363cef327c20a2424c8381087e166415f82630d921b1c2e1875122c60bc4323811f03122f040a291cd27d13b9e20f84371dd6078c79c4dc39dce078c8da90869783102c24c85850b321a249fd85fb0a3a) (ReplayFast.packedGroup 6 0x155c68a40cd829e033407f4da58a9a369288cc453022a44649b55305981201d296cc5d727b14a76058948ea50f113427e4bd58326128427d4bcb9796285458d81fb05ce08c45ea856b05e641225e5c23117aa28546048bd3250e066436d805d09fa1eb43e8929d072e2f3c5e6927d022a4e6c5e58aa50b92502496b8fa50b322f647838bc8a53b28546048bd3250e4a7415f8668a53b08c45ea8c0917a61b6c50a805d243604545e7528788ae2f3292cd3690f561dcc94342478c02099c12351d1a3a2000a689c5571a25468e1e79028a2c3164424183baa2ab02442ca8202a28b181420640d381a61cb25e2cbc506222f62860c6df178542be91b8260818b08a489d40bf817e05ac0624721867e044c390507b82fa0c2223ec4fb24b211f2839c3db22191bfe0f786fe9ecf19fc9cf4f3b83ae075429193089e0f135c34e41ff83fe02249e44e7d88c213f273bc6db22c24a82701c481080d36166e48f0699874e4c5b44be397c64e34661483b91de23b40134839907620e40134d7b87fa4a725e1c12d032e2f0a301c0d70c0535e68d18fa09aef419c1e790b89ae739dc20f8e7c9ac716241dd4d57832e51426a6c113032e3d9a694d35d031134661e28d849a1b14bc29085be99e73a6c356c6ad207131fe1ef943907c9307e629831f183d30d6195831118692cc62a2915494eb14fca2f4649879e3eba227ce0309a64ad48ef85bd14ea42bc2278e0309a6068c07d864918fe29d453f8ce300e241141aa81a3221e1ac407d82f305e22cc40c280af0162192c3ca82bd0a520a2412c4b31834603ec178910f0d5e0bcc9d381a309da443c35b83550d664ad411a871102720624153822f28b61e5428c81c1166129fe8a290ae94eb068c70184d3256a03ec8ef8a6714fe29d2673c2e3269932de54282e118e529d627681a32932380c88786b709a631fc2278cb719ce02c4a0d80fb14ce0d54038864919e606c4875813903120a9c8f090a920d242e4209865314ea2e4c1708c6299e7526470184d3196e33ac0d1910f0d664ad4063845899cf1e5429183b4996f380c26981a301f644cc5334c7f8732113a598cecd04323ea2544c2e1151129fe5988a7f0b46169466e4b318b4616946734a7f888a11742d28a7e94cf2cc463f8cb7088e299a63fc44508ba297a598ca5d1952114c6584b118a5e14842db4b0f8a5a147c2db444f9c06134c32481a3221e1acca4c844f19d62c3c99a83b6961f4ad405883f91a3611661178234889f4ad470184d323be16f40d1910f0d6e1acca4c80fb09da0fdc8998d2f089e10240639288889f16f42278c7d190a31ec6418c7f088a4d1c1fe90c0889f113c845844308b232da227cca91962113c8454711836650b2324c1a3221e1acc70184d3256a526407d91df001600340078073007e010438885bd14fa1024324927d076e44cc7668fa914fa16f48458c7b04323cea388d2b5046919261bc837d07ee148c1dd43e7868e1bac2ec86ca874b0d1408d935904cb18fc15c424d849a0ad212cc13902bd0836106900b1f2e082c75b40e981d234a410b82091af24b446a640e981d2355c04382651ac60a6c1a1834504b22cc41888b3284cb03a46ab93051a3209940bc81811a1a057c0a883a505ee3534968821b1af10e960438343068a1922074c0e907ce358a132c6c90d6e0d1c1328cf31a7a4b62132c08706860d1c1d28265161d0e9604383471aee07a41888b1084cb07a46bb4259810e079c6bb40e9810e0d0c1a280e91a1e0e946b982651af634641a980d1084600cc13e871119e634f412c8d788e2306a402381210e2109661a1834501d20e946b98d7b04b234627a1c0d924c13cee20b8f4320f6108486044179e7610b420b9072a947065c0cd898aa9432bac65984b91959091e2ab829b03ce15dc3df90f90e7e07340038246a93f34f40655473802a51ca6cac41f1b2a3beca2944058bfe1012a4ec1a30a1544ae950912b2821526e25288028f231e743c853bba77604aaa4cc4c91c05050e0a381428a0b069428243f187e60fc439a549782921a141845495873a11caa49c17502bd050e0a1802687e305fc1f884968d8b1b1429b54918cf2125a906c14924194f9e37284c727ce3aba340c67d0d0214daa47c5d70e69523633c8698a91702c41fc52f988fe4be42958406a913088c32554878bea1b2aa42c39725b5520e1458d5ea90316f4a3fc6e525454b7602092dca8fb175ca3dc6e70bf151e600b8108a8ef179c11e424583da0912a3ac04100a60e5c03d5473801a01d2a38c053073151be6668108a4a307b4928546d808201ea8bec6eb0a05180e301824697d34da45f4843c9f13175c8be91409bbf0d1431f86ca99d702446754dd580b63752518c6eb0bae14240bb83f88cbb28c47c4865c9baf267403189f2935b285c03089ac9bab158c1bd4a319bbe37541c28dd69387270c0308a5a9303019c0328980916f2a4c03089e691632d1c0308a308c3318644ad897b0c3a22da30cd38d12b21864458538d8c2e4e32302c6090c0a1b2a7c7c41b1f1d3ed620f8fb497c732cc5f18619196151ae33d830ca29b19bc252868e831f063c8a65469820604148df5467861203ac342867f080d46c605491b0a4571b7c0cf922aa8cb18f431d8536a3bb0b848ee545d8dce471431d86648e1b066c386545b8bc645bc1fb54558c66)))) (q (q (q (ReplayFast.packedGroup 6 0x11d426c47e392020d5c1ac8fc08fab23ac482868906aa0d5c1ac85e71d8e126470e93d711e61f544778b0f0fc624047e0d20d20b91f5647589051d8e126418d889b0b961b4419a885719e2133448088fb0bde37f47ae87d50f9a059c3bb87db24913b1e2f388eb120a0cd442b8689294e240424f8357216a0f7c5874e1d8636226c2e58ec7102523ae19a88570d1223ac67cc4d321c90f761ab83dc91d71a2447788eb161e33e2475c33510ae23ec47787891202068c1ab835907c623cc1d188eb19f623f448583fd0c2e4282678c35706b219c4a5b4b4f8636226c1aa83570b8617441f988f287c70d541ab921486370f8c18d8e1d121d0c6e18d921f169e240425c84cb19e12d3e7e083e310ae2d3c48284a103260fec479831b22be33c490fc231121133c67e0851f0a5a33c28afc5990b6624242e48dfc969f0fec479831b243223bc876890107460f8c42b802500260d5c1ac88fb106a042447e80f3169d23ae4778357243e23aa876c4c709710f8e18d823107c6243c48483fb11e6147c29685b906ae0d64876920d120244d447785a106ae1f8a876c90f20bb0c7c46643e386360d5c333890107f623cc118890920ba0f8c47785a30fc5417628f852d06ae16ec26b83de9f830d5c1f0913311dd0f8e1ab84d707c53b2615481da9d8f06746fe4e5f8b7644ca6f5c44d243535b6422920d1065233e1ab8359119e483448c46ff8dfe3f02691c11512bd33e61ab91328f3f46641cd477f8efe25c436d89768eff1b5436b896e8ef7437c117470f9bd636ba25cc35706b233e21f6c5c928110f5e0308dbc87ab0f5425f84b912a90f5643184b110d10c6e18d85d90e1d0c6e1fd88f310260d5c1ac8d2311de0c6c466920d12020e8c04c83571d890c6e18d890507f623cc69183d510fa243a1eac3d5063624144098d2311de1c3c91c8857012e130476743d58636241440983fb11e6348c477887d121e0f54190885687ab12641fd88f30f1224041d192130f3e1dfc876431b90260fec4798d2311de0d541ab8359033a457c24c83d71202483446683d507da243c368867109f61ea43ed831b07d21dec48588fb0c2e1a3c1e1905c8ef71c3c3738d2307da1dea18dd15f0932204c1fd88f3033a0fb448786d109f61e9c1ac835707ae240490688cd0e1e13ac95d862d0d4a242c47e863911761b9c18d924f11591dee28f852d0b7e17e2352c63311f90fb61ac835707ae240490688cd21e20c7442b43d5a2be1264409819d07f623cc69188ef014a0d5c1ac877b1ada0f5472f86a507da1e043d388fb09ee104c7634e5f90260fec479915f093206746b692a909f535b64098d23013223ba1ebd15f0932204c0ce83fb11e6348c47780a50746397c2cc83d70ef71dec3bf87810f5a35b41f64e5f87f623cc69188ef0746204c1ab91bd0132397c10b8ec8a2bf0fec4798d23102623bc1ab92a71202529c9c188569a471c3c691890506ae457c409922507b94aa63d685c124a948960ce83590b3216cc48786d1244a1ea43ed833510ae529c480849f0cde1a3c83290a5083e23ea912d225255252ca8afc3fb11e6204c3878d23120a06740528499226a16cc48786d109f61eb42e0915f10254fe6266890111f6185c8a6515fa962030a89ac35707c1348e69184d1121e495c70ec33510ad348e1ab83de90fb23bc409835723be4f9c42b8901012e4fe2387c70f10f91e2626494a68e1f0fec47989090b92204c052835523321c3c48786cf297a44d41ce88ea8e1f2424409870f120252c4691470fa332204ca58890907f623cc052915f120a38748fd87890e1e030ca5ec19510693876012801b0042004c1d1883b09a20d647068e1d1c42106447d515f9a4624040ce80c30b821eb48af849b11f5348e1ab83590cce19e442b848f0932132c26388ef120a025c69154bb899a529aa5cc59f0bdd0fee2f183faa96f233433794b5a41a2402a59c901294e215a1fdc35506ae02ec1fd54b1902620d4030887ca95f0d541ab85d707f542fe85f9077083e433aa54c359217e41dc2108f3ea94f04fc93354a58976128c4b65499a256218a90ac5d707e5356692a92151ab144ae47d912b294d439692b90e4a25744ac8ef8954a25720fc0cc94a92956526446c88fb294a19ec28f852d0d3a1a6437189570b7644ac8ba881aa95b04544a854ab889a254234fc0bb0d3d52a647d94a78656256aa52c2e1110909961258264a9330c4447d545f889a477208ec63f056e471c08e4e698c12101a72fce5f1cd1516e17382e3149550b682682751f612f7634986910d9511965ee846508be28725eecbdd08c6285a9e4c3db0e694e7e12582f28eeb1b6c2b4845f0ee93cae83190b1086e3caa57dc45f0ade1dd225bc49d096e12bc57d539b811e0ef29c9c55f25b54e362408686a6bb12d42578b94a6b3069407d42c585ae0b14599534d8b0a161c3654c3f89622e125c3c2df16352c2e5c68b8716f64a9c5c74ac9a21a466a53cca7916162b241968c3e96170c4c5855335876e44ca8e5c6e92341338622b8ce09f2f09e42168da49f03151c7c08f970a763e5286ad0d521a1434e1a380b3011e062278ccf1f084e3c6282ac55f06fd35de6bb8ed09e97472c3144f41a0aa3d2c21584371e813d2e7a5842d21a541561469054a61300ec1af5055a0a210ac82a42498c0209220a7c0370a7e) (ReplayFast.packedGroup 6 0x1f441ee88a512464af21eec0971202247c3bf89770faa1eb43e885ef123e25dc18d85a112f60f74194886c87bb135c1ee4901812e25c44ac890112d6126c48f877f088613d241dc47b128d0f7604b89711202247c4bb844300420f74950883b10490f761ee87ad0fa2166448f89770faa025c3bf85ee92032404a5d886c920313944bd835906ae2402491c59907c1247e48f85b32269247e4bd859f8656040204bc59f012e24e492b884b90da256401280131096243e08480f31212242e789841f1e6524261ac8f28812f167c1f1894712b20d5c1ac8963012e1e244b583a307fa425204bc59f12b2258c42583e3128e0094009835706b221b408480f3012e43b4791896a812f167c4368097256e0efc1ab835912f61384480d20d0642239204bc35706b2025c4809095078a3b2a04bc59f07c6251c412835720be0e8c4b5878910da025c75649018b3e25640128013083e10844b183fd12d6382443ec1091e65167e4ac835910fa24e42cf897b23be21b44808825012e24167658ead083e3b52480c59f12f643b44b5887d127225641aa835706b24f5c4a383a3212a0ff44b1459f90fa24e44bb895906b21a242cf8b0f217a41a420f90a890fb24041df84d110fa0cd44bd490186ae0f7c4ac893911fa1b9487691df23c625ac436882509464e0247ec93912ee25641ac897b161e12ec2cf90c72102107c86c48fb84622292479c53f24de15548cb429d9042116c273879f0e8e1be4479829d026e08fc93888e087d71e9c3c087ab0f26503c1b3816f07d523ce434879f104204d422d86f891df18cc4b248eb833a39da467c07b1c15233616d82e703f522ee319895e915b13a4273895c88b70294051845a91370d5c1ac8d6c90cb18cc43241718ba205c242dcd910201215e9f587a8907711ec63f46d38dbe1b4c4ba48358ad6441a3cfc33b06820c6c450445b92860fec450444388b620ec22d879f106a20dc221883e906b111c22889148f3f216c42b843f0f3d116e41a895f12a210fc298851f0a5a149c420845d08b6258c48b879f98121e7a41ac9510a62147c2968527106921f643684d31271216e2298445107d215e4ac8447109520ee41d8955295620fa41dc441088e211a41ac4571081204e7c3900704163a9a3efc23100f111de0c186ca87ab0d641ea94a9083a10cc83643d586ae0d6478b8f251e6a3cfc23b841907a91d160e2801b00260d546a446038a9a4d4a0eec5490c02180c3a287df03b91f9e31f82b68fc70c6c44f4507827a0c121eac35706b2254c25c9267294e123c4ad81730d5e141c1ea479d821a1e7221cc35507310e6e4438367110507161aa8f7b03890c3e12582b7056a1ae483d41c5861e07141cd84390a6a204c3f3887f1fde07940f087e31f751f9e43f81ef03e207a47ea87e71eb5204e1cd887f1bd238c40f181e71bb61f9c7024439873621fc40984391c6207b48de8dda88730d5470d839b06b2245c7148439038a38141758101106e247c0cb86d92421204e1cd8917038a46f4409883505d6040441b891f032e514448a483587364114409c87f03d607c47dd47e78a3e070c3ce89148fc73d0448a430f8736384443f907903de46f47c841c5873607143f187e7115e0c3c1cd883705b621fa187c1c506b23ecc1ab8fa3115e21fc41a830f102611dc4674835863646ec7ad81e91f75204e45783271b16216c4918d2d12351fce24f8da88fcf376c3f1c39b115e06e443f41c58a3e004c0e247d58b9617244a383fb11491e761ac8c0720fa1e0e7a28421218508ee19f83411129059e010852d040648fa08ec49d2489040611d890502ce0474487802500360084009835708f623cc080883b0f061e7442b819322be0f823cec4e50042135c63f4783823a243c00d8013004a00840b3847b020220ec27286a1893231fa272c4cb097111ee1aa835727ad040611d890509ca0474487831b11360d041ac88f30152040448090f10972187c42b84990266064c23d84f70f4e1be447e8115106911ee47d823b1c3a2412080c23b11e6241408e890f0636226c24e83a3247a49143c18781119a1e743d3847b10ae48fc0fa810088f71f9c3508bd48477059c08e890f004a004c1aa835706b2486487688ef120223ec9eb91df106a042447e88f31fe6215a0b3c31b04760474487802500360084009835702ce20ec2d983e082cf11ec0b3461f86ae0d64a48447b88f6187c48246a5887e4bfa30fc813033a0c6c44d835706b202649148d590e1207dc3c088cd247a52d223dc3bf023a243c1f1887d11e503060ce80c082cf0f8c479411d823a16641ab83e10b4a23ba08ec8fb11d6241419a88570fc6529c480849f169e1b442728cf10636226c1a0811d0f7a1ee43d787770fe613ec27a868f02ce105423d411d91d6241419a88570fc6529c480849f0faa24243688cf10d4a387448584f50f4e1ea43cd87db0d1e187c08e88ac8fc71f8c5a787d5121223ac48286d109ca0cd442b8cf10636226c1a08499099a240447d8ec727f21a3c485861f115a3f043d3879b0f72047647e86e7063618e4a4d88bb119a0bac125811c9f83126467888eb120a1b44763868f11f60d6427a842b082a4182763c8fb093223ac48286d10ff61ebc27a8e1d888223f23f1c8eb120a23bc3ea8909066a215c3f194a712020d5c1f192a711e51f8e47586890fc6)) (q (ReplayFast.packedGroup 6 0x13944b387d511c219ec691809711761e7c4aa84430db20b9408588b502ce21a49d388c5053a1d5a0b3c4e702cd0b4608b80d502b224cc3ea88e122ea21a41948100859b11b4603418d831a126c2598866831b21a4253896682e320fc0c681710faa0ff444d418d8a62147c2968527108105c608b846d08860d64851416781e64eea08bc0d5104a477c08b815910be24a4012801b0042004c41c810901e6242208bc159125224b41a040d582ce045c43780d5004a004c487884c822f045c0b3897502b233e449e416782ce0d6406a80970c2e045c3ea835711c2257c906938b12cd045e08b831b06560d2a08bc443012e03541a584b10b3e1ea43ed87ab0fca045c36b84f302e206349ce417182e20e9c221809701aa0d2c258859f0f521f6c3d587e5022e1b5c27987d5057e063432a91bb0476079c7f5423b90f20c3c439418d8d4e1a3c236818c82e3110c04b80d5069612c42cf87ab0fca1f540b888b90c6a4e74168887882e3110c04b80d5069612c42cf87ab0fca1ebc36b817109d60d5c1ac920d04760cfc31a939d059a0b4418d83ab0f7a19bc44443ab8ba221c211dc35906ae48341a588c304760cac18d423b812e1b5c1a580d5088612c42cf866f0f5e05c4275823b112a17443de863311810e9e13184f301aa0d762218025002611b43ce434b822e03541ac83570faa239c906896d2716259208bc09702e203543ea844306ae0d6430b861d0c36184c30c88e711de48344b6849b0b3e1eac3c9848f074e045c464816b12c9045e1ac835711ce48344b6844306960d54125896507fa422421d902d06d2045c2f0434182b21f541ab835911a64834498418d888646f410b8fbe82db0ff421d816d235905c60b3844302e211b4858417182ce035404b84430c2e252c4ba83fb08f60f8c454882911d625e20b3c0d502b21f5404b802500260d5c1ac81670c2e239c49e8965109a483467c896d0212513c437416781aa0564012801306b241ac85584210832242c85b81090cda134c86e40d582b21f5404b835706b224a40b388d912b64834366895309ce19bc19d80d5127e206c0b8895481ab256c1ac83570faa2364906895309ce056449480d502e305c40c640d586ae0d0482f83410886025c4ad835906ae1f5446c920d12a6255424f859f0f4e1e6c8fa866f08f2035427386cd02ce0cec3dc85cf0b9a201c0ac834b07b2185430887b50e461d8c3c6835d07d6100a1a0c9550886025c4ad835906ae1f5446c920d12a6127c2cf84e70d9a1e9c337816706761ee42e8889f0b9e17341aa83e90682424418d819f012e1b340ac88070696185430887b50ec60d741b1803115f622121a0c35520b10cee19d83410fc5063667c886282e30d641ab87d511b248344a98135095a19bc04b86cd02ce0564494883f295a06341d5893f02e2227c196831a82e30d040b843ab831a52b41aa835707f60fd444f80a106820eaa336c1590faa0d5c1ac84cd241a234a2cfc6d709e905660ac859f06ae427c247c35706b2417c20f909487b30d5c84f41598b3e1f5404b802500260d5c1ac815907b24834876878911ce185c83590ab084221f21ecc91f07c6167c04b83d9091e185c48088ac891f25b41d1894a87b31f5448f815907c6123c2cf83d909aa1df41d1866d10cd1df648f83e309aa21842cf866d813a22b2247c8dd0746235a1ecc91f0cf61bac34c41598b3e056424c88fb0972212a0acc59f0faa025c221835706b2239490688e10dae13d43d4871f091e43c430f88530266064c1ec83c502b220ca1ecc3590faa43c433c80970dae110c27a87a90efa0d641ab920d10a6006c0099295013a3a0410883d8891f025c3ea835906ae239490688e10dae110c2cf83bf091e239c336861710ae41aa491c09924a9239648f87d507c6239441e83a31135239604b891f07c6248c36b844309ea1eac3f2859f11ca0e8c9a2894091cb025c2cf895d11ca0402491c9670746250a48fc3bf0a3e14b41ab8e5e92030f1483548ad86b22412425c3bf109612ec456886e91fb1ae434c48fb895e128c4b3459f812e04042cf895b08860ca4431912b093213544aa888505c6362a42bc4b50786215c9ca481b88860fec23d83e3113e206c4ab92a10b96463a472c19f0dae0b947ce48ad8932529ca5247eb82e61abc28443ab88860d541ab87eb12aa0eac1f988ad0b864562452c93f08f6206a425c84b098212f44ad484b927a12fc494483b832e50420b3c167012d20961ab84d107bd1f5618881008eff37bc72c43dd89361274494416b87fa4dfa0b3c63312a1025e04b877f11c9025e45283dd012e0d5c1ac920d02ce136447e416786b20d5c906896b0886025c4b883dd127222944bb8959095e4d9c3d387810faa212c0b38947074647ec0b58fa482cf0fec0b3477f8886025c4b883dd127222944bb8959095e4d9c3d3879b109620941ab877f12f6199c4b5921310751dfe221809712e20f7449c88a512ee256425793670f5a1f443ea877f29712296425835706b222944b5920d21e223944bd83150201229604b897107ba24e41aa88252602251c4ac84af088604048c087a70f0248f447d486d9d663b5c20f8ee0904b209404b897107ba24e44ac84af0886067427b87ad0b82026491488a507f649544a3448f86ae0d6424b8c05091d0f7604b8357123e25dc3bf89010f5a) (ReplayFast.packedGroup 6 0x198a110c63d0ac903e601d80d101f20d820c6cc07176e1a943c141718dbe1c320b5c1e91df104ae215841520dd042e2138425082241d2080c497092219e427140a981520c9c1928b0281532fdc1968aaa812f2a5c5ad832d1729008636e8d4e803734240af401382020b7c095823905a2008408580970026119c45a801b02d60bac08088c5032e5134054416b803608e404b801308ce255409580210216110c1ac8dc902021b745e14167832e5134972401b85a6004e8de82d1012e006c2938359031a21fc457891b09da1ba448a8167002607a40f7816b05d6076c7a98f59083e3d820b5d1bd02163dfa009c87f0026006c03d851f0042179c8de810b012e05ac9d88535237608ac111863f1bbe08ec0ac878682d70b44457812b0026006c03d80210216025c221835905d6371408088bd01da35320b3c9150026006c03d835902ce38b470a841f1c71059e0958013003601ec16681a50042179c7e4412b8472025c00d801306aa04ac423846700f60a72095c2df020101e62a4836080bf076c92e40259dde3712010c33b00be008403c80250202025c1aa8171260208c46048167118a22840e4812a82cf042c221819f03a61d6438c874902ce2304900883082cf042c298851f0a5a149c0548841278220b2054c10b0886492a012c079004a0cec010818d015104ae085894323621cec3a4929f12bd02a60858355117a205498082311226227405485d10392088439d8749253e245a03cc079123a00944118021118e017c08584431092044c0808197025e11ec38b8961128a1e3c9954079804a208c01088c70676017c0858097088630244b0884912de18e408c92910e2e1c643a3875900f20a7a012c0bd2332009203cc1c911461e9418d4025a8c202f400d8021002601e401281671179009602f8021068204042218013003602f403c810b004a0d64095819b123620dc48b8915182e04bc31c8dc50e2e04243c7878902d624621a0c013003602f403c81668677017c010888d10ea0cec406834110fe20ac0858443022649b40ca871b0b82030c89280a1295e220a1a0c02100be223443a817106770cfc085809708860d549808231110621c427580a906763024443882b1116045431c92910332221438b87190f1e1be43d5816b02664de4444861f11250cee1aa801b0026233c43f42df8216110c915405f80ba518402f42d380ba518202fc2d30036008429381db06aa0b7c48e887f106e22f4118805f113a072419d8fdf03de46f47aa433b804222f448e8231113a07241aa930112263f647f3853f0392042c04b86470aaa15c43df91b10de21cec997836e85bf01740b342d3859a20ac1698836847f1b9c3314021812e0084175823f0026006c03d835505a2382c45742d186460402166c2cd102a018443f42cd80ce018c406429d9c1620da11fc09700420404175810b088610e4233823f107e211c41783271b16213424c849b0972211211fc0970872119c1aa839d032e042c221805d047e1d6438c812d025e0454a5680f5116508fe08581d3064622d2010c10b012e110c11c8101004221244b08115047e119c4ab896f0dbe362c8ec8499093621aca538968847f2234424810b0036004c48e807b00ce3802010c021012e08fc06a91bb07f646640b8829d05a20b3403382d380ca2022168c2d1106d08fe8cc8355021614c428f852d0a4e0614a578171053a0b444208809107a20dc032823e85a30b34033806110290b360858e00853b466408583551056203443f839b0539008608082390216025c2218357004208c4a3084672376017406a811102fa33cc16688471266065c09783e10b661c643698b2c859b042c22183571b16126493383df07ba24c2010c013003601ec8de83552602042c010852d0462080c8dd93b110fe0e6c32e8ffb04163a6214ec0631bfd08fe1b38dfe84773264703423988861d120e2c63902d5063600d801306aa233a095c8150336110c36f84fd02561eb448985c107f61d8444e417186aa46641ce410b821605c44158831059204020b8c101012e18fc08582bf02b20cac426416786aa382a085c10b02020b84188887882b31b84332412b814a1c2a08bc6e70471042e08082cb05c221d404b863f02020b5c17082bf10e64f1c195889281ab18fc15d40a38da213e204bc09702e2028c172816681470d641ab812b241a028c0b8810b0332025c36b81170886009400980d50212218c432818d14561eac3f282cd0cad035605180d502b2071449484d72931071609580d524e208fc33d835906ae48340b8810b0332025c22181c5053a4e9c11d88c30eba126c3d78a2a853b045c1ae423b821605c442d8096838b066436b863502261c72095c0a302e2042c0cc8097022e03540ac87d5088623644698853038a139426b88dd093628ac3d587190ffe04ac076846d07a9028e04b810b0dae05c406a81590faa110c05188d911a6469427287ab11ba1e4c6bd88da838b05c43ea811511b5028e1ac8357241a025c0b880a305ca071404b817105ca042c22189530942362a051c35906ae483404b810b0dae05c4221831b02ce071419d8953295a227c9e280a3015222920e2c09702161b5c0b8811708860d54558805d292a07120b3c31b02e21f5404b82bf05a60b9c16f8875237608ea085c101022e0b44410845b02e2065406a81591266))) (q (q (ReplayFast.packedGroup 6 0x2d52083c03f020d19566c183bc8c7300ec8e8463584e6511a316c5690ada2a7a301c6030a9a485c9af46278bf617fc300918b1ab9187e006801d021903063d685c10181186e4e784b113b5186631986d5106918565c2849f16f918462f086111971184e8a78a5f08ae32a2308ccbf094a32b22f0c5e10962126c65d45e19966127c65545dd8bba12cca1345dd95de126c57545d18a5614742dd45cf808e01246a345cd868613b4372867b0675167e26391e287d3359c1f4457b9a42278c18a89e482db1fec3bb87f90f2605b22bcc63926fd156e2fb94868a8b16ac2d8840289df13bc02286e10cf21a5436585378b5a16d427245358a9a00f420f8f4a8a673494130453186fa382a297c4cd07620f7a296c0591e8d14a60a48685255e102c184431ba74e092c208831a8a4f477c23645218f661d7c6c8451f8172009a23ec49f16dd064e09a819308f9144633c86968a1b15ec28685788677156ca1841c586760712009c0130d8913ae00986808287004c0a142598026096209cc0130271139e009945c89cb004ca3244d5802651a225cc013241d125e0099264891f004c919448180264ab223dc013252d11e6009909288ef004c5ff445b80264712221c013234d10e6009911e884f004c8ad4415802644f2208c01321e5009e00980268807004c29b43fd9c7e0a1474643fb822a1b7c6f543ef8c12120420643eb819e18042f043e9810e34ec0f38d2687cf077c73c820b1f9d0f8e2fa85f707bb060423b402185c60082095c42702550f6605893c887ab066473e42458a820912132c2eb04c90eae3048e02874f153453a43a38a8249421cdc19f29450dbe27683e6849b046c126435d8c764b221acc6df23cd0d56009821d002246fa1a5c4bd1cd50c9e0f78dbe86371ae415e418f8a8a169a00fc1af0366007c9208e8482e302c439a41338a1205d415e40c388ae362a050c1e703da3d7a008c0a1002221ea050c311063600440998876803f06bc0d9820f042a3da2008c011063606d40d881b3003e1764117817f0142240c195897328d60d52050c31b003e06c40d985d9045e02841a580c3035e4b9a061c19d035e06c4a1a832701860afc2e081710f5a0d642d9890d0da2063c27d4359835e06c4476809906af39d48468e60869706c40d9831b003e1764117817f046206d4408834b104e51ac188880e869708c4195881083371b8c50f401f803e066a193c327035e06c49d781af03623ef2193c1af03624ebc0f381ed1ead0836052870c803f007c1a5418f896223da09bc5c90fad007e00f831b041a133480040239fae414c0f18f84803f0c6c05787110d7606bc290852f03660c9c0c7801f11964b9c2dc8045062e22aa00fc31b003e04dc3508022831f06d40d992fc80470c6c05787110b86008c0c78011063604cc1a083558622237a1a0c19f1bf9063e18d8133031d0c9e106831a804706bc0d9910a80230c6c0118011015e1c4435991ef041b04cc1068855063a232a106c311065221420c7c9070622238a099c1b503660c14183817f0d761c42008c0230636004411e4019898a0ef2008c137036206cc11885d924ae08bc0bb925b002200649df8e0b10b223a4196892080330064294837f0739004600c801100e9008e18d81370a66008c00f852f036206cc1dc8133031e08342ec822f02fe0d041aa8327013a202c1ab8e09103a103484a881907fa207a1abc3a31c12207a193c1af03663b141d18327103d0d56297801f07720d040d781b306aa026476283a311fe0c9e757832686ab06d40d9834b06562244a35831110ed0d2e00c81af0362004403a925c868306d40d988f106562524a35831111a90c3637f94631b5d08b63748508841b04dc29785210b76007c1dc9132831f14bc09b801f077208c429785211cbd04ce18d81330462066a099c31b0266063c4888817003206bc0d9801103361f7c44080651b9e34048ef8d0c831f205c42e818f033706bc290852f036616ec973418f9222006400887df1102019404a8dba8267205c18d81b1036604cc0c789350bb208bc0bb819a831f063c36e88ec831f217418d8137124a172405281af0366442c0c74133902e04dc49281a30266132426a892f1276249c0cd89351622172411684670d9e06bc0d985a125ae083471b87cd08561f6c8a6422d89aa068c0cd8b11126a249c49d89370c2e168485e419b924e008c00c801f002233ec4768ce3107224dc533892b03365142099c133247224d209bc0bb0bc61c42099c817036a008c00c801f0a5e06c40d980110772249427585c9014a04cc495822d0e22489c35986bb022205f495291fd061a20e4233892f11a2065449b833d0ce604dc36a93f6845b06d40d8892b0046006400f81b3002205fc0c282bd0c5a1ae431f91fd061a24dc41c892f11a21b5408a8195067a19cc09b91588267205c0d881b30ef622fc49280a509d614bc00f83b9034613b41a380230032004435986bb045a4a948fe8927087e20e4497892b023e04540ca863907fa062421d81330e421e6219dc79110050c9e68692e686372264188832b112e229c0da81b323550b7e2ee822e804315ac01042d3847e19a431f82ec85a30d9c3c0878f07de1aac99440058c0200143134021833e172401042cda8aa494c9b5429f844608d214ec511222908ee2ab854103c615da11cc6c10d66) (ReplayFast.packedGroup 6 0x450c98f48ed8436084474541a786ee0de428c81a691d7086c107900491d3112471b42d993e627e416c8a0a91cf37b410b821b0dfe36ba472d3b107d218dc0eb48e393fa2dfc5c1852116ad2386188832b1599237e61a8c1e91bb0ca419a831d1855236e46d8c4b063e307234bc6e30d2d236e1958311185d1ece19a87b291b31a9c14a48d786460cbc1988adc91ab16a42d78415114d234e656888f1899205e620922b190109e640b827904f63cca468c6410571233e1f284c51add232e32082bc91930234102465b8daa196a463c4291e9123160908f30910b0d0c2e786218c422212461d0390c9e41aa460c4e50cc522fe37188ae917b1be42dc445fa6762a1452b845f150122ee0c487f981c21fe245cc6f90d0d22d62da85ad0c81218600a8860916700cc1bf48af86760df2456c605230522ae1d78734915300cc1be48a78c82173a452c613195922464488e330722502a451c63f05d60562450c6e10d6920b687d81bf001620b244fc2eb054e1bb40d281889137226c4bf489d8bb2087400883470dce13942e7489b8596267a44cc2cb1685225e6388c5318b24a9c63548958c6e076a449c5cf0c6e19040ed48919d523ad41c58db6911b0aa42e7488b88661d1a444c747086e30e2443c587110b19fc201488381ea1d1a220c441147e316c2268c5e910326644dc832d13a511062208457088e319a43fc5d9043a00441a385af101d186e30d849b093e274a43ec199130521ee1a3833b229521e685e864f217121de82b90d48843108421b8eda90eb1a0c8c148739c8a395c20f8e4c90e33c74793486f9c8a39541e18e4890d716945434869886e10d483b4429885a10bc21490828c870cec1bd46418c861904201444b93aa112a433c2050a560982432c5910b9d218e75e8ead070a3b42430c01d023d217e8b285ce90b7197c33085ce90b30cd45254857815a202a42ac0452751214e01b880890a3356c07f484fa01a405a426c0310a7e0ce2425c6e7109313943324847813a02644ca4845a6fa3a6a420c7351baa382a41fc1030901091e327853d048d20f687e90cb083e436a41cc6f90dde16fa41bd105226520d641288338d720562418c4370c0223ca417c54f22d920b628c81da8ac31584764482b84ee07ea414c80f0b71209e0e380870d4e0abc37c8402904b1b8434b482382820622410c1db027210440c4481f8ff60a5240ec6b90d5e1992405c81d10162b3a40ec32b06522b9a40dc66b02ca136240cc81906560ca4581481998ca0cd456a481784f23ba240ad30f06520cac5504811823e0622407c4e5084d203618f832b1689202e19a8c4a901314fc68a436d808e155c1b6480782720622401c0dd004d1ffe27587f088cb11940fd47fb81c2047a13cc27904fa3ec23fcc6a704b91fc62c883bc8fc70c0c102448d891a0ef23efc52500a2013c00b82ed068a4aac35a86770602097a3edc217042a3b7a3eac1430762024a3e6c1450f7f050401347bd978e0c445dd47b9811e0eea1c4c389211503ae08d80ea8f670ca45ec47a7889a3e923cfc46124551e7624080ca8a431484998479b8332019c92c4799a9164f8a3c8c0c91ade01ec33b814922dd0d561aa822e8f1b05fc8a190e10bb60fe23c4c39103de36923c3c53d21ed1e0e06481888f030bf40c4477da556046c20647618a9247523abc27326151d2621b87a11c5601e22f9c03f0be51d1e3a387491e7a10c478a47498832106c78f47479e6e3d223a2c5d70e6a44349c8473b817644ba390c08d03111c769a38c830b4a329238dc189027217ca296c6c10abe05c41bd4033806614b2386c03317ad0cee019833a8ab700cc2ad470b8066434a37cc03326991bc601991448ddf00cc5ee46d7806634a20ffc03303fd1b4e01990ae8da300cc7a143a580660e92365c03328351b1601992ea8c0b00cc30246c3806650da35ac0331bbd02b601980ac8cd700cc33546a7806648da352c03325011a0e019928888ef00cc23b45c580661712340c033180519de01991768cdf00cc33b463780664622313c0331fb9109e01984268c4300cc34145f38066442206cc03301b1173e01986ca831300cc0c44535806618149914441948a110452044eda46a13b45c7844d171513b622b936c88772dac5b48b1316e22d1c08e8b6e84ff00cc296837a84d7162c10091550be500ce13f8d8104d6364c6b880332322191c21d8d8f1a8235ac6ce85351a3910ee6ce91910c8e35c401985ff284a34421ffc3ff0c6e10ea135c4ed14de10fc13545358c4e50921a9c5ff0a6909fe6c9868104d71ad4361866283c300bc4ee41ab992e110422b8a508307323c646844d149d05ee01781e10fe103e62a4866e81070e7c224403380661a946a1827f0c42345a035c02f008e0784035403384d61a940198d6b1ac100ce07c86a502f6344401981831b324c0c6d18d551a0635f468f835301a206ac04185cf23ca20020c1c263224505ee3528d1681f31a94981817b0306057c6cc8d1103ea098c6bf8d1701f2448c68140f982a24c0c2e78033010a368c06883531afa347c29f83c510020e443b1876d01f21bbc3839231109d1a961418d108d430074102426b84d63442225c98b1312112c4c6468f801644ea340c4ed14dd19be1398ada8cdb152414d80048cbb294c52a849f14b5195e32b82db05aa28e232bc9fb05ae)) (q (ReplayFast.packedGroup 6 0xea40fd460d93de40747dc8edc8a8f4adc23643a985ce0b8c50a41ff9af239820facf05208d06de7fc8e9704163df2050c4dd18fd00ae01580a10dce44a42fc854701421b9c2fc9129075208c4015860d2841028637a82310056192c05081b703ea06f417882f3050e0af40be8059263e0c1496c85f90dc623720fac1b7014206bc1d486f5046200ac32588530fee0aec15b817519820164891804128da0a2c1258259072e21dc56541b78d6e02861d48f6501420bc40db8cc103fd06de1189155253a07d405082bf075200ac32581b7072e4ad41f09133197a397410f41ff846200ac32586f5069e0d140ff8201034219bc46e40a187521bd4118802b0c961a3c15d8cc100b24b642fc86eb0e824d6c80c8767072e38dc05092088ecf11c447447418dea08c4015864b0d1e0aec66083a922aa0f848998ce31f0a414c118802b0c963f5c2ab85e7036e0e04042903c87530ea448746f58d6233f2364c2bb057a0a1c17943a987521ade015823122aa4a7435b837f0016005488b81c08d6f14642918ce90381169e68481870b4e032a2e9c18d10310ea688585d30752175c01582310c1b163c00a860d25dd1a3e3fb89028ba70ea42eb802b0a8f014c9ec43a9a2160ea42fc86eb0dce1ac4118802b22aa4a748aa81f51982192c1f091330a8e0afc473821e8b4f00cc112852306fd151e9d882bb16e6087a1d4d10b0056014c06485f90dd61b9c35b86af0d6208c432581f522aa4a741f0913319c6087c9d782f103fe05f4151837f061249a20ffc1ff069f0aec9cf82bc86733424065827f0a4608920dbc02b0462455494e93130a464ce2042c03d0e8100ae1a785f90462179c04281b71a0e0ce41ce854711c6341c1ce8547017a00ac34780450ecd00ae1d4802b1cf63adc4268dc08057169c015853f041e402a015c02b06da3fa22d3c20f1bed0ea6771820f20410ce649081b7810a0d3c2fc82310bce382c6848cc10d9202f41ce81b70a8e0ce449283a928ae1a3c056804510150ea629d83a91d5239cc37a8db8875314ec1098df10b4e3f2a19cce0b073a06dc19c868f008a0ea219cc547017a0ce42e988ec8f2336cc37a8e808ba73ab46dd884d1ce90ce605e82130671169e015836c867337cc87f90171f9a07a419c4547a2aa2fbc1f09133008a11d20dbd10b073a382c8aa858f07c244cc00a8b6928ae4972042c08504620d3c2fc85d3036e508435d915510621f1c15f9402836f4b9c04280c701920d3c2fc85d30d9208c42f38547036e3eba2a3c38126710216042892d069e1dbc891919d0a3a243c95b80c7019217e436486bb046245542c7909d07c2007404681892306218490693a709c102164878231069e17e404280c701921b24360858f011a0624430924f22461dba042c231069e17e435d85d3010a448c2a382870b4e243a2a3c0c70192243c8918e6d0d921aec2c792d5002a02340c485a7061e1fea256cd85103102162f3823126020d3c2fc86c9125a1b0435d87910a8e3e042569321017a0f84042492d869e413c2fc474183c6202237ac03106d9092637a8741049121360f4884c9257202c09e88da92532d541958b7686db07a41b643398a760ce2490ced3042a3eba48fc67700f51de68fb87788edf086c10b8e60869f08c498086b10d5e1adc37186e70f22179c1a7876f0ecf0e7448f87668edf1e443b7919d0a3620c448fd1552841238e760820f2021238646e88db00e20962429c8eb1d4920c61f0913319c61f1e891904b050e169ca10476f8a8e3eba1a7c23126021ac435786b70dc61b9c3c8834f07530ea43b7468f837e43ec28c868e8edf0e743b3c3e1226611d21a7c23126021adc37186e70d621abc3c8834f11c21d9c8aa821b04223a0a3b3d19d0a32480c29c912304c60f848998ce304363a6475d8ea91d7e3b0c73981bd050e0d442be85571c8e3a4c01d8749063a0faa2d3d30725a90d3e2f3823126021adc37186e70dd61ac435787910a8e0d3a256d155221511d6620832b190d0d3e429834f07534554487434f8a760d3c05e83e122660214891919d0a32480c471821b1d5a3b1476a8e750afa06a40f38e9b037a0a1c72588311d2902167308f8d1f4200dc1af857d010a1d8c3b687670ede1c1c3e383a9013e169c23a814d095a137c7d5485384363b422a3c0bd042e214c2a39355211e389448f90b890a7085c06480c7036f06dc9738ed3211e41a485c91552272155442981ed03c6240c7f4805103aa33b41538720923f07bc19c43bd877a12141f24791923e1e446838f9f269e467428c851b240624848aa820f26a1249e047814307790e168479069070a42e23c8ce0b07024ddc8ce80410a32146c90189210f22243a492cebf0426403a490c04122460f848998921050e4ed446f492187021de4880491f842e08549a7491d88220bc248dc2e705c231220e4c1c9182524666408c7d089a293248bd133122b51045b449139bca2ef2470cf9b04323af246ec8dd11c22af418f8adc92230844740490f84360844742490d9ffa3a6c109904a92172f9c6c58bc8843f2d5c5bf8b79043e2c52484c9f9065227823edc7db1f51241e5418a4488c707ec50c846317cd240e7bf8e9b0432412a480cb5524562dc247fcb5511f70c445a348bb86860bf445d48f7811a009a479c6ff28c523c669d820b1aa51b0e40e86c291df) (ReplayFast.packedGroup 6 0x183c3fb879522aa488445d8e3b208a33cc23147958c1e1b4680992b514dd183e03782ed0cd101be02580c7019200ac2fa801f00de16a42d7860f068a1904335855b0cf21b4499b8ccd0296062423b829705460a52368c06f0c1e0d1401585a90b5e007c320855b0cf217d437792b7046219ac91085f711aa228c02580c7019201cc30683970aca214ca2c460d868a14d4537860d0d9b37947a6464d80564b443fb82f11a16083c6a5460f8056183c968884c8c1f00ac03785af0b52012c06485f70bea183c99b8ccd0c9a0bc494182968c9b007c46084e51092216c33586792382052c23b82948c1f00ac037843b0b5e16a402585f70bea08c400f807100e6075430782f1281901b6677806d10c20622307c8c1072e088221dc5af0b5217dc2fa801f101e105422d82f10b9e181c148406f8096031c064816d00de03649414301902a0c0406bc7df01ad0c06180832906562bda180c4df112e0cd456842b5a6ee37d440a41a98712202a06fd1551a4a34ca037c04b00de0a5412588dc80df00ac118806f266e450466682430482012c06f929d262606a43fb82f12082202a0d4c297005609040378243266e3334118914101be4a74989804b02da031c06485f5052a09840d4885b06022042124cde5103106a666683891256204206fcd630a660a52037c02b0096031c064807100e601bc14b824302da007c14a85f705460a9412581890df2156c0a1868680df01bc178829680df01cc038802b009605b406380c91812138c037929d01be0a5a0b6c34311b9037e2fb85f5003e037c32f885b103e1be414a81890b7e050c180916481bf0e6482a866280df090c00f8589052a1fec205806d03120d0c35f8261092601ba036c1430f71012e025806d0056477c2d785a901be031c06485f70bea08c400f816d05e606a401f824902c2123c8b890e325da438409c91f724422344029877f0fee41040e4ccf30391092601f82f3099e043436880dd0686512c71d811c8353037c01582310bea17dc06480c7009616a42d7806d02da0bcc8ef801f263e058c477817d027a4bb424c8e3b11a21fdc6798a6f121505b68ef816d266e4504677923f0cce06a401f91f700f61124239805307124e5c21d41a9a63e058c0c082970dde0a5415282f082db007c0388073091e096409c84cf020634cc013809325a248840c49373023d012e0b6804b01be03246668937266e0bcc01582310482480c2fb85f502fa04f4976813f056a358c94e9313035105b602580c70192007c038807304b224b4015801f019201c403982590096037c17980c70bee17d43fb816d03f609246798bc906562faa124c02b0462455433788130c9a41141cb926126020074677416da4e638ec1a187f90d49012e06f80c70192007c0259337199a05b401f807b00a6013c35281a9068a24bc23b847302b64ada0d4c7f705e2410446d416d8056012c99b824101be032498f91cf027e358c94e9313125e4f94238404b803e08c401582412406090c06f80c7019217dc0388073091e096409c8103004e183c1a2818900960c3c14892210562024c37c855b09061a1a025c0c900e2007c03982590056090c2fb80c701be123c09c81030c1e0d140c49187004e020424c826304620904901859905120aac37c855b0f2a10fc236839723661a1c17a804b1cea08547ab40d783fe085473a404b80961d041958b6516ba2d6c5af86cd0c66185c0b6914c809706a4a15834d0f8a3ec47cd8e611eea3e9c025803701ae09223efc1ff0f8b078c10a8ed08f2b4ad41cc84d90f2a120c94e460f85e21f1206fc0c9005617dc2fa801f106216a42d784e501be183c33282ed068a235441c87df22f2058a307c01f091e4b0c37740df805620c42d4801f0b5e13948ef92c908d600ac2fb8fdb1146007c2d785a909ca4b240ac80c90bea08c40388073091e0e5c0ea82590d22037c11082890c1e116a418c8e90056090c06485f70bea33344188933068a18fc35a86f9126a04f449bd26102bd24d61a286c50d0e4ccc09f917902bd24ce4188231005623a499b9141199a090c2fb82ed04ba199440e9393060e236c498cef326ed20c601585f711da20c2497c38911b520c601588e9266e333412180c9124a00fc03d8053106219dc0ad92b7125611ac1c44831805608c48a088311a1d249614a91cf04c123a6118802b0482480c06380c9003e01c40398259027223a4492892d868a1b42492d2c30dad23a62fb88e911db18fc92747c58f8a1b5a474c1030486460c08f86d70d4a4b447438de51199239e5b382cf1821238e1b893008fe7316c62f8a3f18ca1fcc62e48cd96962d6c18a8b949167281c5b082cb16791f1e04b87c71e16371243bcd09030e455c459484d909a1cba429c0d9021121366a8820b1a6120c6074808700564c044188cef1a320722408c677102120c69bb820b1aa11f1e04b8dc51dda50a470c45dd896612c455044a7896e32e465684a715e112de25b85dc89571f1c3b384ab16fd1f1e3e38b3d171e2e745cb81c516991f1e6c58b5716b24a9c5af47678ece2a542578a968ecf12cc9e544ab973a12ac54d4741975628345b38b9517360b946ab46b79f12450400a837e8d1f0694684916b1165047658f8b1916422ca4586811d164d07265b481c9176519be8018ea304163e0a16ec8cd07520b5416e8a488753))))) (q (q (q (q (ReplayFast.packedGroup 6 0x16c42d585b30bee17d4118801f015a0a641a286410392156c00e80e922aa48841ef816505fe221424c83ef056e159415f8397256a05b40ee8815241209643a080ed065627e45ae8da916c107761ef84dd05e6098c15f801f04b203b453783e9074e3f8c7d18f771f7e3ecc7328d9503ba185c19587f287d3506410a8f9082db00ac2d885ab003e1904331414f91ae1ecc46b8aa506562aca074c0ad068a031c064802b004a16cc2d585b1003e19042ad807100e6072423a818907020efc2fb85f50bce024c1ed848f11ba235c40a8885060a1594151824b072e021433483a8815b01cc03880c701920e0401580250b660efc00f85e7015a06041a1808725a203a40b688e1091e0f6c049802702060bb41f4872f029e23c2056c07300e2031c064802b004a16cc00f80ad102a07dc12c40ad805608c406480c7015a3a1a23ac17d028e182c15e421f811e20420fbc1390dad02b68a09221003a051440840ab863a2a92025c31106522b02012c02b009608c405585f50b52009400f85af0c8219ac9109433068a1bbc68480ad25662c1a056c02b0096330411880ab0bea16a4012801f0b5e1904335922128660d1437792b70ab619e42fb88d50bce02f41ce88e30c9634cc036877f05760afc05681ff1782085410483a70f223a2a056cb15169207dc10f40ab8056012c68480ad048200941a2823108ea20540d09127019609fc0558e0b2282236c5f0824b060911d6015804b198234240568241004a0d1411884750c9644ec705885688eb02b40158241009608c40368f8922aa450406b801506f6382c23a40ad80560094025839f015a0e74118864b0c0d1836172832b1419181e120834519821a3c06a846c815b08c4025802b073a192c12080ad0d6e01b2056c02b00963424118839d0c9600942fb801f015a0bcc40a81a102be0414081879c815b33041cf839d0702090405e8c090cbe23b415e840b10ee0684271890900fe025c44187c680db1bf47b7820f0dfd0096303802500da012c01585f70462007c68482b50fee30f430688e50d7202b2306cb5516d233cc8aa917311f5181e178802b004a16a400f85af09ca02b6015804b046200942fa866b244250cc03681871a12330447f925d03aa02b458340258056012c118824103ae00949d8806d030e24a47059433102a3e240d08338804b012c0c380248ba70a54180c40b0319037e5ca832b16b5009601585f505e217dc12082ed01be216c2c3865f009608c40eb806d004a0a2418044aba6ca10ee10a88f28603342423581a50d1e032c7058225060a236a012cd09263e205414a88dd103209440b286f10049037e015804b05da0bc4118824103ae4ad40158d090bee08c433186b901be0a2418492212026497427640df9a124c7c14a840b0ba501b6036804b030d01be1888329154501b6037806d009600ac2fa8231003e0e7c1ce864b27620ad406f855f0dde151a06fc5af0b5217dc2fa801f0876105422d85cf0c0e4ecc06f42b58b5e16a42fb8848823b2eac1958b648203123c40a406f809600ac1ce806d046209040eb806e81bf38ec58c8311163501be9d8887703422052036c04b005617dc2fa8231003e0afc17882ed181201b42d485af0876139446088e30cd6156c377843f0cf234cc33c839d0c96007c247925d095501b6025802b0462090403686b7073901b6176802b0482090c025839d10ee06840369187049101b614a840b0491012e02580c7019200ac2fb85f50462007c037806d068a037c99b8ccd056a0bcc08085a90b5e235432088390a4a156c33592b70cf2052c12f83bb031238ec94e92f5023a0ea482087bc856b037c666933700da0d1402580c7019200ac2fb85f5003e18fc35a86f9020223543358679029619941dd8189253a4bd41538220820300ac11880df266e4504037804b0482480c307929d26260ad45f040df8192012c063806d068a00ac2fb85f50462007c08080df0b5216bc320855b107219ac33c92b7244211b430640df80de0404118802b0482480c03880df253a0dfc12183810096179c1cc830122824884046801d0c9a13842a3464d8d0a4e3a180c2f30efe235c40a87df0752021206fc2310056012c18083972602037a180c23122aa1b44080c06f0192031c0368345005617dc2fa82310c7e1ad4080866b0cf2488429a89128203012c604806d005617dc2fa86b5068a18fc37c807300e201bc06480c70462007c120824324060b4c1cb930101be072400e9183028e04041804147828e051434341c9868a1044013818901ca0af206fc0df11b901b6037802b04620bb40369337228207243fb8ffd041e3a6a307ccef25b64c020e4c06f05da00ac2fb801f0392139e2d485af1091072611892bf005601b499b91410efe01bc176804b0482139c94e9313056a2cd40e444e78bee33bc9808463a7261992036c231257e01bc176804b018e032401585f70bea007c2f3838100e201cc23183972602139c3fb864d0c1e01b467980852282488404688bb230902163bf866f036e155c0428e5b041e3d8a307c60f22aa488445d8cf31c762f241948aa88c1f204c46e80df19e62f8a273c463072e4c04039807104624afc03782ed0096031c064802b0bea007c604822109ce090c0b684e3103a01b49b7830080db1624036446380de0bb406380c9005617dc2fa8231256a) (ReplayFast.packedGroup 6 0xb949db4939970e2d9249bc8b922d9225635a8894926b4dd4374866911a21ad41764285850a4b3a499c3450c7e1be201cc03d007121fe2b7887f18e524be43f8b62925b1b84424492b8dc21a62453c345114d247e76781511e59246e17082c91459244e93e87908a670f1476843b787720edc2958532920f01149f647499d9e419479690b70e9240ba47fcfd91cea0f147f048fb808a1bba479d3cd11e345842e748ef899e058a307c60f0c6d11ee31f847a91db39bc6738cb691d32a2463b48e7808251c403a44ab8b2612ac10248e591ca29ec54048e5888e338201cc03500723912103c13d040d238e8e0882491a31ae435786628e9305443a4401980320f92463c419218522fe4ff8b3905962d62340c6810c0e302c1678a3e87df52141f7833a8cdf19bc59b435d803e01d41ae84028af715ec52548b98dc2230244ccac516060c5456a48979372362c4e8417982f2057a445c51d0b7118b63168b090ade2a72444c49707f1220e0808b7490ff15b42b48b6490d32bcc2b58af490af092c18486b9069d21566588b7b0ad632ba426c00f232520de6198c310ad64d82418c0912219207e6268cad19520fec52e481397ca045450c48078a7e34fc1b047f997922f945f383fb1431128617582d283c307bc0f041938942064a12cc01f04b11f1e0cb87c680df0c8c037442f885e21a23cdc5a910fd1186230879a8f67009442a474980761d2233fc6dd0f6518d621b863484a719fc1294255823609522cfc6e50b3d1fce01e92988a8b007c2a241c780b24152043c1c7010d1f7e01282328f8f1114a2847c58282519a1a0c5c906811ef636a92928f6715b48ed457583d215d2247c01f091d11ee9d1847a8d930bc4a39801f0082303c48e86c88f2b0b9c4de4791877e20da212c4250f2110a63ca84291e311e5683b907d086a3c5a00cc01907c11e4621588c68eff09e495c43bd877a0f82301c60320c519be890866e8da30b8450b46b785724e8c20844fb8da21ada1e9c3d3208613ea397d0991d9e0f14832441d883a222c83a46ff97262d6c1728a008dfb0b8c1708a6c8da3241c17082e718dd1ade5b08ba305ca281a352c65716390cce632833315a912e69d184b88d1f03940c4425384a60c1a340cb3b140119be51d82c91449181e17082c9144d120600f84808b4f181c2d3463791ce292a307c89914190c66307863717a60c646124637a1ce0c945df460f95ae439c5634607a40e0cb41898b528b4f2a845478a908a8f2f4c6008315177d14b65d28b61065a2a6a288ccd9186e0c5462f44ad8a22136a255c2ff0529081e0468206891b30e444491b70e8d11d67109065072242ca22dc04329050fa604783b6867304fc19c43e38cf61a5a1eec2b510690ec60d080c700e201cc403435d80a2088219cc18107ba04f445c42318dbe0f520d3c03f28dd061e7058b34810f021c31b40858dc64b241ae85f90c7a116a036c33b115100ae2fc912925e50096012802b22fe010c006800b1a7a08c48a08d09030e01b404285b3263e45cc5838e0b117e19e46b1929d034d040648d8a3905c62962036c02b004a34f40c385f70bea153c1cf839d010a16cc080806d0abe20e42a3406d820201b40424101805600948bf800d0462450469e8d09010a45cc2d985a900864c7c1ce864b073e10fc1c081870bee153c014800f0bea06bc2f380bd18120ad4407863d10b6374c15f8525107219e425b8d8b2306040461c8ef91b8a386429e836c8203308c18e8ad4810b0094015917f008634f4684931f046200348a0854f037e003c46e8d25060a3d9c1858287049620743fb840d095901b6012802b1a7a061c2fb854f037e45fc02185f5035e116c46a86a705e20a4a012c085005600942d981011a1233040368e0b06710ea676881ef1b750ce600f880b11b62f840d0931f0d4a041441f406d8462192c0158101030e021401285b300da3e2419c81a110160756255881480db50cc0368928820300ac01280850b5608c499c802b004a16cc04280c903aa040449841d59256202c46d8be1263e0d0c082891e8203031c0648085005600942d585b30bea08c4029864b1d0e20540b683db07b214b408083e31ac905b600f816102c600fc09c4101a6261494266868725ea1a92056d29b152d021601580250b6216ac2d98231003e02b40c38cc1073a192c0428641057a156c15d81d500da0404015823103aa01b40128d090b66205498f83ab051237940b683311729075617f922082db2cbc0a3c32b163502161188025005602141ef91550b66007c24780ad073a192c0368814810b08c401580ad073a0e7c6848187004a16cc2fb85f507b20214292855f067605b440a81a1099a4c7c0ee85a7028e459a0b6c3d90c9601b491085a702ca069498b4147860a43a440e4085846200ac056839d0c9634240c38381004a16c42d585b30bee17d400f84030d0248840428c090c76156c43b84eb262d021601283bf0bce1fdc1788084815b00ac01285ab0b6617dc118801f0192031c0388073015a4b0490181d50c9618dc4718399028e0f7c0b6818902360a9c15683ef238e077440a88d71032042414883a91b09051e292801f22aa0fa40a383b10312459c156830487d31044246818883bb495c236416d8a4a051c24380270282459a074c17d01261042056c07300e2031c064802b004a)) (q (ReplayFast.packedGroup 6 0xbcc1808830821301cc06380c904ae0bcc24682f102120a5412594590632237222cc0c911c10c66012804508b1095e604801f00e601c406480c7004a00ac11f82570b7a174437083990cbe0c6443a86f90d3216ec35d8519045e463415382a105d61c6c137841d0d49095e11f802b1812007c03980710192031c01287110cc2197c3a582ed00fe17cc2da88050d7640fc23c82570d32132ca0e8eeb177920164a284268be722f42f9851d10ea1fe620e88188e97007c175848d043e1d2c01383df100a23ec26e471180560e6218cc43f0b32009424c84e311f6136c3778d250b862abc7ae8318843f007c175848d043e009a2f9c01f07b613740a180930312009c208848d05d9163611991eb0479124e24988a4802716340098371129108fe0128234805708fc015839719fe08f438882ed00a60324039801f0be60ec408d810d04b117ce1cb802b11a208e438882ed1142007c11f8cff046a01cc06480c7126a014c02e85f30ff20a8414f889e8ff30afc43d822f12aa0dc418080910f2209bc1f087f88e230e5c015823f19fe1c4411e4823939a27444c3844d112d1c4601582eb21d60e5c11c823f19fe031c0648073046a08bc1cb82390e220bac029848d004e0234408448d81b2038414a423f8056208c176863f047e01cc06480c7004a007c1cb805304722344964823527fa21ec15382a1053e12341d8830704de01bc5e5487b92aa08bc048910d06fd208e01582eb047e01cc1cb823921d6031c012801f046a08bc2c5893700a6031c06490eb0472009411a822f11a2007c28e8439052a0364013808d0dad10e60708438894326bc5e48a1917ca2f9ca2f8b1e8927184c65a844714c508fe0298fed00560e5c15f823d094208fc176434f8672057a11fc84d072e51cc119823d0dce17d446c9183003e021413190eb070208fc14a88d10ba618f4130887b0a8a08bc4ac82fd092612641a791cb10310d3e469834f112e02647328eb11fc636921a7c441065633648a38cce839315ac50091191715066e6658a732232336a015c19b00560bc41cb8053046a08f410e80c7019201cc95180110d620d3c41183e1119a088c04881c8919b08f41788235018e113c95186af0d661b9411782a1113f0c1c46e482380a60bc40158235047a031c064807303360e5c22792a30d621acc372821d0022208c0e4822f03f22372411c05305e200ac11a823d018e01cc0cd8397089e141495186e5043a0044179889f028613821a7d2a30dca1acc358850505e621fc1ec93fd2785066e01582f1072e014c11a823d043a031c064807300220d3c0cd88cd07c20dbc117809122de104441148cd846a0874008823d05e60bc447b93fd119a036401393c3075e443247bc21d002222d402288fb26e2473411748cd846a087400882f305e223341b7822e919b0c0414a483190a60a521a7c34f00560e5c3ed933d197a168c49043cd99d644321b7cc1927b10d3e0158235043a004411e80730192031c17982f1072e014c2de8045033608bc67b851906020a5406c93c31062009a180c2a301c223dc0c4419b85e200ac11a823d018e0324179821d002201cc15394590762214a015c2f305e20e5c0298025003e51cc7f6836f033645f428586eb098a05dc015419b86de0bcc178819b07c21bd439e8301079a092c83d834e879b45bc9734301804a1cf41f0823305e20e5c11182a1060e25720cdc36f004a08cc2ec819b00a63fb417983970bee23642a2856305e60bc414a8a6f04960c04466436f86de009411985d912c617e437183cd00a63fb417982f1052a092c271896587a2237a4b1c39705e20bcc012947300a63fb42fb82330bb20afc02e9459052a0a9412583010df2362440f8a6f1c6a425a1e6c053004a3fb41798397057e01741e682950602207c5378a7e879b014c0128fed02c608cc2ec8397079a0bcc1788295054a092c1808a6f0dde23369cb88cc879b00940298fed05e6516417843c1879a0f02105cecf1f56082c80a402b805617d42d885ab07b61f7c453894b095608ba015c02b07c10dbe01289630dea1cf41b7823292c70e5c285817702e6014c0128fed28e60bcc17885f5004a08cc4b086b905520a941848d89045d25862fa836f09565164117495fa92e13724aeca6f22de404a4adc17d292525666b18241221a4f0a48ccd89244d176e48c881687eb0fd4a4585db2599255e15f80d50d01255631f81c892a7197c0e482ec92a35284469494b9592192a411c823004d24be01d91d28d1f009c070c0e10d1d21fe01288fb0b791d1e27585ce891b06c4153871a883b12343a38435083921c617982ed0dd2198e31f8662858327d416089f890df21fc49742c585b60b121e4c86f10e20f241e78f1091cb2394606494583a20882432c865128925262c683b4928f2c6c9158b2887f732345278c8f07f6310a4a2ca1905c22f224a1c1fb12862c742b58bde928715bc59549418b1a0eea161c2db05aa0b0c51046499f1a1924730493f898a275a078ca4f17b603c4570486585b60b5451d458d8b1a219249ec4dd07c924ee3f892f30d6924e6736948a8da32fd46c58bcc8b2316342c8885a8d4b2aac1948bcc881311fc20443c79d5a0f1c82f465784da0a047ba412d825a06648eb4533a0ce14cc84d45df8d4a195c3688bc685bb34bc96d85df02e10b6616e82d91272) (ReplayFast.packedGroup 6 0xae015814b868e04b611f823281af1094214402b81ae0bcc178802b00fa009411a80c7057e04b4237947f0892052c180947f00ba0b74124430180fa0324666933727f611dc0d3815b0d390b76022939305ba346c9b8941684930e2479583fa829700ac03e82f3008a0bc40128235018e4cdc0a59459052a08bc1258d8882970bcc178807d004a08d4063933727f6092209fc67b029504b606b82f305e200ac096805300f600fc386807d004a08d406382dd1a3608bc8b7824b052904b606b802b00fa009411a927d025a04fc1808389089e29f453f8e37016e1842180c0d7005611ba09fc07d08de0c042278818825b00ac03e802501ae0bcc17880c9199a4cdc9fd82bf00ba11cc224838907f6174c076803f08ee47e40d3831b027e04b2180c2f305e201f40128235018e333499b93fb0cfa460c0c68249807e0a248fc81a7123a0c6c48c41a987ca0f8424187f081af00ac03e8025046a4cdc9fd869905da18fc0d486e923c6035c2a882492432413c450880522c20b72124c1a9005601f437491e326b21a641768ccd24c24cdc124870d1a360b741f786b522c247bc1804249805601f40d4935901ae154437491e30d320bb431f8ccd24c2009411a933727f649f412492e7053e089c11086b50a52164c3f1931e84931ba449f86ce81af06a4015807d0dd2478c34c82ed0c7e33349308025046a0324063933709d649f412492190b3e477c25086ef19de1b2c11586cd03fe035c6f2821504120ff4591424980fa1ba46669261004a16f433e893f23de1034124829f0603206418088148d9f24ec1f041a986321a64176802b0d9e06a2386cc1927a91b3e31f846b259112866c482270cf622820d4c02b00fa00949fe92db005601f4012867d0b7a1a6411a933724fa128405086a503523622352cd2511b91286666926102c64bc4235818d09411a6618c82eb005601f401282350192031c66693370d4a16f433e869913ae24fc269840d034e204414a814b05fa0922352c2eb00fa03240638ccd266e4fec02286a5052a11dc8fc81a7045e04f46c446a58dc247043698627045e0bf44084699805601f401282350192333499b93fb0b7a1a6414a803f08ee069c013813f02b6014c93e8c7e8d3300ac03e80250cfa16f417593fd046a032466693370512249413081a9262644348f883db081e1fe20d4c5bd046a49f405086851a4a089c42d81a88cfb14ac4454611990e31041968ade8be731242b58c468aff45a45d1434f869e22642bf8c648a8f2ddc5aa8315168d13ae02991e305ba0df41ed91610675128603e9359057e01741c483fa825b128451c8c471896311436784b1025912862508d8b093612c464d44a1985a0c546504109803e07e401384110f8902de46783e08057042405b82f300561a94373858c86030c0410f43c796ae48ac5bf43019df20c04275402b805602dc17982ed0c7e0424a39801f0d4a0b4c2fa855b087e119c1e3823324fa251467785b10ffd0f1e69b82f305da18fc2fa86e7109a51cc15f8233128a1e6c25082432306151c1e383c10932206c3688d891bc9151e137825f1036058c46b44a1803e16c41ef8545110a1264353826f0a8e362c5ec831f17710f1e40984a0876f0a049fa434f9876226205bc319021208cc0158109016e1a94a39801f076e0f1c2fb85f505e2516446c8295054a092c2b2896111aa05dc1a788dc878f46542f9923887831cbc1e083c68a5313fc3a384e089d7370c77c43b7816e00ac2368398816f00ac05b8467073102de084802b076e1a9437380b7046616342ec879b0442467c14a40b78d4a1b9c1db80b705d6191c1318109109a51cc0158381046616341208243043a49f42ec8cef073246348c1885b0cbe161c2df8539052a46542f98339092213ac308925e89d707fc29988ff2076078c88143b785d6042442683b711c6470435285a90b5e227411943b78056042417580b705121a9420583b7083a058c40c43b7909a51cc60284e309b2057c0bb912f09d644141db44eb956a483433e826086bb16cc11e40b7816e0a24175864702122134a39801f00560e041cc840b0cc2197c11e85e7046616342ec855b0b6216ac36986a7095622141ae855300522f046f28807202e08247d640b78d320424a39802b052a3fb435289b5003e0e641f28c7f07be197c2ad85b10a5245bc11980b709d51bb60898c1a8d33042434c46a5821208f234cc295232a17ce01f815d02b61c32297cc37240a334216fc21d0022441429782df031221841dc434b86962bf2297c14307d1123e7d68ed1043242e2246c91d0311117622e848d088a114c51f448d9492111c631445d98d2290422e8c5a87631174501410982120c663b7892085bf148c8c682de86033b9c9f4421f9de23e32084c10900e601c406480c7004a007c12c848f076204e406c8027043e08d411381f906020bc417982ab10fe23ec29784d322da1bb442f430181b2498417586d6843f01cc038801f0192031c084825901b2009c24781390762024c1ed9261043e0bc4155887e84af3e9c20f8fb0821301cc03880c9018e00940158381003e042414f858b046a089c12b8c090732088432f885b1052147443a83010b7a1bbc33d8d89003a02346d08811083a0bac5de4301818e032412b8025046a197c14f801f0e9616d403f895303f2238212bc01f05e2))) (q (q (ReplayFast.packedGroup 6 0x45cc58346979c6a04b2275c4eb021d0ed612783b48c4b1fdc1a282d90dd6007c1df85b30b56061445386410d4e092c34382bb098a4ee2212c6250849043e34b810f23fe1d1a34bc083003e1cbc15a80830d2e1cbe08793b1028d1a5e40e8696821f043c04186e70c7e1992087c72f0e8d02e639a810f01720df2397c0830dfe19a4096846b01061b9c332863d0c7615143378025003e500c1ce8681229608bc2c5884b0a9e4ec4148872f0816026448246ff8bce30f437f4749865627c22c7c2ff0b1d12362468a95012a26923a3c0830e73500ca3d472f9136268238dc79119c5063e0c787f48117022c1dd40838e2211cc0414185803e338c3fb85ab076903a60c280e88e2311b41cf470d81160622385c6a705251bfe096821d209240e47e98e010a7e15d20a3c14716ce0c8c59741e583ca189237ac7f7061e0b622b2c5651109079604c81e48887093c22146cf8ff61e02366c26d05063c0a365cd8501bd051e1988146853b0d7c14e88088d932d6c6c58b8e831f1f840c743fb87f6292c18f8a2e8d331f9c3074645971628042298b928c6f1bfc9ff8a3f05ce318a315c605080d189631282e10f2918964c182e31319184637e8a3c83570a4439c8296830706ac0c1460f84920b0458b45038cd2140a2edc6371236183a2e9c5d3013a02644cc45d395d602544e2458f8b261a1a2bdc1a51ee1140e04185030abb0694287cf71025912566ea84948a07020c281949d0479140e041850f0dca1634041823d025a176428786e5003e16a42d785030d22229c3fb839f0a5329f4822450f873e143c16c87f71106382c46e8d1b061d143e1cf8c3d101513ae09684df8dd647aa256c5a90886229a0e7c1cf025907f60fe822e810719a404144a18b42283224bc641057512561bb92f50abe0aea246c09d0132263a241c21d025911661fe845888cb178c05d445988b2086c107901e88b33a241088ede817702ec1174083873e020c82293d3110510964bf89a905ca26820f2cdb103e2079473c43fd844604b21fdc32b062228da1f9c2231e750fbe2e7833b0c890ee60059478876b190415b4359825a08f4057822e810719a4041433394ca1684534431b87e644342ae4309a692313a180c62b0a1e189216fc32b13f10b768248e0103de3dfa162c50d245a3142161c36517d108de117823685830b14160425f844e163a124c2c3049228541648a1284930b841678bb48473125c0b842358b4217b2119c0af272107d6072830a83931b9c11e419b88ca250c828418d81c2097a0b7d3412639050e334844905b2411209fd0231f5104c60fa9038821f125c1f94109857e01740158d3d037a4674891812d0a3614741438347021204fc178810f00fa4cdca3680c70192014c999867724fa1ac41de910f0601043e084812d0056448c1438041037a06bc1c08235019201c4087947f25461abc4708249060d043e0158041046a03240de807104b204240638025027e0bc40969123050e467428e8d3d035e0afc087816f0d3a1ec4098831b068e136c0a186790312046c1539183252a08ba0b7c0c9018e04b41a3816f271225920b7d49709be0f44119410f8056010411a80c9037a01c412c875102120e641b280c7004a04fc178812d068e448c1438d3d035e0afc02e83e107ca12640b787b102620c6c8b7822f054e1c2c0138683031a29bc0cd8acb0392043a0b7c3e502de0b7426e42358212239c015413f821200ac8918287037a0afc175813f046a4d6403e42359812239a09fcd3d0082234441291b9047204b41a3919d0a3606bc09f807d266e51b406380c900a608bc33b83890f32244c1de85da827f234411c812d027e031c0648071045e09640b784e30492081411a916f011a1252124c30903f21efa0b7c3e107ca257c8b7413f847251ec11e41098056448c14381bd28ea04fc178816f05be092423780c9018e0094096927d068e448c8ce851d0a36010469e81af070201c412c88750212167c3d883b5063644cc41b8f4d107a458c8da821b10e504260648259025a1164a4b810909c20c1c35791e286375014189c29f26e10b7e0b7802b28ea04b493e9123050e467428d8041037a34f40d783e107ca092405b9219098a00649cd9337060a0e0422c4249827e11b20b7c13f005634f411e86f50d9104fe0159475025a49f41a3919d0a3a146c0209123037a34f415f86610cbe0bac2c680c7019205bc124846723c64cdc666881111e644cc16f83130b3e04fc412431389c2052446e42dfa3be04f446f42498b1a04b493e843f04924cdc1dc9133102e0e1410d886284930324063834700ba01c412c82df10ea44cc40f841d095a4e220b7c02b1a7a51d4096927d233a146c0b78467266e00620b7c661005651d40968347233a146c69e858d24fa03240b7933728da0ef433b416f805634f41f2849907c20e8402086610b1a0324063812d23d651d493e912305d610fc1a38287233a146c0de81af057e01c412c8927102200740d48825061205ba087c75104922c046c58c6d18b6043c51f430194de21d453f818d103d0b760a187d50919092657e8c5f062630da11fd411069231b4672423584b20e0407d823509be0f442538748846b03ec49e423392a21b2c0c6416f94f22aec1198d8b26ce05bc93592468467017455d83591b1608ca054c0a906662f32119d21b0af5) (ReplayFast.packedGroup 6 0x382409682a707990fc62a781c30b7e0e3c2c4948f0bb90a8e12082f1068a0e7c1ce83f10c8a0a9415184e309c21404096855b2296121a322c241068a0a5427184e11b420ee496c837f292e3624096910d08ca0aa43cc43f184860d141ce917f0a9e003c97d85bf0b12161c27184e10dd6177445683f082d737140b5859281fb018407e45dd848245fc005837e86e7002c00b837287630ec432241878bba061c5d240e98c7e03a204bc28d012d233e7e88df903d240c2439c87310e207ea04bc41d012d233608a91dc82670bc4099846c8fc31ca4379850d0837106c3f048bd83ce3eb216ec2dd117a388c0f68dd8917b07c40f58fac911333cc0ff81ed0a650d0e46688bd1c760d0c35346c786e22222253c74f05d1129636384a7180212945fc44b5893a12d466947a7868a1e9a431c86327dd2336939877e912f079c44b40d7887e035a420c025120d1f1e01285ba88f70bac23d460985ca1f1a0fec5870c1102ce05981fc900706d440148278d6222ba410c1b1104118661c0884089d313a430c46c3a5a61b0a3d3c6e311a91836171860c8c9b06643d344ef836a209a265c4cb09dd0fae13983ea800b15240024149829219321eec01f07b91b1e3638bf4907b0dcc41e48c798aa31841f68c5e91871dfc6af8e3a917b1dfc9938e3a86e70dcc05a48ab9b0a164c0f38ef8914b158c1ce415782ae0554721481b9d4e083c803431782720582037c32f00de0c5c55e425b84b60f7a3fdc323062e0cc4615425ba2de02448aa92af2872009c1b9927c83eb09740fa825a8feb206c48f42b989a6058a074c0e905711c3620c87f50ff6106a05dcceb017513ae27585ce879b0f34232421f8e1a21846b141ef8b26087c0f78dc4913f088c44d40e584ba096c072917291373bcc61340ab80de02ac5dc44c78dca131ca46489981322642386c6f50e1a358a44bc64f0f0d02ee6998d630bc602ec00a81da911733949158c7290e321c413b942c90f70e641cf80531fd921ce9f8886327e521c6a1682811efd218e32886532175217e443830a8f7f230c83344478f7e384a1d8c3b11732111c50543b1888a0ec242cc4672395212e93f93bc8c3743ac92e431ba1d60c6a0e2cbb917a22ed40e28bce89eb186c27a454182a23b421d3c541074e3e6429e8f94908f0d0c443885a816b02d41fc46038c063ea241ec027016a22aa2afc55f249920de648856b192500866408c83190a31045b4802118f120c637291e2903f3c4c79783911b8d206e0aa81571c9517762ee80ac902f3fac85d81e91c4d13d64e889df094a2762060c0c109e907de08281f68f970bcc23388708f3313fc478477d95920e72207c525081e1df2390c69102151bfe5d28b6717561484506458188161e5c14a44b7900a0ee21a5c4b70f320d2a28fc5810f950e3e0bf817702bd043630f810d0822037415e426da7a609b41c683931c1909b6833838f1c4509a6390826904da1bfc7a781e91ef1127e5068a05093e281a05ac0b50a3d204e85d906b0722389a406c3b723d2195a404c6b111f91c861348720900f01e42a4927a854f0d1411482a7100b05740ad81888c131a44304938c8fff31745d88c23248a3152243c48703111fae83390a7083e42ea0ecd0eb03b2229a3f1c6791cd115061d3854b0a82421a20cc4190fc509a613482811bf607bc81b441988321faa3fdc1ef0f7d1d1e6e587bf083607bc3a347f59c261f8c0f787e08fe3119c1bc47978c0a461a25fc79726d5106e866841a825704ac25f84bd170904ae55084bb1529042e085812a8fd73e3c7cc441ba0e2106c8434307860e1fac18247e39f863ed47c947e1a1ae41fc20f90c48f7f3774707841b1c2d1b1e5fb849f17e5042e08587bf08621b1a3dfc10b118e41f2253c49b09622fea056c0ad171d0d2e25b834b094d1ee65278b6d00c22702209cd25081e1ee2095d0bf0256420c20990c88f730c1c182860926ad1e6625384a3097a2c123cad0a5216e107c832478183320fb23b7cb3d140e2e845b0811302cd1d2e1448d448e93106c830474788323e3c390cde31f8e07a47b04419886210647db46ff9bc609b46e846fd806e398232bc65727b51bd62c487b88da749f487584648d3f1194875869e8d8f106c83646a1877e358c26d83c0876f0edc7d882831dd1184637e8c5705ce1842312c31d066a30ba2c9d163236a3ce420f8f1a89d7164c17f86a10da5139e007801d1b360702221cb7f187e2dea210c87303cb10843638eb88097012ca0f8ad0830f12fc54d4185a4162d72087cb5516ee0cb4549408981121c8205cc10f030a13ac05c86eb003e139a05cc10f0dd6061431281e509d61bfc1218443034602e42a792d30cca207431f860f166a06ac705813d00d902e608786eb030a1bfc27581e50c4a007c12185f5048216fc2c4893301720ddc0c344438cca18fc2214697908e26fa312c18509d616c400f810f0dd616ac42444ad895a1d244f244ad86522162221c5db06560cd440a89e5059e2ada0f2c467073d061601286ff030a338c0f28503087e043c22191df0e821bd44064443821e061437f8ce30fee13ac37586f5088614241e081750b1245bc15d86c10d2d110e01286ff030a338c0f282d90fee13ac08786eb003e20542d485af0d22190499684ac830b13ac37f810f003e0efc2d887f705b2061422186248e5f)) (q (ReplayFast.packedGroup 6 0x16cc33591850cf6209c0b985351c161a5c210834e821f48bc8ff917f001a3624275858b044a088c2b785f70a9e34f41438347004a004c2ec94970016007c2df85330aee05cc18188af0a6a382c087816b15c20cd464a45778bb20a1c2a7930d0d72221c2b282f1255605d497a90730a1115be4ad813d10ae0bc2299c4eb1a7a0094009847104da202a296c8a705e113ae11e91ff22fe00346c482870a9e45b48c2817f02e6527a271c4d702c51246795860283af0aa40eb41cb8e1e08540e54185830a2cca184c3090b4a1242245cb631b162e82034c06922f61eda243c48b143a065c5e9416195b2374c1f68486820706840b08103020a07ba270c01f2592234429b8824847316ec2c48238894b1294105434f98860ca4570411fa7fa45b41a7401b8342006a02cc059023d12462d18c74891706640cf8a148667009443580250665121e2438ac306222b4a243c31d06523082242c6a70b1e173a08ccc1714a2046451141cd8aae0732240d3250aed105696d838883df120440241c3838607bc480440f8dca4f3a128c2510f89086610c8f7e83df21bc0e181ee87d318b45498ae50ad62b8a1ebd23b1c5e20da1d5d04b073738940f890b8869f007c42f43458a9e33da196c32d04363ad2196c21b1d2e3ae473882471d210c8e2a785ba854f31ec2d18c908547023407082fd10cd05a60b4820f11210a26115888c84a7036c129426f8c4a2b9c18f8abe84d312141f440e79a3608bc23293d08157152437b408f81ce023a037c06f0155023e047848b0ca9070e0e1922b04d1094e129840284d321bc2f941c384d2070c44542698ade15ac64e41efa45615fa0e1c56d193d00e61cd8038833b0e6c0ce8195137506761cd803914890576188832b16a504ce48794208237244475b40fd806e36b2054ccdf14ee4dac6674097842a21b201cc19d10f9004e084813300721b8400992c523fe191c1c0839f073a197c07e80a9047a0d742f385af0ab617d441c86791cd2025c14440fda3fe08f41ae85af0ab617d441c867b0cf24b847348747177902a6591832316b5025e8ff855b0cea19ec40640398212004c0a38013007204cc1cf86610cbe119c21f839d258a08f42fa87970ab604b403f82ed23fe02a4386809701fa09a45de82ff0ef503f68a48656815301fc153925c814326ac6c589b28073004c099839f0cc2197c233843f073a051c96291ff047a156c2fa803905da4b1405080a90e8e1814205918302360af2054c16301510286962894b229209bc04b870d0c0a1224203409797e2286c4d88bf5119a2f3201cc499075607bc15f83b70da1004e11e813302120e741cf84670cc20e04050809701fa0bac875865f04c6191c00f85e70b6616bc01c892b28261afc33a8679082a1e5c009837124ba0a2458540398b5e16cc2f3813305d60e74875839f0cc2197c233843f04c60afc1c0801f02ba052c2fa855b084e19d433c8553052a004c1e384eb007105762d98dcb0296156c33c8163069503f60998109003e153c0e1917f1256504c0b1800d001e1afc33c8415115a1a841b88c7f07ad025e11e813305d604241cf839d08ce19841c080a1012e098c32385e7029617d407e815d0f2e037c144c3a70832111c01787e1037505762fa814b0b02107406f40fd826604241cf8381073a119c33082eb21d6028492e8097847a45fc007854f0386058c1b2843f02120d140a588ad083a025c15188811b7a018453b832d147d02860508691047a16a42d7889d0259028617586610cbe191c11e849921d610fc08482bf003e179c05083a702ba052c096855b0d9208741d5828901fa12642968d8b261d0a262c98ef90aea37120aec1090c3503f626a815b02ba00cc0fb40a18bce1264875843f0212098c15f854f03860a1c8bf8345001600340078029029604b42ad86f9107222b410e83db221a0dfc29280a10d9237142c98ef91a561cc428640a1893205ac41180a1099a1a1c17a8817119e18048968f1301fa3832050c0a102ca0d3a0ffc5ff100d04ce11e82f302660776084839e826704240994039874e07fc2998039239237d40ff4133873a17d40a581dd0b6616bc2d486e3003e0bc432088a70f4e1bbc33a867925c2103c00983c107ae0a2409943d7883a058c5758a5d138a0f5c5bd43f182a236ea1a2d17f00164b620eec10903b90a8e55c8ad515f22bf490e87a483bb0bcc1cf81dd054648e423642a5913e192a151c1dd05e20d141cf839d003e0a8c0de82891b420ee438886eb25b204b42c082a50b5616c4320889f02650a96375850902ee09041bf948f1ac6525c2d3870d069d0a8e0ee82f1068a0e7c1ce801f054616ac2d88641054a11b43758509026605cc0bb824f0496102c2a2928d06761f7c343822f22de1242152c01f05e20a8c2d885ab0c8207741a2839d073e192c2b185d90a8a11b43758605110a0fc2151c1dd05e20e7c1ce82a308da1bac284817302ea05dc42b82a5052a102c1f8c41d069d0a962a785dd0b7e1624a4742a3868a0aa4a2c854f0b7e161c2ad41dd873e0a8c0ee82a3054a0f6c1ce894b24ba2052152c2f1054616c41ed8345073e0e748bf81c30016003c96c846d0dd622b44a5881902d62052151c2f1068a0e7c1ce824105460fc42438295054a092c3888e090bee17d42ad91651071121e178834502ba056c019846d06fe) (ReplayFast.packedGroup 6 0x3ac81f801f004a23b497183f906ca0e5ca44856318d204540a28139089e20848f984fb19c60664226864d0d562fa20a2c2e705ea2b2a094c10b00e601c406380c9016603a40758129063a2792094c0c9016603a400f807100e604e43fb80c725c606241fe8411021a0094476810b149215ac094927919c635dc0a0cd3d113504a60398071018e032405980e901d6042c01288ed003e043452487f725c604e40c48411055a0ff40498a410c6604a45218673067a18442e484e8825315ac6cb86d5067a1f541d98ce30c22168c2e49031202e0be4921410d8166042c5b2807300e2031c06480e901d6007c18f831d16ce2a448ef831709f6133c31b8b5f20b62d72085c0b300e601c407480c9018e0c44075c0eb02162d445a282e513ed042e00f82d9004a1fdc12587cd021503ae00f82d90fee4b8c094824b021a009c06c8683028203aa086c2d90fee092c012814502170a7c18240e98166007c16c87f7057e01c4039824d004e043408580e9025304a417082e7185104a651a82e3145d03a60858073057e02cc3fb82d9049a01c400f802701d20094476833d02521b542b582e705c6516c6cb8a410ce218cc0b6863708ba185c3dd416d85c60b9c2e185c90b961844508910d107a0ecc1e64129821603a4059831f11d1042e05987f705b201cc15f824d00e2007c013810d01d2042c5d5812916a10436086812c82530c545b2410b80e60afc05987f705b20934038801f004e03a40858b670fee0b640969319021b0d540fc824b0d821aec9d5410b8c1a03a605982d9004a011407481b306b103a605982d90fee0afc074852b0a3a0ed2074c0b305b20114012835901660b640228073057e1fdc1268071004e02440b880e90522032403982bf01661fdc16c824d00e2009c97180890562024402281710c6e460c094810d0216173a086c0b305b2011403982bf0fee09340388027012205c4086412981660b64022817125c611b41f9866a821b1c84335410b857e1fdc16c824d230618dc04886e508da19ac349810a81d334f433540b3857e03240638071004a007c0a580b30caa183c0ac80450c7611e4312835901c21b3c13040b3803e04b40b6822701d204a40a5807300e24c1406480c7004a04340c680b30a32149436393fd044221d41cb94010f22239424983e10122009c23d80d90bb61a042d08416831b01cc03880c70192007c09480e9025a05b4113810d02960afc69e81c10cd214741cb8875122606341aa80910805063615f802708f603644558680816701cc03880c70192007c074810d02960afc059802701b2038414740b380e601c4064801f025203a4096816d044e04340a59305057e0d54048910d0cd210fc0eb87e70816093c05985510b3206340f182150a6a3e540f38f52831b0fec17080250a220664463410d803e183c31f810d04b2053a0b6c0e9057e0094a01835881d301c4012829f01d246e40ed93fd25cd03a615f8025053e13b4074807300e2032406383a5029604cc15f80c91a7a05b2074c073003e01c406480c7057e0e94013814b260a009489192e70b7a19f43ea818d01d20f6c20684a489db01cc00f80710192031c15f83a5004e04b4012829f207e05142e2830488f30afc3708833112904a609484391a7a009414f81328873009414f889a82530afc01281290caa11e421c851d0cfa467418c4479872e19a221cc2bf003e04b4094865500e601c406480c712aa0e94982802524fa500c8c184ed06b20d54048825b1226100e1f088de84b701cc01285990b7a096c24c8403141227e4503834113fd100e0ae82df96c62d843c08b588167100c23c80b28253007c096814b057e0324063807100e6183c09481590c4a1ae431d84388253176c16f860f0d0201cc03893051166176c2588025003e032402e84570b6e2ccc0898129063e03b40798b45239e2a42312c14b0192031c0388073004a01141ac81d7004e036414945b782960324063807105960ca454681f70c4907be49685b682db0a4414b940d055a07bc0b6466b87c21c6a0ebc8610111021e35c86b1010e075a20ac6eb003e29f420a85af0b522302331c5931015105612086eb2342202c20a826c8b27164c1c44355803a00340fc83548cc310dc3b042a1850e0a84416454b8a9600bc13d81eb0375195631f815880b3003402c91408c8b031c3c140fd86be1fbc07e462d8d9a409c7874625834201cc038825883030bcc9b982f082f306040bc462380fa02e230dc2d90c0711249ef45f388da41122eec81d0d29169e33182ec8b4b01049d64593a62609b22c7c601019e21422bfc36508c10d2617083488aef0904894456f8cca17e431d863d0a89159e08a84511ccd0b46052912505a21c222b2c56d00ce388a29ac21504ad078e77294191ae6107c76c81e31cc50b5e4328b5713fa0b5c58f45338d320b62275c6ef07bd04a60cc81290e321eac27c80a30db62ea2206c26311850fce37788308607159c311418791661dba056c18701590ae603e850282d7162c3a2410f84e64c4202cc347003e153c2c5922f23fe45fc143800d001e3624a4b84eb004a1764009810f0dce0bac46084e5108e22741f9866b0aca149418182250b7e01640c4846b0a020ae420687f8821f162c9178d3d23fe0a1c8bf800d1b1213ac1a3802500261764a4b800b0bee0894111856f021e)))) (q (q (q (ReplayFast.packedGroup 6 0x36c8d585b88123066422b80a2811b08f4038c58b011a06940fb8027011a01c4048921927fa4a8c282844f0d660f643314091811a01c4a40408d80e202340a48669028645b401392d101264cdc6668d3d019236248ba8091020e0b643bf819a82930424046414380e202340a48109004e050a0a4c54f011a009c2c5823325a205240d0928502120a5c0828805009e01ea0a4c08d0a9e024601392d102124cdc66680c9052e041c6c4408d8b1608cc0498071011a16d41cf826d029102360c2858b012601c40d9916d0f66061c270808d0d221a4c296408da2da20240c5808d2566024c8b688090316024403884e1030e02340c081850f6605c42cc875114de05820c5c07122da024c2708187030a362418982f080b301648bf418780e2140a0c2c18500e20bb42814185812606cc0c285b5116a330409692d10b1606cc1138223092e0af417986e1114219ec6c4801d0d890616038858b073e09b4112814989e2202a049c093021201c4049866919ee153c0c2814905fa0a444394185804e4cdc6c4414980e2024c3348cf70a9e4b4401381b301924cdc6668477052e186a049c58b044a032c0d0807119ee09b42a7839f053e49747a84071825a02bc04981a500e2009c065407180e211ba049c46d00e3061c2c581b303c601c42da892c80e3078c0c386e10c8e06340968223044e02bc1a38071087e16641a28baf0ba2207432a818b01260f34886948b0b3e0e841b2875108d60e040a4892b0932122c7b586db09f2362c3d58793030905263a8866f167e183c16088b30d02503436d8fa50ece160401483d30b8e470c4ee82568127195437091050126009c0648ccd26263d44408904105fa0a442994093887e075c233839d01260dfc00b814881270d2c315809283af1b0c0fc418b830e078c2c58655103a17440968223068e01c421f8599119245bc6c4801d03ae4e3c0c581a5079a05820f1c18d030e04b4113834700e2216c33d869122de47341e09360831b0634096843f00e2078c2cc8751044e45bc0b88160831b04b40c6857a83c704b41a382270446061c0c6867b03c6162c0d9885b2762153c49641e3825a061c0c68d09030219ec11193b123fe4e943fb943c831b009c09693371b12333469e80c90212061c11380af068e01c4083829703c619148c2818d0402283c45d42018caa11c20c6c6e5031a0ac445d41e39a7a009c09693371b120424038834701923334083829704460bf429993ae820f06cc0f18106830f04b41a38071036620bc0c3802702124cdc0648ccd1b12053c14b81e385220bf423b4187830e20bc096822300e2078c92e80ac83c7078c0968223043a02f47f290b320ca369c71041e3830e16f4096822700e216641ed83d903c613720fcce0b1ea1078e21f81e3241a102ca4b41e38ea205820c3c82f025a01c42bd80270212069c14b814e82af055c75081511e19039e272847080e3162c0d981a101ce4b440c38207040648849c8931f001a0054938861f049601c20c3c0e723be078c05784f081274ec404981f9030e2e3c4598dc883f3362c59f8341117d039e07381a10b1616f494280af0342134c0f180ca81cf0684073858b03ef089406540e783c607dc2de914109a649dc07341f7899209aa0f1c02708d5071e013807a83830b5c67188a30cdd06d613a82c682cf0b2c0b3418d8dca1bbc284414d8dd617e441c8508828b08549bd40e79ade0f7a02bcd1b08ca015c0734129847a04b42ec822e821b052c23b40ff807603fc715836282171fec5e2831f06562ee206cc0d9174a12a45bf40d9893a1852059d4770ae1027e2b68b5a8127009416f89f8811315243144081804a08e2039c2a905e101c60fb8852804f04240138d3d01663a6c10a8f7e804f02cc74d80b3121a06cc059814b23c2022408680c9018e01c403983811206448c14980d9004e0204049832d2079024e0598903224602241498073038214e40a580c9018e02f41c0803706be1db4383809f029a214a044c0b30192031c03880730112024c0a2890c8127042c059808900e2024c070d10d0259024e1bf8519233a240a044c1e3021606d408680c9018e01c4039814b01c2009c04487cd012607e40964089836a031c06480e1004e0094094858b011208048868227038e063437783df175e0dfa0f1c10b021a0324063807100e60514094418da7fa0dfa094c02506de0d62085c0b30192031c03880730216051467980b302523a6c0b6c21b209505160da92e901221a3a094c10d016634f49d783990192042c059814b00e606d403880c701c2009c0448025025217444fe8025170210fc08880c9018e2dec43a8dc902ce2d5a094c399087e042c03981b500e2031c064814b01c2009c04893d7011204a40a2840b03ae0ac40398071004e04340ac9403025a0d5412d41458216052c03981b500e2031c06480e1004e02449eb839908da04a603981b500e2031c06480e1004e02441ef80890b16009490c84ff098a16e40eb82b1090a089c2f2410d804a0a7c085c0b302822432075c4af1eb903a632481ed1aed02ce09480b3021a042c0398071018e0324074814501d5042e05980e9004a0a7c086816d0c2204a4173810b00e601c406380c901d631a40c691df063e31da0c6c02511da13ec0cc844d121e0fb20b6c10d02520b9c085807300e2031c06480b301d2) (ReplayFast.packedGroup 6 0x38c0af915320d200b40a880cf086e24bc07f83911aed00b6300802d019e3b8c75b8437072224bc1b080cd0ec60c840d740b382be0224084807304c602cc10d868b0c023ad49bd80d08167057c345802101121804071807304c602cc10d811b019b0e4406840b38436057c01091530112180403980e3035a02cc146826302aa10d421b84211d66033475583510afa05e439283eb0df60bd407183fd25aa4c5473841798aaa155c754894b1ce105563458601005a163c31487d90e7e05e2087c1e90f0d038e0848e2702aa0224084807304c618042a1868b021e1f64314843701c5043e0aa8089021201cc39f810f01c61a2c18e863482ab00840848e2481c7086c6db40d1807610dc05540cd88fe33aa044c287206a0424010807304c60224819902901a2150c81783cb01990226143808920510346068903081130224143903500e610dc0598109004240cc81880d118f6468c74a40d1872237e2044c287206a01cc21b8021166200ec0598263070219843b1876d0ed21e2c38a87c901120344a29840522364442044c28700420224819401d8812007497c408980e60a1c81a838101660a3433087690f9210dc01d82630d163db404486470bf6038c1e1902d175a40aa071c2630d1602242fd8515031e08442f3902d10aa460c7fb80e304a2139a066c68b1eda00ec21b93090ed21f2404485fd04221db438a80cd0f461d4c0aa86390986148499882fb066d080e14c90ea83fb086c83441af8e7e043a059c1af0166076e10d8eac835f02cc010906881670a1c039815f01660efc889876d0e2a1e84010903300e6057c05983bf22261db438a87a1050e086c74a415f804242f410d8ed481670424039828704c6057c1df854107e234d43b487c90eda1c543b1873f02a23b5474a8437016505e618e810e82bf057c0394161822a1bb20afc1511d5903f6214842f01ae10cc86740b38a92033c300874c8127010402992dd00b3009c03a4021804201cc1438d3d00b2024c03980211a7a0fc2049cdf91c1a389c6f982f70f42457408740218042153c146809301660e3c02c917f001603f40d191df02be16f42df82430dd616140b0833881fb0a342a78021016645fc005805902f20e3c04980fd0b7a16fc2c3855b02c3158409440fd851a153c01080b322fe002c02c817902c60e3c04980fd27421bbc2b0823681fb008414681630d261a442a780b322fe003407e8667001e002c02c8179071e024c009805d035e523c2d486431c16156c2fa85610c821394378822f08d229f484b8cc281fb16246b188ef0b7d02ce146802101260a1c02c823d0bea141c0b183db09c60e3c009805d0252186446d409380420174146801a804300840098059004a024c2a781af22fe002c143823f1082052c1ac856110fe00942a785bb0b12012e1e0804a80430584049854f035e0164059917f001603f45d785bd2742052c1ac856110fe109c01040fd847a02ce02c80930a9e0a1c0d780250466089418e80b28127016402e80fd0126009400985b301660cd44e18b768127016402e854f047a1ecc0ed8359025a0e7487582eb00ba024c06240ab815601e20edc54f035e0a1c02c823f160e058602c805d01fb4e14107937a816722dc4ca4073851a3cbc084828d1b8e01cc0b080590a9e0a3479982870166390471f860105ee34143238f3304c639141c882031b9a394421584211c9e104c0fe885b0f66004c11240b3851a3ccc29e807302c201642a7810905d6191c110820722fe002c096821d0d3e207c11c8013047a179c2ba824b03b60f1407e92630165076e2a9855503b60dec77a424b841e3bf211cc14b004a1ecc1ac81db0ac22ebc27593fc844305842a7807302120bac14681af22fe01640968221103e1b4c0068cef28720f6c6929445160d08860a585890212004c01287b3105222941ac4207851a058402c820f1dfd01a61c5804900d105861468160840714f41034073851a01cc0b0c1611e6101ce039801304060e7c09680938af611b2039c203051a01cc00d828d0406371c1468059050e080c40f80730a0e08e41078f0080e70a3414382030a9e016440f81af00e6024c110423fa3564ff4129422186ba202a049c093160d01ce0a58221046608fc01287b310fe01cc1ac423f8d2e36b411cce411c7e0bdc1124233a35609041294225916226da110cf3304c6008434b8e451b5a39047298e510a7e1804103c68d0862089a010c0250f6616f42dd88310b1205c41e0802084070a340b0804122fe3cc20b0c28d0436391410d828d1e660a1c0b086011c810586146821b050e390410383fd051a3ccc345821b0a86166413181ad044200c41128391040638f40f4857502c208748aa83c8844f18a477d8800844b0a3410d8e5284430a340848dc6840f08441468f0084070d342a185a30b3634d43b187690f6a1f241814201808e07a4018839106da168c7c541f98cee51b20fbc00d003a4cdc3ce414180e205020f1c2e7251d062e0c585e083b306642d083ec83af36bc10d8de083632d04964419d8532129a0cdc3bf066506360cb8348831712bc25a40c5804e0e7a048c4b10121015602a80c4807306742798038830f009c27841858b160892038c02500e106061d8874082c314ec14e414983a608fa0a1c1b103b1041e4ab863681b7007c18b40a382fe0fd2049c02500e2)) (q (ReplayFast.packedGroup 6 0x42b20d8c41d001105260978187057e009c089c46b0cd103be097811301de009c59a856d1da21fdc00f812d0292064610d90b8830f1ba49cc4149804e009415f80711a7a1b4c0a493fd231a4c4c1f39376829314dc0ac411381de04bc0138b350ada092401282bf022642e40388d3d0b7a48fc09ac5d1035504be0d0850e822703bc2d1866e81df0094523802505c20b2451440d38c9e15cc12240a980660de2053c21d0011017e2d785a911710026004805f1402029c5c7832b172a0ca41888a97169619ec91f8071104a14845c940a78012017c1958329172a477c54b405f801202a4088805f014e0cac66c40a78012034c02f80a70eba1ebc054811101de1b74013812f09f9029e36e818d014d017e02f81490b32002409a81132456223c21f84990361052600480a90222061c1948afc80bf00240698011015204440778135022650443ae8777030e1b843238689004e0e043eb81830b8602c40b8837307f20dc402f8295032205241d6824d0b6a389485490bd20d200c40ff419182e20e8437083bf025a0f341a58257111e19ec297405f81620fe41b883730dc2009c33c86b504ae017ca1e802105d9061e0b080a882270afc16a860705c2044c50d418381de1b74a0887d70eba17243d78cc5198e4a1c53541618342009c2874149801202a40888cad14ba0b84309922a826b002431b80250152034c08880ef02921d6c3e887590fca1a2401381350ad618dc07786dd235211b432c865b0a061aac319862f0c620bcc2f5894d129e098c2ce859b0a2d04d600486370152044466b8027245604be21f839e8223009c2ae40d3804a00240888025001229cc1708cd511ca48aa054c025001202a40698a7319aa3244170879e81a7002405480ef01a60afc16a860727fe0b8450d80a7022718fc9e38311146503be0cf819714e1034e054800928221d6c3e880d314e2293c447913f093216642d183e514b9034e00480a901a6323c0c1922a81a70024a08875d0f5e1d6438c80a90462159c66440a98012004409680a905c2034a054c0af0152044c07794110eb61f440978a4f0cfe29aa097d4110eb61f443ac87190dba00940978c8d191204d4900805d02c24864278881882c3172415385ee826b10fc9ac8a7c825f19fc2b38cc482270094088c32b065233748ef8afe8153009493e8365015229cc6488ccb032e04542b384510e2e1c643c787590d4610f2054d27d06ca06942f183f700ae01c40fb916f0b2a034c0cb883b0eb21c643c980a90dd20444089939923da0eea089cae10ace2be2054c02507ae29f4237947f21a216840544111832e4d6421f8325022232345ed920b2402305402e8cc104c904460338567025e2fc4088826502c1034e069809e81df065c0c889eb01a7477c053c32b14ed027e19489ea801300245d88bcd013e0cbc56a409f979a027c62f91df0662319204fcbcd013e02bc0c3409f804a318436d8a3f18860f543d5873716b615b403382db037207ca004c0d318c62ec416680091812310c0128c61014e31942d0809f1812310c0128c6124fa015c0388b5b0ada42e2053cc09004a31840229219189a168c05383f724fa167c6758056814f3024621809f804a318462a8c5b013e0d9c0128c61147e17b43e78773072a019c5ad40098022034c6318a3f17620b34057802518c2317c0cc82c318aa17241f693690be216843d587a918ca1e4c38f88a31816002404f8c42801328fc089833f004a318462f819907da168463285c91f4a313411f8c5d0b36167436d88f911ea061c62d8ad524ea482c2bc83ff026a4f141b5836908021c8c8d780a701de0022161ca3f18be0664166802518c20b5c16f8c4d1f4a1aac4518c0b0226316c161927c85bf178c0128c61147e522c1b282df188611845ad42df8bc6522c1b2823f18ba009463086db059a02bc0c38c5b15aa210c3d588a30f26482c60542d78bc6317c057802518c228fc40c8b5b030e522c2bf8c42859b110421f935881a72ec40128c610daa191c51f8c5b0c6e2d6c2b59455059a1fa41b287d124fa1ef462a402f98a200bc06942cb96ca48ac5d142c19a7a042415ed3af03bf0af40ef81ed1fcd0af645e8f5683f307e40ef81ed1fe907e67e281e71ebd03a607491e08297052c0fc42b18296214a0a6c14b029901b60a5806c8207052c08142a382960a8a154c14b09090a260a58288843f052c10f429f82961e5a14ec14b096d0a560a5862a851f052c385428d82960fba143c14b115909fe0a5894084d7052c2c84261829623ea12dc14b11e5095e0a5889484a7052c4084251829622a2127c14b10b509360a5880e8497052c41c4243829609fa11fc14b099500ce0a580328473052c19d42378296156a119c14b0df108ae0a586ee844b052c36b422182961812103c14b0b9d06260a5818883a308ac73641af8296224a0b3d2e1028501de20d841d00ee204c22383910e921e5208cc119190631046098167149906b60a5887482a710cc0a9418f83a204b20c5c38d1f2d03660c580d9173905e635c862082bf0e042984155852a0084149415388623cca08dc02123fd03fe1c890b881c714748c340038242054c0014047808e00c429f855707221202067c64b1271033602891f9004e3fb2059c6e723d50226010912280e710dc2a48784805b00945044021804202cc13180730112) (ReplayFast.packedGroup 6 0x1cc2d6801f0b6a2124268846d018901fe34980730b5a007c2da884909a2180a039c23f00fe023403986971d3501ce0468073208a51fc0fb408d80e60574042823c80ff01cc334904502ba057c8ef844880e701cc2938073012a01c491f84cf011a08fc349868928060a547538ea31d3a39fc1268209177a396c2118d391e1101ce0468ea71d46026c0ae823f0d123a5c0398e9d013a17fc20f8f09047a14f4013807f1b6a098c1134073811a3a5c0ae823f0d2609247539403053e102c7848e8f0c5a00ec039409d9d4e3a5c74e82830bfe034204dc46b047e026c679943a8137131c11f8589259a33ac397409582ba08f2046c09504c210fc0ae808d2806195404d84cf23be057424c923f026a08f42a785d1080e007c2cc8081013a002410e88d30ffe362c0c18cd4813b361c6c2409b899e477c0ae86930d2212642cc809b12161b442438099014201c40d0923f043e07140b88d8b17da04dc5fe409b8ba20d0c69c834503ea18b204ac2610caa500c21f815d0ba21a4c24c809500fe026c233809d068618b41a280e4813b01fc784815101ed026e08c846a812b1a4c130940304ca0a7c07682630caa10fc0ae823f0932026c34b85d308ce025402f80991336264c9c3897c812b025404e89c7139626144e481152891026e11f868900e2026c04e881b041e3d347fc841f1ffd026e02f809b1036083c7fc8fff0bfe02aa132c15d1e120a5c2a785bb0b120544356805e84c30574124c23d02ba2ebc237846d004e1404110c8770739057600f80250b660ad40ae822123be17cc65e8099089508860ae82210b5216bc00f8691046e190415a85b30492098414b82910abe0374941839c84c3007c2d485af0d2208dc32085f5056a1a4c69e8d87051e0a341ce4249804a47fc03f8f090efe054444c805e82bb17d411f86930d123a8c124824d1d3a0a7c0ae424d84c63a9c29e85ff049a396c69e8e971b6a107c113424d84c63a9c1a98e9684930984753824d003e17d415a86930d1247fc72d807f1e1211b4263829504923a741948d8c84c3093400f82b50a4d09360828221803e0ad4294801f0bea0ad42d98025047e1a4c11082610d2e0932130d1df08d109367538e971d3a107c23491df069d08861108295175a4f9c23440ab883e02aa124c07f25be3c2211fc3810d261a448208c3d04724b6a118d0852089046608c815920824e4c61e4119a3be131c268801f0dc219a4a018655056a10fc2808295043e0d3c6e48cf3023108ae32a85bc839f26046eb40bb81760b620cac443031f4d745d284bb171d0416062839f021234f443d8104831b1e9c3cd82f082bf031411e415d8816055209cc15d2635041614b823d05a60b64784904520923dfc142904c81eb0f84899805e81d701c4a398cf481b718041399424809f013c07a89e6817f226c038831880730afc01c83dd010502ee32a860e810700e415f81590c7a19a421f9403103a195404186e123be04b40e0823d0d0203a44128b3f11663f6c2cc8071017603ac1ac831b0b9222fa041c0830b6a16b401c82bf003e24b2041c4d700721b8415f85dc80730afc3fb803905b2135c00f94451012057c09c92b321c63a7c0c7823d0a8a3c1a01cc10523be0afc537849901b600e4671842509f6026427b87ad0b8202fc02e8082820b036c00f87f7057e04b411e869d101217643d390e3031d036e16c87f7057e06340ca80db04c20abc1498d870521036e0d0880902be058c08280da832b00940c6804500e20d620c6c7f7057e477c537818d08da11643d882b6831b06341fe8132831b1fdc15f87b123be0aec4ad828b0461057e0058015039e12e205ac6e31fb5017e02f80b502be00944cb89e9032a2bb42298a9500c2480438c87590b2e2b420afcaed00be057c57980b500be2bb43198647152a21a432d87ed0ebe2b4405a883b13d1057e2228aea816b08fc02f4085804e140a02fcad1010a27a402f922b05c22a52042d42300bf2bd4578818d010a017c56f8669021209b2042c05f0dd227a40128997032a2b7c031843f15da04541688ae90bae2bac042885d045602d403e815e816b002c00b83b9016a0a1c96d8dc4845700944cb819515be018c21f811505a215dc574408593d200944cb805f15be018c0ca86e910ba021421f8aeb15da04541688ae90bae44a42d485af049a1394115823714621f8c1ba8076810b017c56f885d010a175c2ea859280bf04b4233885d09be017c26f824908ce09049e1424988ce0094a3e80130cd1063657a8af115e62a5411e8ad10dba27a40c687590e320b840cb8c0915be159c576423f93d20b9c54a40f7a5be362c55640f581e603dc50b404f81e603d4553404d809a013c14e423194de11b43ed418f831e0aea0ffc35901fa04b20a9c8030d6d03f614482f081af035c21480fd02a63cfa0fbc43f0cd211220f9c81d04ad06e6705925d125105261c6853f06c104362a48079225a1d9428987c082030acc15580b881df44c47ec40e9825e009c99b8ccd003e068415f810101d234f407788890b124384086931e81df00940e085bc81d303a408080ef025e009c0d082bf029251b4049814b009e1e3406a93e08293077c074c101025e009c15f805128da03a448a848f03da09c47d78e61291250ba080c12f004e00940a488ed020215b40dc802708de50520dcc4730892))) (q (q (ReplayFast.packedGroup 6 0x2d8c5c8802d174203d4061402d805a030e1948a9c805b00b404180f2805b13cc01680a7096212cc5c08ba901962a72016c0c3005903d68ef80f386562ea2076c197097e165a065c02d1742020c0d084d721be032c0b18b6300ba03b49a590c081ab0e04047807d1c15023e1c48381011e11aa04ac3d104d244ca047c10d0702382c0849041018a03240638ccd266e041c07480950dd2069c06a83e1127e06a449d862704a6023c15e40d5820e025437491e31c160e04084904101d2069c99b8ccd021a031406480c702ce44cc07a805f05c2313407980d502bd041e08683811c160424062802502c20e1499b9041020e05ba0b3c25b04d218fc12941078b3e4cd40e040d5821a0e04705810920820314064809d012a052c374817d23c603540b08269226619ba047c17d013a0f8404788ab020d0586705810d07ca134c1c08109018a02dc1f090410192031c1c2884f12620274020814b056205f40479343020e084c0f2410d9c1601341c440c5a4fa04b204ac389070211ba03fc017002501160f68084802f025401293fd002e011401380c5073a059c1ed807f021a133434288dc821b05840864167818a1abc01380450a06059c8f1846c818b009c062407f804e01fa0b3c027008a2074062c09500e20584684830b11b9025604a801f002e16b42da8045125902560228027012a140a00bc045004e140c02280250b7a005c06286e110121992062c0250b7a0256022801702fd01160b08095004e01c4012816b0b6a16b40628693073a34240b3917306b2011403740c5812a05ac2da9219003e009c0388025282603141ce8171022a11b20b8d2e106b105ae013839f012a01c40b0816b02e205cc451817902ff20c42364179812a05ac038816102e205cc4518045004a1a4c0ff41738f960bcc495884b00dd05c604a8691106219e40b0811b00e20d2c105416b812a01c41768045004e00941ce90eb06b102560b0817102d6120c01280950cfa101c0d8417182d6044426e416b80e21a92095c80900e61ec2081c02508bd034621f865101a102d61cc804d0739029e095810323be05ac5c7849d171a029c05a416b8256040c8ef8499095e128c5ce86791256281c5b080850c122e5a081c12b031e05ac24c810282d70efc0ca816b030212ec053416b8256068424c822c82570efc0b5812b152e13045ca416b82d612f41948b5a82d705ac54d8a970946131c54c416b877e1d9a0b4c105082a3b320a0d0b105023ea2081d2390479000e3ee87130005001e133800681d71abc0bc404783d2011a06fc1ed031501b635c806c81070094041407582fe01d2015c0210055008e0fc802280db1ac4036409182064c7a03ac1730545013604880cd058205a40a0809101d617d401f802700ea01342fb801f021211b42b782b5053e06543ca80de81d7009c01f8075009a48e48ca409182d2009c69e814100ba04242fa85f7072e04b439d8091109a007c14b80eb103a1ad415a82870c1e1b2a075c297010a0b643bf8b21133a2c6c36c820c81230b040b48397028234f42fb85f50bce0e04084805101d607cc1d38ff10c6e057c5e08437012105060a0823c82d3050403e4091a17641347d890910aaa02420afcee903da3cba08ec04d22f102460f6928b074502160428ba301222a7c8ef811c810b021454f809186522d92042c15f174e02445b2808502d1057e2f38b6502be05a61958baa82bf13cc0b4408596ca067c36f84f302e202144d4823d030613f418887ad16a217041f1923f02be33ac0b58b8312462e220c1c4f3010a08f44d48171173e2d9436f843f0a0601740c1815f21ea2e0a0c1c49b172502160128083059610fc042845482e313cc05a802502d3020c90482ca816b02d411e4091857e2d940e9875d0f5e00944d484f324122e4c505819901224a845d58ba70dc613dc257849b17062e7c2d9913682bf16cc371873d0d36135c1948a9e82bb2824505856913f505460e789ad1639017e51d8151147605748ef8a630072017c65e922b1475017e02f91df0072298c3708a5d14763f6c530849b111d017e02f832914750576194805e82a30cac534414980924ac209bc7fd03ad04d6822842d1e11025e29f8096823301cc4184035823200f401a8eac82331bf47c641158dc214dc103410d87be0f8404684dc81ef003400a861f04b1029e053812c81174b3413f808b10c20622078c63f09710186030849f00c62dc423e8b7680c30184032865c81cb080c17440078e7e43e414d81e7258e001c0e640d18cd220aa055c043015502b613d864f26c502ae01092ca8143193c086407b8a3e200202cc05900f502760208c0f00a2071a04dd1df16e1025e1c68d1324c6052204ac013004e009433e918702c204b410e850f034a06f4004870d083202b404b408d8b6608f4039c017010201cc268846a80e702343488693002e01cc05d804500e22cd409680af00ae08bc3138168811b005c0408025045611ba040c66928fe005c03980710fee112401280832162218c13b8acb280a07ea00bc085011a007c00b85ad0b6a24b42364017804a2ebc2e880710d22023442580730106136c013801f0d260e74684846d0caa01bc0d5854f109202042c4837f002e4e3a046c027034a023428c8220811b134401387c70a460e7403fc1a510ed013e02780f080e7057411e807f0d26) (ReplayFast.packedGroup 6 0x3b4a058ce9b014f004c18c40a5875207b404dc1091d35021e04380b50189021e04380b5073200940588087809a021c05a80d4810f004c043809b008b0114768409b802602e41fe8099841e00e2043c0130a0610fc05a839d004a021c04c85b3125102665b580a5003e004c5b480a7013224a45aa82b5010a1b64060809b1ea102d60698013018602d41cb919b0171034e00980b51baa035c05c40b58186013405a8d1b002602e205ac0e1016a034c2c485bf0a9e004c05c82dd01a616242df854f21d6030c0739459028d039e008881481a7007c00985af0dc616a406985d701ae02e402d92e1035d035e02680c281a7030c009919b009a02e2061c105018502d62fb85ab0b6616c400f80b501a6035c2b1814301d6042a06bc0b5002602e41cb810481a700942d880d3002602e405a8397233a21ec14b40d3816a17dc2fa85b10026158c87584ef05221af40aa40c3804a02c600982b8815b423c8778e24815311540e1408181fe3892037c06f104901b601280330b79015e2b4856d010900ce040840e80234bdc09792f7047a00cc00880b900b604b423685d9039207ca019c011025a08f423680130165004697b812d043a00440368859006602bc26a8229047a0bcc05c40338346015c0c48033044a01b41b7812d23be4bdc056811109a613fc264823d0b1a0404009824b040e02e48b294890efa0ab407a406d8346015c019836f25ee02a403682510a3245ac11e92570299015e0d1813b02b604f402b80ad822202b202bc12d00ae45bc12f82050a464f72056d223047901960328dba8117371c79781f11e11011674d81f11b7500e600a8ffc805702cc1794015a02e07c46f9400ba88650f46f381e71c45000e0018f8d0016085c834400ba0ce004c81c80150ca6418c02680132072002c804808b00721c9c87c812d043a088c0154015802a419c0018f8d0026011481c4039a0ce000c7c68013207207b41d38035037500560098039103a005201cc0132805005683380031f1a004c81c81ed001640240c280710072045c8a09155040e00d400a873520aa416406a80ad20d500e683580130cd240e40018f8d04f6419c005900904463f642ab821d0c8e07b41d38039006a091481d80d30e4e03542f390f927fa52140154039802640e40018f8d20ce07b4005900900e206cc08a8039091a3ab2046d403053d002e00182091f19000e756821b20d2000c6c38f128007030c3df906b043641a481c808b016234f4706854f2072002c8b683450d120234832843500060c02061c0c31d59002e756800b0187004c0fe40b1841e4022005d039016217d42fb917f1a7a419c3df800b1c1a02e40f881f3010902c60ed9068811709dc835408781aa0e744d140658026021c0448064810f004c084813680ff00946518a591916327c0ec8ca680fb005c11e402f871600ba03bc03f07720162006c015001a0162033c02105e5018e4628e2480c307ac0da404b81620694158803f22d500ae8338fd91a563832009c06101ae046c025802b00261bac03f80f30212468420a943f091a05a2025c07f08de018c025802b0026477c91c807f0dd647b4120811b0346013432f82eb0466022c07083770371018e025802b0026477c03f86eb23da09040d182f3018603841bb80d517c1012e02680670026488c0bb807f005603cc08d807701aa4d942fa812d0252018c0158013003e063426385cd19d6012a033c07f009a046c01580130dd603cc00f80670d2201dc06a82390bea063409640778d2e0c347a8406780fe202c08d804d03a9018e21d88148057004c375807f0b66495c01583db098a0424070880b04da03542568819102a17d403382951b8a0ee43f8846e8057004c911817702ea16c42d585b30dd603cc00f85f5005604a48e680770c8205940314077805617d4009812d00fe488c0bb80f3025247341aa86eb021245f408d92570b6216ac2d9801f05e20bb4323889d108e098c34282950956154c1dc8819088e106403b81e10835018e32082a9119500ae00983fd24ae16cc015874b060e2372015c01322fa1bac2fa802b07fa042408d85ab00fe03cc1ef8d1b146203dc20e806303950186079823c802703cc11e811b0026035c084925c8057081c12780fd010d004e0838013009a00ac03f843f057e018405383c680c310fc15f8475120100ae009804d00fa098c083811b077e00ac7108fab21663144396876b1a6a4192015c07f0026013408d802b1bb216c42d585b30bea17dc079801f01ce01840b281388057004c0a285b3002601342fa85f701e6197c09c821500fe05940308dba8027046c09f807d021a00ac3238263020e046c2f381410026029c7108fab21660e4c162401380fa00ac079801304da2da20a0c10d0bee007c2d585b11181043615f810903ba1154136890080fb046c079807f00fa04340af84551c3e05040a8415f821a17dc2d3410d80fe041c08d843f021a08dc0af83b702c61fd4545415f857e251c44d865705fe182c8f4414580fe11ca086c65f08e1041e079807f00fa046c06b925d00fa126415f911d028a4d9206bc3fd01ad018603084f481ef0a1c2448d9e81eb349437a830481e701c406bc11b113501be037867b029d032e06b800880cb086c71240638f72018c0338065130d018e4d380631401030e92b80f7077609ac285402d847a)) (q (ReplayFast.packedGroup 6 0x87460c8025009a16f41ec80ca803f00bc00f8027006a00dc1b280391a360af201cc007004e01740428455003a1bfc2b483950eaa08d201bc05d01aa49f400e80cf057900d6013804101261de4360948a805f007c0138025025a1fdc93e9049012643ac15e80a8803f007c012800f0fee00bc01c919c803f009c003805d092a0354224801d00fe15ac4419048803b007400f8007006a005c71280371c021fdc2d088350bb500de00e801f006a005c7128003000e0bb41318021006e376201ac01d003e019401a40378b460b1a01ac01d003e2cd4700402f804a003c01780711fe1007e0128027001e042405f8d3d166a05b200ec035003a042401380c9017e34f48ce809d029604cc28d830f1191006e00f801b107e13c200ec01d007a389200ec0711be6083c00e4035806a448c05f4035806a10e405e925d028e004c43880bb0caa27cc0fd8b2516363dfc7009049064e03b2009c013006e0bca01ac03b006a007c66082bb0256042c0a782550342006c021879c80770ff48ff8132806b004c03381bd003600d2003c0bf004a00b401d800700e234f404c800e800f0094096803b015e001c02280c9233a02740068093004e052c02d94030a3608bc93e8913077a320a022c025005a04b401d800b044604ca01dc0070026042401080378a1e068401ac06f029d001e01b8025005a04b447680af000e004c00b8071006a0694a4f8ff0800f04b401d800700ce4b9a003c02511d6001a01dc12d044600ec9d7919d287900ee09682230212019c92e4037804a23b401b800f063200e601b806702d900de00980710a9e3fc201ac103004a23b49ef402b80ea0552014c12d010e00a401a8021005500d601a808709be02cc01b91e10072194c2368a7e8073021c014803723c2007400183cf006a02cc04281e7073602740774037806a00a4043801d016600dc1fe803b04263ff480d864f010a027401c403b806e021c8258879010e00a40598085013a0e6a01bc029010e000c598801d006e00d401d838106be1d94379803d217a412c44b8fe8807b086c00e403b810e02cc012803b1106412c1098ffd07fa188a01dc087000600941c880d50b4a02e471283fd04264e1201ac08703220072017c219209500a60438318803b003c043802e801f3b540038ead001e398400e80291b7600d4030854b1d7a1cb432587031cea4dec0354035801e02c2014ced5001e39841408ed500763b340078e611d5a04247688e9b03da17a2003c00f016200a472580071d9a3ab401a8ebd0706003c7308f9703da3b42014c045006a00f40144045801e39841d4803d800e00d475e821d019a3b340078e7506ae3ab41c1800f1cc21564399876b0fe610ac76a4035800e00d428180351d36001c766800f1cc23ab40298ed101be392c01f8058806b004c0174007801e029c01e80451d36191c0038dbb001e39849bd8275001e39840f58ead0a9a00d400e817b037639d4395819d21d5001e0848e9b001e39840038ed0808b00f4323804480c30e1c0a440459d7a08740078e611da203540228223014a3ab40078e610a9a00d400e90ef1b76013497340459da2003c7308e7506ae1564398823a807b003c7308ed1007a042474d81ed108a021201ec03d1da2003c730801d0752057201ec07d005d00ee026802f801e0c62014cead01aa3b4475e800f1cc2153401a801d1b7643bc3e9802f0e0a1db43f9861d1da9003e0078381007a4dea007c00f003a2114022808500762074014917f1da61ce441284a1005901160078e9b1da201140f3809d1ce900ee76a8061001e3a6c7688ead00760282030c00f1d36098c13e8d691c9500ee7568905086e392c07186bc801f0084768801d1d5a06f404481bf21f6392c76a8dbb26f61474007809701f20a6412e8e94803b018400e81bd00750076422801c8077392c030801d0c8e3ab40468dbb02423a6c01082ef05323b5421b803b1d2a0a8473a807b1da100ee7568ed5086e00743238dbb02423a6c030802105de0a6401d87570e861dac9bd8078812f3ab421b866100f61d8c73a873f05421d5c74a408d81364df400e4061803a029c422401d803a04247688ead1daa007404b8ecd1d36001c730809d1cea016c44b82470f863a543b586611c960374145926080b70e0401ed2dd01a9001e7568ed50a9200f413d824503da1dc4393872b1d7a1f241cb80ab1a3639d4003840b1d2900766dd805b011a3a6c0908e4b1da236ec7308e9b1d5a09d43c4801d1d9e10c476a401d9da23ab49bd8dbb1cc23a6c0f582751b561ca4379850d0bce1e240308905077e007c2059187003a0a44295851d227207bc0fd40ab9daa3b2c4828d74811b029c02dcead1b7600c476a805b00263b4c768937b011a392c0558ecb120a17fc3458806811b3ab433080db0eca3a54379810f054239d202dc0971d9a36ec74d81211c964dec022805b010a010c8bf8b6d120a4b2c2c1808d051620d47b9854680b73b5474d8ed126f602d473a804500860e742b1805b21d6021432a863f08ce0dfc0a9894b07660ebc26c80d91d9d02d6021824729063a5204bced51d5a10ac05a8e9b024a049c7258dbb018200d40668e75012e3b42060c0b51d36049c6dd81251c96027473a8e9b1d5a10ac0498ebd070609dc3368e950516034205ac1091b76048c72580b5037a398205ac013042e) (q (ReplayFast.packedGroup 5 0x42ec0f88814800b4094000800d102a000c17381f1059e40c43f5800480170024007801d00160ff46f98017001208447124017804a005400b854f001e00248ff8cc11a12024408f826e802b48640048503004611b2007c00f243200241368381004611c2007c0010702009c047800f002a2052013c0070012159200ac0090342449c6848242801f000c01293fd002a086c00740018012000409680af09e212b200ac00901010006000800d000e00240418015004e140c09689f9087e15b401592190ea229142f886db0d52172451e910d23e20e840c98a428057000400a800300be0d6c51f4027802a003404189e4802b003404180010702002400a859906520c444f1867b104a11bc1364015801a020c0018001002a1d441948001000e00244f6850313c210fca03913e802b486402f835b013d000600180010a7e152485d4001802a003400080e909590056000800d0012002c1fe80150046220c00b82110735008e0958158803f168c00340018002003404189088003007400180bd00021c043a7801f077e00c40068009004a066c2de90b910f242f402380ad04ee03947f4401f817a454400e40198012018a006c01900e2003200cc0091c02001c05e904b0b3a00640018fd30402412200cc3fd001b3ff4012820f001d00260848027001a044c004400d801a035400486e9004e118a006c01f0012061c0d2822d004e04740118009034a03ec1168027023a0134a018297001a4674049851b2916006200fc009006620d400f4023809e177c784401f8066008c00f89028047031c00481a5045a009c08e800d0066448c04e919d0082024c0a5851d01e2500c051802b035a02541178cc2803f00240198027004a1c7402e801f0046007200fc00d004e069411686e900a2074412b9161122d0026013805d003e0024019802f003a220c0164033804a00da017c05b0012001c00f803300ae123a004c01f0012113c2698034801300e4013802500ee00bc44180092092055c1f4402f805e031404983188073009c047805306fa007c01c805b011e0efc0138563057a11bc0258a7d046209e4248403980b6023c00f9219004e009498993fd016e4b9a01bc1190b7900d602683e4801304b410e8027003e220c00684d300ee002401a80711a7a013409a81b6806b006405b851b233a4062019c04d00d900b6013802523c2320c02f8c8503c61c740138883003e477c016943a805f007c0268033005d00b6098807323c1007e00f80270c05007e00f802700ba00940418035110600b404280d506ca13ec3a88774806b009c44180d5006a024c152403581aa024c0ef402f825a49f40298059007e) (ReplayFast.packedGroup 3 0x5208f40048001017e00840094001817e00040068025000a000c00385bd00160062003c003000a000400680250382001c00c832300e616241e04007801a001400f81c080070014000800d004a001c0118003001705bc17083088007001c01186470012140c0018d87166202f471290b9075600c403488150022423a003c0091b0e0014006800719c6168c1d588790109001600b8015001e0efc0008003001a002405e8b3100160484002808b1f164cfc0248ef71e42158c02a84f110290016006800b00120054007804308b635a400d8583000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30065 : (runProg 6 (evenMask 217) (s30065,get4 s30065 0) p30065).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1.H1 := by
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
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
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
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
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
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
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
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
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
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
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
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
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
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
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
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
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
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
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
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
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
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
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
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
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
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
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
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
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
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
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
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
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
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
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
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2979 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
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
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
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
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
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
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3946 := (m.poolC true [41] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4121 := (m.poolC true [13, 19] [16] 0 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4525 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4649 := (m.poolC true [41, 42] [16] 0 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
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
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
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
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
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
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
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
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5919 := (m.poolC false [34] [30, 46] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 39] [30] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6602 := (m.poolC false [36, 39] [30] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6634 := (m.poolC false [39, 43] [30] 1 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6646 := (m.poolC false [39, 53] [30] 1 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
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
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [20, 27, 40] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [24, 36, 39] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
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
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h22 h30 h40 h70 h76 h84 h86 h88 h94 h96 h98 h104 h106 h107 h116 h122
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s30065 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3883,Z7429,(R u1 Z3 1)⟩,⟨(R Z1071 u86 86),(R (R (R Z4930 u76 76) u84 84) u106 106),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z2096,Z5583,Z2096,Z2096⟩,⟨(R u49 Z2921 49),(R (R Z6822 u40 40) u104 104),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨Z194,(R Z4218 u84 84),(R Z7764 u98 98),Z194⟩,⟨(R u30 Z1306 30),(R Z5051 u76 76),(R u30 Z1306 30),(R u30 Z1306 30)⟩,⟨Z2327,Z5757,Z2327,Z2327⟩,⟨(R u127 Z3164 127),(R (R Z6936 u70 70) u98 98),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z485,(R Z4536 u96 96),Z485,Z485⟩,⟨Z1492,(R Z5176 u106 106),Z1492,Z1492⟩,⟨Z2493,(R Z6026 u122 122),Z2493,Z2493⟩,⟨Z3355,(R (R Z7075 u40 40) u104 104),Z3355,Z3355⟩⟩,⟨⟨(R u79 Z749 79),(R Z4737 u76 76),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1818,(R Z5282 u84 84),Z1818,Z1818⟩,⟨(R u49 Z2718 49),(R (R Z6576 u40 40) u104 104),(R u49 Z2718 49),(R u49 Z2718 49)⟩,⟨Z3680,Z7233,Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4036,(R Z7486 u116 116),(R u65 Z30 65)⟩,⟨(R Z1154 u24 24),(R (R Z4980 u76 76) u96 96),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2145,(R Z5655 u96 96),Z2145,Z2145⟩,⟨Z2986,(R (R Z6865 u40 40) u104 104),Z2986,Z2986⟩⟩,⟨⟨Z300,Z4356,(R Z7807 u122 122),Z300⟩,⟨Z1369,(R Z5072 u84 84),Z1369,Z1369⟩,⟨Z2352,Z5785,Z2352,Z2352⟩,⟨(R u63 Z3232 63),(R Z6978 u70 70),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z579,Z4586,Z579,Z579⟩,⟨(R u30 Z1510 30),(R Z5227 u84 84),(R u30 Z1510 30),(R u30 Z1510 30)⟩,⟨(R u113 Z2529 113),Z6174,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3460,(R (R Z7138 u40 40) u104 104),Z3460,Z3460⟩⟩,⟨⟨(R u79 Z786 79),(R (R Z4773 u84 84) u96 96),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1871,(R Z5307 u84 84),Z1871,Z1871⟩,⟨(R u22 Z2768 22),Z6668,(R u22 Z2768 22),(R u22 Z2768 22)⟩,⟨Z3739,(R (R Z7265 u40 40) u104 104),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4098 u76 76) u107 107),(R (R Z7653 u40 40) u104 104),(R u65 Z64 65)⟩,⟨Z1251,(R (R (R Z5006 u76 76) u96 96) u107 107),Z1251,Z1251⟩,⟨Z2243,(R Z5708 u96 96),Z2243,Z2243⟩,⟨(R u127 Z3057 127),(R Z6888 u70 70),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),(R Z4448 u107 107),Z7835,(R (R Z377 u24 24) u40 40)⟩,⟨Z1395,Z5129,Z1395,Z1395⟩,⟨Z2368,Z5814,Z2368,Z2368⟩,⟨(R u127 Z3257 127),(R Z7007 u70 70),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u79 Z656 79),(R Z4628 u107 107),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5245 u84 84),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2545 49),(R Z6230 u122 122),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3559,(R Z7164 u116 116),Z3559,Z3559⟩⟩,⟨⟨(R (R Z913 u84 84) u86 86),(R Z4861 u106 106),(R (R Z913 u84 84) u86 86),(R (R Z913 u84 84) u86 86)⟩,⟨Z1929,Z5529,Z1929,Z1929⟩,⟨(R Z2805 u86 86),(R Z6729 u70 70),(R Z2805 u86 86),(R Z2805 u86 86)⟩,⟨Z3794,(R Z7287 u116 116),Z3794,Z3794⟩⟩⟩,⟨⟨⟨Z158,Z4160,(R (R (R Z7748 u40 40) u98 98) u104 104),Z158⟩,⟨Z1287,(R Z5024 u76 76),Z1287,Z1287⟩,⟨Z2260,(R (R Z5735 u96 96) u106 106),Z2260,Z2260⟩,⟨Z3116,(R (R (R Z6910 u40 40) u70 70) u104 104),Z3116,Z3116⟩⟩,⟨⟨(R u65 Z446 65),Z4500,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1411,(R Z5150 u106 106),Z1411,Z1411⟩,⟨(R Z2399 u106 106),(R Z5857 u107 107),(R Z2399 u106 106),(R Z2399 u106 106)⟩,⟨(R u127 Z3291 127),(R (R Z7033 u70 70) u122 122),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R (R Z721 u70 70) u94 94),(R Z4684 u107 107),(R (R Z721 u70 70) u94 94),(R (R Z721 u70 70) u94 94)⟩,⟨Z1736,(R (R Z5264 u84 84) u96 96),Z1736,Z1736⟩,⟨(R u113 Z2635 113),(R Z6448 u122 122),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3620,(R Z7187 u122 122),Z3620,Z3620⟩⟩,⟨⟨Z973,(R (R Z4904 u76 76) u84 84),Z973,Z973⟩,⟨(R (R (R Z1973 u70 70) u98 98) u104 104),Z5550,(R (R (R Z1973 u70 70) u98 98) u104 104),(R (R (R Z1973 u70 70) u98 98) u104 104)⟩,⟨(R u127 Z2850 127),Z6762,(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3854,(R (R Z7370 u40 40) u104 104),Z3854,Z3854⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z3976 u76 76),(R (R (R Z7446 u40 40) u98 98) u104 104),(R u1 Z18 1)⟩,⟨(R u30 (R u22 Z1081 22) 30),(R (R Z4934 u76 76) u84 84),(R u30 (R u22 Z1081 22) 30),(R u30 (R u22 Z1081 22) 30)⟩,⟨(R (R Z2131 u106 106) u107 107),(R Z5599 u96 96),(R (R Z2131 u106 106) u107 107),(R (R Z2131 u106 106) u107 107)⟩,⟨(R u113 Z2955 113),(R Z6828 u122 122),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u65 Z232 65),(R Z4236 u84 84),(R (R Z7776 u40 40) u104 104),(R u65 Z232 65)⟩,⟨Z1317,(R Z5056 u76 76),Z1317,Z1317⟩,⟨Z2338,(R Z5761 u106 106),Z2338,Z2338⟩,⟨Z3177,(R Z6941 u70 70),Z3177,Z3177⟩⟩,⟨⟨(R (R Z507 u76 76) u106 106),(R Z4544 u96 96),(R (R Z507 u76 76) u106 106),(R (R Z507 u76 76) u106 106)⟩,⟨(R Z1496 u94 94),Z5190,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R Z2504 u104 104),(R Z6042 u70 70),(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨Z3392,(R (R Z7111 u40 40) u104 104),Z3392,Z3392⟩⟩,⟨⟨(R u79 Z757 79),(R (R Z4745 u76 76) u107 107),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1826,(R Z5290 u84 84),Z1826,Z1826⟩,⟨(R u113 Z2732 113),Z6608,(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3688,(R Z7248 u98 98),Z3688,Z3688⟩⟩⟩,⟨⟨⟨Z35,Z4048,(R (R (R Z7590 u40 40) u98 98) u104 104),Z35⟩,⟨(R u88 Z1161 88),(R Z4988 u76 76),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z2149,(R Z5661 u96 96),Z2149,Z2149⟩,⟨Z2990,Z6869,Z2990,Z2990⟩⟩,⟨⟨(R u15 Z320 15),Z4368,(R (R Z7821 u40 40) u104 104),(R u15 Z320 15)⟩,⟨Z1376,Z5106,Z1376,Z1376⟩,⟨Z2356,(R (R Z5796 u106 106) u107 107),Z2356,Z2356⟩,⟨(R u63 Z3238 63),(R (R Z6992 u70 70) u98 98),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z587,(R Z4596 u106 106),Z587,Z587⟩,⟨(R u30 (R u22 Z1514 22) 30),(R Z5231 u84 84),(R u30 (R u22 Z1514 22) 30),(R u30 (R u22 Z1514 22) 30)⟩,⟨(R u113 Z2533 113),(R Z6194 u98 98),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3489,(R (R Z7152 u40 40) u104 104),Z3489,Z3489⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z4782 u84 84),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1896,(R Z5311 u84 84),Z1896,Z1896⟩,⟨Z2781,(R Z6702 u116 116),Z2781,Z2781⟩,⟨Z3759,(R (R Z7273 u40 40) u104 104),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4112 u76 76),(R (R (R Z7670 u40 40) u104 104) u116 116),(R u1 Z92 1)⟩,⟨Z1260,(R (R Z5010 u76 76) u96 96),Z1260,Z1260⟩,⟨Z2247,(R Z5715 u96 96),Z2247,Z2247⟩,⟨Z3073,(R Z6893 u70 70),Z3073,Z3073⟩⟩,⟨⟨(R u88 Z396 88),Z4468,(R Z7839 u122 122),(R u88 Z396 88)⟩,⟨Z1399,Z5135,Z1399,Z1399⟩,⟨Z2378,(R (R Z5839 u106 106) u107 107),Z2378,Z2378⟩,⟨(R u127 Z3261 127),(R Z7014 u70 70),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u79 Z660 79),Z4646,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R Z1631 u24 24),(R Z5249 u84 84),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u49 Z2549 49),Z6298,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3575,(R Z7169 u122 122),Z3575,Z3575⟩⟩,⟨⟨Z922,Z4872,Z922,Z922⟩,⟨Z1934,(R Z5533 u96 96),Z1934,Z1934⟩,⟨(R u63 Z2814 63),Z6742,(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3823,Z7295,Z3823,Z3823⟩⟩⟩,⟨⟨⟨Z164,Z4176,(R (R (R Z7752 u40 40) u98 98) u104 104),Z164⟩,⟨(R u30 Z1293 30),(R Z5028 u76 76),(R u30 Z1293 30),(R u30 Z1293 30)⟩,⟨(R (R Z2289 u106 106) u107 107),(R (R Z5741 u96 96) u107 107),(R (R Z2289 u106 106) u107 107),(R (R Z2289 u106 106) u107 107)⟩,⟨(R (R Z3121 u116 116) u122 122),(R Z6915 u70 70),(R (R Z3121 u116 116) u122 122),(R (R Z3121 u116 116) u122 122)⟩⟩,⟨⟨(R u65 Z452 65),(R Z4514 u96 96),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1418,Z5157,Z1418,Z1418⟩,⟨(R u63 (R u15 Z2420 15) 63),Z5919,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3296 127),(R (R Z7046 u40 40) u104 104),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨(R u15 Z727 15),Z4700,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1782,(R Z5268 u84 84),Z1782,Z1782⟩,⟨Z2664,Z6488,Z2664,Z2664⟩,⟨Z3637,(R (R Z7195 u40 40) u104 104),Z3637,Z3637⟩⟩,⟨⟨Z980,(R Z4912 u76 76),Z980,Z980⟩,⟨Z1989,Z5557,Z1989,Z1989⟩,⟨Z2860,Z6774,Z2860,Z2860⟩,⟨Z3862,(R (R Z7381 u40 40) u104 104),Z3862,Z3862⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4006 u96 96),Z7459,(R u65 Z22 65)⟩,⟨(R u30 (R u22 Z1085 22) 30),(R (R Z4955 u76 76) u96 96),(R u30 (R u22 Z1085 22) 30),(R u30 (R u22 Z1085 22) 30)⟩,⟨Z2137,(R Z5607 u96 96),Z2137,Z2137⟩,⟨Z2966,(R Z6843 u98 98),Z2966,Z2966⟩⟩,⟨⟨(R u65 Z239 65),(R Z4250 u84 84),(R (R (R Z7781 u40 40) u104 104) u122 122),(R u65 Z239 65)⟩,⟨(R (R Z1336 u94 94) u122 122),(R (R Z5062 u84 84) u96 96),(R (R Z1336 u94 94) u122 122),(R (R Z1336 u94 94) u122 122)⟩,⟨Z2343,(R Z5771 u106 106),Z2343,Z2343⟩,⟨Z3211,(R (R Z6961 u70 70) u98 98),Z3211,Z3211⟩⟩,⟨⟨Z512,Z4554,Z512,Z512⟩,⟨(R u30 (R u22 Z1502 22) 30),(R (R Z5211 u84 84) u96 96),(R u30 (R u22 Z1502 22) 30),(R u30 (R u22 Z1502 22) 30)⟩,⟨(R u49 Z2514 49),(R (R (R Z6076 u40 40) u70 70) u104 104),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3412,(R Z7129 u98 98),Z3412,Z3412⟩⟩,⟨⟨(R u15 Z761 15),Z4754,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1834,(R (R Z5295 u84 84) u106 106),Z1834,Z1834⟩,⟨(R u113 Z2743 113),(R (R Z6634 u40 40) u104 104),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3718,(R Z7252 u98 98),Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4072 u76 76),(R (R (R Z7615 u40 40) u104 104) u116 116),(R u1 Z39 1)⟩,⟨(R u88 Z1218 88),(R Z4992 u76 76),(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨Z2153,Z5677,Z2153,Z2153⟩,⟨(R u63 Z3023 63),(R Z6875 u116 116),(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R u79 Z335 79),(R Z4396 u106 106),(R (R (R Z7826 u40 40) u104 104) u122 122),(R u79 Z335 79)⟩,⟨Z1383,Z5113,Z1383,Z1383⟩,⟨Z2360,(R Z5800 u106 106),Z2360,Z2360⟩,⟨(R u127 Z3249 127),(R (R Z6996 u70 70) u98 98),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z591,Z4604,Z591,Z591⟩,⟨(R u30 (R u22 Z1518 22) 30),(R Z5235 u84 84),(R u30 (R u22 Z1518 22) 30),(R u30 (R u22 Z1518 22) 30)⟩,⟨(R u113 Z2537 113),(R (R Z6206 u40 40) u104 104),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3498,(R (R Z7156 u40 40) u104 104),Z3498,Z3498⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z4819 u106 106),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1906,(R (R Z5457 u96 96) u106 106),Z1906,Z1906⟩,⟨Z2791,(R Z6715 u70 70),Z2791,Z2791⟩,⟨Z3763,(R (R (R Z7277 u40 40) u104 104) u122 122),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4142,(R Z7679 u116 116),(R u65 Z117 65)⟩,⟨Z1267,(R (R Z5015 u76 76) u107 107),Z1267,Z1267⟩,⟨Z2251,(R Z5723 u96 96),Z2251,Z2251⟩,⟨Z3087,(R Z6897 u70 70),Z3087,Z3087⟩⟩,⟨⟨(R u1 Z415 1),Z4478,(R Z7846 u116 116),(R u1 Z415 1)⟩,⟨Z1403,(R Z5139 u96 96),Z1403,Z1403⟩,⟨Z2388,(R Z5843 u106 106),Z2388,Z2388⟩,⟨(R u63 Z3267 63),(R (R (R (R Z7019 u40 40) u70 70) u104 104) u116 116),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u30 Z688 30),(R (R Z4652 u106 106) u107 107),(R u30 Z688 30),(R u30 Z688 30)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5256 u84 84),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R (R (R Z2593 u98 98) u116 116) u122 122),(R (R Z6322 u40 40) u104 104),(R (R (R Z2593 u98 98) u116 116) u122 122),(R (R (R Z2593 u98 98) u116 116) u122 122)⟩,⟨Z3596,Z7176,Z3596,Z3596⟩⟩,⟨⟨Z961,(R Z4885 u106 106),Z961,Z961⟩,⟨Z1944,(R Z5537 u96 96),Z1944,Z1944⟩,⟨(R u63 Z2826 63),Z6751,(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3829,(R (R Z7325 u40 40) u104 104),Z3829,Z3829⟩⟩⟩,⟨⟨⟨Z174,(R Z4196 u84 84),(R (R Z7756 u98 98) u116 116),Z174⟩,⟨Z1297,(R (R Z5038 u76 76) u106 106),Z1297,Z1297⟩,⟨(R (R Z2293 u76 76) u107 107),(R Z5749 u96 96),(R (R Z2293 u76 76) u107 107),(R (R Z2293 u76 76) u107 107)⟩,⟨(R u63 Z3128 63),(R (R Z6922 u70 70) u98 98),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z471,(R Z4522 u96 96),Z471,Z471⟩,⟨(R (R (R Z1445 u76 76) u84 84) u96 96),Z5161,(R (R (R Z1445 u76 76) u84 84) u96 96),(R (R (R Z1445 u76 76) u84 84) u96 96)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z5982,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3318,(R Z7052 u122 122),Z3318,Z3318⟩⟩,⟨⟨(R u15 Z741 15),Z4716,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1797,(R Z5273 u84 84),Z1797,Z1797⟩,⟨Z2668,(R (R (R Z6544 u40 40) u98 98) u104 104),Z2668,Z2668⟩,⟨Z3644,(R Z7201 u122 122),Z3644,Z3644⟩⟩,⟨⟨Z990,(R Z4920 u76 76),Z990,Z990⟩,⟨Z2016,(R (R Z5566 u106 106) u107 107),Z2016,Z2016⟩,⟨(R (R Z2884 u24 24) u40 40),Z6784,(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩,⟨Z3868,Z7390,Z3868,Z3868⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4022 u106 106),(R (R Z7472 u40 40) u104 104),(R u65 Z26 65)⟩,⟨(R u22 Z1095 22),(R Z4970 u76 76),(R u22 Z1095 22),(R u22 Z1095 22)⟩,⟨Z2141,Z5623,Z2141,Z2141⟩,⟨Z2978,(R (R Z6849 u40 40) u104 104),Z2978,Z2978⟩⟩,⟨⟨(R u22 Z263 22),(R Z4326 u96 96),(R (R Z7799 u40 40) u104 104),(R u22 Z263 22)⟩,⟨Z1341,(R Z5068 u84 84),Z1341,Z1341⟩,⟨Z2348,(R Z5777 u107 107),Z2348,Z2348⟩,⟨(R (R Z3226 u94 94) u122 122),(R Z6973 u70 70),(R (R Z3226 u94 94) u122 122),(R (R Z3226 u94 94) u122 122)⟩⟩,⟨⟨(R u15 Z531 15),Z4572,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u30 Z1506 30),(R Z5223 u84 84),(R u30 Z1506 30),(R u30 Z1506 30)⟩,⟨(R u113 Z2525 113),(R Z6130 u98 98),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3434,(R Z7133 u98 98),Z3434,Z3434⟩⟩,⟨⟨(R u15 Z765 15),(R Z4761 u106 106),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R (R (R Z1865 u98 98) u104 104) u116 116),(R (R Z5301 u84 84) u107 107),(R (R (R Z1865 u98 98) u104 104) u116 116),(R (R (R Z1865 u98 98) u104 104) u116 116)⟩,⟨Z2753,(R (R (R Z6644 u40 40) u104 104) u116 116),Z2753,Z2753⟩,⟨Z3724,(R (R Z7256 u98 98) u122 122),Z3724,Z3724⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4086 u76 76),(R (R (R Z7645 u40 40) u98 98) u104 104),(R u1 Z43 1)⟩,⟨(R (R u88 (R Z1232 u86 86) 88) u96 96),(R (R Z5002 u76 76) u96 96),(R (R u88 (R Z1232 u86 86) 88) u96 96),(R (R u88 (R Z1232 u86 86) 88) u96 96)⟩,⟨Z2204,(R Z5691 u106 106),Z2204,Z2204⟩,⟨(R u63 Z3037 63),(R (R Z6882 u116 116) u122 122),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u79 Z344 79),Z4424,(R (R (R Z7830 u40 40) u104 104) u116 116),(R u79 Z344 79)⟩,⟨Z1390,(R Z5120 u106 106),Z1390,Z1390⟩,⟨Z2364,Z5807,Z2364,Z2364⟩,⟨(R u127 Z3253 127),(R (R (R Z7000 u70 70) u98 98) u122 122),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u79 Z645 79),Z4616,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1553,(R Z5239 u84 84),Z1553,Z1553⟩,⟨Z2541,Z6218,Z2541,Z2541⟩,⟨Z3536,(R Z7160 u116 116),Z3536,Z3536⟩⟩,⟨⟨(R u22 Z875 22),(R (R Z4852 u96 96) u106 106),(R u22 Z875 22),(R u22 Z875 22)⟩,⟨Z1920,(R Z5521 u96 96),Z1920,Z1920⟩,⟨(R Z2801 u86 86),(R Z6722 u70 70),(R Z2801 u86 86),(R Z2801 u86 86)⟩,⟨Z3771,Z7283,Z3771,Z3771⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4150,(R (R (R Z7734 u40 40) u98 98) u104 104),(R u65 Z129 65)⟩,⟨Z1282,(R Z5019 u76 76),Z1282,Z1282⟩,⟨Z2256,(R Z5731 u96 96),Z2256,Z2256⟩,⟨Z3095,(R Z6901 u70 70),Z3095,Z3095⟩⟩,⟨⟨(R u65 Z434 65),(R Z4488 u106 106),(R Z7851 u122 122),(R u65 Z434 65)⟩,⟨Z1407,(R Z5145 u96 96),Z1407,Z1407⟩,⟨(R Z2395 u106 106),(R Z5849 u106 106),(R Z2395 u106 106),(R Z2395 u106 106)⟩,⟨(R u63 Z3271 63),(R (R Z7024 u70 70) u116 116),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨Z693,(R Z4668 u106 106),Z693,Z693⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5260 u84 84) u96 96),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2610 49),Z6414,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3616,Z7182,Z3616,Z3616⟩⟩,⟨⟨(R Z966 u84 84),Z4894,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R Z1950 u40 40),(R Z5541 u96 96),(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨(R u127 Z2841 127),(R (R Z6757 u40 40) u104 104),(R u127 Z2841 127),(R u127 Z2841 127)⟩,⟨Z3842,(R (R (R Z7355 u40 40) u98 98) u104 104),Z3842,Z3842⟩⟩⟩,⟨⟨⟨(R Z190 u84 84),(R Z4208 u84 84),(R (R Z7760 u98 98) u116 116),(R Z190 u84 84)⟩,⟨Z1302,(R (R Z5043 u76 76) u107 107),Z1302,Z1302⟩,⟨Z2316,Z5753,Z2316,Z2316⟩,⟨(R u127 Z3153 127),(R (R Z6929 u70 70) u116 116),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z481,(R (R Z4527 u96 96) u106 106),Z481,Z481⟩,⟨Z1465,(R (R Z5172 u106 106) u107 107),Z1465,Z1465⟩,⟨Z2477,(R (R Z6002 u40 40) u104 104),Z2477,Z2477⟩,⟨Z3325,Z7062,Z3325,Z3325⟩⟩,⟨⟨(R u79 Z745 79),Z4728,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R Z1813 u107 107),(R Z5277 u84 84),(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨Z2672,(R Z6562 u98 98),Z2672,Z2672⟩,⟨Z3661,(R Z7224 u116 116),Z3661,Z3661⟩⟩,⟨⟨Z1063,(R (R (R Z4926 u76 76) u84 84) u96 96),Z1063,Z1063⟩,⟨(R Z2028 u104 104),Z5577,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R (R Z2906 u104 104) u116 116),(R (R Z6811 u40 40) u104 104),(R (R Z2906 u104 104) u116 116),(R (R Z2906 u104 104) u116 116)⟩,⟨Z3876,(R Z7424 u98 98),Z3876,Z3876⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3885,(R Z7431 u116 116),(R u1 Z5 1)⟩,⟨(R Z1072 u86 86),(R (R (R Z4931 u76 76) u84 84) u107 107),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z2107,Z5586,Z2107,Z2107⟩,⟨(R u49 Z2932 49),Z6823,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u1 Z200 1),(R Z4224 u84 84),(R (R Z7765 u98 98) u122 122),(R u1 Z200 1)⟩,⟨(R u30 Z1307 30),(R Z5052 u76 76),(R u30 Z1307 30),(R u30 Z1307 30)⟩,⟨Z2329,Z5758,Z2329,Z2329⟩,⟨(R u127 Z3165 127),(R Z6937 u70 70),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z491,(R Z4538 u96 96),Z491,Z491⟩,⟨Z1493,(R Z5177 u106 106),Z1493,Z1493⟩,⟨(R Z2501 u104 104),(R Z6028 u122 122),(R Z2501 u104 104),(R Z2501 u104 104)⟩,⟨Z3357,Z7095,Z3357,Z3357⟩⟩,⟨⟨(R u79 Z750 79),(R (R Z4740 u76 76) u96 96),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1820,(R Z5283 u84 84),Z1820,Z1820⟩,⟨(R u49 Z2719 49),Z6578,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3682,(R Z7235 u116 116),Z3682,Z3682⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4040,(R (R Z7487 u116 116) u122 122),(R u65 Z31 65)⟩,⟨(R u88 Z1156 88),(R Z4981 u76 76),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨Z2146,(R (R Z5656 u96 96) u106 106),Z2146,Z2146⟩,⟨Z2987,(R (R (R Z6866 u40 40) u104 104) u116 116),Z2987,Z2987⟩⟩,⟨⟨(R u15 Z308 15),Z4360,(R (R Z7818 u40 40) u104 104),(R u15 Z308 15)⟩,⟨Z1370,Z5103,Z1370,Z1370⟩,⟨Z2353,Z5786,Z2353,Z2353⟩,⟨(R u63 Z3233 63),(R (R Z6979 u70 70) u116 116),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z580,Z4588,Z580,Z580⟩,⟨(R u30 (R u22 Z1511 22) 30),(R (R Z5228 u84 84) u106 106),(R u30 (R u22 Z1511 22) 30),(R u30 (R u22 Z1511 22) 30)⟩,⟨(R u113 Z2530 113),Z6176,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3465,Z7146,Z3465,Z3465⟩⟩,⟨⟨(R u79 Z788 79),(R Z4774 u84 84),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1873,(R Z5308 u84 84),Z1873,Z1873⟩,⟨(R u22 Z2769 22),(R Z6672 u122 122),(R u22 Z2769 22),(R u22 Z2769 22)⟩,⟨Z3746,Z7267,Z3746,Z3746⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4100 u76 76) u107 107),(R (R Z7660 u40 40) u104 104),(R u65 Z69 65)⟩,⟨Z1254,(R (R Z5007 u76 76) u96 96),Z1254,Z1254⟩,⟨Z2244,(R (R Z5710 u96 96) u106 106),Z2244,Z2244⟩,⟨(R u127 Z3062 127),(R Z6889 u70 70),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z4452,(R Z7836 u122 122),(R (R Z378 u24 24) u40 40)⟩,⟨Z1396,Z5130,Z1396,Z1396⟩,⟨Z2374,Z5816,Z2374,Z2374⟩,⟨(R u127 Z3258 127),(R (R Z7008 u70 70) u122 122),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u79 Z657 79),Z4636,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5246 u84 84),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2546 49),(R Z6232 u122 122),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3560,Z7165,Z3560,Z3560⟩⟩,⟨⟨(R Z914 u84 84),Z4867,(R Z914 u84 84),(R Z914 u84 84)⟩,⟨Z1930,Z5530,Z1930,Z1930⟩,⟨Z2806,Z6731,Z2806,Z2806⟩,⟨Z3799,(R Z7289 u122 122),Z3799,Z3799⟩⟩⟩,⟨⟨⟨Z159,(R Z4164 u106 106),(R (R (R Z7749 u40 40) u98 98) u104 104),Z159⟩,⟨Z1288,(R Z5025 u76 76),Z1288,Z1288⟩,⟨Z2261,(R (R Z5736 u96 96) u106 106),Z2261,Z2261⟩,⟨(R (R Z3118 u116 116) u122 122),(R Z6911 u70 70),(R (R Z3118 u116 116) u122 122),(R (R Z3118 u116 116) u122 122)⟩⟩,⟨⟨(R u65 Z447 65),Z4502,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1412,Z5154,Z1412,Z1412⟩,⟨(R Z2400 u106 106),(R Z5858 u107 107),(R Z2400 u106 106),(R Z2400 u106 106)⟩,⟨(R u127 Z3292 127),(R (R Z7034 u70 70) u116 116),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R (R Z722 u70 70) u94 94),(R Z4688 u107 107),(R (R Z722 u70 70) u94 94),(R (R Z722 u70 70) u94 94)⟩,⟨Z1737,(R (R Z5265 u84 84) u96 96),Z1737,Z1737⟩,⟨(R u113 Z2636 113),(R Z6454 u98 98),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3632,Z7190,Z3632,Z3632⟩⟩,⟨⟨Z974,(R Z4909 u76 76),Z974,Z974⟩,⟨(R (R Z1975 u70 70) u98 98),(R Z5552 u106 106),(R (R Z1975 u70 70) u98 98),(R (R Z1975 u70 70) u98 98)⟩,⟨(R u127 Z2852 127),(R Z6763 u122 122),(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3858,(R (R Z7378 u40 40) u104 104),Z3858,Z3858⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3978,(R Z7451 u98 98),(R u65 Z19 65)⟩,⟨(R u22 Z1082 22),(R (R Z4935 u76 76) u84 84),(R u22 Z1082 22),(R u22 Z1082 22)⟩,⟨(R (R Z2133 u106 106) u107 107),(R (R Z5601 u96 96) u106 106),(R (R Z2133 u106 106) u107 107),(R (R Z2133 u106 106) u107 107)⟩,⟨(R u113 Z2956 113),(R Z6839 u98 98),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u65 Z233 65),(R Z4240 u84 84),(R (R Z7777 u40 40) u104 104),(R u65 Z233 65)⟩,⟨Z1322,(R Z5059 u84 84),Z1322,Z1322⟩,⟨Z2339,Z5766,Z2339,Z2339⟩,⟨(R u30 Z3195 30),(R (R Z6943 u70 70) u116 116),(R u30 Z3195 30),(R u30 Z3195 30)⟩⟩,⟨⟨(R (R Z508 u76 76) u106 106),(R Z4548 u96 96),(R (R Z508 u76 76) u106 106),(R (R Z508 u76 76) u106 106)⟩,⟨(R Z1497 u94 94),Z5191,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R Z2505 u104 104),(R Z6054 u70 70),(R Z2505 u104 104),(R Z2505 u104 104)⟩,⟨Z3395,Z7112,Z3395,Z3395⟩⟩,⟨⟨Z758,(R Z4747 u76 76),Z758,Z758⟩,⟨Z1828,(R (R (R Z5292 u84 84) u106 106) u107 107),Z1828,Z1828⟩,⟨(R u113 Z2733 113),Z6612,(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3697,(R Z7249 u98 98),Z3697,Z3697⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4056 u76 76) u84 84),(R (R Z7605 u40 40) u104 104),(R u1 Z36 1)⟩,⟨(R u88 Z1162 88),(R Z4989 u76 76),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z2150,(R Z5662 u96 96),Z2150,Z2150⟩,⟨Z2991,Z6870,Z2991,Z2991⟩⟩,⟨⟨(R u79 Z328 79),(R Z4378 u96 96),(R (R (R Z7822 u40 40) u104 104) u122 122),(R u79 Z328 79)⟩,⟨Z1377,(R Z5108 u106 106),Z1377,Z1377⟩,⟨Z2357,(R Z5797 u106 106),Z2357,Z2357⟩,⟨(R u63 Z3241 63),(R (R Z6993 u70 70) u98 98),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z588,(R Z4598 u107 107),Z588,Z588⟩,⟨(R u30 (R u22 Z1515 22) 30),(R Z5232 u84 84),(R u30 (R u22 Z1515 22) 30),(R u30 (R u22 Z1515 22) 30)⟩,⟨(R u113 Z2534 113),(R Z6196 u98 98),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3493,(R (R Z7153 u40 40) u104 104),Z3493,Z3493⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z4815 u96 96),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1899,(R Z5312 u84 84),Z1899,Z1899⟩,⟨Z2782,(R Z6712 u122 122),Z2782,Z2782⟩,⟨Z3760,(R (R Z7274 u40 40) u104 104),Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4116 u76 76),(R (R Z7671 u40 40) u104 104),(R u1 Z104 1)⟩,⟨Z1262,(R (R Z5011 u76 76) u96 96),Z1262,Z1262⟩,⟨Z2248,(R Z5716 u96 96),Z2248,Z2248⟩,⟨Z3082,(R (R (R Z6894 u40 40) u70 70) u104 104),Z3082,Z3082⟩⟩,⟨⟨(R (R Z401 u70 70) u104 104),(R Z4470 u96 96),(R Z7840 u116 116),(R (R Z401 u70 70) u104 104)⟩,⟨Z1400,Z5136,Z1400,Z1400⟩,⟨Z2382,(R (R Z5840 u106 106) u107 107),Z2382,Z2382⟩,⟨(R u127 Z3263 127),(R (R (R Z7016 u40 40) u70 70) u104 104),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨Z669,Z4648,Z669,Z669⟩,⟨Z1659,(R (R Z5251 u84 84) u106 106),Z1659,Z1659⟩,⟨(R u49 Z2550 49),Z6302,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3578,(R (R Z7171 u116 116) u122 122),Z3578,Z3578⟩⟩,⟨⟨Z940,Z4873,Z940,Z940⟩,⟨Z1941,(R Z5534 u96 96),Z1941,Z1941⟩,⟨(R u63 Z2815 63),Z6744,(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3826,Z7298,Z3826,Z3826⟩⟩⟩,⟨⟨⟨Z165,Z4180,(R (R (R (R Z7753 u40 40) u98 98) u104 104) u122 122),Z165⟩,⟨(R u30 Z1294 30),(R (R Z5029 u76 76) u106 106),(R u30 Z1294 30),(R u30 Z1294 30)⟩,⟨(R (R (R Z2290 u76 76) u106 106) u107 107),(R Z5746 u96 96),(R (R (R Z2290 u76 76) u106 106) u107 107),(R (R (R Z2290 u76 76) u106 106) u107 107)⟩,⟨(R (R Z3123 u116 116) u122 122),(R (R Z6916 u70 70) u122 122),(R (R Z3123 u116 116) u122 122),(R (R Z3123 u116 116) u122 122)⟩⟩,⟨⟨Z455,(R Z4516 u96 96),Z455,Z455⟩,⟨Z1424,(R Z5158 u106 106),Z1424,Z1424⟩,⟨(R u63 (R u15 Z2421 15) 63),Z5962,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3298 127),Z7047,(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R u15 Z728 15),Z4704,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1783,(R Z5269 u84 84),Z1783,Z1783⟩,⟨Z2665,(R Z6534 u98 98),Z2665,Z2665⟩,⟨Z3639,Z7196,Z3639,Z3639⟩⟩,⟨⟨Z984,(R (R Z4914 u76 76) u106 106),Z984,Z984⟩,⟨(R Z1999 u40 40),Z5558,(R Z1999 u40 40),(R Z1999 u40 40)⟩,⟨(R Z2881 u24 24),Z6775,(R Z2881 u24 24),(R Z2881 u24 24)⟩,⟨Z3863,(R (R (R Z7382 u40 40) u104 104) u122 122),Z3863,Z3863⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4008 u96 96),(R (R Z7469 u40 40) u104 104),(R u65 Z23 65)⟩,⟨(R u22 Z1086 22),(R Z4966 u76 76),(R u22 Z1086 22),(R u22 Z1086 22)⟩,⟨Z2138,Z5608,Z2138,Z2138⟩,⟨Z2968,(R Z6844 u98 98),Z2968,Z2968⟩⟩,⟨⟨(R Z244 u70 70),(R Z4252 u84 84),(R Z7788 u116 116),(R Z244 u70 70)⟩,⟨(R (R Z1337 u94 94) u122 122),(R Z5063 u84 84),(R (R Z1337 u94 94) u122 122),(R (R Z1337 u94 94) u122 122)⟩,⟨Z2344,(R Z5772 u106 106),Z2344,Z2344⟩,⟨Z3217,(R Z6962 u70 70),Z3217,Z3217⟩⟩,⟨⟨(R u15 Z518 15),Z4560,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R u30 Z1503 30),(R Z5212 u84 84),(R u30 Z1503 30),(R u30 Z1503 30)⟩,⟨(R u49 Z2515 49),(R (R Z6090 u70 70) u116 116),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3418,(R (R (R Z7130 u40 40) u98 98) u104 104),Z3418,Z3418⟩⟩,⟨⟨(R u15 Z762 15),Z4755,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1838,(R (R Z5296 u84 84) u106 106),Z1838,Z1838⟩,⟨(R u113 Z2744 113),(R (R Z6636 u40 40) u104 104),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3719,(R Z7253 u98 98),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4076 u76 76),(R (R Z7616 u40 40) u104 104),(R u1 Z40 1)⟩,⟨(R (R u88 (R (R Z1229 u84 84) u86 86) 88) u96 96),(R (R Z4995 u76 76) u106 106),(R (R u88 (R (R Z1229 u84 84) u86 86) 88) u96 96),(R (R u88 (R (R Z1229 u84 84) u86 86) 88) u96 96)⟩,⟨Z2154,Z5678,Z2154,Z2154⟩,⟨(R u63 Z3024 63),(R Z6878 u116 116),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u79 Z340 79),(R Z4400 u107 107),(R (R (R Z7827 u40 40) u104 104) u116 116),(R u79 Z340 79)⟩,⟨Z1387,Z5114,Z1387,Z1387⟩,⟨Z2361,(R Z5801 u106 106),Z2361,Z2361⟩,⟨(R u127 Z3250 127),(R (R Z6997 u70 70) u98 98),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z618,Z4608,Z618,Z618⟩,⟨(R u30 Z1519 30),(R (R Z5236 u84 84) u96 96),(R u30 Z1519 30),(R u30 Z1519 30)⟩,⟨(R u113 Z2538 113),Z6210,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3505,(R (R (R Z7157 u40 40) u104 104) u122 122),Z3505,Z3505⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z4822,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1912,Z5464,Z1912,Z1912⟩,⟨Z2793,(R Z6716 u70 70),Z2793,Z2793⟩,⟨Z3764,Z7278,Z3764,Z3764⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4144,(R Z7685 u116 116),(R u65 Z118 65)⟩,⟨Z1268,(R Z5016 u76 76),Z1268,Z1268⟩,⟨Z2252,(R Z5724 u96 96),Z2252,Z2252⟩,⟨Z3091,(R (R Z6898 u70 70) u116 116),Z3091,Z3091⟩⟩,⟨⟨(R u1 Z420 1),Z4480,(R (R Z7847 u116 116) u122 122),(R u1 Z420 1)⟩,⟨Z1404,(R Z5140 u96 96),Z1404,Z1404⟩,⟨Z2389,(R Z5846 u106 106),Z2389,Z2389⟩,⟨(R u63 Z3268 63),(R (R (R Z7020 u40 40) u70 70) u104 104),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨Z689,(R Z4656 u106 106),Z689,Z689⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5257 u84 84),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2594,(R Z6338 u116 116),Z2594,Z2594⟩,⟨Z3604,(R Z7178 u98 98),Z3604,Z3604⟩⟩,⟨⟨Z962,(R Z4888 u106 106),Z962,Z962⟩,⟨(R Z1945 u40 40),(R Z5538 u96 96),(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨(R u127 Z2834 127),Z6752,(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3830,(R (R Z7336 u40 40) u104 104),Z3830,Z3830⟩⟩⟩,⟨⟨⟨Z180,(R Z4200 u84 84),(R Z7757 u98 98),Z180⟩,⟨Z1298,(R (R Z5039 u76 76) u106 106),Z1298,Z1298⟩,⟨(R (R Z2294 u76 76) u106 106),(R Z5750 u96 96),(R (R Z2294 u76 76) u106 106),(R (R Z2294 u76 76) u106 106)⟩,⟨(R u63 Z3140 63),(R Z6923 u70 70),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z472,(R Z4524 u96 96),Z472,Z472⟩,⟨(R (R (R Z1446 u76 76) u84 84) u96 96),Z5162,(R (R (R Z1446 u76 76) u84 84) u96 96),(R (R (R Z1446 u76 76) u84 84) u96 96)⟩,⟨Z2454,(R Z5990 u98 98),Z2454,Z2454⟩,⟨Z3320,(R Z7058 u98 98),Z3320,Z3320⟩⟩,⟨⟨(R u79 Z742 79),Z4718,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1798,(R Z5274 u84 84),Z1798,Z1798⟩,⟨Z2669,(R Z6546 u98 98),Z2669,Z2669⟩,⟨Z3654,Z7215,Z3654,Z3654⟩⟩,⟨⟨(R Z996 u24 24),(R (R Z4923 u76 76) u84 84),(R Z996 u24 24),(R Z996 u24 24)⟩,⟨(R Z2024 u104 104),(R Z5567 u106 106),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R (R Z2885 u24 24) u40 40),(R (R Z6786 u40 40) u104 104),(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩,⟨Z3873,(R Z7392 u116 116),Z3873,Z3873⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4024 u106 106),(R (R (R Z7473 u40 40) u104 104) u122 122),(R u65 Z27 65)⟩,⟨(R u30 (R u22 Z1096 22) 30),(R (R Z4972 u76 76) u106 106),(R u30 (R u22 Z1096 22) 30),(R u30 (R u22 Z1096 22) 30)⟩,⟨Z2142,(R (R Z5632 u106 106) u107 107),Z2142,Z2142⟩,⟨Z2979,Z6851,Z2979,Z2979⟩⟩,⟨⟨(R u22 Z266 22),(R Z4328 u96 96),(R (R (R Z7800 u40 40) u104 104) u116 116),(R u22 Z266 22)⟩,⟨Z1343,(R Z5069 u84 84),Z1343,Z1343⟩,⟨Z2349,Z5782,Z2349,Z2349⟩,⟨(R Z3227 u94 94),(R (R (R Z6975 u40 40) u70 70) u104 104),(R Z3227 u94 94),(R Z3227 u94 94)⟩⟩,⟨⟨(R u79 Z550 79),Z4576,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u30 Z1507 30),(R (R Z5224 u84 84) u96 96),(R u30 Z1507 30),(R u30 Z1507 30)⟩,⟨(R u113 Z2526 113),Z6134,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3436,(R (R Z7134 u98 98) u116 116),Z3436,Z3436⟩⟩,⟨⟨(R u15 Z766 15),Z4764,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R (R Z1866 u98 98) u104 104),(R (R Z5302 u84 84) u107 107),(R (R Z1866 u98 98) u104 104),(R (R Z1866 u98 98) u104 104)⟩,⟨(R u22 Z2757 22),(R (R Z6646 u40 40) u104 104),(R u22 Z2757 22),(R u22 Z2757 22)⟩,⟨Z3733,(R (R Z7258 u40 40) u104 104),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4088 u76 76),(R Z7646 u98 98),(R u1 Z44 1)⟩,⟨(R (R u88 (R Z1233 u84 84) 88) u96 96),(R (R Z5003 u76 76) u96 96),(R (R u88 (R Z1233 u84 84) 88) u96 96),(R (R u88 (R Z1233 u84 84) 88) u96 96)⟩,⟨Z2212,(R Z5692 u106 106),Z2212,Z2212⟩,⟨(R u127 Z3045 127),(R Z6884 u70 70),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u79 Z346 79),(R Z4428 u96 96),(R (R (R (R Z7831 u40 40) u104 104) u116 116) u122 122),(R u79 Z346 79)⟩,⟨Z1392,Z5125,Z1392,Z1392⟩,⟨Z2365,Z5810,Z2365,Z2365⟩,⟨(R u127 Z3254 127),(R Z7001 u70 70),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u79 Z646 79),Z4618,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R Z5240 u84 84) u106 106),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2542 49),(R Z6222 u116 116),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3539,Z7161,Z3539,Z3539⟩⟩,⟨⟨Z888,(R Z4855 u96 96),Z888,Z888⟩,⟨Z1922,Z5522,Z1922,Z1922⟩,⟨(R Z2802 u86 86),(R (R (R Z6724 u40 40) u70 70) u104 104),(R Z2802 u86 86),(R Z2802 u86 86)⟩,⟨Z3773,(R Z7284 u116 116),Z3773,Z3773⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4152,(R Z7736 u98 98),(R u65 Z130 65)⟩,⟨Z1283,(R Z5020 u76 76),Z1283,Z1283⟩,⟨Z2257,(R (R (R Z5732 u96 96) u106 106) u107 107),Z2257,Z2257⟩,⟨Z3096,(R Z6905 u70 70),Z3096,Z3096⟩⟩,⟨⟨(R u65 Z437 65),(R Z4492 u107 107),(R (R Z7852 u116 116) u122 122),(R u65 Z437 65)⟩,⟨Z1408,(R Z5146 u96 96),Z1408,Z1408⟩,⟨(R Z2396 u106 106),(R Z5850 u106 106),(R Z2396 u106 106),(R Z2396 u106 106)⟩,⟨(R u63 Z3272 63),(R (R Z7026 u70 70) u122 122),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨Z704,(R Z4672 u106 106),Z704,Z704⟩,⟨Z1723,(R (R (R Z5261 u84 84) u96 96) u106 106),Z1723,Z1723⟩,⟨(R u113 Z2632 113),(R (R Z6422 u40 40) u104 104),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3617,Z7183,Z3617,Z3617⟩⟩,⟨⟨(R Z967 u84 84),Z4897,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1958,(R Z5544 u106 106),Z1958,Z1958⟩,⟨(R u127 Z2846 127),Z6759,(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3847,(R Z7356 u98 98),Z3847,Z3847⟩⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),(R (R Z4210 u84 84) u96 96),(R Z7761 u98 98),(R (R Z191 u76 76) u84 84)⟩,⟨Z1303,(R (R Z5044 u76 76) u107 107),Z1303,Z1303⟩,⟨Z2318,(R Z5754 u106 106),Z2318,Z2318⟩,⟨(R u127 Z3154 127),(R Z6930 u70 70),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z482,(R (R Z4528 u96 96) u106 106),Z482,Z482⟩,⟨Z1473,(R Z5173 u106 106),Z1473,Z1473⟩,⟨(R Z2478 u40 40),Z6006,(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨Z3328,(R Z7067 u122 122),Z3328,Z3328⟩⟩,⟨⟨(R u79 Z746 79),Z4732,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1814,(R (R Z5278 u84 84) u106 106),Z1814,Z1814⟩,⟨Z2673,(R (R Z6566 u98 98) u122 122),Z2673,Z2673⟩,⟨Z3671,(R Z7226 u122 122),Z3671,Z3671⟩⟩,⟨⟨Z1064,(R (R Z4927 u76 76) u84 84),Z1064,Z1064⟩,⟨Z2029,Z5580,Z2029,Z2029⟩,⟨Z2912,(R Z6817 u122 122),Z2912,Z2912⟩,⟨Z3878,Z7425,Z3878,Z3878⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3886,Z7432,(R u1 Z6 1)⟩,⟨(R Z1074 u86 86),(R (R Z4932 u76 76) u84 84),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z2108,Z5589,Z2108,Z2108⟩,⟨(R u113 Z2952 113),Z6824,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u1 Z201 1),(R (R Z4228 u84 84) u106 106),(R (R Z7766 u98 98) u116 116),(R u1 Z201 1)⟩,⟨Z1308,(R Z5054 u76 76),Z1308,Z1308⟩,⟨Z2330,Z5759,Z2330,Z2330⟩,⟨(R u127 Z3166 127),(R (R (R Z6939 u40 40) u70 70) u104 104),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z502,(R Z4540 u96 96),Z502,Z502⟩,⟨(R Z1494 u94 94),Z5183,(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨(R Z2502 u104 104),(R Z6030 u70 70),(R Z2502 u104 104),(R Z2502 u104 104)⟩,⟨Z3359,(R (R Z7100 u40 40) u104 104),Z3359,Z3359⟩⟩,⟨⟨(R u79 Z751 79),(R Z4742 u76 76),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1821,(R Z5284 u84 84),Z1821,Z1821⟩,⟨(R u113 Z2727 113),(R (R Z6602 u40 40) u104 104),(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3684,Z7236,Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4044,(R (R Z7571 u40 40) u104 104),(R u65 Z32 65)⟩,⟨(R u88 Z1158 88),(R Z4982 u76 76),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z2147,(R Z5659 u96 96),Z2147,Z2147⟩,⟨Z2988,(R (R Z6867 u40 40) u104 104),Z2988,Z2988⟩⟩,⟨⟨(R u15 Z309 15),Z4364,(R (R Z7819 u40 40) u104 104),(R u15 Z309 15)⟩,⟨Z1371,(R Z5104 u96 96),Z1371,Z1371⟩,⟨Z2354,Z5787,Z2354,Z2354⟩,⟨(R u63 Z3234 63),(R Z6980 u70 70),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z581,Z4590,Z581,Z581⟩,⟨(R u30 Z1512 30),(R (R Z5229 u84 84) u107 107),(R u30 Z1512 30),(R u30 Z1512 30)⟩,⟨(R u113 Z2531 113),Z6182,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3467,Z7147,Z3467,Z3467⟩⟩,⟨⟨(R u79 Z793 79),(R Z4775 u84 84),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z1874,(R Z5309 u84 84),Z1874,Z1874⟩,⟨(R u22 Z2773 22),Z6684,(R u22 Z2773 22),(R u22 Z2773 22)⟩,⟨Z3756,Z7270,Z3756,Z3756⟩⟩⟩,⟨⟨⟨Z88,(R Z4104 u76 76),(R (R Z7668 u40 40) u104 104),Z88⟩,⟨Z1257,(R (R Z5008 u76 76) u96 96),Z1257,Z1257⟩,⟨Z2245,(R Z5713 u96 96),Z2245,Z2245⟩,⟨(R Z3068 u107 107),(R (R Z6891 u70 70) u98 98),(R Z3068 u107 107),(R Z3068 u107 107)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),Z4456,(R Z7837 u116 116),(R (R Z379 u24 24) u40 40)⟩,⟨Z1397,(R Z5131 u106 106),Z1397,Z1397⟩,⟨Z2376,(R (R Z5817 u106 106) u107 107),Z2376,Z2376⟩,⟨(R u127 Z3259 127),(R (R (R Z7009 u40 40) u70 70) u104 104),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u79 Z658 79),Z4640,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z5247 u84 84) u96 96),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2547 49),(R (R Z6266 u40 40) u104 104),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3561,(R Z7166 u122 122),Z3561,Z3561⟩⟩,⟨⟨(R Z915 u86 86),(R Z4869 u106 106),(R Z915 u86 86),(R Z915 u86 86)⟩,⟨Z1931,Z5531,Z1931,Z1931⟩,⟨(R u63 Z2808 63),(R Z6738 u98 98),(R u63 Z2808 63),(R u63 Z2808 63)⟩,⟨Z3800,(R Z7290 u116 116),Z3800,Z3800⟩⟩⟩,⟨⟨⟨Z160,(R Z4168 u107 107),(R (R (R Z7750 u40 40) u98 98) u104 104),Z160⟩,⟨(R u30 Z1289 30),(R Z5026 u76 76),(R u30 Z1289 30),(R u30 Z1289 30)⟩,⟨Z2262,(R (R Z5737 u96 96) u106 106),Z2262,Z2262⟩,⟨(R (R Z3119 u116 116) u122 122),(R Z6912 u70 70),(R (R Z3119 u116 116) u122 122),(R (R Z3119 u116 116) u122 122)⟩⟩,⟨⟨(R u65 Z449 65),Z4508,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1413,Z5155,Z1413,Z1413⟩,⟨(R u63 (R u15 Z2411 15) 63),Z5869,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3293 127),(R (R (R Z7035 u70 70) u116 116) u122 122),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R (R Z723 u70 70) u94 94),(R Z4692 u107 107),(R (R Z723 u70 70) u94 94),(R (R Z723 u70 70) u94 94)⟩,⟨Z1765,(R (R Z5266 u84 84) u96 96),Z1765,Z1765⟩,⟨(R Z2645 u116 116),(R (R Z6466 u40 40) u104 104),(R Z2645 u116 116),(R Z2645 u116 116)⟩,⟨Z3633,(R Z7192 u98 98),Z3633,Z3633⟩⟩,⟨⟨Z978,(R (R Z4910 u76 76) u96 96),Z978,Z978⟩,⟨(R (R (R Z1976 u70 70) u98 98) u104 104),(R Z5553 u107 107),(R (R (R Z1976 u70 70) u98 98) u104 104),(R (R (R Z1976 u70 70) u98 98) u104 104)⟩,⟨Z2855,Z6764,Z2855,Z2855⟩,⟨Z3860,(R (R Z7379 u40 40) u104 104),Z3860,Z3860⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z3984 u84 84),(R (R Z7454 u40 40) u104 104),(R u65 Z20 65)⟩,⟨(R u22 Z1083 22),(R (R Z4936 u76 76) u84 84),(R u22 Z1083 22),(R u22 Z1083 22)⟩,⟨(R Z2134 u106 106),(R Z5605 u96 96),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u113 Z2958 113),(R (R (R Z6841 u40 40) u98 98) u104 104),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u65 Z237 65),(R Z4244 u84 84),(R (R (R Z7779 u40 40) u104 104) u116 116),(R u65 Z237 65)⟩,⟨Z1328,(R Z5060 u84 84),Z1328,Z1328⟩,⟨Z2341,(R (R Z5768 u106 106) u107 107),Z2341,Z2341⟩,⟨(R u30 Z3196 30),(R (R Z6945 u70 70) u122 122),(R u30 Z3196 30),(R u30 Z3196 30)⟩⟩,⟨⟨(R (R Z509 u76 76) u106 106),(R Z4550 u96 96),(R (R Z509 u76 76) u106 106),(R (R Z509 u76 76) u106 106)⟩,⟨Z1499,(R Z5208 u84 84),Z1499,Z1499⟩,⟨(R u49 Z2509 49),(R (R Z6062 u70 70) u98 98),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3397,Z7114,Z3397,Z3397⟩⟩,⟨⟨(R u15 Z759 15),(R Z4749 u76 76),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1832,(R (R Z5293 u84 84) u106 106),Z1832,Z1832⟩,⟨(R u113 Z2738 113),(R Z6628 u122 122),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3704,(R (R (R Z7250 u40 40) u98 98) u104 104),Z3704,Z3704⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4064 u76 76),(R (R Z7612 u40 40) u104 104),(R u1 Z37 1)⟩,⟨(R u88 Z1165 88),(R Z4990 u76 76),(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨Z2151,Z5668,Z2151,Z2151⟩,⟨Z3018,(R Z6871 u116 116),Z3018,Z3018⟩⟩,⟨⟨(R u79 Z331 79),(R Z4380 u96 96),(R (R (R Z7824 u40 40) u104 104) u116 116),(R u79 Z331 79)⟩,⟨Z1381,Z5111,Z1381,Z1381⟩,⟨Z2358,(R Z5798 u106 106),Z2358,Z2358⟩,⟨(R u63 Z3247 63),(R (R (R (R Z6994 u40 40) u70 70) u98 98) u104 104),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z589,(R Z4600 u107 107),Z589,Z589⟩,⟨(R u30 Z1516 30),(R Z5233 u84 84),(R u30 Z1516 30),(R u30 Z1516 30)⟩,⟨(R u113 Z2535 113),Z6198,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3495,(R (R Z7154 u40 40) u104 104),Z3495,Z3495⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z4816,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1900,Z5429,Z1900,Z1900⟩,⟨Z2787,(R Z6713 u70 70),Z2787,Z2787⟩,⟨Z3761,(R (R (R Z7275 u40 40) u104 104) u116 116),Z3761,Z3761⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4120 u76 76),(R (R (R Z7672 u40 40) u104 104) u122 122),(R u65 Z115 65)⟩,⟨Z1264,(R Z5012 u76 76),Z1264,Z1264⟩,⟨Z2249,(R (R Z5718 u96 96) u106 106),Z2249,Z2249⟩,⟨Z3085,(R Z6895 u70 70),Z3085,Z3085⟩⟩,⟨⟨(R u1 Z411 1),(R Z4472 u96 96),(R (R Z7841 u116 116) u122 122),(R u1 Z411 1)⟩,⟨Z1401,Z5137,Z1401,Z1401⟩,⟨Z2383,(R (R Z5841 u106 106) u107 107),Z2383,Z2383⟩,⟨(R u63 Z3265 63),(R (R (R Z7017 u40 40) u70 70) u104 104),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨Z671,(R (R Z4649 u106 106) u107 107),Z671,Z671⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5254 u84 84),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2551 49),(R Z6310 u98 98),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3579,Z7173,Z3579,Z3579⟩⟩,⟨⟨Z941,(R (R Z4883 u106 106) u107 107),Z941,Z941⟩,⟨Z1942,(R (R Z5535 u96 96) u106 106),Z1942,Z1942⟩,⟨(R u63 Z2820 63),(R Z6747 u122 122),(R u63 Z2820 63),(R u63 Z2820 63)⟩,⟨Z3827,(R (R Z7300 u40 40) u104 104),Z3827,Z3827⟩⟩⟩,⟨⟨⟨Z166,Z4184,(R Z7754 u98 98),Z166⟩,⟨(R u30 Z1295 30),(R Z5034 u76 76),(R u30 Z1295 30),(R u30 Z1295 30)⟩,⟨(R (R (R Z2291 u76 76) u106 106) u107 107),(R Z5747 u96 96),(R (R (R Z2291 u76 76) u106 106) u107 107),(R (R (R Z2291 u76 76) u106 106) u107 107)⟩,⟨Z3124,(R Z6917 u70 70),Z3124,Z3124⟩⟩,⟨⟨Z459,(R Z4518 u96 96),Z459,Z459⟩,⟨(R (R (R Z1441 u76 76) u84 84) u96 96),(R Z5159 u107 107),(R (R (R Z1441 u76 76) u84 84) u96 96),(R (R (R Z1441 u76 76) u84 84) u96 96)⟩,⟨(R u127 (R u79 Z2437 79) 127),Z5970,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R Z3316 u96 96),Z7049,(R Z3316 u96 96),(R Z3316 u96 96)⟩⟩,⟨⟨(R u15 Z731 15),Z4708,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1788,(R (R Z5270 u84 84) u106 106),Z1788,Z1788⟩,⟨Z2666,(R Z6538 u98 98),Z2666,Z2666⟩,⟨Z3641,Z7197,Z3641,Z3641⟩⟩,⟨⟨Z985,(R Z4917 u76 76),Z985,Z985⟩,⟨(R Z2001 u40 40),Z5562,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R (R Z2882 u24 24) u40 40),Z6777,(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩,⟨Z3864,(R Z7387 u122 122),Z3864,Z3864⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4012,(R (R Z7470 u40 40) u104 104),(R u65 Z24 65)⟩,⟨(R u30 (R u22 Z1093 22) 30),(R (R Z4968 u76 76) u96 96),(R u30 (R u22 Z1093 22) 30),(R u30 (R u22 Z1093 22) 30)⟩,⟨Z2139,(R Z5610 u106 106),Z2139,Z2139⟩,⟨Z2976,(R (R Z6845 u98 98) u116 116),Z2976,Z2976⟩⟩,⟨⟨(R u22 Z261 22),Z4320,(R (R Z7797 u40 40) u104 104),(R u22 Z261 22)⟩,⟨(R (R Z1339 u94 94) u122 122),(R Z5064 u84 84),(R (R Z1339 u94 94) u122 122),(R (R Z1339 u94 94) u122 122)⟩,⟨Z2345,(R Z5773 u106 106),Z2345,Z2345⟩,⟨(R Z3224 u122 122),(R (R (R Z6964 u40 40) u70 70) u104 104),(R Z3224 u122 122),(R Z3224 u122 122)⟩⟩,⟨⟨(R u15 Z519 15),(R Z4564 u106 106),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R u30 Z1504 30),(R Z5213 u84 84),(R u30 Z1504 30),(R u30 Z1504 30)⟩,⟨(R u49 Z2518 49),(R Z6094 u70 70),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3420,(R Z7131 u98 98),Z3420,Z3420⟩⟩,⟨⟨(R u15 Z763 15),Z4758,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R Z1843 u40 40),(R (R Z5297 u84 84) u106 106),(R Z1843 u40 40),(R Z1843 u40 40)⟩,⟨(R u113 Z2745 113),(R (R (R Z6642 u40 40) u104 104) u116 116),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3721,(R (R Z7254 u98 98) u116 116),Z3721,Z3721⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4080 u76 76) u96 96),(R (R (R Z7617 u40 40) u104 104) u122 122),(R u1 Z41 1)⟩,⟨(R (R u88 (R (R Z1230 u84 84) u86 86) 88) u96 96),(R Z5000 u76 76),(R (R u88 (R (R Z1230 u84 84) u86 86) 88) u96 96),(R (R u88 (R (R Z1230 u84 84) u86 86) 88) u96 96)⟩,⟨Z2155,Z5679,Z2155,Z2155⟩,⟨(R u63 Z3025 63),(R Z6880 u122 122),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u79 Z341 79),Z4408,(R (R Z7828 u40 40) u104 104),(R u79 Z341 79)⟩,⟨Z1388,Z5115,Z1388,Z1388⟩,⟨Z2362,(R Z5803 u107 107),Z2362,Z2362⟩,⟨(R u127 Z3251 127),(R (R (R Z6998 u70 70) u98 98) u116 116),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u15 Z622 15),Z4610,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u30 (R u22 Z1520 22) 30),(R Z5237 u84 84),(R u30 (R u22 Z1520 22) 30),(R u30 (R u22 Z1520 22) 30)⟩,⟨(R u113 Z2539 113),Z6212,(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨Z3506,Z7158,Z3506,Z3506⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z4824,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1918,(R Z5510 u96 96),Z1918,Z1918⟩,⟨Z2796,(R Z6719 u70 70),Z2796,Z2796⟩,⟨Z3765,Z7279,Z3765,Z3765⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4146 u96 96),(R (R Z7686 u116 116) u122 122),(R u65 Z126 65)⟩,⟨Z1273,(R Z5017 u76 76),Z1273,Z1273⟩,⟨Z2254,(R (R Z5725 u96 96) u106 106),Z2254,Z2254⟩,⟨Z3092,(R Z6899 u70 70),Z3092,Z3092⟩⟩,⟨⟨(R u1 Z424 1),Z4482,(R Z7848 u122 122),(R u1 Z424 1)⟩,⟨Z1405,(R (R Z5141 u96 96) u106 106),Z1405,Z1405⟩,⟨Z2390,(R Z5847 u106 106),Z2390,Z2390⟩,⟨(R u63 Z3269 63),(R (R (R (R Z7021 u40 40) u70 70) u104 104) u122 122),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u30 Z690 30),(R Z4660 u106 106),(R u30 Z690 30),(R u30 Z690 30)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5258 u84 84) u96 96),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2597 49),(R Z6348 u122 122),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3613,Z7179,Z3613,Z3613⟩⟩,⟨⟨(R Z964 u84 84),(R Z4890 u107 107),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R Z1946 u40 40),(R Z5539 u96 96),(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨(R u127 Z2837 127),(R Z6754 u98 98),(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3831,Z7338,Z3831,Z3831⟩⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R Z4204 u84 84),(R (R Z7758 u98 98) u122 122),(R (R Z188 u76 76) u84 84)⟩,⟨(R u30 Z1299 30),(R (R Z5040 u76 76) u106 106),(R u30 Z1299 30),(R u30 Z1299 30)⟩,⟨Z2295,(R Z5751 u96 96),Z2295,Z2295⟩,⟨(R u127 Z3151 127),(R (R (R Z6925 u40 40) u70 70) u104 104),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z475,(R (R Z4525 u96 96) u106 106),Z475,Z475⟩,⟨Z1447,Z5163,Z1447,Z1447⟩,⟨(R Z2475 u40 40),Z5994,(R Z2475 u40 40),(R Z2475 u40 40)⟩,⟨Z3323,Z7059,Z3323,Z3323⟩⟩,⟨⟨(R u79 Z743 79),Z4720,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1810,(R Z5275 u84 84),Z1810,Z1810⟩,⟨Z2670,(R Z6552 u98 98),Z2670,Z2670⟩,⟨Z3656,(R (R Z7220 u40 40) u104 104),Z3656,Z3656⟩⟩,⟨⟨Z1023,(R (R Z4924 u76 76) u84 84),Z1023,Z1023⟩,⟨(R Z2025 u104 104),(R Z5568 u106 106),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u88 Z2889 88),(R Z6790 u116 116),(R u88 Z2889 88),(R u88 Z2889 88)⟩,⟨Z3874,(R Z7395 u116 116),Z3874,Z3874⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4026 u107 107),Z7479,(R u65 Z28 65)⟩,⟨Z1129,(R Z4975 u76 76),Z1129,Z1129⟩,⟨Z2143,(R Z5653 u96 96),Z2143,Z2143⟩,⟨Z2981,(R (R Z6863 u40 40) u104 104),Z2981,Z2981⟩⟩,⟨⟨(R u22 Z267 22),Z4332,(R (R Z7801 u40 40) u104 104),(R u22 Z267 22)⟩,⟨Z1364,(R Z5070 u84 84),Z1364,Z1364⟩,⟨Z2350,Z5783,Z2350,Z2350⟩,⟨(R (R Z3228 u94 94) u122 122),(R Z6976 u70 70),(R (R Z3228 u94 94) u122 122),(R (R Z3228 u94 94) u122 122)⟩⟩,⟨⟨(R u79 Z555 79),Z4580,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u30 (R u22 Z1508 22) 30),(R Z5225 u84 84),(R u30 (R u22 Z1508 22) 30),(R u30 (R u22 Z1508 22) 30)⟩,⟨(R u113 Z2527 113),(R (R Z6144 u40 40) u104 104),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3437,(R Z7135 u98 98),Z3437,Z3437⟩⟩,⟨⟨(R u15 Z767 15),(R Z4770 u84 84),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R (R (R Z1867 u98 98) u104 104) u116 116),(R Z5303 u84 84),(R (R (R Z1867 u98 98) u104 104) u116 116),(R (R (R Z1867 u98 98) u104 104) u116 116)⟩,⟨(R u22 Z2766 22),(R (R (R Z6652 u40 40) u104 104) u122 122),(R u22 Z2766 22),(R u22 Z2766 22)⟩,⟨Z3735,(R Z7262 u116 116),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4092 u76 76),(R Z7650 u98 98),(R u1 Z45 1)⟩,⟨(R (R u88 (R (R Z1234 u84 84) u86 86) 88) u96 96),(R (R Z5004 u76 76) u96 96),(R (R u88 (R (R Z1234 u84 84) u86 86) 88) u96 96),(R (R u88 (R (R Z1234 u84 84) u86 86) 88) u96 96)⟩,⟨Z2214,Z5704,Z2214,Z2214⟩,⟨(R u127 Z3049 127),(R Z6885 u70 70),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z353,Z4432,(R (R (R Z7832 u40 40) u104 104) u122 122),Z353⟩,⟨Z1393,(R Z5127 u96 96),Z1393,Z1393⟩,⟨Z2366,Z5812,Z2366,Z2366⟩,⟨(R u127 Z3255 127),(R (R (R Z7002 u40 40) u70 70) u104 104),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u79 Z647 79),Z4620,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5243 u84 84),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2543 49),Z6226,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3542,(R Z7162 u122 122),Z3542,Z3542⟩⟩,⟨⟨(R (R Z911 u84 84) u86 86),(R Z4857 u96 96),(R (R Z911 u84 84) u86 86),(R (R Z911 u84 84) u86 86)⟩,⟨Z1923,(R Z5525 u106 106),Z1923,Z1923⟩,⟨(R Z2803 u86 86),(R Z6727 u70 70),(R Z2803 u86 86),(R Z2803 u86 86)⟩,⟨Z3774,Z7285,Z3774,Z3774⟩⟩⟩,⟨⟨⟨Z141,Z4154,(R (R Z7740 u98 98) u122 122),Z141⟩,⟨Z1285,(R (R Z5022 u76 76) u106 106),Z1285,Z1285⟩,⟨Z2258,(R (R Z5733 u96 96) u106 106),Z2258,Z2258⟩,⟨Z3097,(R (R Z6907 u70 70) u98 98),Z3097,Z3097⟩⟩,⟨⟨(R u65 Z440 65),Z4496,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1409,(R Z5147 u96 96),Z1409,Z1409⟩,⟨(R Z2397 u106 106),(R Z5851 u106 106),(R Z2397 u106 106),(R Z2397 u106 106)⟩,⟨(R u63 Z3273 63),(R Z7027 u70 70),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨Z710,(R Z4676 u107 107),Z710,Z710⟩,⟨Z1733,(R (R (R Z5262 u84 84) u96 96) u107 107),Z1733,Z1733⟩,⟨(R u113 Z2633 113),Z6428,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3618,Z7184,Z3618,Z3618⟩⟩,⟨⟨Z969,Z4899,Z969,Z969⟩,⟨(R (R Z1971 u98 98) u104 104),Z5547,(R (R Z1971 u98 98) u104 104),(R (R Z1971 u98 98) u104 104)⟩,⟨(R u127 Z2847 127),Z6760,(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3848,(R (R Z7361 u98 98) u122 122),Z3848,Z3848⟩⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u84 84),(R (R Z4212 u84 84) u96 96),(R (R Z7762 u98 98) u122 122),(R (R Z192 u76 76) u84 84)⟩,⟨Z1304,(R (R Z5045 u76 76) u107 107),Z1304,Z1304⟩,⟨Z2319,(R Z5755 u107 107),Z2319,Z2319⟩,⟨(R u127 Z3162 127),(R (R Z6931 u70 70) u122 122),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z483,(R (R Z4532 u96 96) u107 107),Z483,Z483⟩,⟨Z1490,(R Z5174 u106 106),Z1490,Z1490⟩,⟨(R Z2479 u40 40),Z6014,(R Z2479 u40 40),(R Z2479 u40 40)⟩,⟨Z3351,(R Z7072 u98 98),Z3351,Z3351⟩⟩,⟨⟨(R u79 Z747 79),(R Z4733 u76 76),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R Z1815 u107 107),(R Z5280 u84 84),(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨(R u49 Z2706 49),(R (R Z6568 u98 98) u122 122),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3672,(R Z7228 u98 98),Z3672,Z3672⟩⟩,⟨⟨Z1065,(R (R Z4928 u76 76) u84 84),Z1065,Z1065⟩,⟨Z2084,Z5581,Z2084,Z2084⟩,⟨(R u49 Z2917 49),(R Z6819 u98 98),(R u49 Z2917 49),(R u49 Z2917 49)⟩,⟨Z3880,(R (R Z7427 u40 40) u104 104),Z3880,Z3880⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z3946 u106 106),(R Z7433 u122 122),(R u1 Z9 1)⟩,⟨Z1075,(R (R Z4933 u76 76) u84 84),Z1075,Z1075⟩,⟨(R (R Z2130 u106 106) u107 107),(R Z5598 u96 96),(R (R Z2130 u106 106) u107 107),(R (R Z2130 u106 106) u107 107)⟩,⟨(R u113 Z2953 113),Z6827,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u1 Z213 1),(R (R Z4232 u84 84) u107 107),(R (R (R Z7767 u98 98) u116 116) u122 122),(R u1 Z213 1)⟩,⟨Z1316,(R Z5055 u76 76),Z1316,Z1316⟩,⟨Z2331,Z5760,Z2331,Z2331⟩,⟨Z3175,(R Z6940 u70 70),Z3175,Z3175⟩⟩,⟨⟨(R Z506 u76 76),(R Z4542 u96 96),(R Z506 u76 76),(R Z506 u76 76)⟩,⟨(R Z1495 u94 94),Z5189,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨Z2503,(R Z6034 u70 70),Z2503,Z2503⟩,⟨Z3380,(R Z7108 u98 98),Z3380,Z3380⟩⟩,⟨⟨(R u79 Z754 79),(R (R Z4744 u76 76) u106 106),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1822,(R (R Z5285 u84 84) u106 106),Z1822,Z1822⟩,⟨(R u113 Z2731 113),(R (R Z6604 u40 40) u104 104),(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3686,(R Z7237 u122 122),Z3686,Z3686⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4046,(R Z7577 u122 122),(R u65 Z34 65)⟩,⟨(R u88 Z1159 88),(R (R Z4984 u76 76) u106 106),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨Z2148,(R Z5660 u96 96),Z2148,Z2148⟩,⟨Z2989,(R (R (R Z6868 u40 40) u104 104) u122 122),Z2989,Z2989⟩⟩,⟨⟨(R u15 Z315 15),Z4366,(R (R (R Z7820 u40 40) u104 104) u116 116),(R u15 Z315 15)⟩,⟨Z1375,Z5105,Z1375,Z1375⟩,⟨Z2355,Z5788,Z2355,Z2355⟩,⟨(R u63 Z3237 63),(R (R Z6981 u70 70) u122 122),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z585,(R Z4594 u106 106),Z585,Z585⟩,⟨(R u30 Z1513 30),(R Z5230 u84 84),(R u30 Z1513 30),(R u30 Z1513 30)⟩,⟨(R u113 Z2532 113),Z6186,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3488,Z7150,Z3488,Z3488⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R (R Z4777 u84 84) u106 106),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1885,(R Z5310 u84 84),Z1885,Z1885⟩,⟨Z2774,(R Z6688 u122 122),Z2774,Z2774⟩,⟨Z3758,(R (R Z7272 u40 40) u104 104),Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4108 u76 76),(R (R Z7669 u40 40) u104 104),(R u1 Z91 1)⟩,⟨Z1259,(R (R Z5009 u76 76) u96 96),Z1259,Z1259⟩,⟨Z2246,(R Z5714 u96 96),Z2246,Z2246⟩,⟨Z3071,(R Z6892 u70 70),Z3071,Z3071⟩⟩,⟨⟨(R u88 Z385 88),Z4460,Z7838,(R u88 Z385 88)⟩,⟨Z1398,Z5134,Z1398,Z1398⟩,⟨Z2377,(R Z5819 u106 106),Z2377,Z2377⟩,⟨(R u127 Z3260 127),(R Z7010 u70 70),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u79 Z659 79),Z4644,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5248 u84 84),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2548 49),(R (R Z6268 u40 40) u104 104),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3572,(R Z7167 u116 116),Z3572,Z3572⟩⟩,⟨⟨Z917,(R Z4870 u107 107),Z917,Z917⟩,⟨Z1933,(R Z5532 u96 96),Z1933,Z1933⟩,⟨(R u63 Z2811 63),(R (R Z6741 u40 40) u104 104),(R u63 Z2811 63),(R u63 Z2811 63)⟩,⟨Z3813,(R (R Z7291 u116 116) u122 122),Z3813,Z3813⟩⟩⟩,⟨⟨⟨Z161,Z4172,(R (R (R (R Z7751 u40 40) u98 98) u104 104) u116 116),Z161⟩,⟨Z1292,(R Z5027 u76 76),Z1292,Z1292⟩,⟨Z2285,(R (R Z5739 u96 96) u107 107),Z2285,Z2285⟩,⟨(R Z3120 u122 122),(R (R Z6914 u70 70) u116 116),(R Z3120 u122 122),(R Z3120 u122 122)⟩⟩,⟨⟨(R u65 Z450 65),Z4512,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1414,Z5156,Z1414,Z1414⟩,⟨(R u63 (R u15 Z2417 15) 63),Z5872,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3295 127),(R Z7043 u98 98),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u15 Z726 15),Z4696,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1770,(R (R Z5267 u84 84) u96 96),Z1770,Z1770⟩,⟨Z2652,(R Z6482 u116 116),Z2652,Z2652⟩,⟨Z3635,Z7194,Z3635,Z3635⟩⟩,⟨⟨Z979,(R Z4911 u76 76),Z979,Z979⟩,⟨Z1977,Z5555,Z1977,Z1977⟩,⟨Z2859,(R (R Z6772 u40 40) u104 104),Z2859,Z2859⟩,⟨Z3861,(R (R (R Z7380 u40 40) u104 104) u116 116),Z3861,Z3861⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4002,(R Z7458 u116 116),(R u65 Z21 65)⟩,⟨(R u30 (R u22 Z1084 22) 30),(R Z4953 u76 76),(R u30 (R u22 Z1084 22) 30),(R u30 (R u22 Z1084 22) 30)⟩,⟨(R Z2135 u107 107),(R Z5606 u96 96),(R Z2135 u107 107),(R Z2135 u107 107)⟩,⟨(R Z2961 u122 122),(R Z6842 u98 98),(R Z2961 u122 122),(R Z2961 u122 122)⟩⟩,⟨⟨(R u65 Z238 65),(R Z4248 u84 84),(R (R Z7780 u40 40) u104 104),(R u65 Z238 65)⟩,⟨(R Z1335 u94 94),(R Z5061 u84 84),(R Z1335 u94 94),(R Z1335 u94 94)⟩,⟨Z2342,(R Z5770 u106 106),Z2342,Z2342⟩,⟨Z3198,(R Z6959 u70 70),Z3198,Z3198⟩⟩,⟨⟨(R (R Z511 u76 76) u106 106),(R Z4552 u96 96),(R (R Z511 u76 76) u106 106),(R (R Z511 u76 76) u106 106)⟩,⟨(R u30 Z1501 30),(R Z5210 u84 84),(R u30 Z1501 30),(R u30 Z1501 30)⟩,⟨(R u49 Z2511 49),(R (R (R Z6074 u40 40) u70 70) u104 104),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3399,(R Z7117 u122 122),Z3399,Z3399⟩⟩,⟨⟨(R u15 Z760 15),(R Z4751 u84 84),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1833,(R (R Z5294 u84 84) u106 106),Z1833,Z1833⟩,⟨(R u113 Z2739 113),(R (R Z6632 u40 40) u104 104),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3716,(R Z7251 u98 98),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4068 u76 76),(R (R Z7614 u40 40) u104 104),(R u1 Z38 1)⟩,⟨Z1181,(R (R Z4991 u76 76) u96 96),Z1181,Z1181⟩,⟨Z2152,Z5671,Z2152,Z2152⟩,⟨(R u63 Z3019 63),(R Z6873 u122 122),(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u79 Z334 79),Z4384,(R (R Z7825 u40 40) u104 104),(R u79 Z334 79)⟩,⟨Z1382,Z5112,Z1382,Z1382⟩,⟨Z2359,(R Z5799 u106 106),Z2359,Z2359⟩,⟨(R u127 Z3248 127),(R (R Z6995 u70 70) u98 98),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z590,Z4602,Z590,Z590⟩,⟨(R u30 (R u22 Z1517 22) 30),(R Z5234 u84 84),(R u30 (R u22 Z1517 22) 30),(R u30 (R u22 Z1517 22) 30)⟩,⟨(R u113 Z2536 113),Z6202,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3496,(R (R (R Z7155 u40 40) u104 104) u116 116),Z3496,Z3496⟩⟩,⟨⟨(R u113 (R u65 Z847 65) 113),Z4817,(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨Z1901,(R Z5432 u96 96),Z1901,Z1901⟩,⟨Z2790,(R Z6714 u70 70),Z2790,Z2790⟩,⟨Z3762,(R (R Z7276 u40 40) u104 104),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4121 u84 84),(R Z7677 u122 122),(R u65 Z116 65)⟩,⟨Z1265,(R (R Z5014 u76 76) u106 106),Z1265,Z1265⟩,⟨Z2250,(R Z5722 u96 96),Z2250,Z2250⟩,⟨Z3086,(R Z6896 u70 70),Z3086,Z3086⟩⟩,⟨⟨(R u1 Z414 1),Z4476,(R Z7845 u122 122),(R u1 Z414 1)⟩,⟨Z1402,(R Z5138 u96 96),Z1402,Z1402⟩,⟨Z2384,(R (R Z5842 u106 106) u107 107),Z2384,Z2384⟩,⟨(R u63 Z3266 63),(R (R (R Z7018 u40 40) u70 70) u104 104),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u30 Z677 30),(R (R Z4651 u106 106) u107 107),(R u30 Z677 30),(R u30 Z677 30)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5255 u84 84),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2574 113),Z6314,(R u113 Z2574 113),(R u113 Z2574 113)⟩,⟨Z3585,Z7175,Z3585,Z3585⟩⟩,⟨⟨Z960,(R Z4884 u106 106),Z960,Z960⟩,⟨Z1943,(R (R Z5536 u96 96) u107 107),Z1943,Z1943⟩,⟨(R u63 Z2823 63),Z6749,(R u63 Z2823 63),(R u63 Z2823 63)⟩,⟨Z3828,(R Z7304 u116 116),Z3828,Z3828⟩⟩⟩,⟨⟨⟨Z167,Z4188,(R Z7755 u98 98),Z167⟩,⟨Z1296,(R (R (R Z5036 u76 76) u106 106) u107 107),Z1296,Z1296⟩,⟨(R (R (R Z2292 u76 76) u106 106) u107 107),(R Z5748 u96 96),(R (R (R Z2292 u76 76) u106 106) u107 107),(R (R (R Z2292 u76 76) u106 106) u107 107)⟩,⟨(R u63 Z3127 63),(R Z6920 u70 70),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z470,(R Z4520 u96 96),Z470,Z470⟩,⟨(R (R Z1444 u76 76) u84 84),Z5160,(R (R Z1444 u76 76) u84 84),(R (R Z1444 u76 76) u84 84)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z5978,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3317,(R Z7050 u116 116),Z3317,Z3317⟩⟩,⟨⟨(R u15 Z735 15),Z4712,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1789,(R Z5272 u84 84),Z1789,Z1789⟩,⟨Z2667,(R (R (R Z6542 u40 40) u98 98) u104 104),Z2667,Z2667⟩,⟨Z3642,(R Z7199 u116 116),Z3642,Z3642⟩⟩,⟨⟨Z986,(R Z4919 u76 76),Z986,Z986⟩,⟨(R Z2002 u40 40),Z5564,(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R (R Z2883 u24 24) u40 40),Z6781,(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩,⟨Z3866,(R Z7389 u116 116),Z3866,Z3866⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4014,(R (R (R Z7471 u40 40) u104 104) u116 116),(R u65 Z25 65)⟩,⟨(R u30 (R u22 Z1094 22) 30),(R Z4969 u76 76),(R u30 (R u22 Z1094 22) 30),(R u30 (R u22 Z1094 22) 30)⟩,⟨Z2140,(R Z5611 u107 107),Z2140,Z2140⟩,⟨Z2977,(R (R Z6847 u98 98) u122 122),Z2977,Z2977⟩⟩,⟨⟨Z262,Z4322,(R (R Z7798 u40 40) u104 104),Z262⟩,⟨(R (R Z1340 u94 94) u122 122),(R (R Z5066 u84 84) u106 106),(R (R Z1340 u94 94) u122 122),(R (R Z1340 u94 94) u122 122)⟩,⟨Z2347,(R Z5775 u107 107),Z2347,Z2347⟩,⟨(R (R Z3225 u94 94) u122 122),(R (R Z6972 u70 70) u98 98),(R (R Z3225 u94 94) u122 122),(R (R Z3225 u94 94) u122 122)⟩⟩,⟨⟨(R u15 Z525 15),(R Z4568 u107 107),(R u15 Z525 15),(R u15 Z525 15)⟩,⟨(R u30 (R u22 Z1505 22) 30),(R Z5222 u84 84),(R u30 (R u22 Z1505 22) 30),(R u30 (R u22 Z1505 22) 30)⟩,⟨(R u49 Z2524 49),(R (R Z6100 u70 70) u122 122),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3432,(R Z7132 u98 98),Z3432,Z3432⟩⟩,⟨⟨(R u15 Z764 15),Z4759,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z1853,(R (R Z5299 u84 84) u107 107),Z1853,Z1853⟩,⟨Z2750,(R (R (R Z6643 u40 40) u104 104) u116 116),Z2750,Z2750⟩,⟨Z3722,(R Z7255 u98 98),Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4084 u76 76),(R (R Z7631 u116 116) u122 122),(R u1 Z42 1)⟩,⟨(R u88 (R (R Z1231 u84 84) u86 86) 88),(R Z5001 u76 76),(R u88 (R (R Z1231 u84 84) u86 86) 88),(R u88 (R (R Z1231 u84 84) u86 86) 88)⟩,⟨Z2156,(R Z5689 u106 106),Z2156,Z2156⟩,⟨(R u63 Z3030 63),(R Z6881 u116 116),(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩,⟨⟨(R u79 Z343 79),Z4420,(R (R (R Z7829 u40 40) u104 104) u122 122),(R u79 Z343 79)⟩,⟨Z1389,(R Z5116 u96 96),Z1389,Z1389⟩,⟨Z2363,(R Z5805 u107 107),Z2363,Z2363⟩,⟨(R u127 Z3252 127),(R (R Z6999 u70 70) u98 98),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u15 Z634 15),Z4614,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u30 Z1523 30),(R Z5238 u84 84),(R u30 Z1523 30),(R u30 Z1523 30)⟩,⟨(R u113 Z2540 113),Z6216,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3510,Z7159,Z3510,Z3510⟩⟩,⟨⟨Z864,Z4839,Z864,Z864⟩,⟨Z1919,Z5519,Z1919,Z1919⟩,⟨Z2800,(R (R Z6721 u70 70) u98 98),Z2800,Z2800⟩,⟨Z3767,(R Z7282 u122 122),Z3767,Z3767⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4148 u96 96),(R Z7687 u122 122),(R u65 Z127 65)⟩,⟨Z1274,(R Z5018 u76 76),Z1274,Z1274⟩,⟨Z2255,(R Z5730 u96 96),Z2255,Z2255⟩,⟨Z3094,(R (R Z6900 u70 70) u122 122),Z3094,Z3094⟩⟩,⟨⟨(R u1 Z426 1),Z4484,(R (R Z7850 u116 116) u122 122),(R u1 Z426 1)⟩,⟨Z1406,(R Z5144 u96 96),Z1406,Z1406⟩,⟨Z2394,(R Z5848 u106 106),Z2394,Z2394⟩,⟨(R u63 Z3270 63),(R Z7023 u70 70),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u30 Z691 30),(R Z4664 u106 106),(R u30 Z691 30),(R u30 Z691 30)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5259 u84 84) u96 96),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2598 49),(R Z6410 u98 98),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3614,(R (R Z7181 u40 40) u104 104),Z3614,Z3614⟩⟩,⟨⟨(R Z965 u84 84),(R Z4892 u107 107),(R Z965 u84 84),(R Z965 u84 84)⟩,⟨(R Z1948 u40 40),(R Z5540 u96 96),(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R u127 Z2840 127),Z6755,(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3832,Z7341,Z3832,Z3832⟩⟩⟩,⟨⟨⟨(R Z189 u76 76),(R Z4206 u84 84),(R Z7759 u98 98),(R Z189 u76 76)⟩,⟨(R u30 Z1301 30),(R (R Z5041 u76 76) u106 106),(R u30 Z1301 30),(R u30 Z1301 30)⟩,⟨Z2300,(R Z5752 u96 96),Z2300,Z2300⟩,⟨(R u127 Z3152 127),(R Z6926 u70 70),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z478,(R (R Z4526 u96 96) u106 106),Z478,Z478⟩,⟨(R u30 Z1452 30),Z5164,(R u30 Z1452 30),(R u30 Z1452 30)⟩,⟨(R Z2476 u40 40),Z5998,(R Z2476 u40 40),(R Z2476 u40 40)⟩,⟨Z3324,(R (R Z7061 u40 40) u104 104),Z3324,Z3324⟩⟩,⟨⟨(R u79 Z744 79),Z4724,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R Z1812 u107 107),(R Z5276 u84 84),(R Z1812 u107 107),(R Z1812 u107 107)⟩,⟨Z2671,(R (R Z6558 u98 98) u116 116),Z2671,Z2671⟩,⟨Z3658,Z7222,Z3658,Z3658⟩⟩,⟨⟨(R u22 Z1025 22),(R (R Z4925 u76 76) u84 84),(R u22 Z1025 22),(R u22 Z1025 22)⟩,⟨(R Z2027 u104 104),(R Z5571 u106 106),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u88 Z2900 88),Z6791,(R u88 Z2900 88),(R u88 Z2900 88)⟩,⟨Z3875,(R Z7420 u116 116),Z3875,Z3875⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4030,Z7481,(R u65 Z29 65)⟩,⟨(R Z1153 u24 24),(R Z4977 u76 76),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2144,(R Z5654 u96 96),Z2144,Z2144⟩,⟨Z2984,(R (R Z6864 u40 40) u104 104),Z2984,Z2984⟩⟩,⟨⟨Z269,(R Z4344 u106 106),(R (R (R Z7802 u40 40) u104 104) u122 122),Z269⟩,⟨Z1366,(R Z5071 u84 84),Z1366,Z1366⟩,⟨Z2351,Z5784,Z2351,Z2351⟩,⟨(R (R Z3229 u94 94) u122 122),(R Z6977 u70 70),(R (R Z3229 u94 94) u122 122),(R (R Z3229 u94 94) u122 122)⟩⟩,⟨⟨(R (R Z562 u76 76) u107 107),Z4584,(R (R Z562 u76 76) u107 107),(R (R Z562 u76 76) u107 107)⟩,⟨(R u30 (R u22 Z1509 22) 30),(R Z5226 u84 84),(R u30 (R u22 Z1509 22) 30),(R u30 (R u22 Z1509 22) 30)⟩,⟨(R u113 Z2528 113),(R Z6168 u122 122),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3452,(R (R Z7136 u98 98) u122 122),Z3452,Z3452⟩⟩,⟨⟨(R u15 Z768 15),(R Z4771 u84 84),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R (R (R Z1870 u98 98) u104 104) u116 116),(R Z5305 u84 84),(R (R (R Z1870 u98 98) u104 104) u116 116),(R (R (R Z1870 u98 98) u104 104) u116 116)⟩,⟨Z2767,Z6656,Z2767,Z2767⟩,⟨Z3738,Z7263,Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4096 u76 76) u106 106),(R (R Z7651 u98 98) u122 122),(R u65 Z63 65)⟩,⟨Z1235,(R (R (R Z5005 u76 76) u96 96) u106 106),Z1235,Z1235⟩,⟨Z2242,Z5706,Z2242,Z2242⟩,⟨(R u127 Z3051 127),(R Z6886 u70 70),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z4434,Z7833,(R (R Z376 u24 24) u40 40)⟩,⟨Z1394,Z5128,Z1394,Z1394⟩,⟨Z2367,Z5813,Z2367,Z2367⟩,⟨(R u127 Z3256 127),(R (R Z7006 u70 70) u116 116),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u79 Z648 79),(R Z4624 u106 106),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5244 u84 84),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2544 49),Z6228,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3553,Z7163,Z3553,Z3553⟩⟩,⟨⟨(R (R Z912 u84 84) u86 86),Z4859,(R (R Z912 u84 84) u86 86),(R (R Z912 u84 84) u86 86)⟩,⟨Z1924,Z5528,Z1924,Z1924⟩,⟨(R Z2804 u86 86),(R (R Z6728 u70 70) u116 116),(R Z2804 u86 86),(R Z2804 u86 86)⟩,⟨Z3793,(R Z7286 u122 122),Z3793,Z3793⟩⟩⟩,⟨⟨⟨Z149,Z4156,(R (R (R Z7741 u40 40) u98 98) u104 104),Z149⟩,⟨Z1286,(R (R Z5023 u76 76) u107 107),Z1286,Z1286⟩,⟨Z2259,(R (R Z5734 u96 96) u106 106),Z2259,Z2259⟩,⟨Z3107,(R Z6909 u70 70),Z3107,Z3107⟩⟩,⟨⟨(R u65 Z441 65),Z4498,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1410,Z5148,Z1410,Z1410⟩,⟨Z2398,(R Z5852 u106 106),Z2398,Z2398⟩,⟨(R u63 Z3274 63),(R Z7029 u70 70),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R (R Z718 u70 70) u94 94),(R Z4680 u107 107),(R (R Z718 u70 70) u94 94),(R (R Z718 u70 70) u94 94)⟩,⟨Z1735,(R (R Z5263 u84 84) u96 96),Z1735,Z1735⟩,⟨(R u113 Z2634 113),Z6442,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3619,Z7186,Z3619,Z3619⟩⟩,⟨⟨Z972,Z4900,Z972,Z972⟩,⟨(R (R (R Z1972 u70 70) u98 98) u104 104),Z5548,(R (R (R Z1972 u70 70) u98 98) u104 104),(R (R (R Z1972 u70 70) u98 98) u104 104)⟩,⟨(R u127 Z2849 127),(R Z6761 u116 116),(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3849,(R Z7367 u116 116),Z3849,Z3849⟩⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u84 84),(R Z4216 u84 84),(R (R Z7763 u98 98) u116 116),(R (R Z193 u76 76) u84 84)⟩,⟨(R u30 Z1305 30),(R (R Z5046 u76 76) u107 107),(R u30 Z1305 30),(R u30 Z1305 30)⟩,⟨Z2326,Z5756,Z2326,Z2326⟩,⟨(R u127 Z3163 127),(R Z6934 u70 70),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z484,(R Z4534 u96 96),Z484,Z484⟩,⟨Z1491,(R Z5175 u106 106),Z1491,Z1491⟩,⟨Z2492,Z6022,Z2492,Z2492⟩,⟨Z3352,Z7074,Z3352,Z3352⟩⟩,⟨⟨(R u79 Z748 79),(R (R Z4734 u76 76) u84 84),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R Z1817 u107 107),(R Z5281 u84 84),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R u49 Z2707 49),(R (R Z6574 u40 40) u104 104),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3675,(R (R Z7231 u40 40) u104 104),Z3675,Z3675⟩⟩,⟨⟨(R Z1070 u86 86),(R (R Z4929 u76 76) u84 84),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z2095,Z5582,Z2095,Z2095⟩,⟨(R u49 Z2920 49),Z6820,(R u49 Z2920 49),(R u49 Z2920 49)⟩,⟨Z3881,Z7428,Z3881,Z3881⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30065 ok30065)
