import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1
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
private def s36497 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3424597) (lf 1044925280483409956) (lf 57349)) (node (lf 12953329821) (lf 7895963147455695224848) (lf 12953329821) (lf 12953329821)) (node (lf 1908935) (lf 9298122889031309770816) (lf 1908935) (lf 1908935)) (node (lf 7449944113) (lf 9002758780282980319240) (lf 7449944113) (lf 7449944113))) (node (node (lf 9740061028098481635332) (lf 783715955024183312) (lf 990893079265738800) (lf 9740061028098481635332)) (node (lf 128104447385737) (lf 1116985074618007576) (lf 128104447385737) (lf 128104447385737)) (node (lf 1728595) (lf 860285394758287372) (lf 1728595) (lf 1728595)) (node (lf 66528440393833) (lf 9002749775282748817420) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 82209907429028706310520840) (lf 864783498371137576) (lf 8117450199120411656248) (lf 82209907429028706310520840)) (node (lf 3422855189) (lf 9150404801462079504412) (lf 3422855189) (lf 3422855189)) (node (lf 6241869909) (lf 1098983323848310826) (lf 6241869909) (lf 6241869909)) (node (lf 974959) (lf 738671708118220820) (lf 974959) (lf 974959))) (node (node (lf 10537361547) (lf 1008913531800387648) (lf 1098989367538319434) (lf 10537361547)) (node (lf 11584834533905444192282) (lf 7084369475098456277038) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 7315726437) (lf 120952655151184) (lf 7315726437) (lf 7315726437)) (node (lf 3440927) (lf 8117513229723985657876) (lf 3440927) (lf 3440927)))) (node (node (node (lf 1335435) (lf 3490145) (lf 1044926379994775590) (lf 1335435)) (node (lf 11342749829) (lf 9150404794865009737744) (lf 11342749829) (lf 11342749829)) (node (lf 1053962173196812426) (lf 1008923970718318676) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 7718199347) (lf 9002812823478508863496) (lf 7718199347) (lf 7718199347))) (node (node (lf 10403029131) (lf 1008913528579162128) (lf 945866977925742640) (lf 10403029131)) (node (lf 15772115115) (lf 1135007169977434136) (lf 15772115115) (lf 15772115115)) (node (lf 51132995625029) (lf 1098983321835044876) (lf 51132995625029) (lf 51132995625029)) (node (lf 16712114409) (lf 1098955282677366796) (lf 16712114409) (lf 16712114409))) (node (node (lf 10134659219) (lf 819750800632234030) (lf 990893080339775544) (lf 10134659219)) (node (lf 93696104730989123407757334) (lf 8265105201110486532124) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 139103322218715) (lf 860288695843356722) (lf 139103322218715) (lf 139103322218715)) (node (lf 1056893) (lf 828743699055116308) (lf 1056893) (lf 1056893))) (node (node (lf 10537361557) (lf 123151745450051) (lf 1044956067077619804) (lf 10537361557)) (node (lf 2072769) (lf 9298023799943902789678) (lf 2072769) (lf 2072769)) (node (lf 1099005867796758692) (lf 1099005865245966440) (lf 1099005867796758692) (lf 1099005867796758692)) (node (lf 3309867) (lf 9002758795676143108132) (lf 3309867) (lf 3309867)))) (node (node (node (lf 9463472261) (lf 3482023) (lf 9002893904764476096550) (lf 9463472261)) (node (lf 8486285992611741450374) (lf 8265069165716397735952) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 6241787917) (lf 105013293342740) (lf 6241787917) (lf 6241787917)) (node (lf 68727597867093) (lf 945830694042075144) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 86321394720901) (lf 113260637044760) (lf 134148204101680) (lf 86321394720901)) (node (lf 855780147877691534) (lf 1135020364117164056) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 16577650899) (lf 990873288258060308) (lf 16577650899) (lf 16577650899)) (node (lf 16980599019) (lf 8117450174931155845132) (lf 16980599019) (lf 16980599019))) (node (node (lf 85771907383428) (lf 1116988376039227438) (lf 990899676335702084) (lf 85771907383428)) (node (lf 4362543159) (lf 8264961092519480180776) (lf 4362543159) (lf 4362543159)) (node (lf 1827031) (lf 105015709368376) (lf 1827031) (lf 1827031)) (node (lf 3187075) (lf 8560090972305744085012) (lf 3187075) (lf 3187075))) (node (node (lf 270359) (lf 1135043458626453624) (lf 270359) (lf 270359)) (node (lf 11806492703664705503264) (lf 9150449851752004452406) (lf 11806492703664705503264) (lf 11806492703664705503264)) (node (lf 16712016103) (lf 9002641686692668473352) (lf 16712016103) (lf 16712016103)) (node (lf 3391803) (lf 6789203550022498926628) (lf 3391803) (lf 3391803)))) (node (node (node (lf 9597689991) (lf 3391869) (lf 9002812842170206535722) (lf 9597689991)) (node (lf 57727649128485) (lf 819740897712504856) (lf 57727649128485) (lf 57727649128485)) (node (lf 131405532684431) (lf 909832137216704520) (lf 131405532684431) (lf 131405532684431)) (node (lf 8121147479) (lf 7231790286609372577804) (lf 8121147479) (lf 8121147479))) (node (node (lf 13892706443) (lf 878301993364799516) (lf 945853783786258482) (lf 13892706443)) (node (lf 1466419) (lf 7084306414808068325404) (lf 1466419) (lf 1466419)) (node (lf 121510733439131) (lf 1044940127917113380) (lf 121510733439131) (lf 121510733439131)) (node (lf 14020102025498824900700) (lf 8117513225325939146764) (lf 14020102025498824900700) (lf 14020102025498824900700))) (node (node (lf 14429905047) (lf 1135014320695902262) (lf 108858899562566) (lf 14429905047)) (node (lf 66524816023593) (lf 8265069178910537269288) (lf 66524816023593) (lf 66524816023593)) (node (lf 1892581) (lf 108858027147334) (lf 1892581) (lf 1892581)) (node (lf 3490065) (lf 9002893894868871446548) (lf 3490065) (lf 3490065))) (node (node (lf 1564827) (lf 6715317483540607893520) (lf 1564827) (lf 1564827)) (node (lf 5704818693) (lf 9150566947541339553850) (lf 5704818693) (lf 5704818693)) (node (lf 893035) (lf 6789140484234552836104) (lf 893035) (lf 893035)) (node (lf 3342661) (lf 7453367401470543560740) (lf 3342661) (lf 3342661))))) (node (node (node (node (lf 155655) (lf 3473751) (lf 9002956954059747770404) (lf 155655)) (node (lf 15101075617) (lf 6715398548333900709904) (lf 15101075617) (lf 15101075617)) (node (lf 1613961) (lf 9298167925027583557696) (lf 1613961) (lf 1613961)) (node (lf 8657903697) (lf 882780298319101960) (lf 8657903697) (lf 8657903697))) (node (node (lf 9731907719) (lf 878301992559493136) (lf 909834881834975280) (lf 9731907719)) (node (lf 1044928033423917192) (lf 864786790262095896) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 102158438020456222141603906) (lf 909832137485139980) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 13872528070710259515448) (lf 8560036924712169029644) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 79724190736521) (lf 927848736896958504) (lf 891813886658396216) (lf 79724190736521)) (node (lf 7852204069) (lf 8043645193033766928412) (lf 7852204069) (lf 7852204069)) (node (lf 6241869853) (lf 107758515421232) (lf 6241869853) (lf 6241869853)) (node (lf 2105591) (lf 738671709997269012) (lf 2105591) (lf 2105591))) (node (node (lf 12550627467) (lf 113262784577614) (lf 1098993765584617552) (lf 12550627467)) (node (lf 12550824107) (lf 9150404811357684154414) (lf 12550824107) (lf 12550824107)) (node (lf 7852630117) (lf 7248535632) (lf 7852630117) (lf 7852630117)) (node (lf 3195173) (lf 990873289130475540) (lf 3195173) (lf 3195173)))) (node (node (node (lf 7158066364012550996100) (lf 3195235) (lf 7453286337776762372134) (lf 7158066364012550996100)) (node (lf 88858040197222780681601030) (lf 8264979093723850162192) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 7315529803) (lf 1135026961187029076) (lf 7315529803) (lf 7315529803)) (node (lf 16443662515) (lf 8560117987306438590472) (lf 16443662515) (lf 16443662515))) (node (node (lf 13624270987) (lf 1135014318145765392) (lf 115454224498736) (lf 13624270987)) (node (lf 1400973) (lf 1116994970222805016) (lf 1400973) (lf 1400973)) (node (lf 46734814781461) (lf 105013292957716) (lf 46734814781461) (lf 46734814781461)) (node (lf 141303956185273) (lf 801717706734059532) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 12013723795) (lf 864786796906020910) (lf 7453376426261984362564) (lf 12013723795)) (node (lf 101717107859607) (lf 9298167905236374257692) (lf 101717107859607) (lf 101717107859607)) (node (lf 138553499295962) (lf 909832140035276850) (lf 138553499295962) (lf 138553499295962)) (node (lf 8658034785) (lf 81369229557780) (lf 8658034785) (lf 8658034785))) (node (node (lf 88521223348365) (lf 981902379597906006) (lf 88521223348365) (lf 88521223348365)) (node (lf 532543) (lf 1008901980485746734) (lf 532543) (lf 532543)) (node (lf 6912794663) (lf 5460866824533992112136) (lf 6912794663) (lf 6912794663)) (node (lf 3211569) (lf 9002776810074652622884) (lf 3211569) (lf 3211569)))) (node (node (node (lf 10000375941) (lf 3309941) (lf 9002920926362240368678) (lf 10000375941)) (node (lf 26940786663461) (lf 1008885487811330064) (lf 26940786663461) (lf 26940786663461)) (node (lf 7315431437) (lf 12818677855) (lf 7315431437) (lf 7315431437)) (node (lf 8389566565) (lf 1098953083654373384) (lf 8389566565) (lf 8389566565))) (node (node (lf 702640716170477700) (lf 117660831105048) (lf 8560118010396182773810) (lf 702640716170477700)) (node (lf 8781505959233624260750) (lf 138546787287064) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 9076798001593970114710) (lf 1098983322371915796) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16846315707) (lf 891789697402585100) (lf 16846315707) (lf 16846315707))) (node (node (lf 85771907383428) (lf 878304194132918326) (lf 8117513256112264724548) (lf 85771907383428)) (node (lf 35737953558569) (lf 837761895305265192) (lf 35737953558569) (lf 35737953558569)) (node (lf 12986944728738600452128) (lf 909834889686761540) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3326211) (lf 828743700665794580) (lf 3326211) (lf 3326211))) (node (node (lf 221199) (lf 819734300642705424) (lf 221199) (lf 221199)) (node (lf 1153027620231119008) (lf 963870381587464246) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 136904835899561) (lf 6567707497755597504520) (lf 136904835899561) (lf 136904835899561)) (node (lf 3350935) (lf 801730898994544676) (lf 3350935) (lf 3350935)))) (node (node (node (lf 11208351879) (lf 3539325) (lf 1098971775352045610) (lf 11208351879)) (node (lf 31339370061833) (lf 85767544340504) (lf 31339370061833) (lf 31339370061833)) (node (lf 1071978770998018190) (lf 990896930509520904) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 7986667575) (lf 8117234002149041668108) (lf 7986667575) (lf 7986667575))) (node (node (lf 7600842263877932630150) (lf 107212853379100) (lf 1098976173398556722) (lf 7600842263877932630150)) (node (lf 102816619585683) (lf 9297915703657241051164) (lf 102816619585683) (lf 102816619585683)) (node (lf 138003407855819) (lf 1098968476817285156) (lf 138003407855819) (lf 138003407855819)) (node (lf 141304224719069) (lf 9003001976861882023948) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 10330320810210796666888) (lf 963877535123947578) (lf 1044943972449714246) (lf 10330320810210796666888)) (node (lf 136902151184567) (lf 1116985074618368040) (lf 136902151184567) (lf 136902151184567)) (node (lf 1876131) (lf 1098987173548294214) (lf 1876131) (lf 1876131)) (node (lf 3424537) (lf 9002902902068126203924) (lf 3424537) (lf 3424537))) (node (node (lf 1318945) (lf 702640712344371216) (lf 1318945) (lf 1318945)) (node (lf 56630687948871) (lf 8043708263219759530048) (lf 56630687948871) (lf 56630687948871)) (node (lf 909419) (lf 8560027915313891016712) (lf 909419) (lf 909419)) (node (lf 3293511) (lf 8560172045895129923620) (lf 3293511) (lf 3293511))))) (node (node (node (node (lf 1204357) (lf 3440987) (lf 1044925280752042020) (lf 1204357)) (node (lf 352291) (lf 7895990169053459496976) (lf 352291) (lf 352291)) (node (lf 1663051) (lf 8043744299713359953998) (lf 1663051) (lf 1663051)) (node (lf 13577380159482921549872) (lf 74774038839304) (lf 13577380159482921549872) (lf 13577380159482921549872))) (node (node (lf 11342520453) (lf 864780748316999696) (lf 1044942872669356080) (lf 11342520453)) (node (lf 10994520702000933650442) (lf 1116988373152940056) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 102158438020456222074355730) (lf 990896930777956364) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 136905775554793) (lf 828739301008605196) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 79724123619464) (lf 963877533915988008) (lf 990893079265935416) (lf 79724123619464)) (node (lf 1387172460663029780) (lf 7896134290838605381660) (lf 1387172460663029780) (lf 1387172460663029780)) (node (lf 53332555767837) (lf 115461539381296) (lf 53332555767837) (lf 53332555767837)) (node (lf 2056431) (lf 6789149498030877360148) (lf 2056431) (lf 2056431))) (node (node (lf 15944730714125) (lf 1008919579315667022) (lf 127550597431376) (lf 15944730714125)) (node (lf 9224227823600260169882) (lf 7896044228741662457902) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 7852564517) (lf 115455969452114) (lf 7852564517) (lf 7852564517)) (node (lf 3162407) (lf 1098959680724369428) (lf 3162407) (lf 3162407)))) (node (node (node (lf 2483101701) (lf 3211625) (lf 8560118003799113007142) (lf 2483101701)) (node (lf 96218610196615) (lf 864770298930003984) (lf 96218610196615) (lf 96218610196615)) (node (lf 5033730061) (lf 8265123247394833252438) (lf 5033730061) (lf 5033730061)) (node (lf 16846315699) (lf 882780299124572168) (lf 16846315699) (lf 16846315699))) (node (node (lf 1155085) (lf 107214061027352) (lf 134148203872304) (lf 1155085)) (node (lf 26941189349415) (lf 981890277923356696) (lf 26941189349415) (lf 26941189349415)) (node (lf 64327672045589) (lf 882810540257738772) (lf 64327672045589) (lf 64327672045589)) (node (lf 2056315) (lf 828739302619283468) (lf 2056315) (lf 2056315))) (node (node (lf 14161436819) (lf 107214061338670) (lf 9002902928456405270596) (lf 14161436819)) (node (lf 135801968418983) (lf 7084333443002902364200) (lf 135801968418983) (lf 135801968418983)) (node (lf 138553499295900) (lf 990889780932476978) (lf 138553499295900) (lf 138553499295900)) (node (lf 8657838145) (lf 81371108605972) (lf 8657838145) (lf 8657838145))) (node (node (lf 121506840682637) (lf 1135024766928781398) (lf 121506840682637) (lf 121506840682637)) (node (lf 1581247) (lf 9150593962542034059310) (lf 1581247) (lf 1581247)) (node (lf 16040911047) (lf 6567671468958578475016) (lf 16040911047) (lf 16040911047)) (node (lf 3424565) (lf 891802890870849572) (lf 3424565) (lf 3424565)))) (node (node (node (lf 13221666949) (lf 3424633) (lf 1098969576328790054) (lf 13221666949)) (node (lf 31339370061863) (lf 9298122862643030704144) (lf 31339370061863) (lf 31339370061863)) (node (lf 1695823) (lf 860280996443275272) (lf 1695823) (lf 1695823)) (node (lf 139104933028069) (lf 990866692060708872) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 3154255887) (lf 136350381572120) (lf 882803390747803698) (lf 3154255887)) (node (lf 35737416622097) (lf 1008926169741606936) (lf 35737416622097) (lf 35737416622097)) (node (lf 2040033) (lf 860285396368900132) (lf 2040033) (lf 2040033)) (node (lf 9298289549712696230074) (lf 8560199054298754662412) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 1677910023) (lf 927848737836482614) (lf 8560280149878373056580) (lf 1677910023)) (node (lf 66524279136281) (lf 7600923341861002149928) (lf 66524279136281) (lf 66524279136281)) (node (lf 17248821469) (lf 990899676537126980) (lf 17248821469) (lf 17248821469)) (node (lf 3178761) (lf 828743702544842772) (lf 3178761) (lf 3178761))) (node (node (lf 778263) (lf 79170474541072) (lf 778263) (lf 778263)) (node (lf 614467) (lf 9150593966940080570422) (lf 614467) (lf 614467)) (node (lf 7315742763) (lf 7748299118475156291592) (lf 7315742763) (lf 7315742763)) (node (lf 3473729) (lf 9002812838871671652388) (lf 3473729) (lf 3473729)))) (node (node (node (lf 7305658333200028598407) (lf 3441023) (lf 882803388063301680) (lf 7305658333200028598407)) (node (lf 101716168335525) (lf 1134992876326060056) (lf 101716168335525) (lf 101716168335525)) (node (lf 5436465169) (lf 1098983321566609416) (lf 5436465169) (lf 5436465169)) (node (lf 16712130743) (lf 738667307924226060) (lf 16712130743) (lf 16712130743))) (node (node (lf 26939175854089) (lf 1008913529384468508) (lf 9003001997752602951730) (lf 26939175854089)) (node (lf 837769598262853778) (lf 783712102706954268) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 9224371956933029675162) (lf 105014501179430) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 1153060609606975708) (lf 6125057704176870785044) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 10330428900450345582600) (lf 1116999922454822970) (lf 111057922818122) (lf 10330428900450345582600)) (node (lf 136352328261814) (lf 9298122875837170237480) (lf 136352328261814) (lf 136352328261814)) (node (lf 1892515) (lf 945866978798223434) (lf 1892515) (lf 1892515)) (node (lf 3375389) (lf 8560199058696801173524) (lf 3375389) (lf 3375389))) (node (node (lf 6509830173) (lf 9150287701274697891856) (lf 6509830173) (lf 6509830173)) (node (lf 12027736550504384708614) (lf 963875879145603136) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 7449731119) (lf 6567788562548890320904) (lf 7449731119) (lf 7449731119)) (node (lf 3408207) (lf 9002902910864219226148) (lf 3408207) (lf 3408207))))) (node (node (node (node (lf 1204359) (lf 3375457) (lf 828753594659766310) (lf 1204359)) (node (lf 1400995) (lf 6863008529720864587792) (lf 1400995) (lf 1400995)) (node (lf 120410416439435) (lf 8265123242996786741326) (lf 120410416439435) (lf 120410416439435)) (node (lf 13577380158383141290032) (lf 801715505831755784) (lf 13577380158383141290032) (lf 13577380158383141290032))) (node (node (lf 2885787659) (lf 963859940119330832) (lf 990900775847247920) (lf 2885787659)) (node (lf 12550791339) (lf 927841584031383576) (lf 12550791339) (lf 12550791339)) (node (lf 1089990970954113218) (lf 1044912086343999500) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 136905775456441) (lf 945832893065068556) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 1204243) (lf 1116985074618228776) (lf 8117513249515194957880) (lf 1204243)) (node (lf 30239992635415) (lf 1008892084881096732) (lf 30239992635415) (lf 30239992635415)) (node (lf 8389369941) (lf 127550328922160) (lf 8389369941) (lf 8389369941)) (node (lf 1958111) (lf 765693303735009300) (lf 1958111) (lf 1958111))) (node (node (lf 10478164982626875817996) (lf 117660831105108) (lf 990907373990936658) (lf 10478164982626875817996)) (node (lf 1532061) (lf 864786791604420654) (lf 1532061) (lf 1532061)) (node (lf 15638241445) (lf 120953527591004) (lf 15638241445) (lf 15638241445)) (node (lf 3326247) (lf 7231871364596804927524) (lf 3326247) (lf 3326247)))) (node (node (node (lf 4630618117) (lf 3375473) (lf 882796791798988838) (lf 4630618117)) (node (lf 100617059360903) (lf 9150449830861283524624) (lf 100617059360903) (lf 100617059360903)) (node (lf 6241787973) (lf 9298276023513268551766) (lf 6241787973) (lf 6241787973)) (node (lf 68727597867123) (lf 882780301003620360) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 9887580933094851559428) (lf 105557411520536) (lf 120953527566384) (lf 9887580933094851559428)) (node (lf 96218744414351) (lf 113255335444504) (lf 96218744414351) (lf 96218744414351)) (node (lf 1761367) (lf 105013293219860) (lf 1761367) (lf 1761367)) (node (lf 8389615675) (lf 9002839847275296391180) (lf 8389615675) (lf 8389615675))) (node (node (lf 1946361877) (lf 981891932828155950) (lf 8560199085085080240196) (lf 1946361877)) (node (lf 9076653869361651925142) (lf 9297942731852075089960) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 778327) (lf 882810542673657912) (lf 778327) (lf 778327)) (node (lf 17249018081) (lf 7305712375291212873748) (lf 17249018081) (lf 17249018081))) (node (node (lf 14832345237) (lf 1135026965952036954) (lf 14832345237) (lf 14832345237)) (node (lf 1581121) (lf 9150422830154240180278) (lf 1581121) (lf 1581121)) (node (lf 9076870068535266164902) (lf 630578719991365640) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3424567) (lf 990882084149395492) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1543577607) (lf 3539321) (lf 1044926380263669798) (lf 1543577607)) (node (lf 57728185999399) (lf 9298167898639304491024) (lf 57728185999399) (lf 57728185999399)) (node (lf 100949364644900102929432590) (lf 882810539452432392) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 136355885498596) (lf 1098953083654602760) (lf 136355885498596) (lf 136355885498596))) (node (node (lf 9731956871) (lf 756694358065217564) (lf 8117459203021131530290) (lf 9731956871)) (node (lf 4362477609) (lf 1135030259721961496) (lf 4362477609) (lf 4362477609)) (node (lf 104576584825608357357961242) (lf 909832139095752740) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 14020102025499227619436) (lf 990868890010124300) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 12282159251) (lf 1008906383028650038) (lf 9003056050843736145988) (lf 12282159251)) (node (lf 3825541145) (lf 9150449844055423057960) (lf 3825541145) (lf 3825541145)) (node (lf 942181) (lf 107759388057668) (lf 942181) (lf 942181)) (node (lf 3178765) (lf 7748515297854340235284) (lf 3178765) (lf 3178765))) (node (node (lf 1319055) (lf 1116971880478343184) (lf 1319055) (lf 1319055)) (node (lf 1663171) (lf 9150449853951027707962) (lf 1663171) (lf 1663171)) (node (lf 16846250187) (lf 9002677715489687502856) (lf 16846250187) (lf 16846250187)) (node (lf 3178821) (lf 8117396144929766834212) (lf 3178821) (lf 3178821)))) (node (node (node (lf 22541129293829) (lf 89619861536784) (lf 1098976173398310960) (lf 22541129293829)) (node (lf 128105521160359) (lf 864783491727163416) (lf 128105521160359) (lf 128105521160359)) (node (lf 794705) (lf 860277698176778252) (lf 794705) (lf 794705)) (node (lf 16577781943) (lf 738667310071709708) (lf 16577781943) (lf 16577781943))) (node (node (lf 44533509398541) (lf 878301994170105896) (lf 7305793459875714990136) (lf 44533509398541)) (node (lf 8929061901273685835922) (lf 9150368772665060474908) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 53332555817045) (lf 860288695306485802) (lf 53332555817045) (lf 53332555817045)) (node (lf 1056863) (lf 6789140490831622602772) (lf 1056863) (lf 1056863))) (node (node (lf 6107144219) (lf 107215269298240) (lf 990902975944425546) (lf 6107144219)) (node (lf 1531963) (lf 9150593959243499175976) (lf 1531963) (lf 1531963)) (node (lf 1990851) (lf 111063493083210) (lf 1990851) (lf 1990851)) (node (lf 3490077) (lf 990873288056635412) (lf 3490077) (lf 3490077))) (node (node (lf 4362346513) (lf 6862945479326081286160) (lf 4362346513) (lf 4362346513)) (node (lf 127008023109831) (lf 1135012667535818816) (lf 127008023109831) (lf 127008023109831)) (node (lf 16040911023) (lf 747672310303211528) (lf 16040911023) (lf 16040911023)) (node (lf 3162451) (lf 909817291930681380) (lf 3162451) (lf 3162451)))))) (node (node (node (node (node (lf 90117) (lf 3359063) (lf 90167201890340) (lf 90117)) (node (lf 15100813469) (lf 8264898028930557345808) (lf 15100813469) (lf 15100813469)) (node (lf 1630345) (lf 8265123235300205346880) (lf 1630345) (lf 1630345)) (node (lf 7315726417) (lf 6567806576947399835656) (lf 7315726417) (lf 7315726417))) (node (node (lf 9740061028098951421958) (lf 878297594512916496) (lf 1044936275599491120) (lf 9740061028098951421958)) (node (lf 128105521160329) (lf 1134999473395925016) (lf 128105521160329) (lf 128105521160329)) (node (lf 50033618231379) (lf 860288693293219852) (lf 50033618231379) (lf 50033618231379)) (node (lf 66528306077753) (lf 747674507178983436) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 82209907429036952849072140) (lf 864783491928686632) (lf 8560172056890246201400) (lf 82209907429036952849072140)) (node (lf 7852154917) (lf 7084387479601361141788) (lf 7852154917) (lf 7852154917)) (node (lf 68725718605909) (lf 105015306240048) (lf 68725718605909) (lf 68725718605909)) (node (lf 974943) (lf 7748371182666264117268) (lf 974943) (lf 974943))) (node (node (lf 14698127515) (lf 1116998271643877440) (lf 990907372917112912) (lf 14698127515)) (node (lf 11585104751532957909034) (lf 819750795330633774) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 7852597349) (lf 122610311200848) (lf 7852597349) (lf 7852597349)) (node (lf 3490079) (lf 8560235087493820203028) (lf 3490079) (lf 3490079)))) (node (node (node (lf 1597579) (lf 3514795) (lf 91266713255974) (lf 1597579)) (node (lf 15369314469) (lf 9297978747454954586128) (lf 15369314469) (lf 15369314469)) (node (lf 8634058124478159274122) (lf 1117010363385823316) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16577896691) (lf 7231952413996934955016) (lf 16577896691) (lf 16577896691))) (node (node (lf 11476770955) (lf 1116982327450206224) (lf 990902974870536240) (lf 11476770955)) (node (lf 8633913991695749628042) (lf 864793387331960856) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 64327672045651) (lf 1098955282677751820) (lf 64327672045651) (lf 64327672045651)) (node (lf 136905641238713) (lf 6789203536828359393292) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 10403094675) (lf 878301994572759086) (lf 9003002001051137835064) (lf 10403094675)) (node (lf 101717107957927) (lf 9150548916650155622428) (lf 101717107957927) (lf 101717107957927)) (node (lf 123709890977949) (lf 882810542271004722) (lf 123709890977949) (lf 123709890977949)) (node (lf 8658067553) (lf 882786895388868628) (lf 8658067553) (lf 8658067553))) (node (node (lf 121506572230805) (lf 123158389325908) (lf 9003056064037875679324) (lf 121506572230805)) (node (lf 16980123805) (lf 927837186387722286) (lf 16980123805) (lf 16980123805)) (node (lf 1892455) (lf 1099005860212703327) (lf 1892455) (lf 1892455)) (node (lf 3326251) (lf 765702099828031524) (lf 3326251) (lf 3326251)))) (node (node (node (lf 10000343173) (lf 3506545) (lf 891803991053746214) (lf 10000343173)) (node (lf 8486322021408760414342) (lf 9150512881256066826256) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 7315529741) (lf 105015306608690) (lf 7315529741) (lf 7315529741)) (node (lf 8389599349) (lf 990866690986868744) (lf 8389599349) (lf 8389599349))) (node (node (lf 9731940485) (lf 113262784528408) (lf 7231952437086679138354) (lf 9731940485)) (node (lf 1071961176664260774) (lf 117653516222488) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 14430134423) (lf 1044916484390510612) (lf 14430134423) (lf 14430134423)) (node (lf 16980599003) (lf 8560172032700990390284) (lf 16980599003) (lf 16980599003))) (node (node (lf 85771907383428) (lf 1116999921649516590) (lf 1044942872669454404) (lf 85771907383428)) (node (lf 3825655849) (lf 9150404808059149271080) (lf 3825655849) (lf 3825655849)) (node (lf 1827023) (lf 1098983324787834936) (lf 1827023) (lf 1827023)) (node (lf 3219847) (lf 801722104780570644) (lf 3219847) (lf 3219847))) (node (node (lf 270351) (lf 702640708586242064) (lf 270351) (lf 270351)) (node (lf 96718788228421268019740704) (lf 9298023804341949300790) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 136904835915945) (lf 6051198663690790535176) (lf 136904835915945) (lf 136904835915945)) (node (lf 3440955) (lf 7231925407792333471780) (lf 3440955) (lf 3440955)))) (node (node (node (lf 10134560903) (lf 3416479) (lf 882798990822244394) (lf 10134560903)) (node (lf 31338833158153) (lf 837755296490422296) (lf 31338833158153) (lf 31338833158153)) (node (lf 1071978770998051014) (lf 105012487913480) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 8121147447) (lf 7453151215494289850380) (lf 8121147447) (lf 8121147447))) (node (node (lf 11745222791) (lf 878304192388087836) (lf 990889780731052082) (lf 11745222791)) (node (lf 3959873587) (lf 756690504942682140) (lf 3959873587) (lf 3959873587)) (node (lf 138003542139083) (lf 105014367191076) (lf 138003542139083) (lf 138003542139083)) (node (lf 139105067245789) (lf 9002956940865608237068) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 963870385950048390) (lf 864793393975787578) (lf 1098987168514834502) (lf 963870385950048390)) (node (lf 66524816023577) (lf 9150512894450206359592) (lf 66524816023577) (lf 66524816023577)) (node (lf 1925349) (lf 1044943972181205062) (lf 1925349) (lf 1925349)) (node (lf 3522833) (lf 891794095449096212) (lf 3522833) (lf 3522833))) (node (node (lf 1237135) (lf 6862891436130552741904) (lf 1237135) (lf 1237135)) (node (lf 11953940565910645915652) (lf 9298276008120105762874) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 893029) (lf 7231862342004387381256) (lf 893029) (lf 893029)) (node (lf 3162439) (lf 882795692287361060) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3490135) (lf 8560280132286187012132) (lf 77978150488493595035746308)) (node (lf 1008911880453062800) (lf 6862972500923845558288) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 15637979273) (lf 9298276011418640646208) (lf 15637979273) (lf 15637979273)) (node (lf 7047094321) (lf 74772159791112) (lf 7047094321) (lf 7047094321))) (node (node (lf 11342520455) (lf 837759150552727568) (lf 107757508788272) (lf 11342520455)) (node (lf 1044936279962468488) (lf 95663149137944) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 102157552558725185994768402) (lf 909804096918732812) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 13872496543863466164280) (lf 747674511205515276) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 88520417976457) (lf 92364614205475) (lf 909828285167910968) (lf 88520417976457)) (node (lf 7852204053) (lf 8265006121918684200988) (lf 7852204053) (lf 7852204053)) (node (lf 68725718605853) (lf 108864469516336) (lf 68725718605853) (lf 68725718605853)) (node (lf 2105583) (lf 9002749779680795328532) (lf 2105583) (lf 2105583))) (node (node (lf 14698111115) (lf 963883583041880142) (lf 1044956066809086032) (lf 14698111115)) (node (lf 12550824091) (lf 9297978763947629002798) (lf 12550824091) (lf 12550824091)) (node (lf 7315693637) (lf 14966161488) (lf 7315693637) (lf 7315693637)) (node (lf 3227941) (lf 9003001981259928535060) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1089541) (lf 3309923) (lf 801731998506172454) (lf 1089541)) (node (lf 88859811084653856798556166) (lf 9150422809263519252496) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 5436432397) (lf 1117015860944044116) (lf 5436432397) (lf 5436432397)) (node (lf 16577880275) (lf 828737105475076104) (lf 16577880275) (lf 16577880275))) (node (node (lf 11476885643) (lf 107212852920344) (lf 120952453726256) (lf 11476885643)) (node (lf 1351821) (lf 927847081589604376) (lf 1351821) (lf 1351821)) (node (lf 64327135158293) (lf 81370236190740) (lf 64327135158293) (lf 64327135158293)) (node (lf 17249018041) (lf 9002812825677532119052) (lf 17249018041) (lf 17249018041))) (node (node (lf 14161207443) (lf 878307492130979886) (lf 891820483728162884) (lf 14161207443)) (node (lf 135802102669479) (lf 9298275991627431346204) (lf 135802102669479) (lf 135802102669479)) (node (lf 123160135155868) (lf 97862910869554) (lf 123160135155868) (lf 123160135155868)) (node (lf 8658034753) (lf 945837291111579668) (lf 8658034753) (lf 8658034753))) (node (node (lf 10805813397) (lf 1008923975214694486) (lf 10805813397) (lf 10805813397)) (node (lf 516155) (lf 1116988373153251374) (lf 516155) (lf 516155)) (node (lf 16040927463) (lf 6051162634893771505672) (lf 16040927463) (lf 16040927463)) (node (lf 3244337) (lf 801730896981262372) (lf 3244337) (lf 3244337)))) (node (node (node (lf 11074117765) (lf 3252619) (lf 990883183661285414) (lf 11074117765)) (node (lf 31338833174565) (lf 1116971880478834704) (lf 31338833174565) (lf 31338833174565)) (node (lf 7315628045) (lf 860264503768612872) (lf 7315628045) (lf 7315628045)) (node (lf 8389566549) (lf 8117513223126915891208) (lf 8389566549) (lf 8389566549))) (node (node (lf 1171471) (lf 119859854393368) (lf 828760195219259442) (lf 1171471)) (node (lf 35737416622121) (lf 981902372551442456) (lf 35737416622121) (lf 35737416622121)) (node (lf 1843415) (lf 1098959680724262932) (lf 1843415) (lf 1843415)) (node (lf 16846250203) (lf 8117459182130410602508) (lf 16846250203) (lf 16846250203))) (node (node (lf 10470203524) (lf 864791194952532022) (lf 8560235113882099269700) (lf 10470203524)) (node (lf 35737953558553) (lf 8264979106917989695528) (lf 35737953558553) (lf 35737953558553)) (node (lf 12987084341976450695200) (lf 909834883244310596) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 3350935) (lf 7748461254658811691028) (lf 3350935) (lf 3350935))) (node (node (lf 516123) (lf 837748699420622864) (lf 516123) (lf 516123)) (node (lf 1597507) (lf 1008906378532257846) (lf 1597507) (lf 1597507)) (node (lf 15638241449) (lf 6789068426640514777096) (lf 15638241449) (lf 15638241449)) (node (lf 3375425) (lf 8117369123332002562084) (lf 3375425) (lf 3375425)))) (node (node (node (lf 13355835527) (lf 3359103) (lf 9003001993354556440618) (lf 13355835527)) (node (lf 57728186064937) (lf 981870486713761816) (lf 57728186064937) (lf 57728186064937)) (node (lf 8781650092016033906830) (lf 1044909887320743944) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16712130803) (lf 8559955859918876213260) (lf 16712130803) (lf 16712130803))) (node (node (lf 1187857) (lf 963877533110681628) (lf 9002956961756329164850) (lf 1187857)) (node (lf 133603213631667) (lf 6715398554930970476572) (lf 133603213631667) (lf 133603213631667)) (node (lf 138003407790235) (lf 860285396503117862) (lf 138003407790235) (lf 138003407790235)) (node (lf 17249050869) (lf 1044912086612508684) (lf 17249050869) (lf 17249050869))) (node (node (lf 10330428900450345598996) (lf 981891933633462330) (lf 945866977925791818) (lf 10330428900450345598996)) (node (lf 136901614297257) (lf 1134999473396285480) (lf 136901614297257) (lf 136901614297257)) (node (lf 1925351) (lf 1098987168514957382) (lf 1925351) (lf 1925351)) (node (lf 3473689) (lf 909808493958610964) (lf 3473689) (lf 3473689))) (node (node (lf 2214830105) (lf 7895909104260166680592) (lf 2214830105) (lf 2214830105)) (node (lf 12027736550504854511682) (lf 8265069192104676802624) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 909415) (lf 738665112927502344) (lf 909415) (lf 909415)) (node (lf 3342663) (lf 882795694166409252) (lf 3342663) (lf 3342663))))) (node (node (node (node (lf 1335429) (lf 3473755) (lf 9003056033251550101540) (lf 1335429)) (node (lf 417827) (lf 8264925050528321617936) (lf 417827) (lf 417827)) (node (lf 6107553867) (lf 8265105228598277226574) (lf 6107553867) (lf 6107553867)) (node (lf 13577299093589848621104) (lf 1098953083654111240) (lf 13577299093589848621104) (lf 13577299093589848621104))) (node (node (lf 11342585993) (lf 878307490117713936) (lf 107759387836464) (lf 11342585993)) (node (lf 10994736881380318601250) (lf 1135002771930857496) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 133605361377491) (lf 990868890211549196) (lf 133605361377491) (lf 133605361377491)) (node (lf 16712130805) (lf 882782497342357516) (lf 16712130805) (lf 16712130805))) (node (node (lf 87970662170764) (lf 981891932425502760) (lf 1044936275599687736) (lf 87970662170764)) (node (lf 1387172460662915092) (lf 8265069172313467502620) (lf 1387172460662915092) (lf 1387172460662915092)) (node (lf 8389402717) (lf 115455096930352) (lf 8389402717) (lf 8389402717)) (node (lf 2056383) (lf 7231871355800711905300) (lf 2056383) (lf 2056383))) (node (node (lf 10477894764999764770828) (lf 1117005968225271886) (lf 1099005860212703312) (lf 10477894764999764770828)) (node (lf 1581243) (lf 8264979110216524578862) (lf 1581243) (lf 1581243)) (node (lf 6778560549) (lf 1098993770618060882) (lf 6778560549) (lf 6778560549)) (node (lf 3211559) (lf 747687701318516772) (lf 3211559) (lf 3211559)))) (node (node (node (lf 4630585349) (lf 3309929) (lf 828753598149492774) (lf 4630585349)) (node (lf 127005338443943) (lf 7896071233846752313360) (lf 127005338443943) (lf 127005338443943)) (node (lf 7315628107) (lf 9150566962934502342742) (lf 7315628107) (lf 7315628107)) (node (lf 16309182643) (lf 7748515291257270468616) (lf 16309182643) (lf 16309182643))) (node (node (lf 1140957195) (lf 100066497314840) (lf 990907372917112880) (lf 1140957195)) (node (lf 26941189349391) (lf 1008911876090232856) (lf 26941189349391) (lf 26941189349391)) (node (lf 64327135043605) (lf 882786897200971796) (lf 64327135043605) (lf 64327135043605)) (node (lf 8389615731) (lf 8117396131735627300876) (lf 8389615731) (lf 8389615731))) (node (node (lf 7748434236364146507923) (lf 963865988708352046) (lf 909834882237677636) (lf 7748434236364146507923)) (node (lf 135801968320663) (lf 783718699776720936) (lf 135801968320663) (lf 135801968320663)) (node (lf 1826911) (lf 1044940128856637490) (lf 1826911) (lf 1826911)) (node (lf 17249050873) (lf 1098959680723877908) (lf 17249050873) (lf 17249050873))) (node (node (lf 14832378013) (lf 1008926174237950042) (lf 14832378013) (lf 14832378013)) (node (lf 1564859) (lf 9298167915131978907694) (lf 1564859) (lf 1564859)) (node (lf 16040911015) (lf 6789032397843495747592) (lf 16040911015) (lf 16040911015)) (node (lf 3522869) (lf 909817289648767012) (lf 3522869) (lf 3522869)))) (node (node (node (lf 13221798021) (lf 3449251) (lf 9002956955159259398182) (lf 13221798021)) (node (lf 26940786663433) (lf 8265123208911926280208) (lf 26940786663433) (lf 26940786663433)) (node (lf 44535523139655) (lf 105012487651336) (lf 44535523139655) (lf 44535523139655)) (node (lf 1135043461982863588) (lf 9003001974662858768392) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 5301739535) (lf 136347495456792) (lf 9002893911361545863218) (lf 5301739535)) (node (lf 4362477615) (lf 1117012562409111576) (lf 4362477615) (lf 4362477615)) (node (lf 16644833494) (lf 860288694903832612) (lf 16644833494) (lf 16644833494)) (node (lf 2072701) (lf 909804097791148044) (lf 2072701) (lf 2072701))) (node (node (lf 3691192343) (lf 107214598209590) (lf 990899677409542212) (lf 3691192343)) (node (lf 4362543145) (lf 864783493069537320) (lf 4362543145) (lf 4362543145)) (node (lf 15101304993) (lf 1044942878508122180) (lf 15101304993) (lf 15101304993)) (node (lf 3211529) (lf 9002839851673342902292) (lf 3211529) (lf 3211529))) (node (node (lf 86441664369572614215221262) (lf 963849490866044944) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 680003) (lf 9298276005921082507318) (lf 680003) (lf 680003)) (node (lf 7181262891) (lf 8117233999950018412552) (lf 7181262891) (lf 7181262891)) (node (lf 3506497) (lf 7231952429390097743908) (lf 3506497) (lf 3506497)))) (node (node (node (lf 1122313) (lf 3473791) (lf 97861903990832) (lf 1122313)) (node (lf 92919941079177) (lf 783718697226534936) (lf 92919941079177) (lf 92919941079177)) (node (lf 6510223439) (lf 1098953083654496264) (lf 6510223439) (lf 6510223439)) (node (lf 16577880279) (lf 6567779557548658819084) (lf 16577880279) (lf 16577880279))) (node (node (lf 44531361898505) (lf 1116999920441557020) (lf 1044932977333436466) (lf 44531361898505)) (node (lf 1089973376620322978) (lf 7895990175650529263644) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 9224371956933029609626) (lf 105014501408806) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 1056891) (lf 6272631656766815633428) (lf 1056891) (lf 1056891))) (node (node (lf 1269787) (lf 1135014320964337722) (lf 1098989367538090058) (lf 1269787)) (node (lf 136351858475176) (lf 8265123222106065813544) (lf 136351858475176) (lf 136351858475176)) (node (lf 1990891) (lf 990902975072010314) (lf 1990891) (lf 1990891)) (node (lf 3391773) (lf 909808495837659156) (lf 3391773) (lf 3391773))) (node (node (lf 2214797329) (lf 9297861653864642740240) (lf 2214797329) (lf 2214797329)) (node (lf 14430101703) (lf 981890277923520576) (lf 14430101703) (lf 14430101703)) (node (lf 16040943823) (lf 6789149491433807593480) (lf 16040943823) (lf 16040943823)) (node (lf 3457359) (lf 909817290051633188) (lf 3457359) (lf 3457359))))) (node (node (node (node (lf 1335431) (lf 3408225) (lf 882796790993518630) (lf 1335431)) (node (lf 1466531) (lf 7084369458605781860368) (lf 1466531) (lf 1466531)) (node (lf 1053962173398212802) (lf 9150593980134220103758) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 1990771) (lf 8117369107938839773192) (lf 1990771) (lf 1990771))) (node (node (lf 5033271307) (lf 963877532305375248) (lf 108858899480624) (lf 5033271307)) (node (lf 11745452171) (lf 100061195714584) (lf 11745452171) (lf 11745452171)) (node (lf 981902380672499858) (lf 105012756578316) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 16712130745) (lf 990868890009862156) (lf 16712130745) (lf 16712130745))) (node (node (lf 3422724115) (lf 1116999921246863400) (lf 8560235107285029503032) (lf 3422724115)) (node (lf 65424633258023) (lf 1116978477548601372) (lf 65424633258023) (lf 65424633258023)) (node (lf 6241820701) (lf 12818677808) (lf 6241820701) (lf 6241820701)) (node (lf 1958079) (lf 6567806583544469602324) (lf 1958079) (lf 1958079))) (node (node (lf 10478164980977407000588) (lf 119859854393428) (lf 9003002015344788996178) (lf 10478164980977407000588)) (node (lf 2072763) (lf 7896071250339426730030) (lf 2072763) (lf 2072763)) (node (lf 16443547845) (lf 122610311331932) (lf 16443547845) (lf 16443547845)) (node (lf 3162411) (lf 747687703466000420) (lf 3162411) (lf 3162411)))) (node (node (node (lf 2483200005) (lf 3408241) (lf 7748515307749944885286) (lf 2483200005)) (node (lf 127005875364007) (lf 9298023783451228373008) (lf 127005875364007) (lf 127005875364007)) (node (lf 7315529797) (lf 9150593986731289870426) (lf 7315529797) (lf 7315529797)) (node (lf 66528306159701) (lf 9002893888271801679880) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 86321394720907) (lf 105564055535640) (lf 1098999263142838320) (lf 86321394720907)) (node (lf 131403384971431) (lf 963883575726948376) (lf 131403384971431) (lf 131403384971431)) (node (lf 12618104422856248672278) (lf 81370236452884) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 8255332411) (lf 7453367388276404027404) (lf 8255332411) (lf 8255332411))) (node (node (lf 46731190542357) (lf 1008901980485435427) (lf 909834884116725828) (lf 46731190542357)) (node (lf 9076653869361651826838) (lf 7084369471799921393704) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 778319) (lf 882806688410271800) (lf 778319) (lf 778319)) (node (lf 17249018049) (lf 801722102901522452) (lf 17249018049) (lf 17249018049))) (node (node (lf 14832345229) (lf 1117015863829921888) (lf 14832345229) (lf 14832345229)) (node (lf 11806208975238511067168) (lf 7600923349557583544374) (lf 11806208975238511067168) (lf 11806208975238511067168)) (node (lf 1908841) (lf 8117197971152999383048) (lf 1908841) (lf 1908841)) (node (lf 3506487) (lf 1044925280483147812) (lf 3506487) (lf 3506487)))) (node (node (node (lf 2617319431) (lf 3187075) (lf 801734195516145706) (lf 2617319431)) (node (lf 57727112241161) (lf 9298275985030361579536) (lf 57727112241161) (lf 57727112241161)) (node (lf 131405532717255) (lf 882780300131205128) (lf 131405532717255) (lf 131405532717255)) (node (lf 138554908754148) (lf 6051198665889813790732) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 11745239183) (lf 878294296783290396) (lf 9002902918560800620594) (lf 11745239183)) (node (lf 3288670225) (lf 1135043453861691416) (lf 3288670225) (lf 3288670225)) (node (lf 104576584825608357357895706) (lf 105014366961700) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 14020102025499227619420) (lf 1044912086343876620) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 14429642899) (lf 1008913531129298998) (lf 1098986069003436100) (lf 14429642899)) (node (lf 8120639529) (lf 9298023796645367906344) (lf 8120639529) (lf 8120639529)) (node (lf 942183) (lf 1098986074036666436) (lf 942183) (lf 942183)) (node (lf 3375377) (lf 8117450179329202356244) (lf 3375377) (lf 3375377))) (node (node (lf 1564833) (lf 1134986279256260624) (lf 1564833) (lf 1564833)) (node (lf 1728707) (lf 9298023806540972556346) (lf 1728707) (lf 1728707)) (node (lf 16846250155) (lf 6125057697579801018376) (lf 16846250155) (lf 16846250155)) (node (lf 3195205) (lf 8560118002699601379364) (lf 3195205) (lf 3195205)))) (node (node (node (lf 22541666230281) (lf 107212047581200) (lf 882806686598234160) (lf 22541666230281)) (node (lf 128104447402121) (lf 927833887449874456) (lf 128104447402121) (lf 128104447402121)) (node (lf 6510223377) (lf 860278797688422412) (lf 6510223377) (lf 6510223377)) (node (lf 16577650871) (lf 8117306059743079727116) (lf 16577650871) (lf 16577650871))) (node (node (lf 44533509398537) (lf 837761900606865448) (lf 7453367412465659838520) (lf 44533509398537)) (node (lf 3825623077) (lf 9297942725255005323292) (lf 3825623077) (lf 3825623077)) (node (lf 6510321755) (lf 882810541734133802) (lf 6510321755) (lf 6510321755)) (node (lf 1007735) (lf 7231862348601457147924) (lf 1007735) (lf 1007735))) (node (node (lf 6107127819) (lf 963877535526600768) (lf 9003002010946742485066) (lf 6107127819)) (node (lf 32439015923739) (lf 9298167911833444024360) (lf 32439015923739) (lf 32439015923739)) (node (lf 1990819) (lf 111057922941002) (lf 1990819) (lf 1990819)) (node (lf 3522845) (lf 1044916484390387732) (lf 3522845) (lf 3522845))) (node (node (lf 6509830161) (lf 7084306408210998558736) (lf 6509830161) (lf 6509830161)) (node (lf 8486466157489704943750) (lf 8043744292016778559552) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16040714415) (lf 8117315064743311228936) (lf 16040714415) (lf 16040714415)) (node (lf 3195219) (lf 9002920925262728740900) (lf 3195219) (lf 3195219)))))) (node (node (node (node (node (lf 155653) (lf 3408215) (lf 1098968476817162276) (lf 155653)) (node (lf 12953329809) (lf 9150341744470226436112) (lf 12953329809) (lf 12953329809)) (node (lf 15637995657) (lf 9150566950839874437184) (lf 15637995657) (lf 15637995657)) (node (lf 7315726385) (lf 801715503818473480) (lf 7315726385) (lf 7315726385))) (node (node (lf 9740061028098951421956) (lf 819734300642795536) (lf 101162317971504) (lf 9740061028098951421956)) (node (lf 828755251310133384) (lf 819750793317302296) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 47834460741651) (lf 882810539720867852) (lf 47834460741651) (lf 47834460741651)) (node (lf 13872528070710259515496) (lf 7231871351402665394188) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 82209907429036952849072136) (lf 878307491728326696) (lf 882806689282687032) (lf 82209907429036952849072136)) (node (lf 7852154901) (lf 7600923335263932383260) (lf 7852154901) (lf 7852154901)) (node (lf 51133398294557) (lf 105015708942384) (lf 51133398294557) (lf 51133398294557)) (node (lf 115457138689183988937637950) (lf 8117306064141126238228) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 12550627475) (lf 1116999922857476160) (lf 1044950569250865232) (lf 12550627475)) (node (lf 11585104751532957909018) (lf 7896026214343152943150) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 7047258181) (lf 127556167467088) (lf 7047258181) (lf 7047258181)) (node (lf 3522847) (lf 9002956945263654748180) (lf 3522847) (lf 3522847)))) (node (node (node (lf 1335443) (lf 3539297) (lf 1098969576328527910) (lf 1335443)) (node (lf 1026913085091496068) (lf 7084387473004291375120) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 5436432453) (lf 1135024762163740756) (lf 5436432453) (lf 5436432453)) (node (lf 16846332147) (lf 7453313342881852227592) (lf 16846332147) (lf 16846332147))) (node (node (lf 13624254603) (lf 1116999919636250640) (lf 111057922768944) (lf 13624254603)) (node (lf 1400997) (lf 102260219002904) (lf 1400997) (lf 1400997)) (node (lf 51132995624981) (lf 860277698713649172) (lf 51132995624981) (lf 51132995624981)) (node (lf 16712114361) (lf 801717704855011340) (lf 16712114361) (lf 16712114361))) (node (node (lf 12013707411) (lf 837765199141748782) (lf 1044936275868319800) (lf 12013707411)) (node (lf 101717107957911) (lf 8265123215508996046876) (lf 101717107957911) (lf 101717107957911)) (node (lf 139103053766813) (lf 882803389875388466) (lf 139103053766813) (lf 139103053766813)) (node (lf 8658067521) (lf 891794094777827348) (lf 8658067521) (lf 8658067521))) (node (node (lf 10537361549) (lf 136352529055828) (lf 1098999263142969436) (lf 10537361549)) (node (lf 2072733) (lf 963865983540953134) (lf 2072733) (lf 2072733)) (node (lf 7047274567) (lf 134153237332076) (lf 7047274567) (lf 7047274567)) (node (lf 3359023) (lf 6567806592340562624548) (lf 3359023) (lf 3359023)))) (node (node (node (lf 11074084997) (lf 3539313) (lf 909818389563260966) (lf 11074084997)) (node (lf 8486322024707295297670) (lf 9298086833846011674640) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 7315628101) (lf 105015709261880) (lf 7315628101) (lf 7315628101)) (node (lf 66528306045013) (lf 1044909887320621064) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 10537279629) (lf 13086916632) (lf 828760193340211250) (lf 10537279629)) (node (lf 1071961176664260750) (lf 123151745450008) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 135804116164807) (lf 105013293449236) (lf 135804116164807) (lf 135804116164807)) (node (lf 16980598971) (lf 882782500026875916) (lf 16980598971) (lf 16980598971))) (node (node (lf 10470203538) (lf 1135002774548742190) (lf 107759387934788) (lf 10470203538)) (node (lf 3825655833) (lf 9297978760649094119464) (lf 3825655833) (lf 3825655833)) (node (lf 1843297) (lf 891820491177246788) (lf 1843297) (lf 1843297)) (node (lf 3285391) (lf 9002812830075578630164) (lf 3285391) (lf 3285391))) (node (node (lf 778273) (lf 756683904919994384) (lf 778273) (lf 778273)) (node (lf 12953526433) (lf 8265069186607118663734) (lf 12953526433) (lf 12953526433)) (node (lf 15638257833) (lf 6124985639985762959368) (lf 15638257833) (lf 15638257833)) (node (lf 3506491) (lf 7305712384087305895972) (lf 3506491) (lf 3506491)))) (node (node (node (lf 11208302727) (lf 3441021) (lf 882798992701292586) (lf 11208302727)) (node (lf 57728185999397) (lf 864776894657298456) (lf 57728185999397) (lf 57728185999397)) (node (lf 999912930287337614) (lf 74773166686216) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 7986896951) (lf 666609716033650700) (lf 7986896951) (lf 7986896951))) (node (node (lf 13892706439) (lf 878307490923020316) (lf 1044932977064804402) (lf 13892706439)) (node (lf 3691405331) (lf 8264898035527627112476) (lf 3691405331) (lf 3691405331)) (node (lf 121510733373595) (lf 90167202013220) (lf 121510733373595) (lf 121510733373595)) (node (lf 16980599029) (lf 8560280119092047478796) (lf 16980599029) (lf 16980599029))) (node (node (lf 31337759285257) (lf 878307492936286266) (lf 990900776921169990) (lf 31337759285257)) (node (lf 66524279021593) (lf 963862685006069800) (lf 66524279021593) (lf 66524279021593)) (node (lf 1990885) (lf 108864469827654) (lf 1990885) (lf 1990885)) (node (lf 3375385) (lf 7748524305053594992660) (lf 3375385) (lf 3375385))) (node (node (lf 1564815) (lf 7084252365015470014480) (lf 1564815) (lf 1564815)) (node (lf 125357547602052) (lf 927847081992372288) (lf 125357547602052) (lf 125357547602052)) (node (lf 1024109) (lf 738665111048454152) (lf 1024109) (lf 1024109)) (node (lf 3211591) (lf 7748515306650433257508) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 1106053) (lf 3359067) (lf 990882085223497764) (lf 1106053)) (node (lf 303139) (lf 7084333429808762830864) (lf 303139) (lf 303139)) (node (lf 1908873) (lf 963883575726997582) (lf 1908873) (lf 1908873)) (node (lf 8657707057) (lf 990866690986606600) (lf 8657707057) (lf 8657707057))) (node (node (lf 92918464454789) (lf 878304191582781456) (lf 945863679390810160) (lf 92918464454789)) (node (lf 1044936279962452104) (lf 963865983540641816) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 102158438002440724053245970) (lf 76972189941772) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 13872528070710259417144) (lf 765688907835981836) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 720655664502898824) (lf 92369916166184) (lf 909828287046959160) (lf 720655664502898824)) (node (lf 7852040213) (lf 9150449837458353291292) (lf 7852040213) (lf 7852040213)) (node (lf 6510321749) (lf 111063492804656) (lf 6510321749) (lf 6510321749)) (node (lf 2105535) (lf 747678905225494548) (lf 2105535) (lf 2105535))) (node (node (lf 14698373275) (lf 981897981551394894) (lf 120953527566416) (lf 14698373275)) (node (lf 16845856947) (lf 7084387489496965791790) (lf 16845856947) (lf 16845856947)) (node (lf 7315693605) (lf 134148203995216) (lf 7315693605) (lf 7315693605)) (node (lf 3309861) (lf 1044916484659019796) (lf 3309861) (lf 3309861)))) (node (node (node (lf 872488965) (lf 3342691) (lf 9002812839971183280166) (lf 872488965)) (node (lf 88859811120682653817520134) (lf 9297996761853464100880) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 6241738821) (lf 1135030259721961556) (lf 6241738821) (lf 6241738821)) (node (lf 16577880243) (lf 9002839845076273135624) (lf 16577880243) (lf 16577880243))) (node (node (lf 13624369291) (lf 107213658325016) (lf 127550328799280) (lf 13624369291)) (node (lf 11409850508) (lf 105558753935384) (lf 11409850508) (lf 11409850508)) (node (lf 64327672045637) (lf 860285395295158292) (lf 64327672045637) (lf 64327672045637)) (node (lf 16712016057) (lf 7231952416195958210572) (lf 16712016057) (lf 16712016057))) (node (node (lf 12013756563) (lf 927848737299611694) (lf 8117459212916736180292) (lf 12013756563)) (node (lf 135802102669463) (lf 6715398561528040243240) (lf 135802102669463) (lf 135802102669463)) (node (lf 1135030266232520860) (lf 945860937054306354) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 1056865) (lf 990873288056373268) (lf 1056865) (lf 1056865))) (node (node (lf 121506840682645) (lf 1008923977362178134) (lf 121506840682645) (lf 121506840682645)) (node (lf 516151) (lf 1135002771931168814) (lf 516151) (lf 516151)) (node (lf 16577798375) (lf 6124949611188743929864) (lf 16577798375) (lf 16577798375)) (node (lf 3375413) (lf 828752495148138532) (lf 3375413) (lf 3375413)))) (node (node (node (lf 13221601413) (lf 3375481) (lf 1044926379995037734) (lf 13221601413)) (node (lf 22542605918217) (lf 1134986279256752144) (lf 22542605918217) (lf 22542605918217)) (node (lf 12249052440094292082700) (lf 666607518017028104) (lf 12249052440094292082700) (lf 12249052440094292082700)) (node (lf 112434676557187077582389332) (lf 9002956938666584981512) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 1140973579) (lf 123156241842200) (lf 882803388868755506) (lf 1140973579)) (node (lf 26941189333009) (lf 1008923970718318616) (lf 26941189333009) (lf 26941189333009)) (node (lf 16711950551) (lf 860278799299035172) (lf 16711950551) (lf 16711950551)) (node (lf 16846250171) (lf 909804095912099852) (lf 16846250171) (lf 16846250171))) (node (node (lf 1237015) (lf 878307492667850806) (lf 945863681135755332) (lf 1237015)) (node (lf 66524816023607) (lf 9150422822457658785832) (lf 66524816023607) (lf 66524816023607)) (node (lf 106390194929471084095471648) (lf 107758515519556) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 3482023) (lf 8117396136133673811988) (lf 3482023) (lf 3482023))) (node (node (lf 778267) (lf 864770297587499024) (lf 778267) (lf 778267)) (node (lf 565315) (lf 8265105215404137693238) (lf 565315) (lf 565315)) (node (lf 16712016041) (lf 7231790284410349322248) (lf 16712016041) (lf 16712016041)) (node (lf 3408193) (lf 8560090981101837107236) (lf 3408193) (lf 3408193)))) (node (node (node (lf 11208417415) (lf 3383707) (lf 1044928579286925354) (lf 11208417415)) (node (lf 57727649128457) (lf 1008892084880637976) (lf 57727649128457) (lf 57727649128457)) (node (lf 6510223439) (lf 105012488142856) (lf 6510223439) (lf 6510223439)) (node (lf 16712130791) (lf 666609717912698892) (lf 16712130791) (lf 16712130791))) (node (node (lf 9346855575561) (lf 981891931620196380) (lf 8560280139982768406578) (lf 9346855575561)) (node (lf 133602945163411) (lf 6862972507520915324956) (lf 133602945163411) (lf 133602945163411)) (node (lf 9224371956933029675210) (lf 860288695038050342) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 17249050845) (lf 9003056020057410568204) (lf 17249050845) (lf 17249050845))) (node (node (lf 10330428896601853558792) (lf 1008908582051905594) (lf 990902974870585418) (lf 10330428896601853558792)) (node (lf 136902151184553) (lf 8265105207707556298792) (lf 136902151184553) (lf 136902151184553)) (node (lf 1990887) (lf 111057050402890) (lf 1990887) (lf 1990887)) (node (lf 3490073) (lf 7748542319452104507412) (lf 3490073) (lf 3490073))) (node (node (lf 2214830097) (lf 8043483056850111528976) (lf 2214830097) (lf 2214830097)) (node (lf 12027664488512300269574) (lf 9150512907644345892928) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 909391) (lf 9002749773083725561864) (lf 909391) (lf 909391)) (node (lf 3391821) (lf 9002893903664964468772) (lf 3391821) (lf 3391821))))) (node (node (node (node (lf 1597573) (lf 3490139) (lf 1098968476817391652) (lf 1597573)) (node (lf 1351843) (lf 9150368766067990708240) (lf 1351843) (lf 1351843)) (node (lf 5302214667) (lf 9150548944137946316878) (lf 5302214667) (lf 5302214667)) (node (lf 13577380159482921353264) (lf 6789203534629336137736) (lf 13577380159482921353264) (lf 13577380159482921353264))) (node (node (lf 756683911430455428) (lf 927831143100301328) (lf 1098986069003108400) (lf 756683911430455428)) (node (lf 10994736874783047434250) (lf 837769590141796376) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 120410953375891) (lf 1004423672578670604) (lf 120410953375891) (lf 120410953375891)) (node (lf 136905775554745) (lf 909804095509233676) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 87970662170760) (lf 1008898686447255592) (lf 101162318168120) (lf 87970662170760)) (node (lf 1499191) (lf 963856087936303132) (lf 1499191) (lf 1499191)) (node (lf 6510321693) (lf 120959097602096) (lf 6510321693) (lf 6510321693)) (node (lf 2023663) (lf 7748380189865518874644) (lf 2023663) (lf 2023663))) (node (node (lf 85837127537679366701088780) (lf 1117005970372755534) (lf 134148204101712) (lf 85837127537679366701088780)) (node (lf 12953542813) (lf 9150422825756193669166) (lf 12953542813) (lf 12953542813)) (node (lf 16443580645) (lf 1044956066809110620) (lf 16443580645) (lf 16443580645)) (node (lf 3227943) (lf 6567788577942053109796) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1409392645) (lf 3342697) (lf 9002839861568947552294) (lf 1409392645)) (node (lf 100616656707719) (lf 8043645186436697161744) (lf 100616656707719) (lf 100616656707719)) (node (lf 6241738765) (lf 9150593984532266614870) (lf 6241738765) (lf 6241738765)) (node (lf 9224480056519836713138) (lf 8117450172732132589576) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1140957189) (lf 107214597963800) (lf 1098993765584617520) (lf 1140957189)) (node (lf 91277957943850287122169870) (lf 1116998268757737496) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 12544308438262509879316) (lf 909832138022010900) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 8389615723) (lf 8560117989505461846028) (lf 8389615723) (lf 8389615723))) (node (node (lf 1220629) (lf 963877534318641198) (lf 7748542345840383574084) (lf 1220629)) (node (lf 7010591510958326464662) (lf 8264925063722461151272) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 794719) (lf 105015306715186) (lf 794719) (lf 794719)) (node (lf 17249050849) (lf 6789203541226405904404) (lf 17249050849) (lf 17249050849))) (node (node (lf 10537312397) (lf 1008926176385433690) (lf 10537312397) (lf 10537312397)) (node (lf 1564855) (lf 9298276001523035996206) (lf 1564855) (lf 1564855)) (node (lf 16577781927) (lf 7231754255613330292744) (lf 16577781927) (lf 16577781927)) (node (lf 3359031) (lf 90165322580004) (lf 3359031) (lf 3359031)))) (node (node (node (lf 7231862348606289805445) (lf 3473785) (lf 990883184735125542) (lf 7231862348606289805445)) (node (lf 57727649128487) (lf 9298140877041540218896) (lf 57727649128487) (lf 57727649128487)) (node (lf 43435743043599) (lf 860285394489851912) (lf 43435743043599) (lf 43435743043599)) (node (lf 1135043461982863588) (lf 1044909887589253128) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 5301985295) (lf 136352529055768) (lf 7453376416366379712562) (lf 5301985295)) (node (lf 3288719377) (lf 1135026961187029016) (lf 3288719377) (lf 3288719377)) (node (lf 1794139) (lf 882810541331480612) (lf 1794139) (lf 1794139)) (node (lf 68727329366109) (lf 9002920912068589207564) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 5838675991) (lf 963877534855512118) (lf 9003002007648207601732) (lf 5838675991)) (node (lf 4362543129) (lf 7896071247040891846696) (lf 4362543129) (lf 4362543129)) (node (lf 1153045214564941984) (lf 1044942872669577284) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3293449) (lf 7453367392674450538516) (lf 3293449) (lf 3293449))) (node (node (lf 1319067) (lf 981863889643962384) (lf 1319067) (lf 1319067)) (node (lf 1614019) (lf 864793388674187322) (lf 1614019) (lf 1614019)) (node (lf 16040943819) (lf 8559955857719852957704) (lf 16040943819) (lf 16040943819)) (node (lf 3522881) (lf 7305739405685070168100) (lf 3522881) (lf 3522881)))) (node (node (node (lf 13745036271623) (lf 3506559) (lf 1044932977064558640) (lf 13745036271623)) (node (lf 128104447402149) (lf 819747494782369816) (lf 128104447402149) (lf 128104447402149)) (node (lf 53331750412305) (lf 860268902083624972) (lf 53331750412305) (lf 53331750412305)) (node (lf 16577880247) (lf 6789140486433576091660) (lf 16577880247) (lf 16577880247))) (node (node (lf 26939175837705) (lf 1135014318951071772) (lf 9003056040948131495986) (lf 26939175837705)) (node (lf 1089971177395601554) (lf 8043564128240474112028) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 9224371956382669815962) (lf 1098983323579875366) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 1056887) (lf 738671705970737172) (lf 1056887) (lf 1056887))) (node (node (lf 1946378251) (lf 927847087293972544) (lf 8117513259410799607882) (lf 1946378251)) (node (lf 1116998273120780456) (lf 9150566937645734903848) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 1925315) (lf 1004423676739420234) (lf 1925315) (lf 1925315)) (node (lf 3440925) (lf 9002920916466635718676) (lf 3440925) (lf 3440925))) (node (node (lf 4362346521) (lf 6420223621556246741008) (lf 4362346521) (lf 4362346521)) (node (lf 15503843527) (lf 1008911876090396736) (lf 15503843527) (lf 15503843527)) (node (lf 16040943791) (lf 7231871349203642138632) (lf 16040943791) (lf 16040943791)) (node (lf 3490127) (lf 8117477209723059650596) (lf 3490127) (lf 3490127))))) (node (node (node (node (lf 1597575) (lf 3440993) (lf 91264834207782) (lf 1597575)) (node (lf 1351717) (lf 819734302656217104) (lf 1351717) (lf 1351717)) (node (lf 981897982089117834) (lf 9298167932724164952142) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 7852679251) (lf 8560090965708674318344) (lf 7852679251) (lf 7852679251))) (node (node (lf 5033517067) (lf 981891930814890000) (lf 1098987168514752560) (lf 5033517067)) (node (lf 15772016811) (lf 1008906378532012056) (lf 15772016811) (lf 15772016811)) (node (lf 1089988771729391762) (lf 76973062479884) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 141303956283625) (lf 1044912086343614476) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 5570207763) (lf 1134999476013858856) (lf 945857084065988664) (lf 5570207763)) (node (lf 93694038668630720082395158) (lf 1134992876326518812) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 68725718556701) (lf 7248535600) (lf 68725718556701) (lf 68725718556701)) (node (lf 9445859000902036996286) (lf 9002776801278559600660) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 10478164982626875768844) (lf 123151745450019) (lf 1044950569519480914) (lf 10478164982626875768844)) (node (lf 16980074653) (lf 8265006131814288850990) (lf 16980074653) (lf 16980074653)) (node (lf 16443547813) (lf 127556167499880) (lf 16443547813) (lf 16443547813)) (node (lf 3195179) (lf 8117315080136474017828) (lf 3195179) (lf 3195179)))) (node (node (node (lf 4630683653) (lf 3441009) (lf 8560172046994641551398) (lf 4630683653)) (node (lf 6715398561535624495238) (lf 927820693713305616) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 5436383245) (lf 9298167939321234718810) (lf 5436383245) (lf 5436383245)) (node (lf 68727329415253) (lf 909801896888844296) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 9731940491) (lf 105557613084696) (lf 127550597431344) (lf 9731940491)) (node (lf 131403384971407) (lf 1008919572671741976) (lf 131403384971407) (lf 131403384971407)) (node (lf 12618104422856248573974) (lf 945860935041040404) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 8255135803) (lf 882782498147827724) (lf 8255135803) (lf 8255135803))) (node (node (lf 5704458261) (lf 1008901980485607470) (lf 9002920942854914785348) (lf 5704458261)) (node (lf 9076653868811560468630) (lf 819747496795750440) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1843423) (lf 105015709139000) (lf 1843423) (lf 1843423)) (node (lf 17248821441) (lf 7748434233061047418900) (lf 17248821441) (lf 17248821441))) (node (node (lf 8117288054694580748428) (lf 1117015865977405536) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 11806492703664705568816) (lf 864791189650931766) (lf 11806492703664705568816) (lf 11806492703664705568816)) (node (lf 8121032745) (lf 8559919828922833928200) (lf 8121032745) (lf 8121032745)) (node (lf 3522871) (lf 90167201628196) (lf 3522871) (lf 3522871)))) (node (node (node (lf 4764803079) (lf 3219847) (lf 93463857463338) (lf 4764803079)) (node (lf 31339370061861) (lf 756690501989793816) (lf 31339370061861) (lf 31339370061861)) (node (lf 113813078204559) (lf 891817738707189768) (lf 113813078204559) (lf 113813078204559)) (node (lf 138555110105316) (lf 666609713886167052) (lf 138555110105316) (lf 138555110105316))) (node (node (lf 13892722831) (lf 783715955829489692) (lf 909824986633027634) (lf 13892722831)) (node (lf 4362477585) (lf 6420223628153316507676) (lf 4362477585) (lf 4362477585)) (node (lf 121510733439179) (lf 90166329475108) (lf 121510733439179) (lf 121510733439179)) (node (lf 14020102025499227553884) (lf 76973062357004) (lf 14020102025499227553884) (lf 14020102025499227553884))) (node (node (lf 12282159239) (lf 1116992774085738550) (lf 945864778902536262) (lf 12282159239)) (node (lf 8120639513) (lf 927833887852838952) (lf 8120639513) (lf 8120639513)) (node (lf 942115) (lf 1098986069003329604) (lf 942115) (lf 942115)) (node (lf 3408145) (lf 8560172037099036901396) (lf 3408145) (lf 3408145))) (node (node (lf 1269911) (lf 6198808649475800924176) (lf 1269911) (lf 1269911)) (node (lf 1613893) (lf 1008908577555513402) (lf 1613893) (lf 1613893)) (node (lf 15772246187) (lf 738665108900970504) (lf 15772246187) (lf 15772246187)) (node (lf 3260741) (lf 828752498637864996) (lf 3260741) (lf 3260741)))) (node (node (node (lf 79790579942186610048679940) (lf 878287698908119056) (lf 909828284765110320) (lf 79790579942186610048679940)) (node (lf 101716168319113) (lf 92364614205464) (lf 101716168319113) (lf 101716168319113)) (node (lf 663569) (lf 860280996711710732) (lf 663569) (lf 663569)) (node (lf 9150697582724241866934) (lf 8560027917512914272268) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 82208726765350394861289480) (lf 878304193193394216) (lf 882806687403638840) (lf 82208726765350394861289480)) (node (lf 3825623061) (lf 7084369465202851627036) (lf 3825623061) (lf 3825623061)) (node (lf 68725987057755) (lf 1044940128319766570) (lf 68725987057755) (lf 68725987057755)) (node (lf 1007727) (lf 7305649324896429572116) (lf 1007727) (lf 1007727))) (node (node (lf 6107389979) (lf 981891934036115520) (lf 1044946171472969802) (lf 6107389979)) (node (lf 67623924949035) (lf 9298275998224501112872) (lf 67623924949035) (lf 67623924949035)) (node (lf 8929278100447367282850) (lf 122609103372362) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3359007) (lf 81371108868116) (lf 3359007) (lf 3359007))) (node (node (lf 6510092321) (lf 7600815242275805528080) (lf 6510092321) (lf 6510092321)) (node (lf 1630405) (lf 8265105220901695832128) (lf 1630405) (lf 1630405)) (node (lf 1076488969238724782) (lf 8560036922513145774088) (lf 1076488969238724782) (lf 1076488969238724782)) (node (lf 3277139) (lf 945846087204864036) (lf 3277139) (lf 3277139)))))) (node (node (node (node (node (lf 286725) (lf 3424599) (lf 8117513238520078680100) (lf 286725)) (node (lf 15100813457) (lf 9297915697060171284496) (lf 15100813457) (lf 15100813457)) (node (lf 1908933) (lf 9150593972437638709312) (lf 1908933) (lf 1908933)) (node (lf 7315529777) (lf 828737101985349640) (lf 7315529777) (lf 7315529777))) (node (node (lf 92918464454791) (lf 819744752043212816) (lf 1098979471933243440) (lf 92918464454791)) (node (lf 1044936279962468516) (lf 837765192095219736) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 63227757748243) (lf 882782499154460684) (lf 63227757748243) (lf 63227757748243)) (node (lf 113643749955258445950943288) (lf 747674509326467084) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 82209907429036952849055752) (lf 927833893154439208) (lf 9002893914660080746552) (lf 82209907429036952849055752)) (node (lf 3825508373) (lf 864776895999770652) (lf 3825508373) (lf 3825508373)) (node (lf 8389369947) (lf 107764957872176) (lf 8389369947) (lf 8389369947)) (node (lf 2105595) (lf 8560027921910960783380) (lf 2105595) (lf 2105595))) (node (node (lf 14698111123) (lf 1135014321366990912) (lf 115455969345616) (lf 14698111123)) (node (lf 11585104751532957843482) (lf 8264961095818015064110) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 7047258149) (lf 127550328922192) (lf 7047258149) (lf 7047258149)) (node (lf 3178789) (lf 8560280123490093989908) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1597587) (lf 3162467) (lf 6789203551122010554406) (lf 1597587)) (node (lf 1368103) (lf 837748701165731856) (lf 1368103) (lf 1368103)) (node (lf 6241787979) (lf 1008926169741606996) (lf 6241787979) (lf 6241787979)) (node (lf 16443662547) (lf 828737103596027912) (lf 16443662547) (lf 16443662547))) (node (node (lf 11476787339) (lf 1134996725959720976) (lf 1098989367538040880) (lf 11476787339)) (node (lf 11476967565) (lf 1008908577555300376) (lf 11476967565) (lf 11476967565)) (node (lf 64327135158341) (lf 860278798225293332) (lf 64327135158341) (lf 64327135158341)) (node (lf 17249018089) (lf 8560090967907697573900) (lf 17249018089) (lf 17249018089))) (node (node (lf 14161191059) (lf 878304193596047406) (lf 1098979471933669432) (lf 14161191059)) (node (lf 135802102669491) (lf 9298140883638609985564) (lf 135802102669491) (lf 135802102669491)) (node (lf 139103322218653) (lf 891817741525762098) (lf 139103322218653) (lf 139103322218653)) (node (lf 1056889) (lf 909808493555744788) (lf 1056889) (lf 1056889))) (node (node (lf 121506572230797) (lf 138551552344148) (lf 1099005860212736104) (lf 121506572230797)) (node (lf 138551351525532) (lf 981880382318870574) (lf 138551351525532) (lf 138551351525532)) (node (lf 7047274535) (lf 134148204101727) (lf 7047274535) (lf 7047274535)) (node (lf 3506479) (lf 8117333094534983532580) (lf 3506479) (lf 3506479)))) (node (node (node (lf 13221568645) (lf 3277173) (lf 909818391442309158) (lf 13221568645)) (node (lf 1384489) (lf 963849490866536464) (lf 1384489) (lf 1384489)) (node (lf 6241689613) (lf 107764958093380) (lf 6241689613) (lf 6241689613)) (node (lf 8121131093) (lf 74774039101448) (lf 8121131093) (lf 8121131093))) (node (node (lf 10537246853) (lf 117658683621400) (lf 8117396152626348228658) (lf 10537246853)) (node (lf 1071961176664227982) (lf 136347495596056) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 135804116164759) (lf 81371108990996) (lf 135804116164759) (lf 135804116164759)) (node (lf 16846315739) (lf 9002893890470824935436) (lf 16846315739) (lf 16846315739))) (node (node (lf 10000416900) (lf 1135014320159031342) (lf 1098986069003206724) (lf 10000416900)) (node (lf 8120639543) (lf 7084387486198430908456) (lf 8120639543) (lf 8120639543)) (node (lf 12987084341976450695248) (lf 891820484734795844) (lf 12987084341976450695248) (lf 12987084341976450695248)) (node (lf 3293443) (lf 7231952420594004721684) (lf 3293443) (lf 3293443))) (node (node (lf 221207) (lf 783705503086870544) (lf 221207) (lf 221207)) (node (lf 17248559289) (lf 9150512902146787754038) (lf 17248559289) (lf 17248559289)) (node (lf 16712016101) (lf 666607514862911496) (lf 16712016101) (lf 16712016101)) (node (lf 3522875) (lf 7453286336677250744356) (lf 3522875) (lf 3522875)))) (node (node (node (lf 13355786375) (lf 3506557) (lf 93465736773674) (lf 13355786375)) (node (lf 57727112224777) (lf 927827290380009496) (lf 57727112224777) (lf 57727112224777)) (node (lf 1071978770998050958) (lf 945860934235734024) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 7986798647) (lf 7748299120674179547148) (lf 7986798647) (lf 7986798647))) (node (node (lf 13892968591) (lf 927848736091652124) (lf 97863783284786) (lf 13892968591)) (node (lf 3959840787) (lf 9150341751067296202780) (lf 3959840787) (lf 3959840787)) (node (lf 138003542139035) (lf 1098983323445657636) (lf 138003542139035) (lf 138003542139035)) (node (lf 16980599005) (lf 990868891083964428) (lf 16980599005) (lf 16980599005))) (node (node (lf 84626873552489231146975240) (lf 107214866645050) (lf 9003002008747719229510) (lf 84626873552489231146975240)) (node (lf 106115288719529) (lf 1008898681950863400) (lf 106115288719529) (lf 106115288719529)) (node (lf 1876163) (lf 108858899685446) (lf 1876163) (lf 1876163)) (node (lf 3408153) (lf 891794097328144404) (lf 3408153) (lf 3408153))) (node (node (lf 8191210140627507527822) (lf 7600761199080276983824) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 1630279) (lf 7896134310629814681664) (lf 1630279) (lf 1630279)) (node (lf 1957999) (lf 8117306057544056471560) (lf 1957999) (lf 1957999)) (node (lf 3260743) (lf 8117450188125295378468) (lf 3260743) (lf 3260743))))) (node (node (node (node (lf 1138821) (lf 3391835) (lf 9003001990056021557284) (lf 1138821)) (node (lf 319523) (lf 783705505637187600) (lf 319523) (lf 319523)) (node (lf 127556637982856) (lf 1008919572671791182) (lf 127556637982856) (lf 127556637982856)) (node (lf 13577380159482921549904) (lf 1044909887320358920) (lf 13577380159482921549904) (lf 13577380159482921549904))) (node (node (lf 9731907717) (lf 864770297587589136) (lf 990899676335603760) (lf 9731907717)) (node (lf 1400875) (lf 1008901980485435416) (lf 1400875) (lf 1400875)) (node (lf 102158438020455122562727954) (lf 122604942393356) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 13872528070710125199416) (lf 801717702841729036) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 720655664502898824) (lf 107213658685480) (lf 945857082321141816) (lf 720655664502898824)) (node (lf 1387139474911428628) (lf 927827290783072284) (lf 1387139474911428628) (lf 1387139474911428628)) (node (lf 68725987057749) (lf 12818448432) (lf 68725987057749) (lf 68725987057749)) (node (lf 2056439) (lf 6567788569145960087572) (lf 2056439) (lf 2056439))) (node (node (lf 1286173) (lf 1008919577168183374) (lf 1098999263142838352) (lf 1286173)) (node (lf 16845856939) (lf 837765193840148526) (lf 16845856939) (lf 16845856939)) (node (lf 7852564549) (lf 1044950569250971730) (lf 7852564549) (lf 7852564549)) (node (lf 3326245) (lf 9003056024455457079316) (lf 3326245) (lf 3326245)))) (node (node (node (lf 1409359877) (lf 3178857) (lf 828753596270444582) (lf 1409359877)) (node (lf 100617059377319) (lf 7600923328666862616592) (lf 100617059377319) (lf 100617059377319)) (node (lf 7315480645) (lf 1135043453861691476) (lf 7315480645) (lf 7315480645)) (node (lf 16846315731) (lf 7453367386077380771848) (lf 16846315731) (lf 16846315731))) (node (node (lf 13624500363) (lf 95668450738200) (lf 7248412720) (lf 13624500363)) (node (lf 1433647) (lf 963875879145439256) (lf 1433647) (lf 1433647)) (node (lf 51132995510293) (lf 828743701672427540) (lf 51132995510293) (lf 51132995510293)) (node (lf 9445854497302812360888) (lf 7453313345080875483148) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 14161240211) (lf 95668451049518) (lf 891820485607211076) (lf 14161240211)) (node (lf 100617327796375) (lf 6862972514117985091624) (lf 100617327796375) (lf 100617327796375)) (node (lf 138553297944732) (lf 990896933328093234) (lf 138553297944732) (lf 138553297944732)) (node (lf 1056833) (lf 1044916484390125588) (lf 1056833) (lf 1056833))) (node (node (lf 10805813389) (lf 1117010368419266646) (lf 10805813389) (lf 10805813389)) (node (lf 516143) (lf 9298122879135705120814) (lf 516143) (lf 516143)) (node (lf 15638257831) (lf 630578717843881992) (lf 15638257831) (lf 15638257831)) (node (lf 3391797) (lf 882795691481890852) (lf 3391797) (lf 3391797)))) (node (node (node (lf 11074183301) (lf 3408249) (lf 91266713518118) (lf 11074183301)) (node (lf 57727112241189) (lf 8265105194513416765456) (lf 57727112241189) (lf 57727112241189)) (node (lf 12249124504285802479628) (lf 860277697908342792) (lf 12249124504285802479628) (lf 12249124504285802479628)) (node (lf 139104933028083) (lf 8560280116893024223240) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 1140973575) (lf 123158389325848) (lf 8560172053591711318066) (lf 1140973575)) (node (lf 3288719401) (lf 1117010363385823256) (lf 3288719401) (lf 3288719401)) (node (lf 2040023) (lf 105014366699556) (lf 2040023) (lf 2040023)) (node (lf 16846119099) (lf 8117477196528920117260) (lf 16846119099) (lf 16846119099))) (node (node (lf 1677910035) (lf 927841589735833654) (lf 9002956971651933814852) (lf 1677910035)) (node (lf 31339772715033) (lf 9297996775047603634216) (lf 31339772715033) (lf 31339772715033)) (node (lf 12987084341976450596896) (lf 945863680263340100) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 3383707) (lf 8560117993903508357140) (lf 3383707) (lf 3383707))) (node (node (lf 188431) (lf 927820693310210064) (lf 188431) (lf 188431)) (node (lf 581699) (lf 8265123229802647207990) (lf 581699) (lf 581699)) (node (lf 1117020816129425576) (lf 666607517010395144) (lf 1117020816129425576) (lf 1117020816129425576)) (node (lf 3440961) (lf 801730900873592868) (lf 3440961) (lf 3440961)))) (node (node (node (lf 13356032135) (lf 3408255) (lf 828760191729549360) (lf 13356032135)) (node (lf 57728185999369) (lf 1116978477548142616) (lf 57728185999369) (lf 57728185999369)) (node (lf 663631) (lf 74774039224328) (lf 663631) (lf 663631)) (node (lf 16712130775) (lf 9002677717688710758412) (lf 16712130775) (lf 16712130775))) (node (node (lf 26939175854093) (lf 1008895937198424092) (lf 990889781804892210) (lf 26939175854093)) (node (lf 133603213598867) (lf 7084333436405832597532) (lf 133603213598867) (lf 133603213598867)) (node (lf 8191345281055680184474) (lf 882796792805621798) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 16980549853) (lf 1098955282677858316) (lf 16980549853) (lf 16980549853))) (node (node (lf 10330428900450345598984) (lf 1008913531397734458) (lf 1044946171204337738) (lf 10330428900450345598984)) (node (lf 105565532897448) (lf 9150548923247225389096) (lf 105565532897448) (lf 105565532897448)) (node (lf 1892547) (lf 122609103142986) (lf 1892547) (lf 1892547)) (node (lf 3522841) (lf 8117477200926966628372) (lf 3522841) (lf 3522841))) (node (node (lf 4362346525) (lf 8264843985735028801552) (lf 4362346525) (lf 4362346525)) (node (lf 12027736546106338197510) (lf 9298086860234290741312) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 909359) (lf 747672308155727880) (lf 909359) (lf 909359)) (node (lf 3359055) (lf 8117459195324550135844) (lf 3359055) (lf 3359055))))) (node (node (node (node (lf 1138823) (lf 3318163) (lf 801731996492890150) (lf 1138823)) (node (lf 1368227) (lf 9297942718657935556624) (lf 1368227) (lf 1368227)) (node (lf 129207314800843) (lf 9298122896727891165262) (lf 129207314800843) (lf 129207314800843)) (node (lf 13577380159482652917808) (lf 7231925392399170682888) (lf 13577380159482652917808) (lf 13577380159482652917808))) (node (node (lf 1138699) (lf 107212048072720) (lf 108857020432432) (lf 1138699)) (node (lf 10994736881380117200906) (lf 864791188308672536) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 133605092909203) (lf 1044940126306500620) (lf 133605092909203) (lf 133605092909203)) (node (lf 16712130793) (lf 76971183046668) (lf 16712130793) (lf 16712130793))) (node (node (lf 87970662154376) (lf 1116985074618007587) (lf 1098979471933440056) (lf 87970662154376)) (node (lf 31339772796967) (lf 981870486714220572) (lf 31339772796967) (lf 31339772796967)) (node (lf 68725987057693) (lf 127556167467056) (lf 68725987057693) (lf 68725987057693)) (node (lf 2023615) (lf 9002758786880050085908) (lf 2023615) (lf 2023615))) (node (node (lf 10478164982626875818004) (lf 1135020368882270286) (lf 8560280157574954451026) (lf 10478164982626875818004)) (node (lf 16980123835) (lf 9297996778346138517550) (lf 16980123835) (lf 16980123835)) (node (lf 15638241477) (lf 120959097733212) (lf 15638241477) (lf 15638241477)) (node (lf 3309863) (lf 6789149506826970382372) (lf 3309863) (lf 3309863)))) (node (node (node (lf 2483134469) (lf 3285391) (lf 7453367402570055188518) (lf 2483134469)) (node (lf 127005875314855) (lf 8265006115321614434320) (lf 127005875314855) (lf 127005875314855)) (node (lf 7315480589) (lf 9298167937122211463254) (lf 7315480589) (lf 7315480589)) (node (lf 2007157) (lf 8560172030501967134728) (lf 2007157) (lf 2007157))) (node (node (lf 1946296333) (lf 107214866432024) (lf 1044956066809086000) (lf 1946296333)) (node (lf 91277957943850287122137102) (lf 1135012667535654936) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 12544308438262509764628) (lf 909808494965243924) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 8389615707) (lf 828739304498331660) (lf 8389615707) (lf 8389615707))) (node (node (lf 46731190509587) (lf 981880387217866798) (lf 8117477227315245695044) (lf 46731190509587)) (node (lf 9076653869361651925158) (lf 9150368779262130241576) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 778331) (lf 1098983324385181746) (lf 778331) (lf 778331)) (node (lf 17249050817) (lf 7231925398996240449556) (lf 17249050817) (lf 17249050817))) (node (node (lf 121506572181645) (lf 1117012567442522202) (lf 121506572181645) (lf 121506572181645)) (node (lf 1564847) (lf 837769591886659638) (lf 1564847) (lf 1564847)) (node (lf 15503777959) (lf 7453115184498247565320) (lf 15503777959) (lf 15503777959)) (node (lf 3408183) (lf 945846087204601892) (lf 3408183) (lf 3408183)))) (node (node (node (lf 1105927) (lf 3506553) (lf 9003001991155533185062) (lf 1105927)) (node (lf 31338833174537) (lf 9150593946049359642640) (lf 31338833174537) (lf 31338833174537)) (node (lf 100949364644900102929465358) (lf 860288693024784392) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 138555110105330) (lf 9003056017858387312648) (lf 138555110105330) (lf 138555110105330))) (node (node (lf 9731956875) (lf 138551552344088) (lf 891810588123512882) (lf 9731956875)) (node (lf 35737416572945) (lf 1117015860944044056) (lf 35737416572945) (lf 35737416572945)) (node (lf 51133398278219) (lf 891817740586237988) (lf 51133398278219) (lf 51133398278219)) (node (lf 114852675792889672658419804) (lf 945832893065330700) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 5838921751) (lf 981891933365026870) (lf 1044942872938086468) (lf 5838921751)) (node (lf 8120705081) (lf 8265006128515753967656) (lf 8120705081) (lf 8120705081)) (node (lf 843877) (lf 107764958199876) (lf 843877) (lf 843877)) (node (lf 3326217) (lf 882786896194338836) (lf 3326217) (lf 3326217))) (node (node (lf 1319063) (lf 1008885487810838544) (lf 1319063) (lf 1319063)) (node (lf 1630403) (lf 7896071256936496496698) (lf 1630403) (lf 1630403)) (node (lf 16040943787) (lf 666607518889443336) (lf 16040943787) (lf 16040943787)) (node (lf 3547567) (lf 828752496758816804) (lf 3547567) (lf 3547567)))) (node (node (node (lf 22541129293831) (lf 3539327) (lf 97863783039024) (lf 22541129293831)) (node (lf 101716168335497) (lf 837761893560287256) (lf 101716168335497) (lf 101716168335497)) (node (lf 5436465169) (lf 666609717040283660) (lf 5436465169) (lf 5436465169)) (node (lf 16577781975) (lf 7231862344203410636812) (lf 16577781975) (lf 16577781975))) (node (node (lf 44531361882121) (lf 783718705078321192) (lf 1098976173398786098) (lf 44531361882121)) (node (lf 1089973376418857106) (lf 8264925057125391384604) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 1810525) (lf 860285396771553322) (lf 1810525) (lf 1810525)) (node (lf 1056879) (lf 6567779561946705330196) (lf 1056879) (lf 1056879))) (node (node (lf 3959660571) (lf 927848738507571264) (lf 8560280153176907939914) (lf 3959660571)) (node (lf 136352328261800) (lf 9298140890235679752232) (lf 136352328261800) (lf 136352328261800)) (node (lf 1925283) (lf 1044946171204460618) (lf 1925283) (lf 1925283)) (node (lf 3473693) (lf 945837291111841812) (lf 3473693) (lf 3473693))) (node (node (lf 6509830169) (lf 6715371526736136437776) (lf 6509830169) (lf 6509830169)) (node (lf 14430036103) (lf 1116998268757901376) (lf 14430036103) (lf 14430036103)) (node (lf 16040911055) (lf 7453232278088559411208) (lf 16040911055) (lf 16040911055)) (node (lf 3539279) (lf 8560199067492894195748) (lf 3539279) (lf 3539279))))) (node (node (node (node (lf 1204363) (lf 3473761) (lf 990883183661023270) (lf 1204363)) (node (lf 10773348921001831055364) (lf 8264961079325340647440) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 1053955576127045770) (lf 981902372551442516) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 7852679219) (lf 801715507710803976) (lf 7852679219) (lf 7852679219))) (node (node (lf 9597722763) (lf 1008895936393117712) (lf 111056043720752) (lf 9597722763)) (node (lf 12550758539) (lf 1116992771199516696) (lf 12550758539) (lf 12550758539)) (node (lf 1089990970752647314) (lf 122604942622732) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 17249018101) (lf 76973062094860) (lf 17249018101) (lf 17249018101))) (node (node (lf 5570453523) (lf 1135014319756378152) (lf 9002956965054864048184) (lf 5570453523)) (node (lf 93696104730989123407855638) (lf 8043744272225569259548) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 8389369885) (lf 134153237332016) (lf 8389369885) (lf 8389369885)) (node (lf 8658067577) (lf 801722100888240148) (lf 8658067577) (lf 8658067577))) (node (node (lf 86322065875085) (lf 123156241842260) (lf 9003056058540317540434) (lf 86322065875085)) (node (lf 1581213) (lf 9150449847353957941294) (lf 1581213) (lf 1581213)) (node (lf 15369543845) (lf 127550597431391) (lf 15369543845) (lf 15369543845)) (node (lf 3244331) (lf 8560036937906308562980) (lf 3244331) (lf 3244331)))) (node (node (node (lf 4630814725) (lf 3457393) (lf 882796793678037030) (lf 4630814725)) (node (lf 8486322024707362447522) (lf 7896134284241535614992) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 7315628113) (lf 9298276029010826690656) (lf 7315628113) (lf 7315628113)) (node (lf 8389566579) (lf 909801898767892488) (lf 8389566579) (lf 8389566579))) (node (node (lf 10537246859) (lf 107215269134360) (lf 1099005860212703280) (lf 10537246859)) (node (lf 131403384938639) (lf 1117005965339246616) (lf 131403384938639) (lf 131403384938639)) (node (lf 14430134471) (lf 990896931314827284) (lf 14430134471) (lf 14430134471)) (node (lf 16980599027) (lf 7748515293456293724172) (lf 16980599027) (lf 16980599027))) (node (node (lf 5704491029) (lf 1008913530592428078) (lf 945863679390908484) (lf 5704491029)) (node (lf 1515577) (lf 7896026211044618059816) (lf 1515577) (lf 1515577)) (node (lf 1827035) (lf 1044940129259290680) (lf 1827035) (lf 1827035)) (node (lf 3162371) (lf 8117369114535909539860) (lf 3162371) (lf 3162371))) (node (node (lf 270363) (lf 1135030264486920288) (lf 270363) (lf 270363)) (node (lf 11806492703664705568800) (lf 8265006136212335362102) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 13282196222757368004648) (lf 630578721870413832) (lf 13282196222757368004648) (lf 13282196222757368004648)) (node (lf 3359035) (lf 1098968476816900132) (lf 3359035) (lf 3359035)))) (node (node (node (lf 4765048839) (lf 3375485) (lf 801734197529428010) (lf 4765048839)) (node (lf 26940786647049) (lf 783712100156669976) (lf 26940786647049) (lf 26940786647049)) (node (lf 131405532717199) (lf 891787499385962504) (lf 131405532717199) (lf 131405532717199)) (node (lf 2023543) (lf 6567707499954620760076) (lf 2023543) (lf 2023543))) (node (node (lf 11745222795) (lf 878297595318222876) (lf 8560199075189475590194) (lf 11745222795)) (node (lf 11215908654132681310224) (lf 6862945485923151052828) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 138003542139091) (lf 990896932388569124) (lf 138003542139091) (lf 138003542139091)) (node (lf 14020088513050675347548) (lf 1098955282677628940) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 14429642887) (lf 1116999922186387510) (lf 990900775847329862) (lf 14429642887)) (node (lf 35737953443865) (lf 7896134297435675148328) (lf 35737953443865) (lf 35737953443865)) (node (lf 106994141370981130044981282) (lf 108864469598278) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3457297) (lf 882786898073387028) (lf 3457297) (lf 3457297))) (node (node (lf 1269903) (lf 6420169578360718196752) (lf 1269903) (lf 1269903)) (node (lf 6778691653) (lf 8043744288718243676218) (lf 6778691653) (lf 6778691653)) (node (lf 1126030764498567338) (lf 6567779555349635563528) (lf 1126030764498567338) (lf 1126030764498567338)) (node (lf 3293509) (lf 9002839860469435924516) (lf 3293509) (lf 3293509)))) (node (node (node (lf 9740061023700435124228) (lf 756694357259911184) (lf 101160438923312) (lf 9740061023700435124228)) (node (lf 128105521160357) (lf 1008898681950502936) (lf 128105521160357) (lf 128105521160357)) (node (lf 6510223377) (lf 105012756086796) (lf 6510223377) (lf 6510223377)) (node (lf 2039929) (lf 738667311950757900) (lf 2039929) (lf 2039929))) (node (node (lf 82209907356971112272592904) (lf 864783491727163427) (lf 7748515317645549535288) (lf 82209907356971112272592904)) (node (lf 7852204083) (lf 819740899725983772) (lf 7852204083) (lf 7852204083)) (node (lf 53332555816989) (lf 105014769844266) (lf 53332555816989) (lf 53332555816989)) (node (lf 1007711) (lf 7453223277486374420500) (lf 1007711) (lf 1007711))) (node (node (lf 10537361555) (lf 1008911880586788928) (lf 9003056054142271029322) (lf 10537361555)) (node (lf 67623924883483) (lf 6863008546213539004462) (lf 67623924883483) (lf 67623924883483)) (node (lf 1876069) (lf 115455096930384) (lf 1876069) (lf 1876069)) (node (lf 3408159) (lf 1098959680724140052) (lf 3408159) (lf 3408159))) (node (node (lf 10805813393) (lf 756683907872915472) (lf 10805813393) (lf 10805813393)) (node (lf 13356277897) (lf 9150548936441364922432) (lf 13356277897) (lf 13356277897)) (node (lf 7449976937) (lf 747672312182259720) (lf 7449976937) (lf 7449976937)) (node (lf 3391829) (lf 990882084149657636) (lf 3391829) (lf 3391829)))))))
set_option maxRecDepth 524288 in
private def p36497 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x79a978c06f0b6e0fea977c0e301be00a2976d25b25a50f8e1e683e2a5d714d4398854aa0771cc4288813b25a6496c973449d87b6127278ad2eb1e2a12cc81d52eb8956129c78952e98a224b0a973c1ef25cb05dc0cb514989564522971c4b30956452a970c18b01ae079a96fc7290a724b5c241880d101e21b44318819100a152c0e084baa5bb1ca428892d325b707c496cc825032e1dee3eb877aa58707f496152d782fa1af424184d8a00f401c7f28efb094a3f9a2a7c5350a9d4b5640e885190a62142969c53503e214442a54905a5a622b41b18904a5a70d941b088bea5a316bc2e74ed5885e112476a52cf9f164554254919aa59b1c2438786f0893b18cc24e50539e2e414c2549040a597425479984a921691276098849ca593246c46a807b11494b1e05b89d8a58b246c4c2835f11a94b0e29a87310a96489c1e052c1808a019404a52bf8ba202642af8295105a1e8e3e487a2a57b014c1f252bb824e127a95cc015003a025295bc01901294ad62da85b30e394ace16a8b9ea5630f6c093849ca00f401c78184a11e09401e25784a9200d4abe1ed849ca55b169402e85bf010220cc3aac8170ea944c6898913d08a6451a955c2170b5e08fa954c0d1056d4a9e38f86430db54a960ff80c502250b1e1db82c6a54716142df52a185864a6e2fc85f50af90f2639e83c89d9f3b3c94d8ec1085e3b9a94dcecf253610b4762529f8b0a0f8a94ec21504e20ce4122529b88663b3e7698ecf088a3aea94cd2991c0e03dc748529981f203ec6d94e8984da094c74452979bfe384412a8e54a52b1c8436d5293a036096c8485291886a10c48a9528f8422027414b47df902e1f7a946c59f00a60892945c6ef0cad392e7258e53094e38d2944c56b0ada1b428e7c5b7239d4a1e09f8196a50b17bc1d782d501a20ad2941c0db02254a0639283bea4ff14d4396847f0a9949f62cc8feaa4f7495c399871ca4f3081c92946a98d321aa438e4117813a0a52088c11703b2044293bc215009e089293ac2cf05b22832939c0dd021d49c693885910b1a456a938cfeb0b123fb27ccc25f04a63e62937cfaf049a406a936d26d228a163c8ca526d8b12162c8a3431f875a0c7a3a9c7530fb549ae019802d1d79488e1d49222a4d30f5c03580e707f5499e19191cea4cb00a48e982ed0671498e052841ca4c315048ea802902fe079a3d2c86d0f49497e77a824d1e19497629a854d032a496e40d925990c61dca3f1c7e30fdd495e36086bf0af94956102925381b60452928cfb5203a0934705524f8baa17f2120c21704814936052841ea39f085c8e7524ba15e10bc84f524987621cec1b483c8a48f491c8a292372265491e9238431085e3b72923d17108923b32922c5d9083e106c01086c70af9490e12690029c7b38c4723842f1c7949061d883c8a47f165435185cea47b0724081523b840a045a91cc17909b548de21b842f1d7948d62f782cf0c2d119e2a180e708cd48ce0528420a46338c472384491b7148be9179145088e3b72917c44508963af2916ced9231a11248a0522b81b60442914c53503fa488c2a692278fa620864118820a44b081408a522383fa0f0a910c6bd02fa0e1290fc63302620bd290ec0db2437081408652198c4615f43368658a42f16a402f83f0a42b0934909c21f242301fc907c7890ea721743a9520d8fb220bc1f186470b7d482e401886d0ec94826133821ea40f098410f52058cf6058419c52038af215941f252018d221a7438e51ff82aa19840b7868d23fb1db44118856a3f707640eb82c70e2a0cea8fcc3ad02a6198c190868d0f6a21b442651f78d8613c20a5c14b028b00440a251f58d2e1a9c38e47fd87b21ff28f5c5af04f20ca40368242a3d31e440a047fd8bba02bc20f4791824604840f340078b4e001c2df91eb0f2103ce07880f30ffa0aac8f444678bf6119a8f9c3b7058947c62a185fb08d5471610d91c48f33150c233474b8e961e628f7c7970fd3205c3f447fd81e61ff4018802d1cf11f8e43688388e831d043f14007800e00042d3822aa3db1f8c8f5c85b105d47961ea91e4a3d300c47da479b90b61e6a8f3c433211d1ff607891e70b3e0f5401583e48e8b1d143fe48318b4a0fba3a1c7431061156e2df855b0c991f963a187e4a3cf00cc0168e928f2721743c951e58b360f92160c3b70581478e3c9885d0f3947863938688a3bf216c3c8479f90961e7a8eec5a70b7d476e0938148a3b3041c8ebc81f0ebf21043af51d582b6057c01451d382ba056401451d18d86060c27851cf80de090a3a7c7bf10da217a1e0c3a907811d362f784790e5a14dc06881fb0a9a206440f874f0e9a20343af883f09b6040c21b8614a39b049417a465d810e023401446578cba159432b4b43a39a0d5c1a08353168547368e68bc106862d628e6c34706b62cea8e5d1cb239a0d741a38a96a39b472c5e083451569472e1ab834106aa2a7a8e4c60b0c0e44928e3c4451c854716092862905e9470e8e1910d089243ea8e1c437086244128e0c32306e1087e106821ea37f085c2b682eb048946f68da889305aa24aa8ddc125005215e417b51b985a646de16e8a0aa36b0b4c16e8882a36701a403681e6a3630b4c16e8a14a35f01341f251ad809205228d5d1ab235a00b40188e5aa35b46ac6e180371b5146ae0178035007636aa8d4c1fd077d) (ReplayFast.packedGroup 6 0x4db6397936ca72f07249bc53958f1e1f829c9d1d70a9d4e4635e841309b54e3e04680c302214e361df938ba65a05ba9c4d1d306754e1e36784f4a70b04ec0b55383818602f401453818a6213ca9bfc2ab04fa48ea9bec47f05ba4cf299cc5ed26714dee02480c8a6f30f049a3810285df1b24177537781b20452177c18505de0e429bac5ef05a64db29b9c0db26e30a648f9536f812649e29b6d34d26d7211430a53698bca1c8428f81790d6e104c36e935309b54d9e3ba876902d521a636e877b8ef621a23bbc1990eee040a9b2c17d09b54d8e06d92a4a6c30194120531fa63e153291ed23d03314d7e2d78240a6bb05540b7535b8406149c2aa5359830613ca9abc1df021d4d5635b84daa6a71f244335351831a1b3c27946f787e6119230cc13b032d184e30c86f70c254d3e0f8854ca69b07bc9a45343a6864d2e3e988210a9d4d2639783c0a68f1d843e9534581b647ca9a1c73107814d060228224a67f496c0cc533d8e620f0499dd2270a994ce60698456a66f05dc0cc533588763a4a999c19924b61532422c7d510894cc602292f2a65f49643b3532d8eda1f4a995c5ed0c2d4ca64108842a64f1fbc3ad53258bf647ca991c1050ec6185a3bbc75f0eed4c863a287dc89b31adc26c531f8dba4c76423881aa63749fc98cd1d702094c5e12d8fba87930ec41e453158fa6208497553138fbe1e0a988c7a30f094c3e02792f38b320892748d08520f6112474852e18e92206296fc20124814b5e030806303cd4b163a38782a3b311fc8ec927ea57f074c41652a9820618543b1c76310894a8600b8094a53f1c8c28b930aa53b129c79152918f8a1c8c28b882126154a061c387c7104949d63df8384a4df04c431982f6a4cb003400c8148a4bb211c37052458162044291cc6db0b121b72906c58f241948de1db92f2a45b084495f5229a53a090290ac3b524c9156e2c1855a8e9b13ec3a642c5842e0b12903c66125bd47ee1db92a0a3f307c492e51bb806248527cccf9924dd152e394854aa3530ea4914490586a247e243bd22f245921d610d91ba90e714fc97048718a6e4b5a436c4372521218e019929e90c3241496243e587b20f9242ec3af2551216e16d927490a70ea494041178ba6045a425c537247121060ed91fa90630f3c4184823885248da40bc3d9248920562c3920687870ea41e142b5875e0ad2149c21105250a5e1088296852b084414a454d8a6a15321f5c3cf07d50fc61e783f086430eb4190422d841e08b2115c20f045508a61078228856f0ebc15b431d875a0c721c1c3ab07050a4610882908faf0ea48d443bf87520efa1dec3a907790eee1d483ba891b0f4c24643ed879e0fb21f7c3cf07dd12261e9848889230f4c248448b87a6122a26dc53709b5115e29d84568f031f5c3c047d58fae1f523e3c7d70f8d1ef63eb87bc8f671f5c3d9476f8fae1dba3b1c7d70ec5074e41181d28ef3208c3bc47f590461fd23e4c82310291d8641187608edb208c3b6400b8f92002a3c7c7c90f1d1d5e3e487568e8f205c3a3483f908220fa3f9c8410fe5200642988008f63214c3d8480790a6201a423c86310c1203e431880e8fff218c3ff47ed90c61fb23e0c8630f811ebe43187ae905321b4414474990da1d22406c86d1019200e43688028fdf21b43f747bf90da1efa3dac86d0f6920de41b88468f57212c3d547a990ba1ea2413c85b104d1cfe42d873e8ff3216c3fc470590e61c12437c8770e0921ae4378704905b21d4382482b90e21c12414c86b0e09157e414855e904f209c2af4785905a157a3c1c82b0abd074e3c181d28f031e140e9477d8f02074a3a4c77d03a5002e3a4800a8e8f1d1c005473f8e7e002a3b9c1f10a6a153440d88630ee605dc0cb88610d721b6c40c886d0f7e0c141c2530d80a24c1a1c0c3ab07010e161d58384870f0eac1c344d98a6e136225dc539097512f629c84bc88b314ec22c448f87a6123a985c5350a95151e29a85468a9314d42a452eb83fa4baa8fbc53f23ed4b0613992c0879308241e451af87aa46ba95ec3d525794aee1ed92baa4fb165c93e52678b6e499a93fc1fb24fd488e3989222a51f174c9475283840a4a0a931c3d924c548ce1ec9232a4430eac910524d87b2493290bc3cf242d480e0269202a3a314948e842c3876e0b0a164c3b70591089610a822488d7150c235530987b246ba276c53f09d94c1e1ea83e488470f64211441d87b2107220dc3d90835473610d91cc88cb150c23244638a86118a234c54308d10cde1da833686770ed419d433d876a0cf224cc3db09310e461d983908487085c121423f842e08fa122c21704890bc610d82f085eb086c17a449b87b6126a11ec217047913262a084c8866b0ed419a4339876a0ce217cc21b05f10bce10d82f285ef086c17b42a384320a8a1fdc3d707f5107e1ec841e88430f64210449f87b6127a27ac53f09e913c629f84f089df14fc27744f38a7e13ca2aac53d0aa94bc61eb92f0a60b167493b528d842a4a3290fc21b243d48161da9204a3d7085c8f5530380a24792980c11500d2090297fc16b25fb20743b4c8530ed10b1611e82430b660b1297dc2c101c6036c04a477f8efe074a97cc03d07c54bde2b686549017208c40547b990a61ee2829c23d047e00342b0822490931f7c4244f159e2a414a97ac5b50b5e1aba979c71d057e)) (q (ReplayFast.packedGroup 6 0x349c6b48da11a6e339c6d28d01079e169410980310ba2087c3c38741104e0fc431084b9255e364a693c3b3076a0be41db82a329a2349c6688d3319ee34d41e785a5041a00c42e8821f0f0e1d0441383f10c3a34b2a68d4d106063382a68c303299f338c3018cda98e331c4627830318a94f9e9f385bea41f17444134d5f84e249da694c011260d33663778652997303d407b8d0e8137026c63d4cb58e8a1f9a3a6c17d0d7a1d32631c0f52425046e907821e81373364a66871b03ca0ed41db92bd260e0034007801100560144023804d047a0914123856b0ada168c2e2809b08d2107a04dc3b3076a0be4a678cb507a2026c65c8c631abe336c02e83b3076a0be41068d290e821cfc1f8811d023634b625c92af1a5934a63c3821f0602161c6994cd9a99a0ecc38d81e5076a0edc23492bd260e0034007801100a20134122856b0ada107c17c94cf085632d665a8cd9060234a2a67cc7519020c0463c54cd876a0edca65c5b700de0912a64c0170191531e0da80c8a98b165c98654c38b4a0faa67ac4dd246533ce26e852899e3166c8d74ced8c4e194a666c3b3076a04c431982f8994f165c8d74c7b99e6329c66682ab18f6110c6784ceb8c520bca653cca719d60bec676830319ea53061da83b1297f1a941b854bd8c4e52ee2ca8658a97306dc8d654b78b4a52d602e83f0a967169495154b1897e4ac2a57c621023e1232a56c127028d52ae2cd94a4994f0ecc1da82f3282218a4653830d19e952a61d983b505e60bc42b294a780220892a52c047260d528e38683b50e2e0ec41b786aea9430114a4fc59d044952761da83b72937019411e542b8bde50aaa4cc3ab0d7220a2a4bc7b50f95525639781f905ba4de2a49c219042e0b0a24bc4970991524624184130a0245d2316c6310c59523e35c86dca91b3d2488b830d1fad4fae01492ef27d51d3616a874ca91702dc0f68198a913081c2aa5487a3e60b1c14e82330af94ece06a93b2a90b19840aa84bca83307ec06994190a9d520e0c686cf09e15036391940ca903035c06c8028a68f4d1c1e1547f82ee51f635c8384a7f708249fd547b89f6104c236916ca8f307ec23a93cc8cd319a40ab8320a8ef0814a3ac36d28c551ce28b8198a8e3055433084baa8df147c434546d85524a0aa35cadb10d22aa2a34d0bd1caa097c808546784c63eeaa32c59307c54c7698e86e0a8c71cec9204e299c52518c7ed825f2105518e13682671f5938a67038e2904c2378299fc1f102f213fc99f930aa8af0d44a2b528182ee07c49d286b9250151861a881530cc60c82995c5bd2655517e0b084c8a8bb13f4538545b83ee05baa2cc6610d11515e0a99452825f3b3c4369137089245e2095c12f0256079aa2ac5130a2a143458e54538e524e660fb9398a8a307d4392944f86aa0efaa26c5230aa9512e11782c8a893512423f84771835512652b8473148521262fd80e708d11936424864ca803055ca00544783561e42a22c7c10f99510e35e9364a88311f423c8a56a87f18a432c543d82f2141494353ab83da1c8405b93aaa47b07b43b08779247950ee05b81ed08f64e94a1cd1d702051eee0ab866903a61eec18f539381c608e416352e183f64e4c08240f18a6a0554970854e81df05dc1d581ed01e2064c07780f50efa1da40b340f18eea1dc43b4874901e2059aa0ed41d030e0bc2a1bc05b0459500e2fd9402a86b192c8d25433858250c60f1833ca83b487ca0e82f2a85f04e40f58196a53f07c494f542d8d6e1b72a15c2d50c2950a616a8af8a84f1db43dd4b1b827a2c6aa12d3670339508e17193f38d7205dc1c293f3032d50862f2931ea83f1c8c3b9541d8c6213c2a0dc1590669506622b94178fe6207aa0ac2e30709504e28781f7281950260ab9408a8230494178540f8c96143c35c9295263a49faa06d30b28174c7436d54098a720eac33482e3063e1ef4437531f8e464c7aa03d2ef058d50161ed83d909dd500e07382c6a80319a418f53ff8c9604fc7c5532fa65e064a3fbc7810fed4ff60c381e6a7f71cf42aa53f98e0e1c2c27993f783be1e629f2c36724821c2438593e4a7eb1dec0cc53f38ef21f12434c1770d7221a40cc53f18ed21df29f7c26f0c2d4fb63bd86da8ee7145c3b953eb853647ca9f4c1df09e54f9e3a1855ea7c708bc16182c10e2a4f8a9f2c22f058e4f8e0f1833aa64b039c99253e18e8e1e8296bd2d701294f7e0ef8114a7bb1da43e783c2a77b07c409d93bd25a54f6e92c8198a67b07f499e524ba496422a9ecc5630ae61962993d32708ad4f5e7be9195096612ac8a291872406132c24c4195827606529eac80f10354f4e1e093d183324f3e3bc87d2a79b034c0815395a72a0f8a9d5c5e527554d6e39a935aa79701cc2074181900620642a7417f82fe060432e53c983fe0314049810ca78f030493053c582fe060401453c38c4e4ac29e0c80f0fe14efe2a793bda5fa05c29ddc59b0cb14ee674d8e93085a3a529dbc6730e394ed620993b38be2115a316c62d0e394ec62f882b4a75f16fc9d6c7430f1110d69d68447086a42229d6d08f0862428a9d5c0d10bde4aa29d4c72507814c9e9938102a74f03441688102a74b145c391854ca747207c41f875f10321e9416d80d10bde48d442e825b02094e860bb86b9070d4e7e39283c1273b1b749cdc8470f994e662a792fd02dd) (q (ReplayFast.packedGroup 6 0x32b618b8c8298eb329440a8c75194a32c440a8cac9a5f1cac668c3bf197f33443444cad997e32b2664c84d0d1932b66648cac997f36748e28d2f1a6e32fa658cca5102a348c1808cb098eb32041808c74a54710bc64d528f8d4a4a2a69bc445198932b6656830d1a6d332618183011991471666283011a69368618b8d409ab7047c6ad4d2f860211146974d9d87660ec40dd8d658dde0e9a6adc621091d34f616a822a9a5b1a9432c4ce78d4a195a66fc72b0d120f0c668c7d510b132f639583c2994b205466a8cd118f233846528c79197a337a670c1b50295337e1828ce6997b0ecc1d88ce319be0e9c3778cbc99bf338c0dd8cbd888a337a64bc5631a59318e3a980808e971d2c3f04c6182ca29d240ac81518c6318466a4c639a02318c1558ca098c731ec631830b192d318e63d8c63192f0aac63a4c6387660ed417882f30ae60edc00f82a30c3652a465e8c63192e335e1558c84992f12cc15583cd0136083c6418c7d04fa09fc2e88c4b192e218c2d39312997b0aac64d4c67a3be08aa631cc630b1e16246ab4c6399ae162c6808da4902b0b8440a85930b22319a40acc6318f6205465e8ce1061a34046d04ce199c20c343568d3c99c333841868d3c9a87004400f80c89a7b0ecc1da83071a7933861da83b106e133363aa8080997b333465e8d011992129c654803f013609246704d3d99d6350a69cc3b50762344635683749a030ecc1da8cea99af0b846334c7b87660ed4a0848278bca4aa240ac3b3076a50446318ccd07660ed44138cbd102a129c6758cc8902b00fc1f187e10f1e2054654482798c600fc04d85a707660ed41db830d05e20bcc00f861b0ae618a41518d01104e205468f4827879a026c1078787104e17446d24c6385c20ecc1da941118ce0c346584c4f989e00cc0168c84989f316401c8c4a87e30b5416e8a888427189c957409b98f60ed41db809b04264aac13a827b07e234e466b8c63007e00cc6274c63876a0edc2d7824500320034955827518c634440a44c63876a0edc2d782450032015c00692ab048e09ec2c982fb1a1a31546818149036a318c6404cd79a72335c1f883b5076e4aac13a8cd51ab6471417d8d229a730fc469c830705f634346564cd98b2a336269cc3b5076e4aac13a8d3919493366350862719b134e617e8d0d19a1335e1f883b5076e4aac123827b04ea533469c8d3d0b1e0c2466b8c4f194a00cc0b284b31b261d4c1f14d3987e20ed41db92ab04ea34e469ec30919a934e61da83b70b5e091400b8057001a4aac123827b04ea34e469e84ad0612337a69ec58f1a7a223c07594c70612333c07a8c789a7b0c246274d39876a0edc2d78245003200344184d0b807e33869ca821e911f00cc1f1875300fd20c60dc814887e30ed41db92ab04f234e41da83b7255609e4682827b18ae09d4669803f048e16bc12280570b26087c3c6875500fe03ec69e4213813631ec1f88d9d042653741388830910b1fa43c148338ba64c449474213842e0ed41db821320a5105613780330fc21f6c3ab874301020d44951421399c2536410984150556312a20ac44918d9084ea668d9d0426342c3028d64842734341238ce11b3a5364a6d94d703ca076c1da83b10426340c155810d1902105407a88850682223a109d4d929ae367412394db04260aac20ac833076a0ec4a70805d0b4a00cc1e683b5076e52cc956882f02ca1d0463a83ef028e114408c801f00321cfc12284150ad6107c64448338b4a0ed41d888332546538633f91ca9067017401983cd105e20cc3aa8d9300fe059407a80b319521cfc08c8146a9b353646ce54df805a3612a6ec217076a0edc82954db876a0edc00682210479536668386051aad20c64188d409b3b36746a984490556325aa6bd4d71aa6162c6ce54d78b0216146ab4ce184e652721f8c09b07e233842c3858519a933866a9859319c10fc604d83f118f51df63dc877c90131fcc40454d582aa5164a69d1fd02d5534616e82d51731533e26e8498a64f00340a34d9380ba02026c2c0f500fd34b62b986549a2306e40da8cdf088e31e266dc00d0032051a1f8c3f11a1a336c6888ce1060634ca688cd1118c331846714d119a1a0c0c6884cdb99aa0c0c6914c618876336a2f0c5e1104d0fc61f88d2d18c135a602e8165010134b66868d119a6a18146814d0d87660ed41db8c6985e60bc42b680190489319e1d983b51ab633ac6914c6187660ed46d08ceb1a650fc61f88c5198a2354a62ec1bb019131466ce843b1b090fc66b494cf07e23164a4e82770b470bec69c43f187e231b4a4e827705f635021f8c42f07e234342d185d118a2527413b82fb19f1168e21783f10b46186c31083b5076e31746338445089231a46968c4a98bb0ed41db8065048a15ac3028d11088a112468a8cf518fd20c63028d048b4710bc01f83cd0b46084c2af87850fca1e3c4188247043d20c6a6683b5076e08f411f949d00ae005c2b58c5d18c2107c22888308b4753341da83b70b461694122806518b935a603994cd081d34b626e80a5093e108400c856b0489349e019843b089210bc02e87870f1a1d043aa8831010201fc0f980d30c0a17fc9934d0d87660edc638c5dd015e0a8a1f8c6051a19026e63d94cd07660ed41db809b0ac215fc2b185650b3e165c2cd823f048a091c02b80170032019415182f918e2) (ReplayFast.packedGroup 6 0x5c40e0816cac2304fc96e560f838e065a188c2e10621583628b93a524b60672b05c6050d0d49a697892690581582613582511f3d581e3958fc4ac0b58141ae834713915816510834513b1580e1ae8a88ac034724affd1150c0a444a9c6c72d267d3fc603682429bb709a41288dda9f8b07d49c64efd9fe23bf41828fc4ab3f567c7f5843d1cfd57f628b95b2abf706341c855f980de0902afbcddb04aa37a2afac6a506ed573603695ccabe71ebc3db55f19b9237b2a30c72b03ea5182af7c1f52a0957b6321945d0a9d57ae1c582f6abcf07dc33181530e52579a3d9c7b310b1579e2a7881d0ed21ee442895e6abd3464c3029194abcf563c0b583050d1157963029144abc7052caeed5df2bb957867ae95811f1d577e30586071f1957767be86051ef5576e09e8a30862704f43238312abb31c7c3218688abaf1ca40fb854eabab401417f8fc8aba73e847788f95860a3e529dac74b276957463aa87a0ab9f054c9cc422ba3c608aa3f4c7970fd2485aae6c3290485572e35285a0ab8b572c30395c4ab9740443059002ab9310dc22b55c789a20dc2ae2c6052001525e02e888ea8c35184a4b83beab6b081c2b1856124f256d2ae1c02f1bc554161df95050f9d57060fa95aeab7f4bfc2a755bd8a9e04f497f55bb82d6071c0c955b983fa56baadbc1e3021956d608a80dd0bf956ce97595b1a44e1f5aad7c73126961f5aad6c205248156ae09c942583d6509294bc26d252d56a6a88854eab4b56942a755a78cc61a32ad2c81d0cc6541241ec8511079568e06d82c0ab43207c41f860eab3f10ec2218e76ab3b456c8c084311ddd5516019805b2a46551403f4d3d80b61f643f091df0eae34f2906c5650ac20c8c9ca801905f120ce1e6920c87a30f4441953eba9264faaa43d29b290d1eee29c87baa77f07dc9df40f183ee03c29bcc1f926f148562bc9214a9db1c7ca76541988ea5062a39c1f128e5504e3919412a75711f49d553758e5e4dd29ffc51d27fd50e60fd9438aac313fcab053b58b0a4be206ac0d527694e460be9390a74f07e49d3537d83f64df2829c21520a5152e29a854aab070574ac1531384b64c4a6cec03f1b39125e3398496a89b080ca2653a983de4ea29d2c1f12749218e1e68862822f084408b47d78e621f5a8e8c53f23a1566e0ea81df0225410e2d285a720855666714825d04d637a2acbc0990ba20a52acac4dd084120c60278830ab27010c0a355918b5616b438e558f8cc60c7aac6c0a3013e47caac5c72d0bca4c7494f5589830613c2ac3c307061637b2ac2c1dd03ae06f2ac1c2350675519e134826f28cd560625684b31f0d55feabf8301061a43a2abfcf7f06063ceaabed57d06060c047b4557d9e720c3486d557baaf643d41868f40aaf70c0c1808f8ea6630a0499855798c5a0bdaabbc54301ba079aabac1f502d5232610b83d70b6e495a463c8c7119215f2ab9c1ef03f207d44e1557183fa07d456b4c358a6a14e461a4b1b963629baab7d56f027e04e4556556f94ca04f4583556d85c60c42ab5cf791ffe0c348c755698be615f2a1cc2d501a211fca1c927ea3531cc48d4445981a611dc2f68458aacf02b42728420aacb1c2c38886f0a7fb14fc9fe556389f649faab0c1790331557e0f88196833307c40cc555d83de4cdaaadc34d06962b5aaacc72928b1555e97582d9104a1f549114d299a52126a0c0c72903ee0604a38555585b60412aa9c6290ca953cea798b18aaa35164401884caa9f1ca499f554d836e052a5b0c46f16c134b62ce8d2caa971fa43c64d69805e35a2904c0312411473619191ccaa931a94269554784e24a32aa2d1df0ea1550e0929541836a46b2a9fc7570fd554f619182f2aa7706e40a55539824a20c28ecc1fb23b1483e1088581241d54de1d2814aaa6b0d54a99c16b2a634cb41df552f803e05028ddc05b237554b6188952b8f621f0aa94c12502814af62cf92bcaa4f0b545c6552580864adc0a355238b4e016c12d822aa413161c90455218b0e087aa8fc3d3094e218a98ac1fd0e624c541e147f78fee115aa8ed3290c29546e3149519824a0bdaa8bc27d2681545629f854324c5544e02f85a907dd544696a868caa1f4bfc985550d86ca47fa694c5651a51542e5fc82d3175954261bc83a6aa0f18a417b550590a21a32a81d39b0db1540619e837095ab01440a34a6b94d65404568851715a9540627f850b15b14ec606a93b08a7b14f429f94ff8a520e9429554fda9f21532a7dc72d08fe49fca7cd3290c2d53de39783bca9eb046c04253d3856208aa69ecd3d00fd4e5e28f847d016e07b439082dd272e4f4aa79cb1d09fa2c5a9dcc435277153c6289868925aa4c2aa77c217042a0a1aa76c5350a1e19042a5945da5aa1a22535ca6b28ba29b29abc1d526ad53ae19191bf05e953a602f822aa9cf16bc9ca54db8f820e126e4cdc906060c146e14dc99b920c346ef4047a9b6014402384071baa373c3058dc6a9cb1b0c27654e38ada090aa6dc407008e014ca6d830d1bd6110c6f254e18ad60902a6ec5dd0841536e0238e591cae180c72454d9a75a087aa6bc26d1f7d533629481830a61531e29485312953060c27a545f8b4a01741f753958646090a989c5a7286d4ab62d285bea5530c8c17a51c58cf6517a6cec037006236d26b2c249043d34de1d983b103723592658c4dd2575)))) (q (q (ReplayFast.packedGroup 6 0x2bacb688af0acb71c9c0f5965b25ba04ec5c386472e19596e5d4965b17055cbe09d851b28495cb60aa866106ba5b1ab33c71f2ccd58c6237841322e1213eb679631109d5a2e9b78a808f670cfc323813f2ada1eccb45572b8e3e07ac09d96b78c825c323d7c1532d6e5cac4f189e92b1e191c09e87b70f5e55b29c2c1eb27095caeb5b82e313c5534e0f594d2ad6f07ac0a9866302725b1c0b58a270eca0b8cb5b52ff8a2a47e2190c1f106414b7697f81c725b95ca6191966ca5bb04ec96e5727917e0d444a65511ad0e1984a8854338432085c10d94329bf337e412f8f9aae4b07bc1df5723842e0854142572190a21a2ab8fc1fb08ea153ab41c50f2b651eb60a9956d05c65a0c3d6571d8ada15cc2fe571b83ea1cac4298519197e1f34b8cc6fb108e4a9ab07c1392c1d5b9629d93910d7a5b92b07c1eb2c1e0efab8bc51b2e2b07d4a9983bf038e1f4c3bc9286ae2704ec0fa851d10a6583e3e787d30ed21de4b075711832e1dee3bd92a6ae1f054c077570d82a6198cb4652d98e620d5496c570b82ee1d22b84c339066e057412057078e465bdab78c72302725bc2b82c1e302295c0e0aa93f0a9a704e4a69570183c6044a65fc36328a2190c65f56ffa412552ca5b56ab8a3a5aaab68c1f72da15bf638f81f12dd15bee2ba85fcadf305dc94356f783ee04f4287950ead1f1794b47542782720b8c0b594272b1d5bd609d968cacb707dc0a987272bce04e4305965b02d55bce7c886071efd5bc628b96eaaddf192c35c9412ada3054cb6856ed842e086c19b52d5a5aa1a2ab75c1eb2616207440d876924b2583eb07816aadd3145c3219692adcf1ae442f86daadcb203c43556e38a8a134ab70c5ab0b9d5b7e28e93f2adbb024c14656db8e5a190428796cf0d161bec30286d6adb30544908c03124224822b6bc3672b594b660fb813925fe144496981c725b15b561a895e6aad317dcab456d386a25b1ab68c6632d8d5b3e38f86410d115b361aa9532ad970824a3a56c98c8e04fc05b8e6eaa6707d4a9956c7827a191cb4653e5a7ca4712a99c1392a655b16117836b05155b0e1a095b8a7cb086c1ed86330af921061b393e5045e2102adec1f72b793f367e695f0ad830d5cad952ff83ee04ec97f92d2830305540c09459095656fa664c80319915afe10c82172b4505c609e85bd0e4e191c0b8468f8c4e1962345c68f0dea1a2ab5ec6610d195666acc82691c515a9eb538ba0ad6b1c8cb5a56bb8d72190436d56b9824a20c2a2ec7290c8e1434a2e56b78f6a563ab5ac5130a8d5ace323864316d55ac635c949910be4a9ab57d427063d4f069c893c101a95ab627a81dd09915aae36d96a98ef6065ab53cb9f0c822e62b52c1551f895a8e321864b17555a860a98b3aad3f214442396678c86599ab4ec7b9063d5a6e32196949bfb09841248dfcad331c8c9cc56978e3e5144321925ca8bb51742a35631908e58c2ad2c1f12b495a5638f851303ee5a4ea0686fb29e14c069b09300ad2304f40b64f9f84da094c12f8f9eac631c7c3209630a6771cc40fa8513267651429acc52526b15a3e39486430a261a2437d86d6ad1b534c344568b867e0d9c3448663139159fe28a967ead1304e409e8af0ad0f1ca42a756838f6a5a0ab42c81d100212d2b41c7bf063a0ac41c15681a5fe1522b06c13903e6583407a955ea77b03d49de567f82720d7439496512b7d59f60f98139016e5832b3dc1610679557e09c93a50a2e207440d876924b205a40e3955ea0d3097c7835051a0d20ac4828531d8e52190c98e567982ae12ea98ec517263a4e92b3bc1f70a9e206c92c81392b7e4efc0e380f503254b6e96d854c967f054c0aa8b3eaceb08bc143567386d21abab38c1f703e6280ab37d25b26153f36136825f1f9955f658c95e715fd55eeabd8fcdaafa3f34809566daafe401478083051f9159ae02e94b72cd354fc03f55f19b9257c2b33c6d90df61a22b32cedb0d063b7ab31c177265d598609c816a9f9b0c141868fccacbf1c2c38a836d0d5d59763f494e8acb71db442b95a69c3b37a41818e1cacb304e458d564582ee591207fc75f01fd595e24184baab830d8cae05655869a569ab29d2590335586e39881fd2c3559460e391f8ac9f3fa412f8e36ac93592413682611bc959360a9958eac9713cc2768187255d5926800825f1c89591e26592f0ab631cc4ad8564582a64cbe09c932eac871cb42a7564182a605aab1fc72d0a8d55f6abd8f069dfb55f477e532f83d64cbc0b553338a2a4ccab1ec2892c760a32190c54d103a206c3dc92590642071c0cc563b845e0dc2b1cc52109e558de23c95b8ac6b198c1a8868cac671cb4ad0854eac63146437054f5806253d2b17c3f30bf94fc69f8816aaa6307d409c953102d958b609681e6a4bb49743e651c3a3863adc756842f1d5d58ae1588116ac5300c4904805d242147f60b791fd0d11589e8ef94e8ac4b058419d562383d6588609c960cac3f0e8c32b4c6798ce1e1a8ebd1d701fd53a62d494e89e2f3c3c1818f16ac3b04b4af5561b8a2a56c6ad8854ca1e743cc1808f8cab971ab4ae556198272059a6e4c21d1b9237641808e20838307046ea5617861a3802b0ac80d2721584e09f819a837f582c0cdc19b037e0672b05c6430e421dd43bc885110ce4a9c37086fb2c1507061808e1c82e31a3c42b876d02db) (q (ReplayFast.packedGroup 6 0x5d1651089f12c8a28aaba1cb9b14235d0c50855a9aeca5d125cdc2d5173547fe39481f723fe198407d95a8ac6711e4b19576585ba5d925cdc2dd17355d0e1698a32ab4f2ad41688a90a5675d0c8d892b2ab4b1ca4ad281fb0a9e207442895a72ef30b5454255a58e52270cad289c8aecf2a4416a89d88237046c04043f187e2273416989c6aecb0b545ce575b951e0b544eb574594260b4c51b5743a36228e2b9ecd43299203240b19758adf70a548f194e8ade70b74ab756d78026008406456ada482075c19d565b87260bc2a64c00d299158566a182f6abd7295c52d851713e156d616a965a8643024c19055618e221c54b565425ae4e0d3445a538d930a0d2c4af537f83ce57ac99fc71b0e3204a4b164f879f0e402c18090eca0ab081c06e8112a0a31cbc1df40ab81565e325ffc72b077d2abe1eb8aae863b054c18e4be18cb21bc25ebc5e523490c86190811117ce0c843858be102220c84155811127be0dc40628bd72e0a4e3c1448217238208d40a584d317fe5bec9e89383260e04cc25f840e97ff1c542f980dd07e62abc23284c9270612549194be785560a325f0d6d7244a4dfc06c978297af4f7cb8281110e36081cada84cb022a55dc8d780d9081e2f062d883fa960b55bcaee4b0388623d7a57ec1391615241680a88759e120c147e747f78a2a5e222fec5fd0c16181472345fd9c8a181c72a43218e361c4438c870b0e2a16ecac885cb080e1004088938f2e0a4f7c05e85fd042e09e4ad68aaf17ce0c84ac18339242a21d4bbc82e124de55a42ea84c909ea044438595ad018a02c42f389052f0a2bf410386592ade0454b7980cb0fee191c1ae8aac8fef5584bb38bd917fe30145f681eb17c20eac29c8155082611bc3fb4afdaf0a5dac57e835d2efa2994bc7851516052bf6bad9767271a3012482d7650c0e4414212910c8643089c08880c501625d4406c811503d2081c8e58b0517821c9c482977d2f02299423c8515064124163938905177e2bf423c967e9783472cab0976717b259145e04b0585a62c145eb8af90a2a5d6a664c62905e92f9e38a81112e0a17f410b827908022abc5f3958306720ba49c14be782224f7cb82975101b2045410387110e2a0aa41c8921f17bf13242694bd785a62c14ad98bb0960b0b4ca8286632f022e1cb9e8aea955f0f64b7d8a6b81ba11922fec11105561004b82979b0222031405893df0e161c6c38c87112b221c5414297992df617f42bb938314d65b5c19e813105d213241d387110e161c6c38c9591249e04c427a85fd0bae0cfc2e585bb0bce50fcab284f719921c9c5828aaf05a62f5c52f4aaf95122abc5558aa315620ebcbbd4bd783de54143308bde960b1c9c5eb8be7160a2bbcba2846f20a12f9e16981f52a0a19845794bd783d6583cab79425033a05543b88be717ae58545fd4cc9aac25d9cbbf97430e5e5c52535d799050a0cfc2e583712e3a1c2c38d87190e2256442fe839305e60e8432a81110aee5bec20097052f364e0c92780c527be101c2dd814b0266120453584cb267e3324bd0860720aa488480a830121ed5e860a5966c99931c9c08880c5199259b430397a1162a04f482a57a18272415299fc14b2cda181c82a8b1ba67e2c6a82ad6f31e12412e1818f4294d75c741c982f327be0444062814b074203ac38885312702412c53590552cda5e7e23c979d88de2c4a82ad66d0272181c7af84251ee533263308cc928e1412e825860722a641548068e510b2646ea825d26d1c863ffc8dd904aaa0b1caca825743aac25d9c5fb974317fd5e6e06c8070af330a1408897050802172c385871b0e321c44ac887150be60374232922500e20f641b8977906795e5e0bb966eaf0b0d5cbc2579580ba5e4e0189212abdf1cacaf7579186ba5bf2bc7c1fd03e207dc532550184f25402bc6c5d705455e2e0ff80c502195e2639696eaab6f075cadb578781b20574038578586aa55829e8c56127a15e0eba88288af032a5c1698a84aeff2fdc1698baaaecf5d9c5865561956a0b4c548533facb204fc56352218c8e190c5644b038a92206440d87bf24b22c0cab092209ed73dac7be842f1ead488699f8c0496072c0c9108b08aefb2acc1698a8eaef71984b725779843615f41769382ae0b075cb82577782724fcabbacab303d62c2abb9c1552a654cfe394819b267e04e4558577184461682bb7c219042a0ab2bb6d725279e0672bb5c47908de2faabb4c2ab05095d9e1698af8a7a3158c2fe4be182f205dc5f04bdfa7a205e40bb8bdeae7356cc3eb84f70f9e55944289738aecb445487e9763885e442abb0c1ef2e4a4f3c0c953d183de4f44b9256fb8ade5beaba8c71b0e221c643859750aebf0e441d3575d8baa107abadcc0705a62ec2bacc71b0e325d5e050809f03cd5d56096838b05e150061719400aea728eca4c8a24aea34ad412243218cc60c82ba7c5ab0b660a2aba6d3d527215d2e09f8a6ca7bf07549ef57498baa4932ba3c98108da25daba2c647160d5d0e0aa972eae8307dc1ae9692ae7f1c7c289930aae7b0d8cb9dc5152b655c5e39583632e2d5ce631b868aae03075cb80573786c65c4ab9ac74f291d5cce2889680ae6304e40f5871f0c865c32b88c0dd01260452b68c6b70a1605e4b8856938c861ca4b49566f8a2e59bca39483d907a1a2a5c2d4d51709596e393965b15ee) (ReplayFast.packedGroup 6 0xf24104836705565882ad3c2d515ee569c5d955af864203fcaa7819d01620fc41ae82dd2b6a5ac4ad3c1392b4d06760ce832101fe553cad7965385560f241b3820906225324b10d75105120104265973cab5f02c4bad89ef14b204e41ae95a78a3e06faad2d5a51461067619080ff2a9e02c4b9583f1033a5dfaad2c2d3141d553e95997670162553cbd183c906ce5d92aa7ca5707920cfc1b383932e8921a628996928f5b5e6451d40ff90d20c4405883210e16553c1cf95a524820aac1c983a103d20a3403987ad2b060d7423d87290a9e514c40f81cf01fd1eb63d69600ab4b569c23d954f2b4e0cfc1b395af10d20c841cf95a5073e0b543028a5f263a0e8454955af873e21a423d80b105aa579c0fd967f15d5569eaa7832110d2569c1cf89c303e20cfc39496e90742276aad3c47906ce0cfc1cf80b103ee579cb3f89e0aa9f21a419083f103ee553c1ae95a708f65a1c40e881b10a2211cad783a52ca5569e05895a6aa9f0c841f888692a9e5cacb10554f86420fc443480b12e56553ab29d68f2b6958861d294f183ee1ca4b108a3b0c865cfc2f2851329e2206c37d9645908e1b5ab10d69b2f31569e16e96b108f607dcb3f4b8185ba2e02aa7c47903ee1ca4b4388250faa58ccb3f89e4aa234cfc0144869864221a44ec95a708f64f941d08adaa7cb0e7c53791d78e461dcc1c98aa890d30c848eb951110d202c41d081f727c9544619092b2a3ff594c40d4869864221a48ebc39f256521a619089f123ae07dc2a280b107260e8443451d7827202c4190972b14721cc4bbe47b3a3ae1532188c3110e161ecc8ff924103d20e841c983c9073e02c419095112eb65e8c1ae82d515ee2e4c5d9813902ee064c28f960aaa230c4438587b323fe49040f483a107260e7ca88958306ba553aac1c72905aa11fc52f8a870ee62a4aaa7c5bb0e520b5423f96432cee2074bbd8afaaa230c4438587b323fe49040f483a1073e02c4190976727cb0b5423f8af92c422ed296ec2d517110c4638587b323fe49040f483a107260f241cf80b10642172c43483110f5a0d74bad47ad8e520d744e189db2f2e272a188c0b10e160e7c1e48393074249040f4886925ba5d6c50989ef1452296409c872702ee190c35c819329aa1eb43ba8a4f143e1ec41889204a5bb02c4385839f07260e8492081e9079221a40eb81d50b5616ec38a9511067249bc23c872925ba153c9f2881d2ef627ca9f2c7112a9e5bf452a8a5109ea4f94927551181621c2c1cf8393074249040f483c92f1221a6bb38a5713e228ac52d95eb0e5a58843038868aa0304948d651ff86424acc8ff94d386ba0fc296ec7292a2147fe19087b32566534c8ff85bb256654041d2865705ba56d432192dd224d54061f881f32a024aca5cdc4cb17354dfe6a191aca3ff16ec1f895a923fe2e6c2e585ab0e2a5914ac18161240a4f94b8e937f035e082a9bfc71b0e325d64074937eac8b0b7423d95e71701534e190972b29a558ceb9295bb85a6277aa69d5bb06420fc43d985bb29a628462658a10a9a74acc33081552c66534c50656338cc257baaddc3212b520c841f881f7256659142e587b30b5616ec05885e72e7258cc508920527ca28bc2399687103a206c3b4885124b256ec34589e50c860e9451d563383ee1c9c330868d10ae2084b1986070a9d5ce62dd87d72e721f3cbcc977b90a2190c34553e58be60fcc9f2564586421ecc95983f10b76591450d8a0d0cc6054ca69d4d3074a28ec32b8af30bca449ab22c321256616ecb2281530cc61c9c65f9799074a534cbbd57a1881a0a12bc1c131093d5d4e29086f0ae575cac51c835d13995cae1aa835713b15ac616a8aeead134f3c5ff55b585aa2e8296ec2d52f012e16b228a1a97030b545c04af38c86191c5264a8d94625cac4f24a1983aa15523d9c3210e161ecc1cf83f12566100419f85bb0bce1c541cc83a5037606bc5468555143256a2546c37102c25e0c8e24a19943247fc5cd4a198e5214d450886610d1a57bcba9884c8f6728641b3833f0b7602c419085e725ba1ecc5c284cb27f613dc1c983a115e60b543938a8d15262a1c29c86612d612bce0f982d50e4e2bcc33081550d1a215c3b6968902d52e162dd95b52eb611fcad24af3970a2bca3d9c32114320d9c96e833f07260e843d9578987260e843d797a113865bf44ed52dd867e02c496e9765867e0e4cbd252dd87265e2250cc0b106420fc4959833f0b764b740f98a192a03132c5cd96f30cc205540b5876d10ae1c9c3464a1986e20c841f892b308020cfc2dd87152b5247fc5cd8161238a5404937839b14314b76bbf92dd2b52132cbb28a10a5bb1c9c16989e525ba28c2bd4c52f0aa95e9e1698890ac8b0b4c50452758cc657640bb86b905c649d44264b85827259143219731170959165c59645172d5e96bb382d515f22e24b228b9494330b7416a8aef17422e6428e960b2c251ece3d789c31392272c4e887270f651ebe39387af13c228745118a1903d61474b0596f8ab7707ac09c95ba833b0b4c4f28a312ade28ec0f5851d2c160672bd1c2d517615e8652c89d7143e5cc44f7579985a6285abc4d7452ecd5e163bc819aaf0749bca8057818bca2e82bbdca0d13be28240f7977aaeff28344ef872f02725df6a9981c72ec15dee3319504aecb19840aa94d385a61c9c4f294d30d19))) (q (ReplayFast.packedGroup 6 0x383e396940c9bfb37f470755b5ab6a2d5ab6dca7905a629ca422c8450775568639695a10a995b668e284d2ada307c409d9732ad0338441338fbca487413c9218e46abef11bc60d542983ee5a027cfd349108b2114a144e4d895a12847264dfd9f3e37f4afb56a996660b4c5a955d1aba201fab4bc6ad081d3d4e7a38f53094e3d2a6f7c2631bdd5a4e2c890c0ad1b161c8d356879c7a109421d8e3ea023162c2c29010acef109421d8ff8ac67161c2c6859322ad411e2129046ac5f16cc1204ff3a00610bc7f955eda18212cc7985545885e3eca88fc25b2a8943fe87f84b30952447a87fd107095643fa962c05f041e02749624dd1abda37346e884a71bb157b6af684b309523932af6ce3b095638ca804c4a920114c5e02491da9c1f4c5c70795ed1bb94c5eb1793171f2558be133824d2041582e70782651bb9581e96584ab09664232af6c267049e37ba7f2cfe51df612ac7f655eb859e2a22aecc2cf173956d61698b34ab07243448a890125d223622f9c5f3246629aa54cc34d1531544610d9510aab718ccbc1553380763732a96c58b24e153c6214843b21114d4e9a994f097770d445dd55279d6e10ac886551d82765352a82c13b03d60d44b8654f1af1e5dd2a6dc12b09353b3eaad8ecf06c62a72766d4251d993e067c084a71eb55096a1283632e4d50a63978614a53b4a747955329a652184a9a5d34b24455036a8e8548a7e707f49a1c731268518463978610a79321149a4538d853602f41565353af1e07d40f78a6c9f8b1cbc7e24a218a0e2882999c6b902ee5aa436e52dd83ea07bc537528781b64f2293ac0930509497609386349d9f556c5e84ecda71a23524f6c9ed2e4916c62d8962e997f1ec4ab64af59c5a03d475c4a118e5257b2437c5130a99175e0bb80ab88f62842053c71b0e32175c15180ab014e079a3e3c3ab0cc60d1c171886f0f7a1f1c546d58f038e0e1252ac2dd2b6928460fd8a1090db1904287940c825f3b3c097886d0896111c89d4a218e4a4e449a9948e942302dc99949ed8a3e49723e0c2e303a61f14a3f47af9d6203d4713477388263b32190c39324dd0c4693791c4845b017c116419d98e20ab207fc0ff074a0c4419080ff073e0fc43b9839f03e606749594773864203fc1cf83f106224accad481f3073e0b7423f95b52d0e207440d8851108e0d74b6d94d0862303fc1d2832101fe0e7cb9592b30ee656a41cc92b30f5a190c39385e70f821ae43d786d90c0a181c18847af8c861c9c432885128b228423b9c39f29e20fc207fc3210e221c2c38a87af01fe0d9c92083c907260e840f481d503ae0ce4170926f13da1dccbb395832eb51dce3b9942905aa2bdc57d835d2d2613dc27e84f115e91dce3b982d506ba04e45108bb31726190ca96947e94430d74393847f2ced1dcebd182d50e5a11fc5ca8773176927b64f697671386272c4ed975b0c861ae428b940c93db28844f889f313de0d74b4984f709fa13c44f64a2194421c9c1ae8139151a13dc2788a5514b25b445294a55ade213fc52a4a8dadd629649f98a28944328ac52d95eb2eed03fe19083f1144203fc16e96b10272052c23e80b71cc9186628e861894430c84546972b07e256bc9598247144204e41cd87c102ee49d45188cbf0eea146c9434cbf8c8e1da43d8885102d605b465f8312a4eb0c841238a2107e25cac95987272c660b4c3e787b110a2283c32383132a6654c465fd6d90d152a3619083f125661eb4b9586432b5e1c9c5108139197e5764b058197038e05acb4697190ecd2886add89e48f8346e451247af86422a341c983a10f5e1f045109779068e0b5493a4a21944207cc16a8aeb16fe2e2c1ae817717061474b0592868f6f04e40a983510f6d28860a9866306a207cc39382d514425b1c5784a2185aa0d44b98815306a22e5c09c87b785c605dc077964d0dfe536c3db47c1aece4b7416a8153068a2e5457c8bb505c604e4a3f80ef0f861c0cb4e47af8bce581451087af1392270c4e589db0e4e0eb433182e30d7251fc3e187c10f7221ac0e8958ea84f1794a4747af944258143d74a21aece28844f88a2b14b607ac09c82e32dbe292a546c32125660fc45c08a8d284e0e6c0f9815306a25414b58813902d61d943da964d05c6549aa13ca8d06420fc49598b8103e6581ca8295b4951b0c841f88b8125662a341cd95af02a60d44a8289e5284e2892546cb810e4e2a343d64cbf8bca0b4cb4b851f13bd2a363318351197e2a32b74d7352741581e38f866306a232fcb9896b0aa0b198c1a895050b76054c1a8960728c201cc11396e8970b0fcc2644b8197022e12b74c37105155a6e02080c8ad1f04e4bb6567f8a3e142428d8c28aca71404b725621851a0ca414455d98a3e2792ad5d5f12af659ac77e554f82aa56aa997c60b0c0e469a42ad71d27a219620cec7272bb103fe0ce832101fe1c2c1cf95a9040606ec2aa43118c861a2c42a883f0bca183a0cec19d07420c425cdc2d517510c4619080ff2a9e06741f8831106ba56a405882dd05aa5ac41cd8b8d02ee4cbc0aa8b9aabb35344b968b9a86230c841888d43235a0fc4b9580b12efe0b4c4f281392bb956be0fa81eb13c90676ad7819d2bb149d652f8a93150e49d454255d9864203fcb29975aab4f2134aec419d81fe0c84aa7835d06420c4407f954f033a56bca6480b12b4e) (q (ReplayFast.packedGroup 6 0x14e46aa8d4f1a8e103430e84ab18b632cc02e83ed0fd61f9c3ab87450922047c692821b0ce613240f191d508d20124b708c87048e5f5a1f2cbeb07b23394033853b0a6a107c926898f001e11f41f28a411aaa103420086732b6e13223b6c4dd09961db2339c5ad0ce615f23b6c4cf0a7614d46078ce50f1e07140e886f918560fcc56291c5179658d41a88857109a1db43da816b060a563a5f5c5d90baa4aec26e841717d6132c29d8535181d2fae637844309ee132c2678ce50f1e14ec29981cd038a074437c85351836190460e91d116262af409d81950eea1da4428816b2c6a0d8c5e28beb076a19ec39b871c98df33943c78d9f1b22101c6ac858f264200cc2068c6ea5774aec6728d9f080e35643c784cb0a6e14d4613852b087a12cc64e81b7198d4aee6728067257646bc203844319314aee26585370a5214ac21d844308fa5d6c0628c8699cb180c6724da7897e1374aca85730931324e21f8443260e01346494da3809a02940644d678a6e14e460f4d1d88823272672cd6700ce4af48d794a519ca347464e80f718dd359e6ac843d1ab21e3c2c18da3094e4c846b580330ff631bc3f294c30806359a6d1cda3084a35ea6d1c439082236446cc8da309ba15cc95d8da7198d31ce26583fa80cf019c3018c72aa9704940a34d1d8a7210241fe8c6f1ace00c4133966a98e7182c68e406780ce165c6cf86071a31019e0338c731ab1342607d8d089abb10fc6ac4c49aa96530a033c067189133a621d8d98989310ec21c8d9880cf10f46ae878f0ad2159c2b1857f0a665f9cbf484a7264235ac0158033007a1fec3f294c3087610946638d67189231bc6bd81b700ce02949268029024233a2bf4c4f70ac610ec2128da2afcf10ec64e57e59a86050a6d3c4b31b4d5f8626e84251aed35766ae878e9b4f14dc29c8535183e132c6134d5d887615fc6ae803f2642369a033c53b0a72015c03383ed1acd369e21c8da6a643129c9904d5d9aba367a6d3c43d084a369a990c3e3264235aa6d3c5631b47366464e8d7b19ea36426b5c5370a7218742444d5d8b323392674c0412466117405284e503ce042c0644ca3814a00a2639c6071a111e3e3c78da71ab91e3e203840918e6368c1fe97e11ad61fac3c7805d0eae4c1c95e804d19d2328c13397d781ee5f5a3c7c59f0f1e33a2a61c53b0a72530abf1d3210a6e14e408e848aafc314e420483fd18e652dc6b557df8e8252dabeec05d07d95f6e2cf930c9b4f10ec6d357d9803208d41784d658b263592bebc02d00fd484e01880c901d6484abeac78724111e3e3f5878f241110562d3805b0fb210548ef9436afa74d042b09360822f084408b55b183fa56c2be8c2052e215f3e32786512ad15f361da86710e3954360f9807b2a19537605794dca3671c2c2344fc3a366091279bcfc3061a0c0c79b4fc39df60c147e157cb8c5a0bcabe4c3051f555f1ebe389a70c8e2702be3c64b0c862692be2cf891ebe10b47b957c38ffa037c20f57c180f657c2bdfc62f0c561c7206fc0df23e55ef67b0830121a55eee2d782428e9f1c7c35c93a10e9e1b6a311c6250c461c72bdcc6a325155ede2ce865a8d8b1b141c857b58d6e140c36b57b38e46143c32586b92816151a905c13b02d6482c25d466b8cda19ac2be57b18bda11dc30a57af840e1cf492057ad85ba0eeabd5c1550cc21cac1e187cf0ed2201c428957528e212ac34457a58e7656b2bd1c5c12f45569639695a4af47171c92b57998e661bc2bcbc3f310915e3e393847f2b4a207440f8851107e1a14bc4c7010c2d56960fd847f0a9d488e1b19222aa63396c1828e72810b0d04a044083810a000404154d186aa54c2923d4d12b494086923902104ca09647c9577f8bda4daa5f0c5630ae62f82b59d6b32efd2cc659882dd05a627d2598cb3105aa27ea8cfc4a1095a467a5f0c6c117c15e0ea49802925de0194163577f96d2192c5be577d96b20b7450250318492097481842c9842e0b22bbdc1f907814d1e9a38102aef3189c24c5777a11642ac2578f28ac0f581c8ac5733ae66423c85d84b31e595dd6257908caedb11dca4a5247a106491c7d65767a11e42cc2548f2caecb1004234575ba6b611e4529534b83fa4d2abacd3b127661fd43d3536b8e5e4dac1de54fd8e5a07c4a7e460f882617b439085e50a0e1adc30788430f921fd426d964d8392115aadacadd05a62b82584c51109f22c22988d3112b694eae16a93aaa40f13e490350118b26404298bc1b7262d56be0f995aeac731b0cb1c562586a259329acc6c326b157e633d9624892f16dcafc415b82b6125a810d02104963eea923c24f20313b4e1af8361158d3abe22184291d5d3aee9238ed30876110c2148ebaa27744ecba2d7450876110c75657459d62112487e513ba22a441421e8eb6804317ec1ec80212eb943ee21490faa11310e421390888837175420d4ed39da610ac21e913a9da73b142128ed28043008494d573f97ea2c1c27f8bf2ae7b05bc996d32d07755ce6032962eae6b142428a8c269d7f12ac75f5607a33e12a47c74f039e0640268048f0a9e07129c2598f02a53b581c94e92ca96c311e45b05733ae663ccc2568f22ae6712c42579094ae4f0d8456b5719840e49cab7ec13b08265bae2418f6cadbf036c08655d98b6608faa06c15302aa2f32988c2d92bb1045e2e99311022d) (ReplayFast.packedGroup 6 0x2d92230c4cb2912002423e8539148d002629b853900121a54590935b08c22c7c290948908fa27aa230c00908c21a540008637186e1c4461c855527f60754565940509e2189c957802519692b2e3818537038a074437c853917fa5bd45654c3996421bbc0004c379642000437786950aaa076461ac46907fa0fb25fec5370a722fec1b18aca979f0d3443288512d9d2f36221843d1ab12c8e31286272b111a5634a8b2188c22b3633f865700011a5600485370a6a14e461886c300021bbc34a83ed1367166c98489ab992634746cc4695ac96189c3f544c5874e14c4a41446188c214d40048539159a00242308c350a6e14d429c8c3100021314590813d135630dc8e893c318821a524d5c6d30a72118429a8009000230d409e84c5164214dc61889ab0cb6189431395890bca06e466349ab8002166c2ca89ab1ab2331c9e181b91b2212846cc49ab8c0e180c68c44c58a7214d42628bfd076204ec0c786370dfe07340e286f902961a5430c8c368d2b14e429a89ab135a14dc61885330d865f3cbe6871d179a1a541a28cae898b04ec0c785390a6a26ac4d6853718621bfc29981cd038a1be42628c370d865f3c0a58355188232bc34a871c88c30024230800091df0d54b4744c58c6e1862230c5370a7213446198acf289a2c8c28d813b08c214842aa8cc103aa4f0c8fb44618a722c8c56786370dfe07340e286f90c3230e2004c00908c2132c29b8535099e30ea230c5350df207440e285370e06000400484cb07e6117400087030a6e07140e886f90a6a2b445e7867f0d1e471222ec6370b361654207807319162b42004c4cb1366118462f84c108c226cc62f845d08c6105c1ec86770cde19ec0f285330002188c06e8535098a194c2be91d1113e2334477876d2dae0022262c0010c6e1c0c0e281d10df214d42cd8595081e5104039847d143e31ac4eb445d8e1e131422e4c5f83ca078c299871d07e61324274846288c31c544d981e308c21324000862707b6117c06e84cb0a6a293c62f4c8b86ba47f24d9c4cf191626cc00083f308ca11a464c85690af6196264cc3d90002326495d862709ba32d6ab48cb38b360fb264cc6c30002077426186ef09e1322e00084cf0cad316e2b4857b0ca50fb662d83ec98ef11f45014c6f88320f648ea8029092a4aea635c35123f9186628e93ed0c31316e21c8d5c93671bdc63580010c6e1c0c29b81c503a21be429a83d90996133c1f98c5b136630ec56884692ab655a42cd8595081e01cc6cf91fc87f317dc1fc846898d700043818537038a074437c85350c4e316e26584cf07e62b4461d91c5179f5b4c5e74a4f8002166c5278d7b084a3562527c4290876352a0c3c187005111760ef845d09e91e660ff92728f1f4e741df4745a79e0efa004c13b016e31da000c78f0a6e14e429a80090e8a000461884cf2b1d124e23184650e2a019e0f184c880030004672878f0f32019cb70846308ca1c440ef84f480cf1e640008c5b08c600043cc8c5b14d60f6c00480670a6a293c2498c5faad211f444f4c5b8e8a33943c7840107fa355425697e11b29293e29c853514d611f45274c478d8613d260ac46308ca1c449f447eb89da13bc38893f68fcf06349c3479980121e3c3a285390a6a14ec60984cf0c8e306a3a2c0090002019c3a2853b0a6e14d4607899f184e268c1f986c72ac2124cab4474580121b2e29c85351841002626884cb0f1e14dc29c80091866191c6b3442b8e6a1d12004c001001210ac3658d4b087235ca365c425084e3542215c00119ca019c21540098996000467280670f1e00243658799085746bc2038c99085635da3ccc0011a9610a46ac40098f1e002400085390fce0ff43cc47e794d611f4523479999ca1e3c20096e12fc235523a2c521143258e2365c439094e10f421284b31ae6322c65b93171ae11b1e2318799097e0fe40ef83eb09e9155eab0846287d71b1c365857c8003000467283eb0aae10e421f84071ab1155e203800107db33a46a843eb80ce365421c84411aaa4c2464c43e58a7214d429d84d1182501fe06e846880030f943c796350002002629d85390a6a304c2688521181a30543208c1680031e3c0338ce52c6a137463584070002353c21d8d9080031e3c672963509ba5b84424806718d6103420384e307ca14dc29985390c3a0fac00087eb0fce1d5c3a28d6b0922129c2558005001204646238c5b1966342403f83ed0b8256442a884d287db091c2068c5b0b9e0fb43568cef04ae34ea1f6d32704810fae6a3966b18bd000629d853907d60fb42ab800100ba4c8462d4c6badc214ec29c8d631b1e31ac2048d550b1e129c9908d6b000232d2635cd8f2dc2358c29d8539081e31ac637805d1ad632d665a83ecadc30ff4201840118d635546c7966b8066163c990563587ca1e3c29b85390a6a30c46b384d10c8e30ca1f2c78f07ca14dc29a84cb099e309cac7c647187554be0568420a5771c5422d84c89b3f0cfc692c351240a2f3a1f2c4cb07c92fae06e92a487cb33941f2843b1b3e0f9421d84dd1b220f943c7843d087632745f58cc3837614c25f5c4dd23a2163c990840d006600f40a58c4c87cb132c1f2476d802600940a14673801e54ba1f2c4dd07ca1e3c0338ce509ba1db46378beb07b210643394c6fa61a101c6c784ab198519ce1f984cf19ca019c3c7853b0a6e))))) (q (q (q (ReplayFast.packedGroup 6 0x562a5f8cbf107422b2460b8ac706ce2a6c20b8c1097e329f45f88a8b182e2b1c2de82cf183e2b1460983c8983f2fc454585ef07422b24606839f14d211e4a7e4c13867e29f460b8ac70b7a0e845648c0d24420e4c55286b9254e5c844324bf1982e2b1c1d08ac9181a304c147820501b647cc1c986430e162a9492086b917e20cfc9538a7d10ca16f4b904c1d860a3efa60bcc17040a0e7c5348c0d072649245528a9b02ee1ae4171838518371efc42f8c198e42509a609cc13182f0e845644c13982630343908393284e2a92609c39f14d2217c3df93a118230e4c5524c0d873e147c5344c038b0a223a5fec5610ada196a5fdc47f265249fa5f8c841082e2a6a5e6c24b049a381a5e2cdef20312c8616a85ef163f1cb4ad2847f29f1137e26f849896233d44254910495a343fc7a94a8d951a3bbc763843b1dbd2b361bb833a959705b40fa93dc95870f5475d4abb888210fc7624a8d951a10f42249194951b456c221914694a7294c21e84492321294e8ab84432285293e38a9739067526ce0fa97aa8b87170c2e4857c8fd710ec3f549ab843a3cdcbde499f8b1616142c791a68f4310f422490028f2715ac2b185ce8ae315c42b485ce8593086416445a3876a0564b1684058ce20ce2149c405190a0aac683809b0f26168c62c825300b6101440a8d231aae26ac67d85d1133e33542c68031043e1e1c3cd91df05260b8c11447939a0e26cc6ab45a38f26341c4d5899f07660edc3d085a30506293c59745a399aa101440a85a31a45293e4d58405102a348c683899f076a0edc1718b2c8f43101466b4793880a3214683809b04920aac66a44059356341c04d80b1055a1014129825518b24cc46a94405935633ec6ab8d07133e565c3d087550162026c2028c59189e016c6c24405935633ec6ab8d07133e565c3ce8793013653a46a28405136718146a949ab855232141db83b318e2352421b8d56933f026c1588cfa8fd70f7443b843d08723b9a381c1f503f2275a37fcd830dfe545464a84431b351bfe6ba8d9b0852360a37cc34517011b2e23c85488d8f1c941ab88530f9e5a7c3e6448f823a12ac30e848e8d2b1a547a284a71e791a5625984a921d5155e02680c8845708ac14a44618b0e099c90493ad25591176633821e882f0d1c17186630d72569c3da87bf15190fb6171947f027e32fc3e143e5ab4a489cbd641cd83ae49020e2c13d03ee05aa0c5c3b70bf21c72004cdb11b820c0c6d540018a7600040048537031614e42658c1080030f940c58001038a4d6c32b41c588ba062c00081c50e6a1b0c2aa81d509e20fb4313859b260e004426592ae838b062c00480010c6e1bfc29d81cd038a1be429c841687cb062c00484cd07c911760c58009000218dc37f853b039a071437c85390a46148420bc4cb182e2c4460686191575074629091f68317002429d85350a72304c26785390a6a14ec0048c13082e2c4c22e80010e0607140e886f91836303c23086370c522af434a96f4830f062c0c345258082328a230c5390a6a14ec60984cf0cb1105e2ab853b0a6a002429b8c1908c2149460e84f708ba14e460980010c6e1c0c37f86f9099e194c60d9553157a15cc31286272952493420b86d710ca21443448695867e0d449028bc4882f110c20b4557801214ec29b853518321184292845d0a72304c0009307001e133c32985730c4a189c20f94a888c30fb422e91af07da26ac22eca4f0002166c2b18009249a1174000859b1799117664e84178876321a033d3f50db5002600080090d3e019c3748656821f043c269406787da002403393f913660002033c00900ce1cf420b846109962ff2033c00908c2105c29b85350a7230c419f870b0e120fcc0338ad12ab6349220bc4610cfe105c004870b000218dc3818537038a074437c85390a6a155c61883f308d22b4406e868923fa294c22e885901f6194c3ea83c30e6e300a2abc46100121cd456644618012118429b85390a6a30c439c8c3288c3132c00480010a6e14d434f8c3a882f00243858709000218dc313841708c21ce439e810f0e0614dc0e286f90a722fec6198bfd19a1118629a84170a6e0024384870b0002189c29c810f1861105e00487070e160004313841709e2077c61a44198e721cd432b4417801200041fcc6e90d3e195a087c3f300cf019c234400980021a541fc862700120fcc249400988c2002429b8535184e106400083f90c4e15ec2bc86cb0d2a11840048637038a1be429a84170e36116c22f92bb238a075c0af91d508fa2f2c5628a49099e023c615810f06a24f1cb86853382722c6220bc6290a6614d431183b50136310c5e58317251e31121fcc69508c2002429a87eb0aae267c56195690d8e105c2be867718be0fe2561c53508c20024000899f0fd61a542cd8595149e11f452480dd07e6103c2348089011e31ba2abc3db07b20f5c2ab47eb88c2002429b8535184d1b2e29b84610a6a1b2c0048c268d971a5436587eb097e3052365c6950d96077c22f8c5f0e1e130427846cb8d2a1b2c38883f308d11b2e29980010d2a1b2c1fc841707b22b0c659857c958711840048535133d1b2e31384f103ba078495d86228d2b118400486ca88c3132c23084f70012000431b87030dfe14dc37c8539183e148461285e508fa1b5c523886509a221445618c230d120d8c1b28bf12fa2) (ReplayFast.packedGroup 6 0x2a9455648d3892e473c992920525e1202606d82c689ff07c427f854c8c1f11bc30744578cc2055423b85ed01a6115c40484ba91a311f4a1548738cf659ea413d07906023cca409c9ab1fd91fce26e955a85430a843e2c6cd0721157e14e91fa890f47cc9b043d380ba0f4c3a0873f090e52da242c05d0b4a0f4c0168581042202642e8855f0f061f943a38485296d1b7636e8449088643323bec4210eba5382271c5d909c610823aed4dd264a107238cc243255601a48f946dd8e320f3c36e8443086e112c8718f3b21ba4c3498194c50afe15942cf90e921ca32c47e485a521c2083430e84091c3217862f097d48e33110c1fe90d68dbb110c21b844b0dba004400f93070ac61c64240877c8dbb1d7436e8443086e112c3e287198dba4af401a84430e320ff47e490e121ae083490483d3023a01741de878701661cfa3e2d2bd255e12fc3e290e30322101c86f47c5a55e12e43f981910f8a3f2a3f9cfc72dfe43523e2d6ff21b11d7636e92bd0ae61594983800f0eb91df687190dd2b2a43823aec443086e1c647e490dd2412107c1fe878708a2435c3a0945e8e33101c87246dd8886102470c419189ba127a07ec19101f919960a9877d2c49150632186e089b70c4490243bd84ce58a21c0c381140e0b745ad438185b20b6c51d417f8562565a047d3030525021e2b9849e810b021404780850742021c06d82c7010a05fc540822f153e47cc1478ab50e5e4dcc1d28aa9239629bc171972502ee0666a228380811f276416e808e82ff0b64047c3a1156902362a093b6810b023455a808505ba2762042c08526c629ba042cadb011a2ad40428ad70a2e021c06d91f3051e1c8c9b98c3915524e843e287bf0ef2217caae8443291d0236042808d13b22b6c56b808701b647cc147820526e62aa41cf8a6f0a2e4e840bb87c502261de40588198811b2b6c0428ad70e4607ec1c98aa90d72023440c881b0f7e4964423839f14de145c0bb947f032e0c1436d408d810a2b5c046839f14dd023656d851724fd021604285e515b5021604289d915b61c8416e82db156a2a041c9839f10822aa45378a9f05c651fc3df885f291e1474563408595b605fc55a8725010e036c8f9828f058e081c1db88d511a20b645408231045e4dcc14d82a9153e2aa482a96df0d722afc04685ed011e49840428ace811f023c56d417f810e036c8f9828f15b60e4c1cf8aa9011f29bc60b8c1b2741021e1db88d511a21c2c38c85fb157e136c56b8087156a08240bf80db2b5a0e4c1d0839f15522b6c53786b90e42305c2f293690dba2b4c42f87bf274251fc14782e32b462a7c194823927fa21cc0f393830052023c9ab417f810e2ad41cf85fb157e27640698477010e2ad42f38a6f03da05fc96381030eba49641de8adb072e2aa40838ac6877b1c84413417f83da021c55a82db07260e845408aa915b6210454f82e328fe1f143bc8ac70a3a5be2043c5fb157e179c397808713b20b7423b81f901a6304cbbd86670fa61fd4ae4408789b62b5cb45808715b61cbc16c8353077a1f4c3bc8ac7074a0e6c53792dd1552041e28d96f8810f17ec55f85e70bca11bc0438a8105b20d4c9b54087820e29bc96e8086820f136c56b85fb157e179410380db0e320edc46a88d107320314bc58aa902fe02340f386650a46041cac240878bf62afc2f286d301b61cbc2fa87110a3e4da4569808701620aa4926946b05821f9c0c68391045e487a043c5fb157e136c56b936915a6081c06d871111aa2344b6f8087011a061c3f98aa905320e44160951104e64e323f9c18f0da60ee4a84466785ba11dc7cf466594422b4a26dc66715b619942fd8abf08e6151461893e51569070e20986bd02fa4e4426d881303861fcc22b46678cce29bc3328545074630c455a466783e219942fd8abf08e61cb428a854d104a1f541d09349156919962a2866515b630cc61a46658bf62afc2398c3714de19944ec82dd23ae2ad2332cc3714de17ec55f84730cca2a04612941f155119962fd8abf08e630dc5378c392b464e9441287d51036211c92c881903e21cb429d85e7055e234c1178a9f0cca2aa41c98c23156919963df85170d7205dc9d09499291e48e4a3986650cce48b261cc28f05324a045544c378bf62afc239872d0a8a0e7c1cc8ab5155255c416c8c330d72153454095b11032206c412833f0f7e211c3ea929518460bfc9f1828f070530d656b8c3514de0e8c55a82dd05b227649438a80986b17ec55f84730e5a07c42a68819104a1efc3ea871507422ad416c905123962a0419f822f27c60cdc147829905c22aa40bb838098632b5c2fd8abf08e6179cab8933d1f3e2b5c2f28c3115b530ce56b8c330a262b6a619cad718630e94563851114dd30961c982d91569308e1dc91cb10a5307e0b0867b240a0cf41178376982f2b6c28f8a6e820f1e440a341018202070c083468d8e4e1f3c3e88851107e5e243464781875a054c3c047ff88f211bc55e44b7a61612dc3ff881a9827034cbb64acd8cea2b3226dc54d27aa136a608c42f23cd2fc61b49052954b30445628bf113a211ec55243858df60e12552c39f14d20e841c98ac9283e2a92608cc0d09a22b1a606c39f14d20e841c98ac9154a190c0bb86b90e3e0e7c5348bf113a207b460680b700cd2fc61cf8a69182e2b1c1d08ac9181a2fc4bd78ac50c86)) (q (ReplayFast.packedGroup 6 0x159c32a8015004e05041c983d507b65f1c08b88e91156238c965813d06ba210411288db1e16097c0b84117af8e15e42b3865507260f5c1ed811712e6259c45b871f027e0d740f594d51aaa47144b441178af2009c1c982f7022e0fa46b388d687d305dc0f581391e8a0b8c4a989610d721c7c3d9411782ee0eac2bc802707260bdc68582af0ace00541eb83d907b6471442082251dfa045c1ae81eb02723dd466583e9132e26c422a970287d304e40f5835d02ee1ae438f87b329aa266208bc3d510260f5c77e85790ace15d41e5856f07b20f6c46b88c3181a231c28e813f0d2a40241f4874f1f0a3dd43108593022d238e4718d9b91ea105c4704d9185524d1248dc35906ba246a0cac3a1032935d6049840e832b10ac4728d0b12ee009c00a83d907b606543a4897d082625e426588bf028625ec09d96ea8e9314846a74195930210ac4728515073625940bb81f107aa0f6475d80b10d96206c92c8979032a22fa215d36302af10ac0ab8749073e35d468588e708ee15e418a802705ea00742b78d910486236c16d834320fe236c2b38015044a009c2b788ab2572050403d8dfd247e57c26c8cd751b220cfc1b688f31156198c39381f302a65b1c4744d91879223c43968d91079223c44558153068a5bdc4744d91874223d26c1c1f300f655526acc7271b051d260ab842b0e9235626c1c0d308ee17b416d85bd26451d263a4839f115522d619582428e9335d43a48d91116a4ae46cc8d9b06d2360a6cdc567002a089401383a30282236c03d83591b96378418686ef1c5936661d188f29b231d246ba8d8310820e8c46d835d00f605c44744d838746238245ac84111c2257c3e0c20128e91d261c98749073e238a3a4c579004e0e4c17b874919aa1f041cf88f28f831d241eb83db238a1f041cf88f48f830d7427b86b90e3e190c953886510a20e7ca2c88ea8e930e7c4704157885635646ba84f71a1615e4013801507ae0f6c0c781ed1b060e4c0ab87c105ee050445a8d9112a2252429d80d302720eac0bb86b9032e1dc43bc874910ce05340aa92a712aa257c33784c89b2315e401382f703da342c2b383d707b647144208cd5257219546c8807b2592242447e891106ba14ec06983ab02ee04e4b814d918ace0054112818f004e05042bc82f72be122d62bc8567002a25844208cd52572247c11286552f811f060ab8d7502a607b427b8139068a4d9c05b819a82af35d4685815701a6230a0abc3931aea13dc0ab88b510824ae445b817711ae1ae40f6818f0af2009c2b3801505ee05041128cd511aa195438f86432be2019c07a88271f7d055e68587c10726055c0bb88b68f8314ec461415787260eb40f688d7116e1f042bc85670aea15bc1eb83db029a055c46384c90cde105c46a4d8f8e2a0b0a6c2c8cb0fce22da6c1c3a1085535ee4ad91c5135935d61cf8393074221f444688a902ee35d439088970f6607ac43d4d7982ee50ba6bbc889238a226a6bac6b9074222a26b9d00f060243c26acc42b073e35626b8c7270e5a26f26b5c41712b5359e20b88b49ac70804a314d5d885e45b26acc023002a032467d4d578af2159c32d4d55929222dc4b8973112e5354e47091c511d5354639385bd2a19353e1ec83db29c9352e35c8aa8929b0f5c1ed86630cc225348e2897a9a930f541ec80b11d75351e1ce88e49a8b12a48cc4d259a1225f23d9c13f0c965aaa215c8931a1625dc2f6847701a60f541eb83d9085626040fd872d1a4a35144c385e50a263aecad080b10b764f2c3d94d459a1625dc1ed91d1073625f44b284fb0385349601183d5002a0f643b9c0c91d7510ae449897708ee10ac449897708ee261c2f2802307aa00541ec8ebb22e245140648413085a34944be442b9126008c00a83d926b610ac47280c912fa02dc3b94d3b8a4634224c2c4d113093496291918c9a4707ec082875f103e569268ec0b723b1342e2fd8d0a9a33259435b87e712f9342e1eb83d901ce11aa684c1832809341e28c8501137133ee1ea83d9025d33bea3d898899d30f5c1ed815302aa335a672c0e723e1335e4a991c5133133561b486710672075c9244cd18c5e1262660cf8921de0c148d24cbf88f217947074cb7a39e500a65acfed220e0c1c7b04cb385ba2d5a274c71d09d23272657cf4f220612a488d4ca38e5202aa64ed7bf093d326619d87092b5932567bf84a92311324e27d85150a1a2c5a645d3810a59321e22484311af12aa628b81f1263d0e3e2ed838f05452a7e54f960915513216289850d16d5204e79b881298df23dc169890098d70d541a28b3a98cf280c16a8b3494e729cc16a89c498bf164c68549fd88fa11bc4fe4c3b98760b6c16c89cc98b30b645184c4f988a3fac2128ff8988b10ec2148fe09887500cbae87fd058531068ce843b230930ee4e282dd14f130e6b1990111fd616047f44c378c9e19442be4c35986a182caf24c35a286181c8ab4c3388fe507a618c20702252e261a28b88984b5df416d82d91471308ea0187fc98370b6c16e8b52982f2cdc16a8a0495a758ac8314a5394a63bac5298ad31db52b3e21d8ace8df31be41f84ad394a610ec7614acf885244e216bc67106790b3616c82cf17310b2e16b82cd059628c216bcb9905ae283a2afc5730abd2ab606e80d7083d2aa654f8f9704aa3f6a54fc2612061288605f86729357) (q (ReplayFast.packedGroup 6 0x26d4286846d0a8e20943ea84fd2446232a27ec15705b24a1c48941c389fa13ec23681c289fb0eac21a8a9f2ca6268a227cd71075610d44c48991131a14d4903847909f21af44a885470cc62074410882d10a217bc4968157069a595430091a8886b10d422783d507b2031475d444f889e26bc4de88f3134a0f641ed83a101aa13f429587e712e240ec46a44fd935e26f44d2850d089e23cc1d080d525d6206c92c81f11a9e50f44db444f935e14c46aa4435935e26f44d2850d0af2159c01183d5002a0f6c45289950ca610d447980c90a6202dc7608ee1094e3ba221ac7f1114a13f44d789bd08f6269428681fb0a92207c2278943132a2704391875f1036211c1ea83d907b60b449d3948f12e21f9c2948434932b113c4a188a509fa265469280d505a237ba692c8a51a4a2656452844f128626bc4de847b134a14340fd8549103e1d7c9d38ac2889f229427e89af137a11ec4d2850d03f6152440d88470fda49641ec83db1a16055c4ca87311b32113c20989b70fce25c4aae948f11e64d644e04d99914a02dc47983a5114a02dc4798157135e26f439884fd08f6269428681fb0a92206c42389c1291e36626f7c3d507b2424c21890a489fb13f44524d99873225c22f1c3d907b613d4a6684ec89fb13f416a82dd1b3113f64d789bd0e5a13f423d89a50a1a07ec2a4881f0ebe178c4a18d0b132a50646cfc43728f1178ea7d85e30e5a11ec0fd8549103e1d7c1ea83d707b250e406893a3089210dc08294192252517c8f692ac9b33055c4a14d8587aa0f6c89f84b3231135de7bf84a71ead114e1eb83d907b63db47bb84531ec926be01183d5002a0f646bb89c126b626bc3b94d7b894e3b7a4d7cd7713821d244db89a507ae0f641ed8a6b132a11bc209916b0906132c4d74d77934a15e42b383d507ae0f641ed86d30bca194c6bb8a6b132a11bc8ca9145094e461a6bbc5790ace1b4c32989a50bca26146bb8023002a2294064847d1a7606dc9eb4d77934a008c00a8d550e6a1d249ad9489136e23cc06488a50a0202dc23e8ed89aab15e42b386531aa9359e1ec83db292135564d283d507b6270428c85e51a8f46648a984a72349349605b8d989a3307dcadf4ccb81fe118a4afc3d707b2257a46fc0d301a2239c68588de988f1cdcad6497b92f621ea606c1ff018a5b7a561c3a101a910ae1eb83db0cc210aa554cef31e360c0c78e47d786ae1f5a54fc3d707b619843318d7a930f1fd43e4846f082659349aa498587b22b0a4c0c3d907b636124a8c3d707b625448e2898a92fb0f5c1ed8d7692f705c4461442b8cc610aa49ac3d707b6248c8e2893492f30f5c1ed86610cc6354a4bbc36317fd255e4d491c512ad2596b22881a8f875a743e146678bda199a4afc0dd08d525361568393054524ae2f685ef1322342c49f491b85ba0b540ab88b091cb50bc9e7945091c71f9c29648bf8196119245bc0b72871224e12f82491be1223e0f78179032d212e3388336892314e429b84908fe30e7c06a474f84ea090a34ac593043d13fe2c7888e89fb17bc2f689951a16250a116c5a9045910ae4b091c513610fa654f902081ab0fa406a817187ae0f6453540d5885626040b8898707b20f6cba380d512fa1f9c8e88d4f12ca239427b897903e2152440d84d7a4b2041a06ac42b2e8e25dc4c08171130e055c49584fb082603549e087f10fde259440788191a8e212c37984fe88570fa40b88987004e00541eb83d907b61d244be84cb12f229ac9ad88bf028625ec4bb96fd11c90fa6215898107d205c44c38023002a4d6c064442b82e2261c2158d4f12fa0fa405881571256224c27d943888570fa4058889302ae24ac27b84fd287226021f4c89302e2261c215898109ae1a5429383e88d2b055c8de83d507b24ee226bc171130e10ac4c0874912fa055c8de83d907b61a5474a84d71d311a56215898109fa055c8de8e9a89fb05c44c3874912fa055c8de892b1126034427b852711ca11f40f681790eed10ae4498157125633ec27b9439112605c44c383db085625f48e883e8885713540ab892b112615140b889870a561d341ce896487d302dc472419587b20f6c6234171885605c40ca864b12f105c61f4898102e2239427b84fd1a4910ae1f4898107ae0f6423f889314d65d1a0cac3e913021c8c0ca940b085511561eb846288570fa4b5a898087d305c447289791a7625f41eb83d907b61794b188977092629ac4bd8893090611f48c3419587b20f6c35c8d1882e305c40ca898103e21c8c28f815712560f641ed89772e8e153440c881b0fde496442380d5276625f43f38965266e10dca47419582ae24ac1eb83d9275629ac449417182ae24ac1eb83d92756224c0b88a6b12ed05c60ab892b0bde1c8428f83d907b614ec9b4897d0fce259460c885f07d252620abcd0b02ae10ac0ca811712ee23944c3853b0bda1c840b889650d72147c2f28c1908de217c554949913020fa64a6898482e306540ab842b022e261c685897711ca0f641ed87e726d225f208bc205003a15bc08b94752492090ca3695a2822f005401381410af20e4c17b8d0b07ae045c4ca88f312e223541d5817703d604e41f4895f05c60d140a981711e710fa668589950af2159c32a801507ae0f6c8e28841135e089448d81551dfa05c629d85790ace19541ec97c71eea11549f841178af2) (ReplayFast.packedGroup 6 0x159c329817d08aa1fc21efd17b233645548b390f120d6415c310811f07be0f842d485d3258905f628c86410e3e1ae41ea83d707b20f6c3308663114a25540be85352262124c4a844558a321c7c1dc96bb10ca2144a1296ce83c317c422a83d707b647140c08519086a1c7c35c811707561af469d88eb0a7207843a688288d7b0f5c1ed96d88be311541eb83db238a10d408b89791a76134a29ac3d90a6a4d54406885f22e610ec36b4535885e1216212919488ab060428c84350c8215e42b381950ca60f541ec845508db45ec8aa842f234911560ca852f037626120f0c6410e3e5b9a0e1c6b903fa21b20c0c19507ae0f6c0f091c51362045c47a8435134e12140c089b910e2120c408880728e2235a0c0c195134e045c47a848507ae0f6c0f091c5136214e40e1843508560eac69d8455137e265c394846d0a8e207440c8851105217c44a3815711ae07f439483630301121627b8d091a0d078608b819511ea269c0f089bf1a76341c0ca811711ea07844df8d3b137210d41d589a703862584242899708564e4440888070d79121629b842b07ae0f641ed8d0b128e17bc393882d1016121424989b083c3065408b88f5038610d421589a707560f5c1ec85350e521d244dc84f903c2206441485e70ee2118c4cb477189f25d340f04749886a1ca429a8195022e23d40e1842b0756342422a84f7132e11b42a388190bda20a222ac195022e23d41ec83db29521c4422a46bd890a1dc20f0c54b03ee235a0e1c3d907b61ac435e94a91371045e3a486b9032a063c08b852f03c215e42b38653086a008c00a8823038635244c287810191070e3a484350e3e05dc4d181f12cde02c40e148238e3e0f541ec83db0c8245ec8cd91550db610c4254978510cd1dc626589b0822f045c35c8749831e15e42b381950ca6009c1ea801507b2269c0a497c7027e3dfc7ba84251ec1078628f851b134d045e3a483d707b20f6c41181170e1e1c5427a84ed03be13dc0f0846b0ee2566a411c3d907b61c1c2a884ec822f1d241ec83db022e501427a871103c213dc4af89850ee302c43b887818f021de44338c188f0310d438f81952aba066c06a97af2f8e0cfc36d886510a21a2409f844e8ee306541d58435134e10ac4cb853b0e4e17b443592592c25045e08b81e1804600540c780c91309045e0f087490a7e1dc4273871d09ee063c0ca8435130a02c45578157022e4dbc0f7955d10c25a223b8c1d50aaa1d260c7819507ae0f6c29885e3280a1c3c0ee8bde838706540c7853119f506563a481c31a9e13dc21a819501620e8406a872b03de557492c87cd06ae0efa0cac7710386566c0ca47498ee2070c6a784f7032a077c1ed91d10e920eac21a88f111d2208c3c088db01264f7a411c3d707b211b423288e68f031ca42a3881d104a2144394897902e622ac0fb878106ca073c34495bf0c6e12ac6c247718386353c27b819502e60f6c8e88749075610d43b888f110fa1ca40fd930b08f6209446f88ab0f0314d41eb83db01e21e046a947718ee2008c0e1801507b64744064819502e61d2421a8579004e159c32c81492d9258444504771838606540b98749086a268c65188968d770d8c0fa97ac89fb0f541ec83db226e45d42548f6e838713f40e18735004600541eb83d926b61aec2aa948903b20324232877111d2239c43e8501082611c48b64771a7f614243b88897131202dc2388ed88ee3035428484350af2159c2ba856f0ee21dcc4638d6711851dce39583632e291dc606a81ef086a1cac0be83d707b6471476683bf0fa61de43e48197272204ec46146bb89ee070c9ad84fd086a0f5c1ec87270d76113c3b885e70bda118c4c4444f886a0f5c1ed844e8ee31af429b83ab00460f5400a83d707b220b441496e50f9220e44c493651a1629ac49888970192208c46846bb886a1c9c27b81c326b613f435e853707560f5c1ec83db0d7625e43a6882d2dca1f244738871092623aa3a6c3d707b2179c2f6846311cd1aee35d8ac28e0b3af46bd8ed68d77070c9ad802307aa00541ec877307ae0f6453581ef09ee13f421a8985016255743b89259101a1f349c8887117fe0d344a844fd838610d41ea83d913364d6c476851b1d760e8406a80b103de557492c87cd17fe0d8c4654485890659e2227c6610cc6335a15ac3d507ae35d20e1c4fd0386113c6858d71075610d415a85370d7a121454f89a3127e24ac450870510d6140406882d508fa1d7c41f880f0c2a4d9421b810303e6233a242c17d0d7a14dc6858d71075610d41eb83d909f611e42a388251042121441685e70bde11ac49888830196481c0fd89350f0222c2242c6610cc624d43a6897c856b0eac21a83d507ae0f641ed899b136a24e4452889d0a1a14d423c854701a20b5459085ef03f650e440c881f1c1e1e94414875f086e112415a86bb020a44a42429134838735c41ea88d502ae17b423781c3133626d449c889d0a1a0b540fd94192872383c058882291ab35c42f681c3133626d444e850d08da151c0fe82dd2832207c707875f1b3d13f66b88171089e13f446a81570bda070c4cd89b511da40ec46548d59ae217b40e1899b136a24e447683a101aa0b4c97444fd82e2113c27e85ed1ae2070c4cd89b5127214341d180d505a64b0a452c3d707b61984331895689fb055c0b8844f1ae210d42f681c31336)))) (q (q (ReplayFast.packedGroup 6 0x26640ca813d056900760e18015004605c4013814709a20f6c1ec87e7003a0f541eb815503c225bc4d1813d056a0eac56886ad081e01cc1e5816d01aa1d941b487b52802256a1e5c01d1f890eae00e80230d4a1a847a786031ea10ad600e802307aa0f6c7bb8f490d4a35da0f0c1c302ae045c27b8195056a4bf4b1f41c3802a008c0ab811702e2009c0a384d109aa13dc1ea83d7119e0654b1f81e11036103c92c807303860f2c43d42b5802a055c08b8027028e13dc00e83d507ae0654a2d81e1279505c601184d102ae0074011802707aa00541eb83d907b60ad44d689b51346051c467813d0906114c7a58f7713221ab4352817108c6103c7c192b92cbe01cc30586091596035215ac11709ee055c00e80230af2009c2b3857507aa15bc00a83d707b6051c0ca81e1081e01cc15a81c3118a231c465897b0906114c88786a51b09078600e80230ace005435085cd0d5a0894a46419587ae0f64239847f12f607840ca889714d626220f0c98b02e2226a0cac72d003a07dc0aa813d2a1d045e0ab811707b60f642768707280a07542aa8d4f1a120f5c60a87e70af2009c2b380150292196c0ca81e108e6262447393ff132d07862bc85670cb600540138149134626fc9ff88f0832b15e42b3865b002a009c0a482f7004659b41129475074d045e0118579004e159c2ba856f002a045c268814703c206544d68999118e26a427c813d1ef1078623e84791141065600a80270046051c268801d07aa0f5c0ca89a3118a266c27d82b5222201ccb4b4195803a065424189b511961cb41d5419587aa0f6c89f9183095e3dda08bc3d707b229ac00e8023004e0f5400a83db028e13442278117081e1a843568ad0822f0f5c1ec8a6b004613442278015004e051c2b383d507b6024c206822503c2401c0ca84fd022e5d9c23c82612315113e1ec89a319de266a1e5c8c5119626041e588ab086b07c408343cb918a15e42b383d507b20f6c06291d10cb6235c32583e087570554ade42b58e5a00749cc93bf027a33a20f0c015004e051c45689111212243c489813d0906114a0c0c7312695007600e81810046173415a401d8302007401183d707aa1734207401d803a0f2c467887b00e6070e0fd83d707b21cb4ad2891b08fe207c21a875f118622fc0824181804613440c0801d115a233c43d95a508fe07ec48d872d103e4e8c41f88b11a16230c21a85ed27dd06060c0801d06a622b20c0c33f03c2035200ec01d067e008cbd2844e82af133c011401d867e008c00e856f0756070c1aa8157048a0604215c5cd0515070e0e1842b089f0d5406a442b804615e401382f719a90eae01181c3067e4ae4206844f075619c421591b501aa1cec1d08d570d5d0eae039802309a2133c1a2895512b622244a9853902aa07dc0e1894907560d5409e815701aa05a4491839f0eca0344b8588e0889f008c0e1833f0af2009c1ea801507b60d5406a873b24820e840eb82f7028e355c202929d068a254a21ac0d308ea4c64b8f442b804615e4013822f05ee212a1efcbcd1789070e1aa81c287971344011434d8ce20cea17cc72326150786bd2802283870e4c06a4181868a0d6447c417d890612ec0e384d8822f26d420989908047045c011817d0796070c0c08d4f12d614040f041c3879605f408b8023086a15e42b38653038625ca0c0c4f7079605f408b8023086a0f541ed86ef253a0f7c21583a30a4e0be406a896f03020d3498a442b804e00540a143df804e00541ed91d102850f2e0be839b07960f6c1ec87e7022e15e42b383d50ca614bc94e81b713090f2e1ed83d90fce045c2bc85670736194c68383d507b642ec85984a7211d0be621a8661022e0f541ec83db0746149c0db80d505f2120c84690a108623a6217cc9b508f20be20f0c3d507b242e460890a2838719042f290c082fb045c21a85790ace0f541ec817d0386194c0f0842a838710d40be80230cc2198c1cd818187ae0f6c4b491c5129105f6011818102fa070c23c8435022e0e8406a82f986ae51720e1c39b12dd06562868501136906060be84350e4e045c2bc856707b20f6c32981810fce341c2948195137e11e42a3881d10a2070c30297c70d09070e1ea83db1a8d06563208bd6830315e42b38653086a1c9c08b802307aa0f644b789730a2619042f2918122b646940e185290d62178a0bec17d0302035416e82d905a615e42b38653022e10d41ea83d9032a078632085e5230212148ad4195928e22a49b7891e8303045c011843507920cfc0c0839312e506062f2884e82fb0e6c561802305ba0b64169888d11fa4dbc49341178046259c08b839b134d045e0118967022e008c4b385790ace1b4c32985e507b60f643f3899b0a0e063c29797c72349045e1cc88e8804706042f281810046045c474817d1a76266c283844f086a1c7c35c81952f8e1b5c43288510d120d74462417d832a15e42b38653022e060401197c71346144c474817d07aa0f640dd83e08387144c212842f12ca5ad20bec3d507b211b2011c1810af2159c0ca865306f210d4013801d004615d41e583d50ade0f5c1ec83db0c8214640f082f902fa070c0ab82a3048a11541ef41c383862a7c38f81c32d762f3c4ad445582fa065429881e1030210d41cf80d5038635aa1f0d59d1daa44f421b8ec682fb10d40ca8117030207846cd8d3b0af2) (q (ReplayFast.packedGroup 6 0x892463c3532c35005600a8c36918b0054a03455f802a157a2e1c0150b85149600a852487d700541f54187802a061a461c0152f05230600a93c4917f0054bd1466b802a19aa45dc015271122ce00a97ce91630054ab448af802a4faa456c015290122ae00a94869153005494d48a5802a4e0a450c01523f5227e00a927a913b005490c489b802a495a3aec01523a5197600a91d48afb005432e4029802a00a220dc0150af90c7e3e787cb0f721efc18f40df8ffa1d7420d80de912f54c4740489385760ab2446c215004a004c4468893112b051c77a489390fa086c449824f20ea0c0c85f489390fa085c10d901706064092446c13510fa086c10a887b2af6093c444cc1d1f5521f610a821707d221f412388838d4a22061d0837690fb15ec2b486a50ca921ee10d8215042e21ec7d08301205921ee10d8215042e0c347ca48718436085410b8f171de121ae21b8449206d21860fa973c85af086c10b82d690bf1c94bbd485b8e4a523a18dc31b18dd214e1248bcc882b095c20a43e583fa0f9234ac03f1ac919b6395866c8aeb15ec2ba446d830a11b2317c03f0d29137e31784de8e0707f4381484f83f25eb241cc2732fa500060008cba906700046a6482d80023192414c0011b0d208e0008d8090230004695480b800233723f8c00119191f1e0008d888f7700046b647b5800235fa3d9c0011b191e060008d608ee30054157800725dd1d961ae957c8e9b1c944f6474983e24b6a370c1f12abd1b7e01f88328d7b0f74b4345f38be601fa336c3632ee5199e0fa88ee8ccb0d8caf7460986ba5c6a2f8c3552c1d178e13392108b7311ecb3e431386ba0c4a2bcc5132b150f4610883d0875b0eb43dd45758cea48522b7c51b2e6914d61a594608a174c94934437f8e1e0cf21bec3df1f263eb412b8ddc86f7001c16a97a7000d0c6e16780068633142ca1742c98436085c1b5884a820f05dc3d940cb8b7a185a04ec2c10e16076492040219e120bf47e74007820e001cb5f8534800f00842b78107000e085c10c96bf29260b0443f87150e160764a198887013a4904a3a833f10f2579c451409d91225b0c4434007819600842b781070436085c10c949305821c440ef8391000e23ec480839f07422364a0f891c800f041c2b7802101960b24a4987152866086410b82c103b21c2c2f3800712961cb49209475067e22cc4ae95d7103250643f78459013a0c642b7857b0436009410a8569042e004cb2e8f9b0cb2051cabf4319abae2074428955902aa0c1468c409d8ade086c10b821920be40ac04e85d32df5001e083856f0042032c10d94930e22086410b82c103be0e4438a9433042a0c644b1831b067e0b8c8158fc911760dc4af385cd21ca161c2d385bf000e536218dc217042a0a14a7780731176515c2e689828633086410b82c103b251d42bd821b004a08542b48013073e0e840a086552cd90b26a4987152866086410b82c103b21c2c1648975120e253c9209475067e2304af38992819700840fd82dd2685008601081070592263c2b789150bda14ec10d821704325afca4982c1113e14d438a87110196077c0ec9433072225644b683ad063225fca3a88cd137607cc39387c705c6417c1bf866486330eb410d821704320b7439781f920e6417480e837b06fa0c6418d92be8adf041cb5f85350436041ca4987110432085c16081df07221c54a1996bf048e085400992fb24a20b6c445888705c6224c7e445358042041c164856f0a6a227a2b7c021020e0b2423f8477131d159e7e48fd705fa3c0229ac4731129149e2bd85690cb513f63838554897707e433342c981ce17ec1644021802615a498381072d7e085c10c9493058207642bd802109765b5c75d44bb8e1615a40098555260e06ec75d43ed9e623ef41809076839b07f423c934282db01ec0b641c3adae5dba083c1c3020e0e9446e410783860e6c49281cd125207bc39784bb077e1f4c3bc8107125d070e0e6894507da237427e893703860e9a27ec1cd125205e428588e5115d0fb61f684bb839a24a41aa88ae87db25141cc89250d720734494872f042a0fb43e688472ede06d406288810bca0b7436c8fbd061a3cc21f6c945039a24a442981f911020314bb7438588f2145499e41cd870a13f41f681cd12420d1445743ed839a248425d8393124a0fb449741cd839a0e4c492833f0436085c4398933115e05541cf976f11ba02c4b3141cd8436085c19b83350e120732282c57107d1059e0f9807b02cd12ee25d84fd873e237225dc4bb070b0e844a2431f870a0c7a25dc18f004a004c25d88af02820e4c492821b042a085c27e836906da248447b82e302723bdc78782491e3d13f610d8217109624841a282e302723cd225dc6431281070e0c681c289271b8437986de890b07ac948947e88eb308cad1446d85d20e4222ac5fb2eb9114e349869f0e39113e0db80a526f50f6e25784a922310f662d38587049e16fa1ebd0b107ab3ca41e5c30d1f690eae33685b8856b0ad484490a3084a423a15ad09f215610b484541e18a0a14742888c3c8387086c10c86cf0721065642d8b3082e313d427786c30a61055e5b38ae316a657f45b540d59836035208bc47705ba0b6c5a840d598b227fa013c47d08de273a011c1f5265a55d200ec58f07c500560118027002a055c08b84f709a2051c0e1801d135a) (ReplayFast.packedGroup 6 0x341e2ef89ec99f71b3cafd49bb802e26ea677c921255d33a60ed81e5021924fe39d893e99bb0d9c1464cd782722bc265fcb612cd932ee4ab823c993f07fc0de4c9d8e1e0e3419e4c8f91fa247a561c6e7158532364f6871c98df0edc16191f300d22f7a632c069048531667ef8fc1060a3be261bcc37081d26f67ee89bd1ea130de2678bc0983b1ccc48e4c1b85720cf2608c53126a12ffe1a58b4497bf23f41214bd786020c348304bcf895e250a5dfc94309664b3a33bc133005102360468677083521b60fd886d0df653b24d8cbbf1362301a5e6ca4d1496287420b8a26978f07dc4e64bc5802a2352366c6cd08352cc651e847314912c8625484b31dc52c0e09592ae9597398473784a71ccd2b0e376871c955f2c0c7b94a9f9cc239b42178e62836706cc2a9820a93db19e433a841a9383176438e49bf898618d239cc7390aa926f618090ca9377007c0b149b986063a924c9c915035606844c949b786e226d634d86ab0e3926c61a88ab28cd719ac35749afacca3ac24d6c40f097e134a4d4c7fd1d7522d62da88b4934f130c0b8c1710a552696113809b03ce1d7448f48c1848623043ae81e68e631cc433349a38e1e1c1c357499b8362069c0f349999de63ea41828fa4932f12fc978499592ea3c024c9c16303cd26464248b60931f19ac44f498d899e0fea4c5c2050225262619194ca930f1734b6e498591fa0912444c1250051209e41388889307260c09e813f1385260e4e8813913d12606399889b0de125fe183830b1f7d108e1f5842292fb0c1c7da497b8cba13224bcc18709e125d6183830b200925ce5f6834b178d209e186882692e30b641678ba092df3f5c83f8249205d25b6128825d1f35108e2ec842292d71c7437883b3074d25a64b4830705f63cea4b4cf49060243120c2c189030a00a24b3d24b12c753c48528425212525860ac813292bf575c913922292bb45442048e4e92b712ac724495980f607cc1af938b109d24de10e893704be098472b495780da01a40f3495588e6275a4a9c1310c664aa24a8c61d0919253e2c191dc9297163c97c494984da169c69e4947803e051a4a2c0431259250e4a189451f0a12b47ac49458942128c7b049439f023e2a4a0c49729960dac902493f8ce259ca49cc1ef06aa586249bcfbf217e099c7094935883e10742ec84f092670aecbc6493183ce230449645db8762335448e862d0bb50eb61d692d690f30eb443c469d875a1a72229c3ad08a524be1d697ca925b0eb48f444e9875a13a2495c3ad193924a61d691f483170eb40c545a3875a168a493c3ad29b524961d6957892470eb4bab4921875a5efa311c3ad0c45247e1d68fc2923b0eb4be6491b875a5642316c3ad0c5924561d6944682570eb40954913875a48da47ec3ad25691aa61d686a8913f0eb444f48ef875a48023c8c3ad0f211c761d6871c83cf0eb40f348ed867e519cacc960a80cf05dc35c80668e8b07bc3a292e691a3019413d935e8dff11e4afb453d8aca173a213c56d0cb10eb6213853d0dfd05ee0bd83ac914f4ed411648a384f2539a448c0990422016c448489985164a3244ac3f1027a491a448d3e102fd222e4e483411399221e350943e910b166413a92768e9f16bc3a7486788ee303a164c1f50591219635683768a87207c3af88f88a7f055468c44278a7e109c21f84331add109e6be84271b1514fe29f854324c6219421f844b191d219664f84411b151f26290948882fb219c3e48865100e05f243fc46f2efd21d643a830d209521e602092d68e9b0d5c32185e50e9921862cc8884891b0474254848c8ae3165435195528a4f112c849450588f623b21bdc30d1e690c6639085e511a10b260aa9534838705e418c401b8036085410b8013112a0b240e1887f0ae202546fe41c38a0a225416488a30e4e085410b837b03862244293828900e60dc419f821b042e21cc44c96a510f1149e44a837b0a0a0cfc16488a303862244a7b87cf10a21c9c10d82170b760dc443996bd1131070e1b3888703860e8445341c38386086c01282150026105c321888b1f7e0e54477437b8a0a225416488a306f60d9c44383a10726229c20b888a8a0b225416485052e461034a774505842a085c282887e859322540e180070436085c43c82c91096221c1a288fd06f60b3c293887e8593225400d8215042e004c164887f012a1ab46fe42c9867e0db4356889506f6224443c82c9110e054c10a8217051201cc430491190e60dc244ac89505aa001a487c39f0191242683990b106063ed2483ce711d1e0c0c750489583862252480c5cd0511225610d8025042a004c4808fbf1f560c1444a49019202051c413490186060c340a38f1e91fb086c10a88fba10e3eb4181906e8a4f0db42e694ee8387149c1d281c291f307ec08148f78e5a185a47ac5e5108922de28a88b691e72084ad248f19e663c7c1818ef491df050441348ed8a264cf2475c5950cb523a62e385c10835239e396934e91cb02dc91e48e18e42190c1ab86d9273653da46fc5130d952376072802890db07ec43641078d72041a46dc47f03f64c6a442c27f24ed0fbe44283ee8fcf49343f348d98a0e17b44c348d78e421794a1648d58e2a1c2c35748cf8a2632fa466c05129591fa63f4822c8d3b16bc10b85950d3a480431185db8bb6106a465c6290b3a541c1798011045e))) (q (ReplayFast.packedGroup 6 0x43c62ea85d9136943ae26e929ca1c7137424d502da05a00f401c8e5ca1c304f409c8ae2a1bf0dcc32b972898ef11e463b497f92fe3bd41848f32a1af0c0483950d5861a3ec2865c4091d753eee135825d20010f661ec858729b135de06a8c3b027a59b46bb849d1eed25f64be8f2891e323c47dd4d99831657344894d679b32359c1aa835d16b1429660e836ea14724745ef50a185320e9a7a2c651113d273e7a28fd692ab25544e740a788ca118c42481d903c6029a7f0c73b0ce23f82742c38905ed399e794830d216135061a98359135523c67338f2e904f209c4784c83990611246a04e61807e3982435c86b1d09427eaf09581095e468a846c6fd273d19ae399866aa113112485e4c8d876a323283ec19520d70ab4830c8491351417e40b871c996f32dc4245021a0420b64ada4bff89c61c725e1cbff178541760f382b90699415e26992050fe64712825c07f208f1ffcbb5835f16c14116842907f0c06420a81bc2db206d0b3616696a89b3700e46cd4e61806e00ec7304c9b936a0eac03f84228c6b18d4458453d8ada14f21a7cb5b05a62ce21a4cc9b06922ef41a789aa86373f0418d48c39f0a401c4618194a06f0b6451b4c17a06e305a596c2d5165940ee16782db142d40de16782db142940c64588468a05b3a4c01a8f22a04356d41678aeea03f45642589150a03321cc2695017861a4252808c5312e650b16a4e80652936036c162500993da22ea803c011256d0f4630f83d09ff3125c2db850a9fdb3cbc7dd830120e93f861b496ac9f9f0c04837417d8a0605f22aec71f0ab93e860f58fa09e2f145478b4fc986ba5a4246bc50711ad2316a4988c48abf158c2af48ab9f8222aa450cfc1114125be318896e8f931cd43e44fc58e524b4a7e1c03f28c921ee23b933890e321ec4384fc1ad7e006a24fc4dd0ac6108400f8565093d3ea6048808b0126006c01448fd844e23f230cc1eb0c3115761a896b687a715741e94fa583ea54d27d0c155241521e6393932a8a831c7c2a041b19e423eb41869086834f06c40d388789b3f51546cf8b7a9f3b3c5c28c8b289f2f515478b8b189f2b0d9451c4f85801e4a827c0cf8108765d8a7c0d10d084a4452168cf231f5e0c0483842cb85960b427a9d0951f5e0c3479142d185a22d4a4bac97529190b464ff82d1166538f687e8f490966445a6fbcdf715660d645ab4df786aa0d4c53f4d7d888a42aa6bdc3392dda1d726b7cd6f1ea535566aa821706690a8e156838905452f3e2528bcf229d35d66ba8df71afa094c6bd4d759c7a490c1298d749ee73dcc74f93351d2d3dce7b98f75a11611248574f73888610f48494ad995b241fa7b6ce2704be3f5a767c5311c5338a47678439087e44126fbcc450852097c1248df687130e241564f6596d22d4c1b18a7c9eb30d841af8abe9adf35bc1af8365180d3d4e5ab8b7906c629fa7a5cfd718be43f27a2c261222534261388d0891775bb445d4f3d86ba2fda79dc35706aa2b1a767d11521fa11148884ad9a10a10ec83d4aa7854a5d7a54ecad7154e2a7456c49b19d9e26c279cc29f07213cde1cd82a29c534484880843b2221365e09681e6993738a453e4c91992211142238c9a9923365c2248c909e6b346c78ec44918fd0d261af834915353c6e52e835515c12f0e5e18ab697ff2ffc5414f178a36147c6164b4196822dec5bc841716953c3e1b683a68f1f1ae43c74ef396f629fc5b38b572e262b923c7c7250f1d3ba638f86430d0d3b9ebc680172ea116b62d6871c9c7f532c1444db7a8aa56ca218c4311b6e10bc6df4431889210c471f4d539aa6383480f824d1f712efe9678bbf2292250a4b2c25f2015153639189650a993b8e72181651ef10236046871c9bf7089c04d806527be255a413c135104d37ce99f82f090a70f7c7d68de104a63e5a1efc3df10a6097c12e8df292df0e34179496d815a1072125c96f12da092a060c957048102ee05d80c100511af66bd8e3d0d7a10a47174d539aa637ec1248de69dc30e344924ed58c4652ea768c497081d3b36361871c9d5f540c1e04e99844e08fc47ec09b11f92c26584973e9b3f144c6cf4e95876a1d7401481e7025a0cf2738c1872a5d2236446890c9ccf0c3485f4e6382a65c1a5e1cb5b069e2f0a64fd357193d0d2e53f8b5706962d02714cb5306962cf2703c5150a1a2b8a476c8ed1c5137be5be8a8316b62dac5b889b386c626ca6cfc51f15c9366e01e8e5a9b330d641a9835b156936368588f29060a41ca125cfb5203a092c83f4d8b8766079a6c4cf991c11361e83f907d084a41ea27cc4f9164d0fee2b583fa9b0b10a47684d81a9561aba6bfc56125ed35f6823903e9af71af471c4d75a07210bc8224d71883e3aea6b7d727156535b62b985ac9ad73abca934d6794f20d5c540467d95060d745be45ad8b5a19f254ec4171539359601e8ef4932b1634b494975932a25d41848f7e9ac307cc4f74d579aae0bfc1858f3a9aaf3dfc17e90e89aab27b419c4d0993da0cf25e8c34517a12e26684835d171134266848a909a7734ec1424d5384be094c7ce4d4f81124dda6a6c13d027e297a366c58f0b2654b480a46c987221b243664d49868e29826a3c0a508d534f677e8813292e57c269dc5af123d34ae0b28f7c9a4b0aec1424d198d920e42683c70f1a0d342e97a86af0ce20912684c3471509) (q (ReplayFast.packedGroup 6 0x46b24a2c59925a1243e0fa83ba89ff017427f490d955e3f1a446d11706063f5a43ec95726bd1b8e31286e311d521de17f8faa89f31c54a1841e183c2143c27c47eb95522f5c4cc47a19cd60c04753476d90ee1fac55d915308863b0232acf031fc9168e237847d147915ee0a98bc88adf15bc58c456988de303a1f4c49d12850eb68a3830321990d2e396872118590d26acf87a0863717ec5e041a788ce4bc20c3d0872105018620680608227061c27a408988fe2552032c1b50ed901862048349080601840d3831b2f4a044c08582ab01120ec432a80651fc213440848041099e1a9406283a1072614c4ae5834b004a365c095888d128615a21a5c8a505e215ec58189431fb624321a4c40900c2069c18d97a50226042c15580890762195408484cf0d4a0eb44528d97104d0c6e030811306920c6c0448065114a02f40d384d10212042c020887d0b460aac1f4960106962abc23c8a792d8629d243ec69b1d2a0dba1a4c40900c2069c08980b110fa0d2432a88152946340c68294a105f6329232ac109021642721a4c87d034e018426881130212042c0448065008202c405e84030caa0854a509341114a3c9446a85630b4604ac03f929d249a0d246c3465598ea243c34988bb0caa365c664465587d23f3c32a834a90fb044c030810902160dbc1da909d034e0dbc33883b500c213440898109021602240328041018a02f474a821b10e60eb443e9582921f23540d8904b07ad223645280bd025643c49268e710842326c2fb877d87d613c21d6c57b111a2c0c94e40618226010404a90a100c1018e3018f3080c310240898041200e01840a183ad036e0edc14981951a1e10e468a40618812044c02080952992044c020809500c2018c05882ab18ea0b160d781a503cd01960d381130082019404a84d10212042c10b88a508121df42d182c48efb044c0208065012a042c084949d042e229405e80c50d4a1df4162c2a905891df66cb812b0f220ca49fe877d0a56250c15a82ab0ad359b4409957b087210945e18ff4834f10240d344878e2a341a0d3c113090e0dcc0d3810b021215a41d882ab121e0e7c4a2909f2c01243e08983730556311c1e483b10212042c1cf82a9072625141628ad907d22d0432ac47912f915a624383731ace58046b3848706e62b620d3c11300823e1448781a70226010404a806500c241ba0d3cd67090e0dcc83f907b022601046828f850192069c21c9080890f43240898acd076a042408580c5128a022415482ab090e0e842b4815920f915a61d088a50ad2086c2bd8655219759b4305957a890f044c05e810902160ed40208377063622943ae8d97066a0ce438a8679090d43265668113076a02240858109018a251486483a1017a010415590cb114a1d7483ec12b27fa41f426990d58a5e4fea865c569043615ec32a8826a1930ddc6b38ad8959b2b340898041012a42861cf94c8959b044c020809500ca006c7c2875d200e0ddc566833505ee0e64a64509d836a25127fdcffb2db5365e0948d96a10f180c842507d880647121d6c041033e06a41d6506f832a2f3e15482c0977f1e440a34931842e0ca44984943977e250c2588bcea0ab04f41644ffb85b257aa7edd57b04c20954ae94eff9dfe29fa7e3ca75068229e2792c7170e1a1aba77fcc6b14b93a6e7a78fdb06024322635ca77283e2a0a557c35918d52a7e54f8aaf086e11247aa43ab84760eaa6c5c587275e087a618d0a105591b8631a86e097d73bfc7fd83051f8d2f0e1308c5e960b3c8c2508f2a949f56540c8c5730321262e79290d5213904b66648629025a04a46c582f292ff25fc0d848c38baa1082293cf21210e0c14837434386863a4c293908e86870d0c22284471d3d0d0e85c84491d3508061ac835306862a5a089c4090402044c4c580d72232432c886811304024a0c865898b01ae44d2100c113227221dc100883987920e7c1d08530840344e443b81130762432c41c80452682158cab383ad0742082410085309073401cac98f850226432c89a90cb227221dc271840302260ec44248c4308aa107c03288b5136a175439b90de8f433f8c3d08e788dc329cc09c89dd05aa2b7231ac2db1305092e18691628227044c9a0859d008a4bcc1258d67067e23547b98403118601fcb8085650ac644e486597c3155a107c41c92a5003e0d340a582f51aad092e08993410b3a158c02292f31ee644e4865922f151a092c5568c31254a052caee8c35160a55bc25995b316cd092e7c29129083d044e7b984032272432c31a833f0dc216ec917907d2e0244f41568aad13524184618811300fe23449888c71149e07a42f3824b07362f0c2f295a08dc318d47b984032272432c0398fbb20fa0ab44d4906118e241545f5931120425b6c1cd86e1229135de39986ae8c6b3dcc18d84032272432c89d837706de1a6c35586a52b960ed42ea8d7710ee2ab415689a9015e4184234959509c60a8c31a4d77899e54946bb51498e5a53445ad509fab8a0c1caee501fabc2427c80f513f8c52196a89ec5dd05593f3e7d68fcf1e4144e6204840d226f3dcc3058a52a26b0ab42ee894c9d9b1cdc766513188f24c42894c4031092065288dc65b13835c7431145d58baa270288cc0dd131544369a08563083d43ae8759732a2072d9c23f89fe85db0bb419e505faeba417a582c2d91609) (ReplayFast.packedGroup 6 0x35fc6768b2083c328ac0f04f9d9f2e51547ce51b581ea399285dc50b177541f60a394ad21753e56130826d1b853b865108f949c9b1cb429f4e43a0fa39321fac3f5206130f6039935c95732ae423b89d09853457c7218fff08c2462a589c4fb0a2630a2280c50d0a02146461e4973962625ca4a4c03312913b36a6491b49457145451543ab8bf20eaa594c70716512cc61d88ecc8abf3f042af488984362222460c2171181269e0ee89a68bb71cec2ed477783da1dda1f7c3cf07dd269610b89a4912300b44484b298e223b820f0d4f303c22ca2433c867166148062e2841aa3a3171420785b70511447632091d0977744741444b1386c62eea0b6c36502d91936589847f0c9a2c4a433c47f10cd42ee09084c897132e2416a96048ea700bc6b484b30ea60072812d0bb20493c0e0fb8f02a3fb22a48f950079e96401c88b51fba72608e438a88baa3eb0b5451251f1844e47bebd08286811b1c2404651eda5a214f445051e980c223b268ec5151a39479e3208c24a3bb279c4ba4e4b880e10241464e339c66392a765cecb1dca39ec2308dbaa3b3534c95951d79b2e0bc2515c51f1455011e0238db8a32f1bf49b5446388c6119438591968bef0fd42fb84629f170c346ee4d739ae63e2a471c8e3074d47561b5828905765d428e9c2dd2d61339617588a080d3473c6728068991f25bcbaa8c8e81cb119c24b80e4948711f42378a42947f11f42378a3ea3a319840aa9551097942ee786830d1f2542de20482889ffb3c047fe84ab200942ce8598f2d095642ea706ce0d216d0bbe17783a6a13339047fe915d08c246127dcc231115d38367068fb908c242628dec011221b4aa42b6939486230dc4886831109a53ea61cf814a91bb11e446e476582721d94b2c43ad875a3f8a048c0911f52433e14d87709ebb3d7418090cea36b006c6a185248127024c030519f8e6a52228cec643207740ec59c82d5140d295695986430f5b29543d6519b91420bbc3b84e179c760c0c70b51999f7e40941268e12a32f07642aa4a5781f603e46da4a2b8a1230f250fca1f1456295a074c25304923792053cc71014d01ae03580e8a30700349794c23984631c28c0d40313cd37b66fe83231f9924de49b901329ae37b26f9cc69125e0afc6f9517b87620d9c48fc91f05113f367e68826945727c452d941f1455287e8b68a1f2daa2784bc88a229c1f1bf470751758966422a8b9c8a102b61dc63b882c09ba7374c7964e3f84da09846f34a2986ce38fa2a1c5430a8d287e52c8a1f082e28a28b6c9c913b2272c20b89da8d131ca4344515584da09846f14dd39ba603d473451539ba203d4565515193a20b744d5514f98160b7452d4bff876a0dba4a4c94910c515462a88bfe834f069c207514b89a20dda8a4d767094a5dd289ec033007a370a89cc1552da144d605f80c70051324e1918c68964b270432c456f99262c942b740e588ca118c072962e9d0303d47405129897e127288ed4cb081d357e0278d5f21bd4466138926693cf11e44f3510d86d6244648884d2a2170ddc6c7c22f05111d2e3a5931285db363c1765105844e026a87dc28906d6247a878c1dd07160cf286fc2c311420b0438a87110ee2049492e50c9ac923ed485682671c15430e3b891f2a1433ee485b82671c192af64a381470eba049419e42ed91420b040f182ed0ee101a624b823d2bb201a42354a419eae317c780495592aa11dc55e49e788fa11bc520445b88b6103a46ec47d14b1038607088dc8c9b11cc4f3458f803a163c32641a3835a068c0f34947801e251a25dcb0713d212ec587509f8eba0cf2668c6c319a14276346890e94331c1c50c508780324e5283ed19f20f9420628d851915d141f68a584a322b12c9e28c851b0a022c9a726d1a322a2129c8cb4e339c9a38cc2518e3a8adf324c2b7506f8b7a184a825c5bd24692c96280851b16492ca659485031649406e05b81009bbf1264b8e8dde9f070bccb8e892e9eb347bc1164b1393de11dc589408d8e1e1c5438b808c8bb317649264ec7ac062e7a6edcf5917da0d946ed4ebfac0e4b8c7c184a71eb92c861f584f495972b2c5908ebf1d8d401e87e84a7221d3f964be907e924b04944924ac7958e0d5c4d54abb887a461c2548f7c86c30d8455d44e9898213a2757c6e508a51c963928eae9fb717549194d47813e351a7e3ce5d01ee3ca2712c42f1c493e560db937a9f0b27ecadc8a02815302a42104f8188f606027b2cf811eca2aca7c0c35d06aa301a756cead1f02111c22491209f033adc2228eb29ecb0d5c56b4f2583da275a781c1fb03e2270a426c84d0d092c46588911c80e3077c0384ed392460322756d1052202112c7564ec19096080274ace2d061a372a738cf651da626ac1b28bf69bbf248424c436186c20d7c7ca4361939a0d844ec4ddb9eb22aaa6c3cd8706120bfc6ef4d879c420bec6f64d59a1863f4c18191069a2b345412882691be9345670482572035343e12e82691bc9341e2248e08994b012c9794c9b99f614b2100c20112192f5e7c0910521f643f25e0c43722151b8e37188ee959b165c983488d91fa0302263c4c71605214e44690c487bf14449be42639f6a382c131907e86fb0df442983df1bb51ebe94c87af20fd2aee4e28a0506c627ea38cc5af0e312aa6b8492aa94eb16542e7499980f607cc6ac47918f22)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x436c763c0fb2f2935de3388d769d83101c8694eab855643dc36e8eaa9caf09d472ad18326bd38be13f92f29c1b1374a6e4e0584fa01826f3c27d0265377e1388376913b1c7422993d91139136eafc849709b52b1e763835706aa2a4237bcac71e763cf2070c0e10ded36de96a95d69b37040c47c91548e071c0c1e146c1abb6273235fd7c51c5e3d6c2198f548b871bc469e86c10d7e170a6aec4c303cd0a1e14380609a7b268c3784cdf848e47a2660c6a5287d25b6931896d037932762b28561210e4aa21f7d21f2906507203ac07507dd2fa64cc8be881d303a49284c9b844e026c10b8f44991f06dc3c84961839e4b8247ac07b12c107160a98345038920ae0fa866106c6337a407c905245d20162f6846f11e913667188e490966373a241c3632139072e33086b7090651c44028807101e20ac0e584d8991321143e987610fea57240814c8780c2044261bc06102292fae396872716f12eee1d894770cae04ca012c013004a051a58bd61f02952626b7683370c52106a4c2cec11acd25ee7308d9a92c30d64a2d4921990e4a8c644491f8b22164c883466f8cde25ea14fc2ad053e0e9a115c5a90455238e8a291330866450245ac4451ab921c69e88b248fcf0b8cab6952b28fd1b2613b8060823700c408d4677a0ea38141338faa8c1b255c45a45dfabda424a2d6d2971ca904ce099811089bf3a84224909488d7105c530413399c204ca188d1bb1e2904ce088813304f209fc12380c3017a031415495a30c1a11ac1888367078e0e4cbe88f830d9a10042d6966d10263bf4af887ff00ba484c09e843b1e110c4626f839b08d604cc2e6827908020c422d6c0eb1a79137e09985cd04f20dc420093df2e0a5e1c2d6446b826617142e585cd04fe183413c82a92b46031405e83f727be177c1b383c707420e4c9fd90d51f06132c235896701fe137c33b8b208bbf04cc1038d4f2e0a4f7c1fb85cb0b9a09fc30682790552568c1b885ad233e1f24373926312ce03fc56185df064e27b433bc0070fd60ac4438460d880e04ca2d6c2a9018a0dc41d38c9d072211b410d88a488d711ac92644df9242137c2d643f7840e037408a43d1a30e10bc8b543798a0e59fc58b42ef9ef608de8c9830d200104ce08880c516060a2409983a105520e6c11b91c12fb254f46498565268a17ec8d78c36846f0aa4581823706d60bbc2678de685df03ac1fe8676846f2c0c14482172e0a4f7c09983a1017a4e3c1238371046a22944b0823707ee03ac1fe93070ac6134c25c84950a5615bc9198cc12cda57c4ad5803108522faa11bc289045e5c149ef82070f921cd4abb84cb1bbd04ce0998b03051208dc191820524aa323a11bc13316060a24191896f12a6086c19f91c10d5626d447e891f046e19fc1d38289017a0aa406d8231264a17d422a88a50fce238c17781e12ad622ac3ff976b0b42133c1fe8db71c1a503430696cd2f3908de4c4975100324aa4b8e84c50be504ce58180eb02660d9c1d393df05520de4150828919f60e449198217046e1c1c36485a107fa14bca4483d082672c0c9ef82a9017a0a2409994771e1e1aac34d837919f60e4446189052996261410397a8930b03ac64d83d183c20f42099c289042e5c149ef938f06e208141e3839324aa48948bd89572aee261445685610ad6107c9448133092a4c1c5dd491f840e49e448f4d918ae648ca647c3c7191d19de33b882685df0aa417749058e2236421e8d57b1cae0f4233bd5f12af63bf41de860512090fde20784d3135a0fdc33b465d8cba0fdcbcd43fb81b203741fd8aac96070aac08844c389862c0a7f9c30520b508ae158805f04553e9e2c48581217d37e6350853d2975247e9ef891e81d303a46fc46878df61a1a75fc2ab18e936d67f98fe2886310c46da4e4b9d7e09b46e84d6da57a392a235cd6d20bd02b6355869b08d626d40568fa69f0f43bc3028f869a7734ec1464fef902659b421d887590ea43dc80a83011f211b3636692709f97375c1338f089e9b4454723826f23210f6e88083db1e99109e2b084269f4f13ac461408d811a13224cfc99f1f4e45642c491569f4f16042c1915a9cab42f472a825320b125a67248de5060638622b3c9690acd393e71f8e4e9caf161c2c185812029387e70f8deb060639621e8c3d1201538763a28b4a9a1f387472b43d19a1e3fbc2d283bd1f963e9c80783d11fe9402e80591a3060643b27f7d0d91fde0c0c8b3522f87624d5c90e8cbaa1df40347c4830121dd2c262a28b08978f1c0c5e351558e0645540f98a36a44f17945bd52238bca281a792c1eb1e49486659782d513f101c627a8071022548560da937ea423012c11251558e062f1c5594f998872424a6c4cd891f32378c1248df48133419404c8ec49b5311246d44f6fa2aa593a717c445085e3dba6dace391c5e10dc6da4f8b872e14c2709cdc71f16384a85dce5d1d420c147474bbb9776069c1444fbb9cf23b7c1868e64978f07ec5e34b13962630b42838c269edb24d42774e93834205025ffc3b117fd382670480f71d25394eab98a649a172354a3a873b03b247cc6854a9995322aaa70dd53b12fd2ee65dc941f17a5326e64d83a69bcf474485d840e9a1f379c72983031c35098e13189cf9a1e3db2132c2651f76273a132d0ad1f6a099483f4e4f92ca393a905c39f06ed481e38f86d69457) (ReplayFast.packedGroup 6 0x32a41858d1e84b3026c12c85bb067e0674113870d076a1c5c18b82e5011e31fc1d98d810516314c6748cb913ed0ece1da83b123950b9604d831705ca0ecc17f8d1e85cb32a404d82590b760cfc17243b3a9560672172c227076a0a2c6308c52833b0b94371819d05cb02c475f42938cc61a220cec3b70766067463889210525067615682e5033a024c17283b105260ed41db86f9190506760ce85bb0136089c1db83b1051633a40ca42e585260b9463e844919fd0b96702819d01360ac42d382930b0a0f341d983b5076e0ec46748bff17020b8c1728c4b18da3154916861b05e50b960ce85bb0526026c88f80f5102a334a0cec2e50e3631d4058829307660edc0ce89208e3722441728c5105260aac7b0871b18ae31e440a8d01089233141858da498f3320436e8d348e371c6c641829298af026c1da83b707620c5c5c0489185ca32a462888911a02347c186830b199e1c6c68248919a0622441808cce9123340c654871b05fa341238dc27f1a710b9662882e51a360a4c62882e5011e3c72371cf3505250b960478f6118f60a4c1e6809b076a0edc1d886e310c24cc41528b810e3636841728317068233dc62a82b101ea2832172c09b1a4233e41728c568e37026c6568c808dc71b8c0478c7b05261c6c22488911b4a0c0c671489198f634d238dcc8118f20c0c65046e3811e0a4c38d86e319210b9617288909d7f023c75f4da18136368469a4ee58c4e52c2554c5af15513b1625f82129a7f18cc8e648818d0609bc9564095808a02523acd49f0022541a05cc04f042a1a9458b889d1a7d0266998827f1c5e4a34652800d002200ac7f48eed1c723b14152909320ca026407a80b90eb2477c44090d1221a40fc75a8ee4910309fc9468eed1102456c1828f5e910309fc35186570d462202776d33104fe32947768f5f04fe32948718e9fa13a3a7c07b90aea1c71ab413f8ca5190e0ddc1cf89829fd33fa47afc27f10c23294736928d1ebe10f47be4fe984fe32949468fe921263a7c21e90ae9fd309fc6528fe9031e321c4c1909d81ea03ec76e4ff7874246727f4c27f194a4a349988e391ddb36fc21e8e469dcb10048974da7897e369a4a7c25b129d3b0e35692d09d6b01742d4825327a5104e16d84129b4f438c00f8da68af705542bd4dd99bb23c040178de4856f17bc15b40cb8e4e032a3a2c1770e8a112cbb046878de61a1a753c36b12de26d2735c2571e19332606a91e707012b3e1918cc8949f2b3c95e8e7c893f127c983800f0022293a567cacf1cd63b6c21f8ee51d4e3bb4183928f1d693a9e567830d1cd52b3e76d843f1dca01449818acf1dd936162148d84959f0c0ca9c8ea688532b3c2178429228610ce2198ec3159e10a46789193061a55347bd4433959e10a4219918a9d872b3c2178ff71fd22b3c217843705563b0a7fbcacf08524af48004f718dde14c2567d16f087e45dc567953b1ee12b3e5678d8519e245fc95e830d1fed361684e84431b09427684e8eda9a6f3fd498048b5887622d2306c7170c19131e0eb84c68dc734dc37150f58e6a43d217cc50f05f13ce61b5806092f70f744bd4ee785763b9a0c4c1891e713c968aa8bc78a8a2f1a594c1f11e491c4e3898b28a1ef0f744b3505d848615b410b856123fa08f26f9d0fb051924c61da89308ecb04f43b24cefa3aa0a32514ca2905192af60128abc89d313a46774abb88922aea4d3c3b720b9176e26589a6843308642ed4d0d9a1a37ca263c1e3098d1b8e371928a9eb33d64a8950f58d865d4a876c1c9015530462088c1085f307dc17c50e9837214c286dc5310ed9436628f94228ad311e42b44fb1887610e421291789f23172c9004f8f83d607b40f789cc9eff442c1b84f6982660dba7b0c09319d13cde14483769e6710047d84f0b81b622aa737c673111124e60fa932d12713766018803b1b9d118679b82ac877b3dfc7c883bd08763d821dec407077a10246ec43bd9e660ef407d8f7e877b3e3c7858e6f1ed20ef42304f6987fa3da2785cf9108863dfa230c2ab1e15046e133805d0062046c10f979308c207cc3c3872729aa5f7a869c2fb1c41427621b916ea10f077c0ec81bca0f3189c261507583c60ce46324bd186ba2f4282dc6a10cad2cb659689f69a7f0dc41bb8271157934ce8e989e499fb1344b8395a892d710148ec489d8e121c3c38a889c811f55340da808f0e261c6c3868717076225aa047c2ab011d334e04d8cd3056233fc3028cfc99a70ed41d883b717022ffc1718d350c0a34ca5ffc3b3076e0ec48db8b8c811f416c1da83b120f2080482d8bff20ea34fc669809b18ae341434a808ea0f3416c03050759bf2416ea6091f101351e4608581090f224414143433da13e0cf406195b69feb036c61b4fdfa0e23c8c18290949fab292499e8a309fa313ec2838b7a9f073d8c25591629eab45348ad84ab1ebd3d165fe92f489ff317c6f08fd509fe3f7a749c1231d253cf609983769adf11e46b74e2d9c5a0c0c70a4d6b82660a32127c037049e0f625e0cd6b222a2f047584879a5da10d23f1c2af0481104e209887b0fc621e279dccdf0b5e0df24a5c4b312953bf612f97929d8311bc53d4457a55a517ca5b84571b251a5634a878723be164ca9182d52375388687b8e2121ea180c8744eab855247ca710d079081a38847608eab1fa2097c2c9840121d2)) (q (ReplayFast.packedGroup 6 0x73426997970ad256e20e6c1cd15890cf600387f702de0ee44048c370e2a0f0c1b883b30126363c19e81330b9650fa1e1c16f01b60b0415280db1012315416043b384460884680943f213d07365e58535185505be0b783b30fee0ee40e68a8b03ea0d5482887d3104211e4b0d88df15e20e94a8541cd82de07341d9c4d1175107360e687f682df21c454587f717560d8c39781f5048e03ac5928ba90766182c23783c318b21f3c0aa8769100e55d40b79485005e25ba1d9cb2517522a2c3fb8bab06c60ecc38d960120fd1c6e0498111040e353c1fb938f0e352c9654587f717560d8cb1b487195161fdc5d5836310e258dc5d4487181262a2c3fb8bab06c60ecc10381112e22353c9c78ba308de444c38dc13323ca103c63982ab23a10ece1d985cd0fee2a2c1aa8bab0e360e9457843b38b9a2a2c3fb8bad28a21f3442387cf10a20d542dd872f17565a8c2f283b28fef26ac3fb8d251a722eac1ae8d5d164a024c39b8bad1776190c1e4969517511cde0498c470e6e04cc66797d110e12c963fb83a11aba2c9469c8657012634126aec7f71f5234945998d5d04aa34e45928cdf06e60c8c5d585bd0fee55ec6b5c3a10cad35760308d2516662c943fb8205022a4f7c06e887d174611bc0744b25964a35746b58ca5190d35ae69c8b251aba1664343809304fe5da40884b259a4a26ac69c8bab0fee16f459980932fa22c941e48c4717522eb42899740964b2eec68087370b3a2c926aecd251a722eac3fb83a10cae2eb432190bf1a774cbcaf44d398fee0e7c69287f7040a49245c18d2515e234944d5813903d61fdc1d08393175a43645c74d358e4251ba692c7f7012649524a2d24d19e21afa3fbcb991a4a4d8c583814b2ade1bdc4d58093128a4dbc3fb8bf4928b2fdc37b8b5306ee16f46e58f211e9e094c12f8f11128a3be2692c4d117ea1cb406d89ab254a2c1cab78093245602c423c962325fe2fe40bb839b17a93486049927898b3132c5b2936f174925bea2f805d2cd1129685984a51e56128c1de437b98b20dec1de83011c410dee181837a89630c8c4b744a5a166129425890b49a3f2d745a98c1313fd2056b1e8d1f01aa205461d4d1fac7a309432380d49a37346c21e8449209d346e745843b1d0d023e0478f688173023c05c4d17811e3a9a683c08f20f12276047889c977f023c5df4d05811e35aa681c08f1e79323e0478c8e9a03023c6f34133811e04ca438c08f10e102b604780ac964b023c59244c3811e130a67fc08f1a7533e604791d68183023c0604cf7811e3b4a2a8c08f0aa1068e04781a289d3023c2744ce9811e37ca492c08f1249338e0478eae99a7023c7ed4ccf811e3b524cdc08f1335131e04784c6911b023c446487d811e21f2461c08f118533160478d96858b023c1624cbb811e417a2eac08f0ba9270604789c09973023c8514ac3811e2b0a4c9c08f132526de04789b697bf023c5ef4cad811e32ea4c7c08f131d255e04789569183023c4604453811e114a497c08f125d24b6047892c9257023c4954927811e249a491c08f1245188e04786229953023cabb491b811e246a316c08f0c59245604789148257023c0954ca1811e48a2354c08f0d51227e047889e91df023c477471d811e1c720f3c08f03cd324616e847f27e532260478d5c8d3b023c15d869c8d031a042a64c838a2e07c49d2925b266d1a2625786889903191c1de4c7f85f60c1c7a04c7d86120ef22f6c1f905ba17b40698c89109d31ee268853092e322a49a2434f92e20d3a63cce2b04a640ca63acc751cd6371a63ac26904a23712636c7112b1248ca630d111231e30a4341918a9253023c4944c5783d65902462c00f003e231261bc00f186d31560498d2498a309c41118c50936b023c4da471b8e561c6a629c6510c9e3c2a628c221054a466a625c5cd051930de00f90ce97ff0a949924abf854a0b02462cfb911892a664ba8ceb0acd25ce1038ff492431ab4bd248798e5a21e245ac2a511d9224609c85172c1a4a7c07c91fe902b04f41de471b82725b34a6881c700e64914bb042e980220ba46bd470d811e446a0f2c28905161a940f245ada0d2375212ac24700c2095212dc24700c1095612d870d04aa11242d6425584b637f4123825504da094c946903c84ab096c6fe82470e3609549468df48e3737f4123928d1c6d1c36386825b1bfa1c6c12a82ab1b591c6e6fe82ab1b791c3612d8dfd05563a2212dcdfd04b61c341558e9c8e1b096c38682471bfa4a34844929284b71c346fe825b0e360aac741471b8e1a091c6fe928d2526096c22490228e2f189c696470d9bfa1c341558dae8e1b37f41238e11251a341a371c271193a089236cc125297110b645a9171085a4632344c4ad07791a1e13a92d0876f024c1fb43b5883215521d9c6870db10ec62f28bf8862f179452642e59e123bd43028f06849f42b42d2909683cb023c6f3828a83b716342c390bc833b2a9409f8a5c813725cc54c8abe811f093c0ce809b044e023c17290b6811f023c0f281db076e0ec461b819484b33e3cad78e52849f4af40ce408f833a4af4667808f1952093c68f8d010602340a127cccf011e0c34654408f999e023c17282591a0a067404d8227076a0ec485b8374811f026c1728d17011e31fc33f824e84b3096468b82e5880e067212cc2591a06340412c8d0318f6) (q (ReplayFast.packedGroup 6 0x1654328840f135a134c2d891f7055e49546c7816f06ee359c2b783da843718a410d88a91982024cb828715067623f43a286a114ea03fc2604745851a3b42363c5850e3652ac08845858d8e161438dc6ef0ed91ba61cd8cea8db329bc1ab8a648d8f18a41cd82f700224792310c5cd297516161cd85848b870dac14245858c520e94b0a457da00644541838f7c839747940088212800f0abc00388a8800300040e5455980025262077c00101dd14e6000877e83a700040e945378dd61b9438e4535a0fe3ca41278e0b212e52d4a9f8d688a6714cc6b28fae8a6700fc01d8f22898313048578f9921711306260908b087e423a260c43b1af912864448d7a89231ccc2e1448ba22e43141828f4881bf4c9406f4489861641fa0cfc827064625fa0afc957048504ae8a48b052ecd047e4848fb52a32399a08cd1231fb20c0c863410b8c0a3e22084c72d2ca25b42002cedb0c0a3b72000c001080200143c04001800a1e0400083fd1065000608f810b101620a4084800102321ed425f849d06022042084c11f1052042c405849102563b94084954d0f6a1284411411f905a00142018780823312a4bf188628177049c02491db00ca067c0d480bb115a057c0f341098b0a00cc1f187d90ff2124429b85391786344c24581192a81001629a8005092220cc3da81090ac61f1c21787bb088a33d44114109800a1ed429a8833023e024c00d84910982208c3e384890211130622287c6891306ec248411f825600143da86270a6a20cc1f38491081e1a8467687c7085e1eec22280a51046137426094ce800b14d44198005094212a4244857d023d12262448533198e181465545338922204436c8822891312440008049091206dca948810891304ac6ca8d310b2a221a002c0050fb21d0429940058a6e14e42be848b091200142ac83e28afb1fec3f28533a98615f4299882c8afb1034414453baa3618a41cd97b6892314ec3f841bd8a46060c10181bc823f188408f84908983130437488c282571ecc29d87f10216202c18680010606550c408410b8a760aac3f84109885e1eec0528ecd0212042c030812b0af914ee29d87c68a9f049c418453b889220cc29ac40708124af4414882d10160ff49048c490f0114ce29d85392fb9126612f821e892b101c89d43c39c56389c2218db2874734a424c435f9b0a464219ec301061a388218ec1f9268d036e0dd82ac81ab0b3406a82af01b50c3e0b780d502de0c3c4f482db15c50c3e0a58061077226ac0b782cb07260c3c1d083c9063a33547f0893f1196337c4ff8b6b16ce440cb06431d827207ac18e833d1b960d641a28b3c867b01ec07d8b4916d6507c5b3431d944e28745268a490a2e508a187c3b9135604e40a58061067e0da419e835f13fe289c50e825f04a60b8c18795f306390d7e09c807b00020d7a19ec13906790d7e09c8b492e1e2cf219ecdd50c0a375a165ca0f067a2a2c1af83a307862ccc165806100f609541cf8af1029604e46ea8d4104c2372c5f88dc287870d7c0b7924706be05bc5078a8b067a0e7cb658af107422ea44488bac87470cf42e6835f02de0cf4923839f15e2052c545813907262e3c5078b3300c201ec6a08c4d1b9603bc1b4815317050d7e1d18a8b06be0d545cc435f87420cf439d83a3067e4b7c1af83c31a822cca1e1caf1175a0cf41e196cb17510f0e5458517274a206c92c83931af22e3a1afc16f141e0cf4268835e874705bc50783c3175211ec1e18ba9067a12545cc816f141e2a2c0f984cf174a05541d18549285220743b4935d00f62ccc2998cd687470cf428a8af115162e940aa816f141e0e8c5d6969900f61f0459945338f820cf224ac33d09a205bc5078f8117510f0e268833c86bf11ec5d4433d97560cf45cc816f141e0d7c1d28bad03f21794363435f867a2e640b78a0f06be0f0c1f28ba887872bc41af8a8b07862eb419e8b9902de283c42787d302de283c23e833d248e2e645d588e50a12132c5d38ba521ea18dc41543c3867a2e640b79397141d0d7e19e8b9917560d8c545433d82de283c19e847d074242bc2f28bac867b2a2c0b78a0f05b62ccc5d5833d17520e841cf8bad2f222bc219ec16f141e0f241cf836707262bc45c187b7171d06063218139077905be06d8181175605bc06d87f707720b3419e8a8b06be243c3e788510e5e16f4b5e8ba509962ea423c895e83031fdc1dc816f01b60b3419e8a8b06be243c3e988210e5e07d42688ba90302153a1a0c41126a1060606d84d108f22ea206dc16f01b64c941548c8681b705bc03092790ad205bc03087f7067a0d0493c80db2f160f0c24a833d0fee036c0b780612f1649e41e1835f05b2060224ac35f1632303c39782d9027221fc3a2839b17b90f0e56288c714d10d060b7806124f21fdc06d816f00c25e2c0a5833d0a623e5c16c83411e5a0ece2998ac486833e5c19e87f705b20d041c28a6886830cf43fb835f2aad0cf60b787f716660cf44b98b66867b036c030978b15c629f40f2c1f50e5e11e428a8549104a1f54a274029805212544bc41cd86aa0d0454d416f82de4d8c04981cd0b9a07340b781e51a0a314c673828c83cb07340b781e504e20cf446a82a526890cf60e6816f0fee0ee462982ab01b6088c45586290c4a4d5c55341e5839a024c2e681e4839b1fdc1dc86f702de4dbc19e8227045e) (ReplayFast.packedGroup 6 0x55aa0f4cd9f182a32a420881e9040a3bcc396930b10361fb423c844c864b13c42778711014a01fc49a41e1818a03820b1c04d23ca0384099816309a20ddc9fd81bb074243520b1c04d23ca0384099928d080e0ff40f083a50742052c047852b0ade058a0f0c0e1018a0ff407085f3009a479409991af080e15840f081ff16c24a34296814b2ad507fe2b0804d23ca0384099928d080e095469b8c9d03fe052c7e641e18986078412a81ff1a6d058e2f981332ad637b45b040e1855601340b180c901c2101c19282890ff647948d785610aca06d415483992a7a134c3fb932513ce59b20b1c0e1080e0c943fd8017003e238c196804d078a058a196c407064a038404f88e303ae1fec66e877081c3101c192832d0ff6176c04f80e12c4233744918771858a082a070c0a50142007c00b84070512006c02691e5235e03842b089e7048a56343889565017e28849c0856f2ad5176e0268407064a0a248f283fd099e176c66e8d8f06460cac83e87708bb703241cf8370865b1fec192804d080e4af4901886b18ba029405f85db065921ae62e801f0142029404f92af02e222d44cd47fb864a013420392bd09a21fec265886a91c7248c45ad621137521ae19681bb2c4226ec06447fb809a485495e91e5080e4fec1988f7f0ee3209c370d2472566225464044c39fa21fec5bb4325864a013426183c5073e33da261c407235e0134192832d251a479426183a5036a452c4358255193a3f32261c04d064a33dc8a5820a865b06ec67b8553078a082a192d28d009a479420383fd03ba075c0f19215235e15842b295cd0986095445a81bb0552368c6a180c902e21dc423285db09a24f444dd832d064a2b0c41386e1047d22d68d78563116a0e7c471846518da11a2471c0b1179e219a45ac04d01620aa46d18d430ee2119443393fb074221ae3548c772ad5219e0ca84a51a3d203e7bc91110616463a354cc8516f614645b346a3a0623db234cd0a506ed1a4618490d28c6b11bc51740a79092029a2e9c5e5150517067328f5708923df2128cf490b823d1c20382511e41170621d8f5089d71bac3114431986e310a211c5d3045509467a7860b1e9108fe32b96b302960ef211ec64b0779042609d8511021102b6267899280d30944123806100d224fc1b48cd52b320e4c3ac406984a2095411e824700c21cec03480ad11fa0e841c9928909d6108c79d83c5195a203c11f442397fe414a11fc39f04a210c2056c24700c2094411e8255047e4c9445a85fb048631948e783c5015a255a187cc751b96094c78842519242006c11e824700c2171c1878715116217ec1cf84230d4618a431a814b1552244c1288c75251a3294ba244238d5a091c11e830f0bf624841d0903b073e101c63d8635029638a41de864b1a810c3e356823d0e7649040ec9764847b108c356873b0b820814123806108460da412a922f047a0c3c00c95412cb61a947e645c188460c3c356839f0863091c030814b11c500e601c8033007e36aa211c30f048e018439d95ad0792279c4e7430f848e018439d830f25e600444338e551fc2596c211809904a331e412882691bfd108e1238e5525e6003c65285c10b8e4a3421186911a2a388c34c8cbb08611a46123930f194a36a41238e55194a085435486910d423802348c2510d2211246e0469193821a4435188e90baa3892354c94b060a1f646d88df10f3605fc1528e028847091c72a92f3001e4c3c2e085c7042a094c134886b249e108c35488ef1e22409c182903490d709a41238e55261e3294946886b23861a8c54f8253085e25ca435c25310d5219e187873b10ce1ab44b04973a0520c148244961a482076455f4867848e0c3c1c98ca500c24874979800d073e4c3c946874f06d2335493788cb10ce37441348ad090cf0f241238061154a219c1ac8f490f5e260a187c247251a018412a8961055e25cc49f839f099e052c4d985610aca090c00c830e93670954123893f073e052c157928d00c208940068011048615b4187d2af1c960c3a4b9c59d044a0e4c00688cb19aa090c1d08bfc92c31cec829893f19aa167410d870c92bf257c3a28e9492bf3784ac38dc292270f6c6e182491b89238e31a85ad9f2a16b211ecbdf120a08f2454c1552cad22460f5835d2cc103f603d81eb0f9e1f4c3b4876103a603f40b34539a7b614e2443c85d044e3f8243fc13d004501560a5805490e302dc532484fa15a09bc705483396ba2d445b18a7b13662d7a418d2f100de00a2416c60b0c0e3baa414c56d0c4a244c1224149809e5edc1d2814887d713c48fb8bfd07d5208e9fd8376849b408c708824d1f79204644980fe90171d14782830b201d20260fc8d2e8ff7144c5b947f7855606bc0d28ce882c7006c89a8163041633da3f8d0e114ba04fc53e47e58d5e268c3388e988f8f157c80447c1855a0e640dc8c71025d1eee222843b1ffd1ed601895328f6710ec62f8fbc8f033f1c07d91b48eff3a047df462d8c5a3a123a2c30718f91ba621688e286670ccc0f346c78ca2193c4548c1c8b63474cadd458585b611fc394807b06ca2584a2943db84be094c7784331a3823cda193c32706620a1210dc6e50dd61bbc37485850d8e0aac678821b123a14dc19383312b5a47bc6b38e2884371bac377858529121b9437483a50d8e0aac678814b0c525874049821b0ac6)))) (q (q (ReplayFast.packedGroup 6 0x1024845840d023e42c4107824f817208561558f72841f052c1d28ce6823f047c030827d02f741fc17f848920e5047e0218403212e103412790ad0812422c1e68061048e3ed405c86df0d92552c3a091df203a41cc857951329d2187c217845081733f9408f81b5023e02e47f2879126fd047e1ee8fe5023b54ec1a140b987ba3dcc05c82651fca3ed4705859307ba04740db84c0823b012433992128173382c02d805d203a425c7f2821700de0a3424b91cf07ba43dc2608f73014a012422788890eba49e4902840509a502068458e0b0b76103c05c8863023e1f643fc81a71e52085431b8d8d10c61f843ab87d90ff2477c19f80330b760f341709119091a407412a90a9041e1d2c02d9523023a123c4a88c030e7e020406881f302f5123690f9119062a4c4c80e4215a11642c438b90a91a5a186c24684b9251e1a949ec859d1982085426993fb076a57d41b881d71a11069ea9d84c0817316ec207908b034e3ca402780b92162129ca5690a8882b0bfc83f40b9809e0854982859d0a76051c44e80b9003e00646bd828b299654dc32d86570c4a133c18d8452834f16ec207908b096612a485890a90e2e3b1483f81310add047e83f81a71e52047c2b741a78b76103c83f8e0b2116218c20a901d0b6e01bc3ed87430fba20dc3ec87f9109e085402784ff21623b942ce90a90a76227483994af1ab612e426a8147003e0484650850b034e0a7421044ff8d06156c17f84ff20e65ae4855448989123ca409295928e971d2c4314763a51e4af41a145719f6a0c04839821b0ae11a666c990968bb7265c25f94cb299e119a2b7c2fd20e514b613e907f023f047c314821b2f6d13fe36a90ae89eb024c96044ef8c261d8c80d44ed8b9a35da273c34d0401130e0a5956f04a112967de830320ed127e865882688ab195c11e4451a41e5d62197c8a52b6d07760ee82d3135504b619780fb025a3782197c4ff1c463f4c87c891f1d8d0226044895483bb05bc8a8412d98be388a08cc0a517ad043610b81d700da043413d81e3023233148f5827503ba0cbc67f845105e20e641c9812d092a5504128844d12fd114645296de823304648f58494888f111c57a80f51d460c0c73a44479c5a378208cc10d04ea47ac223837b02420462223d1eb088e00442d781d703c6077400f89a508a249043858eaa88a304342e681dd088e00442d781d703c6007c4d291eb04ea04847e782510cae09ec0eb83a52ade0b749298982888f043413a806d23d6085c4529135235a09447e78447089b5bcc4c14447821a17346b54119aa820dea086c10d0b5e01b4121832f02b247ac0f181d7089a4c3c5df954107ae014473a8d592a76111c08c444d8b5e01b4121832f23d611346fc837a889b01b49af81e30b320894007928d194a0a9499291f306eb17d46b8410d843a16bc0368243065e05648f581e303ae085c030837507ae09447e783011c2a097c08691350fe104360308e15021a3a8c07a89ff027a27121ebc14b074a416a1bac5af043a01b4121832f23d6078c0eb837b177e01441ba8d5886ff001c8f943758b5e01b4121815923d655041ee832daa763ab2192c1a10356079a177c03f227900f601e803b2b85082e0f581ed22d907fe05b949483d3049456a41e18886293a0b8c04d08120442089c4ef143213b2026c409009903861eb95dd2b8a1814047c30d232901963858554809b044c0da8113009a479403280e1257a0f242688407051a23b40b881a50406023c1fe8d67099615548d787070ac6078424e837a83c302c4278923308c6347c43388150949044e07092bd011e350c0328407079213448d6811282e3019420380e1257a0f24268808f03764dfc089c8ed051a359c128904521c230ea070c08f009a0384a7f8171022606ec6d14171811e0384a7f9203009a13840dd80c90a62027c1d0820b1911044e08984e7037605c2089c01b022652a4a6440e183c20aac1fe808f00ca101c4768c77009a479407081b52fc90786032840717cd058e83f811f861642c2070d2bd01c21aa440740e1809a0e94ab280c91a8e4772047c2ab00ca01348f284071a0a023c1d080710183359c6bb8200811f019420388ed009a4794682808f07fa03045b0807f01ba23549128d6f00e103060628065080e23b402691e51a0a023c1fe86a90a623182047c407009a479495e8d0500ca0f242688d6700e358048224065809a47940b1808f21ea03840478207009a4794099840700ca095469b8561260d0196070804d23ca04cc04783f700ca1344062823f21c23b02032c0e1011e081c26883f702c601348f2813307fa047c032954b235e5c149ef9279099615842b1856501823ea492692b100e20dfc1ba411f81c2023c268804d23ca04cc946840706e637b41eb96b32bd1023e0f08cc303c246bc2b180e1009a480c0b191e502664a3420383fd074a1b0c1d0814b0d320ddc047867f017a0e6c0f4849f249a1154228811f1bda0c54898819f2262262c7ac9024823f43246ec966d05de047c64e904301aa362c7fe41e981c24f7c02691e50266058c36183a50736052c8d7928d07fa29ac27a81ff24de32fa0f0c16301c201348f281e10d864b34ab297991662340a0f0c1e102c601348f280e102664a3419f840701620ff41ee970527be0c948ed81e91f3a428471f896512b907a66cf81e916c2) (q (ReplayFast.packedGroup 6 0x15145f584790a2a10a43a444bf8a26508225ecb59184a0b4c59b80611819125623c83a516fa12541cc8b4c892b5ecc5b444938e4621ba219c39b085208fa0f3cb7d15ce124c24a8b590126079c1699279166d079e24a8b7d16b22b9c0f781e70a3e1794219449389262d620f3cb5903ce124e9cb8a0483cf079c28e8b6883cf2d6410393a90fa220fc3e688470f9e201c0f78919122e179446b8c1908de4e7c2498b75169a2d8c37d86fd0d6a1acc0c684cb01ba18440f38b6f0b06053425e85a527cd12565ac8b7d16f22a0423c933a886742349b64429950204e45734379a4ca051473742e7964e0de458e40f3a6f204040e480cf019a03cc1c3947d052a0b9c9f041a9818e06a45df44238dde467a205c59b19810ffe1aa835715b50e3e2f28d348147028c08cc0931d99028e030838f0126028c1ff969b050604621ffc061071e024c051849506bd028eb4d83ff0816028c04b8247085209dc211442988664492211c4bf085245a48be906d0846416225fc43321791256214917d084a455a1c7c49501021254049969b0146025c0308247097e09dc2018605071e45c225fc04d17ad1256305804d12cd0e3e1c7860b22c10e3e1c784230c16419a1c7c60b209d0cd618583091e110ca61f3845915810a8e4f7831915ed09065378355161906e63e28cfb084105160288055009205140dc8342834323ec34888771f7d02b64fc82dd168d015602a80ad009e014402482ad02961f041cc81a1037206ac0978c2306520ae40f3423b83c6306a02ac05507420f24024805121d21db202ac049009e0ab4006800f00a2010c056838f00aa123412082990eda06e40098c3113521bbc37386ed0bf6029c64684010b410156024804f015a010c02880110ada19e4742833704761f0402a42418482253415183352b6e0652246c5dd1d750e3e0568043009e0a14117805100921232056c0ad092a3ea41b8432d85ba2fd2056c4950d5a013c02482ad00860cb40278495001e003467780ad071e26d2056c14b00860cb402782890572003405644958086012408884bf0086013c196828d00921254b028043009e0cb414684bf0092125400682850b5e0914156829900220bc40278043009213fc945805100921db227fc6911b0e03d43bf82ff1ce512fe1968043009e312a196cfa906de0804196448d8f82052a196c04900a20cb21c6c73b19aa24741c6892489131a444294039ab1249944bc403780de263201ac035007200ac5668037006200b473f8037006200b473e86031cf100de01a8039091200dc6f284071bd2180c6f54489806a00e46dc84071b7a180c6df4039807236746f1802d1ced00d6204803508e754ec3b64035a35625ec204803488a3024c4f340359cc239dc01a8efa882b11e48c643d78b32246c2e743d582aa008a04dc9b108e6026a1e5c13902a6198c17196af18ad099635c877b25c905ee0bb941482c70c046e34149833e409208fc5a51b1502e6314821b0cb502061eb816301723ca4040811f029241fc2b7849d097e425c25c8e0b02ca00bc123817b0ea214d43a08275242e40720b1cfe502933ca40b18149079609920b1c081023e09fc228414982924af4260414982923f940b190b11f6a052479486a50602195c10d90728643166c347416387aa052604080b9023e058c190828d0512083c69f8908824f049c313814882c7101c05c81272a820d0a040c0b902c60204203908b082a42ac256848d2161105605c8081091a42c4244863320e613fc356841489ff122429e80808913020405c84070912422c65890f6891b1a84a5e44898102101c845816301723ca4bbb84b319b242c2040c3d7091202047da8f29017212fc24e90d681031224856811f07fa0202244c3d7215a058c05c811f1c16122427f8717091a09bc83f44ff9e52058c858928d22e912360b183d70912047c05c87170b3a14d425c94a7042512267948fb5060e41fc7338f29091a4a3cbbb43d787ae01240288f751d2d0c8605c824f809e52b20b1c1631e52093c296832087af52b405c4321a15a047c84580811f6a432462f424f82c613fc7944163823e382c0b1816520fe093c35680b909120f5c1bb90b1060a0c848394489823e382c0b1816520fe093c7da81350ae2399a127c11f215a12247da824f0b6e04d42468e668b6f047c2074489a51a0202127c24f20e60c047da424fa25202e20b1c1631f6a04d47338163023e093c2ca90c914f9093e24481638172058c31387170b3a4a3432c86a1049d058e08f8e0b005e42c494685b70fb21d0404090ad01721004182909720e604c431981632552407490b84b9093916de00e908a8ab7101c864453b993a4b4205cc0b9091e3ed4733811f1c16123c7da803109fe42b4864952109fe42b405c90b12152047c705878d0fbe14b4a8f908a8a5b02e424781e9121113fe24780b91212550c2038f72891f4af410a4451a15a4af404043d78b3a48443b140b981723ca4981820f07ae093e127908a817302e43508595080e52ec244862920e60bf483f82ab2f720d0a05cc11f215a1234845808108a202e2246c59b257a122609a8fb512fa0c0483f8cc120e505ee34c8e0a823f047c0bd806104fa3ed42048e6708a34a3c84590ab088a42ba132d28f216105ee204907f023e3ca42b7811f1e52103484580b902f642c429694a0823f) (ReplayFast.packedGroup 6 0x2d9c14c944a81db03b4078c4cf184103b65628bcb02a602e45fa872f14920cb41aa87030f9e1ee4334822707322c640a5856f027201cc03d825116ce17346288288817310a426883b913560e7c3f684cf03a602e458a81552b4a20743b488f515c6569440c87a5103a1ee423f872d077226ac1b680ed15fe0d14ae7866900e603c205cc4d1073e0ee44d587ed0852133c0e9814b027202e2078c227085503b64208fe102de089c2f782d510b902e623f872d077226ac05c833f06da14fc3e18b64817302e423f83b91356569440e881b103e1da492c875f01da360c5b2815502d2059c07a80f082cf588c1d08b6a81db07240e780ed02d102e623f83b9135602e40b788410af6569440e881b103e1da492c875f02d2059c07881c901db03b40c9416781ea064c0bb839302cd03c605b88f88173091c128847f0e5a0ee44d5867f075e17bc16a80d111e61e9c421885d250a02e430a88f70ba216042d385c901e205d40bb82970b7e1d0c3ce45c9868a2f2205cc81505aa17bc42e82271096086c2e480b8902b173449f45c99096091c2e4893f0f8e166c52041d382960ee44d58b19027220541288d41068a2d9c5e5884102de2e6c2f7888702962c641dc89ab027220541288d4116ce0d145e5884102de03441d78671184205543d381d302ee05e45ee8c2705d2173449f82131f16520a40ac13906da1f0c5b34167976e04e41a2815302ce09441b68b48885313441cf8a4913d20e8452685170e5a0ee44d584290726289a3e1c81500f601846e346f58a2a150a053c393014d1bce3598110863f03741038c8f125a010cb8c417b82ee0d540f7815305c60c7c1df86f30dea1f0c0bd481580d20352407d13315a640e2403c537074d201676f89b91cf11fee8df8d188ff35acc0ce83bc8fef393c85044558da611523f6cb291e0635823eec14b130609423e4c9e70dd118e616a86388f8f167489f47c5a7c6472a34ac6050d2a413a002c5fd01ea001211cc00d002e08e445d47b5839e4e622d8c5b11a651ece42480ff00fd1e464d482ac8eff0154aa545b7a99a16dc29444759092332a20cc401050609e42e68111026611d4535877f26de106442a8cce8eff173413c82830266172c660891088eb11d407f807f0ef74f64926412d825a3d2a3b8c4791ec9021e04d84070982103404383f7080201fc38a97050102258c7b985f309ba13243b884d30b9a1ab42e392111c351dc635084d2810f101c2608087049b1a849454087880e3dcc15584070802026c26080810ee23dcc424840d037653249af824d010d1dc620384c10102091c0438f7287f711f4b95408792c6113c15581bb1a860fec875929d010e48ca1fdc7b31ea5026e20384c101021004203840d0ee204444b185d92e92498c92689290ae61e4c310813315b20fec62387c920ae026a3b8c081080e258c7b9924d089e498c2b989e70a4223ac87585a2849b362421d824c8ec74f8c14d87c6812b024c04a4659a18210348d3860b232913e62c6968c89cb024c68144e3858213e4161446d9ff604e481043fb855215cc2b186590aee0aac05e84e3018a024c2988c970a5e081c2728d4f022a22941fd813319fe5ebc23683a687f7132c04983fb155a1e4c207441d817a024c1fb841c85cf59fc173475d864a4992371c6e3001a46f2373c6a51afd12263af901a885307dc985925b1af10dee42984892ba90b4e1bd82d3061210a20ced0e103391aa60f680b7071d18e66a6816e869f1b9c1d28075869e1aa43ae80750a320e042688483899637ba03ac75d0d520d3c5b58a7d16a627fc0fa84d103ce39c43b185e508fa17b442285e90bd607d465e87cf100e1da448584cb16ca120c415935d290a160c31c80748ec703543aec39f0dcd1d261ae81e68e7f18fc32493e6869f1aa427b93fb09a20d3c28c8a7d16a6035473881f5100a024c395c3f716b90d3e9fd84cb1bde34841a746ed89a2079a373c6df21022b8c28f8b6a8dbf381c36f851b16ce1b7c28d8a7d09962d940aa84d10742079c5a9872b2d991b7e7038ae509a2381c57284f714ba079c870814b06ba208c12846b58e4643b4a1d46b3809a103a34cc66102f91a3eb40826d04c237aa273c4e71acd1a1e0da82ac8d070df498782548c1b07f40fd8a388ae318342b844ed86d613b233cc00d23f517b623785ec8cbb1c9c825442d9f6210b232ccfc112e118ae2c18880812b09f404a43f58ac20fd224cc0310931187e01f87b485d3007c174461b8b321a1a263c1f512ed0b2e31584c682df05bc16546119382106a2eec36d1a15140e6f688ec8003140c00045cf801a19722dbcc5b145515c66cc888c8adf0d5449c4535867e2612296c7331a790f6e1ed925e897b295c70443f58ada0fd224ac1e31a0d10ce12f8ec688530bfc1858ef685a70ef471082fd06f5079e54082d316d204f411f839f03cd0b4e1d081e788662de45ac872f092a309416984bd040e2cdc57381e700c25b7c058839b169a359c21481772ec112565ac852d150207d45be84950a3a2da2296cb59074a2b9c0f784950e5e0f043e987790a5a2814472851b16d114b62198b79074a2b9c5408b690f9204ec28d888f16e914762f2851909ff42347cf449588662de423e846f140a0edc5b1443388f2125457384ff16fa10cca0f8b4c8867125421944ff87362d3424a8ae702ee))) (q (ReplayFast.packedGroup 6 0x30d2238c4ab08e112be9ef925319fd12460408c35090e3f8c24884ab8b1a4512248c081090e3f8c0308e3101d611c677e805d08e112361d080931775121e0498b0288eb00a4184914688e31004895446d85f64332016c02d207105fe8f19596805b016c016808101ea094cae8817e885721eca0b927e885311c49e6441d883a110c2209120883b3adc21f8eb285ff149c18582ff1e3d106631197b6859705140a581472a960e9409087ad05961064ba1815519fa0cfc20286f888330b2c0a583a50f5a051420c89472a96006c33784cd128256a44398b810df2398a165c14b074a1eb4959871f083a3c940fa81f3141a0b2c2f78523146a00042659742883b052c1d287ad25661c7c20c81452a9604f42ae972d17025d0c90291c510e606d46ef83fd0f810be609e819505f21eb420e92b301fe4764370825106e20e9412c85370cf65d0c211c7272e59107617c87ad074a16c409e8195083a1a946b6851b1eb63e2421d8f78883b0be43d683a50b62146c09e8195003605ac4a192bd1e0a0ef4ab284910606345c79f42f9827a192c1de84550a323e2420e95a91e4a0be439696ef096e12041d483dd08921a4c34f94830d7e334c734441d827a106a165c3a50f5a04f420d8203074a1eb43258519076a051410183990752552c0ca8e2105c62e0416587090aa90b2e4a3954b19b6128455e827104f24694302900a82d70b2cad484cb02d50b2e2408895248e0fc417c841d0f5905ae24e97430902491c1f88423074a05ac2d8865f05963e8419f896b0df1108e20c8895248e1eb420dc4d108a905ae9238195074a334439a85b10e3a03fc28d841d2b520e9412c889507e21334ba1849d02aa106c0b5833f0df210140eb81e3092a43d4493441b874a16c420d8766883b0e9412c85b1248e14443659247074a16c428883f11036106e92c8d7907360ea217cc50f0c965a1417c4419828a52b21d4d1b923ea2e32010c0211fb90e7618382fb1e850e1e8c9918509563dea1c1cf8322b908f609e823c86730a6467d41a192fe550c0d0432d82961fe204ec09d0585090636c835d04810a8e2f2851317f50a5e6ed8b50849b04f4ba541d384fe0dda046c08d09a50226a24864d011204e41ae82508387077c0ec84fd09e100f601e8efa8363065404041758f5a147c2d84029849a00a482d41678a26147c15140298742059c0148401080e1a840e981750dd2279c23a808682eb00a414b840703a61db42e2801b08021a842ca81c30362106c919862723ee077c0ba8468836306c40e941c383a6101c0e1876c852f00a40e984070eda059c200884913ce070c37441d382ce00a420084070d421e4c3b681d310920a564f3924d0dd1074e0ca808682cf37e420084070d421654126876d02ce070c0e98ced0ca6325c312923309e207540ef91b30aa9074e0b38407049a1db42658029074a1cd46a185550426075431081d11b21070e92681b18ae618820b3c029049a100423186a1080e1ba452184cb147e1984013840d0d7a059c2dd808701f6199431a417581fe021a0b3d3fb2f720f22014c0290846416a024c5f324c500a620681111bf2100435080290f66021a014c6a10b2a074c2ca86a1080e10340b38df90b8a05d40e181b1052a1ba43fe8817249a498c2bb80490052450414b81dd09810a5e28d850d192e0e945364029881a0a5c0148f79088a3df214bd1c71c8d00a620386e9014a091c075840d01061d443ab91df0fc20a5c18387bb04ea012c26985cf00510a5e2009161231a419c2578fc3200609d40438eb5209d0a560e986e9102e4934931857700923b8c05d84451a56391a05dce3102ca3d5a024c4d3009202ec01c41d38ef61bbc2db41c38ffe5dac37f836303631dec5eb41759bf2059c20c808682cf37e420692550d421cdc32b410d86fa2d82037c5af00ae09d408688d100de091419381a100ae09d42d7806f048a19ec07e821713da4b3409682a9090e134c87a841d2a761b82096c48d055901be02b8275021a23441d28019046a01bc0b391cb24ca1c543848247025a2f5c2748ad082cf0e6c02b97d904ea04340d04057880e4d7c036801700ae0034955810d11a2085c2d780fd11360e949688405183a0e6c72b926524de24cc36682ad010e11b47fd80d512be09441ac92130ca9043613c8ec301fb03f413c83a10aca158c10b88e906ed03f62e5839b0aca059ca8c80fd021a165ca9d9565259a1db419c82a90e31059e07e83a10736165c2cc81b105a6094493790ff01a903f61d085c70b96359a079c905245503b607683a501f903b656280b917ea292419680ed17ba30b44ce89a110be1f4441f87cb0f7e1f4c3b086b90e5e07e423e85e506321c947cf86490c7e17a42f580f30f0a02cc3d18295070e0e0c0e383051f4903f652480b901da2f7458c832d016e2fd4524934d0fa61de40bb81f9032604e456240f1916614da076c0b914922fd4397832d158a0d5438187cb0f4a03b40b79285051e03443e987790752059c58c814b027209441cd8c2d0386309c67d817501e20dac0aa80fd16cd05d658c80b917ea1cbc524832d06aa1c0c3e98779185a070c613921f0989059e52480b917ea1cbc1968ac506aa1c0c076816f0fa220fc1ce8319185903b605c8bf514922b141aa80ed0bda303a076cac501722fd407680f102aa292407385fb12b2) (q (ReplayFast.packedGroup 6 0xb2caef431189a211442074237986a424425b8603212505462c884f8829f053c0a8874681c3038411b424b82a603a20dcc221044608bc3b140ebabae206c423881d10a20d7432196670c0a36da074c13901dd020e425901880b357e424e941b255d012604983d9009201641558de480b3024c02483d9018a0164724821d061a373ca80896880b302040248093005217f2024c3d9018a052c0dc8059090e0f640408171017a03a402480290006100435687930106097c8018db52b2a1eea041d26d01d60d3c041831119ea36d4bca824a862303ac7ff979522bd020e7b595951ef1012607481b900b2121c1ec81710006024c131834f005249b4041840108be3b8c0b28f6b09ba0122074c059090e024c0b880e904c600a4001857d0b1603ac803808302ca100423840e980b21ab40dc837703720164243809327be05c400180eb24aa4894102887d01d211b4014926d0d5a1e4c5568db50622317a236c487012608140dc805927be495443e970519320e4c54c41b988da024c02c810f048e121c0b8800301d606e4936840108be020c0b284719e025e547b1408381d6020ca7a87571e0240143f0894a837300a402cc48702e2024c02c81b9051901660b88081090e571461c80eb01264324a7a83d9018a11c402c960088e30594af14059812605c420780030102121cae28c3901d646ec23884971a424324317878b0f560abc16f83d9069e5e4c02c94f518be0314058833f2b665cbc57244718d2a4132236cce107b106e624680930266043c35293df01020f6405e80c5251e0aac15494bf1efe0cc43748289065603fc0dc880688bf000c07591091c7a525a22ec49726be1aca1ecc09302210ece707854c875b04e45704309a4ca0b4a153cafd15650a7e10087152e1216cc29a427b8e5e0b6457286df1c3909d60a58251049b09341d9426ba32e2382115cf311f7a0c1c842415f80660f8a0a0c52b166214c208dc0552a51043e014813281af4f2430940bb8bca302a03ecfcb1f19014605e80d724360a7a012c68f28d1008e00180250046083c1fe81e90d92551c19f8407026a01447249163200a464c27c811a80a3551c087830321ca439c01cc6050101008e0018025080e4c0c1fe803900a207a4466813502962b544a3953b0356048403e84d327f60e942aa87091af6472c88a91172222443caff84a30daa2b245fc857b004501f68e284c90e12020492091cb2bfd00e602881e90812052c56a8e9303560484202930d0ac2167c146815e804b000c01d840700a2009403e8039017640bc7cd954b05f640aa05dc40700fa02ec087d0010102181480140bb8072101c02880bb2226552c17d90e48177102401c80512a9602ec71382fb1c3102ee2d3803907fa00c405d8d8b0b0e04d41a3811b221102ee2d38587286e477c3c38499010100e6203803880fb01f401cc081041e57a2012c0030076014431b80bb004a4a342cf82a51a02437c040814b074a0e7c3d6864b248d0096203805103d254ec0a581471d2606d448a80251cf2400c2258ffe804b052c0da802500720c0c8734039928e23340a08039060640aa01cc05108124c1c1fe89350ac6117c21081c300721c3c087867f006a30a41ec844b1db5050631b8141086e20120a0c30321b902ee00181e90c6e000c203837b00fb102444c40458102101c20480448077091c001928d00750116022826904d63912022ce2704da444a01dc00304b6156a016c1451111000e0018401096d000e0408c35005a00ec23880030102305c01491471fee065201dc08108e2000c016803b032a1ab4034839f21fa29cc0a580ba80770184016c02d0102000c23883f1248e22541658f56805b00b4040803b04f643f201dc33f005a091c001807d072601147f18287007631a4236403b828219fc49f8cd50922546c01d8f5682830c1c1848f57162e451a03ec02d00060a047f188d1067e0e7c2388081060e3d5c0a2952902821734a0d8b88808b020414091450c0a450a016c247225638c402e802d008a1e5c3aa822a808b103c0168275207238c489580811d6a01f2016d145225638c402e824701023f8c2c6802d01ea5e4a016c247228a3f8c2c680811c6200c410f878723be103c8958ebd0552418c75a903904f211d487e40038102000c022802d04fe30d2016c02d00c238c2016c081186a000c016804480fb0a94831402d8052451c4308f57194a3af48a28305219a1b8c152802d20c50116001807d008a103c87e930f1eae0c2c0149146808b01f40018081008a4bcc61a407da1fa000c42482af2256020412384b704ea0a0481c855f1c62016ca7487970f2a1d543cf87ab00fa0a9c926880e80fb020475e926b01ea01f41aa82de8457020415594df1d79000e1d68fe3055e02048a2858d000643f4115827b850630d2115c247225638c4207849904f21e1cb13903880073f8c8a2858d075a091c83582af2256020415490630ba212ac71884b704f640e42d4805f0456000c22e44b7986a0202255c33f1fc601cc183828d1eae00a4aa18690875b3f8c1d690fd00c211d420743ada28a0204302914310ca0abc89580811fc60184718825f228a163424c878723be53a4302914307261ab48a1802920724b4490683ac892344ac08f914288e312442438fe301d602040498e31095611c414644ab8126124404081330052) (ReplayFast.packedGroup 6 0x16402487ff0d660fccaa4401580a202341bb801507b2014402b86ad04aa125c127401580a202341b7809307b25c1416b82a927be01649a980b1067e012407993452b464c942fa85f906465dacbcf87ff072204e41d380152aca13dc398819b24b21f3413d83ba811b023402b83d9017a024c92a8205244a077c15587f710fa354a05ec3a100b214c2046c3a100b23e7202bc34f07b202c402c804900ae11e45ab8a7f15ca1cbc333405780b2012404980572449016602c919f01260144046928f0265026e049840e811b01641d0914b00a101661038051012601649fd925509a22eec1ec8487251e0fdc6a7845d009a0cb412a8793249a09540498d75013501fe09c8b1c80b3134402c406f8c06078202cc0510cae139202bc0dd16c1014602b80590092024c10297a524aa48941d0839f2476121c9ef924100a2037406c80c30e121ffcbcf813900de1284128835d0dfd01be02c8049012633fc656810c80af121c02b805900de01244c384791bed01be3b8804880af05c41ec80c500ae0164767405780de016402487710e660164024807f0402411c33896ed011a03741fa80e50baa005435784011092015a03fc0930b9a121c146406f874a0164024847904e9016624384d1040e01fc04984af07b2013402c8dfb017a4e3c2ba8217051a00a49ef80c50792494c07e83271f220a8403783a681fb081c03f8093095e0f6408a8059042e4e3c456828d005216bc06283c924a60ba41d3873501fa226c04380ff0e3901fe02c820701264f7c7fa849710fa024c379405989a2024c08897af022604a493a80591686024c05e83f7099601240268bd708de057202cd7af009257e404687090e2a19d4338948900b2079c23783d9018a02f403f83b71d820d8c14b407f809211bc1ec804d17ae057418f807f080208a20aec0491066107c3c991c8811b5bb4046412982260124049846f050a1caa089c09306f90236049833706760574094832e80cb11f41b0401380ca004c29884d10cad004e03291e50026003c95e804d0b36529498186570d3e133c26886a5039614a4a66865b227e2ff43118b212eba1e642b388dd0bca00864de839d00410196046804d0052166ca5280650cae134435281c306a20d7a046c1130b364c0c0269585210e529464f91e50026003c01483fd011a1a4c34f84cf0396060c33f92bd11860ac423289e71851070e8f28013001e01342cd94a507fa4c0c1298065210e56140e1808d099e072c158818383062c8c35142b18a022c4a046c59b19da325c04641c38b364c0c02694a504a60194089c203076901968f280130022003c1fe859b1f3a0b9c268811319da325c6bf841f03861df423481d500c9094e12982b11dc6110c7c481651ca10d4678b92bd260614c415883510cfe0ff461484431d950d7e5388a6d0bca10521a8cf89060e4032158c41d22210a06027954a84d34664709830d07b5095e1a9835703cd094e7348eb302ca36ea127c0930d6507360e689ab068a2ef2116c5c109662a32114cb110c0632ba0afc1bb0145016e7de803988763eba019cc95094e12cc7bb402b8fbe057a00ec42908e200e4015801d10c239940148edf1c5e004413f83051d4a0bc41c98d108057166400e95171b7200cc743805b1c5e00ac1168315054a02047468253056208a46668796806700744308e6500523b7c24883051d49007699880291dbe00747328eb106be36e404082690ea6123200ec01d06be00a476f84ad1db20f742a78704803b22141af8eb1081a36e4019822d1d0e095c02d8c63081a0d7c0148edf1b7200cc00e422d88be3994228847506be08b4140824f09321c5c2548ed6849f08b414080291db611d42ce8247049e19fc1af8eb106a205946dc84f51d0e100c76488a70fd212a425c8ed72ef2134c67684e109ba58e2140c475049e0d7c76f84b309323ac44d78165050236e224cc35f04fa09fc1388db91db602044a48e86845b11d4127867f06be01846dc81651d620dcc18a84991dbe12cc24e8ea509223a1c3a58edb08023b244a587d923be08b41298080893b0c1476f449980c236e40b2928f1d6111d6127847506ba3ac2246c4011d9111c622f8fba849f093c2068038849f36e4238824f08eb117c7dd835f07ba4a3c3b6424f86be36e401983dd08523b7c23a8edd091a3b6c24c8e65049e3b5c382861d0b1e1b54a9d8ed889330d7c4a583050fb63a943a1894f1d0e124613886e2891b11d46dc827f10c21ab40e98e6503ce48ec09c807b241627c223acdb908e33ac40b28e6508bf54ec228c35f07ba1db2214c02900710d7e75e840700733b6c01c8edc862302dc21440f79ba203dc5654213816e0902089c11319da1334109405f807e1144040403f881e1344049803f09ea017c188918108bd0c461cf83a10556436a02fc40f007e13d40308247046e017c30282ab14a5047e155847280bf19fc8b0919108e2413c2d2882f00be477c9e982a520cd00fe2078061048e08dc33f8311023e45848c8803f2005047e2078093088a181403082472002462c1af8a5318be3b84766811f01b612a47068c4088e34584a599190823f3dec7808f63007f00fc08f446d887659dc21c8349201a113c7844311881e018404982370622212423695c5081e024c21d84390c1644941838a531f1a3b848d0446d86da117e44a83f1248e))))) (q (q (q (ReplayFast.packedGroup 6 0x3240528531089a1afa085c0970726032404f82a902160b04058814d867e0532085c09707260324052802b055602c419f827704f2042c6c7814d891a05d42d8954f07e1042e0158279009a0aa424b837102164c942fb824482174bc401f4097819200ac04b83a7078a0d9c4dd8922812f00ac78780c90216195c19f80a3009a17cc30f802b1e1e029404f8097048e0aac15480b10d9a087c3c3878b0f361eac1d383b9078a0d9c4918cf9029a064446281570e2a1c444df41918322082c0ed419184220b5457d819115f2105c5754211818603f413484170219076e0ed82df04d20ebc1c78211054213dc09c86be84d30d7c2f28874842305dc29c82b30fd5076e16a8191071e2e2c5da87b71525064614887ea82af30dc45582790b41042e06480a505560134078cc4f1b6901963218d7280af0e9c0c487fb255100ae0268057005217cc155845f00560e6c35680648057015c2f982ab00560e4c356802908be019629e82f71fdd00ae02b8029005601842f982ab055206541c093250d5a1e4c8f6924d00ca1af412f8db5188a59dc93e4065897217947b5808f1b69015e01585f30556015cae2805babba0c3469d4057a51e015a015c05700c217cc155802b00b601940ed804d0a66087c078928f1ea6384c478898b18be349c2ef40f18056016c2f982ab009a015c9478f5318be177c94e842f1b4e3c9c18690a680cb0134015805b005217cc155805708be019408580f10bbd042e01489950a66087c3c687df1f86405a032c0291e623c8c2178c5f1e4e042c94e405b8556013402d80808057015c155806500564a3c7df402b8be60aac0328ef508be125c0158255060a44347d5402b855601947de802b014a3ecc653842f1f5d00ae155806100ca125c02b82a91f4617cc77a81571f7a117c2ab8faf00565514085c19119e900ae7d783cd0c6e37740858f931f7a16242e882111f6e187401587830b523cca015cfaf005637720abc8a32f91019615585f300ae4a3c032410b87b63624259919881e3020421d90171e45019624b80611c26099c13488f11146209a02bc04d0556117c2f9805700ca03c435695cb0d56042c1b482f1093d042e22f83a72aca1644bcc856b0d8648cc495894301aa0ad2078c37701e2015c2f982ab08be125c1d0849f221a095419640f180ae018415582a9092e0ddc1d0810b26be03c4196410b809a4c943c993fb052903c66a993fb1f3901961c9839b00ae17cc026806105560ddc356914b067e3e743fb81570fe25ccc085901e802b0054032401b803603c2236c01508d906c600a81b08373006c0dc43fb802a0fea324c01b0ef918fe00a888a8113005404442cb802a0b2a1d4c01507510be600a82f882d700540b54557802a155a0bac01502e9059e00a816680d700540354635802a1fb2076c01501d90a5600a82948c4300543ee40b9802a02e2306c0150c19185600a8a548c23006c30840ad802a02b22fec0150dc1082e00a820a8bf3005455c444d802a11322f9c01526fd0fae00d83ea8bdb006c36345d5803620c2013c015004d0c5e00a831684b3005412c45cf802a33220c2c01b0309172600a8b2c8b8b006c44e45b1802a16c21c0c015070116fe00a8fd48b6f005436045a7802a366a2d1c01b0cd5167e00a87028b2f005437c4591803626022c7c0151e49163600a8bc68b1700545944587802a48622bec015244515ee00a8b888aef0054521456f802a47722b3c0150b45158e00a91d88abb005467b44bb802a12ea2adc0150f59153e00a8a1e8a9b0054539452b802a40ea294c01518cd149e00a88dc8a4b00548a74501802a3e121b0c01506c113f600a89e689f3005481b44f580362f12278c015182d06ce00a81b289d300545e644e58036263a270c0151305137600a88948993006c474444f802a113a262c015184912e600a89fc896f005461d44af80361492255c01518ed129e00d88be832b00540ca44a3802a2e0224ec015248d126600a972a892f0054a64448d802a5d0a1f8c01507e1121e00a95a888eb00545794471802a4aca234c01b1161119600a967088bf00546a1445d802a5102228c01b113d032600a80c8885300548d8441f802a274220ac01514150fde00a8a0087eb00544fa43d9802a27da1dbc01513b90ed600a89fa873b0054512435f802a28b21a8c01513f10cee00a89ca866f00544ef432f802a2822193c015142d0c7e00a8a0c85d3005450942e7802a291216bc015145d0a8600a89da852f005451e4285802a27a213dc0151499094e00a8a4a849f00545184229802a289a10bc015148d081e00a8a02840b00544e241e1802a271a0e5c0151429070e00a89d6833700544e94183802a27220b8c01513b1057600a8a06826700545114129802a296a08ac0151435044e00a89e4822300544f1410f802a270a086c01513c103f600a89f081e700544e640e5802a28ca06ec015146d036600a8a38818b00544f540c3802a27ca05ec01514b1026e00a8a508127005451d408d802a275202cc0151469015e35288830cad014600a87c88037005400d40498ce22af200ac093022203140288093002a043c09983d900b20124678809b0d4a134c1f980572ed60e845dd405780b201240288093002a04cc08783d919e2026c35284d307e65e7c2b480572e2e1bfa02bc05101260054087813307b2) (q (ReplayFast.packedGroup 6 0x18406d80a309a203540a5844d047a0944187838106aa37dc78d839b10f22d1a06dc69700520e941c080a3186e12dc06d8359121a038c29a40db896e00a41d2838101460e6406d820302ae02b40658b57022f5bbc06a40db896e1a5c01483a50702028c61b80db1096038e11c802d02e9036e01483a50702028c1cc940301b60b0c16085e70b56038c4c68157015a032c08b87210d722cec17882f32812056c5aa4157896e0184341817481b71a9c05183992806036c0638117815a032c1da8b3b022e0b8c86240db99f20af449740a38052036c0518157096e0e941c0930f02eb08f406a4157814632940ba80a325e600343a78671054a4c940078599251a32942d7837508a1036e05192f3001a1d3c1529325261e4a349988ca5073e0e841c98069079233545b082e10f8e49bc77f80b922a605741a883b7090a081a051c0db0e7649040eb81d901461a7415d82a902ae060400c862d05a5060606d80a3057616bcbdd85c70431055e1c6875d2f75028e06d873b248207640eb83c900d20e7c992815700aa1d7433980a282af2d84014897481b700a40c080db00aa1a1c3399265014716bc05197bb005a055a06dc181264a13442b74075855a0e940d780db00e9060614e84c905520ae415d829d053616bc2b284e5186201b40c082d280db015419281ab00da23020c0c631125105d6268840721b5055e3389074829b32cc103410b85b60b6407240ff876e0b7457040cb896e0b7431083a50702032c103968301a9032e39782dd099a0fdc82a80d4818f0184152837c817f0edc1da83d902ee1cbc0f783bf05c60662051c2c123e6417438a84a081433aeca67876c81230514457801f094101961ad85bd01961c04774406382660194031812910b2198c23a91e080cb04a43ea80650126131c15040658ede1ef4099806302520a840a9962500ca030c9c2827a80cb0e54171835e80c70d1c094405780c6110c95e80570026086c981840721e6182c1f64063a57a015c009821b260601340318e6d06023aa2031c04d080e01ba02bc0130dde013402b8e7b087e39fa02bc44300261bbc220900c80a3018c040403d85de187c01e402b80ae014401583a5037606d40d780650556065415480c7017e4c94050873900ea13f4014809080eb0e0439c84fd2ad6144c27c807481430194905802a813f0e9432b406580ca027c385805701420aa4b1d82c2814300ac0dd805700a206d404b409f8d560196028806500ae00ac0da81bb012f0fc417c849c80cb00ac0d7806503761ce405f80c7055201440da932509fa1734048c04d0dd200fc4b685d90baa310a032c02b074a195c01581bb035e01942aa802b073249bc05f82ab0552015c02883a5034a06ec0da833f0b1e024499284fd1eda0ac4ab54091890e156c434847080cb00ac15583a5037606d40d788752cda1554293845d087e019202bc39f00550146015804d03761302015c051010e0134028802b0be60aac154845f00ae4c940488289012e0fb41549325055617cc01580510512025c168843b0101025e2f982ab00a200ac123845f012e4aa44a98acf0ae64a749268f5318be551202bc2ab0056117c24b8057014253ac6494097848e117c19f90931f7a317c05185df159e0a2202bc057055601442f9802b092e0644144809706ce0dac0cf82a9074e33ec0288c9724664a3c15a409785120914373882680af17cc15580510056125c1d0839b03220a2402b9751048a324c2da8807104d015e155802b00a217cc0c88289033e1bbc2604051805617cc15582a908be125c02680510736015c04b809f192602860c88288813f01441d0849708be0aa415585f3005601340588057012e16c41cd83a902ee0cfc04f80ff06e209641f8813903261dd43b480a1065619ec1448c3d091902862d881391586201c17c881310ea55ec5e184451e09027e1b583f1094604e41718f430c0a3d0204bc3a101220a240ab8f7e812309dc048405780523fbc2e68279050600a41d082470bfa0e6c93786cd264a30dc62186bd00ae03ec62791bb1e2a159a02bcdb5000600cc62f40518556015c020802b012e117c028839306ce0bc41b6804d0be60aa420791d11452142c99284cb09fa195cb364097855617cc015804d00a20e4c014845f06ce0bc47f7405180ae010401582ab0552027c02883a70162025c13c85cb2b8e053467284e2812f0a24ae3822f0299014602b8041009a00ac2f982ab055201440508289092e02c404b40a180523fba028c531074e0e2c02b8041001e013401585f305560aa422f849702ea0a24014810b05ea0dac050932518860142085c2eb0c66042c4a19325093905d695483230ff64c94085c4fd052a1ba42b9926305ea33ea04fc0570082013401585f305560aa422f849701620e9c04f810b012f09e419f809702ae0fc42d8855b2de2121a0abd3250466263401f410b851200a435683a706e2028433d887321e24c9421887131916014204fc09f051200a4266837110e60bac05085cb114102861f885b10ab60604238409f816209e42668097867e58f41f881750b62156c2388139037d015e026802b0be60aac154845f092e032404f80a1014a025c1c9810b02ae076c13b827900ae13347bf40578726015c1f885b10d9e04e429786be83b70b040c8828907e2156c014823d0939064619f80a282af) (ReplayFast.packedGroup 6 0x193c32883a1000e12749a687d30e5e11a405b923d0cce17e20adc3a10c9e1944003849d08d20e941428b07161e12ec0fc872f0782304c3e987f5086e21ea0acc59b0cb5053627c814c82af07b41884017802e19e20aac0350989050632c8e588237075c24a411792ae20a208ac347079503a623c84be81c700d42e740e188ee104a000c71f0001036e11785c306d606e2065c4990c41031e6ab848a817f11fc6914091a3f207242a140758e8a32d41858efa80db18fc1aa8345022901a6201884880cf18944d14051abba0144797404982e21b4c0a58657047a094a01bc037032a0e7c1d083930a560b6c02482cf066d012601a84f1059e105435c817703c21c7c321861902dd00de01b8049032900de01a81e7006e01b41d083c9072601a403a864300ce1c7c53f8b4106ba04e4a6a84db16d9019e01a81e70c8601a439497910a2e081453b8c6b01f2019a03ac03503ce2a0c0ae867d169e1edc0748b4502aa136c5b8406d806e063c166813f00da1b7c166818f006a079cb6d8d670ee6130a036c035047d00de01a8377006a063c1d0806d006e2a0a036c3930742063c01a806d006e29da036c03503ce1c7c321806900da04e4102834f016e019a036c03503ce01a41a7826480d307ac0f68204806f04e411f4035806a0654034854d00da04e40f5803707420f2429583930a521c842c385172666181ca0f4037806a0654034854d00da04e419f83690b9200dc31b83a1072614ac3f38586806f00d40ca839f029600da036c035032a01a4024c39f15ba0b541db4037806a0654034854d074214ac11e80b8806b00d419f86ad0d4a00dc1cf8069127e02e40ce814b2bbe0ef432584d1099e0e845418ae916f62cfcb684037806a01b435286ad006e0cfc26884cf096e03541529325009208f41c083a500ea09547fc803e80eb03fc0488b6122720532024c0d5006a0dbc25b84d100c21aac35286ad006e0154a56814b009254ec74981ab074a390c7198571070209b4358864b28260532036c06d073e00d434d86a506de12dc1d2838101aa08f402a877f0d0e051c11d891480db00d40368393006e0184034814b007a1ab4352893f0772267c19f82af017206741de82e50c96087c3c587ab07420b7c5418b45169e092c574406d80da03fc0a584b7006a1ab409c95df006a0cfc26884cf029a3934048406d806a018403a80370d5a3dbc06a814b096616b201bc035251a01b479c8037017e1ab4352814b0a0502fe01b803500da0da479c928d074a0e0406a864b00eb1ab43528936806f00dc01a806d06d212dc338928d00ea0e0405f820301aa1a9411e805503d2012466d8687047624c205fc075006a01b41b4928d005630c203ac037006a01b41b484b7067e0e941cd825901fe02b40bb86df285e49643e69051076a03a40aa84cd012100de01a806d1e724a341fe80c70d5a01d41d2814b006d01d6063803500da0da405f814d096e4a3419f83812de203fc06593250d0e01d2065c03500da0da405f814d096e0e0414c81170159031e3528034817f00d403683691e724a3405f86a50a0624dc0a580d5074a192c1c040bf8d5a00d2051c46f05ad01b6203806c81232d5416e83f680db02fc1b78034806f212401b84fd2c9100de4c880e12bb900d601b8091014612dc06a813d006a094402a954b0296336c0a383a502422ff420291cf2806263201ac0a301aa12dc01a809106b208041aa85ed070201b41da96ef08fe5834056839915c1028e05180bf873e01a40634037814600fc01a80910d261a7c0c58453014600dc15f928d19be02fc5ef8ff119b6224cb0095dd058a067410040bf814600d404886930d3e062c22985f509ea166c89f8cd5080a12dc06a8159027a2b54aee40378146024401a855f0d261a7c0c580bf0b36262401b8255073e031e0ce95e2817f028c01f406d89a22d5a01ac03501461c4416381df03b21c1c92082c303c6269c01bc2012c0100d601a80bf0122028c31287071e8a196c01b859b007d00d6992829d0532024431280bf0da20a6c0738035073e03541c084b70e0e1ac431b8f45027a0aa4a09806d04a206f46fb4035a64a024405f80a3055e031c03483c902960a94154803507721894388870f00c2067432d8d9f05ca15fc10f878b0f560b7c0a08dd2818f4c9414c83a7017f028c388870f01220e941d08c9b0ca223240a584b7089a0eac5578250812302fc05188d501220b0c163829903c60d34152820111aa0aa40659411018e24ba048c0db014602fc6bb838111aa19c411c809102ea12da06dc0a311aa036c08d80e323e631942b092770d0d038e05f80db0236080405189a311aa01540718019057206a415280cb80c2337c22380cb0769046e0a580da81c70e6414c926521860614092839081b702fc05188d51346036c1cc829926e2077c63283910ac215b417a8011044a12dc1008cdf01960eb412840db817e028c46a89a300320b4c1528c6f018f03543998381047a12da00cc2f105e60064a7140bf814623544d1839f07261cec49f924118de24bc0ec82a5058e0c2465c40a38146500c05f839f07261cec034896107923f845b080291532046c1bd40bf8146157c06d80bf0e2a16ac0718595131208040a5844d04a102fe25b80db01460b0c163828f0532078c1a684e7018e02b407f80bf01d20b74b5040e3896e))) (q (ReplayFast.packedGroup 6 0xd54bb5409597a22b5a045c2a5013901a623881b92395010617f8198805f1024206802f226e0184020802f0812100c03482ad014e1e42034c76d04fa20e2020c02f08123aec020802f080610242068069055a09cc0408431007e158c89d4069808200bc2018409081a1ff489d808100d200fc2b14041811600bc2018409081a025413b82ad01023aec3b6812d007e10c4057928f08c21854546402f80560184204802f00060aac07881430082091c62f8145023204c43748f6b09520f440d980810aba046c0c34145881200bc00182ab01e2091c62f81430806103415581b5037638a4040803f02b659d48e54143805600bc204839f07920e8408c85310dd104c622f8142805f00bc2068409046d00be0308409081a091c04582ab005e04c40af8145189d057e183815e826304d421c843b085a43bc80684af18be04c46a2402f8872109421d818b19c2182c017418b9f1a4684227917c81e30134001900301e205143dd4187881a57a42598050828b06ec08c40bf881a032205ec1a91ee502961d280bd17a6029404d8c3f2b4a20743b481c5185d02f6052809b074a30fc23f872d017a05140c38c0b1082079c03d87b5017d061e1f28c3e828b029404d83a5187e11fc39680bd00622ed4068839f181646a4225831c817b0e9405e8355073e302a05ec33f01360e946b180bd06aa302205ec0a508fe0202052c09b074a02f41cf8093028a09ec0528355030e4c54203840d00520324344907a814b0e7c052414581360e9405e872d073e024c19f859f0fa620840fb85272c85029604d83a5017a4fcc049409b813606a4268809b074a00c404084c11ee6259c21d8523036e02942108f23192e021c84a830b037d04ce09e835507a904760d4834281370e7c268809a813f1a1c15c890081370e940ed811d0ab614940ef8145013e0ffcaa58647073238840c582e303c6198416e8133183e026a0f1c8091a5e07d415041df874a195c1d2852503b6047464082dd054204f413d41db874a2fe41d28ab7012607cc26884cb0a4a108c60041d38c7213820dfcad90087065c0218039257a4242021c081087600c201cc031010206a401c81a90062020421d80431ea61a9494584c0835f179401840dfa9ba037a0d4c1a9006106ae10685a50b0217820d4c407009a01bc04041a7861a0662029c1970062014c0268e9c834b2a342e0830b2275004600882ab00620664748809986160682008c0991c5e09fc00887130d5a0f5c1e381d283433c8c0cfc4491cb902660cc8fdf05fe0aac04c8449217506660cf819900620aac26f419f833225fc0189095089200ac7504199880e42fc0cbc0810c0600c20cac38900330c8c00c4193805606820c8c2d50265062e5ed82dd06bd06162f28ab68283000c4d68032824b03fc08fc2db05b2044a08ec2dd04f5036e40884ea8193101c08f8073880e11cc154807300aa101c06d954d0dd2029434380c881b75534039840700521b34200811d030a06440a0812501b50506219843922c904960a084ad1ca1036e62f818b048e097412f8249024a00d429e80db255237fa0c8ce39086644ba0c5cc5f04be387a0c2c407026a11b47f5411d80e6101c08e840700521b3421d8401080e10fc71a84332259047621d843f1fcd01ce0188081080e00e4021cce1043a010c31b8073120e07a408e40438062014c02140738062014e2218080808700c475080291d3a180c0404031830a3ef401780251c22010c01890c1041e421417d954b20ed00c60c280251c2200bc0218052804b06140c8804d03223ef4018818b00e6009485e83fd01023a7c84d846f12dd06467b98ce1005d062e01781a7298a00ba0c2c02f02cb5f6c10a4053aa961292017c185257a3ef40178f31061a0fb420590c0805f3cc40c58e11210a00bc13790bd00520c2c860402f8456421410a802f080e42f2017c0531e62062c7088165005e0ff484d8d930eae20d431591e52181062e2048185830a00ac7b94185842a08aa0c0c745066a40520bed0bb08923f7a067c0cf020905e61cc926e82eb084c24c4173861a09420abc0db1c4601341e140db9c5610ec713405f80f602fa000c71f0cc222a4000817d2f6a200c2ff884c80970dac11780db03720a1a00dc0070e661bc4253852c800f00a41d0801b00be1a9414688ed2a6e193c32883a50dca114c10d80070fe20a7c128401ba57a194402582ab044a017c377864f0d2614dc00d80070d4a5d3c927812e80971a4c377804b00a6006c00785372eba04ba02fc05f08a652ac01486ef02ae0e94267840319a2052c01f812a80bf19443278469295600a4268840300bd056e17c83f082af1b94229864f0ca20e840b9824f08d22f94003849d074a2c1c0ad84f702ae1d6c3f7887b08221b94267964b0a122fca0abc3a102ae093a0b9c3a502e6107c1aa86a50c4105ce328864f000e05bc068817308fa07fa0b9c6510c9e11a40ad83a1074a2c3c25d844b1825056e1d0864f0ca2001c24e816f08d2056c0b9856901da22dc2df417382b60e843278651000e12740b7846902e6093c5f281ed01a211dc0ba81030eee1d6c0bb81790fde2f545f9887b0a420d020bac3a102e6093c05b815a82e7056c1d0864f0ca2001c24e816f08d20e940f7934d0fa61f2c3bc87a502ea0a5c9d8828f09c2065c973821b02e61b14114417582b6) (q (ReplayFast.packedGroup 6 0xe6c5708b5b0c8615e208dcb47076a07ec08d83a500d62d6a08dcb4702360ed2087c3b514f207cc1a786ed16ae043c5ad85e502aa2fec23e83b30b06233c2f585e911fe240c9f3863d16a5043e0878b47076a003c5ab83a502371cb42eb8ae0821f043c1cd8b5a821f05540d74109805e0a32079c13f08a901b619f849900da338c6bb408d83023f740b9912680e70d643a4406faf622364421406580de01cc032808d0542107c270814b083501ce23c81c280df01bc0e1808d05420424039820909a21cf40b8924107260d9c19d8417030501ce032810f011a0a8403980f303c1042604682a100de070c03981e102120812079c0f30bca4dd2084c4d102e219742de864306b620f2037c08d054201cc032810f00de03cc077c3f127e501ce03982a1011b0e6c19d8065021e003c2c581c30a2a1b2c40d84d7083d01ce2f2807300ca13840a58f7c80e7019408780270bca147c2fd80e70e420194087932526e20a3cb74833a80df0e4ca0f833a80cb01940e183a505420e7c2c78399067601ae35c80e880cb13440078657083e0a840b8864300ca1c842f285190dae4694291808d09961a640cd4065801e0a8435c8072809f19fc2a284d30212191c0278065021e569440e881910a21fbc0778a610cf605848e283e708b22e145334065874a0192027c065074a019402781090c8e043cad2812d103a55bc42880ef14c20e5c9379205067e0d9c037868a80cb013c032811b2b4a20943ea806b24de04c43eb83932add04c6032817900d7191c08d95a5103a2144077806b104a1f540fd867f0cae013c3948e21240a0bf443683bf0d162adc2de83671505046e1508109021e11e4bd9807387320cea032c67f0cae013c09a87290a8a191c032806b068e0a4c42b88212b4a0a8428784790a8d01ae084818314c22a8423f812d2f662a5c1ca8a9480cb471401783f307fa10043ff8140809f191c286804f0b1a152c40e8819104a200442887ef0faa12d4077848100d601943eb80f280cb1f5c54b867b02c247141f38459170a2aaa027c67f0a8a134c08d80650542191c33f8657077a052c0278183082e0e5419d404f809e5ecc1c9833a809f058433d85450ffe0fcc5c2802f20fa23340278073135901ae33f96e280cb191c28681fb0a96207442880ef08fe04c4bd9806507262a52032c50d026211fc32381fb0a96207440084b50902207c41f88190fde214433f811b0cae0ef44a3814b0a8a463c269867b02c247140d18b8507ce1004af4806b08b201944208a7a8263191c28681fb0a96207440084b50902214407788190fde19fc08d85451542134c33d8161238a2e14194412d86ae0f9208dc1090cfe0e9408783a114ca09041f24109827e1444b60867f0c8e063c0a583bd0cae07c47e2881b24b25be41d0839b154503be1a38292819f134400786570659032e01583c881530b542f787a71086217430b82270b760286017828a811f14c4095407780ee033a03ec72d277a0422037c5bd0339017605b86f480af00bc0ab40478296113400784d107920e4c0238647077a138409f81d3027a0b6c52e8a6314e221042354047867e2c6c22a812917c62b6c59582db01de0cb40a9836717a5003e017800f008e4af4026805707fa101c1d2814b08fa01bc2708dd71e123d9c03e81512f29011e1d2814b0152011c87a808f08be01741d284d10152052c007804721ea023c1d0802b07f62b42047c4cb0141011e377800f09a24fec3b683fb005638a2007c3a5029602a42688735001e000c023803315764f6400e86ef0aaa10b40ea81d12465011e00780470e3600a401783a508be3b143594047801e0e940a580a921ea011c22f805d8996126a023c22d0005003e26880cb001e132c1d1400f809a00741d2814b005e4af48d5840707fa02a4007859b1ffa0e1c1c1804700ba256c6e7405d879e0174047920903561e1c1e980b30bc5011e1e79099230e39048c4863b0355003e026801d074a052c01792bd23560f7401d840707fa02a4983800f1ffa0e1c1c1804702a20f3c02e808f086e48240d587870f1a1e242f187410eaa1d0c05983d308ad023e0478f7c801f4c1c00784d10196013400e840707fa4af49ec842708421bbc0178735074a4fec23181750c223dfc5e040cb8e6a148487a8555084e166c19081d50c9102a605484d1074a032c00e83a10996046405b8b0705ba02f208cc253050a093c20f866d042d032e1d2847d04a6132c39384e1083e085c16483a1049d02a61d2804d09a200bc155802b0742032c37b847d04c63d2a050c76d1d76154c07880a1124e15cc05440f195962aec00184431ea902be5f28477049d025605780d9012a301c23f80f1161a02dc00e40af815e302c06c8095180e11fc0788b0d0a2e02c4641943917b22e7c14c932517da304421540f1812a02bc6058c070c1a237c40d88470a260e6460c8bd8815f025460383a5161a0e6c39680d90bae2f6204ac09517b203640578b0d0d52302c2908735016e2fdc28d813f029639a4154802b05560944796880b17c211c49928944815f0e9405d8c0b0a462fdc28c8657286902560c686cf0736302c05d809502aa11c419c8399015e13cc1f7822f086102be06c8b0d016e4a2c5fb864b027e3bbc2f98454812b0e6c05d8030810b15ec0428095068a2ee458040a78cfe0d7454e409d8ffe) (ReplayFast.packedGroup 6 0x2cba013c407002225fa012c5cd006a021a011c733073624ba00ec151043d00567d48015004a007401780bf05190056012802706d600bc00e8015099e336c0a58023013e264a013c02f003a005405f8f7f0045009600a803506ee02fc00e801519be00d40008257006e004c00082dd2392140200fc02f003e0d6c1a3835d00ca009433e8aa103720b5454940258742030403c8562803f007c1d080690181007e0948adb05aa0d140398bb503722f4a00ec015003a052c1cf8013004500760178015003e0074013808b004a00da013c015003e00741408083004e00d4987800116864724adc814c804f00bc012c0bf0515007600f8281003a00540128223004e0db401182a51abd009e0a58281003e0e7c4884025806a40641b9401fa57a00bc442840f05560ff4239401d8b3a171409382ab002a01540a3801f024600741f5930d025e230c210869f27b10076140801500aa083c2ce85c5028e007c6bd8121024600a4017930505160fe4377865b022e06b40a54015817e0094040802f0086065c1e4908309a2059400e8014804b123c01780bf0072007404088ed0955008e24e82cb07e10076021828c802700bc2688025008e0074013802300b20ff44248027003a1344007801300ae014c2bb85670c8234ea02cc025003a44dc013c027003a00bc007802908020324424847d0ace08f402bc46f05cd009e00e805708022124013405780ca0074023802509a200bc011c023008603e44164023879201643d7401d804a00bc040801d004601940ee80f5000a00bc014840701921362011c047004a13440178057067e0f240118ebb00f2100442487fd0f8901e619f8059a39608bc145402381020094017802280af0094040802f00ae008e2038005080e0f7404084d1001e016404d8657004608f412984751a750166203808102961384aee4057808e009426884cb005e003c75d876d00ae016420088490ffa0ab413f80778f5e188202cc003003a020412382af00b2017c16f87a90f12112431791911c8e4454801911f04e2346a02fc05f0039016620783e701021db427b801d00b2017e07a923080b31cbc02c85f1018a030c88e828480b30ee429282532e2603f202bc52301bd011e023802509a200bc02c805701ce4c94a0185fb08ce32dc14d829d0eda154c2a895670665016600792bd0026014c02f920b02960dcc02c8503019d0166000805901a9017e00783c901c634ea02bc047004a00bc20796470abe30dc6b84047804a1344203840120c200ee8f685990559009606584d1001e009402b8657029600ec0238455077a191c2924059824a05541c09737096d015e012804d09a2132c00781bb036a0aac015865707d20b4a012c4d1001e009401dc2ab0cae064a012c04d09a2132c15580d50552091c9928025089a04640a582dd015e2902012c2a901aa013401581bb27c60734714400b83523a42000c05908f2000401283a526a6016400581132c860e6c40d839d24b210d4127400b8002009400583a526a6016401a810f0076017c27d805680bf00ec26a802500020e949a98059021e07240e78b0900ed00ee000802500160e949a98059006a043c01d807900be2ac203cc0070d865e6427b80578a92207c3af810500ae040a01dc00b004a00041d2935300b2043c0e781c9000e00ec361979909ee01de2a4881d10361da492c948b11ea299201dcab10e5a01ec1ac9398804b00ec005803500ee179401240778076043c049807b156d015e03d88708077002c01a805900ae11fcad2881f0ebe0404087803b089201be0178e4680af024c02b800a80b3000406e810f156601ec0308059031e0a9c00580350296371a022c47d00890166000800b16160e946048057806a06ba005c0010016301c06e810f00b22acc585807b06ca482c02b405980160004559800100162fd460380dd021e13e402c807b027605b4244876a80170164087800b00de16f41b285851b6e191c127406f80b2002c0fb8001021e055403780d880171cb402c8001021e163c55a8065117212dc45e89ab2b4a16f440f8b1f2f1e1d7c2f485eb0c76190432280770f0a2adc28683a514ca017468e80b7019a01e40488137001501be03d8095180a301c39680d92ac613ec40c93a311b620345cf81c901a62fb4233841126aa510c605839b17b1016623c800108fa0372022c5e509dd0006007810f008a134403784cb0002046c6054001821e1794051847d01b2016403280e5049e190400040a383622124017840106ee3d32037c4d1008a003c087810b00de028c05e8ab68147003c02284d1021601bc051810f0bca41bc42180bb05ae236402c40bb801e0114268810b00de043c05d8be9156102ee051800f008a1344085806f021e1794837883b108e038435b8507240e19045f2406f981602ec60280d917da1c84037410b821e05541c082db0b7a0b5c3078058817b024c4cc8bee814711f40514045808a003c08784d10996025412c8727017a0b6c08f80e3021612dc06a83612a3902f62688095001e00c40c283b106ca02f422f91ad0352259c0df802921d5011626880950a46003c087867f06ee359c02b8657008a06f412882ab0b6e023403d8184808b3384756841d0089046e55b80931aa23002087c11b16ae003c5ad810f076a179423e800f0cfe190c096c6572329046e087811b0732)))) (q (q (ReplayFast.packedGroup 6 0x2184008405984aa011e03c839f00fa016403c804700f601cc232839300d62b7a03ec07900f6011c1cf8ae480e701cc03d8ae9073e01e203dc07300f601f45a78177008e05745bd872d015501f61c9807880f701e40238059095601ec35483930b722d2a03dc5e5040e352c1c98350808f011c01b84d100e60054b598657033101e603d84d100f101ee03d807303ce01f4041807b00e6057402c800103ce0d8c0fa83990afa02b41a7878e810701ec039815d00b200040f3836303ea0eec3e6884700fa15f41a7885b07320d4203ec00102ba1d341db407b80f2016400081e70d761f4441f8047008a0c6400082dd00f201cc241407980f212ac02c8001069e01ec1b18155267901ee1a784ab2b62000203cc073244e0534018407380b2003c25583a1074a00041aa872f069e01cc33381e5016e081a039c00115ca03fc8d4405980b20e7c02c806500e629fc23f839307423bfa02cc4b7000201940398a7f08fe0162039c00f00e6000425b806503f22a0c2e9834f08fa13fa039c00f150601941cf839314ba1aa453b406f848e0e8439d839304b6490412a88ed03ae0764152806f23e616cc2fa88d50b3a527c00687c71aaa090a037c73b20a61f943ac8cd480d311fc47980a880bb018c07e810d082e044202ac06508fa0b54040404580aa0114034805d001e0c7cb53847d2f0204b2034c4d100bb011402a80691742017418f807307322bbc2dc8a8880d301740228055063e1cb41d2839b15de175c03c405d808a2e7402ac39300d1011603783b9008a017402a8487001e156c214860902dd01be037800f008a01740fa807b03962ed423e851d02dd01ee03d816f0c12017203dc06f001e0174265816f02662eba037c04500ba015403e82e9016602d41aa847d127624f4037890f0f9e1ec43b4807b02de053c1898fc90d1a1e34904407d808a017402a82e906aa11f41dc890f0fa61d842d381cf00f701741aa887f02dd01be02a8bb080bb01141dc8ac700ca0fc45488055151e003c0488a9280ab0174037404589a201f4022867f00f501160228055001e001c27683a507362e1c5478af702f601e203ecc9102de020c19383a500f9020e0b786d300e60e6403ec33725b2019203dc3b9008a2ecc24382e9127a24ec2f281f908fa035c7cf86fd0bd217ac39f872480e701cc0348ba119220c9a039c0790d7201ec03980e880f701e4a07816e80d301e4034807a80df021c037407b8742011402a8a9300fa020c5488a8f07920d9c03d407d80ca13441cf8a8f1866297a03dc417150901a603c807b00fa01a41d08bb51766011402a839f15f60f241b381151715020e041805d00dd01f61d0807b00f201f440d925902de0e7c57d85111af101f6ad2832680f70e7c03c807b0d7218d403e80e915ed01f603c807b00d61aa4174407b80f2134403d81cb073e1aa457c407b8e4201e40228055073e0f241b38417065e2bac0f98107170501e603e8aed073e01ec5ca8079150e2e5c20a8b8d07520d8c048c47d0bca09aa03ec41500f22e5c03e9397171901f603d8b9500f2021c5c98b970e4e011402a8a8707920d9c3218b7f2a0a05ba03dc07b00f22e5a03dc4d100f501e603c83a515d901e61d08b8d082a003c03c8b9280f710545c9807b171a0ea4282407b80f60e7c576407b9726105423f81fb0e42063c28b88e7103a206c3b49259150e50bc09c9623038e01ec058834516fe33541bc878102d101ee20a847f0a7e133c5c8406f80de2ed202ec05d07422b1a02ec093012201ec04a872901062a24aeb881d0ed20e945778891039e05bc03e805c812b024c1d08b9e81270ee40498471074a0e1457c409381220ee4ae080ee812311ec03d4087810601ec0378c911741020e03783a1073e2bec1c98b9702ee328c03dc06f064e0e840e5831f06ae01ecb9d833680f701bc1d2832680df01bc03d807383e207f4039407b80de072c46f88250faa11e42f2931d0fae01ce19b839f063d01be037839f00e632445cf407380e601ec0fd847f158e284438088ce80f711fc03980eb07e101ce1cf806f80de2be40d7807308fe07ecad2881900f618143008083010e0e4c57640878e461ae434085588107569440f883f0a8a059a03dd5a5103e20fc2a2864302ce206c423881d10a21c8c34286fb0db501ce6488aee80df07ec23d80b70926320c40d88470d6a01bc2388393172901be2f285170a8101a62688094808b091c03980370106011426883a100d2021c5d98d1d073e2bea022c083008a2a4403d80911762003c5da847d0bca01ba048c247008a01a40418a9100f600dc0484069848e01a2048cd1d014a2be2041c045039613441748083008a072c123807307420c9c26882e9006e233c37e80e8808b091c01b804500e600c42f283a1010d011612380910b7a01cc01b839f01260ba457b8045012b0e845d9409380e60e7c01b847901260cdc0f885150d96207c41f86130bca0e84193409380e60e7c01b8d1d05460e8457d4091848e01a40078a93001e0c9c6a884cb175d021e193807b1525020e0fd81f700c901ce039847d036101e61ef816e80e7000402a803700621794193800f074a0ba419b8479118d015602a8b35001e2ce4034c037035d01561fa803708fe01540008059869e4cf202bc01504a101561d0839f167200dc1fa847f15ba4fcc000941f0726) (q (ReplayFast.packedGroup 6 0xe8400c8271044608849838086803300d432b804705b613841de8475009204a200bc05d09d203cc03140038002001c00c836d0742195c001802d0042181400b4019800e00d400083a10cae011c030850306e5001e00083a1000e00041b6800f04e20aac01780310cae06640168e5d1b8e3cbc78682a52a4605fc78c400f80660e8432b802d0331001e000839300164a3400384d1074202e43529010800f00041d080010726002c94680310cae3e9c0cc96b304aa12440039733002614c2005c033001613441d080b9049a138409f813d14e2503c531400b8742195c0cc88272d66006412a400985b60192003c2ab006240b47ef90bb03320f8c15287d90f36565c7f98f18800b00142a74001802a003c0218001006a001c1558108800f003c0058007000200d40218059003a006c0558095012602d41288009017a0884bdb87c7046a13442ba806701220624b7780ca8037003c0058007000200d40218059003a015c00d802f2f6e019c2678453015e103a00dc00f000200d402181088017003c00080350086016400e802f11aa5dc414682ab008a0e9400d85a31aee008c22685730016031c128840f0bb603dc0364045801e000401a8043005e01e414682ab09a20074022805115a23ab467991c2808b00040078035008600bc03e800b839a5802000c01d0086003c005800700fe167432d862715b2019c22984d1005e00c4000812b298e116c04e8080800300040e680ed062e0d2c034804a80030004023400b8062010c4bf80970015010e00786a5001e010c01a804504e20aac00e8087012a03240784087813602fc0518d70808b003c352802b001e010c01a802f051200740438044803b003c00e81a91ada00d2028c051061634ea00ed2bd003901e604a8093047a02d201cc0810062110c72e401d80f2010a007c015003a00e419f8059044e126405b80d100620adc3d388210132025cad28f65001e195a04cc33f0212359a04bc2ab00a602640cc401d80720cfc02c8d67003a472a03fccdf0212011a02cc0a100b100e6038801506ee00e411082231bbe0dc403f82a50162025c94580c480730054015803900fe00bc19880c3008a4a2c04b403986ee01fc015802f01860a2401c80c480ff010c005402d9636190c910864700fd002e01682ab0015011640980a5089221d201dc03b0089004e0098044812f0abc04b408b8116011201bc2af006d012e0258044819b0dfc02240cb855e0ea2064c2af02d5031615785fc81873dfc02240c1855e1c32001c00305c902fe61b8044817b0abc2cb40bba3da011205bc2af0ac502d6157855a816745cc02240b185da0112057c31b008902b6001834881570abc26e40a991960112052c003112d028e2af8044813f0abc634409ba806011204ac2af0939024e15783f081230abc24340839082011203ed6c5008901ee285804480f3000cae24073a64a0112035c2af20a5016e0018fd280af08c4022404d8466011201ec0031fad00ce0018ef4805b000c7d640218006405200ec22f0089005e00190128013000c09e8f091cb6112477d4003801200cc00a821d0012000c010803c801300540048029080e000c10e8fee8013005c0168009069e00d4001821d003a083c9458f86803b005402d80168013005c001802f043a097c130801d041e33846878e1f0012101c2248e16802f06a400b402180d61814010403d800601ca00ec03d0052013412f82610039013601e8029000600bc10e807b0cee099c0b1403d800600bc10e882704be3722000c353000100b610e802f005a0a34019c02900061a4419e8056805b005403c802b000608740198029005900ce01980031eba0134224803c80f7000c10e882700523fb203cc015005600cc203821d000655ec7f6802f00720a22026c00321e500f600187a080731a9467380db00f100ce0198038802f005400b928f0056047201cc015002e4a3c015876c802f00ac00b4033802a087401785bb0512013401986a519ce01e43758623102200e2019c21d000600b619e8875077a0c0c36e8e5e803b000c01781c0802f000c19e821d10ea0ef440983030892397a001c0170006101c017821d0066000c02680170006101c10e819500b1005e00b8003080e0874017828d19ba0244144401780060134001807b00fa000c203821d003a014c01b82ad07120a6c01e9411002e00b200ec07d0006101c017821d002a0dbc8d58503003a1e1c8ef805b062a000c203802f043a384c4789313029101f60018407043a00bc146802b0006101c10e802f051a0a2419184b1010501ee314807982b2001c9dd403d843a02343a2825112ea0c342218eb880070054001803d0436339a01ec003005200bc10e828d006723b40234003800600ac10e807912ea087421d808c800701ec001803d043a1ab401982470a7601f41ed825f034d01f6017821d1c260924b0b891280f7000c02d8031034e067a001c21d007a01ec366802f010e01f400184bd2375021e19184b1010e02461e283c707263432043c32301070ab41c48ee7136d01f6820830d1e2501ee0178dcd061a38ea01ec079005e0874019895f04be25fa019c593043a00bc01e821f18be1e343ef807b00661fcc3b6407b953e252c1f04079843a1d140b98cb4806700cc21e8aca80e708747e782fb060e3c7a035c21d18fe3a6a008c029080e) (ReplayFast.packedGroup 4 0x420380ac80030054000839f005e000c02c80050012000c146822104460aac00083a10792001c006873b018210648f2845b1ee204ba006c0011ad60012003c00300120a341528001000a088411183a1079201340039475099e076403d80cd0172189c00691e5007d00368f2808e800f000c004828d054a01cc0028001072602a404182ab07420f24044854f000e0034042835d068e35240538aa118662a52006c03100a6003417e81a0801b3a3c2249070800f000c00083c901060e841468393054a01cc044854f05561eba002c00300020e841c9800500aa001c49f809f0172010409e823d04a20d140c8400780020024002805500060a341d0800d0332001c0168250801b0b54310835d0092007a005c45d034900160018009051a0a94000839305560e841e483b90106015c03985dd0112153c002800b00be001a005c25104ea1d9458d804f13550016044800500a50026004800300020e841c9804719be01bc152928d293e35fc00687e3008e337c05488d3081d0026001804700e2000c66f83590012001e04b8030800700041cf80010006001c01b836d06ce0e4c1d082d5002d001e000800706da0e8432b800f03320aac0168038800f00c4001800107260e8400582ab251a011c12a806b09220da432b817c8007000c15580070002))) (q (ReplayFast.packedGroup 2 0x101c046805b087600f2002c001081a00540008029000e001415582a50012088400080250c36166420080c5002602cc26940098002009401b803a800f00040148001080e00140018025011a257c4ba80fb093210ec02d40058002000c0148026800700043568001000609fc2cc8011006e0a9405d40038056) (q (ReplayFast.packedGroup 1 0x2430d808b00aa0d7400180050792000401282ab080e002a004c00700060004203808d00ea10ec4ba4007800600141cf8007055601da003c0030002) (ReplayFast.packedGroup 0 0x1081a00040148015000a00040018025000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36497 : (runProg 6 (evenMask 217) (s36497,get4 s36497 0) p36497).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1.H2 := by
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
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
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
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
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
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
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
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z745 := (m.upC 14 1 [15, 30] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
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
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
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
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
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
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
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
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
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
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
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
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2522 := (m.upC 48 0 [56, 16] (by decide))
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
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2979 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2983 := (m.upC 57 0 [61, 49, 25] (by decide))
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
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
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
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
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
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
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
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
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
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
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
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3997 := (m.poolC true [7, 26] [16] 0 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4005 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4077 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4209 := (m.poolC true [19, 31] [16] 0 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4225 := (m.poolC true [19, 41] [16] 0 0 (by decide))
  have Z4226 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4245 := (m.poolC true [19, 59] [16] 0 0 (by decide))
  have Z4247 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4353 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4355 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4657 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4659 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [9] [30, 46] 1 0 (by decide))
  have Z5903 := (m.poolC false [24] [30, 46] 1 0 (by decide))
  have Z5907 := (m.poolC false [27] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5947 := (m.poolC false [53] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6379 := (m.poolC false [23, 40] [46] 0 0 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6435 := (m.poolC false [24, 45] [46] 0 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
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
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [23, 36, 40] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [24, 34, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [24, 36, 39] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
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
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h26 h38 h56 h76 h86 h88 h90 h94 h100 h102 h104 h106 h108 h118
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u30 := (R u94 Z1500 94)
  have u36 := (R u100 Z1818 100)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u120 := (R u56 Z2859 56)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s36497 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3710,(R Z7275 u104 104),(R u1 Z3 1)⟩,⟨(R u79 Z787 79),Z4778,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R u108 (R u100 Z1852 100) 108),Z5742,(R u108 (R u100 Z1852 100) 108),(R u108 (R u100 Z1852 100) 108)⟩,⟨(R u56 Z2866 56),Z6778,(R u56 Z2866 56),(R u56 Z2866 56)⟩⟩,⟨⟨(R Z165 u36 36),Z3990,(R Z7508 u88 88),(R Z165 u36 36)⟩,⟨Z1012,(R Z4935 u76 76),Z1012,Z1012⟩,⟨Z2083,Z6050,Z2083,Z2083⟩,⟨Z3073,Z6916,Z3073,Z3073⟩⟩,⟨⟨Z376,Z4210,Z7648,Z376⟩,⟨(R u26 Z1296 26),Z5125,(R u26 Z1296 26),(R u26 Z1296 26)⟩,⟨(R u38 Z2353 38),Z6346,(R u38 Z2353 38),(R u38 Z2353 38)⟩,⟨(R u63 Z3241 63),(R Z7046 u104 104),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u79 Z646 79),Z4540,(R Z7817 u118 118),(R u79 Z646 79)⟩,⟨(R Z1468 u30 30),Z5432,(R Z1468 u30 30),(R Z1468 u30 30)⟩,⟨(R u49 Z2542 49),(R Z6639 u104 104),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3463,Z7159,Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3762,(R Z7317 u88 88),(R u65 Z29 65)⟩,⟨(R u86 Z902 86),Z4836,(R u86 Z902 86),(R u86 Z902 86)⟩,⟨(R Z1922 u102 102),(R Z5839 u106 106),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u49 Z2932 49),Z6817,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u65 Z225 65),Z4036,(R Z7540 u88 88),(R u65 Z225 65)⟩,⟨(R u86 Z1058 86),(R Z4990 u76 76),(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨Z2141,Z6098,Z2141,Z2141⟩,⟨(R u108 Z3111 108),(R Z6958 u88 88),(R u108 Z3111 108),(R u108 Z3111 108)⟩⟩,⟨⟨(R u65 Z434 65),Z4318,(R Z7683 u118 118),(R u65 Z434 65)⟩,⟨Z1366,Z5179,Z1366,Z1366⟩,⟨Z2377,Z6402,Z2377,Z2377⟩,⟨(R u63 (R u56 Z3266 56) 63),(R Z7083 u88 88),(R u63 (R u56 Z3266 56) 63),(R u63 (R u56 Z3266 56) 63)⟩⟩,⟨⟨(R u94 Z703 94),(R Z4659 u106 106),(R Z7849 u118 118),(R u94 Z703 94)⟩,⟨(R u94 (R u86 Z1541 86) 94),Z5463,(R u94 (R u86 Z1541 86) 94),(R u94 (R u86 Z1541 86) 94)⟩,⟨(R Z2593 u118 118),Z6706,(R Z2593 u118 118),(R Z2593 u118 118)⟩,⟨Z3524,Z7187,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3830,Z7361,(R u65 Z62 65)⟩,⟨Z966,Z4879,Z966,Z966⟩,⟨(R u38 Z1939 38),Z5883,(R u38 Z1939 38),(R u38 Z1939 38)⟩,⟨Z2977,(R Z6863 u104 104),Z2977,Z2977⟩⟩,⟨⟨Z284,(R Z4090 u76 76),(R (R Z7566 u88 88) u118 118),Z284⟩,⟨(R Z1176 u88 88),(R Z5035 u76 76),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R u108 Z2218 108),Z6155,(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨(R u127 Z3152 127),Z6997,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R (R Z506 u76 76) u90 90),Z4362,(R Z7750 u104 104),(R (R Z506 u76 76) u90 90)⟩,⟨(R u26 Z1395 26),Z5243,(R u26 Z1395 26),(R u26 Z1395 26)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6486 u118 118),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3318,Z7104,Z3318,Z3318⟩⟩,⟨⟨(R u15 Z727 15),Z4732,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R Z1630 u30 30),Z5606,(R Z1630 u30 30),(R Z1630 u30 30)⟩,⟨(R u100 Z2681 100),Z6730,(R u100 Z2681 100),(R u100 Z2681 100)⟩,⟨Z3591,Z7215,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3874,Z7422,(R u65 Z115 65)⟩,⟨Z983,(R Z4908 u76 76),Z983,Z983⟩,⟨Z2022,Z5998,Z2022,Z2022⟩,⟨(R u63 Z3024 63),Z6891,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u79 Z341 79),Z4140,(R Z7612 u104 104),(R u79 Z341 79)⟩,⟨Z1235,Z5062,Z1235,Z1235⟩,⟨Z2328,Z6222,Z2328,Z2328⟩,⟨(R Z3203 u30 30),Z7023,(R Z3203 u30 30),(R Z3203 u30 30)⟩⟩,⟨⟨(R u79 Z557 79),Z4468,(R (R Z7780 u104 104) u118 118),(R u79 Z557 79)⟩,⟨Z1412,Z5288,Z1412,Z1412⟩,⟨(R u113 Z2525 113),(R Z6575 u104 104),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3397,Z7136,Z3397,Z3397⟩⟩,⟨⟨(R u79 Z749 79),Z4755,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u38 Z1730 38),Z5700,(R u38 Z1730 38),(R u38 Z1730 38)⟩,⟨(R u56 (R u38 Z2756 38) 56),Z6752,(R u56 (R u38 Z2756 38) 56),(R u56 (R u38 Z2756 38) 56)⟩,⟨Z3641,Z7249,Z3641,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3721,Z7282,(R u1 Z9 1)⟩,⟨(R u79 Z794 79),Z4800,(R u79 Z794 79),(R u79 Z794 79)⟩,⟨(R u108 (R u100 Z1859 100) 108),Z5749,(R u108 (R u100 Z1859 100) 108),(R u108 (R u100 Z1859 100) 108)⟩,⟨(R u56 Z2876 56),(R Z6796 u88 88),(R u56 Z2876 56),(R u56 Z2876 56)⟩⟩,⟨⟨(R u100 Z174 100),Z4000,(R Z7523 u88 88),(R u100 Z174 100)⟩,⟨(R Z1019 u88 88),(R Z4955 u76 76),(R Z1019 u88 88),(R Z1019 u88 88)⟩,⟨Z2104,Z6070,Z2104,Z2104⟩,⟨(R Z3094 u44 44),Z6929,(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨Z380,Z4224,(R Z7653 u104 104),Z380⟩,⟨(R u26 Z1303 26),Z5143,(R u26 Z1303 26),(R u26 Z1303 26)⟩,⟨(R u38 Z2357 38),(R Z6363 u88 88),(R u38 Z2357 38),(R u38 Z2357 38)⟩,⟨(R u127 Z3249 127),(R Z7051 u118 118),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u79 Z658 79),(R Z4624 u106 106),(R Z7822 u104 104),(R u79 Z658 79)⟩,⟨(R u94 Z1478 94),Z5441,(R u94 Z1478 94),(R u94 Z1478 94)⟩,⟨(R u49 Z2546 49),(R (R Z6647 u104 104) u118 118),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3489,(R Z7168 u118 118),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3767,Z7324,(R u65 Z34 65)⟩,⟨Z938,Z4845,Z938,Z938⟩,⟨(R u38 Z1927 38),(R Z5846 u106 106),(R u38 Z1927 38),(R u38 Z1927 38)⟩,⟨(R u113 Z2947 113),Z6826,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u65 Z233 65),Z4048,(R (R Z7546 u88 88) u104 104),(R u65 Z233 65)⟩,⟨(R u94 (R u86 Z1110 86) 94),(R Z5000 u76 76),(R u94 (R u86 Z1110 86) 94),(R u94 (R u86 Z1110 86) 94)⟩,⟨Z2145,(R Z6114 u88 88),Z2145,Z2145⟩,⟨Z3115,(R Z6969 u118 118),Z3115,Z3115⟩⟩,⟨⟨(R u65 Z446 65),Z4326,Z7733,(R u65 Z446 65)⟩,⟨Z1375,Z5189,Z1375,Z1375⟩,⟨(R (R Z2395 u102 102) u106 106),Z6418,(R (R Z2395 u102 102) u106 106),(R (R Z2395 u102 102) u106 106)⟩,⟨(R u63 Z3270 63),(R (R Z7088 u88 88) u104 104),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨Z708,Z4676,Z708,Z708⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5490 u106 106),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2610 49),Z6713,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3546,Z7201,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3848,Z7376,(R u65 Z66 65)⟩,⟨Z971,(R Z4885 u106 106),Z971,Z971⟩,⟨(R u38 Z1943 38),(R Z5947 u118 118),(R u38 Z1943 38),(R u38 Z1943 38)⟩,⟨(R u26 Z2983 26),(R Z6868 u104 104),(R u26 Z2983 26),(R u26 Z2983 26)⟩⟩,⟨⟨(R Z295 u102 102),(R Z4100 u76 76),Z7575,(R Z295 u102 102)⟩,⟨Z1181,(R (R Z5041 u76 76) u106 106),Z1181,Z1181⟩,⟨Z2241,Z6166,Z2241,Z2241⟩,⟨(R u127 Z3163 127),(R Z7002 u104 104),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R (R Z510 u90 90) u106 106),Z4424,Z7755,(R (R Z510 u90 90) u106 106)⟩,⟨Z1399,(R Z5251 u106 106),Z1399,Z1399⟩,⟨(R Z2476 u44 44),Z6538,(R Z2476 u44 44),(R Z2476 u44 44)⟩,⟨Z3327,(R Z7111 u104 104),Z3327,Z3327⟩⟩,⟨⟨(R u15 Z732 15),(R Z4738 u76 76),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R Z1657 u88 88),(R Z5632 u106 106),(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨Z2688,Z6735,Z2688,Z2688⟩,⟨Z3613,(R Z7220 u104 104),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3879,(R Z7473 u104 104),(R u65 Z126 65)⟩,⟨Z987,(R (R Z4914 u76 76) u106 106),Z987,Z987⟩,⟨(R Z2028 u104 104),Z6014,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u63 Z3037 63),Z6897,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z349,(R Z4164 u106 106),(R Z7617 u104 104),Z349⟩,⟨Z1273,Z5072,Z1273,Z1273⟩,⟨Z2338,Z6231,Z2338,Z2338⟩,⟨Z3215,Z7033,Z3215,Z3215⟩⟩,⟨⟨(R Z587 u44 44),Z4492,(R Z7794 u118 118),(R Z587 u44 44)⟩,⟨Z1427,(R Z5296 u106 106),Z1427,Z1427⟩,⟨(R u113 Z2529 113),Z6598,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3434,Z7144,Z3434,Z3434⟩⟩,⟨⟨Z758,(R Z4761 u106 106),Z758,Z758⟩,⟨Z1782,Z5727,Z1782,Z1782⟩,⟨(R u63 (R u56 Z2808 56) 63),Z6761,(R u63 (R u56 Z2808 56) 63),(R u63 (R u56 Z2808 56) 63)⟩,⟨Z3649,Z7254,Z3649,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3737,(R Z7290 u118 118),(R u65 Z21 65)⟩,⟨(R u49 (R u1 Z830 1) 49),Z4807,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1871,Z5823,Z1871,Z1871⟩,⟨(R u56 Z2881 56),(R (R Z6804 u88 88) u118 118),(R u56 Z2881 56),(R u56 Z2881 56)⟩⟩,⟨⟨(R u100 Z183 100),Z4006,(R Z7528 u88 88),(R u100 Z183 100)⟩,⟨(R Z1044 u22 22),(R Z4964 u76 76),(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨Z2109,Z6086,Z2109,Z2109⟩,⟨Z3099,(R Z6947 u88 88),Z3099,Z3099⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),Z4232,(R Z7669 u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨(R (R u26 Z1311 26) u30 30),Z5166,(R (R u26 Z1311 26) u30 30),(R (R u26 Z1311 26) u30 30)⟩,⟨Z2361,(R Z6378 u88 88),Z2361,Z2361⟩,⟨(R u127 Z3254 127),Z7056,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z676,Z4636,(R (R Z7830 u104 104) u118 118),Z676⟩,⟨Z1499,Z5448,Z1499,Z1499⟩,⟨(R u49 Z2550 49),(R Z6667 u118 118),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3498,(R Z7172 u118 118),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3794,Z7340,(R u1 Z38 1)⟩,⟨Z949,(R Z4852 u106 106),Z949,Z949⟩,⟨(R u38 Z1931 38),Z5853,(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨(R u113 Z2956 113),(R Z6841 u104 104),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z247,(R Z4064 u76 76),(R (R Z7551 u88 88) u104 104),Z247⟩,⟨Z1130,(R Z5007 u76 76),Z1130,Z1130⟩,⟨Z2155,Z6130,Z2155,Z2155⟩,⟨Z3124,(R Z6975 u104 104),Z3124,Z3124⟩⟩,⟨⟨(R u65 Z452 65),(R Z4344 u106 106),Z7740,(R u65 Z452 65)⟩,⟨Z1382,Z5211,Z1382,Z1382⟩,⟨(R (R Z2400 u102 102) u106 106),Z6435,(R (R Z2400 u102 102) u106 106),(R (R Z2400 u102 102) u106 106)⟩,⟨(R u63 Z3274 63),(R (R Z7093 u88 88) u118 118),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨Z712,Z4692,Z712,Z712⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5504,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2632 113),Z6718,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3566,(R Z7206 u88 88),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3860,(R Z7382 u104 104),(R u65 Z70 65)⟩,⟨Z975,Z4893,Z975,Z975⟩,⟨Z1977,Z5970,Z1977,Z1977⟩,⟨Z3002,(R Z6879 u118 118),Z3002,Z3002⟩⟩,⟨⟨(R u15 Z308 15),(R Z4114 u76 76),(R Z7595 u118 118),(R u15 Z308 15)⟩,⟨Z1190,(R Z5047 u76 76),Z1190,Z1190⟩,⟨(R u108 (R u100 Z2285 100) 108),Z6182,(R u108 (R u100 Z2285 100) 108),(R u108 (R u100 Z2285 100) 108)⟩,⟨Z3175,Z7013,Z3175,Z3175⟩⟩,⟨⟨(R u15 Z517 15),Z4440,Z7763,(R u15 Z517 15)⟩,⟨Z1404,Z5260,Z1404,Z1404⟩,⟨(R u108 Z2492 108),Z6555,(R u108 Z2492 108),(R u108 Z2492 108)⟩,⟨Z3351,(R Z7116 u118 118),Z3351,Z3351⟩⟩,⟨⟨(R u15 Z737 15),(R (R Z4744 u76 76) u106 106),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5648,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2707 49),Z6742,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3617,Z7226,Z3617,Z3617⟩⟩⟩,⟨⟨⟨Z139,Z3883,(R Z7491 u88 88),Z139⟩,⟨Z998,(R Z4920 u76 76),Z998,Z998⟩,⟨(R u38 Z2034 38),Z6026,(R u38 Z2034 38),(R u38 Z2034 38)⟩,⟨(R u127 Z3051 127),(R Z6903 u88 88),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z359,Z4176,Z7629,Z359⟩,⟨(R Z1282 u90 90),(R Z5095 u106 106),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2344,(R Z6266 u104 104),Z2344,Z2344⟩,⟨(R Z3224 u118 118),Z7037,(R Z3224 u118 118),(R Z3224 u118 118)⟩⟩,⟨⟨(R Z591 u44 44),Z4508,(R (R Z7801 u104 104) u118 118),(R Z591 u44 44)⟩,⟨(R (R Z1443 u76 76) u90 90),Z5302,(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨(R u113 Z2533 113),Z6607,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3451,Z7149,Z3451,Z3451⟩⟩,⟨⟨(R u15 Z762 15),Z4766,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R Z1789 u36 36),(R Z5732 u106 106),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u63 Z2826 63),Z6766,(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3682,Z7264,Z3682,Z3682⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3758,(R Z7308 u88 88),(R u65 Z25 65)⟩,⟨(R u113 (R u65 Z856 65) 113),Z4826,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1912,Z5828,Z1912,Z1912⟩,⟨(R u56 Z2885 56),(R Z6811 u104 104),(R u56 Z2885 56),(R u56 Z2885 56)⟩⟩,⟨⟨(R u1 Z200 1),Z4026,(R Z7535 u88 88),(R u1 Z200 1)⟩,⟨(R u86 Z1051 86),(R Z4983 u76 76),(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨(R Z2130 u106 106),Z6091,(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨Z3106,(R Z6953 u88 88),Z3106,Z3106⟩⟩,⟨⟨Z406,Z4247,Z7674,Z406⟩,⟨Z1355,(R Z5174 u106 106),Z1355,Z1355⟩,⟨(R u38 Z2365 38),(R Z6391 u88 88),(R u38 Z2365 38),(R u38 Z2365 38)⟩,⟨(R u127 Z3260 127),(R Z7068 u88 88),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R Z695 u30 30),(R Z4652 u106 106),(R Z7838 u118 118),(R Z695 u30 30)⟩,⟨(R u94 (R u86 Z1534 86) 94),(R Z5457 u106 106),(R u94 (R u86 Z1534 86) 94),(R u94 (R u86 Z1534 86) 94)⟩,⟨(R u113 Z2571 113),(R Z6695 u118 118),(R u113 Z2571 113),(R u113 Z2571 113)⟩,⟨Z3506,Z7178,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3826,(R Z7355 u104 104),(R u1 Z42 1)⟩,⟨Z960,Z4857,Z960,Z960⟩,⟨(R u38 Z1935 38),Z5862,(R u38 Z1935 38),(R u38 Z1935 38)⟩,⟨Z2966,(R Z6846 u118 118),Z2966,Z2966⟩⟩,⟨⟨(R Z268 u22 22),(R Z4077 u76 76),(R (R Z7562 u88 88) u118 118),(R Z268 u22 22)⟩,⟨Z1167,(R (R Z5029 u76 76) u106 106),Z1167,Z1167⟩,⟨Z2189,(R Z6142 u104 104),Z2189,Z2189⟩,⟨(R u63 Z3128 63),Z6981,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u26 Z471 26),Z4352,Z7745,(R u26 Z471 26)⟩,⟨Z1390,Z5221,Z1390,Z1390⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6454,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3296 127),Z7098,(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨(R u94 Z716 94),Z4708,(R u94 Z716 94),(R u94 Z716 94)⟩,⟨Z1606,Z5596,Z1606,Z1606⟩,⟨Z2645,(R Z6724 u104 104),Z2645,Z2645⟩,⟨Z3575,(R Z7211 u88 88),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3864,(R Z7395 u118 118),(R u1 Z90 1)⟩,⟨Z979,Z4900,Z979,Z979⟩,⟨Z2002,Z5990,Z2002,Z2002⟩,⟨(R (R Z3015 u90 90) u106 106),(R Z6883 u118 118),(R (R Z3015 u90 90) u106 106),(R (R Z3015 u90 90) u106 106)⟩⟩,⟨⟨(R u79 Z331 79),Z4122,Z7601,(R u79 Z331 79)⟩,⟨(R u56 Z1200 56),(R Z5053 u76 76),(R u56 Z1200 56),(R u56 Z1200 56)⟩,⟨Z2318,Z6202,Z2318,Z2318⟩,⟨(R Z3199 u30 30),(R Z7018 u104 104),(R Z3199 u30 30),(R Z3199 u30 30)⟩⟩,⟨⟨(R u79 Z550 79),Z4454,Z7767,(R u79 Z550 79)⟩,⟨(R u26 Z1408 26),Z5266,(R u26 Z1408 26),(R u26 Z1408 26)⟩,⟨(R u49 Z2511 49),(R Z6563 u118 118),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3372,Z7131,Z3372,Z3372⟩⟩,⟨⟨(R u79 Z744 79),(R Z4749 u76 76),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5661,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2743 113),Z6747,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3632,Z7234,Z3632,Z3632⟩⟩⟩,⟨⟨⟨Z153,(R Z3974 u76 76),(R Z7500 u88 88),Z153⟩,⟨Z1005,(R Z4926 u76 76),Z1005,Z1005⟩,⟨(R u56 (R u38 Z2044 38) 56),Z6034,(R u56 (R u38 Z2044 38) 56),(R u56 (R u38 Z2044 38) 56)⟩,⟨(R u127 Z3062 127),(R Z6910 u104 104),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z369,Z4204,Z7643,Z369⟩,⟨Z1287,Z5100,Z1287,Z1287⟩,⟨Z2349,Z6302,Z2349,Z2349⟩,⟨(R u63 Z3235 63),Z7041,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u15 Z622 15),(R Z4528 u106 106),(R Z7813 u118 118),(R u15 Z622 15)⟩,⟨Z1447,Z5308,Z1447,Z1447⟩,⟨(R u113 Z2537 113),(R Z6622 u118 118),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3456,(R Z7154 u104 104),Z3456,Z3456⟩⟩,⟨⟨(R u15 Z766 15),Z4772,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1808,(R Z5737 u106 106),Z1808,Z1808⟩,⟨(R u127 Z2850 127),(R Z6772 u104 104),(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3697,(R Z7270 u118 118),Z3697,Z3697⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3716,(R (R Z7276 u104 104) u118 118),(R u1 Z4 1)⟩,⟨(R u79 Z788 79),Z4780,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R u108 (R u100 Z1853 100) 108),Z5743,(R u108 (R u100 Z1853 100) 108),(R u108 (R u100 Z1853 100) 108)⟩,⟨(R u56 Z2871 56),Z6780,(R u56 Z2871 56),(R u56 Z2871 56)⟩⟩,⟨⟨(R Z166 u36 36),Z3992,(R Z7509 u88 88),(R Z166 u36 36)⟩,⟨Z1016,(R Z4936 u76 76),Z1016,Z1016⟩,⟨Z2084,Z6054,Z2084,Z2084⟩,⟨Z3086,(R Z6918 u88 88),Z3086,Z3086⟩⟩,⟨⟨Z377,Z4211,Z7649,Z377⟩,⟨(R u26 Z1297 26),Z5127,(R u26 Z1297 26),(R u26 Z1297 26)⟩,⟨Z2354,(R Z6350 u88 88),Z2354,Z2354⟩,⟨(R u63 Z3242 63),Z7047,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u79 Z648 79),Z4546,(R Z7819 u104 104),(R u79 Z648 79)⟩,⟨(R Z1469 u30 30),(R Z5436 u106 106),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u49 Z2543 49),(R Z6640 u104 104),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3465,Z7160,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3763,(R (R Z7318 u88 88) u118 118),(R u65 Z30 65)⟩,⟨(R u86 Z903 86),Z4837,(R u86 Z903 86),(R u86 Z903 86)⟩,⟨Z1923,(R Z5841 u106 106),Z1923,Z1923⟩,⟨(R u113 Z2940 113),Z6819,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u65 Z226 65),Z4042,(R Z7542 u88 88),(R u65 Z226 65)⟩,⟨Z1075,(R Z4991 u76 76),Z1075,Z1075⟩,⟨Z2142,Z6099,Z2142,Z2142⟩,⟨Z3112,Z6959,Z3112,Z3112⟩⟩,⟨⟨(R u65 Z437 65),Z4320,Z7684,(R u65 Z437 65)⟩,⟨Z1369,Z5181,Z1369,Z1369⟩,⟨Z2378,Z6410,Z2378,Z2378⟩,⟨(R u63 Z3267 63),(R Z7085 u88 88),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨Z704,(R Z4660 u106 106),Z7850,Z704⟩,⟨(R u94 Z1542 94),(R Z5481 u106 106),(R u94 Z1542 94),(R u94 Z1542 94)⟩,⟨Z2594,Z6707,Z2594,Z2594⟩,⟨Z3525,(R Z7188 u88 88),Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3831,(R Z7363 u104 104),(R u65 Z63 65)⟩,⟨Z967,Z4881,Z967,Z967⟩,⟨(R u38 Z1940 38),Z5903,(R u38 Z1940 38),(R u38 Z1940 38)⟩,⟨(R u26 Z2978 26),(R Z6865 u104 104),(R u26 Z2978 26),(R u26 Z2978 26)⟩⟩,⟨⟨(R u86 Z285 86),(R Z4092 u76 76),Z7568,(R u86 Z285 86)⟩,⟨(R Z1177 u88 88),(R (R Z5036 u76 76) u106 106),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R u108 Z2219 108),Z6159,(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨(R u127 Z3153 127),Z6998,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R (R Z507 u76 76) u106 106),Z4364,(R Z7751 u104 104),(R (R Z507 u76 76) u106 106)⟩,⟨(R u26 Z1396 26),Z5245,(R u26 Z1396 26),(R u26 Z1396 26)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6490,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3320,(R Z7105 u118 118),Z3320,Z3320⟩⟩,⟨⟨(R u15 Z728 15),(R Z4733 u76 76),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1631,Z5607,Z1631,Z1631⟩,⟨Z2682,Z6731,Z2682,Z2682⟩,⟨Z3593,Z7217,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3875,(R Z7446 u104 104),(R u65 Z116 65)⟩,⟨Z984,(R Z4909 u76 76),Z984,Z984⟩,⟨(R Z2024 u104 104),(R Z6002 u104 104),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u63 Z3025 63),Z6893,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u79 Z343 79),Z4144,(R Z7614 u104 104),(R u79 Z343 79)⟩,⟨(R u26 Z1236 26),(R Z5066 u106 106),(R u26 Z1236 26),(R u26 Z1236 26)⟩,⟨Z2329,(R Z6226 u118 118),Z2329,Z2329⟩,⟨Z3209,Z7026,Z3209,Z3209⟩⟩,⟨⟨(R Z562 u76 76),Z4470,(R Z7781 u104 104),(R Z562 u76 76)⟩,⟨Z1413,Z5290,Z1413,Z1413⟩,⟨(R u113 Z2526 113),Z6591,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3399,(R Z7138 u104 104),Z3399,Z3399⟩⟩,⟨⟨(R u79 Z751 79),Z4756,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R Z1736 u36 36),Z5707,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u56 (R u38 Z2765 38) 56),Z6754,(R u56 (R u38 Z2765 38) 56),(R u56 (R u38 Z2765 38) 56)⟩,⟨Z3642,(R Z7250 u104 104),Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3722,Z7287,(R u1 Z18 1)⟩,⟨(R Z810 u76 76),Z4801,(R Z810 u76 76),(R Z810 u76 76)⟩,⟨(R u100 Z1860 100),Z5752,(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨(R u56 Z2878 56),(R (R Z6799 u88 88) u104 104),(R u56 Z2878 56),(R u56 Z2878 56)⟩⟩,⟨⟨(R u100 Z177 100),Z4002,(R (R Z7524 u88 88) u104 104),(R u100 Z177 100)⟩,⟨(R Z1021 u88 88),(R (R Z4959 u76 76) u106 106),(R Z1021 u88 88),(R Z1021 u88 88)⟩,⟨Z2105,Z6071,Z2105,Z2105⟩,⟨(R Z3095 u44 44),(R Z6930 u118 118),(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨Z390,(R Z4225 u106 106),(R Z7660 u104 104),Z390⟩,⟨(R u26 Z1304 26),Z5144,(R u26 Z1304 26),(R u26 Z1304 26)⟩,⟨Z2358,(R Z6366 u88 88),Z2358,Z2358⟩,⟨(R u127 Z3250 127),Z7052,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u79 Z659 79),Z4628,(R Z7827 u104 104),(R u79 Z659 79)⟩,⟨(R u94 Z1479 94),Z5442,(R u94 Z1479 94),(R u94 Z1479 94)⟩,⟨(R u49 Z2547 49),(R (R Z6648 u104 104) u118 118),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3491,Z7169,Z3491,Z3491⟩⟩⟩,⟨⟨⟨Z35,Z3773,(R Z7325 u104 104),Z35⟩,⟨Z940,Z4847,Z940,Z940⟩,⟨(R u38 Z1928 38),(R Z5848 u106 106),(R u38 Z1928 38),(R u38 Z1928 38)⟩,⟨(R u113 Z2952 113),(R Z6827 u118 118),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u65 Z237 65),(R Z4052 u76 76),(R (R Z7548 u88 88) u104 104),(R u65 Z237 65)⟩,⟨(R u94 (R u86 Z1119 86) 94),(R Z5004 u76 76),(R u94 (R u86 Z1119 86) 94),(R u94 (R u86 Z1119 86) 94)⟩,⟨Z2146,(R Z6115 u88 88),Z2146,Z2146⟩,⟨(R u108 Z3116 108),Z6970,(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨(R u65 Z447 65),Z4328,(R Z7734 u104 104),(R u65 Z447 65)⟩,⟨Z1376,Z5192,Z1376,Z1376⟩,⟨(R (R Z2396 u102 102) u106 106),(R Z6423 u104 104),(R (R Z2396 u102 102) u106 106),(R (R Z2396 u102 102) u106 106)⟩,⟨(R u63 Z3271 63),(R Z7089 u88 88),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u94 Z709 94),Z4678,(R u94 Z709 94),(R u94 Z709 94)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5492 u106 106),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2621 113),Z6714,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3547,(R Z7202 u88 88),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3854,(R Z7379 u104 104),(R u65 Z67 65)⟩,⟨Z972,(R Z4887 u106 106),Z972,Z972⟩,⟨(R u38 Z1944 38),Z5954,(R u38 Z1944 38),(R u38 Z1944 38)⟩,⟨(R u26 Z2984 26),Z6870,(R u26 Z2984 26),(R u26 Z2984 26)⟩⟩,⟨⟨Z300,(R Z4104 u76 76),(R Z7576 u118 118),Z300⟩,⟨Z1187,(R Z5042 u76 76),Z1187,Z1187⟩,⟨(R u108 (R u100 Z2273 100) 108),Z6167,(R u108 (R u100 Z2273 100) 108),(R u108 (R u100 Z2273 100) 108)⟩,⟨(R u127 Z3164 127),Z7005,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R (R (R Z511 u76 76) u90 90) u106 106),Z4426,Z7756,(R (R (R Z511 u76 76) u90 90) u106 106)⟩,⟨Z1400,Z5254,Z1400,Z1400⟩,⟨(R Z2477 u44 44),Z6539,(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨Z3328,Z7112,Z3328,Z3328⟩⟩,⟨⟨(R u15 Z733 15),(R Z4739 u76 76),(R u15 Z733 15),(R u15 Z733 15)⟩,⟨Z1659,(R Z5634 u106 106),Z1659,Z1659⟩,⟨(R u100 Z2689 100),Z6736,(R u100 Z2689 100),(R u100 Z2689 100)⟩,⟨Z3614,Z7223,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3880,Z7485,(R u65 Z127 65)⟩,⟨Z988,(R Z4916 u76 76),Z988,Z988⟩,⟨Z2029,Z6019,Z2029,Z2029⟩,⟨(R u127 Z3045 127),Z6898,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z353,Z4168,Z7622,Z353⟩,⟨Z1274,Z5089,Z1274,Z1274⟩,⟨Z2341,Z6242,Z2341,Z2341⟩,⟨(R u94 Z3216 94),(R Z7034 u118 118),(R u94 Z3216 94),(R u94 Z3216 94)⟩⟩,⟨⟨(R Z588 u44 44),Z4496,(R Z7797 u104 104),(R Z588 u44 44)⟩,⟨Z1429,(R Z5297 u106 106),Z1429,Z1429⟩,⟨(R u113 Z2530 113),Z6599,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3436,(R Z7145 u104 104),Z3436,Z3436⟩⟩,⟨⟨(R u15 Z759 15),Z4762,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R Z1786 u36 36),Z5728,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u63 (R u56 Z2811 56) 63),(R Z6762 u118 118),(R u63 (R u56 Z2811 56) 63),(R u63 (R u56 Z2811 56) 63)⟩,⟨Z3651,(R Z7255 u118 118),Z3651,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3738,Z7291,(R u65 Z22 65)⟩,⟨(R u49 (R u1 Z831 1) 49),Z4809,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u38 Z1873 38),Z5824,(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨(R u56 Z2882 56),(R Z6805 u88 88),(R u56 Z2882 56),(R u56 Z2882 56)⟩⟩,⟨⟨(R u100 Z186 100),Z4008,(R (R Z7529 u88 88) u118 118),(R u100 Z186 100)⟩,⟨(R Z1045 u22 22),(R Z4965 u76 76),(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨Z2121,Z6087,Z2121,Z2121⟩,⟨(R u108 Z3100 108),(R Z6949 u88 88),(R u108 Z3100 108),(R u108 Z3100 108)⟩⟩,⟨⟨(R (R Z403 u88 88) u104 104),Z4236,(R Z7670 u104 104),(R (R Z403 u88 88) u104 104)⟩,⟨(R (R u26 Z1314 26) u30 30),Z5168,(R (R u26 Z1314 26) u30 30),(R (R u26 Z1314 26) u30 30)⟩,⟨(R u38 Z2362 38),(R Z6379 u88 88),(R u38 Z2362 38),(R u38 Z2362 38)⟩,⟨(R u127 Z3256 127),Z7058,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R Z692 u30 30),Z4642,(R Z7831 u104 104),(R Z692 u30 30)⟩,⟨(R u94 (R u86 Z1528 86) 94),Z5450,(R u94 (R u86 Z1528 86) 94),(R u94 (R u86 Z1528 86) 94)⟩,⟨(R u49 Z2551 49),Z6670,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3500,(R Z7174 u88 88),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3799,(R Z7341 u118 118),(R u1 Z39 1)⟩,⟨Z950,Z4853,Z950,Z950⟩,⟨(R u38 Z1932 38),Z5855,(R u38 Z1932 38),(R u38 Z1932 38)⟩,⟨(R u113 Z2958 113),Z6842,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u38 Z251 38),(R Z4070 u76 76),(R Z7553 u88 88),(R u38 Z251 38)⟩,⟨Z1132,(R Z5008 u76 76),Z1132,Z1132⟩,⟨Z2156,Z6131,Z2156,Z2156⟩,⟨(R u63 Z3125 63),Z6978,(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨Z455,Z4346,(R Z7741 u104 104),Z455⟩,⟨Z1387,(R Z5215 u106 106),Z1387,Z1387⟩,⟨Z2401,Z6438,Z2401,Z2401⟩,⟨(R u127 Z3291 127),(R Z7094 u88 88),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u94 Z713 94),Z4694,(R u94 Z713 94),(R u94 Z713 94)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5505,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2633 113),Z6719,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3570,(R Z7207 u88 88),Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3861,Z7387,(R u65 Z71 65)⟩,⟨Z976,Z4894,Z976,Z976⟩,⟨Z1978,(R Z5974 u88 88),Z1978,Z1978⟩,⟨(R Z3012 u106 106),Z6880,(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨(R u15 Z309 15),(R Z4115 u76 76),Z7596,(R u15 Z309 15)⟩,⟨(R u56 Z1191 56),(R Z5049 u76 76),(R u56 Z1191 56),(R u56 Z1191 56)⟩,⟨(R u108 (R (R Z2291 u76 76) u106 106) 108),Z6186,(R u108 (R (R Z2291 u76 76) u106 106) 108),(R u108 (R (R Z2291 u76 76) u106 106) 108)⟩,⟨Z3177,(R Z7014 u118 118),Z3177,Z3177⟩⟩,⟨⟨(R u15 Z518 15),(R Z4444 u106 106),(R Z7764 u118 118),(R u15 Z518 15)⟩,⟨(R u26 Z1405 26),(R Z5261 u106 106),(R u26 Z1405 26),(R u26 Z1405 26)⟩,⟨(R u108 Z2493 108),Z6558,(R u108 Z2493 108),(R u108 Z2493 108)⟩,⟨Z3352,Z7117,Z3352,Z3352⟩⟩,⟨⟨(R u15 Z741 15),(R Z4745 u76 76),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5652,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2719 49),Z6744,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3618,Z7228,Z3618,Z3618⟩⟩⟩,⟨⟨⟨Z141,Z3884,(R (R Z7494 u88 88) u104 104),Z141⟩,⟨Z999,(R Z4922 u76 76),Z999,Z999⟩,⟨(R u56 Z2038 56),Z6027,(R u56 Z2038 56),(R u56 Z2038 56)⟩,⟨(R u127 Z3056 127),Z6904,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z360,Z4184,(R Z7630 u118 118),Z360⟩,⟨(R Z1283 u90 90),Z5096,(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2345,(R Z6286 u118 118),Z2345,Z2345⟩,⟨(R u63 Z3232 63),Z7038,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z618,Z4512,(R Z7802 u104 104),Z618⟩,⟨(R (R Z1444 u76 76) u90 90),Z5303,(R (R Z1444 u76 76) u90 90),(R (R Z1444 u76 76) u90 90)⟩,⟨(R u113 Z2534 113),Z6615,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3452,(R Z7150 u118 118),Z3452,Z3452⟩⟩,⟨⟨(R u15 Z763 15),Z4767,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u100 Z1796 100),(R Z5733 u106 106),(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R u127 Z2846 127),Z6767,(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3684,(R Z7265 u104 104),Z3684,Z3684⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3759,(R Z7310 u88 88),(R u65 Z26 65)⟩,⟨(R u113 (R u65 Z857 65) 113),Z4827,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R Z1918 u102 102),Z5833,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨Z2912,Z6814,Z2912,Z2912⟩⟩,⟨⟨(R u1 Z201 1),Z4028,(R (R Z7537 u88 88) u118 118),(R u1 Z201 1)⟩,⟨(R u86 Z1052 86),(R (R Z4984 u76 76) u106 106),(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨(R Z2131 u106 106),(R Z6094 u118 118),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u108 Z3107 108),(R Z6955 u88 88),(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨(R u1 Z414 1),Z4248,Z7675,(R u1 Z414 1)⟩,⟨Z1356,(R Z5176 u106 106),Z1356,Z1356⟩,⟨(R u38 Z2366 38),(R (R Z6394 u88 88) u118 118),(R u38 Z2366 38),(R u38 Z2366 38)⟩,⟨(R u127 Z3261 127),Z7069,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R Z696 u30 30),(R Z4656 u106 106),Z7839,(R Z696 u30 30)⟩,⟨(R u94 (R u86 Z1535 86) 94),Z5458,(R u94 (R u86 Z1535 86) 94),(R u94 (R u86 Z1535 86) 94)⟩,⟨(R u113 Z2575 113),(R Z6696 u118 118),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3517,(R Z7181 u104 104),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3827,Z7356,(R u1 Z43 1)⟩,⟨Z961,Z4858,Z961,Z961⟩,⟨(R u38 Z1936 38),Z5864,(R u38 Z1936 38),(R u38 Z1936 38)⟩,⟨Z2968,Z6847,Z2968,Z2968⟩⟩,⟨⟨Z275,(R Z4078 u76 76),(R Z7563 u88 88),Z275⟩,⟨Z1168,(R Z5030 u76 76),Z1168,Z1168⟩,⟨(R Z2212 u44 44),(R Z6143 u104 104),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u63 Z3137 63),Z6993,(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨Z472,Z4353,(R Z7746 u118 118),Z472⟩,⟨Z1392,Z5236,Z1392,Z1392⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6455,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3297 127),(R Z7100 u104 104),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨(R u94 Z717 94),Z4714,(R u94 Z717 94),(R u94 Z717 94)⟩,⟨(R Z1627 u30 30),Z5600,(R Z1627 u30 30),(R Z1627 u30 30)⟩,⟨Z2647,Z6727,Z2647,Z2647⟩,⟨Z3578,(R Z7212 u88 88),Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3866,(R Z7398 u88 88),(R u1 Z91 1)⟩,⟨Z980,Z4903,Z980,Z980⟩,⟨Z2015,Z5991,Z2015,Z2015⟩,⟨(R (R Z3016 u90 90) u106 106),Z6884,(R (R Z3016 u90 90) u106 106),(R (R Z3016 u90 90) u106 106)⟩⟩,⟨⟨(R u79 Z334 79),Z4124,Z7604,(R u79 Z334 79)⟩,⟨(R u56 Z1201 56),(R Z5056 u76 76),(R u56 Z1201 56),(R u56 Z1201 56)⟩,⟨Z2319,(R Z6206 u104 104),Z2319,Z2319⟩,⟨(R Z3200 u30 30),(R Z7019 u104 104),(R Z3200 u30 30),(R Z3200 u30 30)⟩⟩,⟨⟨(R u79 Z551 79),Z4456,(R Z7768 u118 118),(R u79 Z551 79)⟩,⟨(R u26 Z1409 26),Z5267,(R u26 Z1409 26),(R u26 Z1409 26)⟩,⟨(R u49 Z2515 49),Z6566,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3392,Z7133,Z3392,Z3392⟩⟩,⟨⟨(R u79 Z745 79),(R Z4750 u76 76),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5662,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2744 113),Z6748,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3633,Z7235,Z3633,Z3633⟩⟩⟩,⟨⟨⟨Z158,(R Z3976 u76 76),(R Z7502 u88 88),Z158⟩,⟨Z1006,(R Z4929 u76 76),Z1006,Z1006⟩,⟨(R u38 Z2045 38),Z6038,(R u38 Z2045 38),(R u38 Z2045 38)⟩,⟨(R u127 Z3063 127),Z6913,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z372,Z4206,Z7644,Z372⟩,⟨(R u26 Z1290 26),Z5101,(R u26 Z1290 26),(R u26 Z1290 26)⟩,⟨(R u38 Z2350 38),Z6310,(R u38 Z2350 38),(R u38 Z2350 38)⟩,⟨(R u63 Z3237 63),Z7043,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u15 Z633 15),Z4532,Z7814,(R u15 Z633 15)⟩,⟨Z1464,Z5309,Z1464,Z1464⟩,⟨(R u113 Z2538 113),(R Z6623 u118 118),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3458,(R Z7155 u104 104),Z3458,Z3458⟩⟩,⟨⟨(R u15 Z767 15),Z4773,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1817,Z5738,Z1817,Z1817⟩,⟨(R u127 Z2852 127),Z6775,(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3699,Z7271,Z3699,Z3699⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3718,(R Z7277 u104 104),(R u1 Z5 1)⟩,⟨(R u79 Z792 79),Z4782,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R u100 Z1854 100),Z5745,(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨(R u56 Z2872 56),(R Z6793 u88 88),(R u56 Z2872 56),(R u56 Z2872 56)⟩⟩,⟨⟨(R Z167 u36 36),Z3997,(R (R Z7510 u88 88) u118 118),(R Z167 u36 36)⟩,⟨(R Z1017 u88 88),(R Z4953 u76 76),(R Z1017 u88 88),(R Z1017 u88 88)⟩,⟨Z2087,Z6062,Z2087,Z2087⟩,⟨(R Z3092 u44 44),Z6922,(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨Z378,Z4212,(R Z7650 u118 118),Z378⟩,⟨(R u26 Z1298 26),Z5140,(R u26 Z1298 26),(R u26 Z1298 26)⟩,⟨Z2355,(R Z6354 u88 88),Z2355,Z2355⟩,⟨(R u63 Z3247 63),Z7049,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u79 Z656 79),Z4548,(R Z7820 u104 104),(R u79 Z656 79)⟩,⟨(R Z1470 u30 30),Z5437,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u49 Z2544 49),(R Z6642 u104 104),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3467,Z7162,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3764,(R Z7319 u88 88),(R u65 Z31 65)⟩,⟨(R Z914 u90 90),Z4838,(R Z914 u90 90),(R Z914 u90 90)⟩,⟨(R u38 Z1925 38),(R Z5842 u106 106),(R u38 Z1925 38),(R u38 Z1925 38)⟩,⟨(R u113 Z2943 113),Z6821,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u65 Z227 65),Z4044,(R (R Z7544 u88 88) u118 118),(R u65 Z227 65)⟩,⟨(R u94 (R u86 Z1107 86) 94),(R (R Z4995 u76 76) u106 106),(R u94 (R u86 Z1107 86) 94),(R u94 (R u86 Z1107 86) 94)⟩,⟨Z2143,Z6102,Z2143,Z2143⟩,⟨(R u108 Z3113 108),(R Z6964 u104 104),(R u108 Z3113 108),(R u108 Z3113 108)⟩⟩,⟨⟨(R u65 Z440 65),Z4322,(R Z7685 u118 118),(R u65 Z440 65)⟩,⟨Z1370,Z5183,Z1370,Z1370⟩,⟨Z2384,Z6411,Z2384,Z2384⟩,⟨(R u63 Z3268 63),(R Z7086 u88 88),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u94 Z705 94),(R Z4668 u106 106),(R Z7851 u118 118),(R u94 Z705 94)⟩,⟨(R u94 (R u86 Z1546 86) 94),(R Z5488 u106 106),(R u94 (R u86 Z1546 86) 94),(R u94 (R u86 Z1546 86) 94)⟩,⟨(R u49 Z2597 49),(R Z6710 u118 118),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3536,Z7189,Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3832,(R Z7370 u104 104),(R u65 Z64 65)⟩,⟨Z969,Z4882,Z969,Z969⟩,⟨(R u38 Z1941 38),Z5907,(R u38 Z1941 38),(R u38 Z1941 38)⟩,⟨Z2979,(R Z6866 u104 104),Z2979,Z2979⟩⟩,⟨⟨(R u86 Z287 86),(R (R Z4096 u76 76) u106 106),(R Z7571 u104 104),(R u86 Z287 86)⟩,⟨(R Z1179 u88 88),(R (R Z5038 u76 76) u106 106),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2229,(R Z6162 u118 118),Z2229,Z2229⟩,⟨(R u127 Z3154 127),(R Z6999 u118 118),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R (R (R Z508 u76 76) u90 90) u106 106),Z4366,(R (R Z7752 u104 104) u118 118),(R (R (R Z508 u76 76) u90 90) u106 106)⟩,⟨(R u26 Z1397 26),Z5246,(R u26 Z1397 26),(R u26 Z1397 26)⟩,⟨Z2454,Z6534,Z2454,Z2454⟩,⟨Z3324,Z7106,Z3324,Z3324⟩⟩,⟨⟨(R u15 Z730 15),(R Z4734 u76 76),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u94 Z1644 94),Z5628,(R u94 Z1644 94),(R u94 Z1644 94)⟩,⟨(R u100 Z2683 100),Z6732,(R u100 Z2683 100),(R u100 Z2683 100)⟩,⟨Z3595,Z7218,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3876,(R Z7451 u118 118),(R u65 Z117 65)⟩,⟨Z985,(R Z4910 u76 76),Z985,Z985⟩,⟨(R Z2025 u104 104),(R Z6003 u104 104),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u63 Z3031 63),(R Z6894 u104 104),(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R u79 Z344 79),Z4148,(R Z7615 u104 104),(R u79 Z344 79)⟩,⟨(R u26 Z1238 26),Z5069,(R u26 Z1238 26),(R u26 Z1238 26)⟩,⟨Z2330,(R Z6227 u118 118),Z2330,Z2330⟩,⟨(R u94 Z3210 94),Z7031,(R u94 Z3210 94),(R u94 Z3210 94)⟩⟩,⟨⟨Z579,Z4472,(R Z7792 u118 118),Z579⟩,⟨Z1414,(R Z5292 u106 106),Z1414,Z1414⟩,⟨(R u113 Z2527 113),(R Z6594 u118 118),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3432,Z7139,Z3432,Z3432⟩⟩,⟨⟨(R u79 Z754 79),Z4757,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R (R Z1763 u102 102) u106 106),(R Z5725 u106 106),(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,⟨(R u56 (R u38 Z2767 38) 56),(R Z6757 u104 104),(R u56 (R u38 Z2767 38) 56),(R u56 (R u38 Z2767 38) 56)⟩,⟨Z3644,Z7251,Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3733,(R Z7288 u118 118),(R u65 Z19 65)⟩,⟨(R u49 (R u1 Z821 1) 49),Z4802,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u108 (R u100 Z1864 100) 108),(R Z5817 u106 106),(R u108 (R u100 Z1864 100) 108),(R u108 (R u100 Z1864 100) 108)⟩,⟨(R u56 Z2879 56),(R Z6802 u88 88),(R u56 Z2879 56),(R u56 Z2879 56)⟩⟩,⟨⟨Z179,Z4004,(R Z7525 u88 88),Z179⟩,⟨(R Z1022 u88 88),(R Z4960 u76 76),(R Z1022 u88 88),(R Z1022 u88 88)⟩,⟨Z2107,(R Z6075 u104 104),Z2107,Z2107⟩,⟨(R Z3096 u44 44),(R Z6939 u104 104),(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨(R Z400 u88 88),(R Z4226 u106 106),(R Z7665 u118 118),(R Z400 u88 88)⟩,⟨(R u26 Z1308 26),Z5146,(R u26 Z1308 26),(R u26 Z1308 26)⟩,⟨(R u38 Z2359 38),(R Z6370 u88 88),(R u38 Z2359 38),(R u38 Z2359 38)⟩,⟨(R u127 Z3252 127),(R Z7054 u88 88),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u79 Z660 79),Z4632,(R (R Z7828 u104 104) u118 118),(R u79 Z660 79)⟩,⟨(R u94 Z1480 94),Z5443,(R u94 Z1480 94),(R u94 Z1480 94)⟩,⟨(R u49 Z2548 49),(R Z6651 u104 104),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3495,(R Z7170 u118 118),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3774,Z7331,(R u1 Z36 1)⟩,⟨Z941,Z4848,Z941,Z941⟩,⟨(R u38 Z1929 38),(R Z5849 u106 106),(R u38 Z1929 38),(R u38 Z1929 38)⟩,⟨(R u113 Z2953 113),Z6828,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u65 Z238 65),(R Z4056 u76 76),(R (R Z7549 u88 88) u104 104),(R u65 Z238 65)⟩,⟨(R (R (R u86 Z1125 86) u88 88) u118 118),(R (R Z5005 u76 76) u106 106),(R (R (R u86 Z1125 86) u88 88) u118 118),(R (R (R u86 Z1125 86) u88 88) u118 118)⟩,⟨Z2153,Z6118,Z2153,Z2153⟩,⟨(R u108 Z3117 108),Z6972,(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩,⟨⟨(R u65 Z449 65),Z4340,Z7737,(R u65 Z449 65)⟩,⟨Z1377,Z5209,Z1377,Z1377⟩,⟨(R Z2398 u102 102),Z6426,(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨(R u63 (R u56 Z3272 56) 63),(R Z7091 u88 88),(R u63 (R u56 Z3272 56) 63),(R u63 (R u56 Z3272 56) 63)⟩⟩,⟨⟨Z710,Z4680,Z710,Z710⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5493 u106 106),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2622 113),Z6715,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3563,(R Z7203 u88 88),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3858,(R Z7380 u104 104),(R u65 Z68 65)⟩,⟨Z973,(R Z4888 u106 106),Z973,Z973⟩,⟨(R u38 Z1946 38),Z5959,(R u38 Z1946 38),(R u38 Z1946 38)⟩,⟨Z2986,Z6873,Z2986,Z2986⟩⟩,⟨⟨(R u15 Z302 15),(R Z4106 u76 76),(R Z7590 u104 104),(R u15 Z302 15)⟩,⟨Z1188,(R Z5043 u76 76),Z1188,Z1188⟩,⟨(R u108 Z2274 108),Z6170,(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨(R u127 Z3165 127),(R Z7009 u104 104),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z512,Z4428,(R Z7757 u118 118),Z512⟩,⟨Z1401,Z5256,Z1401,Z1401⟩,⟨Z2478,(R Z6543 u104 104),Z2478,Z2478⟩,⟨Z3335,Z7114,Z3335,Z3335⟩⟩,⟨⟨(R u15 Z734 15),(R Z4740 u76 76),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5639,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u100 Z2693 100),Z6738,(R u100 Z2693 100),(R u100 Z2693 100)⟩,⟨Z3615,Z7224,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3881,(R Z7486 u118 118),(R u65 Z128 65)⟩,⟨Z989,(R Z4917 u76 76),Z989,Z989⟩,⟨(R u38 Z2032 38),(R Z6022 u118 118),(R u38 Z2032 38),(R u38 Z2032 38)⟩,⟨(R u127 Z3049 127),(R Z6899 u118 118),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z354,Z4172,Z7627,Z354⟩,⟨Z1277,Z5090,Z1277,Z1277⟩,⟨Z2342,Z6246,Z2342,Z2342⟩,⟨(R u94 Z3219 94),Z7035,(R u94 Z3219 94),(R u94 Z3219 94)⟩⟩,⟨⟨(R Z589 u44 44),Z4498,(R Z7799 u104 104),(R Z589 u44 44)⟩,⟨Z1438,Z5299,Z1438,Z1438⟩,⟨(R u113 Z2531 113),(R Z6603 u104 104),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3437,Z7146,Z3437,Z3437⟩⟩,⟨⟨(R u15 Z760 15),Z4763,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R Z1787 u36 36),Z5730,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u63 (R u56 Z2814 56) 63),Z6763,(R u63 (R u56 Z2814 56) 63),(R u63 (R u56 Z2814 56) 63)⟩,⟨Z3672,Z7256,Z3672,Z3672⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3739,(R Z7292 u118 118),(R u65 Z23 65)⟩,⟨(R u113 (R u65 Z847 65) 113),Z4811,(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨(R u38 Z1875 38),Z5826,(R u38 Z1875 38),(R u38 Z1875 38)⟩,⟨(R u56 Z2883 56),Z6806,(R u56 Z2883 56),(R u56 Z2883 56)⟩⟩,⟨⟨(R Z188 u76 76),Z4018,(R Z7530 u88 88),(R Z188 u76 76)⟩,⟨(R Z1046 u22 22),(R Z4979 u76 76),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2122,Z6088,Z2122,Z2122⟩,⟨Z3101,(R Z6951 u88 88),Z3101,Z3101⟩⟩,⟨⟨(R (R Z404 u88 88) u104 104),Z4238,(R (R Z7671 u104 104) u118 118),(R (R Z404 u88 88) u104 104)⟩,⟨Z1341,(R Z5172 u106 106),Z1341,Z1341⟩,⟨(R u38 Z2363 38),(R Z6386 u88 88),(R u38 Z2363 38),(R u38 Z2363 38)⟩,⟨(R u127 Z3257 127),Z7062,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z693,Z4644,(R (R Z7832 u104 104) u118 118),Z693⟩,⟨(R u94 Z1529 94),Z5452,(R u94 Z1529 94),(R u94 Z1529 94)⟩,⟨(R u113 Z2569 113),Z6691,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3501,Z7175,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3800,Z7342,(R u1 Z40 1)⟩,⟨Z951,Z4854,Z951,Z951⟩,⟨(R u38 Z1933 38),Z5858,(R u38 Z1933 38),(R u38 Z1933 38)⟩,⟨Z2961,Z6844,Z2961,Z2961⟩⟩,⟨⟨(R u38 Z260 38),(R Z4072 u76 76),(R Z7556 u88 88),(R u38 Z260 38)⟩,⟨Z1153,(R Z5010 u76 76),Z1153,Z1153⟩,⟨(R Z2159 u44 44),Z6138,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R u63 Z3126 63),Z6979,(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨Z459,Z4348,Z7742,Z459⟩,⟨Z1388,Z5218,Z1388,Z1388⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z6442 u118 118),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3293 127),Z7095,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u94 Z714 94),Z4696,(R u94 Z714 94),(R u94 Z714 94)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5508,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2635 113),Z6721,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3572,(R (R Z7208 u88 88) u104 104),Z3572,Z3572⟩⟩⟩,⟨⟨⟨Z87,Z3862,(R Z7393 u118 118),Z87⟩,⟨Z977,Z4897,Z977,Z977⟩,⟨Z1990,Z5978,Z1990,Z1990⟩,⟨(R Z3013 u90 90),(R Z6881 u118 118),(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨(R u15 Z320 15),(R Z4116 u76 76),Z7597,(R u15 Z320 15)⟩,⟨(R u56 Z1192 56),(R Z5050 u76 76),(R u56 Z1192 56),(R u56 Z1192 56)⟩,⟨Z2295,Z6194,Z2295,Z2295⟩,⟨Z3194,Z7015,Z3194,Z3194⟩⟩,⟨⟨(R u15 Z519 15),Z4448,Z7765,(R u15 Z519 15)⟩,⟨(R u26 Z1406 26),Z5262,(R u26 Z1406 26),(R u26 Z1406 26)⟩,⟨(R Z2504 u104 104),Z6559,(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨Z3357,Z7129,Z3357,Z3357⟩⟩,⟨⟨(R u79 Z742 79),(R Z4746 u76 76),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5656 u106 106),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2738 113),Z6745,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3619,Z7229,Z3619,Z3619⟩⟩⟩,⟨⟨⟨Z146,Z3885,(R Z7498 u88 88),Z146⟩,⟨Z1000,(R Z4924 u76 76),Z1000,Z1000⟩,⟨Z2039,Z6030,Z2039,Z2039⟩,⟨(R u127 Z3057 127),Z6905,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z365,Z4188,Z7631,Z365⟩,⟨(R Z1285 u90 90),Z5097,(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2347,Z6290,Z2347,Z2347⟩,⟨(R u63 Z3233 63),(R Z7039 u88 88),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u15 Z620 15),Z4522,Z7804,(R u15 Z620 15)⟩,⟨(R Z1445 u76 76),Z5305,(R Z1445 u76 76),(R Z1445 u76 76)⟩,⟨(R u113 Z2535 113),Z6616,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3454,Z7151,Z3454,Z3454⟩⟩,⟨⟨(R u15 Z764 15),Z4769,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R u100 Z1797 100),(R Z5734 u106 106),(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R u127 Z2847 127),Z6769,(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3686,Z7268,Z3686,Z3686⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3760,(R (R Z7313 u88 88) u104 104),(R u65 Z27 65)⟩,⟨Z864,(R Z4831 u106 106),Z864,Z864⟩,⟨(R Z1919 u102 102),Z5834,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u49 Z2920 49),Z6815,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u1 Z213 1),Z4032,(R Z7538 u88 88),(R u1 Z213 1)⟩,⟨(R u86 Z1053 86),(R Z4987 u76 76),(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨(R Z2133 u106 106),(R Z6095 u118 118),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨Z3108,(R Z6956 u88 88),Z3108,Z3108⟩⟩,⟨⟨(R u1 Z415 1),Z4250,(R Z7676 u118 118),(R u1 Z415 1)⟩,⟨Z1362,(R Z5177 u106 106),Z1362,Z1362⟩,⟨Z2367,(R (R Z6395 u88 88) u118 118),Z2367,Z2367⟩,⟨(R u127 Z3263 127),Z7081,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R Z697 u30 30),(R Z4657 u106 106),(R Z7840 u118 118),(R Z697 u30 30)⟩,⟨(R u94 Z1536 94),Z5460,(R u94 Z1536 94),(R u94 Z1536 94)⟩,⟨(R u113 Z2576 113),(R Z6702 u118 118),(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨Z3519,Z7184,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3828,Z7359,(R u1 Z44 1)⟩,⟨Z964,(R Z4876 u106 106),Z964,Z964⟩,⟨(R u38 Z1937 38),Z5865,(R u38 Z1937 38),(R u38 Z1937 38)⟩,⟨Z2971,(R Z6856 u104 104),Z2971,Z2971⟩⟩,⟨⟨(R u86 Z276 86),(R Z4079 u76 76),(R (R Z7564 u88 88) u118 118),(R u86 Z276 86)⟩,⟨Z1171,(R Z5032 u76 76),Z1171,Z1171⟩,⟨(R Z2214 u44 44),Z6146,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u63 Z3140 63),(R Z6994 u104 104),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u26 Z475 26),Z4355,Z7747,(R u26 Z475 26)⟩,⟨Z1393,(R Z5240 u106 106),Z1393,Z1393⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z6466 u104 104),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u127 Z3300 127),Z7101,(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨Z719,Z4716,Z719,Z719⟩,⟨(R Z1628 u30 30),(R Z5601 u106 106),(R Z1628 u30 30),(R Z1628 u30 30)⟩,⟨(R u56 Z2665 56),Z6728,(R u56 Z2665 56),(R u56 Z2665 56)⟩,⟨Z3579,(R (R Z7213 u88 88) u118 118),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3868,(R (R Z7404 u88 88) u104 104),(R u1 Z92 1)⟩,⟨Z981,(R Z4904 u76 76),Z981,Z981⟩,⟨Z2016,Z5994,Z2016,Z2016⟩,⟨(R (R Z3017 u90 90) u106 106),(R Z6887 u88 88),(R (R Z3017 u90 90) u106 106),(R (R Z3017 u90 90) u106 106)⟩⟩,⟨⟨(R u79 Z335 79),Z4130,(R Z7605 u104 104),(R u79 Z335 79)⟩,⟨(R u56 Z1202 56),Z5058,(R u56 Z1202 56),(R u56 Z1202 56)⟩,⟨Z2326,(R Z6207 u104 104),Z2326,Z2326⟩,⟨(R Z3201 u30 30),(R (R Z7020 u104 104) u118 118),(R Z3201 u30 30),(R Z3201 u30 30)⟩⟩,⟨⟨(R u79 Z555 79),Z4462,(R Z7776 u104 104),(R u79 Z555 79)⟩,⟨(R u26 Z1410 26),(R Z5285 u106 106),(R u26 Z1410 26),(R u26 Z1410 26)⟩,⟨(R u49 Z2522 49),Z6567,(R u49 Z2522 49),(R u49 Z2522 49)⟩,⟨Z3393,Z7134,Z3393,Z3393⟩⟩,⟨⟨(R u79 Z747 79),Z4751,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1712,(R Z5689 u106 106),Z1712,Z1712⟩,⟨(R u113 Z2745 113),(R Z6750 u88 88),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3637,(R Z7236 u118 118),Z3637,Z3637⟩⟩⟩,⟨⟨⟨Z162,Z3980,(R Z7504 u88 88),Z162⟩,⟨Z1010,(R (R Z4930 u76 76) u106 106),Z1010,Z1010⟩,⟨(R u56 (R u38 Z2046 38) 56),Z6042,(R u56 (R u38 Z2046 38) 56),(R u56 (R u38 Z2046 38) 56)⟩,⟨Z3068,Z6914,Z3068,Z3068⟩⟩,⟨⟨Z374,Z4208,(R Z7645 u104 104),Z374⟩,⟨(R u26 Z1291 26),Z5116,(R u26 Z1291 26),(R u26 Z1291 26)⟩,⟨Z2351,Z6338,Z2351,Z2351⟩,⟨(R u63 Z3238 63),Z7044,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u15 Z634 15),Z4536,(R Z7815 u118 118),(R u15 Z634 15)⟩,⟨Z1465,Z5312,Z1465,Z1465⟩,⟨(R u113 Z2540 113),(R Z6624 u118 118),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3460,(R (R Z7156 u104 104) u118 118),Z3460,Z3460⟩⟩,⟨⟨(R u15 Z768 15),Z4776,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R u108 (R u100 Z1846 100) 108),Z5739,(R u108 (R u100 Z1846 100) 108),(R u108 (R u100 Z1846 100) 108)⟩,⟨(R Z2855 u120 120),Z6776,(R Z2855 u120 120),(R Z2855 u120 120)⟩,⟨Z3703,(R Z7272 u104 104),Z3703,Z3703⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3719,Z7279,(R u1 Z6 1)⟩,⟨(R u79 Z793 79),Z4783,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R u108 (R u100 Z1858 100) 108),Z5748,(R u108 (R u100 Z1858 100) 108),(R u108 (R u100 Z1858 100) 108)⟩,⟨(R u56 Z2875 56),(R Z6794 u88 88),(R u56 Z2875 56),(R u56 Z2875 56)⟩⟩,⟨⟨Z173,Z3998,(R Z7511 u88 88),Z173⟩,⟨(R Z1018 u88 88),(R Z4954 u76 76),(R Z1018 u88 88),(R Z1018 u88 88)⟩,⟨Z2099,Z6063,Z2099,Z2099⟩,⟨Z3093,(R Z6925 u104 104),Z3093,Z3093⟩⟩,⟨⟨Z379,Z4222,Z7651,Z379⟩,⟨(R u26 Z1302 26),(R Z5141 u106 106),(R u26 Z1302 26),(R u26 Z1302 26)⟩,⟨(R u38 Z2356 38),(R Z6362 u88 88),(R u38 Z2356 38),(R u38 Z2356 38)⟩,⟨(R u127 Z3248 127),Z7050,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u79 Z657 79),Z4552,(R (R Z7821 u104 104) u118 118),(R u79 Z657 79)⟩,⟨(R Z1471 u30 30),Z5439,(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u49 Z2545 49),(R Z6643 u104 104),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3488,Z7167,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3765,Z7320,(R u65 Z32 65)⟩,⟨Z917,(R Z4842 u106 106),Z917,Z917⟩,⟨(R u38 Z1926 38),(R Z5843 u106 106),(R u38 Z1926 38),(R u38 Z1926 38)⟩,⟨(R u113 Z2946 113),(R Z6822 u104 104),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u65 Z232 65),Z4046,(R Z7545 u88 88),(R u65 Z232 65)⟩,⟨(R u86 Z1108 86),(R Z4998 u76 76),(R u86 Z1108 86),(R u86 Z1108 86)⟩,⟨Z2144,Z6106,Z2144,Z2144⟩,⟨(R u108 Z3114 108),Z6968,(R u108 Z3114 108),(R u108 Z3114 108)⟩⟩,⟨⟨(R u65 Z441 65),Z4324,(R Z7687 u118 118),(R u65 Z441 65)⟩,⟨Z1371,Z5186,Z1371,Z1371⟩,⟨Z2390,Z6414,Z2390,Z2390⟩,⟨(R u63 (R u56 Z3269 56) 63),(R Z7087 u88 88),(R u63 (R u56 Z3269 56) 63),(R u63 (R u56 Z3269 56) 63)⟩⟩,⟨⟨Z706,(R Z4672 u106 106),(R Z7852 u118 118),Z706⟩,⟨(R u94 (R Z1549 u90 90) 94),(R Z5489 u106 106),(R u94 (R Z1549 u90 90) 94),(R u94 (R Z1549 u90 90) 94)⟩,⟨(R u49 Z2598 49),(R Z6711 u118 118),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3542,Z7198,Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3847,(R Z7375 u118 118),(R u65 Z65 65)⟩,⟨Z970,(R Z4883 u106 106),Z970,Z970⟩,⟨(R u38 Z1942 38),Z5915,(R u38 Z1942 38),(R u38 Z1942 38)⟩,⟨(R u26 Z2981 26),(R (R Z6867 u104 104) u118 118),(R u26 Z2981 26),(R u26 Z2981 26)⟩⟩,⟨⟨(R u86 Z290 86),(R Z4098 u76 76),Z7574,(R u86 Z290 86)⟩,⟨(R Z1180 u88 88),(R (R Z5040 u76 76) u106 106),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2231,(R Z6163 u118 118),Z2231,Z2231⟩,⟨(R u127 Z3162 127),Z7000,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R (R (R Z509 u76 76) u90 90) u106 106),Z4368,(R Z7753 u104 104),(R (R (R Z509 u76 76) u90 90) u106 106)⟩,⟨(R u26 Z1398 26),Z5247,(R u26 Z1398 26),(R u26 Z1398 26)⟩,⟨(R Z2475 u44 44),Z6535,(R Z2475 u44 44),(R Z2475 u44 44)⟩,⟨Z3325,Z7108,Z3325,Z3325⟩⟩,⟨⟨(R u15 Z731 15),(R Z4736 u76 76),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u94 Z1645 94),Z5630,(R u94 Z1645 94),(R u94 Z1645 94)⟩,⟨(R u100 Z2687 100),(R Z6734 u88 88),(R u100 Z2687 100),(R u100 Z2687 100)⟩,⟨Z3596,Z7219,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3878,(R (R Z7472 u104 104) u118 118),(R u65 Z118 65)⟩,⟨Z986,(R Z4913 u76 76),Z986,Z986⟩,⟨(R Z2027 u104 104),Z6006,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u63 Z3036 63),Z6895,(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u79 Z346 79),Z4160,(R (R Z7616 u104 104) u118 118),(R u79 Z346 79)⟩,⟨(R u26 Z1241 26),Z5071,(R u26 Z1241 26),(R u26 Z1241 26)⟩,⟨Z2331,Z6230,Z2331,Z2331⟩,⟨(R u94 Z3213 94),(R Z7032 u118 118),(R u94 Z3213 94),(R u94 Z3213 94)⟩⟩,⟨⟨Z586,(R Z4488 u106 106),Z7793,Z586⟩,⟨Z1425,(R Z5294 u106 106),Z1425,Z1425⟩,⟨(R u113 Z2528 113),(R Z6595 u118 118),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3433,(R Z7143 u118 118),Z3433,Z3433⟩⟩,⟨⟨(R u79 Z757 79),Z4760,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1765,Z5726,Z1765,Z1765⟩,⟨Z2806,Z6760,Z2806,Z2806⟩,⟨Z3647,Z7253,Z3647,Z3647⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3735,Z7289,(R u65 Z20 65)⟩,⟨(R u49 (R u1 Z827 1) 49),(R Z4806 u106 106),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R (R u100 Z1867 100) u104 104),(R Z5819 u106 106),(R (R u100 Z1867 100) u104 104),(R (R u100 Z1867 100) u104 104)⟩,⟨(R u56 Z2880 56),(R Z6803 u88 88),(R u56 Z2880 56),(R u56 Z2880 56)⟩⟩,⟨⟨(R u100 Z180 100),Z4005,(R Z7527 u88 88),(R u100 Z180 100)⟩,⟨Z1023,(R Z4962 u76 76),Z1023,Z1023⟩,⟨Z2108,(R Z6076 u104 104),Z2108,Z2108⟩,⟨(R Z3097 u44 44),(R Z6946 u88 88),(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨(R Z401 u104 104),(R Z4228 u106 106),(R Z7667 u104 104),(R Z401 u104 104)⟩,⟨(R (R u26 Z1309 26) u30 30),(R Z5165 u106 106),(R (R u26 Z1309 26) u30 30),(R (R u26 Z1309 26) u30 30)⟩,⟨Z2360,(R (R Z6374 u88 88) u104 104),Z2360,Z2360⟩,⟨(R u127 Z3253 127),Z7055,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z671,Z4634,(R Z7829 u104 104),Z671⟩,⟨(R u94 Z1482 94),(R Z5447 u106 106),(R u94 Z1482 94),(R u94 Z1482 94)⟩,⟨(R u49 Z2549 49),Z6663,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3496,Z7171,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3793,(R Z7336 u104 104),(R u1 Z37 1)⟩,⟨Z948,Z4851,Z948,Z948⟩,⟨(R u38 Z1930 38),(R Z5852 u106 106),(R u38 Z1930 38),(R u38 Z1930 38)⟩,⟨(R u113 Z2955 113),Z6840,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u65 Z239 65),(R Z4062 u76 76),(R (R (R Z7550 u88 88) u104 104) u118 118),(R u65 Z239 65)⟩,⟨Z1129,(R Z5006 u76 76),Z1129,Z1129⟩,⟨Z2154,Z6123,Z2154,Z2154⟩,⟨Z3119,Z6974,Z3119,Z3119⟩⟩,⟨⟨(R u65 Z450 65),(R Z4342 u106 106),(R Z7739 u118 118),(R u65 Z450 65)⟩,⟨Z1381,Z5210,Z1381,Z1381⟩,⟨(R (R Z2399 u102 102) u106 106),Z6434,(R (R Z2399 u102 102) u106 106),(R (R Z2399 u102 102) u106 106)⟩,⟨(R u63 (R u56 Z3273 56) 63),(R Z7092 u88 88),(R u63 (R u56 Z3273 56) 63),(R u63 (R u56 Z3273 56) 63)⟩⟩,⟨⟨(R u94 Z711 94),Z4688,(R u94 Z711 94),(R u94 Z711 94)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5498,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2624 113),(R Z6717 u88 88),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3564,(R Z7205 u88 88),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3859,(R (R Z7381 u104 104) u118 118),(R u65 Z69 65)⟩,⟨Z974,Z4890,Z974,Z974⟩,⟨(R u38 Z1948 38),Z5962,(R u38 Z1948 38),(R u38 Z1948 38)⟩,⟨Z2992,Z6878,Z2992,Z2992⟩⟩,⟨⟨(R u15 Z305 15),(R Z4108 u76 76),Z7594,(R u15 Z305 15)⟩,⟨(R u56 Z1189 56),(R Z5045 u76 76),(R u56 Z1189 56),(R u56 Z1189 56)⟩,⟨(R u108 (R u100 Z2276 100) 108),(R Z6178 u88 88),(R u108 (R u100 Z2276 100) 108),(R u108 (R u100 Z2276 100) 108)⟩,⟨(R u127 Z3166 127),Z7012,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u15 Z513 15),Z4438,Z7758,(R u15 Z513 15)⟩,⟨Z1402,Z5257,Z1402,Z1402⟩,⟨(R Z2479 u44 44),Z6547,(R Z2479 u44 44),(R Z2479 u44 44)⟩,⟨Z3341,Z7115,Z3341,Z3341⟩⟩,⟨⟨(R u15 Z735 15),(R Z4743 u76 76),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5643,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R Z2695 u120 120),(R Z6741 u104 104),(R Z2695 u120 120),(R Z2695 u120 120)⟩,⟨Z3616,(R Z7225 u118 118),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3882,(R Z7489 u88 88),(R u65 Z130 65)⟩,⟨Z990,(R Z4919 u76 76),Z990,Z990⟩,⟨(R u56 (R u38 Z2033 38) 56),(R Z6023 u118 118),(R u56 (R u38 Z2033 38) 56),(R u56 (R u38 Z2033 38) 56)⟩,⟨(R u127 Z3050 127),Z6900,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z356,Z4174,(R Z7628 u118 118),Z356⟩,⟨Z1280,Z5091,Z1280,Z1280⟩,⟨Z2343,Z6255,Z2343,Z2343⟩,⟨(R u94 Z3222 94),(R Z7036 u118 118),(R u94 Z3222 94),(R u94 Z3222 94)⟩⟩,⟨⟨(R Z590 u44 44),Z4500,(R Z7800 u104 104),(R Z590 u44 44)⟩,⟨(R (R Z1441 u76 76) u90 90),Z5301,(R (R Z1441 u76 76) u90 90),(R (R Z1441 u76 76) u90 90)⟩,⟨(R u113 Z2532 113),(R Z6604 u104 104),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3439,Z7148,Z3439,Z3439⟩⟩,⟨⟨(R u15 Z761 15),Z4764,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R Z1788 u36 36),Z5731,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u63 (R u56 Z2815 56) 63),(R Z6765 u88 88),(R u63 (R u56 Z2815 56) 63),(R u63 (R u56 Z2815 56) 63)⟩,⟨Z3680,Z7261,Z3680,Z3680⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3756,(R Z7307 u88 88),(R u65 Z24 65)⟩,⟨(R u113 (R u65 Z853 65) 113),Z4812,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1911,Z5827,Z1911,Z1911⟩,⟨(R u56 Z2884 56),Z6808,(R u56 Z2884 56),(R u56 Z2884 56)⟩⟩,⟨⟨Z194,(R Z4024 u106 106),(R (R Z7532 u88 88) u104 104),Z194⟩,⟨(R Z1048 u22 22),(R Z4980 u76 76),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z2125,Z6090,Z2125,Z2125⟩,⟨(R u108 Z3105 108),(R (R Z6952 u88 88) u104 104),(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩,⟨⟨(R (R Z405 u88 88) u104 104),Z4245,(R Z7672 u104 104),(R (R Z405 u88 88) u104 104)⟩,⟨Z1343,(R Z5173 u106 106),Z1343,Z1343⟩,⟨Z2364,(R Z6390 u88 88),Z2364,Z2364⟩,⟨(R u127 Z3259 127),Z7067,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R Z694 u30 30),Z4648,Z7837,(R Z694 u30 30)⟩,⟨(R u94 Z1530 94),Z5453,(R u94 Z1530 94),(R u94 Z1530 94)⟩,⟨(R u113 Z2570 113),(R Z6694 u118 118),(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3505,Z7176,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3823,Z7354,(R u1 Z41 1)⟩,⟨Z952,Z4855,Z952,Z952⟩,⟨(R u38 Z1934 38),Z5859,(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨Z2965,Z6845,Z2965,Z2965⟩⟩,⟨⟨(R u38 Z262 38),(R Z4076 u76 76),(R Z7561 u88 88),(R u38 Z262 38)⟩,⟨Z1154,(R Z5011 u76 76),Z1154,Z1154⟩,⟨(R Z2162 u44 44),Z6139,(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨(R u63 Z3127 63),(R Z6980 u118 118),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z466,Z4350,Z7744,Z466⟩,⟨Z1389,Z5220,Z1389,Z1389⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6446,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3294 127),Z7097,(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨Z715,Z4704,Z715,Z715⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5591 u106 106),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2636 113),Z6723,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3574,(R Z7209 u88 88),Z3574,Z3574⟩⟩⟩,⟨⟨⟨Z88,Z3863,Z7394,Z88⟩,⟨Z978,Z4899,Z978,Z978⟩,⟨Z2001,Z5982,Z2001,Z2001⟩,⟨(R (R Z3014 u90 90) u106 106),Z6882,(R (R Z3014 u90 90) u106 106),(R (R Z3014 u90 90) u106 106)⟩⟩,⟨⟨(R u79 Z328 79),(R Z4120 u76 76),(R Z7598 u104 104),(R u79 Z328 79)⟩,⟨Z1199,(R Z5052 u76 76),Z1199,Z1199⟩,⟨Z2300,Z6198,Z2300,Z2300⟩,⟨Z3198,(R Z7016 u104 104),Z3198,Z3198⟩⟩,⟨⟨(R u15 Z531 15),Z4452,(R Z7766 u118 118),(R u15 Z531 15)⟩,⟨(R u26 Z1407 26),Z5264,(R u26 Z1407 26),(R u26 Z1407 26)⟩,⟨(R u49 Z2509 49),(R Z6562 u118 118),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3359,(R Z7130 u104 104),Z3359,Z3359⟩⟩,⟨⟨(R u79 Z743 79),(R Z4747 u76 76),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5657,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2739 113),(R Z6746 u118 118),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3620,(R Z7231 u104 104),Z3620,Z3620⟩⟩⟩,⟨⟨⟨Z147,Z3886,(R (R Z7499 u88 88) u118 118),Z147⟩,⟨Z1004,(R Z4925 u76 76),Z1004,Z1004⟩,⟨(R u56 Z2040 56),Z6031,(R u56 Z2040 56),(R u56 Z2040 56)⟩,⟨(R u127 Z3061 127),Z6907,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z366,Z4194,(R Z7632 u118 118),Z366⟩,⟨(R Z1286 u90 90),Z5098,(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2348,Z6298,Z2348,Z2348⟩,⟨(R u63 Z3234 63),Z7040,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u15 Z621 15),Z4524,Z7812,(R u15 Z621 15)⟩,⟨(R (R Z1446 u76 76) u90 90),Z5306,(R (R Z1446 u76 76) u90 90),(R (R Z1446 u76 76) u90 90)⟩,⟨(R u113 Z2536 113),Z6619,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3455,(R Z7152 u104 104),Z3455,Z3455⟩⟩,⟨⟨(R u15 Z765 15),Z4771,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u100 Z1800 100),(R Z5736 u106 106),(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨(R u127 Z2849 127),Z6771,(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3688,Z7269,Z3688,Z3688⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3761,(R Z7316 u88 88),(R u65 Z28 65)⟩,⟨(R Z887 u22 22),Z4834,(R Z887 u22 22),(R Z887 u22 22)⟩,⟨(R Z1920 u102 102),(R Z5838 u106 106),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u49 Z2921 49),(R Z6816 u118 118),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u65 Z221 65),Z4034,(R (R Z7539 u88 88) u104 104),(R u65 Z221 65)⟩,⟨(R u86 Z1057 86),(R Z4989 u76 76),(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨(R Z2134 u106 106),(R Z6096 u118 118),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u108 Z3109 108),(R (R Z6957 u88 88) u118 118),(R u108 Z3109 108),(R u108 Z3109 108)⟩⟩,⟨⟨(R u1 Z426 1),Z4252,Z7677,(R u1 Z426 1)⟩,⟨Z1364,Z5178,Z1364,Z1364⟩,⟨(R u38 Z2368 38),(R Z6398 u88 88),(R u38 Z2368 38),(R u38 Z2368 38)⟩,⟨(R u63 Z3265 63),(R Z7082 u88 88),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨Z702,(R Z4658 u106 106),Z7841,Z702⟩,⟨(R u94 (R u86 Z1540 86) 94),Z5462,(R u94 (R u86 Z1540 86) 94),(R u94 (R u86 Z1540 86) 94)⟩,⟨(R u113 Z2577 113),(R Z6703 u118 118),(R u113 Z2577 113),(R u113 Z2577 113)⟩,⟨Z3521,Z7185,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3829,(R Z7360 u118 118),(R u1 Z45 1)⟩,⟨Z965,Z4877,Z965,Z965⟩,⟨(R u38 Z1938 38),Z5871,(R u38 Z1938 38),(R u38 Z1938 38)⟩,⟨(R u26 Z2972 26),(R Z6861 u118 118),(R u26 Z2972 26),(R u26 Z2972 26)⟩⟩,⟨⟨(R u86 Z281 86),(R Z4080 u76 76),(R Z7565 u88 88),(R u86 Z281 86)⟩,⟨Z1174,(R Z5034 u76 76),Z1174,Z1174⟩,⟨(R u108 Z2217 108),Z6154,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R u127 Z3151 127),Z6995,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u26 Z478 26),Z4356,(R Z7748 u104 104),(R u26 Z478 26)⟩,⟨Z1394,Z5241,Z1394,Z1394⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6482,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3317,Z7103,Z3317,Z3317⟩⟩,⟨⟨(R u15 Z726 15),Z4720,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R Z1629 u30 30),Z5604,(R Z1629 u30 30),(R Z1629 u30 30)⟩,⟨(R Z2671 u36 36),(R Z6729 u118 118),(R Z2671 u36 36),(R Z2671 u36 36)⟩,⟨Z3589,(R Z7214 u88 88),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3873,(R Z7416 u104 104),(R u1 Z104 1)⟩,⟨Z982,(R Z4906 u76 76),Z982,Z982⟩,⟨Z2019,Z5995,Z2019,Z2019⟩,⟨Z3018,Z6888,Z3018,Z3018⟩⟩,⟨⟨(R u79 Z340 79),Z4132,Z7609,(R u79 Z340 79)⟩,⟨(R Z1203 u22 22),Z5061,(R Z1203 u22 22),(R Z1203 u22 22)⟩,⟨Z2327,Z6218,Z2327,Z2327⟩,⟨(R Z3202 u30 30),(R Z7021 u104 104),(R Z3202 u30 30),(R Z3202 u30 30)⟩⟩,⟨⟨(R u79 Z556 79),Z4464,(R Z7778 u104 104),(R u79 Z556 79)⟩,⟨Z1411,Z5286,Z1411,Z1411⟩,⟨(R u49 Z2524 49),(R Z6574 u104 104),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3395,(R Z7135 u118 118),Z3395,Z3395⟩⟩,⟨⟨(R u79 Z748 79),Z4753,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u38 Z1729 38),Z5693,(R u38 Z1729 38),(R u38 Z1729 38)⟩,⟨(R Z2750 u118 118),Z6751,(R Z2750 u118 118),(R Z2750 u118 118)⟩,⟨Z3639,Z7237,Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3982,(R (R Z7505 u88 88) u104 104),(R Z164 u36 36)⟩,⟨Z1011,(R Z4933 u76 76),Z1011,Z1011⟩,⟨(R u56 Z2050 56),(R Z6046 u88 88),(R u56 Z2050 56),(R u56 Z2050 56)⟩,⟨Z3071,(R Z6915 u118 118),Z3071,Z3071⟩⟩,⟨⟨Z375,Z4209,Z7646,Z375⟩,⟨(R u26 Z1292 26),(R Z5120 u106 106),(R u26 Z1292 26),(R u26 Z1292 26)⟩,⟨Z2352,(R Z6342 u118 118),Z2352,Z2352⟩,⟨(R u63 Z3239 63),Z7045,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u79 Z645 79),Z4538,Z7816,(R u79 Z645 79)⟩,⟨Z1467,Z5431,Z1467,Z1467⟩,⟨Z2541,(R Z6631 u104 104),Z2541,Z2541⟩,⟨Z3462,(R Z7157 u104 104),Z3462,Z3462⟩⟩,⟨⟨(R u79 Z786 79),(R Z4777 u106 106),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u100 Z1848 100),Z5741,(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R u56 Z2860 56),(R Z6777 u118 118),(R u56 Z2860 56),(R u56 Z2860 56)⟩,⟨Z3708,(R Z7274 u104 104),Z3708,Z3708⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36497 ok36497)
