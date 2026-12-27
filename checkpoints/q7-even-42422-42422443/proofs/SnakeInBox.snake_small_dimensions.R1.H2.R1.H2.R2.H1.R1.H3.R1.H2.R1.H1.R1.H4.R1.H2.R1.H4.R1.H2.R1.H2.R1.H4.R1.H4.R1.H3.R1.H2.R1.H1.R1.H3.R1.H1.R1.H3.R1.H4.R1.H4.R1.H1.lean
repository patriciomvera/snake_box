import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H3_R1_H4_R1_H4_R1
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
private def s39035 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3440961) (lf 909808493555744788) (lf 57349)) (node (lf 31339370061861) (lf 1008923977362178134) (lf 9002839868166017318962) (lf 31339370061861)) (node (lf 44535120453641) (lf 9150539919346505515054) (lf 44535120453641) (lf 44535120453641)) (node (lf 7315742795) (lf 891817740988891178) (lf 7315742795) (lf 7315742795))) (node (node (lf 1384585) (lf 3457393) (lf 9002758795676143108132) (lf 1384585)) (node (lf 11142328842320922066958) (lf 981870486714122268) (lf 909830485801779260) (lf 11142328842320922066958)) (node (lf 133605092909203) (lf 7896044233139708969014) (lf 133605092909203) (lf 133605092909203)) (node (lf 68727597867109) (lf 936853738202202168) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 1237139) (lf 107213658636328) (lf 945846088681275428) (lf 1237139)) (node (lf 30239992635415) (lf 8264979106917989695528) (lf 1098989367538319434) (lf 30239992635415)) (node (lf 121510733439179) (lf 9298276025712291807322) (lf 121510733439179) (lf 121510733439179)) (node (lf 70926889558125) (lf 1004423677142073424) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 1826971) (lf 1116999921649516590) (lf 990885383489945642) (lf 1826971)) (node (lf 4094074909) (lf 9150422824656682041388) (lf 4094074909) (lf 4094074909)) (node (lf 942181) (lf 122605479493652) (lf 942181) (lf 942181)) (node (lf 3285391) (lf 74774038839304) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1204363) (lf 3457353) (lf 6936804515414115024916) (lf 1204363)) (node (lf 101166412513444) (lf 756690502795198492) (lf 1098976173398753330) (lf 101166412513444)) (node (lf 119860392116362) (lf 100060793061428) (lf 119860392116362) (lf 119860392116362)) (node (lf 7584211023) (lf 103360468844592) (lf 7584211023) (lf 7584211023))) (node (node (lf 1417349) (lf 3375485) (lf 936838887815643172) (lf 1417349)) (node (lf 62125695672361) (lf 9298140883638609985564) (lf 7453376426261984362564) (lf 62125695672361)) (node (lf 64327135043605) (lf 1080966172667084858) (lf 64327135043605) (lf 64327135043605)) (node (lf 9298276040563618513108) (lf 945860937725395004) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 1515669) (lf 94568939159596) (lf 7674674288259443916838) (lf 1515669)) (node (lf 9076653869361651826838) (lf 9298113868637915480104) (lf 1098999263142969436) (lf 9076653869361651826838)) (node (lf 51133398294557) (lf 122604673695752) (lf 51133398294557) (lf 51133398294557)) (node (lf 1153060609606975676) (lf 1098999268176199772) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 1400995) (lf 138549404860468) (lf 101162049536048) (lf 1400995)) (node (lf 1564859) (lf 7896161321232462676012) (lf 1564859) (lf 1564859)) (node (lf 1990851) (lf 1004410480049553444) (lf 1990851) (lf 1990851)) (node (lf 3522845) (lf 7305757404690416893960) (lf 3522845) (lf 3522845)))) (node (node (node (lf 13221568645) (lf 3473751) (lf 7748515297854340235284) (lf 13221568645)) (node (lf 102815948431499) (lf 9150359765465805717532) (lf 7674737348549831868472) (lf 102815948431499)) (node (lf 44535523139655) (lf 123151745351732) (lf 44535523139655) (lf 44535523139655)) (node (lf 62129454063665) (lf 14966161456) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 1204243) (lf 878294296783290396) (lf 7748461263454904713252) (lf 1204243)) (node (lf 837769598262853778) (lf 8855211866882985787432) (lf 8117513256112264724548) (lf 837769598262853778)) (node (lf 14295802005) (lf 1008923970718318664) (lf 14295802005) (lf 14295802005)) (node (lf 16577781943) (lf 1004418178778546244) (lf 16577781943) (lf 16577781943))) (node (node (lf 14698111115) (lf 1008900885470511148) (lf 1098969576329019430) (lf 14698111115)) (node (lf 16711622839) (lf 7822203208151649861676) (lf 16711622839) (lf 16711622839)) (node (lf 123709890977949) (lf 990896930509520904) (lf 123709890977949) (lf 123709890977949)) (node (lf 2056439) (lf 9002677715489687502856) (lf 2056439) (lf 2056439))) (node (node (lf 30239724216359) (lf 954870335869190202) (lf 990899676335603760) (lf 30239724216359)) (node (lf 680003) (lf 9298167914032467279916) (lf 680003) (lf 680003)) (node (lf 16443547813) (lf 860280998456541222) (lf 16443547813) (lf 16443547813)) (node (lf 3244331) (lf 891787500258377736) (lf 3244331) (lf 3244331)))) (node (node (node (lf 13355835527) (lf 3162467) (lf 8117513229723985657876) (lf 13355835527)) (node (lf 59926672416805) (lf 1008892084880834588) (lf 990893080071340088) (lf 59926672416805)) (node (lf 62128917192777) (lf 981902372551442484) (lf 62128917192777) (lf 62128917192777)) (node (lf 7718199347) (lf 1004418177570586674) (lf 7718199347) (lf 7718199347))) (node (node (lf 46731190509573) (lf 1116999920441557020) (lf 8117450188125295378468) (lf 46731190509573)) (node (lf 33538930286613) (lf 92364211650600) (lf 990900776652734534) (lf 33538930286613)) (node (lf 16711868629) (lf 9150548947436481200212) (lf 16711868629) (lf 16711868629)) (node (lf 1153058410315284664) (lf 108864469794886) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 14832345243) (lf 878304193596047406) (lf 7674692304856976687146) (lf 14832345243)) (node (lf 138001260109979) (lf 1116987273641361452) (lf 138001260109979) (lf 138001260109979)) (node (lf 778327) (lf 1004403881905946644) (lf 778327) (lf 778327)) (node (lf 8658034801) (lf 7674593206973476683784) (lf 8658034801) (lf 8658034801))) (node (node (lf 6715398561535624495238) (lf 136352529055816) (lf 114356189265968) (lf 6715398561535624495238)) (node (lf 1630279) (lf 9150404811357684154414) (lf 1630279) (lf 1630279)) (node (lf 1108016365720617126) (lf 1004418176765280294) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3424565) (lf 7674584206371291693076) (lf 3424565) (lf 3424565))))) (node (node (node (node (lf 155659) (lf 3547567) (lf 81370840170516) (lf 155659)) (node (lf 57728185999397) (lf 1008926176385433690) (lf 846774593728774194) (lf 57728185999397)) (node (lf 57729259970569) (lf 8265123225404600696878) (lf 57729259970569) (lf 57729259970569)) (node (lf 16040943787) (lf 945860936517435434) (lf 16040943787) (lf 16040943787))) (node (node (lf 5033517067) (lf 3178869) (lf 7231889378995314442276) (lf 5033517067)) (node (lf 131403384938639) (lf 1134992876326420508) (lf 8117504244514963456060) (lf 131403384938639)) (node (lf 8929206032956583854226) (lf 1116992771199664182) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 68727329169461) (lf 1004423675531460664) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 12282159251) (lf 981891932425502760) (lf 1098968476817358884) (lf 12282159251)) (node (lf 11437512781245968695318) (lf 954855485617012776) (lf 990906274210873424) (lf 11437512781245968695318)) (node (lf 9224371956933029675210) (lf 9298276037806919712880) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 68726792364093) (lf 1099000918584492112) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 1564815) (lf 102265520603188) (lf 828760191729549360) (lf 1564815)) (node (lf 8389107741) (lf 963864884029227052) (lf 8389107741) (lf 8389107741)) (node (lf 1892581) (lf 1004393987374891044) (lf 1892581) (lf 1892581)) (node (lf 3211529) (lf 9002812823478508863496) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1597587) (lf 3359055) (lf 7748461254658811691028) (lf 1597587)) (node (lf 101166412497032) (lf 8043537106642709839900) (lf 7674692312553558081592) (lf 101166412497032)) (node (lf 6241787979) (lf 1080963973643681844) (lf 6241787979) (lf 6241787979)) (node (lf 16175194347) (lf 108864469516336) (lf 16175194347) (lf 16175194347))) (node (node (lf 3154239499) (lf 3506557) (lf 1098968476816900132) (lf 3154239499)) (node (lf 1466419) (lf 9298239962830412316700) (lf 891820485338775620) (lf 1466419)) (node (lf 14832804051) (lf 8855446063959214129210) (lf 14832804051) (lf 14832804051)) (node (lf 1135041812513980628) (lf 105015977771068) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 1946378259) (lf 878301994438541356) (lf 7231970444888118886438) (lf 1946378259)) (node (lf 31339772813353) (lf 8855419032465845207080) (lf 31339772813353) (lf 31339772813353)) (node (lf 6510321749) (lf 1004403881100640264) (lf 6510321749) (lf 6510321749)) (node (lf 1153060609204125884) (lf 134153237332072) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 88253503491431971867082756) (lf 107214598111286) (lf 891816085010481200) (lf 88253503491431971867082756)) (node (lf 4094042145) (lf 9150539918246993887276) (lf 4094042145) (lf 4094042145)) (node (lf 1876069) (lf 1004413778584485924) (lf 1876069) (lf 1876069)) (node (lf 3195173) (lf 846751503716155400) (lf 3195173) (lf 3195173)))) (node (node (node (lf 11074183301) (lf 3391835) (lf 7674737328758622568468) (lf 11074183301)) (node (lf 8633913991695816810658) (lf 783712101901647900) (lf 891813888537444408) (lf 8633913991695816810658)) (node (lf 100949364644900102929465358) (lf 116553870327860) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 140753663541456) (lf 1004403883919212594) (lf 140753663541456) (lf 140753663541456))) (node (node (lf 10134659219) (lf 878297595318222876) (lf 7231970443788607258660) (lf 10134659219)) (node (lf 8929061901273685835922) (lf 6715398561528040243240) (lf 990899677409542212) (lf 8929061901273685835922)) (node (lf 134705007206549) (lf 1080987063388209224) (lf 134705007206549) (lf 134705007206549)) (node (lf 70926621122665) (lf 122608700686404) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 33537051025429) (lf 1080958476085649452) (lf 936842186350526506) (lf 33537051025429)) (node (lf 33539064487979) (lf 8855220876281263800364) (lf 33539064487979) (lf 33539064487979)) (node (lf 139103322218709) (lf 122604674187272) (lf 139103322218709) (lf 139103322218709)) (node (lf 2023663) (lf 6567779555349635563528) (lf 2023663) (lf 2023663))) (node (node (lf 56628540203047) (lf 1008908582051905594) (lf 936857579513495600) (lf 56628540203047)) (node (lf 1728707) (lf 819750793317351470) (lf 1728707) (lf 1728707)) (node (lf 7449944167) (lf 860285396503117862) (lf 7449944167) (lf 7449944167)) (node (lf 3440943) (lf 936823496263729160) (lf 3440943) (lf 3440943)))) (node (node (node (lf 7305658333200028598407) (lf 3309923) (lf 9003001981259928535060) (lf 7305658333200028598407)) (node (lf 103915460059301) (lf 6863008536317934354460) (lf 7305793462074738245692) (lf 103915460059301)) (node (lf 50033618231379) (lf 1135024762163740724) (lf 50033618231379) (lf 50033618231379)) (node (lf 16443662515) (lf 105015306715186) (lf 16443662515) (lf 16443662515))) (node (node (lf 10182981059645553156114) (lf 774711499381112872) (lf 7674737337554715590692) (lf 10182981059645553156114)) (node (lf 64325255864341) (lf 1008898681950601256) (lf 1098987168515063878) (lf 64325255864341)) (node (lf 2040023) (lf 9150593983432754987092) (lf 2040023) (lf 2040023)) (node (lf 8255135803) (lf 1099000917913403462) (lf 8255135803) (lf 8255135803))) (node (node (lf 14832607389) (lf 107214061289518) (lf 7305793452179133595690) (lf 14832607389)) (node (lf 9224227824150620029082) (lf 819749695416352812) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1827031) (lf 1004410478975811604) (lf 1827031) (lf 1827031)) (node (lf 1056881) (lf 6936741458422261956616) (lf 1056881) (lf 1056881))) (node (node (lf 8486322024707295297670) (lf 119859854393422) (lf 115455700910128) (lf 8486322024707295297670)) (node (lf 47834057990151) (lf 8855274920576303972398) (lf 47834057990151) (lf 47834057990151)) (node (lf 57731273269289) (lf 122606687420454) (lf 57731273269289) (lf 57731273269289)) (node (lf 3506487) (lf 738671709997269012) (lf 3506487) (lf 3506487))))) (node (node (node (node (lf 1138821) (lf 3260741) (lf 7231925398996240449556) (lf 1138821)) (node (lf 57727649128457) (lf 1080987068958376032) (lf 9002902918560800620594) (lf 57727649128457)) (node (lf 1663051) (lf 8855446057362144362542) (lf 1663051) (lf 1663051)) (node (lf 1126030764498567338) (lf 105014769844266) (lf 1126030764498567338) (lf 1126030764498567338))) (node (node (lf 1663115) (lf 3375481) (lf 765702103586127908) (lf 1663115)) (node (lf 1071961176664227982) (lf 8043735265026314502172) (lf 945859283089244220) (lf 1071961176664227982)) (node (lf 64327672045651) (lf 9150539923744552026166) (lf 64327672045651) (lf 64327672045651)) (node (lf 112434676543674628493180980) (lf 1098983324787834936) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 14429905047) (lf 1080971124227833896) (lf 828753594659766310) (lf 14429905047)) (node (lf 101717107957911) (lf 1116985074618269736) (lf 1098992666073170000) (lf 101717107957911)) (node (lf 9224371956382669815962) (lf 860268901815189512) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 114852675792886373586534460) (lf 115461539594322) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 6509830173) (lf 116561319460916) (lf 1098976173398310960) (lf 6509830173)) (node (lf 139100906021037) (lf 1116987273641525292) (lf 139100906021037) (lf 139100906021037)) (node (lf 1876131) (lf 122606552743972) (lf 1876131) (lf 1876131)) (node (lf 3277077) (lf 7453313342881852227592) (lf 3277077) (lf 3277077)))) (node (node (node (lf 2483101701) (lf 3490127) (lf 7674692292762348781588) (lf 2483101701)) (node (lf 58827831877675) (lf 6420241642551826022428) (lf 7305793459875714990136) (lf 58827831877675)) (node (lf 7315628107) (lf 954865381221548084) (lf 7315628107) (lf 7315628107)) (node (lf 16040911023) (lf 114362027737136) (lf 16040911023) (lf 16040911023))) (node (node (lf 1433743) (lf 3408255) (lf 7305712384087305895972) (lf 1433743)) (node (lf 63225878437907) (lf 6715389554328785485864) (lf 7748542345840383574084) (lf 63225878437907)) (node (lf 134705007206611) (lf 116553870327880) (lf 134705007206611) (lf 134705007206611)) (node (lf 8121147495) (lf 1099000917242314812) (lf 8121147495) (lf 8121147495))) (node (node (lf 6107389979) (lf 94562832375852) (lf 9002857875967457067046) (lf 6107389979)) (node (lf 66524279136297) (lf 9150666016837537234984) (lf 66524279136297) (lf 66524279136297)) (node (lf 6510321693) (lf 1004410478170505224) (lf 6510321693) (lf 6510321693)) (node (lf 1007727) (lf 6051198663690790535176) (lf 1007727) (lf 1007727))) (node (node (lf 88255274414894044026257412) (lf 981891933365026870) (lf 990895278289027120) (lf 88255274414894044026257412)) (node (lf 1441222253529727024) (lf 9150548925446248644652) (lf 1441222253529727024) (lf 1441222253529727024)) (node (lf 7047258149) (lf 1004418176631062564) (lf 7047258149) (lf 7047258149)) (node (lf 3326245) (lf 7674728314962298044424) (lf 3326245) (lf 3326245)))) (node (node (node (lf 2617319431) (lf 3318163) (lf 7748542319452104507412) (lf 2617319431)) (node (lf 1417261) (lf 9297942725255005323292) (lf 909828287046959160) (lf 1417261)) (node (lf 6510223439) (lf 136347495546932) (lf 6510223439) (lf 6510223439)) (node (lf 140753663541456) (lf 1004410480989077554) (lf 140753663541456) (lf 140753663541456))) (node (node (lf 12013723795) (lf 878304192388087836) (lf 8117414159328276348964) (lf 12013723795)) (node (lf 64325255864371) (lf 7822203205952626606120) (lf 1098986069003436100) (lf 64325255864371)) (node (lf 65426781003847) (lf 1135039055815114824) (lf 65426781003847) (lf 65426781003847)) (node (lf 13872528070710259515448) (lf 1099000917779185732) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 10478164982626875818004) (lf 1135001675037114412) (lf 6789203553321033809962) (lf 10478164982626875818004)) (node (lf 11585104750433446281242) (lf 837764092583641132) (lf 11585104750433446281242) (lf 11585104750433446281242)) (node (lf 1008927827197329564) (lf 1004392886789505044) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 1958079) (lf 7305649318299359805448) (lf 1958079) (lf 1958079))) (node (node (lf 100617059377319) (lf 1116999922454822970) (lf 1098987168514752560) (lf 100617059377319)) (node (lf 5704818693) (lf 981880382318608430) (lf 5704818693) (lf 5704818693)) (node (lf 7449927719) (lf 860290894061338662) (lf 7449927719) (lf 7449927719)) (node (lf 3244337) (lf 74774039298056) (lf 3244337) (lf 3244337)))) (node (node (node (lf 9740205152082650513412) (lf 3309929) (lf 747687701318516772) (lf 9740205152082650513412)) (node (lf 103365704237220) (lf 9297978754052024352796) (lf 882808888037507132) (lf 103365704237220)) (node (lf 102158438002440724053245970) (lf 1135026961187029044) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16846315699) (lf 860290895269298232) (lf 16846315699) (lf 16846315699))) (node (node (lf 10537312403) (lf 92369915904040) (lf 8117477209723059650596) (lf 10537312403)) (node (lf 64324987297813) (lf 819747495990444072) (lf 8117513259410799607882) (lf 64324987297813)) (node (lf 2040033) (lf 8265123247394833252438) (lf 2040033) (lf 2040033)) (node (lf 16846315739) (lf 111063493050442) (lf 16846315739) (lf 16846315739))) (node (node (lf 270351) (lf 963877534318641198) (lf 9002893906963499352106) (lf 270351)) (node (lf 4094124085) (lf 8264961094718503436332) (lf 4094124085) (lf 4094124085)) (node (lf 12987084341976450695200) (lf 1004413777510744084) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 17249050849) (lf 765686710691774472) (lf 17249050849) (lf 17249050849))) (node (node (lf 22542605918217) (lf 138551552344142) (lf 120953527566384) (lf 22542605918217)) (node (lf 126458200121538) (lf 1008901980485648430) (lf 126458200121538) (lf 126458200121538)) (node (lf 66527500509225) (lf 1099000915765919782) (lf 66527500509225) (lf 66527500509225)) (node (lf 3391803) (lf 7748380189865518874644) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 1138823) (lf 3293511) (lf 8117369114535909539860) (lf 1138823)) (node (lf 92919941079177) (lf 1135039060579942512) (lf 9002947954557074407474) (lf 92919941079177)) (node (lf 7181393995) (lf 9298239972726016966702) (lf 7181393995) (lf 7181393995)) (node (lf 7584194605) (lf 105015306240048) (lf 7584194605) (lf 7584194605))) (node (node (lf 13624500363) (lf 3506553) (lf 828752495148138532) (lf 13624500363)) (node (lf 3288719401) (lf 8265105201110486532124) (lf 9003002003250161090620) (lf 3288719401)) (node (lf 64327135158293) (lf 9150593966940080570422) (lf 64327135158293) (lf 64327135158293)) (node (lf 139104933028069) (lf 891817742196850748) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 1237129) (lf 1135014319756378152) (lf 6789203551122010554406) (lf 1237129)) (node (lf 100617327796375) (lf 1080956277062484008) (lf 9003002015344788996178) (lf 100617327796375)) (node (lf 68725987057755) (lf 860278797419986952) (lf 68725987057755) (lf 68725987057755)) (node (lf 141304224719037) (lf 120959097700444) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 352291) (lf 123158389325876) (lf 909828284765110320) (lf 352291)) (node (lf 138551150198956) (lf 1008900880974069804) (lf 138551150198956) (lf 138551150198956)) (node (lf 1892515) (lf 1004403882979688484) (lf 1892515) (lf 1892515)) (node (lf 3391773) (lf 828737105206640648) (lf 3391773) (lf 3391773)))) (node (node (node (lf 4630814725) (lf 3424597) (lf 9002857866071852417044) (lf 4630814725)) (node (lf 90068884478223274941366282) (lf 774704902646890524) (lf 8117450199120411656248) (lf 90068884478223274941366282)) (node (lf 7315628101) (lf 1135009369000722484) (lf 7315628101) (lf 7315628101)) (node (lf 62129856913457) (lf 120959097602096) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 1712271) (lf 3539327) (lf 9002812838871671652388) (lf 1712271)) (node (lf 102816619585683) (lf 7822194198753371848744) (lf 8117504248913009967172) (lf 102816619585683)) (node (lf 14832804037) (lf 1008922871206674504) (lf 14832804037) (lf 14832804037)) (node (lf 16712130791) (lf 1004413780731969604) (lf 16712130791) (lf 16712130791))) (node (node (lf 14698127515) (lf 963864889196724268) (lf 891803992664358950) (lf 14698127515)) (node (lf 8120639529) (lf 6715398563727063498796) (lf 8120639529) (lf 8120639529)) (node (lf 68725718556701) (lf 1004413776705437704) (lf 68725718556701) (lf 68725718556701)) (node (lf 2105591) (lf 7305577260705321746440) (lf 2105591) (lf 2105591))) (node (node (lf 8412490009117514285188) (lf 1135014320695902262) (lf 891820483057057840) (lf 8412490009117514285188)) (node (lf 1597507) (lf 9150566939844758159404) (lf 1597507) (lf 1597507)) (node (lf 7852564549) (lf 105014367191076) (lf 7852564549) (lf 7852564549)) (node (lf 3309863) (lf 9002893888271801679880) (lf 3309863) (lf 3309863)))) (node (node (node (lf 10134560903) (lf 3473761) (lf 8117504222524730900500) (lf 10134560903)) (node (lf 33538124898341) (lf 85767141883932) (lf 936849884811231288) (lf 33538124898341)) (node (lf 62128917192783) (lf 1008922871206674484) (lf 62128917192783) (lf 62128917192783)) (node (lf 7852679219) (lf 1004413779524010034) (lf 7852679219) (lf 7852679219))) (node (node (lf 14161436819) (lf 963877533110681628) (lf 7305793448880598712356) (lf 14161436819)) (node (lf 29140480991253) (lf 9297942731852075089960) (lf 909835983628353606) (lf 29140480991253)) (node (lf 14430134471) (lf 1008926169741606990) (lf 14430134471) (lf 14430134471)) (node (lf 16712130745) (lf 945864786217418822) (lf 16712130745) (lf 16712130745))) (node (node (lf 10478164998020239958036) (lf 107214061076526) (lf 7305739408983605051434) (lf 10478164998020239958036)) (node (lf 103916399583387) (lf 963864884029063212) (lf 103916399583387) (lf 103916399583387)) (node (lf 1135030266232471708) (lf 105013292957716) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 8658067577) (lf 9002749773083725561864) (lf 8658067577) (lf 8658067577))) (node (node (lf 127005875314855) (lf 117660831105096) (lf 111057922768944) (lf 127005875314855)) (node (lf 116561454579844) (lf 1135002771930906670) (lf 116561454579844) (lf 116561454579844)) (node (lf 16040911015) (lf 1004411579695415334) (lf 16040911015) (lf 16040911015)) (node (lf 3277107) (lf 6567779561946705330196) (lf 3277107) (lf 3277107)))) (node (node (node (lf 1122439) (lf 3285391) (lf 7453232293481722200100) (lf 1122439)) (node (lf 25841409253391) (lf 9150422815860589019164) (lf 891816087292264508) (lf 25841409253391)) (node (lf 120410819158163) (lf 1117024657037197364) (lf 120410819158163) (lf 120410819158163)) (node (lf 68727597867123) (lf 891817741928415288) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 14295408773) (lf 837761900606865448) (lf 936838889426518052) (lf 14295408773)) (node (lf 1499191) (lf 8855256902879259574312) (lf 990902975944425546) (lf 1499191)) (node (lf 67626072694859) (lf 8855446081551400173658) (lf 67626072694859) (lf 67626072694859)) (node (lf 16846119099) (lf 1098989372571549770) (lf 16846119099) (lf 16846119099))) (node (node (lf 10551960966120767406094) (lf 1008913530592428078) (lf 909820590197129258) (lf 10551960966120767406094)) (node (lf 33539064504349) (lf 837764093523214380) (lf 33539064504349) (lf 33539064504349)) (node (lf 17248821469) (lf 990896931314827284) (lf 17248821469) (lf 17248821469)) (node (lf 1157563659344281824) (lf 891787497708060680) (lf 1157563659344281824) (lf 1157563659344281824))) (node (node (lf 57727649128487) (lf 1080980471888609364) (lf 134148204101680) (lf 57727649128487)) (node (lf 44535120453701) (lf 1008901980485697582) (lf 44535120453701) (lf 44535120453701)) (node (lf 108807751456828358694338600) (lf 860290894329774122) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3277117) (lf 801722100888240148) (lf 3277117) (lf 3277117)))))) (node (node (node (node (node (lf 155653) (lf 3473729) (lf 936830091722620948) (lf 155653)) (node (lf 26940786647049) (lf 1080981571400237142) (lf 7231970451485188653106) (lf 26940786647049)) (node (lf 57729259986953) (lf 8265105211006091182126) (lf 57729259986953) (lf 57729259986953)) (node (lf 7315742763) (lf 1004411579963850794) (lf 7315742763) (lf 7315742763))) (node (node (lf 1138699) (lf 3482023) (lf 765702099828031524) (lf 1138699)) (node (lf 96218744414351) (lf 1008892084880998428) (lf 909830486070214716) (lf 96218744414351)) (node (lf 8929206034056162730178) (lf 954863182198407222) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 68727597867093) (lf 945860937456959544) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 1237127) (lf 954855490918711336) (lf 990882084955062308) (lf 1237127)) (node (lf 65424633258023) (lf 8855274917277769089064) (lf 945870277937086544) (lf 65424633258023)) (node (lf 138003542139091) (lf 9150666047623862812768) (lf 138003542139091) (lf 138003542139091)) (node (lf 68727329366109) (lf 114362027933776) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 1237135) (lf 1135002774548742190) (lf 990885383758381098) (lf 1237135)) (node (lf 8389107765) (lf 9297996777246626889772) (lf 8389107765) (lf 8389107765)) (node (lf 876647) (lf 1098983322371915796) (lf 876647) (lf 876647)) (node (lf 3293443) (lf 1098953083654111240) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1335435) (lf 3391821) (lf 7231952420594004721684) (lf 1335435)) (node (lf 92919873962120) (lf 6715371533333206204444) (lf 1098976173398786098) (lf 92919873962120)) (node (lf 128656485138570) (lf 954863182198259764) (lf 128656485138570) (lf 128656485138570)) (node (lf 7584210991) (lf 122608163455024) (lf 7584210991) (lf 7584210991))) (node (node (lf 1417373) (lf 3391869) (lf 990882084149395492) (lf 1417373)) (node (lf 7583703085) (lf 9150593952646429409308) (lf 7674737355146901635140) (lf 7583703085)) (node (lf 12544308438262509879364) (lf 1008908577555464250) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 1135043461982863588) (lf 1004418178241675324) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 1515657) (lf 94562496708652) (lf 828753597881057318) (lf 1515657)) (node (lf 9076653868811560468630) (lf 8265105207707556298792) (lf 134148204101736) (lf 9076653868811560468630)) (node (lf 8389369947) (lf 860285394489851912) (lf 8389369947) (lf 8389369947)) (node (lf 9445872513900345000124) (lf 1099000919389798492) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 1466531) (lf 138546787147828) (lf 101162317971504) (lf 1466531)) (node (lf 1564855) (lf 8043735273822407524396) (lf 1564855) (lf 1564855)) (node (lf 1990819) (lf 891817740586237988) (lf 1990819) (lf 1990819)) (node (lf 3490079) (lf 7453331357280361742344) (lf 3490079) (lf 3490079)))) (node (node (node (lf 1220741) (lf 3490135) (lf 8117450179329202356244) (lf 1220741)) (node (lf 129205167038635) (lf 9297933718055750565916) (lf 7748524324844804292664) (lf 129205167038635)) (node (lf 61028331806791) (lf 131948912115764) (lf 61028331806791) (lf 61028331806791)) (node (lf 111225898279995991998988336) (lf 134153237332016) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 3422724115) (lf 774708756574732316) (lf 828752498369429540) (lf 3422724115)) (node (lf 1089973376620322978) (lf 9150359772062875484200) (lf 945863680867319876) (lf 1089973376620322978)) (node (lf 16443416725) (lf 1080981565829988424) (lf 16443416725) (lf 16443416725)) (node (lf 16577650871) (lf 990899682979577924) (lf 16577650871) (lf 16577650871))) (node (node (lf 14698373275) (lf 1008913530458210348) (lf 828755793683021866) (lf 14698373275)) (node (lf 16711622825) (lf 7895990184446622285868) (lf 16711622825) (lf 16711622825)) (node (lf 139103053766869) (lf 1004423672310235144) (lf 139103053766869) (lf 139103053766869)) (node (lf 2056431) (lf 6125057697579801018376) (lf 2056431) (lf 2056431))) (node (node (lf 30239321546759) (lf 963877535123947578) (lf 107759119401008) (lf 30239321546759)) (node (lf 1614019) (lf 9150666019036560490540) (lf 1614019) (lf 1614019)) (node (lf 15369543845) (lf 1004396186532397094) (lf 15369543845) (lf 15369543845)) (node (lf 3326251) (lf 8117477194329896861704) (lf 3326251) (lf 3326251)))) (node (node (node (lf 11208417415) (lf 3195235) (lf 9002956945263654748180) (lf 11208417415)) (node (lf 59927477755949) (lf 1080949679992504348) (lf 990893080339775544) (lf 59927477755949)) (node (lf 16175079633) (lf 1008923970718318644) (lf 16175079633) (lf 16175079633)) (node (lf 16577896691) (lf 990896933328093234) (lf 16577896691) (lf 16577896691))) (node (node (lf 46732801187861) (lf 1134996726765027356) (lf 882795693897973796) (lf 46732801187861)) (node (lf 64325524332597) (lf 954855485616848936) (lf 9003002008747719229510) (lf 64325524332597)) (node (lf 1761493) (lf 8265123246295321624660) (lf 1761493) (lf 1761493)) (node (lf 2056315) (lf 108864469827654) (lf 2056315) (lf 2056315))) (node (node (lf 12684861589) (lf 95668450951214) (lf 846770195413827626) (lf 12684861589)) (node (lf 138001260044443) (lf 1135001672419278892) (lf 138001260044443) (lf 138001260044443)) (node (lf 778319) (lf 860290892853379092) (lf 778319) (lf 778319)) (node (lf 8658034785) (lf 747672311913824264) (lf 8658034785) (lf 8658034785))) (node (node (lf 8486322024707362447522) (lf 138551552344136) (lf 114356457701424) (lf 8486322024707362447522)) (node (lf 47834058006599) (lf 7822257252446690033710) (lf 47834058006599) (lf 47834058006599)) (node (lf 62129454243881) (lf 990896932522786854) (lf 62129454243881) (lf 62129454243881)) (node (lf 3359031) (lf 7748371182666264117268) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 548875) (lf 3178821) (lf 81371108605972) (lf 548875)) (node (lf 57727112224777) (lf 1080983770423492698) (lf 9002857882564526833714) (lf 57727112224777)) (node (lf 57729796874249) (lf 8855419035764380090414) (lf 57729796874249) (lf 57729796874249)) (node (lf 16846250187) (lf 990896932791222314) (lf 16846250187) (lf 16846250187))) (node (node (lf 1171595) (lf 3277173) (lf 7305676355290286866468) (lf 1171595)) (node (lf 855780147877691534) (lf 1008892084881047580) (lf 936852083566051388) (lf 855780147877691534)) (node (lf 8929206034056095482002) (lf 1008906378532208694) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 112434676557187077582389332) (lf 105015709335608) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 14429642899) (lf 1008898686447255592) (lf 1098968476817391652) (lf 14429642899)) (node (lf 11437512781245968597014) (lf 981877083783888936) (lf 990906274479308880) (lf 11437512781245968597014)) (node (lf 8191345281055680184474) (lf 105013293342740) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 114852675792889672658419804) (lf 1004423677276291154) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 1826959) (lf 107214866432052) (lf 846774590507466800) (lf 1826959)) (node (lf 68723570810909) (lf 981879282807144492) (lf 68723570810909) (lf 68723570810909)) (node (lf 1925349) (lf 860280998322323492) (lf 1925349) (lf 1925349)) (node (lf 3293449) (lf 6936804508817045258248) (lf 3293449) (lf 3293449)))) (node (node (node (lf 7158066364012550996100) (lf 3408207) (lf 8117396136133673811988) (lf 7158066364012550996100)) (node (lf 1400875) (lf 8264898035527627112476) (lf 846777891995222072) (lf 1400875)) (node (lf 7315529803) (lf 1116992771199516724) (lf 7315529803) (lf 7315529803)) (node (lf 16175194343) (lf 122608834625584) (lf 16175194343) (lf 16175194343))) (node (node (lf 5301985295) (lf 3539325) (lf 6789203550022498926628) (lf 5301985295)) (node (lf 32439284441139) (lf 9298275991627431346204) (lf 891820485607211076) (lf 32439284441139)) (node (lf 14295916741) (lf 9150593969139103825978) (lf 14295916741) (lf 14295916741)) (node (lf 1135043461982748884) (lf 105015977803836) (lf 1135043461982748884) (lf 1135043461982748884))) (node (node (lf 1946378251) (lf 837764099630121004) (lf 7453331373773036159014) (lf 1946378251)) (node (lf 66524279136309) (lf 8855446054063609479208) (lf 66524279136309) (lf 66524279136309)) (node (lf 68725987057749) (lf 860290892048072712) (lf 68725987057749) (lf 68725987057749)) (node (lf 1056891) (lf 134155384815720) (lf 1056891) (lf 1056891))) (node (node (lf 88255274414894044227608610) (lf 107214598160438) (lf 909830483788398640) (lf 88255274414894044227608610)) (node (lf 3825606689) (lf 9298113870836938735660) (lf 3825606689) (lf 3825606689)) (node (lf 7315726437) (lf 936853736860024868) (lf 7315726437) (lf 7315726437)) (node (lf 3227941) (lf 846751503984590856) (lf 3227941) (lf 3227941)))) (node (node (node (lf 13221666949) (lf 3473755) (lf 8117459186528457113620) (lf 13221666949)) (node (lf 8633859947400709554314) (lf 8264925057125391384604) (lf 9002902921859335503928) (lf 8633859947400709554314)) (node (lf 100949364644900102929432590) (lf 119852807864372) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 17181843694) (lf 860290894866645042) (lf 17181843694) (lf 17181843694))) (node (node (lf 10403094675) (lf 89620667072540) (lf 7305757420083579682852) (lf 10403094675)) (node (lf 33538930286643) (lf 6862972514117985091624) (lf 9003002007648207601732) (lf 33538930286643)) (node (lf 134704470204565) (lf 1117015860944044104) (lf 134704470204565) (lf 134704470204565)) (node (lf 66528306077753) (lf 107764958199876) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 33537319477269) (lf 1080971124496269356) (lf 990885382684278826) (lf 33537319477269)) (node (lf 67624059232307) (lf 9150368781461153497132) (lf 67624059232307) (lf 67624059232307)) (node (lf 139103322218653) (lf 1098983321566609416) (lf 139103322218653) (lf 139103322218653)) (node (lf 2023647) (lf 6789140484234552836104) (lf 2023647) (lf 2023647))) (node (node (lf 88859811120685952419553314) (lf 1008913531397734458) (lf 990900775847247920) (lf 88859811120685952419553314)) (node (lf 1613893) (lf 837765192095268910) (lf 1613893) (lf 1613893)) (node (lf 7986815079) (lf 1004400584578973734) (lf 7986815079) (lf 7986815079)) (node (lf 3506479) (lf 8117513223126915891208) (lf 3506479) (lf 3506479)))) (node (node (node (lf 1122313) (lf 3342691) (lf 81371109064724) (lf 1122313)) (node (lf 11611234469) (lf 819740898920677404) (lf 7453367414664683094076) (lf 11611234469)) (node (lf 63227757764691) (lf 1008926169741606964) (lf 63227757764691) (lf 63227757764691)) (node (lf 16577880275) (lf 122607492759602) (lf 16577880275) (lf 16577880275))) (node (node (lf 10182981059645083369476) (lf 878296496611885096) (lf 891802893152731172) (lf 10182981059645083369476)) (node (lf 33538661720085) (lf 1080956277062271016) (lf 7748569370736682729546) (lf 33538661720085)) (node (lf 16711950549) (lf 9298167936022699835476) (lf 16711950549) (lf 16711950549)) (node (lf 16980599019) (lf 1004417079669555274) (lf 16980599019) (lf 16980599019))) (node (node (lf 990895282651873428) (lf 954858789453594670) (lf 7674728333653995716650) (lf 990895282651873428)) (node (lf 9224227824150619963546) (lf 7822239236948668891180) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1843297) (lf 891817739512496148) (lf 1843297) (lf 1843297)) (node (lf 1056865) (lf 7231889363602151653384) (lf 1056865) (lf 1056865))) (node (node (lf 1384489) (lf 123158389325902) (lf 115455969345584) (lf 1384489)) (node (lf 98531217821735768226848834) (lf 9150422825756193669166) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 66528037642313) (lf 105014501408806) (lf 66528037642313) (lf 66528037642313)) (node (lf 3522871) (lf 9002749779680795328532) (lf 3522871) (lf 3522871))))) (node (node (node (node (lf 1204357) (lf 3293509) (lf 7305712375291212873748) (lf 1204357)) (node (lf 57728185999369) (lf 1117015865977405536) (lf 8117477217419641045042) (lf 57728185999369)) (node (lf 6107553867) (lf 9150593962542034059310) (lf 6107553867) (lf 6107553867)) (node (lf 7584194667) (lf 122606955888682) (lf 7584194667) (lf 7584194667))) (node (node (lf 11476787339) (lf 3408249) (lf 765702103854563364) (lf 11476787339)) (node (lf 26941189365801) (lf 8265096193911231774748) (lf 9002956967253887303740) (lf 26941189365801)) (node (lf 51132995624981) (lf 8265105215404137693238) (lf 51132995624981) (lf 51132995624981)) (node (lf 139104933028083) (lf 1099000916973879352) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 12416376981) (lf 1116985077504344104) (lf 846767993437683750) (lf 12416376981)) (node (lf 135802102669491) (lf 1134999473396187176) (lf 1098992666073202768) (lf 135802102669491)) (node (lf 1810525) (lf 1004384089891045384) (lf 1810525) (lf 1810525)) (node (lf 139105067245789) (lf 122609640243282) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 794657) (lf 117660831105076) (lf 846777889042399280) (lf 794657)) (node (lf 139100906021021) (lf 1135001672419442732) (lf 139100906021021) (lf 139100906021021)) (node (lf 1925351) (lf 860285396368900132) (lf 1925351) (lf 1925351)) (node (lf 3293461) (lf 7674674271766769500168) (lf 3293461) (lf 3293461)))) (node (node (node (lf 4630585349) (lf 3539279) (lf 8117414150532183326740) (lf 4630585349)) (node (lf 32438747488267) (lf 774704901304713244) (lf 7453367412465659838520) (lf 32438747488267)) (node (lf 6241787973) (lf 1008908577555300404) (lf 6241787973) (lf 6241787973)) (node (lf 1080995317913796782) (lf 122609505796144) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 11745222795) (lf 3441023) (lf 7674647265562168016932) (lf 11745222795)) (node (lf 92484965266054652776169490) (lf 6862963506918730334248) (lf 8117477227315245695044) (lf 92484965266054652776169490)) (node (lf 121510330785941) (lf 123151745400904) (lf 121510330785941) (lf 121510330785941)) (node (lf 8121147479) (lf 891820491177246788) (lf 8121147479) (lf 8121147479))) (node (node (lf 10537361555) (lf 107213927022636) (lf 7748515307749944885286) (lf 10537361555)) (node (lf 3825639465) (lf 9298239969427482083368) (lf 3825639465) (lf 3825639465)) (node (lf 68725987057693) (lf 891817738707189768) (lf 68725987057693) (lf 68725987057693)) (node (lf 974959) (lf 6567707497755597504520) (lf 974959) (lf 974959))) (node (node (lf 125905692598437) (lf 1008913531129298998) (lf 103361072824368) (lf 125905692598437)) (node (lf 1441222253529727008) (lf 9298122878036193493036) (lf 1441222253529727008) (lf 1441222253529727008)) (node (lf 7852630117) (lf 990896932388569124) (lf 7852630117) (lf 7852630117)) (node (lf 3162407) (lf 8117450172732132589576) (lf 3162407) (lf 3162407)))) (node (node (node (lf 4764803079) (lf 3375457) (lf 909808495569223700) (lf 4764803079)) (node (lf 26941055131685) (lf 819740897712701468) (lf 7748569360841078079544) (lf 26941055131685)) (node (lf 7583965263) (lf 138546787237940) (lf 7583965263) (lf 7583965263)) (node (lf 17181843664) (lf 891817741525762098) (lf 17181843664) (lf 17181843664))) (node (node (lf 14161207443) (lf 107212853280796) (lf 846766896878944292) (lf 14161207443)) (node (lf 33538661834789) (lf 8264925063722461151272) (lf 7748542346939895201862) (lf 33538661834789)) (node (lf 12618104422856248672326) (lf 1135043453861691464) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 13872496543863466164280) (lf 909835989198389318) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 85837127663781805736280084) (lf 1135014320024813612) (lf 6936777505910978658346) (lf 85837127663781805736280084)) (node (lf 11585104750433446215706) (lf 94562832252972) (lf 11585104750433446215706) (lf 11585104750433446215706)) (node (lf 9298167940976811344028) (lf 860278798225293332) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 1827007) (lf 7674584199774221926408) (lf 1827007) (lf 1827007))) (node (node (lf 96218610196615) (lf 1135014320964337722) (lf 936859778536783920) (lf 96218610196615)) (node (lf 97926681115941660810297348) (lf 1008901980485484590) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7986798631) (lf 1004406082137194534) (lf 7986798631) (lf 7986798631)) (node (lf 3326257) (lf 1098953083654569992) (lf 3326257) (lf 3326257)))) (node (node (node (lf 9740205152082650513412) (lf 3342697) (lf 6789149506826970382372) (lf 9740205152082650513412)) (node (lf 1433647) (lf 837755297430192156) (lf 882808888305942588) (lf 1433647)) (node (lf 102158438020455122562727954) (lf 1080987063388209204) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16309182643) (lf 1004406083345154104) (lf 16309182643) (lf 16309182643))) (node (node (lf 14295408787) (lf 107213658423336) (lf 909817291662245924) (lf 14295408787)) (node (lf 93091568025198314593337380) (lf 7822239234749645635624) (lf 945866979402203210) (lf 93091568025198314593337380)) (node (lf 136354475983060) (lf 8855446079352376918102) (lf 136354475983060) (lf 136354475983060)) (node (lf 16846315707) (lf 122609103339594) (lf 16846315707) (lf 16846315707))) (node (node (lf 221207) (lf 981880387217866798) (lf 7674737340853250474026) (lf 221207)) (node (lf 4094124077) (lf 8855256905078282829868) (lf 4094124077) (lf 4094124077)) (node (lf 106390194929471084095471648) (lf 1004417076045676564) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 17249018097) (lf 828737101985349640) (lf 17249018097) (lf 17249018097))) (node (node (lf 57727112241189) (lf 963886881576763476) (lf 1098999263142838320) (lf 57727112241189)) (node (lf 117661100425350) (lf 1080959575597318190) (lf 117661100425350) (lf 117661100425350)) (node (lf 108807751488355205487820872) (lf 105014769352746) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 3440955) (lf 747678909252026388) (lf 3440955) (lf 3440955))))) (node (node (node (node (lf 1204359) (lf 3342663) (lf 801722104512135188) (lf 1204359)) (node (lf 101716168335497) (lf 1135043458626453624) (lf 990889781536456754) (lf 101716168335497)) (node (lf 58829979639883) (lf 9298276001523035996206) (lf 58829979639883) (lf 58829979639883)) (node (lf 8389500973) (lf 105015708942384) (lf 8389500973) (lf 8389500973))) (node (node (lf 1286283) (lf 3539321) (lf 846766893926055972) (lf 1286283)) (node (lf 62125695688745) (lf 9298122869240100470812) (lf 103361341620284) (lf 62125695688745)) (node (lf 64327672045637) (lf 9298167919530025418806) (lf 64327672045637) (lf 64327672045637)) (node (lf 139104933028053) (lf 1004411581171810364) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 1515671) (lf 783720904101576748) (lf 6936777503711955402790) (lf 1515671)) (node (lf 7010591510958326464662) (lf 8265096200508301541416) (lf 1098993765584797778) (lf 7010591510958326464662)) (node (lf 53332555816989) (lf 1004393985495842824) (lf 53332555816989) (lf 53332555816989)) (node (lf 141304224522429) (lf 122610311299164) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 417827) (lf 131954482479156) (lf 936849882931986480) (lf 417827)) (node (lf 138551150198940) (lf 1080958476085739564) (lf 138551150198940) (lf 138551150198940)) (node (lf 1990891) (lf 860290893927120932) (lf 1990891) (lf 1990891)) (node (lf 3440925) (lf 828737105475076104) (lf 3440925) (lf 3440925)))) (node (node (node (lf 1122437) (lf 3359063) (lf 7305793440084505690132) (lf 1122437)) (node (lf 90068884532266470469812234) (lf 7822194192156302082076) (lf 882806689014251576) (lf 90068884532266470469812234)) (node (lf 1495245659191197764) (lf 116553870278708) (lf 1495245659191197764) (lf 1495245659191197764)) (node (lf 62129722695761) (lf 122610311200816) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 14026924169) (lf 13086654499) (lf 6936804524210208047140) (lf 14026924169)) (node (lf 133603213631667) (lf 7895981175048344272936) (lf 936856481612562500) (lf 133603213631667)) (node (lf 16443482325) (lf 1080980466318344264) (lf 16443482325) (lf 16443482325)) (node (lf 16712130743) (lf 936856487451033668) (lf 16712130743) (lf 16712130743))) (node (node (lf 12550627475) (lf 963877534184423468) (lf 8117504232420335550502) (lf 12550627475)) (node (lf 11511308765289750364200) (lf 6862972516317008347180) (lf 11511308765289750364200) (lf 11511308765289750364200)) (node (lf 8389369885) (lf 1004417075240370184) (lf 8389369885) (lf 8389369885)) (node (lf 2105583) (lf 7453151213295266594824) (lf 2105583) (lf 2105583))) (node (node (lf 1026913085091496068) (lf 107214866546746) (lf 909834881834975280) (lf 1026913085091496068)) (node (lf 565315) (lf 9298140892434703007788) (lf 565315) (lf 565315)) (node (lf 7852564517) (lf 122606553235492) (lf 7852564517) (lf 7852564517)) (node (lf 3424553) (lf 7453376393276635529224) (lf 3424553) (lf 3424553)))) (node (node (node (lf 11208302727) (lf 3490145) (lf 936830093333495828) (lf 11208302727)) (node (lf 59926403964965) (lf 954848888547082268) (lf 9002947957855609290808) (lf 59926403964965)) (node (lf 6510223433) (lf 1080980466318344244) (lf 6510223433) (lf 6510223433)) (node (lf 7986896979) (lf 936853737799548978) (lf 7986896979) (lf 7986896979))) (node (node (lf 7748434236364146507923) (lf 981891931620196380) (lf 7453367401470543560740) (lf 7748434236364146507923)) (node (lf 64324987412517) (lf 819747494782468136) (lf 936857581124190278) (lf 64324987412517)) (node (lf 14430134423) (lf 1080987063388209230) (lf 14430134423) (lf 14430134423)) (node (lf 17249018101) (lf 1004418178912763974) (lf 17249018101) (lf 17249018101))) (node (node (lf 10537361557) (lf 819750800632234030) (lf 9002839863767970807850) (lf 10537361557)) (node (lf 138001394393243) (lf 981879282806980652) (lf 138001394393243) (lf 138001394393243)) (node (lf 1826911) (lf 860285395295158292) (lf 1826911) (lf 1826911)) (node (lf 8658067569) (lf 747672308155727880) (lf 8658067569) (lf 8658067569))) (node (node (lf 127004935774343) (lf 119859854393416) (lf 1098989367538040880) (lf 127004935774343)) (node (lf 125357547602052) (lf 7822239238048180518958) (lf 125357547602052) (lf 125357547602052)) (node (lf 16577781959) (lf 909832139229970470) (lf 16577781959) (lf 16577781959)) (node (lf 3309875) (lf 6936714443421567451156) (lf 3309875) (lf 3309875)))) (node (node (node (lf 11342520455) (lf 3375473) (lf 7674593222366639472676) (lf 11342520455)) (node (lf 61026049810471) (lf 9297996768450533867548) (lf 891816087560699964) (lf 61026049810471)) (node (lf 133604958691475) (lf 1135039055815114804) (lf 133604958691475) (lf 133604958691475)) (node (lf 66528306159701) (lf 1004411580903374904) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 954848892909928580) (lf 878304193193394216) (lf 936838889694953508) (lf 954848892909928580)) (node (lf 31339772796967) (lf 9150404808059149271080) (lf 9003002010946742485066) (lf 31339772796967)) (node (lf 104575551798932480008470554) (lf 9150593986731289870426) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 2072701) (lf 1099000918181838922) (lf 2072701) (lf 2072701))) (node (node (lf 1269911) (lf 1080959579020197934) (lf 8117504234619358806058) (lf 1269911)) (node (lf 68723570860085) (lf 7822257251347178405932) (lf 68723570860085) (lf 68723570860085)) (node (lf 17248821457) (lf 1004423673115541524) (lf 17248821457) (lf 17248821457)) (node (lf 3162371) (lf 936823494652854280) (lf 3162371) (lf 3162371))) (node (node (lf 31338833174537) (lf 1117009268907638868) (lf 6936804531906789441586) (lf 31338833174537)) (node (lf 57729259987013) (lf 1080959575597367342) (lf 57729259987013) (lf 57729259987013)) (node (lf 108807751488355205487591464) (lf 1004406082405629994) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (node (lf 3350935) (lf 828743699055116308) (lf 3350935) (lf 3350935)))))) (node (node (node (node (node (lf 90119) (lf 3506497) (lf 945837291111579668) (lf 90119)) (node (lf 57727649128485) (lf 1117010368419266646) (lf 7674692309255023198258) (lf 57727649128485)) (node (lf 57729796874309) (lf 8855401021365870575662) (lf 57729796874309) (lf 57729796874309)) (node (lf 7181262891) (lf 909832139498405930) (lf 7181262891) (lf 7181262891))) (node (node (lf 2885804043) (lf 3506545) (lf 6789167521225479897124) (lf 2885804043)) (node (lf 131403384971431) (lf 1080949679992668188) (lf 9002920938456868274236) (lf 131403384971431)) (node (lf 8043744303020015894674) (lf 1008906378532159542) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 68727597867061) (lf 1004418177973239864) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 1499287) (lf 954870334661230632) (lf 990882085223497764) (lf 1499287)) (node (lf 11437233557518980268054) (lf 9150422822457658785832) (lf 945870278205522000) (lf 11437233557518980268054)) (node (lf 121510733439131) (lf 9298240000213807661152) (lf 121510733439131) (lf 121510733439131)) (node (lf 68727329366077) (lf 122609506025552) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 1564823) (lf 1135014320159031342) (lf 93465736970282) (lf 1564823)) (node (lf 4094009373) (lf 94563235069996) (lf 4094009373) (lf 4094009373)) (node (lf 942183) (lf 1099000914557960212) (lf 942183) (lf 942183)) (node (lf 3326211) (lf 801715507442368520) (lf 3326211) (lf 3326211)))) (node (node (node (lf 1597579) (lf 3457357) (lf 7305739396888977145876) (lf 1597579)) (node (lf 828755251310133384) (lf 756690504137375772) (lf 7231970454783723536440) (lf 828755251310133384)) (node (lf 1053962173196812426) (lf 981884780365135924) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 7449927759) (lf 107764957872176) (lf 7449927759) (lf 7449927759))) (node (node (lf 94568470102148) (lf 3416479) (lf 90166933192740) (lf 94568470102148)) (node (lf 7583703081) (lf 9298167905236374257692) (lf 7748524331441874059332) (lf 7583703081)) (node (lf 12544200348022960848916) (lf 8265096210403906191418) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 1135043461982863572) (lf 990896933999181884) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 101165137297544) (lf 107213926858796) (lf 828753598149492774) (lf 101165137297544)) (node (lf 1515577) (lf 8855401018067335692328) (lf 1515577) (lf 1515577)) (node (lf 6241869853) (lf 1004400582565707784) (lf 6241869853) (lf 6241869853)) (node (lf 1153060609606779068) (lf 12818677864) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 1351717) (lf 138551552344116) (lf 1098979471933243440) (lf 1351717)) (node (lf 1564847) (lf 8265096202707324796972) (lf 1564847) (lf 1564847)) (node (lf 1597603) (lf 1004411579561197604) (lf 1597603) (lf 1597603)) (node (lf 3522847) (lf 7674692286165279014920) (lf 3522847) (lf 3522847)))) (node (node (node (lf 1351813) (lf 3539287) (lf 882786897804951572) (lf 1351813)) (node (lf 102816082649227) (lf 783712100559470620) (lf 8117459206319666413624) (lf 102816082649227)) (node (lf 100949364644900102929465414) (lf 136347495497780) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 111225898279995991730552880) (lf 134155384815664) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 5570207763) (lf 878296495806578716) (lf 828752498637864996) (lf 5570207763)) (node (lf 1089971177395601554) (lf 9297933724652820332584) (lf 9002956971651933814852) (lf 1089971177395601554)) (node (lf 134705007206597) (lf 1008926169741606984) (lf 134705007206597) (lf 134705007206597)) (node (lf 9150697582724241866934) (lf 1004423676336767044) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 8043618171440365453450) (lf 1080958476085461027) (lf 846770192460939306) (lf 8043618171440365453450)) (node (lf 136351858475176) (lf 8043564137036567134252) (lf 136351858475176) (lf 136351858475176)) (node (lf 121510733455517) (lf 105012488110088) (lf 121510733455517) (lf 121510733455517)) (node (lf 2056415) (lf 6272631650169745866760) (lf 2056415) (lf 2056415))) (node (node (lf 56628540153895) (lf 981886984287633466) (lf 107759387836464) (lf 56628540153895)) (node (lf 1630403) (lf 9298239971626505338924) (lf 1630403) (lf 1630403)) (node (lf 134155788124324) (lf 105014500917286) (lf 134155788124324) (lf 134155788124324)) (node (lf 3391789) (lf 909801898499457032) (lf 3391789) (lf 3391789)))) (node (node (node (lf 13355901063) (lf 3228003) (lf 990873288862040084) (lf 13355901063)) (node (lf 59927477723173) (lf 1116978477548339228) (lf 101162318364728) (lf 59927477723173)) (node (lf 16107962577) (lf 1080981565829988404) (lf 16107962577) (lf 16107962577)) (node (lf 16846332147) (lf 1004423675128807474) (lf 16846332147) (lf 16846332147))) (node (node (lf 10182836931262867980292) (lf 1135014318951071772) (lf 882795694166409252) (lf 10182836931262867980292)) (node (lf 31339638464533) (lf 963862685005807656) (lf 108858899759174) (lf 31339638464533)) (node (lf 16711950551) (lf 9150566961834990714964) (lf 16711950551) (lf 16711950551)) (node (lf 8389615707) (lf 122608834936902) (lf 8389615707) (lf 8389615707))) (node (node (lf 14832345237) (lf 107214061240366) (lf 846770195682263082) (lf 14832345237)) (node (lf 7010609527555859234970) (lf 6863008545114027376684) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1843423) (lf 1004406080929234964) (lf 1843423) (lf 1843423)) (node (lf 1056889) (lf 747672312182259720) (lf 1056889) (lf 1056889))) (node (node (lf 8486285992611741450374) (lf 116561319460942) (lf 1098992666072973360) (lf 8486285992611741450374)) (node (lf 56630151028807) (lf 8043618181331607306286) (lf 56630151028807) (lf 56630151028807)) (node (lf 66527500755017) (lf 1004423674323501094) (lf 66527500755017) (lf 66527500755017)) (node (lf 3408183) (lf 8117306064141126238228) (lf 3408183) (lf 3408183))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3195205) (lf 1098959680723877908) (lf 77978150488493595035746308)) (node (lf 31339370061833) (lf 1117012567442522202) (lf 7674728338052042227762) (lf 31339370061833)) (node (lf 12101532530700077023300) (lf 9150566940944269787182) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 16846250155) (lf 1004423674591936554) (lf 16846250155) (lf 16846250155))) (node (node (lf 1269899) (lf 3309941) (lf 7674611236765148987428) (lf 1269899)) (node (lf 1071961176664260774) (lf 1080949679992717340) (lf 936852083834486844) (lf 1071961176664260774)) (node (lf 1744981) (lf 1116992771199713334) (lf 1744981) (lf 1744981)) (node (lf 112434676557187077582389300) (lf 105015709368376) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 12282159239) (lf 1008913530189774888) (lf 6936741474914936373286) (lf 12282159239)) (node (lf 11437512780695877238806) (lf 1008898681950765096) (lf 9003002014245277368400) (lf 11437512780695877238806)) (node (lf 9224371956933029675162) (lf 107764958093380) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 114852675792889672658288700) (lf 115461539561554) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 999903581216882830) (lf 13086818356) (lf 97863514603568) (lf 999903581216882830)) (node (lf 95509714816837451367415836) (lf 1008900880974020652) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 1990885) (lf 1004396186398179364) (lf 1990885) (lf 1990885)) (node (lf 3326217) (lf 7231952413996934955016) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1089541) (lf 3440975) (lf 828743702276407316) (lf 1089541)) (node (lf 32438747504683) (lf 8855193845887406506012) (lf 846777892263657528) (lf 32438747504683)) (node (lf 6241738821) (lf 1135007169977434164) (lf 6241738821) (lf 6241738821)) (node (lf 16175194287) (lf 111063492804656) (lf 16175194287) (lf 16175194287))) (node (node (lf 1171595) (lf 3359103) (lf 6936777502612443775012) (lf 1171595)) (node (lf 32439284424723) (lf 6420241649148895789096) (lf 9002902928456405270596) (lf 32439284424723)) (node (lf 16443416787) (lf 9298167921729048674362) (lf 16443416787) (lf 16443416787)) (node (lf 2023543) (lf 122608163848252) (lf 2023543) (lf 2023543))) (node (node (lf 3959660571) (lf 878304193461829676) (lf 846767996390572070) (lf 3959660571)) (node (lf 3825655849) (lf 9150593959243499175976) (lf 3825655849) (lf 3825655849)) (node (lf 53332555767837) (lf 1004406080123928584) (lf 53332555767837) (lf 53332555767837)) (node (lf 1056887) (lf 134153237332076) (lf 1056887) (lf 1056887))) (node (node (lf 88255274378863047984037892) (lf 954870335600754742) (lf 936852081955274800) (lf 88255274378863047984037892)) (node (lf 8657510449) (lf 8265105209906579554348) (lf 8657510449) (lf 8657510449)) (node (lf 7852597349) (lf 1004417077119418404) (lf 7852597349) (lf 7852597349)) (node (lf 3260709) (lf 7305793433487435923464) (lf 3260709) (lf 3260709)))) (node (node (node (lf 13221798021) (lf 3490139) (lf 891794097059708948) (lf 13221798021)) (node (lf 8633913990596238000266) (lf 8855220867485170778140) (lf 7674755362948341383224) (lf 8633913990596238000266)) (node (lf 1712209) (lf 123151745400884) (lf 1712209) (lf 1712209)) (node (lf 16175186128) (lf 1004406082942500914) (lf 16175186128) (lf 16175186128))) (node (node (lf 12013707411) (lf 107212853116956) (lf 7453331372673524531236) (lf 12013707411)) (node (lf 31339638579237) (lf 783718698971414568) (lf 107759388131396) (lf 31339638579237)) (node (lf 9003002017000365523092) (lf 1135030259721961544) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 13872528070710259515496) (lf 122608700719172) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 51131384569877) (lf 1116987276527599660) (lf 93465468076074) (lf 51131384569877)) (node (lf 67623924949035) (lf 9297942734051098345516) (lf 67623924949035) (lf 67623924949035)) (node (lf 139103053717661) (lf 1099000913752653832) (lf 139103053717661) (lf 139103053717661)) (node (lf 2023615) (lf 6936714436824497684488) (lf 2023615) (lf 2023615))) (node (node (lf 88859811084653856798556166) (lf 1080966176089964602) (lf 108858631045168) (lf 88859811084653856798556166)) (node (lf 5704851525) (lf 95662343880750) (lf 5704851525) (lf 5704851525)) (node (lf 7047274567) (lf 860288695038050342) (lf 7047274567) (lf 7047274567)) (node (lf 3522863) (lf 990866691792273416) (lf 3522863) (lf 3522863)))) (node (node (node (lf 1188972292462395396) (lf 3178857) (lf 1098959680724336660) (lf 1188972292462395396)) (node (lf 12684992683) (lf 8264961085922410414108) (lf 7674728343549600366652) (lf 12684992683)) (node (lf 63228026200147) (lf 1080983764853276724) (lf 63228026200147) (lf 63228026200147)) (node (lf 16577880243) (lf 1098983324385181746) (lf 16577880243) (lf 16577880243))) (node (node (lf 83418980840616371454885892) (lf 783718705078321192) (lf 891802893421166628) (lf 83418980840616371454885892)) (node (lf 64325524299813) (lf 1116985074618105896) (lf 8117504252211544850506) (lf 64325524299813)) (node (lf 1843413) (lf 9150666041026793046100) (lf 1843413) (lf 1843413)) (node (lf 16980599003) (lf 1004418179181199434) (lf 16980599003) (lf 16980599003))) (node (node (lf 270363) (lf 954870335063883822) (lf 882798992432857130) (lf 270363)) (node (lf 9224227823600260169882) (lf 7896026213243641315372) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 12987084341976450695248) (lf 1004411578487455764) (lf 12987084341976450695248) (lf 12987084341976450695248)) (node (lf 17249050873) (lf 7305676339897124077576) (lf 17249050873) (lf 17249050873))) (node (node (lf 26940786663461) (lf 131954482479182) (lf 1098993765584617520) (lf 26940786663461)) (node (lf 98531217785703672605851654) (lf 95662746697774) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 66528037642281) (lf 122606687453222) (lf 66528037642281) (lf 66528037642281)) (node (lf 3277113) (lf 7231871355800711905300) (lf 3277113) (lf 3277113))))) (node (node (node (node (lf 1335429) (lf 3342661) (lf 7453286327881157722132) (lf 1335429)) (node (lf 89464347826477860678582280) (lf 1135030264486920288) (lf 909824988512075826) (lf 89464347826477860678582280)) (node (lf 7181295691) (lf 9298167915131978907694) (lf 7181295691) (lf 7181295691)) (node (lf 8389501035) (lf 1098983323848310826) (lf 8389501035) (lf 8389501035))) (node (node (lf 11476885643) (lf 3424633) (lf 9002776810074652622884) (lf 11476885643)) (node (lf 3288719405) (lf 9298113862040845713436) (lf 990895279094595644) (lf 3288719405)) (node (lf 64327135158341) (lf 9150548930943806783542) (lf 64327135158341) (lf 64327135158341)) (node (lf 136905641320661) (lf 882810542942093372) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 1237141) (lf 1116999921246863400) (lf 936839987327270950) (lf 1237141)) (node (lf 101717107859607) (lf 954855485617061928) (lf 990907373722501202) (lf 101717107859607)) (node (lf 53332555817045) (lf 860277697908342792) (lf 53332555817045) (lf 53332555817045)) (node (lf 139105067245757) (lf 1098993770618060882) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 303139) (lf 119852807651363) (lf 882806686598234160) (lf 303139)) (node (lf 139100905906333) (lf 954857684640317484) (lf 139100905906333) (lf 139100905906333)) (node (lf 1990887) (lf 1004400584444756004) (lf 1990887) (lf 1990887)) (node (lf 3326229) (lf 7748461248061741924360) (lf 3326229) (lf 3326229)))) (node (node (node (lf 2483200005) (lf 3162451) (lf 846758100785922068) (lf 2483200005)) (node (lf 58827831894059) (lf 6715389547731715719196) (lf 7674728341350577111096) (lf 58827831894059)) (node (lf 7315529797) (lf 1080966172666970164) (lf 7315529797) (lf 7315529797)) (node (lf 1974385) (lf 115461539381296) (lf 1974385) (lf 1974385))) (node (node (lf 11745222791) (lf 3473791) (lf 801730900605157412) (lf 11745222791)) (node (lf 92487031301390908245950482) (lf 774711499716657192) (lf 909834883848290372) (lf 92487031301390908245950482)) (node (lf 117112149942421) (lf 131948912164936) (lf 117112149942421) (lf 117112149942421)) (node (lf 8121147447) (lf 1004411581708681284) (lf 8121147447) (lf 8121147447))) (node (node (lf 10537361547) (lf 94568939372588) (lf 882796793409601574) (lf 10537361547)) (node (lf 8120639541) (lf 9298275998224501112872) (lf 8120639541) (lf 8120639541)) (node (lf 8389369941) (lf 1004411577682149384) (lf 8389369941) (lf 8389369941)) (node (lf 14093889000144529899614) (lf 6789068426640514777096) (lf 14093889000144529899614) (lf 14093889000144529899614))) (node (node (lf 125905424130181) (lf 1116999922186387510) (lf 103361341259824) (lf 125905424130181)) (node (lf 1441222253529661472) (lf 8265123224305089069100) (lf 1441222253529661472) (lf 1441222253529661472)) (node (lf 7315693637) (lf 1004423674189283364) (lf 7315693637) (lf 7315693637)) (node (lf 3211559) (lf 882780300735184904) (lf 3211559) (lf 3211559)))) (node (node (node (lf 4765048839) (lf 3408225) (lf 909808495837659156) (lf 4765048839)) (node (lf 33538393350187) (lf 837755296490618908) (lf 8117504242315940200504) (lf 33538393350187)) (node (lf 53331750412361) (lf 963886874261880884) (lf 53331750412361) (lf 53331750412361)) (node (lf 1990771) (lf 1004411580500721714) (lf 1990771) (lf 1990771))) (node (node (lf 12013756563) (lf 107212853329948) (lf 846766897147379748) (lf 12013756563)) (node (lf 33538661834773) (lf 8855220874082240544808) (lf 8117477228414757322822) (lf 33538661834773)) (node (lf 12618104422856248672278) (lf 1008922871206674510) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 13872528070710259417144) (lf 1004413780866187334) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 10478164998020239958042) (lf 95668450787374) (lf 801734199408476202) (lf 10478164998020239958042)) (node (lf 103916399648939) (lf 94563234906156) (lf 103916399648939) (lf 103916399648939)) (node (lf 1135030266232520860) (lf 1004393986301149204) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 9445859000902036996286) (lf 738665112659066888) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 127005338443943) (lf 13086867528) (lf 945866977925742640) (lf 127005338443943)) (node (lf 125908377182341) (lf 1080959575597154350) (lf 125908377182341) (lf 125908377182341)) (node (lf 6912794663) (lf 882810541465698342) (lf 6912794663) (lf 6912794663)) (node (lf 3162419) (lf 1098953083654602760) (lf 3162419) (lf 3162419)))) (node (node (node (lf 1188989886728839174) (lf 3244397) (lf 6936723459416915230756) (lf 1188989886728839174)) (node (lf 26941189349415) (lf 8264979100320919928860) (lf 9002893916859104002108) (lf 26941189349415)) (node (lf 120410953392339) (lf 1117015860944044084) (lf 120410953392339) (lf 120410953392339)) (node (lf 9224480056519836713138) (lf 882810542673657912) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 10537312389) (lf 819747502097350696) (lf 909817291930681380) (lf 10537312389)) (node (lf 93091568025198314593337364) (lf 7896026211044618059816) (lf 9002956974950468698186) (lf 93091568025198314593337364)) (node (lf 1794139) (lf 9150593984532266614870) (lf 1794139) (lf 1794139)) (node (lf 16846250203) (lf 111063493083210) (lf 16846250203) (lf 16846250203))) (node (node (lf 221199) (lf 981891932828155950) (lf 891806191687614506) (lf 221199)) (node (lf 4094124061) (lf 9150404810258172526636) (lf 4094124061) (lf 4094124061)) (node (lf 12987084341976450596896) (lf 945860935041040404) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 17249018081) (lf 846751500763267080) (lf 17249018081) (lf 17249018081))) (node (node (lf 31339370061863) (lf 981901280086278228) (lf 7248609328) (lf 31339370061863)) (node (lf 126457193447558) (lf 1116988373153153070) (lf 126457193447558) (lf 126457193447558)) (node (lf 108807751488355205487820840) (lf 860285396771553322) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3506491) (lf 9002758786880050085908) (lf 3506491) (lf 3506491))))) (node (node (node (node (lf 1335431) (lf 3375433) (lf 801722104780570644) (lf 1335431)) (node (lf 101716168319113) (lf 6346436651858344083484) (lf 990889781804892210) (lf 101716168319113)) (node (lf 58829174300683) (lf 837769590141796404) (lf 58829174300683) (lf 58829174300683)) (node (lf 110016824881924623630630956) (lf 122607894986800) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 1417355) (lf 3187075) (lf 882795691481890852) (lf 1417355)) (node (lf 7583703087) (lf 8265123215508996046876) (lf 1098981670956892220) (lf 7583703087)) (node (lf 51132995510293) (lf 102259816464442) (lf 51132995510293) (lf 51132995510293)) (node (lf 136905641205973) (lf 909832140706365500) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 12416360585) (lf 878297596391964716) (lf 801732000385220646) (lf 12416360585)) (node (lf 9076653869361651925158) (lf 8855392010868080934952) (lf 1098993765584830546) (lf 9076653869361651925158)) (node (lf 6241869909) (lf 860280996443275272) (lf 6241869909) (lf 6241869909)) (node (lf 139104664395965) (lf 120959097733212) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 1351843) (lf 136350381572148) (lf 945857082320945200) (lf 1351843)) (node (lf 1135011022429847708) (lf 1116987273641574444) (lf 1135011022429847708) (lf 1135011022429847708)) (node (lf 1925315) (lf 1004406082002976804) (lf 1925315) (lf 1925315)) (node (lf 3473693) (lf 9002839845076273135624) (lf 3473693) (lf 3473693)))) (node (node (node (lf 10000343173) (lf 3408215) (lf 7453367392674450538516) (lf 10000343173)) (node (lf 102816082665643) (lf 8264916049926136627228) (lf 882806689282687032) (lf 102816082665643)) (node (lf 1495254456089575498) (lf 117653516124212) (lf 1495254456089575498) (lf 1495254456089575498)) (node (lf 62129722695729) (lf 12818645040) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 1712265) (lf 107214597963811) (lf 7231952429390097743908) (lf 1712265)) (node (lf 133602945163411) (lf 8043555127638289121320) (lf 936856481880997956) (lf 133602945163411)) (node (lf 14832803989) (lf 1117009263874179144) (lf 14832803989) (lf 14832803989)) (node (lf 16577880279) (lf 1004417079266902084) (lf 16577880279) (lf 16577880279))) (node (node (lf 14698111123) (lf 981879287706239020) (lf 936839988938145830) (lf 14698111123)) (node (lf 12416639145) (lf 783720897994670124) (lf 12416639145) (lf 12416639145)) (node (lf 123709890978005) (lf 945860934235734024) (lf 123709890978005) (lf 123709890978005)) (node (lf 2105567) (lf 666607518621007880) (lf 2105567) (lf 2105567))) (node (node (lf 1026915284114751620) (lf 102265520767034) (lf 936856480001851440) (lf 1026915284114751620)) (node (lf 581699) (lf 8855446056262632734764) (lf 581699) (lf 581699)) (node (lf 6778560549) (lf 1098983323445657636) (lf 6778560549) (lf 6778560549)) (node (lf 3162411) (lf 7674737322161552801800) (lf 3162411) (lf 3162411)))) (node (node (node (lf 13355786375) (lf 3514795) (lf 936830093601931284) (lf 13355786375)) (node (lf 59927477723179) (lf 963856087936040988) (lf 945857083797553208) (lf 59927477723179)) (node (lf 7583965257) (lf 1117009263874179124) (lf 7583965257) (lf 7583965257)) (node (lf 7986896947) (lf 1004417078058942514) (lf 7986896947) (lf 7986896947))) (node (node (lf 1220629) (lf 1008913529384468508) (lf 7674728330355460833316) (lf 1220629)) (node (lf 64324987412501) (lf 837761893560385576) (lf 8117513257211776352326) (lf 64324987412501)) (node (lf 14430036119) (lf 1117015860944044110) (lf 14430036119) (lf 14430036119)) (node (lf 16712114361) (lf 990900782491205702) (lf 16712114361) (lf 16712114361))) (node (node (lf 103914386186389) (lf 878301994572759086) (lf 7231970447087142141994) (lf 103914386186389)) (node (lf 102816351084699) (lf 1008900880973856812) (lf 102816351084699) (lf 102816351084699)) (node (lf 794719) (lf 1004400583371014164) (lf 794719) (lf 794719)) (node (lf 8658067553) (lf 6789149491433807593480) (lf 8658067553) (lf 8658067553))) (node (node (lf 100617059360903) (lf 123158389325896) (lf 945870276460675120) (lf 100617059360903)) (node (lf 1026937276495052932) (lf 8264961095818015064110) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 16577781927) (lf 1004413778718703654) (lf 16577781927) (lf 16577781927)) (node (lf 3375413) (lf 7231862348601457147924) (lf 3375413) (lf 3375413)))) (node (node (node (lf 1122437) (lf 3408241) (lf 747687705076613156) (lf 1122437)) (node (lf 11142328842871013457934) (lf 85767142047772) (lf 7748542341442337062972) (lf 11142328842871013457934)) (node (lf 133605361377491) (lf 1135043453861691444) (lf 133605361377491) (lf 133605361377491)) (node (lf 66528306159669) (lf 909832140437930040) (lf 66528306159669) (lf 66528306159669))) (node (node (lf 1237015) (lf 92369916067880) (lf 9002947946860493013028) (lf 1237015)) (node (lf 31339772796951) (lf 9297978760649094119464) (lf 111057923014730) (lf 31339772796951)) (node (lf 104576584825608357357961242) (lf 9298167939321234718810) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 68727732084845) (lf 945870283775557712) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 1269903) (lf 1080971124630487086) (lf 936842187961401386) (lf 1269903)) (node (lf 68723570860061) (lf 8264979109117012951084) (lf 68723570860061) (lf 68723570860061)) (node (lf 1153045214564942032) (lf 105013293416468) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3187075) (lf 990866690986606600) (lf 3187075) (lf 3187075))) (node (node (lf 57728185999399) (lf 1135023667417153620) (lf 7674674294856513683506) (lf 57728185999399)) (node (lf 40136939708425) (lf 8265096203806836424750) (lf 40136939708425) (lf 40136939708425)) (node (lf 108807751488355205353373736) (lf 882810541734133802) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (node (lf 3375425) (lf 846758097833033748) (lf 3375425) (lf 3375425)))))) (node (node (node (node (node (lf 286727) (lf 3522881) (lf 990873288056373268) (lf 286727)) (node (lf 31338833158153) (lf 1135024766928781398) (lf 8117414167024857743410) (lf 31338833158153)) (node (lf 44535120437257) (lf 9150548926545760272430) (lf 44535120437257) (lf 44535120437257)) (node (lf 16040943819) (lf 936853737262678058) (lf 16040943819) (lf 16040943819))) (node (node (lf 2885902347) (lf 3539313) (lf 6936741473815424745508) (lf 2885902347)) (node (lf 131403384971407) (lf 1116978477548503068) (lf 7748569363040101335100) (lf 131403384971407)) (node (lf 8929188018558074372242) (lf 1080963973643829302) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 66528305913909) (lf 990896933730746424) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 1761431) (lf 963877533915988008) (lf 90167202086948) (lf 1761431)) (node (lf 11437512781245968695334) (lf 92364211814440) (lf 9002956978249003581520) (lf 11437512781245968695334)) (node (lf 120410684874907) (lf 9298276029010826690656) (lf 120410684874907) (lf 120410684874907)) (node (lf 68727329235005) (lf 1098992671106433104) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 1826967) (lf 107214597963828) (lf 1098971775352274986) (lf 1826967)) (node (lf 8389107757) (lf 954857684640268332) (lf 8389107757) (lf 8389107757)) (node (lf 106994141370981130044981282) (lf 860278799299035172) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3178761) (lf 801715507710803976) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1335443) (lf 3490125) (lf 7674674278363839266836) (lf 1335443)) (node (lf 101166412513416) (lf 7822176177757792567324) (lf 7305757431078695960632) (lf 101166412513416)) (node (lf 5436432453) (lf 1008906378532012084) (lf 5436432453) (lf 5436432453)) (node (lf 7449731119) (lf 122608700391472) (lf 7449731119) (lf 7449731119))) (node (node (lf 1171471) (lf 3441021) (lf 90167201628196) (lf 1171471)) (node (lf 11216124826914795126824) (lf 9150666010240467468316) (lf 8117459212916736180292) (lf 11216124826914795126824)) (node (lf 12544308438262509879316) (lf 8265105217603160948794) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 1117027414004498644) (lf 1004423675799896124) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 1269787) (lf 819749701120606252) (lf 9002839861568947552294) (lf 1269787)) (node (lf 3825655861) (lf 8265123222106065813544) (lf 3825655861) (lf 3825655861)) (node (lf 68725718605853) (lf 860288693024784392) (lf 68725718605853) (lf 68725718605853)) (node (lf 1139548161054572732) (lf 14966161512) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 29140078370853) (lf 878304194132918326) (lf 882808885621522480) (lf 29140078370853)) (node (lf 4094107697) (lf 8855392013067104190508) (lf 4094107697) (lf 4094107697)) (node (lf 8929278100447367282850) (lf 909832139095752740) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3178789) (lf 8117414143935113560072) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1613957) (lf 3359067) (lf 9002893894868871446548) (lf 1613957)) (node (lf 6862972516324592599178) (lf 6862972507520915324956) (lf 891813888269008952) (lf 6862972516324592599178)) (node (lf 100948774286038799349235726) (lf 138546787188788) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 111225898279994892218925104) (lf 860288695843356722) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 5570453523) (lf 783715955829489692) (lf 9002839860469435924516) (lf 5570453523)) (node (lf 1089973376418857106) (lf 783718697629237288) (lf 990899677141106756) (lf 1089973376418857106)) (node (lf 121510330671253) (lf 1080983764853276744) (lf 121510330671253) (lf 121510330671253)) (node (lf 2039929) (lf 107764958167108) (lf 2039929) (lf 2039929))) (node (node (lf 1286173) (lf 1080958479508570156) (lf 891806189405732906) (lf 1286173)) (node (lf 1531963) (lf 8264925065921484406828) (lf 1531963) (lf 1531963)) (node (lf 139103053766813) (lf 105012488142856) (lf 139103053766813) (lf 139103053766813)) (node (lf 2056383) (lf 738665108900970504) (lf 2056383) (lf 2056383))) (node (node (lf 30239724199943) (lf 981891933633462330) (lf 1098986069003108400) (lf 30239724199943)) (node (lf 1663171) (lf 9298276000423524368428) (lf 1663171) (lf 1663171)) (node (lf 1892455) (lf 122606686961702) (lf 1892455) (lf 1892455)) (node (lf 3359023) (lf 909801898767892488) (lf 3359023) (lf 3359023)))) (node (node (node (lf 13356032135) (lf 3260771) (lf 990873289130475540) (lf 13356032135)) (node (lf 11068316686594672508964) (lf 1134992876326256668) (lf 1098979471933636664) (lf 11068316686594672508964)) (node (lf 1728595) (lf 1117010363385823284) (lf 1728595) (lf 1728595)) (node (lf 16443662547) (lf 105015306682418) (lf 16443662547) (lf 16443662547))) (node (node (lf 10182981046450943836164) (lf 774711505823563816) (lf 9002893903664964468772) (lf 10182981046450943836164)) (node (lf 64325255864357) (lf 981877083783725096) (lf 1098987168515031110) (lf 64325255864357)) (node (lf 1843415) (lf 9298140914424935563348) (lf 1843415) (lf 1843415)) (node (lf 8389615675) (lf 1098987173548294214) (lf 8389615675) (lf 8389615675))) (node (node (lf 121508719730837) (lf 95668451000366) (lf 9002857878166480322602) (lf 121508719730837)) (node (lf 9224227824150620029098) (lf 819749695013699628) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1827035) (lf 882810540257738772) (lf 1827035) (lf 1827035)) (node (lf 8657969249) (lf 765686706665242632) (lf 8657969249) (lf 8657969249))) (node (node (lf 8486322021408760414342) (lf 117660831105102) (lf 990907372917112880) (lf 8486322021408760414342)) (node (lf 43435608825863) (lf 8264979110216524578862) (lf 43435608825863) (lf 43435608825863)) (node (lf 66527500754985) (lf 105014501376038) (lf 66527500754985) (lf 66527500754985)) (node (lf 3424567) (lf 738671709728833556) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 1106053) (lf 3227973) (lf 6936777493816350752788) (lf 1106053)) (node (lf 57728186064937) (lf 1135026965952036954) (lf 9002893911361545863218) (lf 57728186064937)) (node (lf 12101532530700077023240) (lf 9298140893534214635566) (lf 12101532530700077023240) (lf 12101532530700077023240)) (node (lf 15772246187) (lf 105014769811498) (lf 15772246187) (lf 15772246187))) (node (node (lf 1400971) (lf 3252619) (lf 8117333094534983532580) (lf 1400971)) (node (lf 1071961176664260750) (lf 1134992876326469660) (lf 9002947960054632546364) (lf 1071961176664260750)) (node (lf 51132995625029) (lf 8265096208204882935862) (lf 51132995625029) (lf 51132995625029)) (node (lf 112434528969722038816768052) (lf 122607895412792) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 14429642887) (lf 1080956280485314600) (lf 765703203366191142) (lf 14429642887)) (node (lf 101717107957927) (lf 1080956277062434856) (lf 114356457898064) (lf 101717107957927)) (node (lf 9224371956933029609626) (lf 134153237332063) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 114852675792889672121417788) (lf 122609640210514) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 270365) (lf 13086867508) (lf 97863783039024) (lf 270365)) (node (lf 103916399599773) (lf 1080958476085690412) (lf 103916399599773) (lf 103916399599773)) (node (lf 1876163) (lf 105014366699556) (lf 1876163) (lf 1876163)) (node (lf 3178773) (lf 7305739390291907379208) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1409359877) (lf 3457359) (lf 9002839851673342902292) (lf 1409359877)) (node (lf 32438613270539) (lf 9150341751067296202780) (lf 9002857885863061717048) (lf 32438613270539)) (node (lf 7315480645) (lf 102259413696564) (lf 7315480645) (lf 7315480645)) (node (lf 16040943791) (lf 122609103093808) (lf 16040943791) (lf 16040943791))) (node (node (lf 1171591) (lf 3383707) (lf 7231925407792333471780) (lf 1171591)) (node (lf 63225878470707) (lf 774711498374479912) (lf 7674755369545411149892) (lf 63225878470707)) (node (lf 14295916693) (lf 9298239979323086733370) (lf 14295916693) (lf 14295916693)) (node (lf 8121147507) (lf 1098983325056270396) (lf 8121147507) (lf 8121147507))) (node (node (lf 6107144219) (lf 94568939323436) (lf 846767996659007526) (lf 6107144219)) (node (lf 8120639543) (lf 9298167911833444024360) (lf 8120639543) (lf 8120639543)) (node (lf 8389402717) (lf 882810539452432392) (lf 8389402717) (lf 8389402717)) (node (lf 1007735) (lf 134155384815724) (lf 1007735) (lf 1007735))) (node (node (lf 88255274414891845003001860) (lf 963877534855512118) (lf 945859281344233520) (lf 88255274414891845003001860)) (node (lf 1441184869865881632) (lf 8855401020266358947884) (lf 1441184869865881632) (lf 1441184869865881632)) (node (lf 7047258181) (lf 945860936114782244) (lf 7047258181) (lf 7047258181)) (node (lf 3309861) (lf 7453367386077380771848) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1105927) (lf 3539291) (lf 9002902902068126203924) (lf 1105927)) (node (lf 8633913991695749628042) (lf 9150368772665060474908) (lf 8117477220718175928376) (lf 8633913991695749628042)) (node (lf 5436465225) (lf 131948912164916) (lf 5436465225) (lf 5436465225)) (node (lf 140753663541456) (lf 882810542271004722) (lf 140753663541456) (lf 140753663541456))) (node (node (lf 14161191059) (lf 878301993364799516) (lf 7674692301558441803812) (lf 14161191059)) (node (lf 31339638579221) (lf 783718699374067752) (lf 1098986069003403332) (lf 31339638579221)) (node (lf 1761367) (lf 1117024657037197384) (lf 1761367) (lf 1761367)) (node (lf 113643749955258445950943288) (lf 1098986074036666436) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 10478020867438799962132) (lf 1116999921515298860) (lf 93465736511530) (lf 10478020867438799962132)) (node (lf 11584825526706189451290) (lf 819749693805723692) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 1135030266232520916) (lf 860277698713649172) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 1958111) (lf 7231862342004387381256) (lf 1958111) (lf 1958111))) (node (node (lf 88859811120682653817520134) (lf 1080971125435793466) (lf 108858899480624) (lf 88859811120682653817520134)) (node (lf 6778691653) (lf 954858784151732270) (lf 6778691653) (lf 6778691653)) (node (lf 7047274535) (lf 1004403883113906214) (lf 7047274535) (lf 7047274535)) (node (lf 3178801) (lf 9003001974662858768392) (lf 3178801) (lf 3178801)))) (node (node (node (lf 1188989884648439812) (lf 3211625) (lf 1098959680724369428) (lf 1188989884648439812)) (node (lf 12684992677) (lf 9150404801462079504412) (lf 8117450201319434911804) (lf 12684992677)) (node (lf 63228026216531) (lf 1117012562409111604) (lf 63228026216531) (lf 63228026216531)) (node (lf 16846315731) (lf 1099000916571226162) (lf 16846315731) (lf 16846315731))) (node (node (lf 10182981059645553156100) (lf 878297596123529256) (lf 9002902910864219226148) (lf 10182981059645553156100)) (node (lf 64325524299797) (lf 6863008542915004121128) (lf 9002947967751213940810) (lf 64325524299797)) (node (lf 2040021) (lf 9298239993616737894484) (lf 2040021) (lf 2040021)) (node (lf 16980598971) (lf 1004423676739420234) (lf 16980598971) (lf 16980598971))) (node (node (lf 270359) (lf 963865988708352046) (lf 882798992701292586) (lf 270359)) (node (lf 1548349) (lf 8043600165833586163756) (lf 1548349) (lf 1548349)) (node (lf 12986944728738600452128) (lf 909832138022010900) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 17249050865) (lf 765686710423339016) (lf 17249050865) (lf 17249050865))) (node (node (lf 31338833174565) (lf 136352529055822) (lf 120953259130928) (lf 31338833174565)) (node (lf 98531217821732469624815622) (lf 954858784151896110) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 62129453998121) (lf 1098983323579875366) (lf 62129453998121) (lf 62129453998121)) (node (lf 3359035) (lf 7453232284685629177876) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 1597573) (lf 3162439) (lf 7674647256766074994708) (lf 1597573)) (node (lf 101716168335525) (lf 1117024662070427760) (lf 8117504239017405317170) (lf 101716168335525)) (node (lf 5302214667) (lf 9150666020136072118318) (lf 5302214667) (lf 5302214667)) (node (lf 8389533805) (lf 1099000916034355242) (lf 8389533805) (lf 8389533805))) (node (node (lf 13624369291) (lf 3449251) (lf 801730896981262372) (lf 13624369291)) (node (lf 62125695688749) (lf 8043744272225569259548) (lf 990895279363031100) (lf 62125695688749)) (node (lf 46734814781461) (lf 8855446061760190873654) (lf 46734814781461) (lf 46734814781461)) (node (lf 139104664576213) (lf 1004410481660166204) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 12416376969) (lf 1134999476013858856) (lf 91266444820518) (lf 12416376969)) (node (lf 135802102669479) (lf 1008898681950814248) (lf 990907373990936658) (lf 135802102669479)) (node (lf 6510321755) (lf 1004392885984198664) (lf 6510321755) (lf 6510321755)) (node (lf 139105067049149) (lf 1099000918718709842) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 319523) (lf 119859854393396) (lf 891813885987192880) (lf 319523)) (node (lf 103916332482716) (lf 963864884029276204) (lf 103916332482716) (lf 103916332482716)) (node (lf 1892547) (lf 860288694903832612) (lf 1892547) (lf 1892547)) (node (lf 3375389) (lf 8117396129536604045320) (lf 3375389) (lf 3375389)))) (node (node (node (lf 4630683653) (lf 3293523) (lf 846758101054357524) (lf 4630683653)) (node (lf 90068884532267570048622626) (lf 6862963500321660567580) (lf 7748515317645549535288) (lf 90068884532267570048622626)) (node (lf 7315628113) (lf 1116994970222805044) (lf 7315628113) (lf 7315628113)) (node (lf 62129856913489) (lf 122609640030256) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 1171593) (lf 3506559) (lf 801730900873592868) (lf 1171593)) (node (lf 92487031319405306755432466) (lf 774711500119310376) (lf 9002920942854914785348) (lf 92487031319405306755432466)) (node (lf 134704470319253) (lf 981901273039798344) (lf 134704470319253) (lf 134704470319253)) (node (lf 7986667575) (lf 909834889686761540) (lf 7986667575) (lf 7986667575))) (node (node (lf 12550643867) (lf 954870334929666092) (lf 9002893904764476096550) (lf 12550643867)) (node (lf 66524279119913) (lf 783720896652492844) (lf 66524279119913) (lf 66524279119913)) (node (lf 6241820701) (lf 909832137216704520) (lf 6241820701) (lf 6241820701)) (node (lf 2105595) (lf 7231790284410349322248) (lf 2105595) (lf 2105595))) (node (node (lf 774711505958748292) (lf 1135007172595253302) (lf 1098981670956531760) (lf 774711505958748292)) (node (lf 1441222253261226016) (lf 8855419034664868462636) (lf 1441222253261226016) (lf 1441222253261226016)) (node (lf 7315693605) (lf 105014367158308) (lf 7315693605) (lf 7315693605)) (node (lf 3227943) (lf 882780301003620360) (lf 3227943) (lf 3227943)))) (node (node (node (lf 9597689991) (lf 3440993) (lf 9002920916466635718676) (lf 9597689991)) (node (lf 59926672416811) (lf 85766739230748) (lf 936849884542795832) (lf 59926672416811)) (node (lf 62127843434569) (lf 981901273039798324) (lf 62127843434569) (lf 62127843434569)) (node (lf 7852679251) (lf 909832140035276850) (lf 7852679251) (lf 7852679251))) (node (node (lf 14161240211) (lf 954870333855924252) (lf 9002857874867945439268) (lf 14161240211)) (node (lf 64325524299827) (lf 9150368779262130241576) (lf 909835983359918150) (lf 64325524299827)) (node (lf 12618104422856248573974) (lf 1008923970718318670) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 13872528070710125199416) (lf 1004417079401119814) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 10478164998020038606868) (lf 95662008336430) (lf 6936804527508742930474) (lf 10478164998020038606868)) (node (lf 103916399648923) (lf 954857684640104492) (lf 103916399648923) (lf 103916399648923)) (node (lf 1135028616763703452) (lf 860280997248581652) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 2105473) (lf 738665112927502344) (lf 2105473) (lf 2105473))) (node (node (lf 100616656707719) (lf 116561319460936) (lf 111057654333488) (lf 100616656707719)) (node (lf 125358554259650) (lf 1116988373152989230) (lf 125358554259650) (lf 125358554259650)) (node (lf 16040911047) (lf 1004410480183771174) (lf 16040911047) (lf 16040911047)) (node (lf 3195187) (lf 738671705970737172) (lf 3195187) (lf 3195187)))) (node (node (node (lf 1188989886728839172) (lf 3342701) (lf 7231871364596804927524) (lf 1188989886728839172)) (node (lf 61026184060971) (lf 8855274910680699322396) (lf 7674737350748855124028) (lf 61026184060971)) (node (lf 133605092925651) (lf 1135030259721961524) (lf 133605092925651) (lf 133605092925651)) (node (lf 2007157) (lf 1004410481391730744) (lf 2007157) (lf 2007157))) (node (node (lf 14295474325) (lf 878301994170105896) (lf 8117504231320823922724) (lf 14295474325)) (node (lf 93091568025198314593222676) (lf 8264961092519480180776) (lf 990902975675990090) (lf 93091568025198314593222676)) (node (lf 51133398278219) (lf 9298167937122211463254) (lf 51133398278219) (lf 51133398278219)) (node (lf 16846250171) (lf 122609103372362) (lf 16846250171) (lf 16846250171))) (node (node (lf 188431) (lf 1008901984982138926) (lf 891806191956049962) (lf 188431)) (node (lf 8389107771) (lf 9297978762848117375020) (lf 8389107771) (lf 8389107771)) (node (lf 15101305041) (lf 1004418175557320724) (lf 15101305041) (lf 15101305041)) (node (lf 17248952545) (lf 882780298319101960) (lf 17248952545) (lf 17248952545))) (node (node (lf 26940786663433) (lf 1008922877850550356) (lf 134148204068912) (lf 26940786663433)) (node (lf 1035945575395639430) (lf 1135002771931070510) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 108807456308923179341512744) (lf 860288695306485802) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3522875) (lf 765693307761541140) (lf 3522875) (lf 3522875))))) (node (node (node (node (lf 1597575) (lf 3408201) (lf 9002812830075578630164) (lf 1597575)) (node (lf 828755251310133384) (lf 6420223628153316507676) (lf 97863783481394) (lf 828755251310133384)) (node (lf 128657491845314) (lf 100060390408244) (lf 128657491845314) (lf 128657491845314)) (node (lf 1957999) (lf 105015977410608) (lf 1957999) (lf 1957999))) (node (node (lf 1286277) (lf 3219847) (lf 891802890870849572) (lf 1286277)) (node (lf 3288703017) (lf 9150566931048665137180) (lf 1098981670956924988) (lf 3288703017)) (node (lf 64327672045589) (lf 1008908577555415098) (lf 64327672045589) (lf 64327672045589)) (node (lf 139104664461525) (lf 1004413780195098684) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 1220745) (lf 94561490010147) (lf 6936804525309719674918) (lf 1220745)) (node (lf 9076653869361651925142) (lf 9150539916047970631720) (lf 1098999263142936668) (lf 9076653869361651925142)) (node (lf 68725718605909) (lf 105012487651336) (lf 68725718605909) (lf 68725718605909)) (node (lf 1153060609606975708) (lf 122610311331932) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 1368227) (lf 136352529055796) (lf 990893079265738800) (lf 1368227)) (node (lf 138551150084252) (lf 1135001672419491884) (lf 138551150084252) (lf 138551150084252)) (node (lf 1925283) (lf 882810541331480612) (lf 1925283) (lf 1925283)) (node (lf 3490077) (lf 7231970428395444469768) (lf 3490077) (lf 3490077)))) (node (node (node (lf 11074084997) (lf 3424599) (lf 7674728321559367811092) (lf 11074084997)) (node (lf 96218878664843) (lf 8855211860285916020764) (lf 9002893914660080746552) (lf 96218878664843)) (node (lf 1495254456089575492) (lf 119852807815220) (lf 1495254456089575492) (lf 1495254456089575492)) (node (lf 62129722499121) (lf 12818677808) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 13959807112) (lf 756694358065217564) (lf 7674674287159932289060) (lf 13959807112)) (node (lf 133603213598867) (lf 8264916056523206393896) (lf 9002947964452679057476) (lf 133603213598867)) (node (lf 16443416773) (lf 1135023662652096584) (lf 16443416773) (lf 16443416773)) (node (lf 16577781975) (lf 945863686705791044) (lf 16577781975) (lf 16577781975))) (node (node (lf 12550627467) (lf 981891932693938220) (lf 9002956955159259398182) (lf 12550627467)) (node (lf 136901614297257) (lf 783720898397323308) (lf 136901614297257) (lf 136901614297257)) (node (lf 139103322218715) (lf 1004418174752014344) (lf 139103322218715) (lf 139103322218715)) (node (lf 2105535) (lf 666607518889443336) (lf 2105535) (lf 2105535))) (node (node (lf 1368103) (lf 107214866595898) (lf 945863679390810160) (lf 1368103)) (node (lf 614467) (lf 9150593961442522431532) (lf 614467) (lf 614467)) (node (lf 16443547845) (lf 1099000915631702052) (lf 16443547845) (lf 16443547845)) (node (lf 3195179) (lf 891787499989942280) (lf 3195179) (lf 3195179)))) (node (node (node (lf 11208351879) (lf 3539297) (lf 9002947938064399990804) (lf 11208351879)) (node (lf 33538393350181) (lf 981870486713958428) (lf 9002956965054864048184) (lf 33538393350181)) (node (lf 7584096337) (lf 1135023662652096564) (lf 7584096337) (lf 7584096337)) (node (lf 8255332403) (lf 945860937054306354) (lf 8255332403) (lf 8255332403))) (node (node (lf 46731190509587) (lf 1080971123422527516) (lf 7748515306650433257508) (lf 46731190509587)) (node (lf 33538930286629) (lf 92363808997416) (lf 945864780378947654) (lf 33538930286629)) (node (lf 9076798001593970114710) (lf 1135030259721961550) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 17249018041) (lf 1004423676470984774) (lf 17249018041) (lf 17249018041))) (node (node (lf 12684861595) (lf 837765199141748782) (lf 7453331375972059414570) (lf 12684861595)) (node (lf 138001260109995) (lf 1080958476085526572) (lf 138001260109995) (lf 138001260109995)) (node (lf 778331) (lf 860288693830090772) (lf 778331) (lf 778331)) (node (lf 1056893) (lf 6936723444023752441864) (lf 1056893) (lf 1056893))) (node (node (lf 127005875364007) (lf 131954482479176) (lf 990906273405468720) (lf 127005875364007)) (node (lf 1026937276495052932) (lf 8855256906177794457646) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 15503777959) (lf 1004417077253636134) (lf 15503777959) (lf 15503777959)) (node (lf 3391797) (lf 7305649324896429572116) (lf 3391797) (lf 3391797)))) (node (node (node (lf 11342520453) (lf 3441009) (lf 747687705345048612) (lf 11342520453)) (node (lf 11142328842871013425166) (lf 954848888547246108) (lf 8117477222917199183932) (lf 11142328842871013425166)) (node (lf 120410953375891) (lf 7822257256844736544822) (lf 120410953375891) (lf 120410953375891)) (node (lf 68727329415221) (lf 1004413779926663224) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 5838921751) (lf 107213658587176) (lf 8117513238520078680100) (lf 5838921751)) (node (lf 65424767508531) (lf 7822257249148155150376) (lf 1098989367538286666) (lf 65424767508531)) (node (lf 104576584825608357357895706) (lf 9298239996915272777818) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 68727732084797) (lf 1004418179583852624) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 1564827) (lf 1116988376039227438) (lf 936842188229836842) (lf 1564827)) (node (lf 4094074925) (lf 8855274919476792344620) (lf 4094074925) (lf 4094074925)) (node (lf 843877) (lf 105013293449236) (lf 843877) (lf 843877)) (node (lf 3219847) (lf 74773770403848) (lf 3219847) (lf 3219847))) (node (node (lf 57727112241161) (lf 981902379597906006) (lf 828760194950823986) (lf 57727112241161)) (node (lf 57729796874311) (lf 8855392014166615818286) (lf 57729796874311) (lf 57729796874311)) (node (lf 1925227) (lf 1004410480452206634) (lf 1925227) (lf 1925227)) (node (lf 3408193) (lf 882786895388868628) (lf 3408193) (lf 3408193)))))))
set_option maxRecDepth 524288 in
private def p39035 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x50fe1e29446a81b0d04a1f5401879250029f9c1a127e516962d2940ca8cb17049df53df833a4f7a9c7c1a3271d4db61d1936c8997012c2655463817e017c0f2428f83c2079c2ec828e82bb05740c65461806e0f4aa2fc4c30d49517606294168f77225c3dd545b845a30daa2cc7e91087217442147e7912e1f9aa2bc05f03195156316864aa8a7503c63a545183c2078c00785890375513e34783d3102622327fac0c3282d3fb67f68ff4a89b1e4c446544b8bba1b82a24c75505120632a23c0670bbe0fdaa22c0b5016600aa1e9c3bb07a5510e00b858f037151062cb801f03c950fe1d186bb020a0c7a899c55d0ed615c27f8c3752875121e1e484869fdb3fb47f884a122653fb624c84951fd950f61c2943b8a5a503aa1cc3a501624d82a1bc19d007e500ca1ac589037150ce0c78375025a054aa18c49925814b0e2508499258550be0a0942d815a0632a15c7630ac2509c2348847109222bc4528853107a15c40b784d4a8531d8c296941b0322217c0a987a190121e82a07c193281d509e09886e908d213f286fc6ef06cd3f8e7f190df1fba124c87045758aba15d21eec04107b950962b4856509e5508e31586290b4d50861d181050635507e099802aa83b215c44ac8971129506e2ae81910a5a15c27e7c5c31f9d506683492cb092e4c62a0bc3bb006e03ac9e783d2890f19cc243513f8ede1c827facff5227e125c89b54159b0a3c5c24b8ed0a52740e4949849724e947b68e3900d092e47b2243c0d9090d504e29b8529154550463b7939327fe169aa07c55d0ed615c49ce83b4a81b165c00f81e686d30e841b4540b82f604923e1c7fb0f8550260c3812487bf01341ef5407a7fe500aa02c2c90056091409f836aa807016c0f354018ace15a424153ff8bba17643aa50ff847a0d9a15ac19b05693f9637783689fc743fc7f1848f1fc943fe24e849721fd4e4e3b79392a7fb0f2424353fb8b9a014c2fc93f980e64fde438878b90a21e2a8edc105064147468e891db08824792956d2ad256e110495f436b87420daa9fac3a10dde0daa9f9c60f013209329f8c7590d0a1c32148c3a5052106f60ce85c103794fbe2d785f8a7db18c431785a6a79731e463793cb18f94fae20485af07a54fa60ce8217063e07a29f3c75b0e194f961d086650cd20d9a9f1c199011208ea9f0c19d04de4f52409c85110254f7e2e1804d03754f762e086a2a7b7031401a82f109324d9c9ecd36301d51e4e4288792a7af01140db53d5808a06f29e9c71d27a312ec35253cf902a1e563fd87949f9f01340dc4fcb9f963f3c24a8fb2a683177c9a053cd81c6054a9e5c75b0dca185c291870f0c86228c452887ca7931d7c1d953c78f7a1e9a9e2c3c50ad20fda9e1c08904711f5644e87d4a783186430b8bc0a77f067402481baa77b036424547898f1220329ddc02b268e0af418f53b984d64ede02281b8a76b024421053b38ad2043c9d8c02b026606329d7c7fd0f8f22bc3e353ad8aba15cc0a893ab90aa1e664528798902f205c41453a9816202fa0dcc19d037107960cf81e4a74f02442115341833e4d029d2d1e3085e474a9d1c6ed0a8e1c929d0c12f09fd4e7e2ae8193273215cc9cec80510b7217442d539b865a4e660c983b6a72f010c064802aa72b1ba409883508def0e8437b93938c521d529c8c56707421be43aa538f8ce60364162538d85ba128406180eca71716c40d7538983e24e1e0d6938580e2227e3d48789913e1e229c1c62d0c9d4e06176826503614dfe0298072a6fb06543d3880b10da06bc1e986870bf14dee3778754a6f3082c0d65377840a094c0d653758e06127c348537380b2015c9b8c359031921d64478874a6df1c14348536d8d86044418f536b8ce21be416353698932031407653678b760bc40d8536581da4d8e3d6879190f21e429b0c62d0521194e1e393608c9b193439d8652a6c3183c04c8422a6bf48b410b912ea6bb1bdc1b340cb8b4e18cc33287548193032c064818ca6b7067410b81b690df1f5444e88888f6721bc3d9508f874a0a3a394c25d211d1c9e39387370e514cfe0d1933ea6b34d140c653578b824b3a40cc85110314d5621892c6902f22bc43d477d8efa205a437c89d10d92096441882489970f0c26547bd913a1ef23ecc10703191dfe3bf886e8f031e043ec47d7878613041ec43db8786170c1ed47b58f6a227c3eb44cb8b7e132c1ee428b874a0a2a9a9c7b5113e1efa9a8c3c307b94d3e44e87b2a69b0f0c1ed47c1911e1f029a5c19d03794d2606784af01f5043e085810f00554d1e086810900554d16081810100554d0e37681390a194d0603381e68d570334162407f80f601fc01546a58d5616343524afb866a0c9c1998afaa67f033433482c4a67b04dc09a9200a6774cec99e91fd05ae496a99ec2e30596486299dd20524520b449475337833e007c2cb81e8835b06540d6532f833e165415d81e8a15742ac997933721ae0b3490550aba1560b8c16582df21714ce639f8737026e0da299bc2d105ce42b299ad09b05b6462a999c3c707864cc693a9285085a4a62997d0ab265d4806066802b0b420b1a855d20105ae0bb48555201a18e0b4c900532fa17647ec16d922ea65b4cb431f863b23654cb68da864125354cae22e845f08a632ca994c05f00c60632993c04301f5420e12e826304ca420a992c1930765) (ReplayFast.packedGroup 6 0x1d6c30b82a50c8e221442d87c518ea21f6297856c8f8b31145768c7908ba17bc63e82a50c2e1d6c323887d1116221c40394a914ca0dbc9f5870f0e621f149e554a998f20dbca5254a7832215caa52c18f2785528ea4b94a1900a216c2ba549f86de51d60c8853129214f0e3b483b48f8b15048f8426783261dac1da87ff0f8a099a206c36f27861034576839516c20a7ca3a8c75188a52760c9876b076a201442d845b0ae9526e058908ea8eb152c2be9475053e52663b4844d188a3144a428621110a221c4188807076a05c422583e309ce319aa4bc76b0769525601f81baa91b1a7c38f440d94ca103463a85312919524e42d87caa91b29942068c7503220dbca468c4508b65242a3ec0b128f952463b583b5291f4e742b9548d95da52249e18a65081a31d4622845b03220dbc1c88c370ed604b4a43548b90aa1e640aa5489853e2d82a43c155275615ca206ca65081a51ce2769472a8d71bb4287481f8c4220761f1844a881b2bb41b78c4528d615f427684e7089a118c62e8c6718f231441e685ef0c420f8c206881d103e20a43cc844b02e205d40aa546ba786152462e871d15da51e4a359486a8f7201c443546b95da51e4622946d28d551e61528c7908c64e0c14c8bd6a8e714dc62e5453a90615d29e1d45318fa4f0ca298c7d27d713b49f5546f82320632a29d46f15da0dbc0518b61053e514c576946f01462d8414f947300fa06dc0b490a2a8e751bc5768c4501462d8414f947aa8df31f4532947314ca311463e839f07361d7c0c7836f15da52041da880510b651bc63a836f15da52041da8803110251e457694850afa13b49e98c5d290f51b42768f472152047c03e8fd709420f6484e5485889a118c63c8c510bde1884322547980d609bca3c548390b62212a40c2a5053231e45eb947f816208f4a3ec62d211d51eea369479a14651ac7a35477854a51d62318c78a8e714cc29c8c7509da3172a38c62704fd51be22d8572a8db09bc9eb546b80d6139c2bb90a1017e100405783f3213d512642b883f09a950be44588aca8571c3ca13c88b10a950460ff90a4a80f201442d9132a80b204c3d147c38f861e929fdc05700b206329f5c53518b91e0e3c187a2a7d305e4435488f8dca223a9edc03f036d4f0e2978c74a77712547ff53ad81660a2a9d0c0d90ce60b1a9cdc00f003603ea9c9c19f28214e360d19404a6fb16e49be538b874a51229c4d3e903c94dde1d193ba851f067c14753758d6650aa8edc3a323b54d9e20193faa67b067ca03520183224eb287fc031271115c63b18570917316cc9ba48b783464cf245ac1a3240122ce2b3942e915f157ca1348a580664faa375c6eb2725228e1d290fe913b06549ed48978c0a4f0a447c55f2741220e01a936690bb06549c548518ed64e6a426c037271920262d893768567066c15941a9832a06a211bc199046d08ee0cc823a8473066411c45738aba15ca1f5c3bd07d50fbe1de83ee839f065c0e741cb832e072a0e6c197039906be0ca81ae835706540d541b1832a06c215bc19b056d11c61e0847087db0ef41f644fb8abe13ea27fc55f09fd11262b184488f0b20243c248079012201a3fbc8090fed1fae40487ea8f9b20243e6417990ba05e23cfc85d0f3d209e42e88269063217441847fb90ba2132006c7fb00191f4e3fd87d28f631fec3d8478d8ff61e323c1c8510f0520de42888369103220c440482f910620ba410c883104120e644b88388fc3225c3f0483f912e20fa445c8a51145212645288489047229441147f1914a1fc23efc8a50fbd1f1645287c490cf22bc4334847915e211a41dc8af107520a645788288fdf22bc3f747e3915e1f8a43cc87911151fe643c87f88fdb21e43f647d1911e1f42430c89d10c11dee44e877a906b227441a4735916a1cd2458c8b90e6922b6458873490d722dc39a486991661cd2433c8ad0e69161e433858690cb21942c3486390c6161a430c8610b0d1e9643585868f4721a42c341798f4605e23c2c7a502f100363c2800c8f071e0c006477b8ef600329c0c1950b664e0227ec55f09f9134e2b084d289ab158426a44d78ac2135a223c563088d11162b184448897158c2254473878211caa34c55d0ae115b62ae856c8adf15742b75133832644caa1bc219286d437e1d090de87bb0f0c1ee5403833e500a1efc3c307bd3f961d08fe4a7ab06749ea53d7833a4f5a9ccc76b27314f8e30293e2a76b0f1c9da53bd8ce64ef29b5c1a326d54e9e1e393a6a6c30e949b05467808e4d329aec3a126b9511e2e19106a687151c9a153578b864d5a9adc04926b51f5e02587d6851b0e9414641bb833a06ea0dbc19d036d091e0d0824684970684125424983420922284c5670a110f661e183d887af0f0c1eb4421878e108220fc3c7083d1aae0d186aa863b0e8c18e432187460c82191c3a30645120e1e4848286db0e841b6436787420d9a1b2c3a106c9079e0cf81e683c7067c0f141e9833e07a2126c1a104990b060d182c0858b068c162448b8792122a242c3c9090907860cf81e089bf15a426f431b87460c6a18fc3a3063d0b260d182c88587068c16142c783460b1a127c1a1049d0fde1e283f687eb0f141fa43f1878a0fc21f9c3c507e5108e1e38422884b0f1c212448987921222288c5670a2114362b3850c8a17159c285450f8ace143a2bec5650af9)) (q (ReplayFast.packedGroup 6 0xe143e38881186e31f45b086ef0ece4e7c07e952317ae52dc11e93f5024e1c8413885c1014254840dd55238ece4e7c07e86230c8a547c0ba8c450bde2bb4a90c325017a480411480dd04d6502c9fa551f864a09fc0df81fd15da547605e822684cf0df4133551b86320b12415c8491055546643d8642aa2f04dc9fa550d81fa14bc28b950d18f954569a3933eaa271ce43a08724a8b7189ca80947328b5544663c8b6101fa152c63e86192a1f0e1c8da550da74631baa85c6ef0e4954261169144aa0f104ca82c6270891540e3368754aa03189c13e54ff80924d2aa7ec5f929f71dfc3d454f98dda14fc39254f7847a532c0be93f4a9eb04b41ba8154a9e30e243af83b4a9d7012409254bd8a661d742b954b7847a1cdc39d836b02fa532aa3cc7250dda31ba3e2c74306d5103609682678dce0d4a07ec0fd0f8a099c226816928f252f4133c7c5081a53ac133947998ea191e3bb857c84cf103407e87c506de51e45b094b718fa0e4c3b78c3727062f5c14a822d0c8e099aa5bd47916c2064c3b594eb01fa0dbc37d94b70a5e186c1cc86e30dca15cc09b8c6f10aa143c4118411087953b61e692aea96316fc9a8440d8f8a103407e836f08c631d46228c5129da31f41c98395293a30dc5b0829517ae0e9431680b126c2423c0e8822b27e605a4a7a94f10dc61ba4a5854f58f8a118c63a94f383261dac2ba54f198560dbc42b8853107e1fbca68835329df319c09387d98ad21f62a76c7c508c631d40c980fd06de1bec297949128f22d841cc94b7052a04dc37186e517ae31bc31680b1211e194c0b4850ea8f3028c07e482190422162a29c0f501e200aa3e2cc7928a603f463c94790f8952b641f84d68f8b03f4a568c7906de1da43e2839516c21864628862129d91f1663c8769295a0dbc63e86170f8a53b63218885110e20c440393c302e2207e2738c67188a207c62847c58f8a31e2a75c16901f9531627b8c6ea95b31e407e836f18ea1d9ca6294eb072a2d840c982a3295a4f0aa75cc7d18ea31e407e836f0a5e064ca489479854652faa39c6ef28f103f6a5980fd18ea51cc3798c78a9c7011c1ec5473a8e62d8430c8a6506de314431082a30ed2530aa4fc12d0a2614fc0aa8c6f0f2e211ca6b40fda97a29940c8947316c203f4206836f29c631e43b783970ed614c4a4f8573052a215c42a885f17ae20fc3cc88070c5a05640aa932501ba05cc097832518de02040929391020e1ab463384d7188a0f8c62854e3a8e62d8415194e2a9d30a2c148862f049951e62248411082631bc29f9478a9cf0554a72c79910aa15baa71d49f14c953860d794878f622052a39d473290e1bcc63a5487a966521aa6fc1830249537627686a6a9af1ba420984fea90f03f41c88c3714ca14c43b5948714c951ce53294d718ea51cca6b8c7514ca03f42b28c790ed20e4461b812d081a267c4ce94dd053a2f5c05883a5031e0dbc04080a1013a09b40aa934505161e640e987ff29aa0ecc06483250249537661b812d031e0dbca5294db900a1e7c0aa54d798f2531463c80fd072230dc532853129ad5366055844aa9af1da4a43c12d031e0dbca4340fd81fa0e7aa69c6f90a2153162308c4481fb531463a94bd298a03f463c839b28fe534c5eb54d58142027401554d3988a31445328c7d18ea14cc0c8875d0ae6214c414862701561124225841108260f8c6378c670df2050c288850f08eb11d42ac54d187c61adca67c0ff09ad03f65328c7d298a03f463a430d820a0c7a07ec5330eba0644206836f08be185c2b9885710aa1f9c445870f0e5e1b8c37286e718de30dc2b381430742533c5eb823d01620db414582a9037e074461580fd06195316a6286f388c6193215fc6f302760afc1b654cf8c460a74a6154cd8162532e11e908ea98b31e41cf8c7d29662994a628c510c2e1d6c206836f0c42530c14e94c997ae531e04093a8a98b31f453294b30736185c3ad840d06de3144310948118de1be40a194c3053a2f5c058823d05160db42bb81d1271e1432a61d4a5298351ec32154818c2e1d6c29d812f0dca104c38794a909fd51e60a1850e91571e844554647a3c64e0c327825b0c5209248a4440da9825204a3c8c7515da0dbc2068a65072a2d843b58193053e528a206d4c10c8e52043b7840d28f231d4576836f032214c43b594910ae6080442f880726495306a3c8c75297b116c62240fd81fa0632a40d48128f231d463e8aed06de52f2a5fc0a316c152f6297940f2913028ca445481a8f231d463e8a65073e0e6c299836f28f231d45769481281d52ee02d81e4a96f1d74297861b285750ac2b954798c8e1ddc20694b328f2118ca5b54798c8e1ddca3c8aeca96f311457694b71ef613b403e8c5d29730f641e691bca96f082c8f054b58a9615f2a59cc45089e3142a58cc6f295f04e428754998dca13fa323c6470eae31e4576836f293231d422f8779054a527c5328193072a0ed45b094ad9006186444094ab8f8a190aa4ccaed18f2191c3b882a518fa52aca4c857909da317429a91dea9330a941b79498a957514c63c54a98ff622a2a29c45d18894faea298642a797050c37c850e8c8f31e4576836f188a191c15293cb14ca527463a854b293215f29e5caed18f20a9462285ef08ba0dbc3b494a51006220432287c58c423142323caed18f231142f7845d18fa) (q (ReplayFast.packedGroup 6 0x3412a8cc5eb1655545e08884de98fb1b9463e55158d661b42a88c0d701a60632550c52f0a62145c550550f801e0064052550d874204dc0c65501826e0daaa78d32f2a3531d607f8c74a9df1fc43ff54c9a98611343e694c91a06117466554c988be116c66754c5811e092aa61c44d0c9952fe1c99516a97304dc7f254b59fca52ce33486a6a95b04bc29093cc8feb04b4374851b06a61fd40aa54a590ce5462a4fc1372a59527607f86b702f21fa41845497816a0774148549181e603e4015542ba85604f416041cf80a2073aa44c0f702d550ae9c7942b058552162c693e0a8e7064422f94bca8b71b94387542b8ce214329b5c74126d60c7a9fdc10906354e564178858a3af0aac9ca5199819a0b02458d469284e1c323f5c7eb116131f63ae942a98f30f241e3850a98eb1adc1844c5d8d12038c8344c45a95a20b261bc13d03192d8607181588feb1e7c3fa423f847e423a431c77f10c52bb60e8828d05161d240c1832081fb52cc07e4a658e8e1c924cfc16126b126760be80be83ab01041ec40fd83aa299407e948915da028c5b08295299121ee0c9949081fb29940ea80fd133e26747198e31235a31145b0838706e631f461b81370dde0da49fa809b013e21ec12580b1017e06349fd80d1005531160518a6583aa29943268c7894cb516ca3991d703aa02845328c750ee215f42a48c5d03aa52e46224a65a332027405091d714ca03f41ba8c370dde07547188e33133e2674298876b273e477c1929345290a02fc09284bd02fa4c9c0668368a90b02740509345016e01e4a93818ca8f34e948de5473a8e62d82a3bc5c1276d51ce53281d501fa0e148d651d794ca31f48eb8c7903aa19328ebd1d728b70754152829d29922bb28ebc1d501fa0e248d6519983aa03f48d64f61907e215a637cfc91ea607cc7b04c6790922152628d4db076930ae3cf880497af521c1e9487b8b164f548f1826521411f363b894b484fb1dbc9c141d5933e26743e6846318ea311462881d50ed6064c13e8b61052a0a7c5eb8aed074a02c49b081d303a230ac43d8a650136027c9d98c6729a220ee41d88530ae921ee3e681d504fa2d8414a8bd701624d8414f8aed03a230ac1d2846318ea064c3b58c51188a14c41c2857310ae215441f879929a253bc0aa427d814609f2419c10709bd09f63e6846318ea064c3b58a650a6215cc42987ef04fa2f5c31680b128fe423c61b822b025a0dd41a986e718fa207e3b7945484fb1f342318c750ed6064c53285310ae621543cc885310523144622899f133a189c0559507089631bc1f1856718ce02e4050809d29ea043c61b83a12a5d07563e6846318ea064c3e6846318ea03f43b5899f133a207c5b0883314ca21ec1c3837318fa30dc09b8fe50dde4fd4329827d048a02c49b081d515da027c8eb8c2b068a4e3c1968511233a4e7ca629198a3af077415c802a8cdb016c01541d58f9a03f440f827d01624d843168b6108c631d44198a6510f60e1c63e8373186e04dc9fa86530dde3f941d0876f18a207540e8938f0a2231bc2098e2f031a1d54083866d0d8909f607e8b610f9a118c63a883314ca21ec1c38c7d06e630dc09b93f504561dbc3b58c5117ae189c055827d0f965434443c85b0ae521ee3e68c4508c6527463a48338a620e14a48481faa4a1f342318c7501fa1dac62885310ae65244429838906ea1f1c4148c7d186e51fc5eb80ab2a0e5404637822b02864fd23e6cc790f9a0a8c5b080a314ca063c63c87cd053a2f5c05882a316c2525ca3b8aed18a203f44cf899d2a52299463c829d17ae0a8c5b0876906ea207c43d8c7d0ee2527c07e8833252d21ee1ba86e70a761c3c455952a903f31e407e863d0c2e31f43b8949f10664a523e6cc790ed2314431087cd031e299440f882910f6190c30c94be903f05c463c881f292d1f3663c8769292e3144310856501fa267c4ce87cd17ae0e9405891d716c21864a87864318fa221c3b8880727860e141b98a65186e544409b86ef031a0da40b5809b013e545439151d7aa4a1f345eb8c790ed2525c6288c4501fa516c57685ef290a221c40393c329e20dd463e8c37047a4fd40a1813f18de108420991d6a8b71f345eb8c790ed2525c628862101fa516c32194c3110a0dd41c4879f186e31f4a95823d0a4a4fd40a18c6ea8b703f430b8c7d0ee220cca9587990ffe4f0c1ba8c370dde15dc392483381fa144c29294788f9b31e43b4949718a23114a2d88330f9a5492a2dc0ab18f21da431080fd16c21864a87864318fa221443d88310f8e516a419c0ab0c4220144018831110202f422584490c86191420184310aee3df23e6d49718a202ac63c87690c4252941db94f106ea31f461b9473106620a43e6887b2a3d54be0a1818ca92f31e4a4b82a316c25494a4b8c79053a2f5c1518b61054a2bb463a81930ece14c42b988550f3254aaa96c23d27e954ae05880fd133e2674a7a9529986e533411e874305160dac0e9952782765352a90c09f276552ae1158267825a099aa4bcc75032631e463a952114ca1d9c07e952716c21864a878c7d295603f44cf899d110a221c42d88070ae6525c28b837318de026c04f80b9186e159c09c93430dda0e840c68369268e4e3aa93cc7918ea5484a92c0a314c9548e09981350055547ea8f8644aa431d9c29885732922214c42c83750712) (ReplayFast.packedGroup 6 0x183c1288e2d835a1ea4716877f2b7318f42fb55b587420e947678ee71b7a3cb401c84092b6a38542178ef92b0b0244ac255b7902a1e3403955b580a6096c9c355b38f1601caacec5cd077a56e276ec2fd2b32519c2d485c30b7e0e941d1858903c607ac0f4805b0742162c00c824f0b1a006c16495b3001e0f64ada959d1dc612e4acd8edd084a10c476955b59b6e3ca47928e0f0956130412d8f0d113a35f2acec3a1074a093cace8d8b1c2a37d470884c1097200c4ada82db1aae382c42e82ff117156762e683bd033256dc6de8db91b2656d4260860310c2353cace888905ba22e2adbc1990b9a0ef401895b71cda3cb4255860304b63c540d686612a5956de0cc85cd077a56d4adb82db10ba1e9cadcc8610c0a180c2118ef4ab6f56d40cc8e69098212e43018d5b1cc621841788889117156d632c86570956397aad9cd4b1a8e34cc6a28d151a3a348c30183bd0b9a065412d865905b621843d381aaab6353ec2fb55af8c062182ad6c79301d94efe10b93beab57004c9a855a98ef61e9c0d755a79086135aad2c595059153f62d894fd10b9568e6db82171d1505e62b180ab02f156861238df4ab3f09246fa557b81860b64abd559d897236caacdc74702fe12ac25c850cab330e8c1d295978bbe019c0f45595806a0b94abd559387460e9420f84212b23164c00c81e8ab1f12349a8558d84e20292ac5c501083d562602e83f6aaf316fc1eb4def8c7a18726f5d3d9036113162df84c507ad379e1d083a31bab036433982c89ba30e841d2957c9b9301342e193509b8b09541a48b829b0f0cbc075944d0d1d354e0b1839685fb0e843a8873f05fa354c6f58d871ba237246e282631bce192c31e8b5f186a028c1ba8a629b0f55e46c38dd50e8e0e8439f826f27c20e5c2e08de382d21c7a6ead5791b0e0e8413783989b930e841d182ef05aa37bc6e48dc18cd20b0a17ecdeb05fa37546f783a3074246646e487470e7e37046e8872105ae1c145338ddb86ea30e26e0c2fd074255e46c3826f072d0bf66ea83a3074246646e495791b0e01243a3873f074a0bf49a5858b049237ac6e08de302ce1c7c1cc42fd9bd60e8c1d091991b9237546ed8dc105fa55e46c381b327c2378e6f7874707421cfc6e8872105ae1c141a48c389bb737bcabc8d870e8e1d4439f83a504d237146f587211ba20b5c3828bd9053a192c63d4dd59bd655e46c385c105fa132c6ea8439085e378c6ed84c92b0e1a9c2cd93a6ab0f02041a18226ab0b183c1275583891a0f5a3edc7db035d56060b29326aaff29541bb8a66aaf30bf40d29579044555f60478246aaf703ac9b1885caaf3020417e55778806173402983eeaaeb16fc1ee5573806a3462ab5c0810249558e1fd85cd27dd51265e6829d188537362df84bf07b934669ec81ae8fb71a3c17fc8790f590bf617f8d872ad60e8c17e8adb074a346217fc2fd07460e94a24956d1b924f7c6ea82fd1bde37346a982ff006e1284ab18659056a1f6cab7c79301d555b61d083a305860b04ab4c58d002606eaab1d56305ba37226e6cdef07420e8c8cc95731b920b446e69459aae20d12a24d56d15b63466ab48bc8907701049a642ff87420e8c06080c30582372217ec2fd064a55dc6c395750d8e55bc090812309d2354c6f38d19006a16c4105936715ca1adc07f953528b2135a17ed5750e7e1d343708dcd2aee361c17e82011b890bf66e683a3074251248cc8dc905fe0bf4ab79575023e13a42788de71a322b945748adf03261dac201840b1076135aa24d56f1b9a55dc6c39575030a354c09284e909de13c46f3820915ca2b8c57486b701fe01f4a2494b11ba9512624e8497289244caabbd575030a55dca3285c1037600fc36e8124aaef4f7c6ea95752ade37bcab98d53094255dc6f3812309de34642048c3aaaef55d439f874d0dc155d6ab783a301fa0d141978dccaae737bc1d18de72ae203f41a286cb1b9955c639f874d02421b82ab5d5631b920e8cab5556faac637241d1956f1b0e55ae16682db1b9a55ac6f7556faac63724ab68def05ba0b446a981211b9955b6ab18dc9074651946a982cf1b9a55ae36e8344aad30a646e25567807e55962e081baaac70e841d182c3058246642c686690026354c0dd8def05e2361aab0c3a3074a557e02d81e0aabb0e0c9e4555b8dce219aaacc37701fe1adc155832706124f243f187fcaaaf295c623837d185d521ea4381ac890316541fa8480851b06840cf828c8903120426f555588d2104c28e92f0aa071dcc32546718ce2540aaa9c6b505560cac183470f8dce1c3aaa8d02724b60bc485f423f8056511411f41a9806a06a2aa7c5bf28cd55363bb84630af9552e35986ccaa93507436b550581565412aa3c7392a8b1d24325554380e6227c0d7554182861be428648b18eba22c2a9fc0ad015e00aa09ac135026654f603e8079005554ee09686e706a154e61c893f48d831b0419155378a2e104c22892ecaa6b1adc07f830aaa6714cc0aa55318fce1fcaa97d0d51f56080c8da47f18fe222b2a96c7b10f4954ae8e683fd238554a610390a4a84f509c3885527aa4e54a48618203234154a6108820b2131549e7b98f99040a3d2aa92d51100554e5e04781a1272d546e04780a4a783546c9e08bbc8a43149c2908ceaaa3f0644097851b2917522ca3447f583221fd2a8dd3c10c36)))) (q (q (ReplayFast.packedGroup 6 0x3b7430895930b6216bc6cf55939d8e16f46db46119dba184417e4841905e2102a2cc3a1074603341644c91865a32429bec0c301d53c0e2508ff49dcf00e49be81ae9c53014c7144ee39a961b2c6934ed98dc238b636580fc9c53082caa14da387420d246174d53ab6e0f4a69bc0cf096e4ff2309c3a328b1184669b86112bae184c6a98db705b6399a6a9d5d70cee56641d18d531b4636e46c983fb0cb20b4416e8ed91b2e353c68a8ee703d651626a9d5d72b320e8c1d282db0072394c73483fb2bb207840f595db035a098470c46139b3e0b6c72746119a6e56643088eb31d8e367c76585cd0c2634bc201820b006256840d74613ab323acc2e69561043607ac7128e7504c218f436581ab29f617d2308cd372b32354c32c8e2d0c26368c7718611041638a2308d5991dc610bcae986110c0656f470046139c5a184c6dc80391e06351cab0821b03d63a340d786cb26fb1ea43bf95629e0700e41fd85cd0cb2066c1dd8053041656fcae3877d10c20f4c1f6849b092a105478e8f111dea1404ac946139c5a0fec32c83a3074a184c76c8d151dce07ac0f095b503c53b9e2e6819b077610bc6d395bd1b16180cae487a29db319dc3a8873f0e9a558410d864b1b1e365c370863d0d96333a309c65907420e8c1d2861303d6082c0f081e32ac2574c00c85930c06093c68e4d539a6e566476c8ee11b6e399c01c8de71dce3c340f58495035e1ebc40983d307fa0fe46a98d449db30eecacc8f031b46394c77181950072379c7738ed903d6195c24a81af0f4e1ebc3d6881310f2229434895d10c2a2182781c3fb2b3e379c77381eb1e0636e47888039092a2f5e5eb81ae9e073b9c0f58de707f617341dd83a107460e943098daf0cae125478181e90b2616541648021019a093c6a78d8b006e0664301940507a53c0e1dd83a107460e9400c801b00b60b2468a859b114a093c4058d8b03325672773c3a107460e940f081e300365692309c039032a0fec2e683bb035e4df43d787a910261dfc1e995630bee19ec30988609a6f34dc78195cb1dcd56863d4877f0bee18f4712559fab320e8c1d28e4f1ca6364c73480392bb207840f595db10b93b9eacc83a107460e9477395cd2bae364c73480392b42164caec81e103d6576c0d6825104b6567aaedc1eb0b9a1ea43bf85f70c7a3862aecd5a10b2600e41d083a50032016c1278d231bea082cadd825b0359568601c83a107460e940f181e903d6006402d8d232b7606b4128825b2b41575e1d083a3074a573e16182c10b2a006c0f44ee787420e8c77355cd87420e8cae655cb87420e8cae595cd9d9e370472755cbab320e841d183fb1dcf394c6e08ee69e070e841d18f291b82399a69bcd371d8e38b67168f031a8956c607d83950d514e1e047824e9e07566477083fd00a636dc01c8f251c7a080c13093869da7164c9d34e2d9e4a10d46a9c0bd1e0534de1d183a51aa65734ae88d371d9e34bc76595610436016c0f58e251cea07a4130863d059a16242ca81ab0f521dfc2fa86c70d4e12342618d671a8300d4abd4d37ab320e8c1d280391a6e351c7968ee32ac2086c02d83fb03d63a340f482cd0b12165442e87af0f52204c3bf83d32ac6123436386a69a6f00e4ae89599085e1844ade8d370bfe180cae78d1d2ac2086c6f98df70c7a0b3470083fb03d656c40d84d37885e1844ae986550cc23502308c0392ba2566469b8ed30c2255841fd81eb1c5935061d183a52b9607ac0f081e32ac200642c98d3d084a140421c8d40ab9756f401c959907460e94aeb8d331a3a34f41fd825b035a1ebc40983d308721234ae58d40abaf00e4ae8959907460e9402d81e90b12164cae781ad0f561ea443a877f2bae18f471a84392b1638e2aebc5f70bea18741fd86c70df63b9c76c84ad0d41575673c8e1b07f656e2ae9c42f00720eecae8819b07421e943d895d303d621740d682cd04a2096c30893f31bee086c68e55d387460e940f081e32ac200642c984231a6d5746acc83a3074a171c2e681e900b634ca308c74707421d441d183a504a2573c2c9861103d2006412355cf87420e94128826104b609246f955cd9aa656641d183a51b3e34546d18dbd1b720fecab0805b0b9a07ac6c781e90c7a16542fb886d2b9a10bc6d355cd8776066cade8d8b0c0657344304d5387460e946a981eb041607840f18d9f1b7256d600c8593085e108c6d34d53ab3256d46a98eb31b463b8c714ce29085e3b4a714c40900725664ade8e0104b606b43d787a90f161dfcae7863d1c51573e1d183a50bee171c0f4804f00e5354e6a98d9f1b7210bc6d385cd077a066cade8d8b0c0657243d186552b9b19846d783a3074a10e46d984b12b9714040488489084a006c2c981e8ab9300cc20180532b6556ee01995c29aa7100c02980312b764e141d0885d035a0b6416982511ace354c74a55c78062100cae2c0532b6d56ee018840300a60ef4add95c1ab6e2292addc0310806014c1d0848d2b765704ae1885d035a0b64169825104b6355c6a98df8ab87100c0299384ab8300c42018053270a0e8442e81ad05b20b4c1288d7f1aa63aaaadfc0310806014c3c38072ab7717341de819b07420e8c1d295bb1ba2023c128824f035a17fc2c9859b0f4e07a43be886100360fbc33084cf27fa3c42adec3a1074a5612addc42f011e0e841d2824f048e) (ReplayFast.packedGroup 6 0x355c291827504a62d12741c3a10732028c1cd4d53874e358a68ec02d1a7a07bcacc80391a3a379c1d083a305ca06bc3d787931aa63a0c24b94ea9d0700b401c81ef05ca06bc3d7878b2b3e1eac3e8881307a600b40f78e83005a166c3348ee31e0e390c70a845d04ea094c1534d538942379c6a98f0c9d070e841d182c29a7b5664ac995a50072379c01695c11d0656fc17881af0f5e1e2cae3959f1a7956feada8039005a352c0288e432b7e3cb2741d5c10072379c1d083a302463a0cae38dc11d21571e17895a1035d57066af95c102463442ae0cd59007200b40288d7f2b7f098417e81acab6b0e841d18dc0ab4b00b40f881ed1a3e048c70d5599ab2656646b355a383da3892ad0c499018a4f62acfc05100d94dbe24c865726dd566671282a91bce3afcacc8251113a567615495ccab3337446fe8253113a5732ac9c3a10746466211ac1c9046a21829fbc1af1de307b40f78e1a9dc70e841d293869a3b0e841d191991a39381e365868e9a3b3b8c6f383a1074634746ba8e07092a3bc2703c039077600b40f98e071a22014420495c09c0f0e841d18e071de337046c14e079bce35d432b885d0246351242ec039005a07cc42e87ad10f21a3c36581231abd34767718039077600b40f98de707420e8c9fb885d0f5e1eb43c9881310f2347425088a51aa634f409180eb1d06030436582c90caa1a3a68ec039005a07cc42e87af10263bc468e83a107460e94047824f0b360b0a68ec3bb1bce382424b88a507a6347420280bd1c0d3bc601c802d03e63bc442e54eb9b823c52778c02d0b9e0e841d18ef105853c1e6a580bd1e0d3bc632a86691de14fde7718039005a173c1d083a3074a0bc416082c3004219542cd8669049e385477888091c853bc61dd802d032e1e9c43086031e593b8e15483a107463b8c8cc95cd05e2359a771cde71d7e0f0401685cf03e6065c1d083a3074a0b048cc82c30042359c32a859b006a093c42e8dfd0f4e21843018eca9dc309d47124edd8b9a18ec76e4e538b9a394a76ec3ff0bed3a66130825b1be539e603893f70bed394e1ff8e0f8c8217da6d1c5cd0bed354e06280ea9a8b0b9c1788d5e9a6736cc21c8db885fb0bf43d747898f120f4a3a6cd9b074e363a308c4bd01f50bf63c5806c856300cc6a9402d9dba0bf4acc83a3074a1844ac9959f1a8a00b41288da30e9a07ac10b8e751a4e39e4aeb83bb1a6617340298e4703363a643be83ef099e0ac42ff85930b3621840f486590cc2006c7488e831a6f12b49fe42b1ab3239e469380530efa0fbc267819b1cea00cc1dd83a3074a394c74882b1010600643bd81e9018e16547418d370186357a158c7bd03360e841d2824f1c1e108c6fb88611cfa02249f182b10ef5394eacc8e791a4e014c3be83ef033639d401983bb0cb2394c6af88611c1e133c0cd8d272b3239e40298e7500660eec1d183a50106006401081e90b2a1dec0638e83095e4ff274cc86d1dc1394e32c819b0776030c25083d3101621843bd80831c1f0e841d2824f1bee18142118e7c9c0320643d147c38c0a1f0c9f14da3833e0e8c1d294512b32564c6a28e0f1a6600b4aeb8e011a4609bc1358d1d1b4634aa700c02d2bae5664ac98d451c1e34cc7718e5304de09ac7008da31d313b8e01695d71dc6386413783a71c953b8e70780332b3e5664ac98d451a6607ac0168ee307a6123402985cd03660eec0cd826f04d653ac03887870f1a3bc443986a70d8e4fbaa75d3670d963abc6d18e149de317343be83ed07460e942ca86550b3607a443093a700321054ace8e049dc700ccae24e0f805a3514ac995991d6634bc20195d71c9e09bc1358e951b4637f23a6c19f07460e94a28402d9a8a567cac995992b223bc40f582171c1e3acc697805308063b8c438878b0e9a00b4039474d9bfa389473a87510e7e1d340de8ecf0dc21b2c765864b0c7a095c5e14ee3ab323accac98d2f0806173471281eb2b3e17dc31e8eca9c1f5664ac98d331c1e3bc410b8ee3006607ac1d183a500e6013c0f494598b124f52778c3a3074a07840078ef09dc73b8ca1ac5c127a93b8eac98d27030a1cfc3a686e11a963b8ca7594592b265744acc8d331de207ac9f7887110260f4c2509434a8b3564c0168037286b34449a5858d28b203f41688d229de30e8c1d2943503c534ce1fd84091a65383e3c688732b26383c0168033006e5744688935b1a4e06f477193ef041e347a707c78d10e620541e995a1091a564cacc818507460e942c485c103c607a40f58217036a006c77081251c1e03ea770ce8d1cf21734aea4e0f830a04940b28ee10872383c71c4ee19e5a126c78e4e0f887218f479086cb0bf93516acf95932b320e8c1d28ec71dc2351401983fd1c1e3bc43c695a1102a16242e083d303c63ca424d84a1092a085c0da8f191afa3c34ad193489de3566477095931a8a0ff4029803307460e9477885892b4a078a778d5991dc2564c6a283fd00a600cc77895a583d601caad0d5931de2085cad0934aab4706140b28124ab430614a754ef187460e940f08ed3801e06e2707cf251d8e568470795991dc2564c6a283fd034a0e8c1d2842f1de209bc7698ea903c6568caeb8da31ccd5686ade8ef1085e3c92ac8c3a107460e941249591048d567eacf8ec70b6a3c92acfc5ab0b5e3b2a6d1c2cb1b45564e10c95608c23)) (q (ReplayFast.packedGroup 6 0xe942178e6905b2030c69e822d179e071e2de80390776065c0e081c72b5108b61d083a3074a31fc5ed822d16d508d611a85bd00720eec72b8d6f05b23bd412d865e846b09e46bf8e690b7a00e416c82350362354e1298e3e846b0eec11a4d3d8b7a00e41dd87f984a2197a13cc25b0ff2356c69e87a7106a10e46bc81690e3a155c27a85011aea031e06382789a7b16f401c802d035a22e60f98d7c8ff3096c2de803907760e3432e82d90cbf06c411ac2350f4d197621c8e62871b0e840b4871d07350ace0b4871d0aae156427a85010566031413c85771cb50ace2bb8efc84f3198423940878e9a1a340438e4b1d2a358c1dd80390b7a0b640e487a71d5609e42178e9d2b7a08d46fc42799ac6125c750849d1d4a3aac21780911d3908d6016819707420e8c1d28c2318622f3c1578234839300b40d781ed1c3d021e3a6868d1172359c3468e4f05a600b41d083a5010e37f41a48ee11795021e061803505a656f47718eb71d9617fc2c5859b077e16dc69987a70f621f540e486fb010d07260168197074a1aa476786590e0a1e9415a81c917b1021e01a82d31a1a16dc1328d330f4e1eb43d587bd0faa1fe443a80871bfa3b8c2ff8e250c3a18f47634087818600b41a48603046e08ec15b838d0566187413d8279010e197432f876902960c049f4400980120ada699c02d035e06c40f6825104b237446f94d2384ea356245cc3a11172348c6ad82d318620d246994d238b7a00e41d082eb18620dcc1ba81b10f5e1e4c07748b98b7a00e401683a31172356c1758497094212747368d531c8e34f436e8259068a06c409181eb0f5e348c733878b00a210240394d539ab60bac2de8039005a07bc0d787af0f1639a41e684351cb602f4691805100e522e62de8039005a0e841d182d3117234cc06184970942127469e82fb03de30740d783751a8f1ebc3c980e49a7b351c2178f2d1d1a3c4470886670dba34f47714d479a8e56f47718ef91cfa162c2cd8d4f8dba1a9a6a3ce151c1237dc7058e050cce562c36e8d3d8b161a9a699cd57134756f46b7842f1afd22e6169834907420f3461747a3900e226a3a6c68d1b261e8c3a68d4f1b360b546cf802d07420e9445c8d8b0692268a3a6c68d1b3e1d340908d969347268c5e548b9ab7a369c2178db88f471a346cf8d930e9a365c45c8daf0cc21e8c1d08db90242353c6998d47073534ce6dc85b50df634cc6de82dd1a7a1a4245cc74707421cfc45c8d4f0086058c067839b01f612dc259871e91731e8c45c4d33874234ca6a3c169087236ca45cc3a1117236f4699cd47073605a46994d478e3a34ca45cc2dd0cb236e469e88b91b6610bc6d38091812214042104d3d806e030cab7888c8f471e8c6d7848d074234f46d9816907361c746de84a11a9e033c99347a3892e04846a7474d87421e8c6a3874d1aa636bc24b8d4f02c60e6a6a9c74d1a8e0e8469e839b02d236ca6a3c74d1b26351c6d7802d05f60e841d183a51a7a36cc38e81691b7a0e5c168826d1792268c6c54d3d893a353c0218d3c9a8f12542478dbd0e3a36ca6a2c3a1074630741ba8a529a7b058c9a44b4589ee11ca3d1cd93168a353c3d1802d05f60e841d183a505960b446cd8dbd02c60e6c1cb826d1b16363c13a8bdb066a1a6c5f047a38f4600b417d8dab064a00b40df83a3017a363c10f81f515b52d1606e8325030a2d1405e81249a3b072c2c282b4968b36ac3d1c4351b711a365a28d1d0d1a379c6d78d9f07420e8c1d282c123320b0c06080211a9e19542cd824f0f46362a41bcde3072d1e8e6dc8603106e0eec01681970f46173c6db4837892e20dc23984f5085e107c6d349a384ea363a346cd1d1bce00b40cb83a107460e94ac995b51a7a0b04161956d004219542cd858d049e1a34ace8d831e2a38541dd93e1092e180c7578e43074e3a4410e8d4b1a8e3ca2346c3a107460b0c2c693e12b2656d469e83a307420b0c2c6859b074a0b04010824f1aa6370432a80c11a3a379c3a3873f0e421a346fe8e091a8a37e2346c2e9005a180c34687051d2a268c13a8e1e9347128401b82e907460e946c38bc88d1b00b40cb83a3074a2f6461689a303920cbc43088890d19370601687470e7e0e946ab93e10e42358c6ac82e31c69354e1d083a305820b0c2c6859b074a00841278d3d2b6a564c01687470ea21cfc6a98d5727c21c846b18d591afa192c38282750c7a30626a9c3a107460b04161858d0b360e94010824f0caa0304ab68d3d2b6a34746f3802d0e8e1cfc6a98dfd27c21c8474a8dc11c4938d6382827517b1354e01687470e7e0e949f087211aa638d47508e091b8309d4177870517b1354e25083bb005a065c3a3873f0e4235147388df9043a180c6958ea91a8f22942e794049a8b128401b83a105de1c149b78c39111a0dd4ad64d3dab6a3cb4ac98ecb1afe128469e8e8d07420e8c161858d27c23aac1d38e3e9a7b0eec01683a107460b0cab6859b03d608747718d471e4a38fc7088051114a173c13a880b269e073268ecd1d0b7216cc7654d1d87420e8cace85b51b823cb25a2c2a9168a16f42dd95cc968b566401c95931bce00b41d08d3d064a07bc68e8d752b6a360c6a284950cae06bc3d687ab1ab221e43e886910df6354c5a2839d04a209b46ab8d7f04ea185c1534b45805a1d1c0bf83a5014605a46e8850d1af2) (q (ReplayFast.packedGroup 6 0x6fc42d87e306161ede0b785748f6b1da41d8478587e60fc400785892699033e067848a8e9b15a42b3874c8f07199ca00474d819e1212380c3c927791bf602e83f28d371be40a1836a8cbf067c0ce82208cbb157429586830ae2174ea0e86d08ba31dbc9bd4581867a0c82280d5111a6d103610895b887db0d1c126405580aa07321c6c38d05b60b74798438d9e660bc47a4434d868e0e6a181c6ed0a110c06125859303c90ace3078424855f18d42bb8464855b1b7c3aa427982360632120c54f0272156211ac1390a2108be2e6840300a60fb20e5c30f03cd072618782c4838f025c04c836a838b1b0ca8b41c38032108a0a5c03903610526120813f06c9031e0e682a70fa21eda054c04301f6024601080a4810f1d343468087038602440548149018e0b4c16c8d62818f05242de8039091a052c6b181c901861e9c3d788350f2603b424684ad09763a840638ea4829705242de8039091a34cc3d7879326fa00b41d083a5039505262de80391ab6392c1758d330f5e1e4c159814d060502a62de803904f202a47258d330f5e1e4c7258d5b091a03ac0778d5b018a397c0a682ae815316f401c848d005a0e841d281c51b063abc68780c31a661ebc3c9881301da0f4c0a3814d029605246a28f2106020dd45e58389038e30e405485490f0a30cc42f845b0add071601683a1074a07146b181cb9346355c1a48d23179507162de8039018607149ec81c8838b030c32c85bd007234cc3d387af0f5a1f543c98879056e21341be86908123070c043874d0d1a0714048827906de00e424683a1045a0ab43d787930396144c0b4839b0a92150c11782350ff235fa11ac02d086a08d417d87f91abd08d601683a107460e9460e8a531792309c612887b04ea1fd2117c02d037e0e946fa8e471cd238640f7843504ea2b1c72d80bd043d072e3a383a10e7e08bc38f839b028e08d4076409181220e340e5409181220e341174091855a02447348439060712ec73142b3891a03b406284ad1cbd0ab62de803927ee00b2048c0c300720242063c525018d07163a681c3010e1a3411683250b7a00e41dd848d005a065c0e282790566356c6858d571afe360c12d86030cb206c415687a70f5a218443c85d30ba21a4434786fd0e02219c44886d48567071413c822d091a0acc2de803906060d343fc81b0869b08b46a98e10860708b42de80390ff23a640d842b384f200e401681971bea39a4736825b1106568472f8439055f12a4731427984f2356c1788e6c838b0e340e281cb839635fc16c8e68839708bc16c865c838b16f401c81cb0f5e1e4c11781c5046b030c32e8e68845f08bc6bc41cb87420e8c0d881af04a207ac1cc869b0689071624680ea8387021c246874d0d1a393c6b3803505b2030c0e1822d1bfa0714765825b1bd5070e7278d6705b200d474a81c31a6607162db8eca8387393c6b380c305b200d4048c48d27b1021e3a6868d005a021c0488e4f1ace08b401a82d9018637f40e181cb1dc20712119c5bb0cb206bc15a87d50f4d072ead1802c838b07143d381af0b0215fc15a87b5039507169a787d51a39070e3a681c5045a37f43468e4f05b200d4686802d032e0e841d183a505f60c0c73a81c304663b3c36e895717960d1407e834d055e07ac3b28ecb0da216dc3018891035e219c3d385d110c108ce016822d1bfa065c24c849f1d7e3b0c0b4823304a2220c7658e250f4e180c0f687bd269e225c11c8eb7000a562c28081cd0b36120c2ea84d91d6508ce1d08396838b070c3468e4f05b20e945e741c3845a37f4770802c8123021c3a6868d0121039636e93d28123070c0488d5b093a1284731838d1cd902460e181c501ca024424e8d7c8123070c0e280e504663c64250849701860b640e285bd00720eec0168197046a06bc3d3838d1e2a0acc0918d4b00a21dec04480911df10ace01683a3074a3a4417d8bc904ea390a11ac02d03da0e347214233805a35e41c68d83117212546ba802d0466171c2ea8d6b09b20fc2072c02d03e6173c072822f1af208cc1c68d82846716f401c83bb005a065c32c82db092a06bc6ba87a710c217fc302958b1add08be21c8d7e81cb00b40f985bd00720b64061849d094206bc3d78793045e051c072422f805a07cc2de8039035e1eac43a87a7269e1ef43d883bb074208bc1cb4231831e3142117c02d0b9e065c128822f1e5a390c30182750f4a08dc15781ca845f0e841c6839b1e3a38e437d86031bdd07161168d57093a1284705838d1c29070e1168039005a070c6fa8d57038a08b46fa82d9045e0e945e78b57052a37ca117c22d1bea030c16c85bd00720dbc0168251036238443d387af0f5a1f5441a879310f203b42178439086a3814705822f05663852117c659056a0adc348868f05f60c0c20687010daa22543f9422d84da37420e1c1c3005a08d46ad8e6d05e20e9470c8275179d07160f9957a838708d41198279038608d413c85bd00720eec32f82531c85070e06185bd00720eec016819707420e9432c87f9110606bc128822d038607140e08be3045e08c43c147f981864f62119c2790b7a00e41dd87f917b608ca156c5bd007200b40f994e110b908ce116802d07420e945bd8b41055a08cc0e3485d8b7a0eec452885d1a2109e616d82d91b0508d611a8279071a10b46bc4bdb84b635fa13cc089005a) (ReplayFast.packedGroup 6 0x374e74d943f1ba534d60b28550911b3954a1f8dca8677223472d833a8fdb15a46f0943f1db50cee73185cf0b9a38e44468e47042634d42bf87450e7a12d467f8de3019a4cfc261804300620be407d81af02c605943d687ed06761b1c39286a49cc7173c2e68e390e7a1d2c72fced91b4d396e06e9408911b34d45f185cd1a3a3b6c08f8d551cbe396c06285cf1c7215fc07587910f261eb4408888d1cc6369c7348db307a617a40d78de30102559a734c4bf1aa5398e2bf85851c0d354e39e874b2aea354a72fc5cd0b9e123424b84991b6655d46d34e5b9cb600d46f14e5b896a00dc1ed8db29a6b173c2e685c7030e1d2c18f8e5b1aaa398c6ec8e5f006a00bc6f18d351ccf0864a014e638b8e395a72fce5b1aaa061c3a5831f0b9a173c2e3873d281234746ec8e55280607ac10c8de32af61234a1286e10f0655d476d84971b65396e0c3874b063e173c2e68e390afe171c06e87091bc6082408f8e47006206bc3d7878b1cae376472d840b1c75396e039804f0452079a72bc56907e1391e2b48d35287e346a71dcd791dad38e62b48e7b287e373a71ac21b280538be0f9820b1a35388e01c8bd69c27048467f4de38ad2378a707c19904aa09d444b4e0d819a058c26193269b0312dc26181211d0a0b3416f8e611d4635ee0668d7382c64c9a6b8c205041634826a1cd43059a0b7c7264d439ce60b4c72444b7896e1d3267fccff1b01344618782c29897159c20c8415189534162d882051c1d33fe2b38cff085635e46b94d018ace107a67fd3b51ae112d638484b51a0236042628cff1ad134063848d810e1234146808d689a0b35f425a4d018e1233fe2b393b5085e35c2657c165181f15942b38c0b897a1542384c4b502ca15942b387090aa12f962208cb48e1312f425a4707833216acad744b58e8a1cf425a871f1abe1c9225acd7b18721d3c3a2818b0e7a15940c08567096a303c6578cff04d6192c847836b0e0e34042e08d8b277e1c2478f8ded1c823ab47098e6b04ea0d245f2851917cd1c260c0874506d6062c3a7908f0e1238ec7328ea71c1a379431e834904ea2fa2384c18b0e9e423c2b285670e12388c6e98c0b1bf533fe02481bd1a09302e13a863d181614646084c0f8e961cf46078d110dc2170408f8cfe981f01240de8c0f1a093446137870728be3402682c7071a033cbc6808f2299ff33fc02482270e0e51940dc8f2f1e4609bc680c7091d6133fe67f874f12ae17043a9818b030e1d2c26186a90b2a19a4135908f2712006c051932699ff1c1c7978f230e1232bc758470799fe1c0c3838caf1d5933fe78f87051d4e32be1378c0f82c60e7a5ddc2c506d912d66bd8c390e9e1d1439e81810c962eec6808c0f096a3c7c137826b0c7a3a9c1b58caf06e231ea607c74f0316159c67f826b211e344225acd0104a215a42b38d050c7a3814137826b0ff23ab47098ef7181e06641df83c9277a12d40678e6b1d9a19541a485af0f8534162b28d049a03159c7208e3b08624ed47174bbb8e9e1cf43258049187215943a58567037a2eec3708d431c6a391470e86cb1a02341a71ace350c7a3cbc74786cb05462f1a71acd430aca159c67f8d058a2e34126a1cf1f1c763c8c744863d0d9634225ddc049037a4d6ca7f81b70b52162c2c685c303d608740678bbb1e4637947628d431e160144204849505612eee0c5874f052215942b3841f1c6a2eec60785172781303e77b84f71e252eee5dd8cff052e303a71ace2f086239026bdcd7b1b02159c9da84311ae1385643185f49a03145c6804e11895a1e0a705c4b10f0533be3438cee9c1309d40634e058ad2173c2e68de69bf3014487f4df788ca3af26fac1670aa137be08f8d38839b173c02881ff039937ae2d893789bcf3b94a1f8dec9a17059c2b285670992342a69dc40907f6101476b8d1d1a7512ce259874c9bc7173c2e68dc19b1250fc6d24dbd83261daca0383b69aab15a42e785cd1aaa50fc6b64db9950e146c66547858ad21e1269ec4ab1a7936ce2b485cf0b9a36be6eb943f1d6936ae1028e269b4f15a46f8943f1dd1033e2b48567019d355e39e874b1aad366e2b485cf0b9a3794a1f8ede9b27047c69f4d33aaea34ca6c5c6691b0f03341634d83861e4cfa0a5c5bd029535fe38e854e9347195c4d193689afb12e46734d798e9e1cf46bac5650c9611926b7c4852802006c2ca93c49ad7507436a4c51828e314261cc7f91de63c9c61c842f1d91357e1379434895f12bc3a64d5b8b1609326a5c05d2789339e3a2873d0aca159c2a7855102d21c8261ccce71a9630e26abc1211aa71b84a124ce79a96351478783dd1e563c9c3fc8ef30e8a1cf42b38f1b0e3e124427b870319cd352e3fc8ef31e4e12e42188f1a9a8b12ac2b385691a7b1214a008d378b1a56aa1eec5bf097e0f742658d33a812348e36e94249a3b15a437e44b5896a1d32688c29d181d343e2b285670a9d34362b382b381320aca685c71d0aa531fe33482c698a31bec2aa43db809a0f6a61cc5650ace153c2a88f270e8a1cf461c8ec902d2131439040118ace108420f80110b164d4261cc7f9085e3bca60ec8950da92f8e2b485670e012f6e2b4856707e20fcc2c9801908492f2e07589a3a89a1a424abc049037922e69e780e690bb1d3c39e864a8ff3159c9da47f5a90619123f8c6e90fe2475a3f9c8991122))))) (q (q (q (ReplayFast.packedGroup 6 0x12dc67f84cb034a130c0908e3904521b2457144b7901e1fb406e84b7091a125c699874c896f00f47238031041612dcabd85e2896f00f4723820b0336565471c86690dba00c42d885691a320bac1f684b7287e16122e3c4bf0e9912de33485b1007a391c19d8dc70b8e37b420694fb096d16161f6803d1c8e00c46ec8e2b0b0a0c3c2c982c31a020d1c1aa8ed51c06202412993c727c5203e4078e111b4d203e2b4856707924ef42f1880f111a12342508485280234dc3a6488d807a391c10580312af5203e2578cfe8fb717fc3008d011bb91d362b48dae8d93010c16f82cd07da178c355c1630d1f033407d44cb99fe15942b48567091a1d343f6868f287e132c75a848f1a6a3b7a265ccff091a1d343f685690d1e50fc2658da70922125476f8d7d1d691a3e67f848d1aae33fc246874d0fda15942b3868f1bae123c69a8de48d1f1234abc45e987e6003c9a8419b818a030c0cd87ed0ce6178a2e3c5650ad2102427984bf1bad12de6ec803d1c8e00c46f5825104b6370c0478355049a0b1c2c9801b2789106e187834487db15a46e942b7a6c6398a01ecd1d1c7634742e38e9b1c56190439e844d0e9e19446ec803d056e164c19d85e71b4a16c4102825f1a023b5420d8cff006a0bac1f6441b877e06542b48567096e1fb42f48c4f18ca31b40d5841b08de54b22f4c2d305be178c6c18e388b8f347471586410e7a11343a786511bb200f415b85930ace179c6d282050b8e33fc25b8d0b1a021fb476f8ed509ee2ca463681d904364cfc71c82cd0bc5171e68e803d1bb2179c6d2873d089a1d3c3288e2b00b60adc2ca8753031600d41f682d905ca178c71c830f0436160e1618355051d0fb6320833b0aca313c63984550b05066e2b485670182031424587ec807b0adc2cb8da7019e347401e40cf8ad2159c32b86590fda4ef42f1403d87da36940ca8dd900b6369c2d682b70b32165c2ca859306761a3c3558cff0b8e00f406785e91a021fb476a83c110c21814701808f005603040668e2b0336178a355c3ed1b4a369c39e874b05e2048c76c8e388d1f16b43d3868f006a0bc40d78209024638e2347c8890f4e37642d682b70b2a162467f85c7007a17a40d780391d6a048c71c86cb2b1e1a3a2f4c2db05ce178c71c830f0d550fb66ec82b70b120864a4a42b78e7a1d2c6a58dd9056e178c4078e3907da369425a85e71b4e1b841748e2c87db0adc2f1880f1c72352c6ec83ed0fb60b9c16f8cff1b4e383474d43ed856e178c4078e391a961cf43a583ed1d6a39a472f43ed9a96159c9da8ed5084e02f476b42b79a96376402d81870e960aa4091831f0102079a0cdcd0d1daa0efc0cd808f0bd209b43ea819b10c20adc2ff83ec8bd3343476a83bf1d36097c0d587a710c2180477245c99656115458c45c7840a38aa2c1c5b1040a3414a7d81ae8677171c2e785cd0b06391c6a5833b19fe17a42f185c9024238e22f4c5c70b9e17342c18e471a960cec67f880f1c7217a436484c31b4d203e6a58e708677173c2e685831c8e0cec2e38dd90fb6378c10c94950bce16346d382e905de0b7471c85850bc51f6e16c82e50bc639b471c45e78432559a2e4c33b059a0b3c73a45858e9e062c6ec8e9b061e0b14161801b06aa423c0f445838fb6384c2e685cf0b06369c2e48db3081200cc19d857f0b0a15942b384a105ba0f4c4058815102220d43ca878d10f2178c5f187ed018a039c239814700ee179c34586fb0a4e15546cd45e38ad222322c1c5cf0b9a160c25687ed0976366c2c2848d0fb604846aa80c50b9236cc20480330afe0f4c405883508e620543c687950dba1594073814700ee179c6dc45838b9a173c3ed81211aaa1b742e48db3081200cc2bf85830f061a943f686fb092e0f4c40a880f0f1a21d403b81eb0416178c6f185c1276e094430e8e048fb717342e7833b030e15a43a58e390bd2369c3ed84b519fe378c26182cd0d9250fc1908ae7a67e372a3edc06b1cb5172619d85cd0b9e171c72b85c91c7217a46d384bf0b7e1b2417283df1bc51b2619d85cd096a33fc6f182cd05be39546bd8e9a8bd30cec17382e91ce9172670985c71cae0cec2e685cf0bd2369c25f86dd0b7e1a9c3348e5505b217222f4c33b0b9a173c17885c98bd2378a19dc5cd0b9e0cec0918e471c2617342e786c91b4e17246d9857f0ad2159c01787db1bc617943d7879310d234f43f64869818a126407547db8b9e173419d85c91b66171c72b85e98bd23762364c5c91b660cec25f8d228bd3085c9ef45e5841606ba2e4c5cd0b9e17a42e4848d0b97128424b8da70f061fb22e4c5e90b9a173c2bf85690b961724a1f8ff51b962f8ca2e87ec8b9317a401b857f067617342e785c91b4e1b742e583d3102a1ec440587d50b0a171c6ec85e51fea395433482c501fa006c2f381e7035e085c6f145e585f20c3c72a80c30569172e2e685cf0b960cea2e4c5cd0b9e0cec2e485cb8812048c72345c98bd200dc2f28de30b9a173c19d85cb0b9215fc2c285c70ad2513c36485e70fb60fc46ec47db806e0f4c40888790d220c942b4855b287e085c3ed88690fce3fd472a8307061e2b6a3edc2170ace1b9457345e58afe16142f245e99c260cea2f2c5e5289e0f4c2f394e08bcb15fc2c285e50bd21f6a17fc2ff035d39d625a8de29ce33764736c21b00b6072a731c03501d5) (ReplayFast.packedGroup 6 0x5946ce80fb059603346ca43ef806600e4194c11f1a2d001e247848d07f616bc1de833b0ace0ca4237877d08d6218400383ef08d22652235c5690ace11ac2368c6088df15942b387a7035e34d46da43298b5e17fc3008d011b5206bcadd8dee844b00f41de833b030e1d2c19484b519fe362425781950b62378423785870b8e04846e7832104124cfc6e58661044a375c2c181af1bda1e9c3ed8860844b0ca425a8d8919fe12bc6f085870b8e04846e782090e9e1cf42b387f91af213146e68ddd1bbe19246f28ded044a13dc31d8b288b8f37c424a84911bae35f46f245878b0e0ca467f84b51b1211bc2d8803d0242373c10485c71bae0fec2c18bd68b8f0ca425a8d8919fe04846e7820909861d3c39e8d791b9a377c3248ded044a18ec58e4587865233fc25a8d8908de16c401e873d0e9637c409086e11b9e08243658ee71bae13046a98225163d11be2378df105ce04846e7446f830e1d2c0908dcf06420b345734329807a08bc2c385cb1bae16bc1fd858307a620543c685f50d9237c43a68655282e0ca436386a70b8236241728dcf0246346c717937e8653161c2e58dd70b5e08bc01e83fb282e1d343648df10bea160c1e9880d0efe171c6f085690ace558c1948ce108de3392194c1870e961b746e783210652320a3a6c22f007a172c6eb83fb0b0616bc1e9880b0e9a1d4a364c5cb1bae171c6f086570d921d4e6ee842f1bd91b26117803d0b96375c1fd85830b5e0f4c364880a8beb37b42e38de1045e00f42e58dd707f6160c2d783d3101617d46f284bb1be2195c3a6842f1bb91d3601e86c9877a0cec6868dc30e0e37b22fac5cb1bae159c21693b51bb9172e6bc85cb097237946ef84290ff237722e5c22f007a35e46ef83ff002237742208cb08b8f08bc01e8d451bae16bc2c183fb1a8a375c2b4856707924ef46e585870b8e12b42e58df08b8f35146eb85690ace0f249de8dcb0aca13cc3c194010d8e37c432a82dd289d161e2b48567018a030c6f087011b95160e01b8039096a362220ec19511064f1c44b43df8436106a119c75303160bc417582e505b208cc6f88eb11d2639bc02d821b061e072c2ca858284670b946e681231ced08be01e83df0b8e08bc11982eb05ca161c73b81230839161e2468783093a125c7858ea301ca3a1220ec48d0f0600d42d88ec11a623a5c249820b26ce3b1436393d2846708bc2e380350b620f7c01e8233083a34c42018e28883b12343c180350b62125c1fd8e291a7d08ce246822f0f06171c2d8803d0aca15a4119849702463a14104841c846712342e380350b620f7c01e85650ad2048c73b8209035e203c3d4877f0b620cec2b285f90bea0ffc31a8df6845f171c01a83df091a00f419d85690ace161c6eb8ed105e2126476083c9277a1214a008e51018200842ca86550b36109475c822f1a621b2471a82f91b5608ca364ced10e7a1d2c3708e2d1ced161e2e385b1032a0f7c24680dd007a0ef419d85650ad2159c25094151be20f249de8485280239bc06080210036165432a859b05b2109477d8587056a0be40f381eb083b203c773422f8b6206541de80530bca1e9c3be877b10c2107411745878f02312c2c345c787be171c364874d1b4212846df474d891a03742b485670e9a1fb425094150f1e37c23f6c48d0ad2159c6eb8ec10f1f085c242956928011d3624680dd030e15a43a585670f1e375c3a68ec08f1f123406e81870ad21d2c2b384a1282a37c43a6c3c9277a5004a04831f0b2a399a364c5c7091a1e0c6d884cb1bc112de2e084b68b8f0f7c24b84991b42375c76884cb8b82179c72d84b7842e01140dd43ed8b82353a1efd583091a1634a0085bf19ce0f7c79184991e150f7e24f84931e2d066e40c87ae819f00bc9bf403d896e178c01e85af0e9a01342d49351007a16b46d385af0b8d00f61ef84cb09561fb425c83c30d92369c067848d007a391c25b85e3096a00bc06e93df0336085ca04419b809a170c0cd8dd91bca0fb45ed878f1bba20d45a246c9899612fc1ef43ed8336039c0a6934b04de0fb2265c4cb0ad21b24a1f874d07760f7c246803d1c8e2294406877f08120cec2068dc68d931d341dd83df091a00f472388a5101a1dfc20486c88b970b74a0b43df896e178c25a83df1b92172c3a643df896e178c6e4874d077600f472388a5101a1dfc20483df0d930cec265840d1c550f7e25b85e3096a00f472388130fda0f043648da70b820f7c446800f009a4f143a68595114a20343bf88690d4d223625b85e3096a1b246d385c107be204c3f683c1007a391c9a8874d114a20343bf88690d4e165472b4869807a391c204833b0d8e1b749f782131c710f7e40987ed092e0f7c3a646c990261fb425b85e3096a126440987ed0ad250fc01e8e470d9208446e348138ad2159c6b746c98aca15a41e086c9101f1b1c27946c98cee12dc2f1803d1c8e0cec39e874b284a1b8436485f910e2204c4528dc90e991b2625b85e3007a391c204874d06864f7a2f1c5691b8112de2f184b71b4e203c3f6803d1c8e00c410585b11aae33fc0cd82f1093234622f1c4b71b4e00f472380310b62178c2f282f105ce384c71c45e3891a203c3f684b71b4e0f0401e8e4700621ebc3c98813114a1d342608cff05e221a22c2c0310b62103413088730f6237aa265c5691bcd12de01e8e470416)) (q (ReplayFast.packedGroup 6 0xa1444b90929b5f36bc5e24d9b8b1616246cd4dc3809206da6e0c58b0b123d5c02d94bb03960a146c990b721260d245bf85ed170136e62c585891eae016c0e58d93054a36aa15ac0c3056936d65628389143936ce14294c49b5f0e0c5af4dab978a0ddc5bf4da780a256da6cdc28503ca00641254d938e860d9c1b482851b2302541254d89861e3552124c2850491360e14d8b8e9b0316342c4830f0396006c16449a39346098c12a917e93474a3412b91608f8712644d145019c2214021dfc3bf0f8508fe146823e9afb1584a4e4d7b8b424dda6b8c5ad1c0d13de28a84f68cbb1d6432e440d8b56103263ec51918f935be03194f09aaf0644a994c5d8a7231726aad56126791b260c886c88997146c26545e58b6217921efc5af07bd17461d085d08a43146c2904d538156541a6a7c13129ad35160ce94508ae315742b84819821a206269ec0311bd534de2628d7c8b0304142c04d3386fa54ea68dc391293d22960c894bc87770eec45248978332225a68cc76b26491c2606e87089a0b159c9a14225844a37a2680c3ff080a4362673c2950532239a672c1a303420e64670c39f026e0db2636c5c327c131862d48c611f2210bc215860108623e347cb84c50b8605940b48f991f3a3d2c79a8f8b006a0bc4382826527022d8c3d5854b10ea2d7430e863d0bcd31862c593a69897549c100820f1ea930de2c8858f0b1200ec02e80a507ee02dc9d94057811e09b402b805b26e62f6ea74824697af01240b380fa968b032407d4b158d6a0c22045c08f0116423a573c573272a112a4cac7670c2e509ca39488d8e921d0c33a9422890301941f9410b8036042c24048838bae0fd2434c061031920660eb8320902701ac37085c1101f549c3f6c20d042654a23c1c0af03191e0624d84a120c91df63f6877d0f06100c3c0477d8fda1df47d883ff1f691fb640787830fda1e02407c77d1f591fb63c1840b25451e063c092ba8f07101c3c147db87f6101487447a98f520b6417892188f53417c16d90168f2b1e5416d82d9209d1e5680982f124211e3e3c7922105e2406a3c7c2db05b241b23c1c40907fa4b6a3c0c40b08024aa23bec77d1f920fec7de477d880a0fe47df47539de200b23a6d3ff2652079a364c51b28d11aae3558439085e49fa355d26f086249aa347c37106ea2982330c37106ea297217ac2ab05e9192632882230c5607a22ffd05921ee0bc498645f5813e026c9a245e78ed64e7a2e5c08f0499171e39d87430e3d161e459953d0b0b159c61b45838102027c04d856fa68a0492265c12f099513de4578c670add132e0c88154896f063ca7a44af8ec65452237cefb1a1a385a15ac659056911ae17882dd1b290f7e1fd946081d7030c16c9416800f001c1ee80eb1d990ef633486a2846700d49b281ae81d7001c1ef83dd1b4216c40ca8e111d8203ac112803d077a0cec237822f018a00d423581ad0f4e12bc6ff87f91d7202243bd80531a6208cc68c44af806a3844760846b035a1ebc3c987a7032a343475c860110c219543308e51006a384476080c50aca159c2578e9705d603b40a3814d1d8a12ec2a844af811e0d5413682c3048e0c3c0e88e7705ca2aba237c33b19fe047c69884030b0a389a235c2611c4d0fbe58a8b1b08b22c721efc4b509960892075c007044a03ac1ef85e71a62084471343df83d64f7a075c00701d60fbc06e83df1b5636821f7ccff024211aa1efc4bf1a6503ae10482131b42373468b4007807a384400380eb045e00dc1ef8e3707f616bc1e9880d0efe0cec2b2820f0bee394c31a84651dfd0f7e01e800701d608bc7088e8507be0fbc0918d3e87df0fec2d7805304220ac21efce111c6d03ae2d784b519fe12bc0908db11d0a00e46c08209035e56ec6c94007807a001c1f783df19fe04842618dbb1d1e082407582cd05be39ac6bd8eac87bf0fbc00383df08de36ea1efc03d07f60cec2d78037045e0f4c406877f0bf21b1c40a87b1044a36ec0d782e505b257147478e6b07be3522075c3fb0b5e33fc6dd8039035e1ebc3c5811f01d511be1028e4087df001c01e83fb0b5e089425a822f006e0f4c40a878d008a17042f381bb03d603ae9bf8d4881cf17040754007844a001c25b80e681d7085c0dd40e7800e048467f8037007a0fec2d7822f07a620543ca80c501d60dbc073874f0e7a192c01b83fb0b5e0f4c406877f102a1e34237863d1b22048c6b883ee88df0cec2b285670be63324236ccc706531d8ca8f40eb824233fc01b803d07f616bc11783d3101a1dfc40a878d0f2a1b74236832901d511b601e83fb0b5e089419d830f07be0d140f585f726fe18f46904329865236541758e4c86530b6416a8d9c800f0894003846b0412084c107832888d7089470e8211040a34a42f38d98865336442f38d20800f00f41fd85af0676001c25a822f006e0f4c40a880d0f1a1dfc2fb8edd0c7a38cc9bf80bd1a41001e01e83fb0b5e0cec003832919fe00dc1e98815101a1ec43bf85f70c7a36440d782e51c390ca61fd85af08d6388c2368033065111b61fd85af07a620543c6811f26fe345a235c4c308da10e4235446d87f616bc01c83d3102a1e343d881ad04c2047c1f7d37f1a41001e01e848d045e123c67f804307de001c235846d1d120b3416f8e650d563a9a236c0431a1605943478d4288d7010c6cc8db51a16) (q (ReplayFast.packedGroup 6 0x441a63dc0b1051530663a1873b0e4237744a4c1b5081b0a1c4a24221966e0e0c5a641c78e861cec390804125363774020929b220e1d0c39d87211b864c8c83582ef16be0a946ec40418b1601040e3863d081a098c12b89490b8242ec843808f041e092c14282211b7125260e38041081a095c131863d0b161d0c39d87490e421b844a490d72176421c04786cb041e092c5988285044125263a4873b0dc2095c131863d129231ec14a8c191b0e362604082269b0f0a146c34c19982e30643368bd49b0f459c365861b1a1131ee2e1894904ae098c31e858b244a455c047824b050a089c30d80bd19a2101491449498e921cec370825704c618f44a4820f16620cbc3658af922ce04146cd83209293095c131863d22ae366c88f81f91bbd103631e858b1292170463d90bb1b0e08846f28b5f1b6610326c3c5c118f642ec56081f920e6366c6f2840d16bd31ee2e0820f15822f960408228929318f439d87430e921c843708bc5178625241d387051b5e431a4a4c63d0cff2d7c336c685066a48ba1e8c5f1171d071e02081c70b820f420e3c1c700820f4439d87430e4237743a4873b0dc2163c2c68743253e48b4365820f0c2a06d407e82d105d2482481b80cd1b0e0b1440c802b027e0dac12282a3052a305a30ac2a31661071e02081c707a343541d390c4838f1cec3a485c10dc2071c33f8daf0c822524a8e873b0e861c844a2829d07a20e0c5f243d18e862d8c59b8389050a540451941c78e921cec2e086e10e861c840e383d10c2a19b461bcac1158617ac55a4be587022d3452182852a012e0e142863292930e9c92c49459b96218e1c18371170519fe94f922d0d962f0c07e829d064e2d2c5ba81d123b519b60fc820f224918562e087490e761b840e387430e42163c6cd836b027e04ec6eb820f04223e6c01f866c87a336ac1528249958a0ddc55941c7a53e48b4365820f158501062c583d10082071c13182570492421c047824b050a194c11190cd017a10ac867424980820f440e385c3042e06d4143825704c6162c1248de7085e172c8af42498b9645720e3c63d038e37bc124440d8e8654041c08a3e8493162c12485bf1bca432421793a7219909263a1873b0e4217145e28dab21ae1c0c6e790d109722e9a0e3c63d128a25240f5858b0b521d0c39d85c30b82085c10e8daf0e422d7c5e28615081a09240e385a90c7a25244a287430e761c845e28615081a379c124440da4ea44a433f86850b9e3852124c615085e44ac7d192850b9e102433f8863081901061e8858b0ea2010412485bf0b82435412a9093011e092c1428653044643d405e8c3721f63404876864117c9092602083d10b1e162c3a1874f0e761c8412490d50b8a095402390930b96023c6e680a5044602dc03f81372a1a03441b44249836a0a1c10e82170b8607ac192858b0492095463d82970b96443c8b787b91ee109262e181eb0b1649cc9af8fab0b9636248b2404187a2370402082491bdf37b4111803b050d37b62c6858b0b121d0c6c9830f058a006c09d81e9050a0daa124cdc121aa379432090fb0492371605e8222849343542c6858b0e861cec12490931a2242dc1a48dc516a21c9434f82d51fd237a60b280a89b8b372c1c18dc49bcb2d7c1b88b7e80830f446e0858d0e861cec2e28721221637a41118041050e37926f5c29d146137a66e0910b0e861cec39085c50b1a162c6e68de5a1aa372c16b82ef216e361c7f44dcd8e86011c6d98de09b83170410b821d036a37046e68de5050f16342c587430e9e0a1a6f2c7430e761c842c68dcb1bca3f5416b82ef1f0e361c79f4de78b1616249f98633275a108a6f2c58d0b16172c9d38de51bce461c16b82ef22aa361c7fb4de784ea383c9a981cc9bcb4c0416b82ef242a361c82a4dcd8e861cec390858d0b161d3c8a08dcd050f3784047824b014a0a1c09b83692a1a0c446f1c0d1058937861b59501027e02926e6cdcb05ae0bbc88e8d871fe5372e5b1837716a1370610e85c303d60c94939935f1f56162c6c49165011e092c13987b89b1309d43dc43d1a7ae0f4431e8db903f208446c4826304ae41d46cd90869b13162c6e08d890b7e162c5af837116fe373483b842f1bd241e26c4c7430e9e1cec3908bc51b561c148408f591b12364a6e0c1231e9936e62c587430e763784560872104c6095c2df90c9210e10bc2e58de921990f469eb87430e7643546dc83d10c82370412a8dcb21261c842df90e5084e194c87a4db9a1aa1d0c39d81f9042241fc6cd909304aa36e21e8d3d721f643542c587430e760f4412a90931b36023c83f824b04e6372c39085bf21ca02f47ab87b98066102402887b89b974f5c6ee90d487a34f5c87d90d50b161d0c39d8dc11bc61c8434c869f0b7e2b0c55c8aaf21ca17ac1e88dcb20fe0dc45598de51bce02f47ab4de98e86071e0e384229bcf0144047824b04e61ee60e695b30f71379683f909306d609d40be828b1559372e86a858d0b161d0c6cd90931b9636045598349216d378e9eb8dd921a937865608ddf8c362cca6eec2a318f537665628383155d375e5628377156604dc6da4dd380ba0fd26e7c68916bd370686a87430e762b040fc821120fe36e66dc8dc10d321c826e6c58d0b161d0c6cd8dcb9b260dac18780d5058931ee1c3837f18f536be3a1873b0b821c846d74dc784e6) (ReplayFast.packedGroup 6 0x204c14c8b4901623a345e1833917862b045c785f121853a363a8874f0e761d24370869907320e7c09b946e902708a4560881317860ce4a9348138e761d244098c4a9cfb1d6434286d087ab048c02081c709c239f42c5858906862f0c3198289867a2dcc11181bf064a1d443a1874f0512074c14283d5031e28fc0af827887ab1ad43b28b5f06de163c1d98801100a1f9c3cf83072aa60aa45bf836d026e04fc0a1813b073e28fc5db802b295a2e9c1ea869f0b8939f627080411cfa3a265608299169202c4192836f0ea21d3c5e183450eca04140c6812702be28fc1cb818f02860ecc5db88050f3e14940aa4e7d89c22b0414c8b49016239ee05f8be589e21192270c041038e13845f24e39866a0c9c5ba4be597ca38e41528e759c2202c43a7873b0e922abc19a83271b7238bc3708699020a0e64a86839e9ce3003c7324e6d862a079a72fc6dd0b89377630b8b929b8f371c31f8e5e9b8f441c32090fa910f523455c44e18082071c091858b0b12138431e8f55110e088c73390eb1bba0ff48718dc70c6539a625c94e29b8f16fc2c68dc69bbb163414e8b3d1bba16fc6e34ddd8c7a17146ee90e29ccf019c1fa4ddd8c7a185c21c8b930e3a440a443c4e10c7a3d543a8874f1c2202c43c38ddd110e0d140828047031a3996046815f0149221e270863d1eaa38443c38ddd0682221a6eec0b10b121d443a790e307fa43ac1f883f500ce041c00c8ddd18f51e1e1528ab489c3441c27082230f0e43942df82230b1a162c2c486331b8f011c20647879eae08442c5803308120a7459e81d3110643b402980710f0e1ef46e393a721e913868838f570422162455a83d10bd610241f883f51b724394270800f07b1398e27383f087a3441c1e88f569cbf18f487c4e5b89ce119272acb91053a0cbc59e81d116cd391e02982b09c83511c365910a9c770a745a54e39a18a18f48614e35854a19fe55b867f1569208641085749bbf162c2c48dde9c0b224444d87e3100e0c2c0b783b29bef0d6404a94e8910f3844058858b0b12011c9d390f30862440c0b480a50032023c0f3828a8cff0f8c55d43d1880643b20e3cdf707a2071c2e085c300820dbc3a1873b0e922d7c33f86e117860cd43b2926724761a147028bc5177a1c7c0c98d190a26201421a8886983b0ecc60e88009c0b1d0c39d8e049bef19fc0e3863f07a217040208e3927ae06d46fb83350b16162492b8e350c6537de3a4873b0dc237dc92b829d1c6a2cda71cc5c10e921cec3708db9036a0a745a580b1010202fc71ac58d017a1034113474d8ea21d0c3a7873b024a502c3a68e1c9c67201c1d94e2f854a2ac2716c58b0b1218ca715c1931ad538a60c88d6a9c3b060c9a28e15811e0a2a709c3e309ad384614e82a51559379e1528aae87a3071c2e085c300820dbc39d87490c7a19fc3708bc307a22d7c19a8de701023e747c68687174e13b45de8b8f032610146eb4e0f8d6a1b426f3c63d1bce48fc3438ba709da2ef45c78e0d8326102c6eb4e0782e6053a1e8c5c10e921cec3708bc307a22b02702c6870d0a2e9c5dd8bc49c07064c6eb40c7a26e173c02880c704e609d46f7d4c522e1071e2e080410e761d240e3867f0dc249946f78bc3066a2d7a6f7c67f24ca17043a4873b0dc24c8c6f78df705a20ba490f906b019a1d0c39d8163073e4c9c25e871e9bef03f414e832f166e25245a74defa4ca06dc024803f20d63f44174820d155d37769b894e88cff37749eb41c78cfe071c6f7808127b637be2e087490e761b845e185c316be0cd491e8f9b1bcf10245c74de38806102495541c78cfe16242e081c71bbb06d410b8ddc9bbf4ea43194ddd8b1616246c386329bb344cc9ce8d189baf1daca508d189777152438f41c796be370c56081b703f20844007803f1faa3d940e38f3e8cff010433f8bbb007e02040db4bbb8e92170439d86e10b1a0114a368227177617ac2068dcf853a2cf2206c7430e7610325ddc7430e760a745a5840d83a20a14206871f02d20e5c5dd80a49b730a945614bbb804202345dd440d850a1d0c3a7873b0e920e641cf8137081a4e2a33fd3d7036a085c33f8d87053a36e26e6c051056136e65a585eb1679361e2c7858b0e9e31ec05885cb011e02942fa950c8cff0d0c9eb440d9bc60db20e5c41325f1071e16e81cb1f0d01062c58041038e103433f826304ae361c85d9087011e092c14282a31b12098c12b90870b16023c125828520ea07d46dc4d8784ae098c2c59163011e092c1428d8927ad19fe02081c7081a19fc6c390d29ad735ac2ba4d87874e430a4a4c1d10b0119fe39d87430e92170439086e112922f145e1867f074e1c14933467f8b8219fa4a4c5c10e921cec370858f0e86252430b8c19074e0a745b1894524ce2d341c082ef05ae290c81691ff2a020334142824500fe089a4a4d22b0c2e2f1c19a8b62881b10342e085bf21c6162c9d3842f21e510364a4840d1b0d372e35a86d49b833704870843121b53706217843921e110363a1873b0e42171413180470819361e4a490d298330a945624949a7ae06d44a4826304ae30648b149498e861cec3908d8712924f5a6d7d41d0ae9361e94e93d71b0e2f145af868506862f0a6c3d3d7042e06d414e8617169a31ec60cc58b050e172a0e3c041253630640e383a724c930662e09106838f010494d81c71832)))) (q (q (ReplayFast.packedGroup 6 0x1cec0ac87210e4a2d7c34f854b174e37a451f80e3070240d20acc12901520a645a480b1008207b410087510e861d3c5e28159147e063c1c493c9100220143f3879f0a7612dc0aa8b7f02e6049c1b4818d05520c441828b7282b304a40548299169202c40698041040606942c7858b0ea21d3c04d809f274e267c04f873b0afa02f40ac82871b550566a978fa308623e9a094c2a50151034e02080a9040a080406982a5177a0a640c9876b16922e6c0ac836f1b0e0ecc51f880510b604a43a1873b0a2614b438f869f174d05663a1873b0e421c9433b86990a262f0caa4857081a7010405481ed04020a945de8b9b0ed6064c5e2858f01a628fc1c485330766201442d812988a215ca069c29916922e6c058876b03262f143a7809b013e39045b984510a5e15cc42b885f0fce201ca9a8d19175e36ac087950c815301042c58ac11776384455b80d302524e9c229816d143a063c0ac817506de379c124871d0a7e15245b08abd157202a43cb879d025e104c0718847104a10ec82b849509f509266f38175143a05643a1873b0e3e1a7c73a8ab90152038c8154175943a1d0c39d87211bce1a7c34c8381157202a46dc80e3066a40820b6c0b10b1e1d0c39d809b013e39042a587cd0e4a02f40b1874c825301045608bbb01a6384455b80b10b1a162c3a887430e9e2b140948a1d1b6a05b41ce93a729022af40a185110a1e544429e87d927f905b65608ab702da115c3c3416d8a76185c095d2970aee4a32094cac51c2202c42c785890ea21d3c04d809f1c82185c095816d02be04a20b6ce110162027c04d8e411c5e48b41938de682573844058858f0b120e9c124950d021e0fc471a924881a72adc3b48abf0326034c0958a1d1d6a39ec42a885f0f32201c0b6836f02ae34641728de682db1d0c39d87211bce1a7c1c08ab901c6055a095ce110162163c2c487510e9e026c04f8e410256057c1c9818d1dce53a2095ce110b1e16243a887430e9e1cec3928161025306347738e1c81a72adc55f845903261da447481a5032a16a43a1861f158a034c50e8db50a662294206885310aa00d44148799035a132c6ab87a7157a05d4093812902562b9c224877b08220fa4288850f08ea2aea069ce11156e11640c980b10ed2163c2c6858b0ea21d0c3a7809b013e4e9c30b852f0ae62154411843f087a0f2c2098abd0b8a04e4288818d0a1e034c258810f27f905663a1873b0a2614dc443415782ae05b40ac4eb58e861cec289852d110d306601a81ac97770c9456085891c221da455b8ed918320dbc6c3839f143a063c1d9880510b61e7c73d8abf16c21a7c34c80a9157236e40718eb509ce19fc1f8904c96c3171c5dd8b609cf711642b98ec30a5a1a7c55c4d878162163c2c487510e9e057c04f8d871c3a063260cced915821da470883250082163c3a1873b1cf628740c78381076620143ff879f11163bc460c87210e4a1a7c5b0c51316c22ae2778c6170a761c4417881589cf702c43a8874f0136027c7208345268a063409a8e7a9db3379c5604ec388b215cc45285130b8e2b1275ac5eb0f0d39063a8874f268e54340c694e9026607740154e1585b23e12703c0e32851361e3a1874f0e761d24736938a8d972264448879f0fc60c1c18582d902de381a206c533114a4eac0ac41c780ce220a020c0410102103203fc13b00fd015e1978af8808301040e38d87081a51b401d858f0ea21d3c15080bd016e015c3658c7b1bee023c9ac4db3841e07d483e46cb8b16366c6d98ec30d9616fc76c84051d211b2e761873b0e921b842e286151c821b2c70a40578076163c3a8874f218a095c8428d9b011e015c6fb802b02020632206cd8700823ad411485c1008a089c2c6858b0b1210343194ee780c6079a772cee51f3207e47ae4ee5842207dc8914eb5838e3a4415080b10082163c2c587510e9e51b405f8eb51bee063470e804708ca4e9c2bb8dc09dc7441c7ab840921c9185614f86149dc303942e284b907b13b7e8778fdf05ba42c276cced921c9361e0918d869db708749ed4ed984ae4222762c2a31dbd0a861518ed885270a84587829317e50a8614b82a115993a461518ec49b0f361c0e380411d22162c2c486330b12088c6ef8e67089a0a8c192836f050a0f4476d8e0319913b6e65a858b0e8615dc9d38dc11db616fc66385c70826334430d90f49dbf0a545f94edd82860db276dcdc10a1e011c7324b338e861cec5958d190ed6064c402885b0ae6144c294852f163a52345994ec98c3633426e0cdc121ea439421691049d233a446c381c71d920102761cec3220d3b267648ed9853e0a5456a4ed780ce0792764c7510e9e02c47648df704f13b567a181f91ea93b2675a8ec5853e2c3a2e4c5c9161d39b60318e6c9d6b16246cd8e6707a33ad41e882572122100c8454ec384ae424270ac25721291ece0598e148bef173c0e687b30bed3ad67ab82571e893ace1c68f589b6736cc755d0fb04ae42325ddc7430e762eea677c68519dd3a9e35a865c9bef05f46fb828a89bb019426e83f69d430d5c1634d878082162c2c486331b0e51b274ec29518211e6e3f0879a9d1b0a545ea48139d1a204a74cc2ab16293a4615181c69b0f06d410b8d868f0341143c0906c9d1b190431f906a9027417431e905a89c302c41eac465017d071e02081c709c20f5440980811582) (q (ReplayFast.packedGroup 6 0xa7c14a8ad69e1b0a7c14a8acc9e1719340054f078706376277ecac305322d2a77cc299168d3bd67598ab49de708140f68f629de314bc55f4ec39d86116c2278b989dbf495c92083fb24693b661c183ca9ccf399c6e982229d872e342288b848ba7174c2b64eb58e92399c0f4806309bd3ace14c8b3c8fd71b943f54e7b9cf638d614c8e349d132cdc14c8aae9cf72afc73ac451156d3906a5d94629c6b2cfc2288b469c3b08440fb820320f938462e185c125a137b634c87211bd30dbc7014de786de37622a3c547295d377e35a955a9b971ad42af87f09b6b2f741558be682a353940a84dab82220c8a206c38b0819368e3c786050806034a6cdc0ff09a91ece3d994e898c34eaca3447358422080c39a478f8f1e1cd639a8c6122111ea63d490fd1fc20b7485940d381a63aca6c3d06d080a411a630c2dd05e242d2622cb5d0d0a2f025ddc3f921c51fae35b87eb2a692ede3ae852b28d12dfe622844a96cb147420992b296c31f6c87c4b338a660e246ec499f82461b82498c32f1b9523a63ed825322e60fec8b548a588be2e3422b8b988fb71f6c86e489789e22f0a443d0e304063ed23ebc7d7042208147a9487382f60c8a432c3cd255120962878509027a4ff23ebd0f904063f223e9c37f1c051f063b5948f1a311efe1f186b309ad1e5644588928ef71d9c2ba474d8ece15b239ac78f1fcd19f61a182288c0b1e5476f45f5811a16442c7809f283d17561e680e320763cdc20190448ae31a1c368453d837e0c941a58b7116ba1ad45d286870da238141b783711bda2df21a5c1bf064a187c2ae81931c0615d41b7885710a637b43f3889506962d3c1b88b6486971ad443383070da20b5c1a58b5089f72d3c1c08a3489b70e0470144cb82ee112a094c1290542384414c8b488513102420190d880b33d4c86e840921f101066e78b8e8017164402c80810b22010402c800b1c5a0694144822287971154701428984c2094c0f585a9037e074c14283cb11064614144803122ee01dc3c688730546368a23ac05327f2368a144c5891ee246142018e6722ed06561ae818c8017164402c8081001501c606a818c8017164402c84cb068601c45e184db09962e3c2c8805903d601040d281950b1616a42c4861f1bbe18cc5cd844d04e60a9c3e787d30eca21dc11181bf09f6399c142847500160a247b444fb86de37b46f244db80e2164402c81eb0082162c2d48589006206b43d587d1054e09cc31940718b2201c2265c59100b201040d2822889630e046ec443da542225c8b4441d8b22163c2b74249853a2d1a041c14302761222038c04100b20a740d2822303d6162c2d485891cce4e9c03894c5167a092431e80831ede3f1444b842f08621ef47da8fcd0f4e16fc02383d903563f4c26382f11e79020e2d48031010509262d482491ee23f047e88fc707f63edc2df87d71faa107479f40718b164e9c2c48e67037e16a4142843d0c7a12c40188071010706b43d387af0f7a1e4c041917522f20ff48b6804707b212e42189180810700c4301889704724b5c04183fd256a16fc02383d90fae4bfc05284ab20a6051c97982f126d112c67b78fc5112e1ef43d381ad007200d47da87d71e7901c601881ad0f4e1ebc3de878b00e2014c8ba889725ad10f62c593a7032a16a423a8931087a0f2c7e08fd11f8e18142e688970f7e1ef43e0877f0f4e21940d680391f6e16fc2fc81ab0cfa3f5223ac58b274e16a412483cb1f823f447e383fb112e3edc3de85bf0fae1e9c7ea8f3f05e206aa124c031035a1e9c3de8475112e092223ad2fd08064b6221ec031035a1e9c3d787bd0f1601c40299177112e4b621f4c0312b8634f211bc1110641002e301800b0c3902168c2916f07f645da005c7bd0ac6225c11c8237001602143738449105e1cd435786b110c10f2e7b882851ec90e367e892cd07fa4b92188c7430e760e4c3924305a30a3dc4204916e80ab175402a42878cee1b5a0e5c0d51d4105d60c78389279105b634c85c682b305dc26b41298542384456040a988b22afa02cc0a9053e016405482a101620104129826104be162c3a1816d050e2c649d38129145a05d405e8b0f02b237dc2bb850f03962ca20bac7510e9e05d46ef41298162163c3a8874f02510a1e15180a8839714940e541598b1206fc6cd8e6702b209268bb8403230905b615080b10b161d443a1874f22ca172c1518b19274e4a0c2098b290286143c2888369031a14f426d848680b302a414f805882b33dc46cd8f6480b3010405480590546097c58c8b2b145a064c3b5853108a215cc59988550f32055c1728aea80b302a415080b10082094c130825f0b1e1d443a7809b013e390402c812982be17d40c64059813e02c42c7858d0b161d0c3a791650b96543409b836901a24e3402c84e081a706941c68f4105b23e22054c0410152080c0f6820504020694069812905322d240588159147e05b43a8874f2a4e05d601d8e6528dd05b65af8381245505665cd80b10b1e026c04f8e4102b2113c5c741598e861d3c39d815918c202f46aa912082b3496405e8f9a81a70104054820303da162c3a1874f0e76034c094829916922e6c0ac8d87147e0e7c9d38b5f02da1c7429f8549176e2e9c6f4841301c6415c7f78f3b05b63554187901482db1d0c39d871f0d323a220acc12901a6010405482050e86) (ReplayFast.packedGroup 6 0x11dc33f8abb08961acc0ac44fd957e064c55c84fd09e505b600582a502d913f631781110dae071427e867306de4db41928dd68daf18bc3188749038e0fd463d832300320aec12644158d6e03fc3a18749107e1f9c20a46d38c5a1e1c5c744fd8e9204440e284670ce611f41918abd1b26145455986e9026213f229ed0eb07fa438a1f2c4a50d0e0f9223bc1c5079211dc9f644a58bd617c456044458342067c63d441589aa31d423382a90ce90f9636b872d0da5083638e86a482db239c47593ec81bf312c1069526818f0a54794400b80161134785400b801618b406f80c7052a1054326846301022fc41f28c1317a605b460a837f066a2fe430f8bd717ba1ad420b85c10b8e12945fe84e30a86300c60483e301fe104c70988410889105e35a8765044606fc70286d10cee105c2e340c781be1cac04083e5001619342318bbf16ba0cd43168b47173202ac5c686350b12187c29e85c1018e2e9427183f1175a0f8c5bf8b71067a2f5c622924a818f17042e1808103d6162c1e6868726ae48fc7dc8217018d14f61f28bbf0eca187c1148223067a14f45b884e316fe2eb2395c00b01be18b438884631e151c4677c8abe8d9f3c8c755467b9f764b5c20492a0894b170c2c583cd0d0e384412b8dee882f16242e28229044612e419e83d9001e07a20b6c00b0c5a162c2c4861b0d0a105c2df85c11dc6399c0b644178b123f54991840308124ba47088e66882b18b43798f18836b0984955416da98a094c04240df801618b40da816d053e05b406f800b0c5a1d443a1873b0e921dac0c98295082e02041f280fd06fe129460d867b0ae6217c4038d19064a0c9c114841517c119ee28985290b8e1a7c60044a581fa0dfc04081930ed616442c7861b0a5e31f42b98c0d10aa217c44588070e2255747908325064e089c5f081d7020a04944599490882f002c316816d052a037c3a1873b15ae2b1c20b8ad90d321c7c2898de6882f0dfc0c9876b0e761d2430d852f0ae6215442f888b100e1c44788955c82db037c005862d0e861cec0b681eb05323bf459b8333082e37b45a6441783261dac297948f066655720b6c1930ed6037c00585910b1e1d0c30f8749082e05b404083e501fa2e745c880ab0cf62f1c367857315ce215c42983e107c620e44148bb12a0a354c08384df09c610445dc84671752151c1e68a4101c61292367c5130a52171c34f8ba88cf702ac04081930ed61d4430f87490a5e15cc573885310be0f841f18829100e2ec46a9955d020e137c5dc83251c72049423f88b304522064024802a87cb1cec3a4834307c905b600580df082e064c3b5856b0c5a187c55b8efd0156128c57385131de205b456244a389d219fa20bc62d0e761d245a58aad068602041f2c6e10b8208a2110c75d10f9037e005862d01be06d60da82950e5506d62b58ec281bf037c14f80df0442002c31687510e861cec14a83e5010206d45ec84171c062f5c1b78bc90fe61c8220bc7430e761d24192832f04522f2420ac5c10e42224c38f43e784c610fa0dac763032615d442a888b01021b1c2c8858f070e3c6c297861b064a0cbca2d87110452089c5e48bd11e4206d40eb81051166524420e43e5801618b406f829504422b1a070c299166d037e1108763001618b42d487430c3e1d240c98b53166e2d54491891f0aea215c429885510722254414888b2a0a53647998411082a105c1f083e507ce0f8c5ac810709be138c2338b570d9e14a41e68b63094612942a3867b14661e9406f80e100191b3e3b186830a56128c1fd86d70d9a0e9c397870c86970ddc37386830e190886005862d0696088414f83378ad638d2110c34b053e0882143c4110a8d0886005862d06960cdc3b187430e763acc2f882990326380c2ba836f0442215c44a82870e410d2e36782950695224e082830d024a033444947f38d6a1d8c33b85c10da21fcc1114863867a08a21a5c56b1d861b3c431833503261d8c3a1873b1c0615d41b7838110a61c8441485c11e5a02041118bd7069608a2796ca1d27463d125ebc7430e761d24082833d061a08a409285c1019a1c8438f8893897a2f5a431c00b0c5a162c3a183351c061f7e1b7838310c60e0452194c52a01174e3b186870a52174a3eec3711c051b3e005862d0d9e0cd43e9872b8ad6116c5f646cf8ec6002c31687430e762ab419a80810d9e19342268e0306de1c842e0822304520cf41a546cf866a15ac1108b3d1e5a380a179c2ab0d6a0bcc36787dd02e63d22367c2f30fba1f7c3f7889306a21cac3674f4b91320f8c07f95a69e931f8c58a4f45956e354c55e4f418ec61a147a04f438dae1b4435a8b670be22ac2714c7631c513d062b68f3f90ae215444a888b0da21cbc9f84f359e6a2ee279dc3930e41379e3a1873b0e921a643708721064a379a049c09304953cd64148d5299a70a646ec8abe91d323a45b0825322f92b666698295053e2b62669cb4d05322b1265fccd3197e1a1c623482b9a9e20ac6a94f3396aa3cc66a98b5a97db2fc42288bec9e4709847914f2d967e11545a34f2581fe3c92795c0ab16ff03fc5bf4f29853e2b42790cf2118023c9e34480fc9e4b113c5bf4f23a2fe094c87d4acf959e113c5664f218d0a1a0c5e74f1da85e516a78dc3871c053c6614a829f15a53c562288ae69e230c9433b86e096ff0f8c35b8b7e9e1f))) (q (ReplayFast.packedGroup 6 0x56459b87631d8614a42b687e910a62d644148d3d1e650af604087510e9e1d24082833d063e049440c82bd01ea22dc49144d5866a135451f8a3b0d0e0c743b181590016064c6f38827118a3b0c2ba885710a6225441486d1095e1ad44528b6d1a7a2dba462c62902b21d0c5cf87df17a1209e00587f3867a13ee0408c4489ab28fc51d8687063a1d8c0ac833509aa064c73d857510ae22547a144d5866a056400581931cf6375c1b783710fe62f5c59d431d8ec628fc51d862b0c520564005874914620c744498a33010214b4a0d8857112a1354192832f169e04141868125057a4c9a26aca330ec61d0c39d8b331bb22d8c1b7882709f61ad426a86d0863b0cd43438763063a2e8c51a86b50da2226442d852922650c766f386870c5618a43a48105067a160418f831d10322e545d188c50b4e209c334932f072e48ba5cac39f0d4a290c1c0922e946305647448159066a2e545d1829914612e8e29684b0972b2874556852d0702334a51dc159174a18a43a1861f16ae064c5a08b9501561d8c19a8a3b178a11442ba885310521124208854717452f163ef83cb170d28ee51d8531096128fe124800b17862ef45d38de5147e2f0c5d387430e762d7c19a8de71b222f126f3c52b1e0d37962968b5f09630cd42584dcf831e0e249e487a30f0d36e622794ec9b2716542cd863295b3158c6a786e915b12e8e5ca8413174522ae0a988ab27e136465d385291bb20dbc6f28721026e52d269ec47d1a092dbe59c8b6916de30062288d52904f209c5a8ca3714660dd45a8482786de18ac31487431742224c41383811189209e3a887430e9e1d24a1193930342068c4134a3787020dc451b4bd785322aca5e8c3cb17252e8615d83671b220da255ec183017d22964948927284521963a187490576209e6008322833734f40cd95768fe718a43a181372a020da40d0824b05760094a11443d8eb22e82124c24909e20924276800b049205646e78e3b0bd610f41eb83cd08ba139c55e8bd1114a0f8c2c983f1255109266f384ef02b20924185431183d2089a124c1590c6a04a4040800b188a056431a8129049238ec6f387f308be1d9c192833d17ae1ad46c988650a9a373c2f586d51ad622440b783110fc63a644134d938d0a1d9c6dc889910b614bc3a647f382b20c2c0ac82491bd6064422f8e3b0ef6215c3b386350252020400587f31b260cd46f647f382b218d4094833d17ae1ad41928deb049206443b3877b10ae22543f94de79bce056431a81291c1f0d0c040800b1889379e0ac82491bce0c2a6f7c10709e537b644a815917ae1ad43f94de782b210f471d87670d0e117c6f688991bce056471d8db90c6a04a4040800b1b2537b642d85290e99379e5eb83351c1d36e631a8129064a0cf436886b517ad364e0828c7d824a53fc1144ba183222e82625c59d0c6531169ea8228981b04b41bc93cc980305ec1b64bfd8e861cec2a686970e3d2f5e14e8b3897a30a7459f431d833e068c18e4bb98c1253125d0c38b0a661a1479f946895b3212445647f38fe61b5255ec29d1685248ea9f818c90cb0a745a64827853a2cea3f9c5eb1b9d1f3e01893851a7910f614e8b4086170a7459b415980160564185843d09de18b43f9862d178602c44a3894b27da1d244a4808109c62dcc05f8baf089a1fa221ec62d06162e9c0ac81eb04e60a9c3e787bd00162e6c3178631104e2ebc04093a7171e0fc41eb83e30fba0f34142843c8fd3064c3f44827816218b40ac80811cb602fa3f9c4ed17791fa63b5832f0aea105442b47878eb21a0c36844d58cee1c82185c30b09e21fca21fc017004a0292185c7f309da18c400587f30c5e0c2c5c88b9d1752115c27383d707e22ec41e688a507c61e1a185c00b02b21fcc22280b10ea21d3c1eb843f010224cc18587dd0136027c0e99345276110fe31785eb08ba22943b08749172a25242738b6b17421ad47a588648617002c0ac87f30ec21d240408b85170e28e44a484e70a6e114c3ee8b67171206fc72a86b501fe0c2c3f487e31086209c44884d512621b4424a863d087d247e1b78724914b0f3496692bb0aee4b1c21893a72569225e07f8e12882b225420a86772a29224e49289210b4d21f619384da90cb17ac49848418e422eca3f9c0b102b218b439a47dda7aa088a3c3c63d25551cd604083d48e5f1d0c39d8e030da20dbc33b86ff0e422dda395c7dd16f11b5e0d183c90ce6169a369cb8d08b22e1223bc94d129e169a1f2c9411286169a0acc62d00161b4c0ac83e5177a225c369862d02b22e6c00583e5177a139c5d783e30c620fc4560862f094a0ce4923812327523efc2bb93a728ce4edc1018dc087cb1114316894b27da2e6c39d861f0e9211543b5819307ca2ebc1f1857510ae214c41f882929a2112c5b981771c261acc3958bc287cb064c3b5862d17361154222894b27da2b0408384e91786129419c85751ad6215c35a889516e61b5c23b8ba707ca2d7a0acc2a50c621b4c316815909ce0fc400584f10cfe36e425284ed15720f5c432472d82c202920acc2a502b105b639a80d282b31b4c452816d0e761d2455f8ab7032605642748abb0ef6215c41f94d11c5e1cae1a084fda81a19a43704159957e064c3b48ab70da622940b6862d0016111430f8db9094a1dec42b8853107e22544148847126238bc08286d709fa) (q (ReplayFast.packedGroup 6 0x23a2042c2bf010a02c431780bf274e002c31680cb276e0a7c1518b190c622c3c27084e707e22c94a3383e305460a7c2768577163a37041e681b4810b0afc0658f0f05263c6404280bf015e002c78688831149021606581290c52531439681930eca18ac3a8844d01723c34042857507e20fd426e84e310aa1f640078019118a031c411940b0a520f3419283e71bb11cb600593b689f702343964293857e032c00593b70de60a4c27384fb0b26175ca6283d08cbb18241254571855631d227dc0cb0c660fc430483d187a2094c130918522ee100c7b840858196002ca338084857f032c151800b01020afc39a865d09f60c94422863109ce0fc43ee946727aa06fc1428085190e310c66786b506fe1d9470284ed0ae232ea042c3d104a60984042484580160afc39a84fb064a032c14a82a30102197430f8ec5182e2f7c4498e8d0eca1ad4226837f17f6139c6028b7f112e05c4719884491271d443a1874f0e764f5405f8223015e218e9ff81e88e6b0afc39a80cb0546020415f800b1d3a197406582a3052a0afc60b8bdf065e3b145ea837f07962fea206c19108191cd60588734904f176411342bf8de6002c040865d00160afc44993d50c5a18ac3a887430e9e1cec6e2882703d202e4081818d02be1f4e0b08724857f002c27d80810c5a18a4a62800b0e861d3c19e87d3057e218c4a1494b97f22f745f88b7f1805250e05f817d015e02b41b5836d073e3394162809f0b4200aa3e9c629001618b419e8325128618ac06587510e9e0e649ea93a728ce224c2268dc5104e07a400d810305821e0c0b087d3182a2f4c6da83870d5648223e9c7d31e362f62449c6290c5a002c065894311262fb422d844f17f1250e14a80ca90c7218c09b836d010202e43ee8d6f2a19218e00593d510c52506129825f124709848b248c58ea21d3c05c818d116f056c0524893a98a224a455c37f0795224e9ea86ce90c71d443a1874f0e7637149ff88269083341c3448ce88d2f0b0434b888d0952171a413c0bd0446543c0f442bf8052009c15f9422903b1a143418a5a8f370dfc07e47118a96553237fc6e50a4e04bc45544fd8ec615744b08ddf12b9128e2998c611aad0bd6096868701c60bd43cd814e866f323c66a8ca519c61ad42b187f0863b095c84342f78a624802143c2a3053e24420acc1a30645032e0658e0f02b109261c094ac82231d2440c936d0222220c36b84de82b305640658249001618a431582f709e21c4419b8ef5050e13f418e861f155a2adc25181930ed61bfa27ec73b0e9213f2143c0cb02b20d0477a8337050e0c762748863063a0a640c9876b0d6e2cfc2ba8f61112d0a1e0ac80cb1dea15ac1a0861f15620a1c27488628493032c1248159169220742788bbc903b13a45d78b8f0c3e064c3b5872f17351fce41888048e5f11541f186ff916e15d2065c1590016187c06586ff16962e742718bb11dfa2e443f98b7509da1f845df46ff819613b400580cb104e138c4498159010218ac1f8861f0cba1bfc5a38b7117322eb45c680ab114a11345bf46ff8c560fc430f87631082064c46288a5089a15d442988290dfe0cbc5b48b390156207237fc6b30ec6187c2ae81930aea214c4338857112a20fc3a1873b1c061b44397836f0cee1bfca688721173d2316499892f16ce508c76187e890831d8c2ae87430e76187c5cb8b8916da064c22a86b5065e15d4701885710a60dbc44a88670da219dc37f8840916f4e54a6c401d803a0fd2449c82702b21c4419b88c5112622da462c4e301950cde19b8e74916f0564431862b0c52002c17b87e90639224e06584e30e9205643158893024652ec8ed489382b2218c00580cb0c560fc477a88a50d6618ac314815900160bdc449833506722aba452d4670ef9224e0c987630c521d0c2268e031ad60dbc2f88ba1128a2abc5fe8a3690c72aec14c8b42904f032c124815900162d245de812901022e3c32e8b73104e138c5d748278c3e2e6c3f0c0ab08aa2dfa32ec105067a31f2143cabf155a2adc73a8f2a819709240ac828701962f0c77e8463010202fc0c184e7176255345a58b9d01562e4430f87490cba3c945ba47df8f52034c20086048cbb0cf4186812509ab0334ac042bd831e0e041d940cb850e1bcc143824902b2002c3a8874f0e761d240948ba7171e02043b2894b128e2d7c19a868707ae0f3427d833d16e61ad4368889910860af435385950b36032a15ed2cf1f72139c20194cf175d0a1e51f8287177e2ea40ac800b0c5218ac23b8efd09aa2904a62894f129a03f415e8e391bce2314a6494bf1c060dc45c044d58e9203f43b581930a5a506c1c088551bb21e641928e39181a0c3415d8b80863b2ce414c8ab0843f067c0ce821e85ef0bdc2d38ce712350bde48e829911d50a1e51f8a3b0c5618a40ac800b0e86187c3a4831d168e25044a18b9907ca2d7438885630d0e1d9419a808105ee28f415e8b710d6a1b4444c88911136210c41887e310ce201c26a8ec31aa654141438bb489ab1ad45ae83350eca1a943ef8bc107662e34372816f112e2ed458a8bad055211f433a42f7866a1d9434380e3031e0e041d988010fc2225417b86d1034a1ad44318b70863b28fc51d862b0c520564005831d09aa248459b89251126064c14c8aaf057a2d3c35a8827065e19745b14827969e002c314862b1126) (ReplayFast.packedGroup 6 0x231462c447d8f1e034c302847d0806206c3c6807488fb1e3c06995770c0911ee19e87f10036088c99b819f024e13cc1b78121064a0e440a2850508fa508c20b80fd1c06332c6748aa3079a504c0719042882f0cf41928e030eca105c6478c2714da038c23d44d78e7602bc05c864885ef530c17b441593d6113c4ee42f7810a044432684e309da18a404e80a101461d443a7861f017208a411187f1064a0cf408d819f037e4cdc00d818d024e0bdc138872d049e050c1948765081a135c0c7841507120ecc290c8050f3e14ec0aa441599ee333464d8c151e56337a206c1931c0615d442b885f107e201c206955d1666294c52e8a5929a2295a206c40d185a311c63494d118a510360c9838112862a3c544872f15350ca607e84cb1c060ca217bc3250c3e0dbc70182f70653326467a8c1319ba3cac66542f786de049c192861f0eca0bdc77083290736050c26b818f0766200440287e70f3e055429d8cf72a6a326a17bc76506de049c30f942305ee0e6c0a184d7031e0ecc40088050f3e055429d8cf7082a326a17bc2f728450ca634f85c685ef0e4434b41118222193215fc42f2499044604281b304de0674314862b013a028405187510e9e187c3a4844d0172118c15f833d020a206418681111af6063409288b509e6508c06e81430e5a130c17b80fd11c2286c2068a1285ef1bfc194861505ee02ac19a8958865328544cc83830cd90bde70186150156250c4ac42bf88c602e42268085036609bc0ce809d114a18ac05080a30ea21d0c3a7861f0622063409382bf01ba04849a48b45044e3ad439684c3097a06fc99b943f111a1424a1182a905ee03f42658329075a0c9c1d58c8917c23254646872f19310ca67c58e03244e48ac2018cca85ef0bdc1d38335065e309c612832914a50bde3b2861f05ee135c0c7847b189a318c6138bd3015635f226bca99153a29b455285610fd511ee0c78381057a30ac0a742f78eca380c23d82f714ba1fa4529447b87020e0c53887e915350afe3a8874f01720c440c6812708c6113404281b328ce09bc135819d013a02840518743024a0c9410b82bf09e619d41e283e109b2508c26b80fd08f644fc2658e0319d2210494944cb87020e0c555447b864a4f94a59847b1c0632646748cab19960f3426544d788c613cc192844d28ce027445280a30e86187c3b284d70f3a1a942ac8509103a148462c8c2718ee231635a8dce903b2a4c54e8aa5103a147ca0c4521857a1984402852110623024a6c8cd88f3b0c943a1873b0c3e44fc39293e52966144c4628a61189a30cc5e984b729b220bc3ce48c58cc22a4c53a8a6d15060f3434784ca8cc3063c1c094db0579135e3b2861f0326135c2ba93950cc119d63a8874f0e9201a426f83c92a49198670186610cea2ccc52294d914b119d65ec94d918a519861c089430706536454744d78eca064c2ba8857112a380c3a1873b0c3e1d2489f87250cee1a9c33393e50a261b4426f86b507c2135c6108bc901562b9a26bc38106e229a2265c2ab24050afe09283250ea21d3c05c818d08c61134042946704de09ac0ce862b013a0284051874309c61cb41f88069118a0d9c15f80fd08f6380c67a8c99154632ac683818f2ab111ee1c0837114f10afe0ce88a50e86187c3b2847b0cee4f7433384bb0a12135c15f95151132226c4218831100e132c27ec68f18660e0453a44cb8d6615843b284cb076606d40c78a82857f33c467b8523057d135e3b28e03032615d442b8895095e1b4433086b5190111ee30f847b28460f24266851309ae25e44d989eb13ba3cac50044d78eca380c0c984d70c2a15b439a88530e5e13f44c2447b8e861d242d0867508f600aa462c0d529aa168416243118206046c18843379c060cdc4624a3187020dc4523494f929a298c1ba8c34929b0e041b88a769297165c62548e991d20a744a1c38107062942474c38107062aa23f8c7510e861d3c39d87f090c71d443a1874f0e76218a462ce031a0522963038422912f313c6328b7f1851224e965931f07f64b8a416c5eb1f9a4b841fe92c6866f0a7460942f38eca0cdc41682f3108b0a745f8433798e60a745e942f38eca0cdc343882d053a17ac5ee82f317cd20b664b8cf91b9632a23f8c22904460cf44314311904e0c422c0c7510e861d3c39d87490b020cf49ff81250c661674a4847dd92961f7414e8cc9192e2dfc66d47dd853a33ca37fc6ff0e6a1f7450a88dd071626623eec76309ae18543dbc6b308951cd646983811319185646a89f10c2a2cca396c7430e7644fc25d87248dff1cb450a88dd141226640c786fe8e5b1d8c26b86b31c06185422583351319185619a898e88970f8c225882d105220fc42987b71c25135e46c8a07132614cc25844cb989a33646518c8b0eca1fc21f3c76515b10afe6788cd71926329c3b286b515b10a4e046942c818f01841fa4085857e032c00587510e9e1d2414f82a3010a01f403c81b9018e18b405884451632220c30a8287161e4fb405e8293164a0f8c1f384ed0246046458e818d0b0e0234594953d1af611a4a88805724850f9e316829f05462c6458783e30e922cac2e487e921d22be4129812322e60a148ed42938ea21d243ec810b011a54f20dac6b307c6132c26b40c7857e002c042807d037201e40658295053e04a47868629110602f4a629467159e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2dbe4e889cb134e0cbc2f34b6da32a465c1fe8f7296d347148e783fd1f012c565928b14969342948a6825b23e92d0e215843523752cfe84f825b228d2ca65948a6923860fe48e64b29a37a47241fd91e0964b420c8a78259214d2c568a291b504b6426a546c45d089e2a32573cae7070a0dd45bc4ae794720dcc5394acf825a08c2555c18f10352aa66f78124951f3b7c20283ff24611fd63b387f4890b54442424a7b802a008c05247f588be18649f5477b8ef617ac3fa4a79a656332253bd061092a410a321c7690c8529c69dd900494d30ffc20291b882a306440a84a63a9424e6252ec1930ed6528a269c6b309a51c3e291870e94a708f41c8827094a31634163468f8e8604ec347836c949f225c1144479827a11e2524c4b91b91291e29b8c0c8f471e8caae44af8ec636bc2574a3f962a05ce0b983509163150c38f452b8d0614ac458470f8ebe0ddc6a794a90e1d1e8e3d18e7c94774e840e24a378fde52aa51ac6170e1d261628e8ad8862b08a418a822292974afc2bb92ca923f4c4c2bb932091d30bac82f48c5912239f245ac3350579229633484bb0d4d225e3a1873b04de1c82422c88b0e152106347802a904f1d443a7847d28ae07a2412c0d9091120867ce83fd247d1ede22a87630f6d2076082847c90371ad419784d690270b6490647f18eca38aa3f5c79f02ad1f760c787dc8fd3064c2ba47dd8702135a053c081014d105620a845108b627523cec3292aad0a0605582808e5b0fec81146ff85720e6a34fc0d903891a5e3a8874f0e920c8c0c68ea10d1f1d443a780d100e119d6832910305b2486a0bcc179100901fe09f807e8cdb087410c8320881f208420746498eca0eca319c617264116062eb83f688f311e4288452d9fd20b7485b450f85b6407226bc765183911e628784790ab101a6057806888fb018c431446d8a3614b465b4417832214c4a73410d815e043403441119c0604421c5c9ef089e2782194c37107020e0c53d43118d1e32b453a838b18650bd63b2866085e70cd46444111908a3322053c0850146029c3a484170622135c09080a107b2044439d874305e6113405f817d015e1fc46c9894b110609ac13783ed0c921df41b587210586036c17a84e708fe2fb4a24829d11d2333c664846d15090bd63a480850146029c20b831109ae0444179844d017e364c05787f104de1d0c135873b07da1c8405083d911061df404e84f306525124474932d05e9105e19e8105061a049419bc0cd264d0bce04280a70222028c18884d7064a0bcc07e832909ce0cda194c085014e02841ec811108f60ca43be840d97ea0a746674329810a028c088873b014e0c4426b812101fa13cc23d8329013a1d443a1874f017215dc4528d93129606344128417003601a4162814527fe085c319858b0c124d7435383910f1e034c302840d08060a745fa4417810a028c0888329031e029c18884d701fa04843a1873b0fe2192413783ed02761c94206829d17d6301c5f09559183510366768c5d1a110bce04280a701420f64088858109ce1034179944908ca1df2179c58106221d24042811109ce103426f83c9099e028c05384d7064a1cec3a1861f082e05f405787f10c92364c0d2826b04de11fc1f6836b0e4223a470182f2882f028c18884d7271e0f2409081eb0ea21d0c3a7873b031a54440938649009e01a410b847d0d4a199c35384890a0a247c20b46498fe20674a6a4581810a028c05380a107b2044430f84f308f61604a24877d0aee192414e882d179e14dc522464998862f5462780ab112d160623d80a709e60214051831109ae048405083d9022202740f582510ea21d0c3a7873b0b02013c00d80af00d202fc9ff82170aee18cc4528d930b161a9c162878f01a6181420187cf1b81160623d80a30622135c09080a107b202743f8826b04de0bd414e85810efa204c52480e317dd160604e80a30e861cec2bb88a50e4a23a4355928324e610b409542f5864a1d0c2c080bf0efa05f45428c8719760dac0c7838105ea32822c0c7430e7615dc4528d930e4a0fb44748cef2661135e09282272736218a23dc5d707e110f62bb92c6881b175c06383d4866f0ca41c083368653293c14e8aa6814f13b40888085013a02840518743014e113405f817d030602bc4418d9312961fc40ce826b04de06cca9f858129220daca33812505861df419280db17da12a4256829d0e4e33246678c4319a210f454240a7814e0444042809d06510ea609392008653197c3a48329020a20642c04329844e209c27683a903d1029e23d811b02420cf419284e309da044404280a101461d0c30f8d931296119405f80a702fa02bc3ee87f1033a09aca9f836b0586036c25484ad0e4e0ca43b1840c88f7021413784ed02221fc41d4c0af07a90bde7028e7c8223044411494c30de6193408882f709e6133c042809d0c5211ec138824f0456046c090833d064a18ac05181eb0ea21d3c30f80b9031a088c3f88e6706ba04ec0a181bf1d6a013c24485510cce1c9c23e80fd0c921d941d4866d0712135c5ec80ab18a519b65308a5b14ce3a9c52944d78712317c63b8bd92836524c140447b8de60dbc08d8121067a0c94042811101420bdc1ec809d0c56028c0f587510e9e13cc26784d7031a088c3f88e671d6a013c9c7847b0d4a11f407e86499c0631dc613861594c2) (ReplayFast.packedGroup 6 0x424038822d8d760c7a0f6d4230c9506ae3468e4f1c4a06ac51f8ecb07421d4439f83a3074a3b1c325863d17d22f7c1558bd4835738940168b3904d6367c0f6822d1d2a1a3472782d304a23b2c2db81ab0f5e1e2c1d283a12b0a3adc2158ebb017a34bc028803100d92ce66e88ecb1c4a0e841d183a51bfa28fc12b8b3b16722d0459b91990556393a5a0cded1d2a0e8c1d28b3907422cec6b38b411c9e0aac59b4b418e8e0e8439f83a3074a3754ada8ebf1d9e0e641cb84990e3e15345a04ded874a0e8459d87470e7e0dbc1bb8349169a393cada8720947f00b413a8dfc918b189c795483d865a070488847e390ba1fe477785651e3e10ac2328f0085ff16ec17f8be086570cac15586b50dce23143f187ef147d147e28f88ae8d3b212441e46958d3a1a542d341418322522a09ec14102791dd63ba87710d49373e1978dce866f0cdca06413d827a00aa03bc0770b4d37ae37685109bcb050ca6946f18de21bd42d34d7185d235c26efc01b03ae0b02026c04d0b864d2a442c0ab1109375ea4a858929751f060c987c09b9702c49b085df80ce177a6dad32903d136be6d782f105b6404229ed16922da100c7b542899b6a0a2429e4dc5824604846d145df8bbe0fd26dacf551e9e0fec7a84daf9fba0b748574d918ce20b0a65fccbf0cd630ec3428cbc9afb35f44fe8a1b0d0e26926bec66b13f61a144c84d7b803202cc0f393608cd71a0c79346658cde19ac3aa46638cca198c3aa4d6f8b821aa26abc6ef06d9351e05594709a7b1ddc231938294c71da40c9846114c53426316950299270d048ed49498d762522399c7330c8901de011842480eb0a641c48230800301dc0008074991b3234649820903fa41c2077c62101dd2c7658e8b089a0f0fc423d8cf98bb61d52410c821249533dea1f847b05212fae5d788fc851b0a34015944500b60a423c0cbeb25861e02679c5eb15d5334e0f6820122452216313950519a609fa43fc6210ec217ac322887f110a20fc6794cf5820a0492606cc0d20b506be01a8d47035d33ce41881b4986330c45ab837116f530c61bf8373186133c62f586d497d72fac967401d8b320072677cce919db2d4c1c18b9299d30dfc1c38c46925f24bc499802a99cb31848e091f30942401a671c30f01b532368d08c8d21312c7658f85eb1639336e8f491c3092e4022184d1c123ce125c803404b80960f620b9c8010ffa1f9c3f78173061133663a187370c951dee3b084610ef5335e3b28cd58326298a669c8310f95001e0038c3881df1da4a6083b081d316f424b80c52ae5000e077800301d132b6029863d0b5608442e684031cf1287e50f829d1459303681f83fb20912f166068bc4995733341c48a82995307d4107912c994f4d142c34ca59dbe2a3c91d83f9248d328e0fa820f22792b5e14e8ad6993b03446b74b838a2a4dd2304c6091705300e2de8c028d7b189ca6c410b8d7a042a2f2c0310bc9151e3768546846f1b0c11b4c998bbe3b5a303c607274d325e1c994b8992b46848ca83fb232d324e88b81ef21492be657c8c8986720cb46444c8f9992331c28d8a84991b07cc8884c8ba4ae44840f990be990310ac9194c7da27a07bc87c4c6f817a1932634ca03141611a44fc4c6588be2c325f9c05d11052e9e5d382a505322fca560c45d08b6113c66d4a8d8a4a14c46714a7d951a29f2054c0a915812fae98d849720d929c65f58a7123d93186630900d09363ffa630c49f093a471a5ffc299054a2ffa579c32f15e5316664e8453194129f653e84531509313e1968339193130462ec81e2981b0a641528c1097cf30345f34af996220cbc5784ac995920a7457c4b838bb22e0a625cf73234207fc88846d38da62e3a622c3cd0bd6104c95a4b7f8b62100c0298b7e986b2b0c1978ab0815302a455b4c2d960e2c3422c8b0e985728ac1c28abe98532ad41c28a24983b30749e14c2595ee0cbc5964c218be217bc6764c1da8f6190a60dc1a1033a09c2606ce1d1de63b52568cad1053a2c72604c5b92211301e811902f092a40a2602c0c5092e505a44fc03100de227c0d84207980a084c0fd820720f93016602907303fe430a602c20b03e2448a601c5b50b5e441a5fec5b10b6e16f49664bfb8bb207923dcc1ff0f712fe65fc84a1092e497a5fcd23f093248da5fac25b11392f9e5fa8f7f17ce3d1a5facbf5282241c25fac20b03e2445a5f7cf7f04123d1a5f5cbeb23d92fb68009007085a3ffa5f5c499094246fa048c01301212f9e10581f31eb52f8632b869097bb2f747d48f4d03e63d7a5eecbdd21a607fc83a4bdd83e2082c8964bd79f023d1c12d8f6696e72dcc8de8bd71eed2dce5b98bd707f23de25b9cb731ef52f5e200840723712f468f1825b22912f260c894e696072c0c1ba8a2c978b2cac14e8ad292fb2f14152829912f92f16488829d11dd2ef65de8f7b23c210248de4bbd977a10142058f76977b3dfc20391c2976b031c05f4baf975e3dfc7bc83fb1eed2ebea958403081246e25d3cacd053a2c3a5d1cb0f08a62c1a419c83309e52b3e1ba8ace80af015c5984b97972e31ba5d0d2351f26102492b4b9b88a232d25cbcb9703fe082c83d4b97a1f207c489e4b95972a3ea47cf84051f492e565ca840b081249b25cad271080e4a2a5c0c2850cb92dfe01895429083068c42048258ce620925b9c3fd2391)) (q (ReplayFast.packedGroup 6 0xf2428984cd01ee14646f2824d1c9d381670280fd133223cc6ec80b119260cbc4c34e059c0a376419a8327122a26d40588c929c0b1d7c509890d1d560cd40588dfd192639f40df8e0513651e562d0858f0d4613b400b934b00520f1c1e487951bca3bd4163839b1c7642ac7808513281e3bcc46e4f0187860f2409084cc9c7726644668533281d1e562d0858f0d460f0c1e487950a2638ec07b84cc8f2b503c509899914123aac19a86851dae1e5473e4ec788aa27c2397c6270e5d19162f78461054a3b1c3224efd8532503a77cc33916653bd62a28e229d570f141e486b30d6a3aaa33dc3c3078a0f1c33d4ef3828e10fa33cc3c5079226ac0e289e68cb7196c33c86d09d771ad475d4e55878a0f2435986b51ca921164ff81c513611cd642288548ae7144c3b581930ae6217c403898d0f82557439a854d13c53bc622c89d49ddf25e414e8a109dc3263419389a89dbf28246f289ca911f104c4474ed78dca1d7c3864ed583021d52767c987038a264a75ac32d12b9305e09b83648a57305c29548a3816208f44518eb505153b2e48383e312013b1e31089ee9d7f1684014833d15db07445769421047a0b1a75dc9b9038a281a646ccd3191937ae1e383c91bd5233e46888e50656233a71dc5191c76239275bc53f1c65294e05885a10052163c00b823d0722294c14590df03763ad60e882c49a5f34bc6784eb3878e0f244dd8de513b53aae4d981c514013a9e3b1856c9d430f0c1e283c925c24aa424792de9d3b3a745098767142d3a763b0876314213a664d9832b13313a564ed953713a939d698592b9085e4bb271dce3b1429395646781c511b1393e1e383c918f214240be8743211d38ee28d8a0e9c670f1c1e483028a33146429385331411146646e851911b515062a08e2296cb55341558e331c76393c73a83c3078a0f2474a8b651f9639544f9849507fa4b7272ac3c3078a39525b2ce23023e2d92744c3c307923a24960849920853a562d0858f0d513a261e283c91cf60fec96e8497209539ee98a849720c939d672784e91cb5399e93084091f2d396e71d85a10b1e1a841e483c31cb635f4a0c4e5b8b42163c35083c3078a0f2408f8fcb1afa395697183fd2595393e3b787250e86192a394ce4f0e524412727c25904ca460a71dce231c6b14a428e8a089c67553415588dd07860f141e383c911aa14a41e692a725660f8c20988d911b613a42848e2b8e8220ca5b2c3c307920f347158b6513d2279c28e8e2f88d24b025b2c3cd07860f1c1f18b6513fd38ae1e183c507924a9c9528493207538961e383c913aa276c28e841325e211a427389d89c4704e463c4e138a6a147450749f387860f149638fb308064a9a155c8d702e604e44fa813713820f0c1e389f313ee028c49b851706e60aaa4f9c173026e2704aa680a313f224dc30c8373054646d20b9c17313211db64d681c513e505ce0b989fd07061db26edcd7d26411db62d0858f02e61aa43b689f709e235f4999476d82e627f463c89f507860f1c28c82ab8d564a5a0b9c5a10b1e05cc353872682e731e44fa85a100521db44d682c5192e270437482ab09d213c44f9832706e227dc35b81731a311db63b685a100525034a8582c69b6716242ca81ec994f2b0c19a8aae982f0e244174c039806440410790c098070814100925c8a5720bc1948dda855b0ddc295405da9de05d200ec01d00ba177c05882ac966340dc86a82f1253d2b5656a82ed19e12b5656a8feb05ae3f6256ac2d505de42e2156c883052108b60c6819506c60ab41164ac9866a376235ec3351c05103e5998a248633176c3619588803b007427386fc803b007418c8bf30c950c665e283e100d6300c5d3845b06322b240c9876b081e17ac2ba885310522b5435e8b1895932b5c59843198ed6064c1528299182e17c4207401d8e7e31bc5e28ba71932300c18c845b013a028c05b80bd00ba0f1400e86fd29aa329c3ec80d51b56048c271855115224954984913b242e083c17d8ac89523145c29885291521329e03e8ca699a7334c6d98e129b5f0a7c0704c0389d21bf20d2cdaf034923b6487829d11d92bae575829d158d0c6618c812897fb02ac3138f14847316f411c4319810a37f20cac31903291a665fe8c0321ca16ac87145a78d261a642d342398072521c1e94005800a08e2424c21d2acd1f9642487e488f311e42aa4e1d815a108a709ccd320e607e48614cd3840a334a708c1f922410d2631680a6847709aca6240098692002411d4e0f8b7a388a6fec0b1052137be0828ee69bdb032c3254dab8d8636aa6ead19105b240320d2c1a521cd367e1bd82ab23ae54c463a4d678b8206e2697c2db05da0bc48074cf199e20b64175920a99e340e4169901e992707441484c678d76324a604c6b319e128de29d8c090f2e28dc1384c09825a0df40aa4a3b94764db21f4c20b07d1212e262816a905f0ca4abf4803855647ea27fc33301f9112630c91d882e3104c37481311a9e13fc4258171105e11220aec0c901f604540ae47338ec22004401889511021ccc36a4c07854a298a5fcc75f025e149c1184bdf8a2e104c27fc57318ce13fa5a0c2dd215128d63ad8a34967716bc20482b086570dec1954817902e354a281c50309052ce65fc8c06947f20940e2483d853220f20d2c1a51b5e483c16c9046821316bc60440718746) (q (ReplayFast.packedGroup 6 0x193c14c80a7121105c60b885398ede05bc1e283c92a8a20ca28cc4691b35145635986b50ed905c674e816f0a2a14e428c817113ea282446d852908a2064c096837529cd157614e832f2731150e1e283c90d661ad442245398a2a3a740bb851902e2282450581930a721dec4ed453994160a8c051893e82e314e428b845102e114e60bb816f1d5626144fb45198e6218845088a0b032611440988bde8a2b3a740bb816f13ca27ac4f689e90aba2e0c22f85150dd219e42b686b510ae216c4358895065e24c431c85e688770a8c3fa417782ee0f1428c83c9087628341e382350e8205bc419443b82ee284c4f7845102de27ec29484132266215441189e1079a10ea28cc177142623840c8816f13f614a41e383c9226621543cc85190aa237944e88a4701f914660bb8a1302de27ec294851911c244cc42a8799032238cc506824901f914660bb8a1311c206440b789fb0a520f141e48a1b176e214c42389ef111e283427fce2b0481134e353913e84830f1c1e48511048214220bbc16f13f613fc0bb438b89420594828417782ee118c4f783c3078a27841c592a307c6139c502417789a6286c75b8a0d02ee285c0b789fb07860f1c4f7845308264abc27fc3cd13c1134e0bb8a1702de27ec2d0858f07860f2437d86170d4227bc2299313257a125498244af878e0f24aaa43b7a62e4b2424a932082ef05bc4fd85a10b1e27841db86a1143605dc506854111c214e42bb83c3078a0f244498e89023e3f2c4f9840907fa3a821dbceb702ee2832198c3c3078e147420983cd256505de4f0816f13f60f0c1e4851d079a139c2bb8e2f140905be2ce858f0b4205dc2cb833108ee13b450989e10a321dac3f48857107e064c2718a0502de12bc48a416f82ee13b4509876b13c214643f4885f100e064c0b784ff076d05be2ce858f0b4205dc2cb833108ee05bc2768a1313c214643b587e910b2220442b883f0326138c50284af122a191414c8a17103e2602257c4af0c4a2602257cebf095d0cc60bb84ed1426278428c876b0fd2217c4038857107e064c2718a0504a20cc41da829f052a021448a89810162324c257c9ef29a226d2198c79b02ef0cc40bb84ed09a6138c0b7854313fe12bc19e808119ea03dc46c8561132512be4ec89070b9a0ce466b8c070532280c40f8970866305dc27684d309c627642e689af0d6a12bc04089070be20cc43f844af82ee13b426984e313b212bc2e6c45513cd12be1e183c50efa138c0bb89e702de13b4269876308ca150c4ff85170ada214c41488471aa6353c4b889c30c5a5334257843e8a3716bc1ef85cd2809134e0bb84e3140112be2a6839309a505de276841502ed111e22a846113d905de27684af13ba12bc0b7854309da05dc4cc83350d66237450487dd0be2243404089eb07c6104c33d4177895e05bc2a188670cee13b44cc8a0913ba1acc3b283350da22264421883113d61efc1f181770826111a257c16f0ec61cb40c987e910ae214c41f88951052146c44888cd0f2a219c4ac86770162552c257898f0be20cbc0da88f3130e187c64948918ec61fa442f880710ae22540c986b302de0cd43648c091ad60edc33b85f110ce237c460876f0692192a433c3c3079203dc340c54d0999146e3b187e910be201c2a1851b116a265a28dc7630fd2146c258898f08261a023cac1930ec61cbc4c7472d8a8626344ed872d0ac2234a396c98d07860f2407b854d099a19dc364c193066a12ba340c8531052215c41f87bf07c605dc223465b8ec61b222a1c5431c65158628d84b089a71dbca85444b878a0f243598eba877f450c84c825b234505be0b78a1b134a0cd43b284e3140e1acc1e183c509da28544f181931d8e380c3f484af1ad60e0442b82ef05ae17c447287e718ea246407b89b9067a1cb4812416f877e05bc27184ed09a61d742258561140a27840c986258e5e27ba2b0c4e30d661ad44ec85610442217c4038383066a34622b0c4550cf1112e1df816f09c613b4269844b0c4a226442d84150441112e1df816f09c613b4269875d140a278428c89ef0c4e02ac225451988aa27ba269ca1314023aac3ac85610a32134c4488625866a39f228cc62713d5134e1e383c910ce556c3728ede82df0efc28c84e309da134c312865b1d5628044ee89eb1cfa226444d8843100e1efc0b7955c8cb70e0c20a8e028c4b284c4f08ed913dd134e2d08029064a0cd44c08333064e245457689b4877f14642d0802901fa1d6427184ed132626644c68ac912b2263c0c984550aea215c41f94d1130e0efc192833915da23ca1dfc98f07c6064c3ac84550aea214c4148857107e1efc0bb844729a2261c3ca85611c0a219c31284d310be201c44a88bb04a20f149e484af1ad6196c1bb86810be2262c1df88f3047a0cf48ac4ac989da26643ca875909c6264c2b0898d1c0a116c11088531592219a702c3c707921b9c372898b1bca265a564c627131d1e561e283c90d661ad476745198a320e0c1c389248a3316842c786a309da138c00b934b00520f0c1e383c90f2a38145648513099a3c0408f811501ee14641cf8de50a1231e4163936b133a42ac4c3844d1326263c4c688c512b12b26727829512f2256456489809c0b1e5404285a10b1e1a8c2768e3b1c9e0a7c7024e4f8b42163c2ce859707ca249456484769c7700942ce83c3078e) (ReplayFast.packedGroup 6 0x215c3f38171053e24146fe81bf03a226b4118c32f060d05c60b783c723560dfc4c84157825e14941c28230825705dc1e3816f079204c44e08de513ea08d43ac815704fa05c446b852307860f1c0b480a3126e0e1c939812b084e4a0a13ec16f026227040bb87590b42163c37d86a102ae0f241e38de513ea148c0a385571bb508d60b7813113821bec1e483c71bca153c0b8c5a10b1e05bc37d86a107920f1c09889c11bca27d42918d7d04f9055e1e483c71bca27d429186fb0c3624dc0ab89f70a9e05c446b838f055505c609783890281055e30b89f90df60f241e38de502ae051c2ab954c82af186c49b80a311ad04c60b78157046a04c446b81710c36028c49b4171846a04c40b7815711ae0ab42a089f50a4614540bb87590dce05c46be89910e16229c44a83350da10ab6098816f02ae05dc11a87590b42163c0b886a11afa27dc29788d704fa0ab41e1816906ee49d2156c6e7078e08840b48377250908862978427085e1cd4110427d87860f1c1be4131826209f411a8177055a3a62098c17702e2055c11a827d06f615042d0858f02de1a841a585350d061d6437383c3078a0f1c35986af0d621ad42a188bd02620ee41f58577255a19e21a5c5350d061d641a588a7112a1e1c19789b109ce0d4c4d7437b868e233c466427d846a14d40bb868302ae16842c7816f02e21a841e1837b0832388c13e92ca88330dec11a81770d06055c2d0858f02de05c435084190a820f0c1e283c70aee235413e92ac88330f141e481c502de13ca1f5c3c707ce5264423857711424bbc21a870a87cf10bc1e7c427123d0ee61dc83c3078a0f1c97d92cb25c6104c20c83cf079a38041f5437b846a14d40bb86830b42163c0b781710d420f0c1e3837b06fb4bec965842f26410dee1e283c9038a08d40bb86830eb216842c7816f02e21a841e1855702d20594949837b1326265c1a9c5350dce0f0c1e383c908d2147c96292f5108e10bc450870a855b1b9c0c982ac86a3144c7118e12846b055c0b888e502de27f411a8a150a82384c0b8815711ca08d450a8541141e05dc0b789fd13e2104c22583c3078e0d4450c954d13c615dc6dc43518ec2173211ac17102ae23940b789fd0ad608d42a78e5b13c508d62b5817102ae23940b783c5078e0f24715823482af0d441be86e702e2051c0b781570aae0d342d0858f0d4205dc1a983e7096e55343cf89f9115228d21f3c35106fa05dc3ac812d02de27dc0c884a286a71d641e183c90d064c64965870d092e1fac454435182e2051c0b781570aae0d340bb8a0f06a2285432d8853108e353c4f8435182de27f450784e7076a278a0abc1570dce0f9c0a385a10b1e05bc0b886a100520f0c00b83c7079227f40ab86e30a1203ec6be89a50aee038c82f9057084e411a1a6c53b0a6e27f20abc3e702ee05bc1e383c906a20d343a087490a12144c1ba857702ad0d461e383c90e6e15e4284434d87ce0f1c1e4834d18f214443a185130aee0dd40bb816f02af193c0ab8759096e1e7c454870d146a1a0c4fc415782e205dc0b789fd089627c450c85630ec21884456879902ae038c4d2434d82f60dd40968177069a144c3b2818f096e1e5c3cc87ef0ffe0d441d982a9064a0cbc19a831f130d0d361ba814706a605c41a643e782e205bc1e283c909fd0d4e1e183c704ef1aac9419273085a4a5a0b8c27702e238cc2898deb024e3adc0bb8765031e0dd425b81410f321ffc1d98335133109de0b88e330a2637ac1e48d051d6e05dc46e835304ee14e44608465010226721a9c45111a909de3b18e550ada215c44a88d30be20ce436a417184ee15840b883530a4a0f9c221817702de0f0c4ea89ed13ca17ac1e6843c888715841a9852504ee05c40b7841307860f141e3857725664b5497b83fb1c4a275a1f3c27708c605c21a9c56102e205bc1a985130a3a0aac46b839513ca104caa68937078e27e4151844886a715840b8834706a605bc2d080290b1e005c1e388d70a960aac1ca86a7058e4d2c4c889e50826484c97d82db21e10d4e2b0817106a6152c2738e25076b0f0c1e483cd06624b0423489e686a709dc2b0817107860f2427388d908d215dc960827d879a234a13bc1710ee215f4312851302e21584374855f02ee05bc1e283c707921d9413b89ed09ce104c6a78a0318d21fec35992d325d6110c435427784ee34f40b842778a2605c43e6856104ee23244b48d4f109e1e8425b42778a2605c43e6856102ee09dc72a88d50c4e0f9a13bc27d0a2605c42b08177031e0dd4273827713ce20ac22789d884ef1d9409886e90abe1acc457884f0ff6201c3fb886b076a09dc1a9427d8c4a144c2b086e90abe05dc0b789f90a2a27946a787fb04fa25b4313876510d51896289856102ee05bc3b086250a2a18e431089e48a2b05dc0b783c50792145231ccad913c918960bb87610a2605c43e685610c4a395431c8ad911a918e631088d48c4b0dd40c785130ac205dc25b87970f32211c3ff8d4f115e192419786788b9b188456c456182e205dc0b789f50ac2282c2e687cd11b614dc1ba812d0ec208c4152829d1212531c4ba45cd8ac205c42bb85cd141605bc4fa817707860f1c4ed83cd0bd64d5495a45cd941605bc4fa81770786276c1e685eb259915860b8816f08c61f3446d812d04fa25d44fa877102ee14dc3b283750462)))) (q (q (ReplayFast.packedGroup 6 0x5bc2d0858f046209f4353817284fb0f0c1e383c904fa15dc959849525e109f61e183c707924abc24a92ea82e70f1c977857725f505c60a0812b026205dc0b785a10b1e0f0c1e383c902e605c427a8de51d6e1a844e9868308c609f495f417182e608c4095817702de16842c783c302e21a841568683123e10bc4a542ad941e104c4f84171826205cc0b882348557152c0a0816f0b42163c0128017014a1a9c1104235938e104c4df42318282144caa64173825605bc0b981558a2638d4719815482e704c41e383c902e637944e58235046109f61e68eb2846b0f241e38de51a0a37ac376843f0b1e16840b781410256049c09888d104a20aac2694231879205cc0b783c509fd08863778391227d05ce0a0813102de16842c78173046226fc4f482210aa2153c353823484831ad419786d0846b1dbc3778f3a844305dc3b1812b02de16842c783c3046a1a844f886830dca08849654235826226fc0a0812b02ee05bc2d080290b1e0f0c00b83c90dde1dbc353898f0e461a1c1c980fb283108c60bb812b0826150c198899682e7282420989ea828304ac09883c7079205044e78de5141605cc508846507860f1c4f6845108264abc1e689de82e705cc1e483c7026205044e78de5025605dc0b785a10b1e0f0c2738c6904621f343508a190d064c749838435258908c61e483c7026205044e78de509ce04ac505851d13be15dc1da417382820f241e38131139e3794505816f078a05cc50889ed0826139c6348a0325a60f8c4ef417382820f241e38131139e379450588df025614740bb84b1133505561a6853506a223920a0c12b026205bc2d0858f02aa05040b982311c66271c28e86a7048105ce0a08155025604c40bb816f0b42163c350817313a508c60a081550a2604c40b783c5079208c475b89cb08be2dbc0e284f2846308c4289812b026205bc1e283c9138e08d4234854b1386272c0e2845f16dd05060aa816f0b1e0f1c1e48de5028209f415682352966325a156c141079204ac1e18a7102de00a4ac0427d82820f241e38de5025605bc2d0858f07861a842ab816514e105061e483c71bca04ac0b785a10b1e05043508e1304810506095816f0b42163c35386ef07920f1c6f282411c6a1dc40a0872284830f0c1e491f323ce12548e0423587860f1c2a882352376476421a8577274908d61e18235238a109c2bb91e2846b0f0c1e38b43085e15dc8de423187860f1c1e491bf23aa10bc8f541738d06185c8fc4155825604c40bb816f0b42163c1e183c70792055435986b5032237940b98e130d42112c341861704fa4c0496883e70a9d05ce0aa83c90d5a05bc1e28173106506461e283c9138607144d3415582ee1d840958131078e0f2411a824106a6117c11885290ada13d46f28d051bd6215c42a88d1024e22543cc8191055a0e9c0aa42ad826205dc3b086d50bd63aca155c13102ee0dbc70382ac846304c412082a3046a0d4c22f817702560cc415681770ec208d4120813105460d4c22f812b1c6a15b442b8895053a0a943f3834b02de0c1c4968085123a23ac1558dfd0aa206fc0e88c9712520aa41184307846a09040988353054605dc3b0845f025638d42b68857112a0cc414e834b025638d40bb816f060e0aaa198c3350ba50aae15592970cee0e9c36843078aa20cc418343538b42163c2ce859713960d4c15183e486a71bbc2d0802907220a9477788a312190d2e0b785a10b1e1a9c31f863d0c32090411a81770ec204ac09885a10b1e16742cb834b0d0e1b3444c885b0ada272c1f286ef07221c84a5b8eee869704c40b782ad0e4e154414e8307124a0cc668d8958860f04c4051892c855b262c1c88924848308d40bb8761025605bc2d0858f078e0f2435082411bca384c2a7827d142a117c2b68857112a0aac31e8d7d0d990aae1e183c9076d09f63418632848316842c7816f0d4205dc3b0812b02620f0c1e389cb13a614bc341861726024b4499082210a9e1b8c1204235825604c40bb816f0b42163c1e283c7079205cc35082a3046a37944e986830a6a185c9749301123e11044df42358b42163c0b786a1025605dc1e183c71c2608d4341861726020f3c968423592a6283c05189f10aae0cc44f1417382623adc0b889c7025604c40bb83c3078e26ec62289be82e31bbc0a0877102de16842c786a70e4105061c88393087d04ae098817702de14544e0812b13fa05044fc876102e6235c11a89f704fa0e440b882a3126d09f637785a1005209f415182a5053a24dc48288a312d909f615583c9078e37944fa817311ae1bbc0ab893704fa187c31194f712d909f63b887250aee09f2155c45d13ad09f62af83c3078e0f248e991dd237a13e421794a4846b05bc09889c1025627f40a089f902ee1d840b983c9078e37944fa88d70a4a12c44c84173828e0e4c0b982ab12da152c68d89f713ca24dc0c98621087505ce1c981470556152c4fb851308be15b4429882907920f1c6f289f51aa627920b8c3c9078e37944fa839102ae24da0a0c16f0262270409589fd0dde16842c781410722134a0a0c1770eca05bc1e483c7026227046f289f5126e05c446b812f0a4a0e140ab8141052a27dc69e896c82e305bc49b812b13fa0f241e38131138237944fa851502ee00942ce8137072652fc64b817304960aa4289854b0c5a27dc4f291330826) (q (ReplayFast.packedGroup 6 0x276c4eb84691de20594095801f0b1e165c00b83c924a60d0c0918341037623fc0f38b96845b0a1c11a822c850f13a4095423582ee04ac27783c9078e142439b857d1c66388c6f280250b4200a42c7801701f61aa411a828708b2279446a8c5d13e10a1e2d0858f0d52005c01480fb13ee285462e88dc846b16842c786a902ca0e6c1948e03251e27dc3448a14845b05dc11689d913b6275425789d6845b04ac1e384eb1d2a27720bbc12b09e205da10ac403246105de012863508c900960bb812b042a1dcc01283430102089ca2a933682ef08d410a816502560f1c1e4899b09d213c42778343010228444fc81771bce31a450c8de5045a151c4a64235842a0094095801f0b2e08d40f49586846b277c684812a842b00941438215003e165c0f3858f002e08d40dd8cd2846b048c0128287042a08d400f859703ce25f463d858f27722f9a11ac12b003e165c0f39439053225944ae896902e225e40c9876b08aa15d442b883f09d253444b84215855a0a1c11a801f004a165c0f38307003e165c0f3943902e208544d98331135508561a581c104290d2e4bc8969066311541344215842a0cc44bc421582ca0f0c1e28269273220043dd8a6904290cc60b2812b13d6351c3e487e72a6a13a4500430782ca04ac4d4943913aa25940558627038209fc3e487c70fce1ff4a9a885113b213944ee42ad93be04ac15684f114210ab6223826885570f0c1e2877c850f007c012859703ce244447b943911de23fc4808627025613a427889070fc2243211ac01f004a165c0f3812b09d213c411a891111fe23dc483890d28722404477827d8c4e1f82134c165046108d600f80250b2e079c035858f002e06ec5f342318ed633520c8cf8f07f63e62098c3fd0812491a012c19102561aec1a0940d18ce0f141e481c502ca168401484f109de0094a20862d046227744eb82c7131a0d1c6f3813113c63a142e842318256319c012944109de13c435d8341281a06fc11880b10c5a05942d0802907860f24163826929962ce413e4231825613bc014801701f604ac1a0811f02ee319c01294410c5a13bc27886bb281a06fc1e283c9038a05942d080290b1e0f0c00b82c7037608c4134882104fa125411a919484fb05944fb89e5126e22ac4c842698b42163c00385d10d5108d60b283c3078a48c47c690bd04063b2a118c14700520e3cac08b64804b04ac277940d06821aec012859d1292055411a811f046208a4135824a846b04ac1a081052ad508c62d080290b1e005c07d8d8b297e1aa20c8c9df02560d041e283c9038a06440b2812b07860f141e484ef18d2490c91b83fb24b90646095940d0b4200a41e383c9032108b60b284471c0506466f282c682ef05941e183c50792490c91b83fd1f2905be35b851882cb05bc0b283c3078a2ca40b7816507860f1405e8bae82e7188c40b864282e313c4095416f875a0eac0b2812b02de05c427484f102e6241c480890d0e5e23ba0b9c16f02e251040958c6705323ad20b8c12b09e21054192816f025605c427785a10052163c0b9949b18f61d2439d80cb0b4a1b84a0682c714a61aa20b9c32502de04ac274817109de02c41d283ad07560e9c0b2822b02e605dc4838901121a241447d857509ee215c4298909107e1fbc2b394d111ee503408282a9031a049c1a74177804a1674126816f074e0f0c1e3820f02ee09a49389281085e4a6a0bbc325025616840148c8d0b4a0b1ca064173878e0f246f2823d127e510c4758937127611a4601417181620e9409580250b3a165c12882870ee650e4a3e862d037e16946f7824d0d7608b400386e082df0c942c7801702de02049a5822882df02040b7812b09e20c9405880bf08ca51f4135822882df0c9409584ef0052005c113933719ea028c07d416582ca04ac19285a10052020427889dd02de27541138ee1037e2524a068965058e351c1a387cb1d6620c4600416f825605bc49982a3052a277c684896482df04ac0b2808109e205bc4ef829d09c225920b7c9d5064a04ac1d38165010213bc4eb83c909d21684014858f002e0f1c3b98ee10d76503467a86e1058e56c41a38eb30262104c93e416591fe0ccc4c641558ee61b820a0c40922e904c64ec84691d6504ae09883c70792055409584f51bca26fc2278eb2825704ac0a081550b42163c0b781730d4205c4aa68177078e0f242ab8191046208d40b292f4846b0f1c1e48495071508c61e183c7256e1a0c4f8844f13c506460b9816f025605542d0858f0d4205dc1e1842708560ab434192d082e7055420a819102560f340b98131055626ea0c8c19102aa11340b981410ede04c41e183c7055634f44b091bb0c9e0a641a488fa83233adc0b98131055608d20b9c1412a9a05c620a8155825605bc0b9815502e605c4095813102ee05bc2d0858f07860f1c1e481910d420c1c2a785591bca274c34192f5256e059624b816520ad06460b8812b02de1684014858f07860f1c1e486a7060e064495892b70932560481e41918256163c2d0816f0d4e05cc0a0813102ee08c411089cb13161a1c19886c90d6a0642118c12b02e2163c2d0816f0d4e0c1c11883cd04f908c612883c707920d2c97a84a1046241421a5c251078e125424b823120ad0c1e1e183c707924acc978849525f509f6014801f004a005c497423182ca10fa0b9c1710256) (ReplayFast.packedGroup 6 0x11de00b953e88d3005ca294459802e5242225c017272d112600b93ec888f005ca6a4443802e508a21fc017268d10f600b9344821f005c087402b802e00aa21dcb41212d10660168db703fa365a20ac7430ca10fae0bf8ed4875f0ebc47643e786de2b521f2c38917f10f8e37688b0879f01ac40743c98cde140a084c5bd0211086610c8dd6878f339c01343c5958229e21e1c3350fb90ee610587ce876f34043ed43b58cce14021d5c537151909261058b7e82e717644134153831e0922011cbd12141005601381a1076a00540b9819d034209c40a983ab0b3e008c2118547076a009c0cf81a1126a24f4209915f225609d48d543958d5646d214ad1af091e469a0b9c3952a1100561d581a30342054c86f8295002a11343e683b6802b009c0d181a102a6437c14a89cd053a0ed41d585910046167c00a83b91392152c21189bd269a151c355817313890ee601381a30342054c86f8295139a0a7431183ab076a064c60e8619014624aa14ac1a30342054c86f83b50756009c011859f0e22028c4e48423077224ac2a38295138a145c43d43b9939211444de43b7939a117c4e443b5876a068c0d0815321be306c495837f13110ed60ce81a106e60dc41388920876706740cf8c8d02462f9a1d7c299004d0eb63b894f88757306c53d4395852a009a0a9c153004e06740d08295162909ee219927282e30dc4193880282a7068c0d08c1b12a205c40a9838906ca04dc461417182e2306c1d583430b46164449086a304f60e521d5c65f02e10e56013819f03420e5213dc27b004e068c0ce819f03424cd416d908704ea41d21cad1b7226209d48b3427b804e068c0cf81a122a6462c13a911a82e306740d08271004e0e5414c81710b46068c0ce85910b3e067c2cc81a112a224ac0a9875f2226388484d9145038209ec0f78927076236ac3fe89392ab61acc6338476872b05c448b88e711f2067405188bf071f063c51b437d827252220b8c171122e0df44db81a303420d9409b88e3004e070414c819f22260e044d04171834606841b2813702e20e3c1c188ca871f0e240b8c19d02e2068c0d08365026e09c40138ce7127a2fe4461437d8346067c0d0836706ca1d044394027888a009a1a7d42111e90d366ab839686970d2c0ce819f191606740cf8c7c869706740cf8c8b03fa082483d431da16642fc1678fe082a70ddc495414f86460d1203bc69d115d009e013891b00ee25ec30c82a3029e068c0ce8a7b02c6402c853918f05b2255203bc153029e01dc0138a7b02d255344bb831d069e1f0218ec14f004e29ec0b4954d12ee008c2cf852f0a2e260c4b984230a8d054e0a78027089a29ec0b4864712ee11444b3414f80ee009c48d819d03422c540a782531245053e0ce81a1025b0c7486a4077804e246c1bf8954804f306c0518153002e053c09689772a9a028c46385a30346009c0ce85910b3e166400a85490e3a14fc4b580fb26a225544b980770912259c07181a50826415c24a9050825b0df405188c70ed60e3c4c1834b12be2554096834d0cc10e3e05186fb02a7260c46389550736054c0b8897287171e643ff83ae86fb028c463814f0a2614c4aa6897686f710e47d7433188be1f020a7c14f0146231a0a7c18f12f61da44aa8381069a0ecc402885b029e038c4b584ed12ee51a44aa814f01c625ac276853112ed053e0a7834b0662257a1a5c1a303420e4486f433192aa0e040c7897b0ed20d341d988050f3e50cc298897712aa0e040c7897b0ed20d341d988050f3e291c276896a829f0d2c4c180a3118e063c1c4895506fa20143fe879f0fde054c4b9817112be0e6c699814f01ba0b741984153831e0df43ff888b100a1e7c40087e7069a0e240cf812f0a4e1b941bd93f102a625fc16e8c6709d2256c63a896e829f0e240c7812d029d0d3e4aa834d833e0cd4193897f18ce256a1a5c97b069a168c2c886a30d520d3c1a5437b8a4e3b5a1a7c98312aa0e0c33b8193069e231c1bd895f0dce0df43ff888b0a5e4f9a1bec3830346067c9e48325064e50844ad437b834606841c78c16869f260c4aa83830a6626521a6c97b069a0d3c463895506a625dc4b1819f08c21af44bf8c6710fa256a1a9c5a30b2213c4a6e435188be51d21a7c39518350d360d181a106de437c4af837112a90d2e27589768663068c0ce8cf121ad05c60a181708653005c194807929a90ca600b80bf015e5352080c0172ad6040408194d48633005c040856e860f1364a1f42ad84ae3822155cccd1506149c6624287a87e0c648ed41f38b9e16c40f985f884d316f42d790a482ef00dc0bb4235a3ba4794801889d214108b635c85e082ef22e41e941718346068437c836c82cb144428586ed0ab104ae095838307022a52095cc5f0712296a012cb1b144e2ccc590401f803e3e7c2019270803f0ff41fd8fa8802f04ac278801f002e266200fc025003e0a940b8401f804a15ac20a80170c6a059409588f3003e0d0c04084651f25007e00b8025131a15ac31a8465003d05c6012816514c63bc413440298b720f4a00bc177002e0aac0b283c3078a048c652401f87860f14035877c802f0a1c11680170b4200a41e483c71bca0b1c27a8513004a059409589d91d6605c44ee8ef10e9a215c3f38571281a26a200bc12b09e22774116802502ca005c7788572802f0a1c0bb802513b2))) (q (ReplayFast.packedGroup 6 0xf0421487e30ad236fc2d98da50bc6354468e84991872345c2ba819710160eec6d08e57097216242f441978676065c43085d71b75073e0448d6d05e23ba20ccc0891a9a0bc468940fb81123b441788d688113001c165803c800f001c21487e30976001c691803c800f001c0448dbf1d620bac07d41818406391207dc0fb1b09022604480071b3a0bc410940fb824200f2044c00705da0bbc116400d88521f8c2338e0b0966161a003c22f08521f8c00680071c162f8c7374007801a00f411784290fc602247378e611092349461c800701f6131472840fb83fe1c241178d5d005e125c0b34089801a00f4044821d10924f7ca4a858b1e5e4e9c2d040898e8a0604044836b001a03ec2148d370fc503ee61c833b007a1c2407d8f171c2e35347689415078201141dd85031e5e202c6f8934f0e0e07fc0e7865505f20b0a07dc03d08521f8c33485c101f5059e2048da7077503ee63f82c3002606ec19f88a4801b12d417780891bf606640064089808a00f43a7818b04d64d2c9eb858b042e0a4411d400d8ace15a438480fb0e0212d41778ea3018a195c1e08c390b5a0cec0b387a5048634b4017857f001a02243fc8e9e8487159c2b4803d0e1203ec38084b505de3a8c24c8657078230e410e93df292a3a5c2c4851b1a963a6a0b3c6031d5903ee1178e4d05de357201ec03d04863a4c07d8e7305da0bbc16840fb807a090c749822f1c9210a43f180fb1b320bc46b080cd097a560207dd3e1048600f4749822f1c9210a43f182a91b32171417880471ac203340b380fa85533a3c2c585c31cee159c20f82ce848700f41178e4908521f8c0c3874b0ace19a400381bf06424cfc16280210486178438e82a90b1616fc2128e771d1e0b3e2178e7e855319a421487e309761aa2121c03d045e3924334874b030e001c0df8321058a004c16185c126960aa43a2818104d60daa117c22f05aa0b4c16b8243059d0b4625a8d98859f36143848dbe848710a43f185650ace33fc2648d34845f00f411782dd048639cc75884290fc612ec6914243845e090c01e82dd1d260aa621482d10fc5090e11780dd055210a43f18243059e0874a3642cf845e10a43f180e518720b741548d4d28da07ac10b8df11c8a4f842d485c30b1e3b4431e84090bee09d4217846e859710a407287e2845f084c1178cfe84870394235422f88521f8c685803d0e12048416d8e92845b00f42cb42139aca00f40908e72841b353476883fd1dd101ce00781e4807b084c61c84b505d20b841068007044a08bc01e8eb104de061c3a5804d1da20fec1ef88150f1a01cca1b866d27b501ce0398d4c841b084c106874b064a1cf43708187037e0c84384956b15f5083610984b5059e0b842e081bf064a10a43f185650ace12ec106822d1afe3932116c4290fc612ec2e0874b030e0c840ce874f0e8a06043348d6f058a0b0c38e801306d64d2c0dd8243002e089c68e822c841b10a43f1820d0d4e19a4726421388521f8c2b2856704260b2c16f8dbf05c636740b38c0a85bf084c16582e705be3ac421487e302ce303a109c00704260c942f084290fc60b2c168c71d0aca159c25d81690aa50b2e1658dbf05d23542165c2e505ce3612109c3250e96061c0df832108521f8c2b28567042612f416582e705be37d475842cb84260b4421487e309aa365207dc4c701f5084e19284290fc64cfc6858d431b2a0b2c6ce40cf85ba3c0a039c213005e01cc067859c8bf317e401b80331a2517e66b4802f1a6117862f085f91ac20b7c6b245f985ca0bac73945e19b3235441708d9c85a30b441668dbe8bb33b3431e8e268b0f159c2b4846b0e02161c6bb45b38cae19642d98db08baf18043018da91a1a36322e6c5690ace39643808eec8b672f8c6ca45a18b423b422d3c5eb0bde28ba2d2c4ef068916862178efa8b3f0ce464845978b2e35422cec0510079165e0908d9885b70b6c6cc458f9cd60b7479745879e2e0bc46d8446b88d636146a882db1ab911ae2358e6f05b236fa2c1c29d146110a63fc885d0aca1194214457f80a2014c01e45758b5a16c46df4429885210dc2188eea88533bdc2148f048ae71d24a81453f8a7e15f220cc753083114b60918c9481df114c077450f8a5a0bc42874571892e126493984c5253d15be29787c0801319642d987050c061a4444487bd0faa00222b6c1430df21a6c1b480990ac34e3c6f245238a5e148c635455f804e068c0ce819f0abe158413a9073224e0b6c88c45638346067c19e9420869f068c0cf834e8ac3068c0ce81a122a2421416d915a8abf068c0ce91a521320b6c8c4454ba01a3fe416d8fd680cb019443445498ece529a2a3d28108624a5204cc0990c1e092a2a2c137072605aa2a1c6210546186460e4541a1ae0b7485645398136027c21e437d8a8a0df229ac71d0cce020c7f24527840a16c4018805327f2394a239c0c508e50a063138280811b023445b451fa74e379228cca3b0bbe08da28ac7490e761b82281c2171b0206ea280c5fd0afe17ea0b7c5d719f101de03b816e89ff0cd43d14017802e169a27cc0171b6513de00b869489eb005c37841ed802e07b209ec01702790a3600b828c89d7005ca9044e5802e548a269c0170add12de00b884080ff005c03f44b1802e161a257c0170b05128e00b888c892b005ca9e4135802e04d211fc017047d) (q (ReplayFast.packedGroup 6 0x3b8c762864b0ede33a204cc4c904a2435412b9087298a162c04c90cd28ce12d228dc4c90a360954131909304a253142c99107017a31bc87d8ec51ba60ffc876451b8992094486a8257210e53142c990d3017a31bc8678ec51ba614361ff90ca8a0707a410981372a1d13d612a82632125135686984091e99134602885cf042200cc2d78e788993097c130929b099202f47d5825104a64594a62858b28ce49cc20480310b6254bc7628f0d0c6a088c2ef847524f51326130825f04a22504a62928d253619342c98ec508160ffc7d58dd324f5131e19e9596898b39b40f2818d2a1d12d621790c88967519c939449b82ce07a224cc11901bd12460c680a488e70334015443b88e610ea185c30b16bd0ade17282e92151019671c8065169d06a615b81a8891f13d4284448585ca0ba487e447385e23752238cb3f239d11be851914b04b647c217fc70305fd11ae06880de80471b3c011446185e240c2225cb5316ba11545aa442b832e0b12214c38918ed108e5d98b93173e2d345e0827d16ed107e5b18a3316ba3be455743df83320e7a166c3df05ca0b3480b43dfa04e0b648fe43dd827e0f4e09d802a878351e45a191d9084e47121ddc3a3020a037a1c5cce106cd0dae96381d51f990cee05880de85fb34bc2a08fda85f71724632846108ae2c5a171c245027e1f1484742e181da000c441405f80c6017c06f41c981b219cc0e440eb8b7a03aa16fd29f16621284707403f807e359a014c4a1109a4f3c01442db841a056c06f42d1834e4292167c2cf05a2418c24d904085a3123c2489046859f29dc8344195817604141a0940d01be12c40388195026a02540a242cb859637745c742cb8c323b2215ad0a923ee082c7c142af88461084305850c85532bec56d8065865e03f2001c00300c905be001816e8527000c6c84195800606520aec00302b909e6001827880e3000c038427580061212121c003052508be0018664845b000c33142258006341a109c0031b6908360018b44839f000c3c14199800617420cbc0030ce10636001950c8317000c2254187800654420c0c0030dd5059e00193fe82a7000c6aa414b80061bda064c003019103b6001875481bf000c0c640cf864a1fb406f8bee818b063c1c0838b02a5030e001809f013610f405183a501620634a8684e503a61eca003c00300ca0fd2001c007000610d421387f91ded000e0038003187235e469d4003800e000c61c85af023e33fc6bc8166801b07044424007800e003400184290fc61cf42b285690e9612e44cf84f2801b0f74003c7f91d723b346bc842b1d79000e0018325030e06040924003801a001c21487e30aca159c69b80c31a2e34c42de80390302344c0c58003097612a46a68d3f018a052c3d787ad0f2621e406780ec8297030c21487e30302344c00184a91a7e031425d8d4d0cae34dc698818b001a345c01c85bd000e052c5e584290fc6003468b85650ace1bec2aa8169032e34b2001c4290fc634dc69881811a26062c0068d17000e15942b38551028e05a469680030f5e052c0cbc25f1a41000e00387930005062e21487e30942125c6a68e0b1a7d030e21487e31a6e030a0c0c429195e1f8a061cc390afe030c0068007024217e467f818104160bf42f24181800e10a43f18da10b5e10246028db11c162f8c6df803d1b29059e00384290fc6301477f8e0b17c63c2401e8e5c819f31445f040c3830e030c06e8124818700346cc8d2908521f8c2b285691ac212f427986c70062001c21487e318720cec10594fd1a6e102473b403d8b72033a008c65905f60ad44378d70801b00343849408801b004400683432849003601e80111872085c11281eb096a030c01b848d001a1d3c21487e30e7a12a469f81671aea34ea0b3c0c50b5e001ca0b40c3987216bc01b8d210afe10240618e45094256dc01440c3800e10a43f18e0b180a38da01ec03d0022389c0c5874f042e0a441128c39000e1cf432585d917aa09d46ff826b298a162c9ea4011802212d461c870908521f8c3a2873d008a34dca3695650bf23b3474b87211da216ac382800708521f8c2b285670aaa153c0a384a90f863b02008c4b51872001c21487e30e8a1cf42b28567006e0114a3695650e42059c24684a9276a15540a380c301da1e4440883bb00223522061c0c3018a17342178f1282cf10a468787e281f7165435340898c7a0ab201ec42914921f8a008c42f1a7100360fc8166800f35e401e800d0316001c76d80be800f001c137800d807a0484044800706de10a43f18587032e03ec6df8d51093200343638c390aea00446d681811cd236820c0c33b08521f8c1ef83fb101a1dfc15785f280230cec06284990b660ffc0088da107be202c408880d106a21e43bf847308e21a2c2f984d10301004621487e30972004465884411b5106063ad86e50852156c31b863b1e390036044858701f635446df8499032e0f84006803d08521f8c2b2874b106612e409185f91b42345c2dc805307fa0f4c40a878d00dd03ee07d82f119fd03ee0cb83e1001a022401e84290fc615943a58d85006a03ec25c8c390aea20cc36381230332082c9b340fb8112065c1f0800d007a03eca0a85bd024606641068053056202240c04197801a02242b48197039e50fc68e8225187233fc0cc81f105e200d43c280fb282a059a0cbc0890b0e) (ReplayFast.packedGroup 6 0xaee1cc82bb071505be007816e860f000c1f9429f813e0b92148c5590aaa12a46f24063852251543b7864d074a01541288307017a018c082833a80c7094402a829128aa1dbc183808f28aa1dbc3bb877300fe09cc013805504a250e46e584f509a2018c023826115f20a7c207cb13081e2c3225ace0316190a4612880b104e6009c02a808f09ea0244052950f092a011c022829109aa09241dd429184a201fc05883a500aa37dc14887d90b0212d227ac273004e057c04f84d089ab01fc9a0825104e6009c031808f014a011c25ac2611d210e4e3188392893b12741674401859e1284a0c439d8b360932122cc3b188214a43e0421d9542376203fc251043a091403f949a84af050412b838c872709cc01380850c5e098e00b8514848b087402a825101620e741318397008a0912131c39304c64f821cec25104e6009c02a80c3073d0db60c393fc86d31c6c076430786b2057c1ce416f82de0fd2182c305208a3cf41fe904c860b0c1420483fb1e710c1679b8403207509161398027074a09141ac82df887a037a164c24d0b360b2210ec08104390a5e2ef83d084c30a24130838c84c7162c2e5421d843a08a412883430109087602a949b045202c41398027074a0944061821d072d095613980270506091425a42538d8a03b20cbc0ed06da065c362424986b20e5a10ec35904f1026636c86df01d9015602a825127ae0874128805527aa162c26a94c5009a07ac00a82491d8a18d4637812d274e089c67480990bbe0da414b82df088249ea124c24906d20a5c2008405017a268a124c25504c646148b784050812268c05e8f70843b094402a93d50b161354a62804d042e08741828369052e0924200825305bd0c1612a8263060a0c1a26ac25100aa4f54005808b0b16011400a8dfd2936074c2e5802b027613461d2843d067513267c5922507fa489a259c189017d11d639f84258ea2192a200c2df052e1004204842488db06ac69584091d51043e0878480871b0e346f18fb707f63f02220c0330b5e11d20a0c53d088205047b6444187f60ff47b74401a536102493943ff88023ea41ff8fa48803110493c8401251511061ff844088d732e42368a7e87ff0ffc2058fa08887045406f401f803e13249344441880649da212c25722c50da68b1825725350c1e12a8263221e46147b8825322dd0b7e7d582571ed10a5e8ae825724e5094e3dc829709a109268868257225d07ce28a9502825b1dbc325800b010a110c34985148133095c8ae842f22bd018e02280b1037e00b49db85890b16002c045949b014a09341728063031901fe00593d480f704ec06f405580f6015404c8251016202f403f82910016519c09681f304c6135486441f3825a01ec1288099016201fc148800b28ce02f402a8ee2825b01ec04c807f287202f41118e9080ff01ec04c80b1025a023c02a83a5002a094403f824904c607ca03fc25101320e9403d80b1025a01fc14682531b9602f402a82df1e9a4354865802f195a434a16fc25101320e9403d80b1025a01fc14682531b9618d405e805504c63d5c876802f05bd0b960f384e5087e037a16fd107042211d42d494670d3101fe03d8099016204b40478055074a094403f82df03e702f47a6801521a6135420190c92196011c0f942df80fe01ec04c80b1025a023c02a83a5002a0944131824884bf062ca054249817a3d5c8838ee30806011c87681f3814a50fc03384ea80ff01ec05e8099016204b402a83a500fe3d3486a90d3042218f458781d30316094c0178cad06d101fe04c812d04a23a440f9809f00fd07ce04780150186029203dc09905ca097c16f812d011e015412880b128721ecc1488bf300f63a440f9850d21a507ce02a825105ca02640588291001650e4318812d011e1ecc12f807b1b8e1d0c0f98bf305be098c12490ed088243d2172c64d05ca0b7c02a830704c6434c1ff83698bbe432a183d10707fe177c87642e584be020474842df80aa433c13190fa80b3016416f8f4f0816438a16fc405080e3d52142c387070a2a2212fd3a9013105860b080de83e7183c21281f30a0e183c9f981f30dae0da2096c05509ea04b2129c0551fd2098c7ed4249853e2c62119c4851fc107ce047860f27e6147c21241cd880611d203fc2a3070a2a1203dc743002a00ec03d807f096e0da202ac26104be0264139825125360814119912f01620a4400580850d8e01549a7886d03e609242594055839a01547d58bf324f508ce12f82612536094c8b2808f013209441418233049249cc0238285017a519c7d580a50b12162c20185cb24f613740c64285a51a0ffc2ef927a84931014204928d017a3eaa119c26104be094c8b2809905064a6c2d88205011e0e9400a8251049249cc02380a5028e519ca71954f0b1612342e5813700be062c0159037166203041194249850a3eac141929b040a0e94124828d80860a32124d03705be092417282d9245a4824187866905860b141ae846a8493383c124849724f60c1c948428d8316023402f4285850a0a0c94d85b1040a023c1d280150076016c14680c10316061c81b92910a3649cc052814709ca212c0b58b310ae208ca28dc4971c1e048c172922c85bf0b7c81b44c9a4f210247d0446188c24a3a25ac43d031900e601c85b108e9026626482510a36026412a826321262ee4a62858b28ce))))) (q (q (q (ReplayFast.packedGroup 6 0x159619c832d16e90f761d083dc83e300b469381f11b2d156e5a58d471739153e29c81248a8300b40b3407b890201ea29ece03171901ee64c86c107e100ee01d807b005514ce5898b0d0a6628921eec3dd0931146e8688fa704164a521c3c37f070e299a28ac5170a6228a2238c52f08e10dce1b9838514a914361d1843f0056037c06a83228a03057c00340038fb2000a262caf715a62c8c58b844f118912de3b28ace89472c9c2928a2a819f033ca9344718a7628aa203c4b70056061c25144038742037a103cafb040d0006000864c87a3005400b8720879f13a423d438b80860832125ca2f065e288a0e7cba1039e102c203923a839f3e342028f9880e74edc0db858900e500e619d8e408063183407640018072094423180310ee600041e8947d0c9618ac9eb80b9017a0e8c226800b04a2092c58a8b2516920e2c238840309222f9c1e7819f098a2fec73683970032073a248ca5d16190fd61188b0c87bf310477e8bcc87a300c43b98251011e515432e864a800300c43b986c70072002c1288635017a4f5c23a94550c9618ac5dc8c1104962d2458a8be7071611c4201850110e21e2c000438b910639c4003400d882600321b4cae515b62b1c574827d15c10d6694f9273206e00f490442a98b123b4a14fc4131109081e15481df867203f20e6cafd065e2cd2018c03904a24f5c01841a1a3663dd420491a6806302f4018824b28fa002c58a80b9007209440d083bb020a39940af800f072e0f7c5fd88650d2d06860058b1504a20d141c583bf040e0aa2018c4752a8e02e405e80390016094431a808f021e00c41dd810506aa07340d083d1026e33a40a9804706d1068604781a100720944abe85cb17b6077c0ee8181053e0e14417435586b20d521e8d5470ede0664a2a865c86ab0f442e54031868a00c406782a8806342648d18f73232e4684a9385b70061099657c8b130ade2c32125c00b17ad043e04781a10172372c087824b001e164c1fa41cda13646cc7ba820b0399096e0058df31c7e096c6c74039807219320adc1ab1a3e102471e403980720f6c1328355002a002c128850d1b96011405c847519b2043c6f093d5286a16241fa83f1000e1364a87815b09f629c42668c30821f023cabe810f09211436040803907b609941aa800b19b22ebc1289435227e33a2132c03906aa18d40f5800b07b6469c8d985af04ca46a42ef91130b9e020428644eb87b6469c2d781eb09d646a42ef91130b9e02f4286cf75006610240288e7889d70f6c8d3826583d60fec22080811ee900e6040822306aa005431a81eb001609443268b150172177c0478b810c96073401c9467008e162c05294c50b96074c0c6933901a200aa01cc00b175e00e48528f47213e110484e403980162ebc13291c51f0247d401c91ce839b426c8d98f75235216c4018c03103990da60058b6904ca3d1c84f83fd213909660058df304b2363a1aac25106aa13ac0228e65033a193423a80b9052e0eec21e809b073e52141b44507999632145558a8289d702041aa82510452088c19e864d28fa02e41c5ccd909d61cec3b783df0732063464e838a89d706fc016849b1ce20e4a155caa10555135652b853118810efe00583be86ab068412883550c5a030c1ef435584a202046e894c52afa164c2c5835906aa0cf49ea84858426088a1aad57d06aa53142c98dd10102551c113830d0a050f460c08398846708cc24282e720bd0b9604a824c839f057c04f81cf05c90f1e23b80be876f2af40a9433f889a380a069c605034a034c7238605034a0ff406942a1852e0236021808c80c748f47cd83fd2491002e19f800b00c631bc150407b887a01ea16fc0b7007604d404d82de867f02040054261a8961b8435d81e8845f1be476e41d9876e2d845dd90ea82a7090c0524055845e4ff2005c15308ea193400580550136027c0af829703b2067421e41d980c6054c005809b013e01540af864d08ea0a5c19f8251078e3c34130810f03b10cfe111819f087909860318251078e3c34087826080170cfc128805502a60f7c00593b700c62ee4a87888307a23c3219fc25100aa054ca8783df00164f8419f839687bf192c3b7839e867f054c031805504a2088c11483df062e0cfc1cf8085810a06621efc1e910c617741ef44158e6e1052268c2130b12519a001c00307ed112611686a70b121b1218ac05f03c1095e14b82430289054e18a83db00aa0c5402282511cca094402a8153062a357c0318ec5008a13549a5858b298a095c2c484d10891135639f83a10e8e20da268c4dd052d112618a80631d8a0114128934b0b16531412b858917690c5603182a1044608a4762833d00c6094426841d988920f420a9c0631d8a054c022819d00c601541288e8307320e7c9a58c6d026e026c2c4858b298a095c5da8003017213ac1fb415380c63b14150805504a2088c11481bf005a135418a81d9061e054c1cc839f026e058c14b8bb50efa553c3ef44d584a2018c76282a104461346acb83d104c21126a6280470b164d321c9c16704250da61cb8091058a355a15dc6b51b9d0a8e38b836880ff564403f42978172037a0a9c2a31d1901fe04985930425018e03f829700c609cc013805504a2526c63d873b0e86002c0a984490576048c1c9429780c651f4031807f1d2231ec031807f04a2177c14b8fcf04ad) (ReplayFast.packedGroup 6 0x67c192812317ce245c12a864c80e71dcc192800f0c9a11340918073023613a427c864b28aa078c1f880690172028c13584470d1e02162958e0280e7048c3268773001e13e4325847528aa078c08d86dd09de0f3c03480b9013a0284a718e5f080d019652b8389188d003e000800f01c201cc0558065021e118c5ae8335177e005c04240ab80e60384007800100ca0744087844d02ce1dbc00b812d02de1d8c0c994f3066a214c59b8b550f8e20a405586270e5e354c5ac8b5b0d8608dc28c9391037e032c13f416f8ad6064c3b594f302de214c36182370a321f1c0df81990196156a0b3c065021e11340078073010233d406e81d1043e03840008085025a059c3b1808119ea04141d1856b032653cc19a8853166e2d54414872f1aa654145ac8b5b08221b0c271851911664f2c40c84690ab1059e2b58bc7173a2d2c0c9876b29e614bc5fe816f10ae0f840e284e31072119c5d4866b094d04b65c8833516a5043e0078073010233d408283a3043e02fc05680af00860982042c073001e020435d940d09de0554334808480cb03840008065001e01cc0408773044e08a4a8181f328aa20744ab956a80e703840398001025a01cc00080e10ed6043a096cabf09e2329a087c10f194e04141d18001001e01cc0c988e70ee6319c55a812d156e13a455d872f155a51f405881dd0676065412f412da706059a087c073000203845588327155d038600782a90102197c113822907b6177c070810f025a2db2087c0e100020aa4007865f0c9a118c5c68b85025a043a070c2a90102003c113865f045206fc016804501c2041467a81d704860986234815281c3003c154808104c2197c113864d08c6000422681bf01c10aa6130800f00e600044738ac30c9a11342318abf05c204b466b42618ee6003c1548081044e08a417b894903ae33d44ab826085ef003c15484ef010208a46e4822709d250fc00b84f10ee6000417b844d1bda2db413e42f7a70619440da8862855313c40398001157e1dac0c9864d156e2ad4170881f155a1cbc20f41d183a250e200bc65f0ede11d4aa384f903e6060400b416f97222d2c5df8b9d0e5e2ec205dc0bb01bd02166b78228801f0004192816f033e06fc326844d08c602141a1833d01c21dbca2a800e84370ccc29e400f80020c940b7819f037e193422684630bbe021410d8343067a03843b7802d06e233646f6849b175e553c00740e185520d5406180e10ad2380a154cb5d177e2dc45e087650d6a0e0c17b427d869a2e32120c56901c1021600080730c9a118c120881f04fa0212120c64d064a0b820dac1bf005a016c4ce805e82cf06fc0168e41082a059a0b7c2a928720c9403980010c9a1134231827d010a0cf41b88463089a50e400083cb168e2dc45ae8bbf17321d94313816f147a0af44008805107e225441881b5175a090434384e3174905be040876f0002088c026847519b2551c3258ded0c5605bc5d743cb889a1dbc00083cb1bda335a1e5c44d0ede50e40008b4b173a03f426d8a41079653cc1b7885327463cd21b8cb9116a62e345b386b509b6174c51c8b870a9a03dc2a2872a810b0c945568aaf068a2adc55a8abf0156189c56183cb0f6e11541b88abb19ae2acc361808484fb0d041a18abf15622ab455a8ab704fa107e2748aba85530c94154864d05c20cf40008463287211341aa8b5d17822efc5b8832b16fa2d1c5cc86b5171a231427f8bad031e041c51e80b903190d561aa8b77178e2d8c21186b50ba6138c5d543559c0653cc1b78383128a214c59b8b550ada20a4798434d972633b42b742e188c601cc0008aaf158a2afc1c1825485530c94039800109e20d0c5578ac5070600040398abf158a3b0c2b74255889a15ba0f0c57516c5062e06e843a82df14043e982e0821f114411840e1869a2d7201cc1bf005a267401c408b96e62e445c28b530b2e2e1a039cc6f03d6109403980cf0116370c67a407383d64f5c039408b83d60384a3e862d01624edc045804509f503860f182a903c101ce1928425037e00b40cf807318de07ac000816f020a0c5c070947d1a7a02c40ee833b017e13941aa810f031611340a9804728aa1dbc12a841f0acf0a2418282eb003d0386212816f061e0c940398c6f03d6000464c864d089a118c2bf85670242553c1448baf060a08141018f8505b203822bfcb8d167a0a641184567864a37140908b5d01fa163c66b44fb8afe02921bbc289175e0e3410282031f6a10bc7e242558a7a2e4c2c38377013e09545bc408d811a110a212c1eb18de4f5c5f3416f83d60d14039c16f0ee631bc0f58425019e5154039442582de07ac1a095030c5a30420b7c773084a319ca1c84f10ee631bc0f5800117ce159c27d864b0e86032c0b745678ee607ac1928cd91bda05bc2b344fb96ce20f459e4097812e1082007c00f00be13ec732872683cb017c0f245978d0e4742264c09b013e00aa0dbc4c90e0a20820b7cfcf036e05bc5d7458f9b5e0a646d18b3c89cb037c04f84e487330e7c0c683988b0f15c429e457f8b12162c6bd8ee7031a0932199ca3907022d4a0efc33303bd159e5c68b3d16ce2e149cc81c10acd15d61c48a328ae32e4c1c48a388ad30e0c1c08a4287631d941d8441f883e03f2244c1870911159e9d78d46869b2d8c5998a3283e30d341cf41ef805a07c40fd81ef1a29)) (q (ReplayFast.packedGroup 6 0x51540068073001e197c2b981550ee6028c6378227045206fc137826b036600b4a81864d19b213e40f686290c0e218c23e84f70cce4f9400d82570ab21422006c0c9001a081a106caf3163d0036064800d0ede01cca2a864b0c5218ac6088263033a323417b40c9801a1dbc039864d28aa192c23a844d182231bc064819d0621032605c800f0142027421e84d301920b6c22384e308f601a20fdd22d245210d491241cd81aa037a0cac02d03f607d468f414b805a386c0fb8d26810b14cc3e08b0c801b01cc007819528fe028c63780850296193422681cd04d60f6c34d93b5040e155400681931542498c927842f2471073632680b9089a052c0428015032a31bc00780a1013a028ca3f83a100e6033c13281cd184a092c269847104190996ac680b9089a00541d084d3087a0b6c22184c303a2138c1ae90ab06d108363ae80dd0752110a0f9c13b052d057655084a28297021400a819518de003c050809d01460e8403987730c9a551c27c80b90dc2052c27b820d09a502160ca8c6f001e028404e947f00e6193413780cf010a081c0ae85910b461a8c132415d86de081c05c83a109a6057419f84e303e502160ca8c6f00e6003c13780cf0c9a02e4aa383a10ee61b84325814b0c56021417b82e0810b0654637864d0172003c3b9864b0c56551c039814b0dc209bc226836f07420b84701808485c3028404e84f702ba134a006c55505c20d24550800c86933e5c8cf821124c10cce00a8476862300546f4808485ef23c419388f484cb157c47841d195be289426d8b0c832b01cc007800103a2028c63782070736065413593df0c9a51f42268264832b0e6c10380cf032a14ac85d922b1f1616c41f492272682447c7068df885c348ac8c982111f1509966a28264855b01442e782ac84cb0a7c295826524563e2c2049224853f3b9462542819952444c0fe91b284ff10cc6de4267a23e464c0fc922a84c3495c708919a84bf2bbc1978b0483a301cc00787732a8e192ca2a86e10c52028c05093870736559413840738de601ca04cc6b3078501ce00780990ede028c03983a1072208843778725023612ec2a88143052e19320b7cc2701fa2aac5304073801e02640e88c6f01420274051876f00e6193423a954719b2192ca2a8181049e0d0c1a4825f04de13f40b7425f817209e408d8607064a088cac681bf0bbe126c1b7801b04ae059c33b954f01ca2ebc6428a831882332c35a8dc10eca1b2c36841d181321dbc00780730c9651541a28c110dba13a409181f3112e2f9a087c10f14ad06860c7881b09ae1acc57a40998de60262053c3f92271026600780a300e60c94326847519b231bc05c809904fe04841a18279024e074413583db036651f4053869b06ce15549da938f077a1334140826704ed029e0e28311003e0684053864b0eae097c271828104c2198429b853b19d5097e18883f104be164c9d382770a261984130c26115450746039800f014609fc04c8343038a193405c847504f2048400a8c6f0142027419282710446177c14f862d28fe074c0e0823f027a553ca7180d509c6368c0e88c77071e30ca14fc1c5089a0a7caa794e328ce138c2c5825f049e0d746d1429f838a007c182828903320bac271828084ff31bc04c800f04de088c2ef819f04da51f40f5864d017211d40518073000204841a1827907360d1c0a18357027615549da8447009e07140f1954f29c6368c271825e83c71a641c6828902820c1401a8c190f4e1ebc3de878b27c601b41bd8fc2838b09fc62040998c9a336423a800f014601cc14f81e304d60f6ca3e8099068905d60ba81c48133113427484ef013206642ac82a98c0e09da0f1c29f18de003c0518073068a0054326844d0ee613a427c9455033207cc0f18bdc853f193405c8cd908ea003c051807304da09bca3e8279053e0d120cacaf7165e2ba4596832b160105d60ca8175031e148214fc1270dba13a404c80750736097c23d83571b890706188801f1506063c1544075999a2fc45868a830ebe14ec03a400d801a0e2464d8b2f19be305467e81c105320a7a006ca6d14562a2c5258195001a2a72154cccd193e28dc541410f821e2a1a140cc2718ee185407e427f999a32146658a830d6a063c27f425f84be31020ccccab0332099e1c18381154909865528a6d065629d212fcc4d089e066212ac2c102160b0a0f9c4c5161907465528a6d14c22a6453a8d9f1539071614c8c14832b292c14c8a2a80bb3334541805d032906666268c2717a6231463141959506099c64f4193965e28ac1c48276810b067c5f3890a80e70c94039808506861dbc32694550c961134053823082df18d427591b282cf171c1f1850510650216039856b064a003c0b380a306860484326844d032609ac0d983db19b2021434d83670aaa2a849c783bd02dd064e03981670c9a02e42268c6f02420d0c00780a3064a09c4115847504f2064ca3f833f02860d740ca812d037e088a0cac3e70cee1a9427184cb07060e043648a9a832719342268325001e0216051808482df02ac266812b1c0504b655080fd1d4e214c3e38829025a2ccc6298c711aa62f62096ca4505022962039c073025a059e192836f067e1932096c76f0c9633641a286290c560f42087ca7315120cac53540e1812a093a055d419080250c41674073868a01cc00a836f033a) (q (ReplayFast.packedGroup 6 0x48f464092348647159461a43218bde2f0a188cb1329022c2a186c06303c9017e2ef805e85fb0344162417195622abc0b88ab282c730a4248414582c6005429c405f846e0fc424085db0641006600c814500bd01be019806e85ef0d740a242c781a20b1a17acdbd19710bcea8c8b2c85e30e0c1c08a8885d30bb447442e788c2433a171c3ab15250b8609e8096859f0f9c17e42bf985a0fd2013c00b004d0ade2c08dfc854f0004094805d1bf90a6e6ac8e4300523862147c15f01bd0a0e1d180d127f509967fe91b705ba462a0e6d00305de4792013c02711ce0a6c4a34199815606da068c0d1039902ae05582cf093e0662131cbcf0536316a127ce0315d1078e0f18aea848b2ad45c885ed171d08fe1188c408467016c63d422d81aa034420182c283f307e484c8ffb05e24692115c0fd04562b7c2f68c42845717c4679422185d60b648c541e3854a078a10ecd93045907e615b8fd705ce40320f6c20f040243e20f1c29917a9071e5388487031507160e290be8317062c2a541c1853a2b2a0ddc45d089e2c620b3c167054a287a0dbcbff15a106c665d82a5161106b69fe8a70832b46547fd84972339064e22283ae8303002c59e8d83156905d62d38aa70be228b20b3ca1f0532293202dd56100b6557c058828e82bb402485282d92319055e005846e80230ba4008415588a6150a004c2d7001105460058b48827f04fc5a8414b86fe15a209fc37f06e501fe04d84f4806f0a0c03f4029806e00a2096c40b0a4d0436005815681cf115c43f40e380162c9206ec00b1629032e005943c8177002c15340b3832a052a042c0b305c501d61d2833a80e71dc429f4063837e150202ec00b019500960128435057d0096928842724b1003e1199550801b48d481384a124b50006379800d004a5034007805d0ede000400683a3020a193414b80a1004a551c66c94550c960c341918181227e1c940e380e7097609c4419853501c10176000800d074604143268297024e02f4226800f01460094039954719b20c3419183250bbe017413583db28fa0d9c295801f017601d202ec64d001a041401295470646177c0df830d02420c9466c800107460a5c09380bd089a003c051807304e208ac329805d0d4a553c25d84ad04ee1424031808500ea0ddc0c94085954204b4042828905d60c12042c0dd081d018e00780a328fe14aa02ec00f0c9a0004138822b001a041401295470646177c0df830d02420c941d18297024e02f422680a300e60174071814300c60f9c0424063852e050c1928127089a018c19f8dc502a1038e138844d270e162ca3381c10a5602ee00f80ba80bb003c326800104e2194c115800d020a0094aa383230bbe0c3466c801507460a5c22680a1014601cca3f862d292e08fc09e84790a560c94701805d1b8a03f46358c4d15d231dc61985f10a8e1c3a000c00d074604143268297017a113400780a3004a01cc000863504da09bca3e813f0ede0e44aa38cd90c960c34191860717f6071c00d8257064a1bec1b7816702420394aa78509095a04340e882451c062fc45418cb90532038c29b9006821b1a641c68141175e0a241828603006a187443b87b10362202408681ac827f003c136947d04de0dbc00683a3020a193414b8127017a1134051802500e60004aa3830d06460c941cd819f0bbe0d1c09d8143067e111c04b855500c6013c0a881211b8a553c09f415194c22ba463b8c6b02ea0f9209fc37703c504361018e14817702ec298852f151102ee5e48a5715123d045434085825a10a45304063810a0aac10e80631966104c6624025801a0e8c00781a3004a1934050809d017202f421f8341024a13bc16d4063999a1d7c09f4025834601cc00683a3001e0414326844d2a8e06dc1ed81ed057202ec05180a1052e09bc22381bb028616242e093b50442018c192830f021a0fc4090802481bb250c14c85e6804b155426c84e3004a0374087c12b04ed03767f6815514e1018e2aa8127020a04948ed80dd00ce09dc0a8855500c60d24087840e80c70aac550815d00c505462aa81df032605445178335144105465508150827f0f7c6598bf1150654143f982bc817702ec09f849483db04141d180a1052e035452881ba836f193400681050746003c0db864d089a003408281a300e60e8c00780a30142027405e8297024e03540a293a1058e16542cd858d274e123c28981ed064a0c3ca1c8be7049e09c41b78e03165a28ac17a8ae883db184409241b7852e0d5c1ae82708333124c24e92c4819303248cd415d836e0662012c555004a057405541c5840a495a0cccaa5070231da0aac1f90f0104063398083274101ce040800d067a0414092800f014601cc277833680e7027419e8081020a04942b1807303ae111c22c84f3019a4db2039c33d1b11005e19382f2801b003c039800d0102087c08080170142027421e864d08ea003c050876f01720b6c2618a4f0c95043e91c924507fa3e5a064d1a3086a465200bc017001a07ac039800f0c6a197c3268475089a028c04e80a118de02e411382290bbe09bc13583db28fa040421e82db097a0a5c27181270192043c0a1809704ee066455083a7175e47047be91ef0882472a087c52b003e071420b810e819303240cc852b02862a8491c92451f2e498473384408193007c70181c4802f00340398773002e) (ReplayFast.packedGroup 6 0xf7201ec3a10f3a00f207fcaaf054a2d7a013c02717d500be0ee86c10571003e017800f02f20674126853901fd09360bc85c3107505e600780a30136027c07b802f097e000427184ef0956519c2c48591083a562416f83190832374412d83d2801f05e405e80b7001d07e60cf8027191a07e4478400f82f220ec2c883db0002020401784bf097213b427784c1049a0974007822b049e4c22126c1192b3612c211ac3a30776034412641ed840e0fe20bcc02f01fe05be27683d1157903fe2608124802f05bc00b8a5d01fd05be52e816f188100be091802e826f0ecc473402f805e03dc25f8001014604dc0d1853909de12e427184ed0956519c1ed85890b1616340bc80b10172031c049825d004608d43eb83d3067a088c1de82c282f306340bc816b02fe0b1a0bcc15f07760b0a09bc02f014603dc25f848d097213b408d84ab28ce0f6c2c5859102ea0bdc0b5837d059e1c9c09b81ed0b9605e419b872908950bde04f815f01b60f1a15cc3f100d100be090802e855f059c2988bc4849f0cec1d4424d812a0bda120d54127e6093437a8508805f0f6c0918175008e12cc4ce93a9017e12ac08d802f03d62f9c0cf831519c611da017c175024612cc271811b133a0c1c02380bf095613bc27684b9064a12fc246824f002a1c9c23b80db005e169420782b90a560ffa017c11b0246267402380bf049e005423b80db00021c9c3bc80af09664ea4192833d050a00bc138835f05ad00be393824104ba00ba127c1230966046c4ce8243064a00041b782ff055e0974285824f069217fa17fc123067a12cc4ce93a909a2088a017c1b920623e9494790cf250e4a24946802f05fd0eae11883aa82eb13b41e8412f870205d207fcc850a0e330466480ff025d0f4e61b867f07a50fee25a8e0307632cb459583b10bd61cca0b7c0fd02de31ca1fcce0303410fa600093a902510f8e1f1823118550f9e9879311260643e482d8bf522f906860d08b0c87a3000423243ab87ca0f441d543e58be217b466443e382c6380c0d0cb2d14562cac2f581a085e708c417943e1955e287426d8abe82df17ac0b741518456054455743df874214ac70f43d3a5ce4b7c826889d21d50c465838b0f06222892175c3a10a563a92172c0812abe500c02d80750b260b9215ec0b7048600ea0c7d28920b20bac87b41798a36434490390331a824a52097c18f19f62a8c6098cdd0f6a04bc0bc418f8eca17ac6628a8317e232cc09782bd02f3063c0bc43d18bde332a1d4ca610a4a31aa1c2c33b070a1b241d44387a20a419c16c921c82ab063c0aa43858a62145c54b403d9d5e392c01e8d6282ef4af40bb905c866f4a24986930b242e00248bd42118422221a134c269213a16c48e1425984b2387a195c385070d00a682c9217257200a498642c1858210aa174caaf15d2002c6308dbc855b2dac5d48bab16ae0cac5bd419797ce0cda031c6f90286018c0cb42098472204a0f6c2ad05d1071610481ed038908268f090a10412466a1e7c749211d0d868d892890c824a52156c5230a2e31c20a4c36502920f4a0fbc1f7055909765608360812f194c04b400984ba002201bc17d006d0f2e0d18472878b0004487403b874200ea0cbc3a1032d0f0e39c8448851b564414643bd8742140a01ccdef00710ab631e82ac85b7010c16d42818a5a2eba133c28104cd0b166278c24848309041c383850481035616282c301aa4fd2086ca5b16ae316c62b876902190ebe19e8cf4875708c4681437586ea29721d4c5310a2e2a7a0cdc4cf03350cee28b853114bd066e7bd90a12392066c8f041098676042487385ad21c50b061d082c0871f470c80491f7007a46321c4ccbb0bda32f20f9c3a103e50e0e3b8857c86f73eec7e283fb1f5d02d667b80b507e50aae15590a2866312ec09081b885bb1584161418b865a0cc20b6c16d031507fe88a91e103fe3dea095c12b20624a3c16e920486ef0ddc65b852514fd0dde28e853715010dce0ee834486e31bbc16b436999a20a745fb4211842208147a743678a6e14a45414361878a117c5cd42d5861e573a110c2d50442425a198cc43188213541984357843a1a9a169c2d305d64062196cc2f06ea295a171ca91065a0b8a14cc4c7044507060b3837503822c0c14c8be883830a940e0434784724a9c1f48fb285af088c19e849a855708e48e0412b8256405c177921882570b5416b905e810704ac295808301550896155834c839b07348d6420b837e00b203dd0a323de082c7be406187460fc403d822509020fcc2ca8061068d0d5681f82391fc10d3695c823921ed0d2628a84a285db06e417682eb1b0d0d1e06f8361058d0cfe52d852518ad0cee08485bb0b624b3a19ccfa724de102494a42e395220b8a041c69b104a0d9c1b2866f01050cb628e853715390ba62918c7685cf08c458d42938d3650aa142c2c31b260a4a116c22d0589092e65f86a500ca0aac2a9929883730b9c17490fd05de3f82010cadd06ea2882009c0130042356c0dc413187e604c210ac215049508362cf820c842b0ce41968a6e802f005c07e832f183d03a681890cf24da03a494341c387e20fcc2c981c283230a142b84131842a04c40c842f184622afa032c2f100c900c66e880310b95085691d82151f19025e9fa869b012d0cde5138b1b0a62179a193c1df15be0cd45884025804a)))) (q (q (ReplayFast.packedGroup 6 0x634161803306fa02242fa84c902d6023625480da81131234027801b09161334340816100b633bc044405b82b611b400589448067028c0b4828f07321cfc3a3871e802f004c04d809f01ee0474007801301ee021c27680a3013e138c0a3848d0002005c00a8175017e267423b816b060e0974060854d09761df408482cb02ed005e00080170236003c00980f7010e13b405184e3091a057c03f8297060e1df412e818104d247248de8f7b00a600ca00bc013002e0054061832509da03dc00780010532016c4ce877d02d609740f084bb0371016e0098017002a030c14c811b064a003c07b84ed0146026c000844d0172063412380dd00762cf45c78b8d053a08c201dcbaf0ace0c2a00bc013067a046c192800f01ee021c27680a309c600041b7815f00fe0a3c14b830704ba088c3be803700462e340888a5c8027005c1d181050486016c03c807d010202dc05e808d033a00ac01d80d10026048c075c31f079e096a009c26b0025038e0ac850c811b016c05e80b7010201f403c8017020a0e8c121800f09de048c04680e3033e12c401580d1063e096c3a4908f05660c9c01240e381020be41418c8d069e1252046c05b0246005c2718287023e13b405e80b7010201f403c81050746090c17c800f091a00040ec8b29194a002c100834f0056030406882fb181a0b340d4405b81d613b407980e30002016c0ce808c80b703ac00b813701c613b4079805b05f20004067834f011904de09080ea81f3469c0198f7481d7005c277805b0746003c0008cf509c60c9427683d127522674183825d0efa07445d383ab23c1038e00b81050746038c07c815281c7016c00b93d7020a13b467a8341064a138c1d18243001e1234000950f01c60c3ca1f80ff00de11349d4899d07d20c040f8813701d501be10d800b00de0fd207fd3d700022ebc3be800b00ba04a405c8297211e09242b380fe81c74f5c00082a717ce0afc9eb8be7054e00045d78bbd07ee0adc226859307f6531407183e080df08fc1d5815c80b7005c08283a304860cf4ab5856308b2075c113401780de02f405b808100fa01e400b8015001e064402d809d08b210f427184ef03ee09ac043816f09622be4159802483ef01bc0c884ef09da02f4040800f000208cc0fb8af9174e466c8d0919504fe09120fbc06f0102064427784e3017a003c0b7c6fd040e329202dc06f016e01f403c8017002a016c047803b087a05ba02dc01700de0644040805b054e02f405b807d00f2005400784e309de0f7437e8b2915f22b9c8c94191824601ba0c7cc871986331c65a8ca12a6a1f946a7416f85ca2f6a044c1ed02de02241588b3b0b6a4a6a044cf5f1f523da47d585cf011105be0b79272812f51241b48685081901be03780a1013a005c00a800109da025c26980f30119025e2d281910002003c0378121064a13bc27684e3002e094424681eb02ea12cc9d4899d060e09740f0820900ca07dca9c8fe50dde025c135938f0a220d54198818f05de05341c28a8283ef07dc0f04209a4da3e9494692770b6a391a0fbc94f09fa160c11840519eea444c02881eda34e3dd459d91b283c3512411f4191801e138c0ba84b3133a0c1c3be41738e7e29920b7d2711f3e44a40fb915c8297052c0f0413795ce3f940c840eb9ffa426c8d380eb231501be03781371b86045407c8121044e06fc0168152826f005c00a806f01f203cc23b80bf00de048427784ed09c605cc090822880df13b400b806f02de04da0c5c13f003d05be022934b0b524f5c0f584ed001e1234192811b042e05bc0c5844d034312cc0a9418b8436002c11f837f234e3dd46e6911282df01149a5858907a22ed43be406f89de13b4271806f02de049455e817380021134067820707c2002c1f1416f8b4a01be276806f026f537c08bc00107a901be00784ef09da138c00b832500de07ac2468001044650fc12e821b001609a411f837f234e3dd472391a880df0c940008223287e1df45d78567089a002c07e8b5916be2d745198b4f0d6e17ac7144017822e047c27784ed00de09bc00b84e306de00040b780cf026d05be08b84ed00de005c0798001043e0236232832880df005c271811701e603e41b7800f09da02346e184ef00de081c0e780bf019e23f423b408d822e03cc07c8017043e11dc1cb83a10119045e08b8017013a028408e808104da016c137801706de000427184ed09de323409bc20703da068422d8c2c823b003c000812509a6166410f8193076613745f5406f8002113406783f9064601bc1624117872e0e8408b80b70932045c04093db016e01f403c8017049213bc10383bf026d045e00b816f024901be0058a5c802f048400b403380de00cc3c440639b8208e41a392c6802f048c2d2834309c6003c08b826f010e09b424684ed02ea02fc4ce8307000209744ce93a903d60944111877d042605cc1aa85930bba387400b839b0ef20a440318224802f0974128832506de0e44151946b05aa062c1a68209002e371c6474117822e062405b84e302fa0c1c05c80ad001e000427683250b4a029412e804504461df401b80230435045e00782f7023a045c03e8edb05fb021c0a942f782ea02fa0f0c32b03c10ae617e8d930581096e18d831f0bba3902127c1a30dfe11da126c2cd0639091658683e5199505e661b8245094a0c8209bc397026e) (q (ReplayFast.packedGroup 6 0x7c07e804d035d001634c8289060a30643d387bd071a050401a86030009006e00080ab01a603f461d8c5b067e20b200cd43f010207ac00780010036076c0e980f700220234352821d0d4e1b1471680ed0dda1bbc00c408d8156034c61d8c5518462f3c4628c4880db020408b40358d320c141c682890282306430180350f5e1eac3c5887500da187431e8fcd08723ed2023cf7d175e47bc1dc90a28027004c04093db0026047c08c807d03220bf2018c047163900a6040807d033e00a405884770bbe557c34f825a80530204ab0819f00f212c401481e7268216542ee803109bd00a600785df005101761978a62808f30841c44045a04e48d424b92528063003c2588488805328fc9b64013802600a405f84b3157a00c4021c99d275212cc27884e9001e0004192812106860d0436e83e9062a4f5c5f3808f011a0262014c013002f13c41e8401380524f5c0098017017e12cc55e8031a9be010c0a94017802600a400780cf29c6005c0078ab9017200040bc8ab5006201741538129211e0a341e68cf5064648ea018cab5000205e455c83cd2385005e00980cf0016003ca71800100521134009950f002e139c1f98baf0149005e5548163008604540ad81528027046c00b84b3002601140a940138062005c05f80af015a26749d484b3023600a400783e902a6011c0908bbd00262f9c55a4013862a079464c8301061e03cc0f88012811f02a41784031802e12cc08d8153008e002c5de8091133a4ea409083250052003c000808f09ce00c40528be703ca165407981ac814b30a45128b0702aa2c3a04cc13f038e0ba2049ccbf236d023e0148345002e002c05f80af015a26749d4800f000202345de80cb06fe023c5f381a706020c3c0f8909a811f30b40b1408d817e4ea4007800107ae16242c5803901262f9c17d8022802f00a49eb8016810b2c24512853700a901be0058cbd197630ec2f682d080b7081473d405599ca0ed4184405384d23dfc8e690a50502014a026c14d1059005e090800f29c6021c00080290236005c0bc950f07a2139c1f980ff16a62e245c880991471005e090800f29c6021c00080290172046c192800b00aa03cc00b84e70aee398c1da80ff0062336c7f18309045614dc0d38a248063002c02d4017801e0154014834502360484a718087052e02e4192804d002e19a40184055aa1e002c090800f29c6021c000802902360c9402a84e70aee0fcc67280ff00b730ec65d8cb101f60dfc077405580160d14a718087052e1134192804d02020c3c5388196809b13cca718087000211346d5806f0bbe03fa018c1cb01b900a60148227037e00b41148045076e00a4113803109ce50fc11481bf005a011405c857702a6045402280a5011e06fc0168153020a05ec0078dc9000250d49ea85890b1a084c06380850e4e062c0a54031805208a40228227037e00b400784f3020e054a014c02927aa1634a1a804d008a0cf408d80550342003c00080b90af615dc116815302fe0e843a38dd103e21c7c018405580524f542c58589286a013419e8121064a003c00084f300aa02fc9d4899d176a024c3be805b0da6086a02dc0cb00160dfc02d938f04aa29c40bb851f08d5016e0f8826480ab00a49ea858d286a0134022833d017208b4a8d811b001e00040a9817f0e7e0e843a381f10e4200c602d814a80530cf4090800f044606fc01681a509ce50fc0c88029017e4ea44ce877d036a00dc0f488630bba03cc01883830ee2024415182c101ba004a018c39f01ba05aa014c33d044606940c884e7023606fc01682430242003c00080b9052e15ec2bb8091011a18240148249006201541e1824101560b3c086408daa1e049c05c833d04460644a1f8325001e00040a1808d170e2e4451c8b8f16a614dc3b08660811b2ebc02e908f03d200ec079808c8287088c0c8943f064a003c005828101ba055c1cb814306ed06e66e082d304ed069600084e1034906a631e8386834b0cf41118191001e13cc08d81210532543c0f485930d7e03cca6284df03920f444ce877d03e20b3c0654191801e538a0bbca71175e0bd20bac21d07d9014e029889e80630fac1b1803082df320c53f8aab197905ae5c38b67172228e415d8b92818b2b7c5128b09018a2c2a0a5c14b02bb32fc165929e82b306943d484350a1e488c88582d920dd04fe1f782e6826f061c07b4067833e019c0154135886e09ea071c06901c50476595943b1459032e52b8b531882032c61d4111846e319c27940fb970e186465d40f786da364c02a40f38b1203ea063ccf5281608b40f84095a7a2087435387130b1238b4129408d873e0e5c1ad871e80530254068835d0591005e04a835d073a0b1a009c365059e04fc1ff8b528023034415c400f8026028c00b8079002603dc00781190022005409a82df099205ac346808c8023000400b8081023202dc014801301ee003c246807f051e00b4043868d0252559c70c8d591c3638f40088e428053048c00bc0130146005c01493d6811306ac0ad829a8053004c04f80f70136005c0ce84d309da028c0a3800f091a000419e80c3269650d42c485a90b16163411d8089017211dc0638e1d04ba03043be817705961534a5f82c3005210e421892ae8113005c0ce80130186028c04f80f70136134c9a5858b04761634a1a8217067a07ac29c84e3001e) (ReplayFast.packedGroup 6 0x56341e886530242021c05c85770af6046c14b8123001e0d1435280f3005e1bec1d68e6304e608f411a8257018200f400f837704ee06e4196401f8002007c01a82a5129d00f61ca8bed175e0884196400582360484008954f0032004c0509565010e0a5c05c80010246094400780e504da0d1435280f30df61c6438a846509ce0d4c73183b5007a00ac139828b211e07741878607027a00140d883771b82012402d821080932b7c0468b0e800b0a240028211040a080c1bd842d1f9900f60438baf010a2f9c03d831706ee03b43038302805f05fc35283570e4a162c37780e080370eac17940118236004403a80010032048c009800f29c600bc137801b09ce00f425983070efa2e9c024806501250126a71809d00e610841e0403d802600bc137801b001e538c08d801100ea000400c8121052e15dc0d5868d0e4e00f41ef83cd036d006e009802f04de003ca71811b002201d400080190242014c14b825d00360122029c73f0e8e1c841ef8559055e0baa017c00f29c6004c050811b002201d400080190242048c04380df052e00bc00a827108ee0136329804d09ce0c1c3be8ba707810136279825d009a15441718e74809b11fc0b2402f802609b408d80110242003ca71808701be0a5c0508075000200640918325005e139c183877d174e01341b78001068a32fc1cd824f056a08bc188404d80022e9c007838300e61dc438b80c5061a2f9a017c01102360a5c00794e300ea000400c812104ba00bc024d1e120b64c4495d84a1036d00ae5d381b702ce17540f1401b864a006c115812f174e00aa017c36f064a006400780010037006c7018bc48023000400c81210246004c00780111b922674137826b005e139c2bd85770e4e020c0be8049009a0aa4847404d809a0662024d1b5234e10e48d8402f82460f444ce4009a29a47dc8c691c323ea40242508008805708ac1d5812f07e9006e01883ab07ea047453183b0802305f40bf801b01a20064009801102464ea400084650346048c223811b09ce02d420d80688023006c09180190026267404e80a102fe05f408d812300021194273857b00220184187831301c5006e009801902fa01240918055275215dc2738445001e538c050809d0236048412880b5000204240bf817d064a003c1a2802f005604f40c3801b015605b40188c5b054a014a02ac001003205f402484e7001e538c0908123133a15ec2bb804d015600c43c780fd15c6316c62a8c491876098c073404d82fe05f409b40498246045a00cc013001e0004040801902fa060c0c480ad015e02c402684e909e20d0c183821f024a01540248dc907965034232825d04de09ac0a4806d0db608741138d6f07261c4c37682e324aa4a241d391de80db0974232933b0efa3104a248c4314ae0cb41a840639c0632e202ac0810cfa013600c80b1015e02b40c4818302fa004c040800f00020134092805509ce0c1c031804903664d2405c806d0eea0d5a036c0af015a02040c1812500920f2c10f826f04d60524007804b016200043be806d2676316453e8379267607ec9968335199d01b607e8c3b2892295c1968c2f052a12da031c081009a08a202ac4f3045201241e5934926da089c0f485df0bba20ca026c019016206240c1817d00260204007800102420cf402694e300aa139c1838063033a06cc137826b06521df4036848700ee15e404a83c90e42019465f835924ea10d4947407787061a940328cbf251e04d494c406d8002036ca59806d0af20a1434d95390aad01b60008383052602ac041837706c232ea031c019031205f402a84e7060e013400794e3067a048405880af00c6003c243808104461df40f4859501e6120c0ac807301fa30ec6238a570576307a031c019030606240be805509ce0c1c0098081009a003ca71833d024202c405781eb04a2088c3be819f03d20ca42c9859501e6036c70e8d1105ba0ddc031857906e2155a031c0ab00c501560408013009a003ca71833d02420c9400c80b1030605f400084f304ba01540ce826f04d60ca408583ed00da036c09584d90efa0782036c25501aa1a6c2ac824b05c6020c19c40558102006405880af05320134000825d001e538c19e8121064a01549c782230efa07a40f080f30f5101560408019016202bc14c800f031220cc39c874105ad013605c801980260204050809d001e00641a1821f044e015418c40198102004c050809d001e00640ce843d009a0494113805584160e2a026c013010202fc036857709ce006413780a1013a067421e826b001e538c00082170516013422383f303e601540b986a50a56007c70f80971d5d01560098081017e01b40268019033a111c1358217051604842bb857b04de028404e843d001e538c0008297030e05d417080ab0e4e043a026c013010200641358217024202fc036857709ce09bc050809d033a10f400794e300d2398c0e180f30e4e020c13b40198102004c00780bf29c6113405081eb04a200041148223064a048408d833d033e06fc0438699052e01b4273857b0aee50fc00c8447027a03040f980d101ae006c35280f30df607a41398035009a0ddc0c78055011a0cb202ac055031e023461f8c2f187a01dc60f408d870e18f433a4055987605bc0d48cba809b0ddc02a82aa806b1a641288baf060a0a2460c87ab0fa202ec002826d0ace))) (q (ReplayFast.packedGroup 6 0x1fc2424013800600140518043002e0014051801327ae000c00794e30efa027c008c015001e000405f93a9002211dc0c08a7101b20b3c115838e802f0014051801327ae000c00794e30efa00040b4807f0302010c67280108027046c19283430026001400a80c3075e000c00794e30efa028c00080bf133a005c1118021006e084c2c98e1d01ba022a00bd3d50b16163411d80170f9a33bc0ae401784ba07840e6812b0016035413e40138006003c00294e30efa028c000836f051e05a400987cd059632fc00b92e926463f5488591f9025a4c4a00bd3d50b1638749689301084e4c4a009c25d00c614f40058ce4800702e4002800f004a005c05c80050136027c00984d3281616640014013802e004c05c80050136027c007811b0dba09e40c6828f02c21a940998c7f0052544c033814e802f02e4002800f004a004c00280a3286a00ac00794e3000a028c04d809f0002005c067802709a500ae0098005014650d400794e30172046c36e8279031a0a3c0b0813302720054264804f00d200ac061837280570004abe802101ba2ebc0238b870a3a2e2a010c00b00760102009c0210172001408d827900260a3c0b08005013602e408d818d014604cc04f80670242003ca71802927ae2f9c1538ce518620142014c0050266027c04d806701460004111846527aa16247314021800a005c05c80a30136027c00793d7004200960a282da804300040fc84d28027046c00280b904f204cc1478015099201a40b0818d024200045f280050146003ca71802100260424027800f00020d140ee812919ca2ebc61880f88027013c00a8005001e00040f580c31bbe0b3c0098ce5186207b2010c21727ad007e0a2801a803b537c05f401b85b635cc19940198a9e001200bc005043e12bc07880170206132200bc2a101460012009c00b061500465c3806f161100360588298800b003c0008019000a00440068185009606ac259801309e2097401683a1074a3a0471881f50069004e0d583a50026386c745801d151e2e9a009c3a300620f3457c400d8022001400c8013001e000400684f1002e02c4050844507b202fc1948119023e126409d807101a216140c3825d04661544171826b003e477c92a820121ed005e00684f10002097400d8011000a014c00d80b70932049c006800f03aa046403c84f1002200640008017004246f401a83cd12060af2010c0790002064c1578167178a0af40e08bc88037003427884e90022001400c8013001e00044ce830704ba006c12e94e30efa005a006c011000a0064009800f0002003405880a1088a0f6405f8329013a046408f8499027603442c281870842008401481df004900a600f802503760c9a010c0b1017e03ac119401f84d609b4126802101d10036000801900220014009800f29c6003400d801f023202dc01484e70dfa00ac12d81a3005d00aeaaf8049174e32240644029803e02dc08f811900f2004c00c800500220004006800f29c602842798029022232340ce826f06520f742588267030e1544171802b03820c2200fc00d001e538c00980a1013a00640088005017e267455e80af29be0f2c12d803d062a0a7a00dc0a1013a0d2c21e801b016e125402680d104b6557a00dc0a1013a0d2c21e84d3133a01341948315019a096a006c00f29c6004c00080190022001400d8119023e02dc00f84e70dfa0114015800d00ae32945d388fd032a12c413a404585f2096c1a7802f81a20ca2006c01b016e004400f84e7000a047c00794e30002006401582070019007e00c800105f600040078019000a006c08c801109e600a408880b7005e538c015801f12260d3c1e2890b0326017200dc00f29c6000400c80110036139c022899d060e1df45d1405795f2117402b40458036139c0028013001e538c050809d0002006400880bf133a2af405794df060e0f2c3be825b174e2be48cd401b801e538c00080190022001412e8001007a006c0e78ba6801b01141da800c8097003c02581d50249015675784a11ac500c61d18031041a3a2a029c1c5043201361308ca323c207f488a40499652329410781f5014e44d2010c24d004100f6103832700be1df200dc3f50036495a01ac017079a06dc58d8a2706ea2bfa008c00117ca004200bcba7002d004605e8011020a0e8c002800f19ea02e416d4011817a0042017cb11144a2c3c5848af1161a2b341b3802f0a91007e08c807d00f201ac0008019000a003c1ee84b10aa20b8c01a82c5042a015c12f83cd003e0daa01ac2e30aa20f3491c4011800a004c0078011019e0674059809d014202e401a4011800200640028013001e0f442bb8011144a2c2447e8af90a6e3a1c8cf8ba70162028404e8035887a0b6c2694011801e006400283d109ce538c009809d01420044000812509a612040c98bae805f217c403855c805700c410681b72341007e2f58ad71fe1005e512849107022b7a008d39b040e04c2002c019001e000419281230242001427484f10682004425993a9133a538c183831504ba00ac3be81ff07e9004600b800582460064009800f00020044aa7800509664ea44ce80a12aca007c00a8271009a0ca200fc0190022004c0918005014255944ce93a90966553c000812104a2003c07286a501e60e0c00384f304ba00ac0cd40058032004400980a12aca0274000954f000a) (q (ReplayFast.packedGroup 4 0x184cab8820701460a9c70d40098102000401681bf044e001e0908003800200b40df8005028e003c00180a31ba2001c1538e1f001602f40ea8e310356021c346803f0012101414d400b800200b40df80050146001c1538147001e538c043868d28ee0222003c0050002000c0518185028e003c040956b0686001ca718086800f1d1c1d0873f07463724a1a81ab0d1a1c84044800b128a0154156400380020014007809f0146000c0008185031200cc0024003837a52c40434001800a000405b82df002a057c24c4001800a003c0098001000603d400b4003824a00642cc84dc80030014007800101ea03c4089801a8003004c001800f00021b740798bb48003001c0098003001a001405193d7013e003ca71800100864ea45da80110bbe164c5ca805917ce53141768150801b001c00a80050026000c061800501462ed4a2c8298800f0014009811b0146000c007800102be0a3c03f8307000e010c27384d90b12164c079825d27aa531401183e7001a05e2009c003000a003c04f8013003a005e078801e802704841928003001e0014a71877d0146004ca1a86dd0d4a03cc00b8027000a1f343be8001275200e40108024804f001400187cd014600040af807f03ca0604012cbe7057d005e0018005075e005c00a80c3133a121200bc00502be) (ReplayFast.packedGroup 1 0x1811f00060024005946500020e841d18005233203c401681bf001e001c0f780a31ba235cc153825902e1002e00480050006000401681bf0746)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39035 : (runProg 6 (evenMask 217) (s39035,get4 s39035 0) p39035).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H3_R1_H4_R1_H4_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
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
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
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
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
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
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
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
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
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
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1031 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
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
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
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
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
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
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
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
  have Z2454 := (m.sepC 47 (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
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
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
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
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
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
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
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
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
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
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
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
  have Z3813 := (m.bitC 53 2 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3918 := (m.poolC true [25] [16, 32] 0 1 (by decide))
  have Z3922 := (m.poolC true [26] [16, 32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4191 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4257 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4259 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4275 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4301 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4303 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4315 := (m.poolC true [22, 25] [32] 0 0 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4401 := (m.poolC true [25, 44] [16] 0 0 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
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
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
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
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [9] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5951 := (m.poolC false [57] [30, 46] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6180 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6240 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6356 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6359 := (m.poolC false [23, 29] [46] 0 0 (by decide))
  have Z6360 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6376 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6396 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6502 := (m.poolC false [29, 36] [30] 1 0 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [39, 40] [30] 1 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6650 := (m.poolC false [39, 57] [30] 1 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [23, 29, 40] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [23, 36, 40] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [23, 40, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [24, 36, 45] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [27, 34, 40] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 45] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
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
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h32 h38 h70 h72 h76 h88 h90 h96 h100 h102 h103 h108 h116 h118
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := (R u70 Z247 70)
  have u8 := (R u72 Z353 72)
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u80 := (R u79 (R u76 (R u72 Z789 72) 76) 79)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u31 := (R u63 (R u32 (R u15 Z1563 15) 32) 63)
  have good : Claims4 f s39035 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3616,(R Z7087 u88 88),(R u1 Z3 1)⟩,⟨Z981,Z4680,Z7577,Z981⟩,⟨Z1825,Z5492,Z1825,Z1825⟩,⟨(R u49 Z2706 49),Z6314,(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R u76 (R u72 Z184 72) 76),Z3829,Z7187,(R u76 (R u72 Z184 72) 76)⟩,⟨(R Z1155 u31 31),(R Z5152 u100 100),(R Z7709 u116 116),(R Z1155 u31 31)⟩,⟨Z2125,Z5592,Z2125,Z2125⟩,⟨Z2976,Z6466,Z2976,Z2976⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),(R Z4224 u103 103),(R Z7280 u116 116),(R u79 (R u76 Z539 76) 79)⟩,⟨Z1355,Z5254,(R Z7817 u118 118),Z1355⟩,⟨Z2326,Z5868,Z2326,Z2326⟩,⟨Z3188,Z6640,Z3188,Z3188⟩⟩,⟨⟨(R u79 Z750 79),Z4364,(R Z7483 u116 116),(R u79 Z750 79)⟩,⟨(R u32 Z1512 32),Z5361,(R u32 Z1512 32),(R u32 Z1512 32)⟩,⟨(R u49 Z2511 49),(R Z6164 u118 118),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3324,(R (R Z6804 u88 88) u118 118),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3656,Z7107,(R u65 Z28 65)⟩,⟨(R (R Z1018 u88 88) u116 116),(R Z5059 u90 90),(R Z7631 u116 116),(R (R Z1018 u88 88) u116 116)⟩,⟨(R (R Z1919 u102 102) u103 103),(R (R Z5513 u90 90) u103 103),(R (R Z1919 u102 102) u103 103),(R (R Z1919 u102 102) u103 103)⟩,⟨(R u63 Z2814 63),(R Z6359 u88 88),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u72 (R u70 Z285 70) 72),Z3873,(R Z7208 u88 88),(R u72 (R u70 Z285 70) 72)⟩,⟨Z1195,Z5186,Z7733,Z1195⟩,⟨Z2156,(R Z5669 u100 100),Z2156,Z2156⟩,⟨Z3012,Z6510,Z3012,Z3012⟩⟩,⟨⟨(R u108 (R u76 Z607 76) 108),(R Z4258 u90 90),Z7336,(R u108 (R u76 Z607 76) 108)⟩,⟨Z1392,Z5297,(R Z7851 u118 118),Z1392⟩,⟨Z2355,(R Z5976 u88 88),Z2355,Z2355⟩,⟨(R Z3225 u118 118),Z6698,(R Z3225 u118 118),(R Z3225 u118 118)⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z4418 u90 90),(R (R Z7509 u88 88) u116 116),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5397,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2537 113),Z6196,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3458,Z6830,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3721,Z7131,(R u65 Z65 65)⟩,⟨Z1057,Z5086,Z7653,Z1057⟩,⟨Z1978,(R (R Z5547 u90 90) u100 100),Z1978,Z1978⟩,⟨Z2878,(R (R Z6396 u88 88) u118 118),Z2878,Z2878⟩⟩,⟨⟨Z406,Z4124,Z7232,Z406⟩,⟨(R Z1282 u90 90),Z5205,Z7755,(R Z1282 u90 90)⟩,⟨(R u108 Z2177 108),(R Z5775 u100 100),(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨(R u127 Z3062 127),Z6548,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u79 Z659 79),Z4298,(R Z7397 u118 118),(R u79 Z659 79)⟩,⟨(R u76 Z1430 76),Z5320,(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2378,Z6014,Z2378,Z2378⟩,⟨(R u127 Z3253 127),Z6747,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z922,Z4488,(R Z7527 u88 88),Z922⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5414,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2576 113),Z6234,(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨Z3521,(R Z6854 u118 118),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3765,Z7159,(R u65 Z127 65)⟩,⟨Z1089,(R Z5111 u90 90),(R Z7682 u116 116),Z1089⟩,⟨Z2047,(R Z5572 u90 90),Z2047,Z2047⟩,⟨(R u49 Z2932 49),Z6428,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z477,Z4184,Z7253,Z477⟩,⟨Z1300,(R (R Z5227 u90 90) u103 103),(R Z7791 u116 116),Z1300⟩,⟨(R u108 Z2271 108),Z5841,(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨(R Z3119 u116 116),(R Z6590 u116 116),(R Z3119 u116 116),(R Z3119 u116 116)⟩⟩,⟨⟨(R u70 Z706 70),Z4324,Z7437,(R u70 Z706 70)⟩,⟨Z1492,(R Z5338 u90 90),Z1492,Z1492⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6124,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u63 Z3269 63),Z6772,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨Z964,(R Z4584 u100 100),(R (R Z7549 u88 88) u116 116),Z964⟩,⟨Z1765,Z5441,Z1765,Z1765⟩,⟨(R Z2645 u116 116),Z6272,(R Z2645 u116 116),(R Z2645 u116 116)⟩,⟨Z3566,Z7046,Z3566,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3620,(R (R Z7092 u88 88) u116 116),(R u1 Z12 1)⟩,⟨Z985,Z4696,(R Z7586 u118 118),Z985⟩,⟨Z1834,Z5499,Z1834,Z1834⟩,⟨(R u113 Z2739 113),Z6326,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u1 Z213 1),Z3842,Z7192,(R u1 Z213 1)⟩,⟨Z1174,(R Z5156 u100 100),Z7714,Z1174⟩,⟨Z2134,(R Z5615 u100 100),Z2134,Z2134⟩,⟨Z2984,Z6480,Z2984,Z2984⟩⟩,⟨⟨(R u79 Z550 79),Z4236,(R Z7291 u116 116),(R u79 Z550 79)⟩,⟨(R Z1364 u31 31),(R Z5270 u100 100),(R Z7827 u116 116),(R Z1364 u31 31)⟩,⟨Z2342,Z5872,Z2342,Z2342⟩,⟨Z3197,Z6652,Z3197,Z3197⟩⟩,⟨⟨(R u79 Z754 79),(R Z4374 u90 90),(R Z7489 u88 88),(R u79 Z754 79)⟩,⟨(R u32 Z1516 32),(R Z5376 u100 100),(R u32 Z1516 32),(R u32 Z1516 32)⟩,⟨(R u113 Z2525 113),Z6172,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3352,Z6817,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3680,Z7112,(R u65 Z32 65)⟩,⟨(R (R Z1022 u88 88) u116 116),Z5068,Z7636,(R (R Z1022 u88 88) u116 116)⟩,⟨(R u38 Z1926 38),(R Z5518 u90 90),(R u38 Z1926 38),(R u38 Z1926 38)⟩,⟨(R u127 Z2834 127),(R Z6366 u88 88),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u15 Z314 15),Z3878,(R Z7214 u88 88),(R u15 Z314 15)⟩,⟨Z1235,Z5191,(R Z7738 u116 116),Z1235⟩,⟨(R u108 Z2163 108),Z5702,(R u108 Z2163 108),(R u108 Z2163 108)⟩,⟨(R Z3016 u90 90),(R Z6522 u116 116),(R Z3016 u90 90),(R Z3016 u90 90)⟩⟩,⟨⟨(R u15 Z619 15),Z4264,Z7343,(R u15 Z619 15)⟩,⟨Z1396,Z5304,Z1396,Z1396⟩,⟨(R u38 Z2359 38),Z5984,(R u38 Z2359 38),(R u38 Z2359 38)⟩,⟨(R Z3229 u118 118),(R Z6706 u116 116),(R Z3229 u118 118),(R Z3229 u118 118)⟩⟩,⟨⟨Z885,(R Z4432 u100 100),(R Z7513 u88 88),Z885⟩,⟨(R u32 Z1620 32),Z5401,(R u32 Z1620 32),(R u32 Z1620 32)⟩,⟨Z2541,Z6204,Z2541,Z2541⟩,⟨Z3489,(R Z6836 u116 116),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3735,Z7138,(R u65 Z69 65)⟩,⟨Z1071,(R Z5092 u100 100),(R Z7658 u118 118),Z1071⟩,⟨Z2001,(R (R Z5559 u90 90) u103 103),Z2001,Z2001⟩,⟨(R (R Z2906 u116 116) u118 118),Z6404,(R (R Z2906 u116 116) u118 118),(R (R Z2906 u116 116) u118 118)⟩⟩,⟨⟨(R u65 Z434 65),Z4132,Z7238,(R u65 Z434 65)⟩,⟨Z1287,Z5209,(R Z7764 u118 118),Z1287⟩,⟨Z2181,(R Z5783 u100 100),Z2181,Z2181⟩,⟨Z3082,(R Z6560 u116 116),Z3082,Z3082⟩⟩,⟨⟨Z677,Z4303,(R Z7404 u88 88),Z677⟩,⟨Z1452,Z5324,Z1452,Z1452⟩,⟨Z2386,(R Z6024 u118 118),Z2386,Z2386⟩,⟨(R u127 Z3257 127),Z6751,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z935,Z4498,(R Z7532 u88 88),Z935⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5418 u90 90),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2595 49),Z6242,(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3539,(R Z6866 u116 116),Z3539,Z3539⟩⟩⟩,⟨⟨⟨Z139,Z3773,Z7169,Z139⟩,⟨Z1107,Z5115,Z7688,Z1107⟩,⟨Z2084,(R Z5576 u90 90),Z2084,Z2084⟩,⟨(R u113 Z2947 113),(R Z6442 u118 118),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R Z482 u12 12),Z4191,Z7258,(R Z482 u12 12)⟩,⟨Z1304,(R Z5231 u90 90),(R Z7796 u118 118),Z1304⟩,⟨(R u108 (R u76 Z2278 76) 108),Z5848,(R u108 (R u76 Z2278 76) 108),(R u108 (R u76 Z2278 76) 108)⟩,⟨(R u63 Z3140 63),Z6600,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u70 Z717 70),(R Z4340 u103 103),Z7444,(R u70 Z717 70)⟩,⟨Z1496,(R Z5344 u103 103),Z1496,Z1496⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6132,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u63 (R u32 Z3273 32) 63),Z6782,(R u63 (R u32 Z3273 32) 63),(R u63 (R u32 Z3273 32) 63)⟩⟩,⟨⟨Z969,(R Z4632 u103 103),(R (R Z7554 u88 88) u116 116),Z969⟩,⟨Z1783,Z5451,Z1783,Z1783⟩,⟨Z2657,(R Z6284 u116 116),Z2657,Z2657⟩,⟨Z3578,(R Z7051 u118 118),Z3578,Z3578⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3637,Z7097,(R u65 Z20 65)⟩,⟨Z989,Z4712,Z7604,Z989⟩,⟨Z1871,Z5503,Z1871,Z1871⟩,⟨(R Z2750 u118 118),(R Z6342 u118 118),(R Z2750 u118 118),(R Z2750 u118 118)⟩⟩,⟨⟨(R u70 (R u65 Z227 65) 70),Z3858,(R Z7199 u116 116),(R u70 (R u65 Z227 65) 70)⟩,⟨(R Z1180 u88 88),Z5173,(R Z7721 u118 118),(R Z1180 u88 88)⟩,⟨Z2142,Z5636,Z2142,Z2142⟩,⟨Z2990,Z6490,Z2990,Z2990⟩⟩,⟨⟨(R u79 Z557 79),Z4244,(R Z7308 u88 88),(R u79 Z557 79)⟩,⟨Z1370,(R Z5275 u100 100),(R Z7831 u116 116),Z1370⟩,⟨Z2347,Z5958,Z2347,Z2347⟩,⟨Z3203,(R Z6666 u118 118),Z3203,Z3203⟩⟩,⟨⟨(R u15 Z762 15),(R Z4396 u90 90),(R Z7500 u88 88),(R u15 Z762 15)⟩,⟨Z1535,(R Z5380 u100 100),Z1535,Z1535⟩,⟨(R u113 Z2529 113),(R Z6180 u88 88),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3417,Z6821,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3686,Z7121,(R u1 Z38 1)⟩,⟨Z1032,Z5073,Z7643,Z1032⟩,⟨(R u38 Z1932 38),(R Z5525 u90 90),(R u38 Z1932 38),(R u38 Z1932 38)⟩,⟨(R u127 Z2850 127),(R Z6374 u88 88),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u79 (R u72 Z334 72) 79),Z3882,Z7218,(R u79 (R u72 Z334 72) 79)⟩,⟨Z1254,Z5195,Z7742,Z1254⟩,⟨Z2168,(R (R Z5761 u100 100) u103 103),Z2168,Z2168⟩,⟨(R u63 Z3023 63),Z6532,(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R u15 Z634 15),(R Z4275 u100 100),Z7352,(R u15 Z634 15)⟩,⟨Z1403,Z5310,Z1403,Z1403⟩,⟨(R u38 Z2363 38),Z5992,(R u38 Z2363 38),(R u38 Z2363 38)⟩,⟨(R u63 Z3238 63),Z6731,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z889,Z4452,(R Z7518 u88 88),Z889⟩,⟨(R u32 (R Z1628 u31 31) 32),Z5406,(R u32 (R Z1628 u31 31) 32),(R u32 (R Z1628 u31 31) 32)⟩,⟨(R u49 Z2545 49),Z6212,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3496,Z6841,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3756,Z7146,(R u1 Z91 1)⟩,⟨Z1076,Z5101,(R Z7665 u118 118),Z1076⟩,⟨(R u38 Z2032 38),(R (R Z5564 u90 90) u103 103),(R u38 Z2032 38),(R u38 Z2032 38)⟩,⟨(R (R Z2910 u88 88) u116 116),Z6412,(R (R Z2910 u88 88) u116 116),(R (R Z2910 u88 88) u116 116)⟩⟩,⟨⟨(R u65 Z446 65),Z4144,Z7244,(R u65 Z446 65)⟩,⟨Z1292,Z5215,(R Z7768 u118 118),Z1292⟩,⟨Z2203,(R Z5787 u100 100),Z2203,Z2203⟩,⟨(R Z3094 u44 44),Z6568,(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R Z693 u6 6),Z4310,Z7411,(R Z693 u6 6)⟩,⟨(R Z1470 u31 31),(R Z5328 u90 90),(R Z1470 u31 31),(R Z1470 u31 31)⟩,⟨(R Z2396 u102 102),Z6104,(R Z2396 u102 102),(R Z2396 u102 102)⟩,⟨(R u127 Z3261 127),Z6755,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨Z948,Z4508,(R Z7538 u88 88),Z948⟩,⟨(R u38 Z1730 38),(R Z5426 u90 90),(R u38 Z1730 38),(R u38 Z1730 38)⟩,⟨(R u49 Z2607 49),Z6250,(R u49 Z2607 49),(R u49 Z2607 49)⟩,⟨Z3547,(R (R Z6881 u116 116) u118 118),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3799,(R Z7174 u88 88),(R Z164 u8 8)⟩,⟨(R (R Z1124 u88 88) u118 118),Z5126,(R Z7694 u116 116),(R (R Z1124 u88 88) u118 118)⟩,⟨Z2107,(R Z5580 u90 90),Z2107,Z2107⟩,⟨(R u113 Z2956 113),Z6450,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u76 Z486 76),(R Z4198 u90 90),Z7268,(R u76 Z486 76)⟩,⟨Z1308,(R Z5237 u100 100),Z7804,Z1308⟩,⟨(R u108 (R u76 Z2287 76) 108),Z5853,(R u108 (R u76 Z2287 76) 108),(R u108 (R u76 Z2287 76) 108)⟩,⟨(R u127 Z3162 127),(R Z6618 u116 116),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u15 Z728 15),Z4348,Z7452,(R u15 Z728 15)⟩,⟨(R u32 Z1501 32),Z5348,(R u32 Z1501 32),(R u32 Z1501 32)⟩,⟨(R Z2477 u44 44),Z6140,(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨(R u127 Z3293 127),(R Z6791 u118 118),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨Z973,(R Z4648 u103 103),(R (R Z7562 u88 88) u118 118),Z973⟩,⟨(R (R Z1812 u100 100) u103 103),(R Z5469 u100 100),(R (R Z1812 u100 100) u103 103),(R (R Z1812 u100 100) u103 103)⟩,⟨Z2667,Z6292,Z2667,Z2667⟩,⟨Z3591,Z7062,Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3649,Z7103,(R u65 Z24 65)⟩,⟨Z999,Z4728,Z7617,Z999⟩,⟨(R u38 Z1879 38),Z5507,(R u38 Z1879 38),(R u38 Z1879 38)⟩,⟨(R u38 Z2769 38),(R Z6350 u88 88),(R u38 Z2769 38),(R u38 Z2769 38)⟩⟩,⟨⟨(R u65 Z239 65),Z3863,(R Z7203 u88 88),(R u65 Z239 65)⟩,⟨(R u32 Z1187 32),Z5179,Z7729,(R u32 Z1187 32)⟩,⟨Z2146,Z5648,Z2146,Z2146⟩,⟨Z3002,Z6498,Z3002,Z3002⟩⟩,⟨⟨(R u108 (R u76 Z600 76) 108),Z4252,Z7320,(R u108 (R u76 Z600 76) 108)⟩,⟨Z1381,(R Z5289 u103 103),Z7839,Z1381⟩,⟨Z2351,Z5966,Z2351,Z2351⟩,⟨Z3216,(R Z6690 u116 116),Z3216,Z3216⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z4408 u90 90),(R Z7504 u88 88),(R u49 (R u1 Z830 1) 49)⟩,⟨(R (R Z1548 u90 90) u96 96),(R Z5393 u103 103),(R (R Z1548 u90 90) u96 96),(R (R Z1548 u90 90) u96 96)⟩,⟨(R u113 Z2533 113),Z6188,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3452,(R Z6826 u116 116),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3710,Z7127,(R u1 Z45 1)⟩,⟨Z1046,(R Z5078 u100 100),Z7648,Z1046⟩,⟨(R u38 Z1941 38),(R Z5531 u90 90),(R u38 Z1941 38),(R u38 Z1941 38)⟩,⟨Z2866,(R Z6386 u88 88),Z2866,Z2866⟩⟩,⟨⟨(R u72 (R u70 Z383 70) 72),Z3886,Z7226,(R u72 (R u70 Z383 70) 72)⟩,⟨Z1273,Z5201,Z7750,Z1273⟩,⟨(R u108 Z2173 108),(R Z5770 u100 100),(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨(R u127 Z3049 127),Z6540,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u79 Z648 79),Z4290,(R Z7367 u116 116),(R u79 Z648 79)⟩,⟨(R u32 Z1412 32),Z5314,(R u32 Z1412 32),(R u32 Z1412 32)⟩,⟨Z2367,Z6000,Z2367,Z2367⟩,⟨(R u127 Z3249 127),Z6739,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z913,Z4468,(R Z7522 u88 88),Z913⟩,⟨Z1659,Z5410,Z1659,Z1659⟩,⟨(R u49 Z2549 49),(R Z6226 u118 118),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3505,Z6847,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3761,Z7154,(R u65 Z116 65)⟩,⟨Z1081,(R (R Z5107 u90 90) u103 103),(R Z7671 u118 118),Z1081⟩,⟨Z2038,(R Z5568 u90 90),Z2038,Z2038⟩,⟨(R u49 Z2921 49),Z6420,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u65 Z452 65),Z4168,Z7248,(R u65 Z452 65)⟩,⟨Z1296,Z5221,(R Z7774 u118 118),Z1296⟩,⟨(R u108 Z2217 108),(R Z5828 u103 103),(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R u108 Z3107 108),Z6578,(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨(R Z697 u6 6),(R Z4316 u90 90),Z7425,(R Z697 u6 6)⟩,⟨Z1481,(R Z5334 u90 90),Z1481,Z1481⟩,⟨(R Z2400 u102 102),(R Z6114 u88 88),(R Z2400 u102 102),(R Z2400 u102 102)⟩,⟨(R u63 Z3265 63),Z6763,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨Z952,(R Z4568 u100 100),(R (R Z7544 u88 88) u118 118),Z952⟩,⟨(R (R Z1760 u100 100) u102 102),(R Z5430 u90 90),(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,⟨(R u113 Z2633 113),Z6260,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3559,Z7040,Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R u76 (R u72 Z172 72) 76),Z3823,Z7180,(R u76 (R u72 Z172 72) 76)⟩,⟨Z1141,Z5136,(R Z7702 u116 116),Z1141⟩,⟨Z2116,(R Z5584 u90 90),Z2116,Z2116⟩,⟨Z2966,Z6458,Z2966,Z2966⟩⟩,⟨⟨(R u76 Z500 76),Z4206,(R Z7275 u116 116),(R u76 Z500 76)⟩,⟨Z1341,Z5244,(R Z7813 u118 118),Z1341⟩,⟨Z2312,Z5863,Z2312,Z2312⟩,⟨(R u127 Z3166 127),Z6626,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R (R u15 Z741 15) u31 31),Z4356,(R Z7465 u116 116),(R (R u15 Z741 15) u31 31)⟩,⟨Z1506,(R Z5353 u100 100),Z1506,Z1506⟩,⟨(R u108 Z2492 108),Z6154,(R u108 Z2492 108),(R u108 Z2492 108)⟩,⟨(R Z3316 u96 96),(R Z6797 u88 88),(R Z3316 u96 96),(R Z3316 u96 96)⟩⟩,⟨⟨Z977,Z4664,(R (R Z7566 u88 88) u118 118),Z977⟩,⟨Z1819,(R Z5484 u103 103),Z1819,Z1819⟩,⟨Z2671,Z6306,Z2671,Z2671⟩,⟨Z3602,(R Z7082 u88 88),Z3602,Z3602⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3617,(R Z7088 u88 88),(R u1 Z5 1)⟩,⟨Z982,Z4684,Z7578,Z982⟩,⟨Z1828,Z5495,Z1828,Z1828⟩,⟨(R u49 Z2707 49),Z6316,(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨Z194,Z3830,(R Z7188 u88 88),Z194⟩,⟨Z1167,(R Z5153 u100 100),(R Z7710 u118 118),Z1167⟩,⟨Z2130,(R Z5610 u100 100),Z2130,Z2130⟩,⟨Z2977,Z6470,Z2977,Z2977⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),Z4226,(R Z7287 u116 116),(R u79 (R u76 Z543 76) 79)⟩,⟨Z1356,Z5255,(R Z7820 u116 116),Z1356⟩,⟨Z2327,Z5869,Z2327,Z2327⟩,⟨Z3194,(R Z6642 u116 116),Z3194,Z3194⟩⟩,⟨⟨(R u79 Z751 79),Z4366,(R Z7484 u118 118),(R u79 Z751 79)⟩,⟨(R u32 Z1513 32),Z5362,(R u32 Z1513 32),(R u32 Z1513 32)⟩,⟨(R u49 Z2514 49),Z6166,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3325,(R Z6805 u88 88),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3672,Z7108,(R u65 Z29 65)⟩,⟨(R (R Z1019 u88 88) u116 116),Z5060,(R Z7632 u118 118),(R (R Z1019 u88 88) u116 116)⟩,⟨(R (R Z1920 u102 102) u103 103),(R Z5514 u90 90),(R (R Z1920 u102 102) u103 103),(R (R Z1920 u102 102) u103 103)⟩,⟨(R u63 Z2815 63),(R Z6360 u88 88),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u72 (R u70 Z287 70) 72),Z3874,(R Z7211 u88 88),(R u72 (R u70 Z287 70) 72)⟩,⟨(R u32 Z1197 32),Z5188,Z7734,(R u32 Z1197 32)⟩,⟨(R Z2157 u44 44),(R Z5683 u103 103),(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨(R Z3013 u90 90),Z6512,(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨(R u108 (R u76 Z611 76) 108),(R Z4259 u90 90),(R Z7340 u116 116),(R u108 (R u76 Z611 76) 108)⟩,⟨Z1393,Z5299,(R (R Z7852 u116 116) u118 118),Z1393⟩,⟨(R u38 Z2356 38),Z5978,(R u38 Z2356 38),(R u38 Z2356 38)⟩,⟨Z3226,Z6700,Z3226,Z3226⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z4419 u90 90),(R (R Z7510 u88 88) u118 118),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5398,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2538 113),Z6198,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3465,Z6831,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3722,Z7133,(R u70 (R u65 Z66 65) 70)⟩,⟨Z1058,Z5087,Z7654,Z1058⟩,⟨Z1983,(R (R Z5548 u90 90) u100 100),Z1983,Z1983⟩,⟨Z2883,(R Z6398 u88 88),Z2883,Z2883⟩⟩,⟨⟨(R u1 Z414 1),Z4126,(R Z7235 u116 116),(R u1 Z414 1)⟩,⟨(R Z1283 u90 90),Z5206,(R Z7756 u116 116),(R Z1283 u90 90)⟩,⟨(R u108 Z2178 108),(R Z5776 u100 100),(R u108 Z2178 108),(R u108 Z2178 108)⟩,⟨(R u127 Z3063 127),Z6554,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u79 Z660 79),Z4300,(R Z7399 u88 88),(R u79 Z660 79)⟩,⟨(R u76 Z1440 76),Z5321,(R u76 Z1440 76),(R u76 Z1440 76)⟩,⟨Z2380,Z6016,Z2380,Z2380⟩,⟨(R u127 Z3254 127),Z6748,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z925,Z4492,(R (R Z7528 u88 88) u116 116),Z925⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5415,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2577 113),Z6236,(R u113 Z2577 113),(R u113 Z2577 113)⟩,⟨Z3525,Z6859,Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3767,Z7162,(R u65 Z128 65)⟩,⟨Z1091,(R Z5112 u90 90),(R Z7683 u118 118),Z1091⟩,⟨(R u72 Z2076 72),(R Z5573 u90 90),(R u72 Z2076 72),(R u72 Z2076 72)⟩,⟨(R u113 Z2940 113),Z6434,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨Z478,Z4186,(R Z7254 u116 116),Z478⟩,⟨Z1301,(R Z5228 u90 90),Z7793,Z1301⟩,⟨(R u108 (R u76 Z2272 76) 108),Z5843,(R u108 (R u76 Z2272 76) 108),(R u108 (R u76 Z2272 76) 108)⟩,⟨Z3124,(R Z6594 u118 118),Z3124,Z3124⟩⟩,⟨⟨(R u70 Z714 70),(R Z4330 u100 100),(R Z7441 u116 116),(R u70 Z714 70)⟩,⟨Z1493,(R Z5339 u90 90),Z1493,Z1493⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6126,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u63 Z3270 63),(R Z6776 u116 116),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨Z965,(R Z4588 u100 100),(R (R Z7550 u88 88) u118 118),Z965⟩,⟨Z1770,Z5447,Z1770,Z1770⟩,⟨Z2654,Z6278,Z2654,Z2654⟩,⟨Z3572,Z7047,Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3632,(R (R Z7093 u88 88) u118 118),(R u1 Z14 1)⟩,⟨Z986,Z4700,Z7587,Z986⟩,⟨Z1837,Z5500,Z1837,Z1837⟩,⟨(R u113 Z2743 113),Z6334,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u70 (R u65 Z221 65) 70),Z3847,Z7193,(R u70 (R u65 Z221 65) 70)⟩,⟨(R Z1176 u88 88),(R Z5168 u103 103),(R Z7715 u116 116),(R Z1176 u88 88)⟩,⟨Z2135,(R Z5628 u103 103),Z2135,Z2135⟩,⟨Z2986,(R Z6482 u116 116),Z2986,Z2986⟩⟩,⟨⟨(R u79 Z551 79),Z4238,(R Z7292 u118 118),(R u79 Z551 79)⟩,⟨(R Z1366 u31 31),(R Z5272 u100 100),(R Z7828 u118 118),(R Z1366 u31 31)⟩,⟨Z2343,Z5883,Z2343,Z2343⟩,⟨Z3198,Z6660,Z3198,Z3198⟩⟩,⟨⟨(R u79 Z755 79),(R Z4376 u90 90),(R Z7490 u88 88),(R u79 Z755 79)⟩,⟨Z1519,(R Z5377 u100 100),Z1519,Z1519⟩,⟨(R u113 Z2526 113),Z6174,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3357,Z6818,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3682,Z7114,(R u65 Z34 65)⟩,⟨Z1023,Z5069,(R Z7640 u116 116),Z1023⟩,⟨(R u38 Z1927 38),(R Z5519 u90 90),(R u38 Z1927 38),(R u38 Z1927 38)⟩,⟨(R u127 Z2837 127),(R Z6368 u88 88),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u15 Z320 15),Z3879,Z7215,(R u15 Z320 15)⟩,⟨Z1236,Z5192,(R Z7739 u118 118),Z1236⟩,⟨(R u108 Z2164 108),Z5703,(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨(R Z3017 u90 90),(R Z6526 u118 118),(R Z3017 u90 90),(R Z3017 u90 90)⟩⟩,⟨⟨(R u15 Z620 15),Z4266,Z7345,(R u15 Z620 15)⟩,⟨Z1398,Z5307,Z1398,Z1398⟩,⟨Z2360,Z5986,Z2360,Z2360⟩,⟨(R u63 Z3232 63),(R Z6708 u116 116),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z886,(R Z4440 u103 103),(R Z7514 u88 88),Z886⟩,⟨(R u32 Z1623 32),Z5402,(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨(R u49 Z2542 49),Z6206,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3491,(R Z6837 u118 118),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3738,Z7141,(R u65 Z70 65)⟩,⟨Z1072,Z5098,Z7659,Z1072⟩,⟨Z2002,(R (R Z5561 u90 90) u103 103),Z2002,Z2002⟩,⟨(R (R (R Z2907 u88 88) u116 116) u118 118),Z6406,(R (R (R Z2907 u88 88) u116 116) u118 118),(R (R (R Z2907 u88 88) u116 116) u118 118)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4134 u90 90),Z7239,(R u65 Z437 65)⟩,⟨Z1289,Z5210,Z7765,Z1289⟩,⟨Z2182,(R Z5784 u100 100),Z2182,Z2182⟩,⟨Z3086,(R Z6562 u118 118),Z3086,Z3086⟩⟩,⟨⟨Z683,Z4304,(R Z7407 u88 88),Z683⟩,⟨Z1454,Z5325,Z1454,Z1454⟩,⟨Z2390,Z6026,Z2390,Z2390⟩,⟨(R u127 Z3258 127),Z6752,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨Z939,Z4500,(R Z7535 u88 88),Z939⟩,⟨Z1712,(R Z5419 u90 90),Z1712,Z1712⟩,⟨(R u49 Z2596 49),Z6244,(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3542,Z6870,Z3542,Z3542⟩⟩⟩,⟨⟨⟨Z141,Z3774,(R (R Z7170 u116 116) u118 118),Z141⟩,⟨(R u70 Z1108 70),(R Z5117 u100 100),Z7689,(R u70 Z1108 70)⟩,⟨Z2086,(R Z5577 u90 90),Z2086,Z2086⟩,⟨(R u113 Z2952 113),(R Z6444 u118 118),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R Z483 u12 12),Z4192,(R Z7262 u116 116),(R Z483 u12 12)⟩,⟨Z1305,(R Z5232 u90 90),Z7797,Z1305⟩,⟨(R u108 Z2280 108),Z5849,(R u108 Z2280 108),(R u108 Z2280 108)⟩,⟨(R u127 Z3152 127),Z6604,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R Z720 u80 80),Z4342,Z7446,(R Z720 u80 80)⟩,⟨Z1497,Z5345,Z1497,Z1497⟩,⟨Z2454,Z6134,Z2454,Z2454⟩,⟨(R u63 (R u32 Z3274 32) 63),Z6783,(R u63 (R u32 Z3274 32) 63),(R u63 (R u32 Z3274 32) 63)⟩⟩,⟨⟨Z970,(R Z4636 u103 103),(R (R Z7555 u88 88) u118 118),Z970⟩,⟨Z1786,Z5452,Z1786,Z1786⟩,⟨Z2664,(R Z6286 u118 118),Z2664,Z2664⟩,⟨Z3579,Z7052,Z3579,Z3579⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3639,Z7098,(R u65 Z21 65)⟩,⟨Z990,Z4716,Z7608,Z990⟩,⟨(R u38 Z1873 38),Z5504,(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨(R u38 Z2756 38),(R Z6344 u118 118),(R u38 Z2756 38),(R u38 Z2756 38)⟩⟩,⟨⟨(R u65 Z232 65),Z3859,(R Z7200 u118 118),(R u65 Z232 65)⟩,⟨Z1183,Z5174,Z7722,Z1183⟩,⟨Z2143,Z5639,Z2143,Z2143⟩,⟨Z2992,Z6492,Z2992,Z2992⟩⟩,⟨⟨(R u76 Z594 76),Z4246,(R Z7309 u88 88),(R u76 Z594 76)⟩,⟨Z1371,(R Z5276 u100 100),(R Z7832 u118 118),Z1371⟩,⟨Z2348,Z5960,Z2348,Z2348⟩,⟨Z3209,(R Z6668 u118 118),Z3209,Z3209⟩⟩,⟨⟨(R u32 (R u15 Z768 15) 32),(R Z4400 u90 90),(R Z7501 u88 88),(R u32 (R u15 Z768 15) 32)⟩,⟨Z1536,(R Z5381 u100 100),Z1536,Z1536⟩,⟨(R u113 Z2530 113),Z6182,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3418,Z6822,Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3688,Z7124,(R u1 Z39 1)⟩,⟨Z1037,(R Z5074 u90 90),Z7644,Z1037⟩,⟨(R u38 Z1935 38),(R Z5528 u90 90),(R u38 Z1935 38),(R u38 Z1935 38)⟩,⟨(R Z2855 u103 103),(R Z6376 u88 88),(R Z2855 u103 103),(R Z2855 u103 103)⟩⟩,⟨⟨(R u79 Z340 79),Z3883,Z7220,(R u79 Z340 79)⟩,⟨Z1256,Z5196,Z7744,Z1256⟩,⟨Z2169,(R (R Z5764 u100 100) u103 103),Z2169,Z2169⟩,⟨(R u63 Z3024 63),Z6534,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u79 Z645 79),(R Z4276 u100 100),Z7356,(R u79 Z645 79)⟩,⟨(R u32 Z1405 32),Z5311,(R u32 Z1405 32),(R u32 Z1405 32)⟩,⟨Z2364,Z5994,Z2364,Z2364⟩,⟨(R u63 Z3241 63),Z6735,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z903,Z4456,(R (R Z7519 u88 88) u116 116),Z903⟩,⟨(R u32 (R Z1629 u31 31) 32),Z5407,(R u32 (R Z1629 u31 31) 32),(R u32 (R Z1629 u31 31) 32)⟩,⟨(R u49 Z2546 49),Z6218,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3498,Z6844,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3758,(R Z7149 u116 116),(R u1 Z92 1)⟩,⟨Z1077,(R Z5102 u90 90),Z7667,Z1077⟩,⟨(R u38 Z2033 38),(R (R Z5565 u90 90) u103 103),(R u38 Z2033 38),(R u38 Z2033 38)⟩,⟨(R (R (R Z2911 u88 88) u116 116) u118 118),Z6414,(R (R (R Z2911 u88 88) u116 116) u118 118),(R (R (R Z2911 u88 88) u116 116) u118 118)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4152 u100 100),(R Z7245 u116 116),(R u65 Z447 65)⟩,⟨Z1293,Z5218,Z7770,Z1293⟩,⟨(R Z2210 u44 44),(R Z5788 u100 100),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R Z3095 u44 44),Z6570,(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨Z694,Z4312,Z7412,Z694⟩,⟨(R Z1471 u31 31),(R (R Z5330 u90 90) u100 100),(R Z1471 u31 31),(R Z1471 u31 31)⟩,⟨Z2397,Z6106,Z2397,Z2397⟩,⟨(R u127 Z3262 127),Z6757,(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩,⟨⟨Z949,Z4512,(R Z7539 u88 88),Z949⟩,⟨Z1736,(R Z5427 u90 90),Z1736,Z1736⟩,⟨(R u49 Z2609 49),Z6252,(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3551,(R Z6882 u116 116),Z3551,Z3551⟩⟩⟩,⟨⟨⟨(R Z165 u12 12),Z3800,Z7176,(R Z165 u12 12)⟩,⟨Z1129,(R Z5128 u100 100),(R Z7695 u118 118),Z1129⟩,⟨Z2108,(R Z5581 u90 90),Z2108,Z2108⟩,⟨(R u113 Z2958 113),Z6452,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u76 Z489 76),(R Z4200 u90 90),(R Z7269 u116 116),(R u76 Z489 76)⟩,⟨Z1310,Z5240,(R Z7805 u116 116),Z1310⟩,⟨(R u108 (R Z2289 u100 100) 108),Z5857,(R u108 (R Z2289 u100 100) 108),(R u108 (R Z2289 u100 100) 108)⟩,⟨(R u127 Z3163 127),(R Z6620 u116 116),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u15 Z731 15),Z4350,Z7454,(R u15 Z731 15)⟩,⟨(R u32 Z1502 32),Z5349,(R u32 Z1502 32),(R u32 Z1502 32)⟩,⟨Z2478,Z6144,Z2478,Z2478⟩,⟨(R u127 Z3295 127),(R Z6794 u88 88),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨Z974,Z4652,(R Z7563 u88 88),Z974⟩,⟨(R (R Z1813 u100 100) u103 103),(R Z5470 u100 100),(R (R Z1813 u100 100) u103 103),(R (R Z1813 u100 100) u103 103)⟩,⟨Z2668,(R Z6294 u88 88),Z2668,Z2668⟩,⟨Z3593,(R Z7066 u118 118),Z3593,Z3593⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3651,(R Z7104 u116 116),(R u65 Z25 65)⟩,⟨Z1004,Z4732,(R Z7627 u116 116),Z1004⟩,⟨Z1885,Z5508,Z1885,Z1885⟩,⟨(R u38 Z2773 38),(R Z6354 u88 88),(R u38 Z2773 38),(R u38 Z2773 38)⟩⟩,⟨⟨(R u72 (R u70 Z275 70) 72),Z3864,(R Z7204 u88 88),(R u72 (R u70 Z275 70) 72)⟩,⟨Z1189,Z5182,(R (R Z7730 u116 116) u118 118),Z1189⟩,⟨Z2153,Z5649,Z2153,Z2153⟩,⟨Z3003,Z6500,Z3003,Z3003⟩⟩,⟨⟨(R u108 (R u76 Z601 76) 108),Z4254,Z7321,(R u108 (R u76 Z601 76) 108)⟩,⟨Z1388,Z5294,(R Z7841 u116 116),Z1388⟩,⟨Z2352,Z5968,Z2352,Z2352⟩,⟨Z3219,(R Z6692 u116 116),Z3219,Z3219⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z4412 u90 90),(R Z7505 u88 88),(R u49 (R u1 Z831 1) 49)⟩,⟨(R (R Z1549 u90 90) u96 96),(R Z5394 u103 103),(R (R Z1549 u90 90) u96 96),(R (R Z1549 u90 90) u96 96)⟩,⟨(R u113 Z2534 113),Z6190,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3454,(R Z6827 u118 118),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3716,Z7128,(R u70 (R u65 Z62 65) 70)⟩,⟨Z1048,Z5081,(R Z7649 u116 116),Z1048⟩,⟨(R u38 (R Z1946 u6 6) 38),(R (R Z5544 u90 90) u100 100),(R u38 (R Z1946 u6 6) 38),(R u38 (R Z1946 u6 6) 38)⟩,⟨Z2871,(R Z6388 u88 88),Z2871,Z2871⟩⟩,⟨⟨(R u72 Z386 72),(R Z3918 u90 90),Z7227,(R u72 Z386 72)⟩,⟨Z1274,Z5202,(R Z7751 u116 116),Z1274⟩,⟨(R u108 Z2174 108),(R Z5771 u100 100),(R u108 Z2174 108),(R u108 Z2174 108)⟩,⟨(R u127 Z3051 127),Z6542,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u79 Z656 79),Z4292,Z7379,(R u79 Z656 79)⟩,⟨(R Z1418 u12 12),Z5315,(R Z1418 u12 12),(R Z1418 u12 12)⟩,⟨(R u38 Z2368 38),Z6004,(R u38 Z2368 38),(R u38 Z2368 38)⟩,⟨(R u127 Z3250 127),Z6740,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R Z914 u90 90),(R Z4476 u100 100),(R Z7523 u88 88),(R Z914 u90 90)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5411,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2550 49),(R Z6228 u118 118),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3510,Z6848,Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3762,(R Z7155 u116 116),(R u65 Z117 65)⟩,⟨Z1083,(R Z5108 u90 90),Z7672,Z1083⟩,⟨(R u38 Z2041 38),(R Z5569 u90 90),(R u38 Z2041 38),(R u38 Z2041 38)⟩,⟨(R u49 Z2926 49),Z6422,(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨Z455,Z4172,Z7249,Z455⟩,⟨Z1297,(R Z5222 u90 90),(R Z7779 u116 116),Z1297⟩,⟨(R u108 Z2219 108),(R Z5832 u103 103),(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨(R u108 Z3109 108),Z6580,(R u108 Z3109 108),(R u108 Z3109 108)⟩⟩,⟨⟨(R u70 Z702 70),Z4318,Z7433,(R u70 Z702 70)⟩,⟨Z1483,(R Z5335 u90 90),Z1483,Z1483⟩,⟨Z2401,Z6118,Z2401,Z2401⟩,⟨(R u63 Z3266 63),(R Z6765 u88 88),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z953,(R Z4572 u100 100),(R Z7545 u88 88),Z953⟩,⟨(R (R Z1761 u100 100) u102 102),Z5436,(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨(R u113 Z2634 113),Z6262,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3560,Z7042,Z3560,Z3560⟩⟩⟩,⟨⟨⟨(R u72 Z173 72),Z3826,Z7181,(R u72 Z173 72)⟩,⟨Z1142,Z5137,(R Z7703 u118 118),Z1142⟩,⟨Z2119,(R Z5585 u90 90),Z2119,Z2119⟩,⟨Z2968,Z6460,Z2968,Z2968⟩⟩,⟨⟨(R Z510 u90 90),Z4208,(R Z7276 u118 118),(R Z510 u90 90)⟩,⟨Z1343,Z5245,Z7814,Z1343⟩,⟨Z2317,Z5864,Z2317,Z2317⟩,⟨Z3177,Z6628,Z3177,Z3177⟩⟩,⟨⟨(R u79 Z747 79),Z4358,Z7470,(R u79 Z747 79)⟩,⟨Z1507,Z5356,Z1507,Z1507⟩,⟨(R u108 Z2497 108),Z6156,(R u108 Z2497 108),(R u108 Z2497 108)⟩,⟨Z3317,(R Z6799 u88 88),Z3317,Z3317⟩⟩,⟨⟨Z978,Z4668,Z7567,Z978⟩,⟨Z1821,(R Z5485 u103 103),Z1821,Z1821⟩,⟨Z2672,Z6308,Z2672,Z2672⟩,⟨Z3613,(R Z7083 u88 88),Z3613,Z3613⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3618,(R Z7089 u88 88),(R u1 Z8 1)⟩,⟨Z983,Z4688,Z7581,Z983⟩,⟨Z1830,Z5496,Z1830,Z1830⟩,⟨(R u49 Z2719 49),Z6318,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u1 Z206 1),Z3831,Z7190,(R u1 Z206 1)⟩,⟨Z1168,(R Z5154 u100 100),Z7711,Z1168⟩,⟨Z2131,(R Z5613 u100 100),Z2131,Z2131⟩,⟨Z2978,Z6472,Z2978,Z2978⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),Z4228,(R Z7288 u118 118),(R u79 (R u76 Z544 76) 79)⟩,⟨(R Z1362 u31 31),Z5256,(R Z7821 u118 118),(R Z1362 u31 31)⟩,⟨Z2328,Z5870,Z2328,Z2328⟩,⟨Z3195,(R Z6648 u118 118),Z3195,Z3195⟩⟩,⟨⟨(R u79 Z752 79),Z4368,(R (R Z7486 u116 116) u118 118),(R u79 Z752 79)⟩,⟨(R u32 Z1514 32),(R (R Z5374 u100 100) u103 103),(R u32 Z1514 32),(R u32 Z1514 32)⟩,⟨(R u49 Z2515 49),Z6168,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3327,(R Z6815 u116 116),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3675,Z7109,(R u65 Z30 65)⟩,⟨(R Z1020 u116 116),(R Z5063 u100 100),Z7633,(R Z1020 u116 116)⟩,⟨(R Z1922 u102 102),(R Z5516 u90 90),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u63 Z2823 63),(R Z6362 u88 88),(R u63 Z2823 63),(R u63 Z2823 63)⟩⟩,⟨⟨(R (R u70 Z298 70) u102 102),Z3875,(R (R Z7212 u88 88) u116 116),(R (R u70 Z298 70) u102 102)⟩,⟨(R u32 Z1200 32),Z5189,Z7735,(R u32 Z1200 32)⟩,⟨(R Z2158 u44 44),Z5689,(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨(R Z3014 u90 90),Z6518,(R Z3014 u90 90),(R Z3014 u90 90)⟩⟩,⟨⟨(R (R u76 Z612 76) u80 80),(R Z4260 u90 90),(R Z7341 u118 118),(R (R u76 Z612 76) u80 80)⟩,⟨Z1394,Z5300,Z1394,Z1394⟩,⟨(R u38 Z2357 38),Z5980,(R u38 Z2357 38),(R u38 Z2357 38)⟩,⟨(R Z3227 u118 118),(R (R Z6702 u116 116) u118 118),(R Z3227 u118 118),(R Z3227 u118 118)⟩⟩,⟨⟨Z864,(R Z4420 u90 90),(R Z7511 u88 88),Z864⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5399,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2539 113),Z6200,(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨Z3467,Z6832,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3724,(R Z7134 u116 116),(R u70 (R u65 Z67 65) 70)⟩,⟨Z1063,(R Z5088 u90 90),Z7656,Z1063⟩,⟨Z1998,(R (R Z5549 u90 90) u100 100),Z1998,Z1998⟩,⟨Z2884,(R Z6400 u88 88),Z2884,Z2884⟩⟩,⟨⟨(R u1 Z415 1),Z4128,(R Z7236 u118 118),(R u1 Z415 1)⟩,⟨(R Z1285 u90 90),Z5207,Z7758,(R Z1285 u90 90)⟩,⟨Z2179,(R Z5779 u100 100),Z2179,Z2179⟩,⟨Z3068,Z6556,Z3068,Z3068⟩⟩,⟨⟨Z669,Z4301,(R Z7400 u88 88),Z669⟩,⟨(R (R Z1442 u90 90) u96 96),Z5322,(R (R Z1442 u90 90) u96 96),(R (R Z1442 u90 90) u96 96)⟩,⟨Z2381,(R Z6018 u116 116),Z2381,Z2381⟩,⟨(R u127 Z3255 127),Z6749,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z926,Z4494,(R (R Z7529 u88 88) u118 118),Z926⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5416,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R (R Z2593 u116 116) u118 118),(R Z6238 u88 88),(R (R Z2593 u116 116) u118 118),(R (R Z2593 u116 116) u118 118)⟩,⟨Z3528,(R Z6860 u116 116),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3769,(R Z7167 u116 116),(R u65 Z129 65)⟩,⟨Z1094,(R Z5113 u90 90),(R (R Z7685 u116 116) u118 118),Z1094⟩,⟨(R (R (R Z2077 u100 100) u102 102) u103 103),(R Z5574 u90 90),(R (R (R Z2077 u100 100) u102 102) u103 103),(R (R (R Z2077 u100 100) u102 102) u103 103)⟩,⟨(R u113 Z2943 113),Z6436,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R Z480 u12 12),Z4188,(R Z7255 u118 118),(R Z480 u12 12)⟩,⟨Z1302,(R Z5229 u90 90),(R (R Z7794 u116 116) u118 118),Z1302⟩,⟨(R u108 Z2274 108),Z5845,(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨(R u63 Z3127 63),(R Z6596 u118 118),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u70 Z715 70),(R Z4332 u100 100),(R Z7442 u118 118),(R u70 Z715 70)⟩,⟨Z1494,Z5340,Z1494,Z1494⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6128,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u63 (R u32 Z3271 32) 63),(R Z6777 u118 118),(R u63 (R u32 Z3271 32) 63),(R u63 (R u32 Z3271 32) 63)⟩⟩,⟨⟨Z966,(R Z4624 u103 103),(R Z7551 u88 88),Z966⟩,⟨Z1771,Z5449,Z1771,Z1771⟩,⟨Z2655,Z6280,Z2655,Z2655⟩,⟨Z3574,Z7049,Z3574,Z3574⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3633,(R Z7094 u88 88),(R u1 Z18 1)⟩,⟨Z987,Z4704,Z7590,Z987⟩,⟨(R Z1839 u44 44),Z5501,(R Z1839 u44 44),(R Z1839 u44 44)⟩,⟨(R u113 Z2744 113),Z6336,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u70 (R u65 Z225 65) 70),Z3848,Z7195,(R u70 (R u65 Z225 65) 70)⟩,⟨(R Z1177 u88 88),(R Z5169 u103 103),(R Z7716 u118 118),(R Z1177 u88 88)⟩,⟨Z2136,(R Z5630 u103 103),Z2136,Z2136⟩,⟨Z2987,(R Z6486 u118 118),Z2987,Z2987⟩⟩,⟨⟨(R u79 Z555 79),Z4240,Z7296,(R u79 Z555 79)⟩,⟨(R Z1367 u31 31),(R Z5273 u100 100),Z7829,(R Z1367 u31 31)⟩,⟨Z2344,Z5915,Z2344,Z2344⟩,⟨Z3200,(R Z6662 u116 116),Z3200,Z3200⟩⟩,⟨⟨(R (R u79 Z757 79) u80 80),(R (R Z4384 u90 90) u100 100),(R (R Z7498 u88 88) u116 116),(R (R u79 Z757 79) u80 80)⟩,⟨Z1525,(R Z5378 u100 100),Z1525,Z1525⟩,⟨(R u113 Z2527 113),Z6176,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3359,Z6819,Z3359,Z3359⟩⟩⟩,⟨⟨⟨Z35,Z3683,(R Z7115 u116 116),Z35⟩,⟨Z1025,Z5070,(R Z7641 u118 118),Z1025⟩,⟨(R u38 Z1929 38),(R Z5520 u90 90),(R u38 Z1929 38),(R u38 Z1929 38)⟩,⟨(R u127 Z2841 127),(R Z6370 u88 88),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u79 (R u72 Z328 72) 79),Z3880,Z7216,(R u79 (R u72 Z328 72) 79)⟩,⟨Z1247,Z5193,Z7740,Z1247⟩,⟨(R u108 Z2165 108),Z5704,(R u108 Z2165 108),(R u108 Z2165 108)⟩,⟨Z3018,(R Z6528 u118 118),Z3018,Z3018⟩⟩,⟨⟨(R u15 Z621 15),Z4268,(R Z7350 u116 116),(R u15 Z621 15)⟩,⟨(R u32 Z1399 32),Z5308,(R u32 Z1399 32),(R u32 Z1399 32)⟩,⟨Z2361,Z5988,Z2361,Z2361⟩,⟨(R u63 Z3233 63),(R Z6710 u118 118),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z887,Z4444,(R Z7515 u88 88),Z887⟩,⟨(R u32 Z1624 32),Z5404,(R u32 Z1624 32),(R u32 Z1624 32)⟩,⟨(R u49 Z2543 49),Z6208,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3493,Z6839,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3739,(R Z7142 u116 116),(R u65 Z71 65)⟩,⟨Z1074,Z5099,Z7660,Z1074⟩,⟨Z2030,(R (R Z5562 u90 90) u103 103),Z2030,Z2030⟩,⟨(R (R (R Z2908 u88 88) u116 116) u118 118),Z6408,(R (R (R Z2908 u88 88) u116 116) u118 118),(R (R (R Z2908 u88 88) u116 116) u118 118)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4136 u90 90),Z7240,(R u65 Z440 65)⟩,⟨Z1290,(R Z5212 u100 100),(R (R Z7766 u116 116) u118 118),Z1290⟩,⟨Z2187,(R Z5785 u100 100),Z2187,Z2187⟩,⟨(R Z3092 u44 44),(R Z6564 u118 118),(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨Z690,Z4306,(R (R Z7408 u88 88) u116 116),Z690⟩,⟨Z1465,Z5326,Z1465,Z1465⟩,⟨Z2393,Z6028,Z2393,Z2393⟩,⟨(R u127 Z3259 127),Z6753,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z940,Z4502,(R (R Z7536 u88 88) u116 116),Z940⟩,⟨(R u38 Z1723 38),(R (R Z5421 u90 90) u100 100),(R u38 Z1723 38),(R u38 Z1723 38)⟩,⟨(R u49 Z2597 49),Z6246,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3543,(R Z6878 u116 116),Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R (R Z162 u8 8) u12 12),Z3793,(R Z7171 u116 116),(R (R Z162 u8 8) u12 12)⟩,⟨(R u70 Z1110 70),Z5123,Z7690,(R u70 Z1110 70)⟩,⟨Z2089,(R Z5578 u90 90),Z2089,Z2089⟩,⟨(R u113 Z2953 113),Z6446,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z484,Z4194,(R Z7263 u118 118),Z484⟩,⟨Z1306,(R Z5233 u90 90),Z7799,Z1306⟩,⟨(R u108 (R u76 Z2281 76) 108),Z5850,(R u108 (R u76 Z2281 76) 108),(R u108 (R u76 Z2281 76) 108)⟩,⟨(R u127 Z3153 127),Z6608,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u15 Z726 15),Z4344,(R Z7450 u116 116),(R u15 Z726 15)⟩,⟨Z1499,Z5346,Z1499,Z1499⟩,⟨(R Z2475 u44 44),Z6136,(R Z2475 u44 44),(R Z2475 u44 44)⟩,⟨(R u127 Z3291 127),Z6784,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨Z971,(R Z4640 u103 103),(R Z7556 u88 88),Z971⟩,⟨Z1788,(R (R Z5465 u100 100) u103 103),Z1788,Z1788⟩,⟨Z2665,(R Z6288 u118 118),Z2665,Z2665⟩,⟨Z3585,Z7058,Z3585,Z3585⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3641,Z7099,(R u65 Z22 65)⟩,⟨Z995,Z4720,(R Z7610 u118 118),Z995⟩,⟨(R u38 Z1874 38),Z5505,(R u38 Z1874 38),(R u38 Z1874 38)⟩,⟨(R u38 Z2761 38),Z6346,(R u38 Z2761 38),(R u38 Z2761 38)⟩⟩,⟨⟨(R u65 Z237 65),Z3860,Z7201,(R u65 Z237 65)⟩,⟨(R u32 Z1184 32),Z5177,(R Z7727 u116 116),(R u32 Z1184 32)⟩,⟨Z2144,Z5641,Z2144,Z2144⟩,⟨Z2994,Z6494,Z2994,Z2994⟩⟩,⟨⟨(R u108 (R u76 Z595 76) 108),Z4248,(R Z7313 u88 88),(R u108 (R u76 Z595 76) 108)⟩,⟨Z1375,(R Z5285 u103 103),(R Z7837 u116 116),Z1375⟩,⟨Z2349,Z5962,Z2349,Z2349⟩,⟨Z3210,Z6670,Z3210,Z3210⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z4401 u90 90),(R Z7502 u88 88),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1546,(R Z5390 u103 103),Z1546,Z1546⟩,⟨(R u113 Z2531 113),Z6184,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3420,Z6823,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3697,(R Z7125 u116 116),(R u1 Z43 1)⟩,⟨Z1038,Z5075,Z7645,Z1038⟩,⟨(R u38 Z1936 38),(R Z5529 u90 90),(R u38 Z1936 38),(R u38 Z1936 38)⟩,⟨Z2859,(R Z6378 u88 88),Z2859,Z2859⟩⟩,⟨⟨(R u79 Z343 79),Z3884,(R Z7224 u116 116),(R u79 Z343 79)⟩,⟨Z1259,(R Z5198 u100 100),(R Z7745 u116 116),Z1259⟩,⟨Z2171,(R (R Z5765 u100 100) u103 103),Z2171,Z2171⟩,⟨(R u63 Z3025 63),Z6536,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u79 Z646 79),(R Z4282 u103 103),(R Z7359 u116 116),(R u79 Z646 79)⟩,⟨(R u32 Z1407 32),Z5312,(R u32 Z1407 32),(R u32 Z1407 32)⟩,⟨(R u38 Z2365 38),Z5996,(R u38 Z2365 38),(R u38 Z2365 38)⟩,⟨(R u63 (R Z3247 u31 31) 63),Z6736,(R u63 (R Z3247 u31 31) 63),(R u63 (R Z3247 u31 31) 63)⟩⟩,⟨⟨Z906,Z4464,(R (R Z7520 u88 88) u118 118),Z906⟩,⟨(R u32 (R Z1630 u31 31) 32),Z5408,(R u32 (R Z1630 u31 31) 32),(R u32 (R Z1630 u31 31) 32)⟩,⟨(R u49 Z2547 49),Z6220,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3500,(R Z6845 u116 116),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3759,(R Z7150 u118 118),(R u1 Z104 1)⟩,⟨Z1078,(R Z5103 u90 90),Z7669,Z1078⟩,⟨Z2035,(R Z5566 u90 90),Z2035,Z2035⟩,⟨Z2912,Z6416,Z2912,Z2912⟩⟩,⟨⟨(R u65 Z449 65),(R Z4160 u103 103),(R Z7246 u118 118),(R u65 Z449 65)⟩,⟨Z1294,Z5219,Z7772,Z1294⟩,⟨(R Z2212 u44 44),(R Z5819 u103 103),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R Z3096 u44 44),Z6572,(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨(R Z695 u6 6),(R Z4314 u90 90),(R Z7421 u118 118),(R Z695 u6 6)⟩,⟨Z1478,(R (R Z5332 u90 90) u103 103),Z1478,Z1478⟩,⟨(R Z2398 u102 102),Z6108,(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨(R u127 Z3263 127),(R Z6761 u116 116),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨Z950,(R (R Z4560 u100 100) u103 103),(R Z7540 u88 88),Z950⟩,⟨Z1758,(R Z5428 u90 90),Z1758,Z1758⟩,⟨(R u49 Z2610 49),Z6254,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3553,(R Z6883 u118 118),Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u12 12),Z3813,Z7177,(R (R Z166 u8 8) u12 12)⟩,⟨Z1130,Z5134,Z7696,Z1130⟩,⟨Z2110,(R Z5582 u90 90),Z2110,Z2110⟩,⟨Z2961,Z6454,Z2961,Z2961⟩⟩,⟨⟨(R u76 Z496 76),Z4202,(R Z7270 u118 118),(R u76 Z496 76)⟩,⟨Z1311,Z5241,Z7807,Z1311⟩,⟨Z2295,Z5858,Z2295,Z2295⟩,⟨(R u127 Z3164 127),(R Z6622 u118 118),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u15 Z732 15),Z4352,(R Z7458 u116 116),(R u15 Z732 15)⟩,⟨(R u32 Z1503 32),Z5350,(R u32 Z1503 32),(R u32 Z1503 32)⟩,⟨(R Z2479 u44 44),Z6146,(R Z2479 u44 44),(R Z2479 u44 44)⟩,⟨(R u127 Z3296 127),(R Z6795 u88 88),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨Z975,Z4656,(R (R (R Z7564 u88 88) u116 116) u118 118),Z975⟩,⟨(R (R Z1814 u100 100) u103 103),(R Z5471 u100 100),(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,⟨Z2669,Z6298,Z2669,Z2669⟩,⟨Z3595,Z7067,Z3595,Z3595⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3652,(R Z7105 u118 118),(R u65 Z26 65)⟩,⟨Z1010,Z5057,(R Z7628 u118 118),Z1010⟩,⟨Z1887,(R Z5509 u90 90),Z1887,Z1887⟩,⟨Z2775,(R Z6356 u88 88),Z2775,Z2775⟩⟩,⟨⟨(R u72 (R u70 Z276 70) 72),Z3866,(R Z7205 u88 88),(R u72 (R u70 Z276 70) 72)⟩,⟨(R u32 Z1191 32),Z5183,(R Z7731 u116 116),(R u32 Z1191 32)⟩,⟨Z2154,(R (R Z5664 u100 100) u103 103),Z2154,Z2154⟩,⟨Z3005,Z6502,Z3005,Z3005⟩⟩,⟨⟨(R u76 Z605 76),Z4256,(R Z7330 u118 118),(R u76 Z605 76)⟩,⟨Z1389,Z5295,(R Z7842 u118 118),Z1389⟩,⟨(R u38 Z2353 38),Z5970,(R u38 Z2353 38),(R u38 Z2353 38)⟩,⟨Z3222,(R Z6694 u118 118),Z3222,Z3222⟩⟩,⟨⟨(R u113 (R u65 Z847 65) 113),(R Z4414 u90 90),(R Z7506 u88 88),(R u113 (R u65 Z847 65) 113)⟩,⟨(R Z1550 u96 96),(R Z5395 u103 103),(R Z1550 u96 96),(R Z1550 u96 96)⟩,⟨(R u113 Z2535 113),Z6192,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3455,Z6828,Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3718,Z7129,(R u65 Z63 65)⟩,⟨Z1051,Z5084,(R Z7650 u118 118),Z1051⟩,⟨(R u38 (R Z1948 u6 6) 38),(R (R Z5545 u90 90) u100 100),(R u38 (R Z1948 u6 6) 38),(R u38 (R Z1948 u6 6) 38)⟩,⟨Z2872,(R (R Z6390 u88 88) u116 116),Z2872,Z2872⟩⟩,⟨⟨(R u72 (R u70 Z392 70) 72),Z3922,Z7228,(R u72 (R u70 Z392 70) 72)⟩,⟨Z1277,Z5203,(R Z7752 u118 118),Z1277⟩,⟨(R u108 Z2175 108),(R Z5772 u100 100),(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨(R u127 Z3056 127),Z6544,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u79 Z657 79),Z4294,(R Z7380 u116 116),(R u79 Z657 79)⟩,⟨(R u76 Z1428 76),(R Z5317 u100 100),(R u76 Z1428 76),(R u76 Z1428 76)⟩,⟨Z2375,Z6006,Z2375,Z2375⟩,⟨(R u127 Z3251 127),(R Z6745 u116 116),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R Z915 u90 90),(R Z4482 u103 103),(R Z7524 u88 88),(R Z915 u90 90)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5412,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2551 49),Z6230,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3517,Z6849,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3763,(R Z7156 u118 118),(R u65 Z118 65)⟩,⟨Z1085,(R Z5109 u90 90),(R Z7675 u116 116),Z1085⟩,⟨(R u38 Z2042 38),(R Z5570 u90 90),(R u38 Z2042 38),(R u38 Z2042 38)⟩,⟨(R u49 Z2927 49),Z6424,(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨Z459,Z4176,Z7250,Z459⟩,⟨Z1298,(R Z5223 u90 90),Z7783,Z1298⟩,⟨(R u108 Z2224 108),(R Z5833 u103 103),(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R u108 Z3113 108),Z6586,(R u108 Z3113 108),(R u108 Z3113 108)⟩⟩,⟨⟨Z703,Z4320,Z7434,Z703⟩,⟨Z1490,(R Z5336 u90 90),Z1490,Z1490⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6120,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u63 Z3267 63),Z6767,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨Z960,(R Z4576 u100 100),(R Z7546 u88 88),Z960⟩,⟨(R Z1762 u100 100),Z5439,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u113 Z2635 113),Z6264,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3563,Z7043,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u76 (R u72 Z178 72) 76),Z3827,(R Z7185 u116 116),(R u76 (R u72 Z178 72) 76)⟩,⟨(R Z1153 u31 31),(R (R Z5149 u100 100) u103 103),Z7706,(R Z1153 u31 31)⟩,⟨Z2121,(R Z5586 u90 90),Z2121,Z2121⟩,⟨Z2969,Z6462,Z2969,Z2969⟩⟩,⟨⟨Z512,(R Z4214 u100 100),Z7277,Z512⟩,⟨Z1344,Z5246,(R (R Z7815 u116 116) u118 118),Z1344⟩,⟨Z2318,Z5865,Z2318,Z2318⟩,⟨Z3182,Z6630,Z3182,Z3182⟩⟩,⟨⟨(R u79 Z748 79),Z4360,(R Z7471 u116 116),(R u79 Z748 79)⟩,⟨Z1510,Z5359,Z1510,Z1510⟩,⟨(R Z2504 u80 80),(R Z6158 u116 116),(R Z2504 u80 80),(R Z2504 u80 80)⟩,⟨Z3318,(R Z6802 u88 88),Z3318,Z3318⟩⟩,⟨⟨Z979,Z4672,Z7571,Z979⟩,⟨Z1822,Z5490,Z1822,Z1822⟩,⟨Z2673,Z6310,Z2673,Z2673⟩,⟨Z3614,(R Z7084 u88 88),Z3614,Z3614⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3619,(R Z7091 u88 88),(R u1 Z10 1)⟩,⟨Z984,Z4692,Z7584,Z984⟩,⟨Z1831,Z5497,Z1831,Z1831⟩,⟨(R u113 Z2738 113),Z6322,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u1 Z211 1),Z3832,Z7191,(R u1 Z211 1)⟩,⟨Z1171,(R Z5155 u100 100),Z7712,Z1171⟩,⟨Z2133,(R Z5614 u100 100),Z2133,Z2133⟩,⟨Z2981,Z6478,Z2981,Z2981⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),Z4232,(R (R Z7290 u116 116) u118 118),(R u79 (R u76 Z545 76) 79)⟩,⟨(R Z1363 u31 31),(R (R Z5269 u100 100) u103 103),Z7822,(R Z1363 u31 31)⟩,⟨Z2339,Z5871,Z2339,Z2339⟩,⟨Z3196,Z6650,Z3196,Z3196⟩⟩,⟨⟨(R u79 Z753 79),(R Z4372 u90 90),(R Z7488 u118 118),(R u79 Z753 79)⟩,⟨(R u32 Z1515 32),(R Z5375 u100 100),(R u32 Z1515 32),(R u32 Z1515 32)⟩,⟨(R u49 Z2524 49),Z6170,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3351,(R Z6816 u118 118),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3677,Z7111,(R u65 Z31 65)⟩,⟨(R (R Z1021 u88 88) u116 116),Z5066,Z7634,(R (R Z1021 u88 88) u116 116)⟩,⟨(R u38 Z1925 38),(R Z5517 u90 90),(R u38 Z1925 38),(R u38 Z1925 38)⟩,⟨(R u63 Z2826 63),(R Z6364 u88 88),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨Z300,Z3876,(R (R Z7213 u88 88) u118 118),Z300⟩,⟨(R Z1205 u8 8),Z5190,Z7737,(R Z1205 u8 8)⟩,⟨(R Z2159 u44 44),Z5694,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R Z3015 u90 90),Z6520,(R Z3015 u90 90),(R Z3015 u90 90)⟩⟩,⟨⟨Z618,Z4262,Z7342,Z618⟩,⟨(R u32 Z1395 32),Z5303,(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨Z2358,Z5982,Z2358,Z2358⟩,⟨(R Z3228 u118 118),(R (R Z6704 u116 116) u118 118),(R Z3228 u118 118),(R Z3228 u118 118)⟩⟩,⟨⟨Z875,Z4424,(R Z7512 u88 88),Z875⟩,⟨(R u32 Z1617 32),Z5400,(R u32 Z1617 32),(R u32 Z1617 32)⟩,⟨(R u113 Z2540 113),Z6202,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3488,Z6835,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3733,Z7136,(R u70 (R u65 Z68 65) 70)⟩,⟨Z1070,Z5090,(R Z7657 u116 116),Z1070⟩,⟨Z1999,(R (R Z5550 u90 90) u100 100),Z1999,Z1999⟩,⟨Z2885,Z6402,Z2885,Z2885⟩⟩,⟨⟨(R u1 Z426 1),Z4130,Z7237,(R u1 Z426 1)⟩,⟨(R Z1286 u90 90),(R Z5208 u90 90),(R Z7763 u116 116),(R Z1286 u90 90)⟩,⟨Z2180,(R Z5780 u100 100),Z2180,Z2180⟩,⟨Z3071,(R Z6558 u116 116),Z3071,Z3071⟩⟩,⟨⟨Z671,Z4302,(R Z7402 u88 88),Z671⟩,⟨Z1447,Z5323,Z1447,Z1447⟩,⟨Z2384,(R Z6022 u118 118),Z2384,Z2384⟩,⟨(R u127 Z3256 127),(R Z6750 u88 88),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z934,Z4496,(R Z7530 u88 88),Z934⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5417,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2594,(R Z6240 u88 88),Z2594,Z2594⟩,⟨Z3536,(R Z6861 u118 118),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3771,(R Z7168 u118 118),(R u65 Z130 65)⟩,⟨(R Z1097 u6 6),(R Z5114 u90 90),(R Z7686 u116 116),(R Z1097 u6 6)⟩,⟨Z2083,(R Z5575 u90 90),Z2083,Z2083⟩,⟨(R u113 Z2946 113),(R Z6438 u116 116),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R Z481 u12 12),Z4190,Z7256,(R Z481 u12 12)⟩,⟨Z1303,(R Z5230 u90 90),(R Z7795 u116 116),Z1303⟩,⟨(R u108 (R u76 Z2275 76) 108),Z5846,(R u108 (R u76 Z2275 76) 108),(R u108 (R u76 Z2275 76) 108)⟩,⟨(R u63 Z3128 63),Z6598,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z716,(R Z4338 u103 103),Z7443,Z716⟩,⟨Z1495,(R Z5342 u100 100),Z1495,Z1495⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6130,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u63 Z3272 63),(R Z6779 u88 88),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨Z967,(R Z4628 u103 103),(R Z7553 u88 88),Z967⟩,⟨Z1772,Z5450,Z1772,Z1772⟩,⟨Z2656,(R Z6282 u116 116),Z2656,Z2656⟩,⟨Z3575,(R Z7050 u116 116),Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3635,Z7096,(R u65 Z19 65)⟩,⟨Z988,Z4708,Z7596,Z988⟩,⟨(R Z1843 u44 44),Z5502,(R Z1843 u44 44),(R Z1843 u44 44)⟩,⟨(R u113 Z2745 113),(R Z6338 u116 116),(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u70 (R u65 Z226 65) 70),Z3854,Z7198,(R u70 (R u65 Z226 65) 70)⟩,⟨(R Z1179 u88 88),(R Z5171 u103 103),Z7717,(R Z1179 u88 88)⟩,⟨Z2141,Z5634,Z2141,Z2141⟩,⟨Z2989,(R Z6488 u118 118),Z2989,Z2989⟩⟩,⟨⟨(R u79 Z556 79),Z4242,(R Z7305 u118 118),(R u79 Z556 79)⟩,⟨Z1369,(R Z5274 u100 100),(R (R Z7830 u116 116) u118 118),Z1369⟩,⟨Z2345,Z5951,Z2345,Z2345⟩,⟨Z3201,(R Z6664 u116 116),Z3201,Z3201⟩⟩,⟨⟨(R u32 (R u15 Z761 15) 32),(R (R Z4392 u90 90) u103 103),(R (R Z7499 u88 88) u118 118),(R u32 (R u15 Z761 15) 32)⟩,⟨Z1534,(R Z5379 u100 100),Z1534,Z1534⟩,⟨(R u113 Z2528 113),(R Z6178 u88 88),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3412,Z6820,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3684,Z7117,(R u1 Z37 1)⟩,⟨Z1031,Z5071,Z7642,Z1031⟩,⟨(R u38 Z1930 38),(R (R Z5522 u90 90) u100 100),(R u38 Z1930 38),(R u38 Z1930 38)⟩,⟨(R u127 Z2847 127),(R Z6372 u88 88),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u79 (R u72 Z331 72) 79),Z3881,Z7217,(R u79 (R u72 Z331 72) 79)⟩,⟨Z1248,(R Z5194 u90 90),Z7741,Z1248⟩,⟨(R u108 Z2166 108),Z5706,(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨(R u63 Z3019 63),Z6530,(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u15 Z622 15),(R Z4274 u100 100),(R Z7351 u118 118),(R u15 Z622 15)⟩,⟨(R u32 Z1401 32),Z5309,(R u32 Z1401 32),(R u32 Z1401 32)⟩,⟨(R u38 Z2362 38),Z5990,(R u38 Z2362 38),(R u38 Z2362 38)⟩,⟨(R u63 Z3237 63),(R Z6712 u118 118),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z888,Z4448,(R Z7516 u88 88),Z888⟩,⟨(R u32 (R Z1627 u31 31) 32),Z5405,(R u32 (R Z1627 u31 31) 32),(R u32 (R Z1627 u31 31) 32)⟩,⟨(R u49 Z2544 49),Z6210,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3495,Z6840,Z3495,Z3495⟩⟩⟩,⟨⟨⟨Z88,Z3741,Z7144,Z88⟩,⟨Z1075,Z5100,Z7663,Z1075⟩,⟨(R u38 Z2031 38),(R (R Z5563 u90 90) u103 103),(R u38 Z2031 38),(R u38 Z2031 38)⟩,⟨(R (R Z2909 u88 88) u118 118),Z6410,(R (R Z2909 u88 88) u118 118),(R (R Z2909 u88 88) u118 118)⟩⟩,⟨⟨(R u65 Z441 65),Z4140,Z7241,(R u65 Z441 65)⟩,⟨Z1291,(R Z5214 u103 103),(R Z7767 u116 116),Z1291⟩,⟨Z2189,(R Z5786 u100 100),Z2189,Z2189⟩,⟨Z3093,Z6566,Z3093,Z3093⟩⟩,⟨⟨(R Z692 u6 6),Z4308,(R (R Z7409 u88 88) u118 118),(R Z692 u6 6)⟩,⟨(R Z1468 u31 31),(R Z5327 u90 90),(R Z1468 u31 31),(R Z1468 u31 31)⟩,⟨(R Z2395 u102 102),Z6102,(R Z2395 u102 102),(R Z2395 u102 102)⟩,⟨(R u127 Z3260 127),Z6754,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨Z941,Z4504,(R (R Z7537 u88 88) u118 118),Z941⟩,⟨(R u38 Z1729 38),(R Z5424 u90 90),(R u38 Z1729 38),(R u38 Z1729 38)⟩,⟨(R u49 Z2598 49),Z6248,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3545,Z6880,Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u12 12),Z3794,(R Z7172 u118 118),(R (R Z163 u8 8) u12 12)⟩,⟨(R u70 Z1119 70),Z5125,Z7693,(R u70 Z1119 70)⟩,⟨Z2095,(R Z5579 u90 90),Z2095,Z2095⟩,⟨(R u113 Z2955 113),Z6448,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R Z485 u12 12),Z4196,Z7264,(R Z485 u12 12)⟩,⟨Z1307,Z5235,Z7802,Z1307⟩,⟨(R u108 (R u76 Z2284 76) 108),Z5851,(R u108 (R u76 Z2284 76) 108),(R u108 (R u76 Z2284 76) 108)⟩,⟨(R u127 Z3154 127),Z6616,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u15 Z727 15),Z4346,(R Z7451 u118 118),(R u15 Z727 15)⟩,⟨Z1500,Z5347,Z1500,Z1500⟩,⟨(R Z2476 u44 44),Z6138,(R Z2476 u44 44),(R Z2476 u44 44)⟩,⟨(R u127 Z3292 127),(R Z6790 u116 116),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨Z972,(R Z4644 u103 103),(R (R Z7561 u88 88) u116 116),Z972⟩,⟨Z1789,(R Z5466 u100 100),Z1789,Z1789⟩,⟨Z2666,Z6290,Z2666,Z2666⟩,⟨Z3589,Z7060,Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3642,Z7100,(R u65 Z23 65)⟩,⟨Z998,Z4724,Z7614,Z998⟩,⟨(R u38 Z1875 38),Z5506,(R u38 Z1875 38),(R u38 Z1875 38)⟩,⟨(R u38 Z2767 38),Z6348,(R u38 Z2767 38),(R u38 Z2767 38)⟩⟩,⟨⟨(R u65 Z238 65),Z3861,(R Z7202 u88 88),(R u65 Z238 65)⟩,⟨Z1186,Z5178,(R Z7728 u118 118),Z1186⟩,⟨Z2145,Z5647,Z2145,Z2145⟩,⟨Z2997,Z6496,Z2997,Z2997⟩⟩,⟨⟨(R u76 Z599 76),Z4250,(R (R Z7317 u88 88) u116 116),(R u76 Z599 76)⟩,⟨Z1376,(R Z5288 u103 103),(R Z7838 u118 118),Z1376⟩,⟨(R u38 Z2350 38),Z5964,(R u38 Z2350 38),(R u38 Z2350 38)⟩,⟨Z3213,Z6672,Z3213,Z3213⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z4404 u90 90),(R Z7503 u88 88),(R u49 (R u1 Z827 1) 49)⟩,⟨(R (R Z1547 u90 90) u96 96),(R Z5391 u103 103),(R (R Z1547 u90 90) u96 96),(R (R Z1547 u90 90) u96 96)⟩,⟨(R u113 Z2532 113),Z6186,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3451,Z6825,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3704,(R Z7126 u118 118),(R u1 Z44 1)⟩,⟨Z1045,Z5076,Z7646,Z1045⟩,⟨(R u38 Z1938 38),(R Z5530 u90 90),(R u38 Z1938 38),(R u38 Z1938 38)⟩,⟨Z2865,(R Z6380 u88 88),Z2865,Z2865⟩⟩,⟨⟨(R u72 (R u70 Z380 70) 72),Z3885,(R Z7225 u118 118),(R u72 (R u70 Z380 70) 72)⟩,⟨Z1260,(R Z5200 u103 103),Z7747,Z1260⟩,⟨Z2172,(R Z5769 u100 100),Z2172,Z2172⟩,⟨(R u63 Z3037 63),Z6538,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u79 Z647 79),Z4288,Z7361,(R u79 Z647 79)⟩,⟨Z1409,(R Z5313 u90 90),Z1409,Z1409⟩,⟨(R u38 Z2366 38),Z5998,(R u38 Z2366 38),(R u38 Z2366 38)⟩,⟨(R u127 Z3248 127),Z6738,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R Z911 u90 90),Z4466,(R Z7521 u88 88),(R Z911 u90 90)⟩,⟨(R u32 (R Z1631 u31 31) 32),Z5409,(R u32 (R Z1631 u31 31) 32),(R u32 (R Z1631 u31 31) 32)⟩,⟨(R u49 Z2548 49),(R Z6222 u116 116),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3501,(R Z6846 u118 118),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3760,Z7151,(R u65 Z115 65)⟩,⟨Z1080,(R (R Z5105 u90 90) u100 100),(R Z7670 u116 116),Z1080⟩,⟨Z2036,(R Z5567 u90 90),Z2036,Z2036⟩,⟨(R u49 Z2920 49),Z6418,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u65 Z450 65),Z4164,Z7247,(R u65 Z450 65)⟩,⟨Z1295,Z5220,(R Z7773 u116 116),Z1295⟩,⟨(R Z2214 u44 44),(R Z5824 u103 103),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R Z3097 u44 44),Z6576,(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨(R Z696 u6 6),(R Z4315 u90 90),Z7423,(R Z696 u6 6)⟩,⟨Z1479,(R Z5333 u90 90),Z1479,Z1479⟩,⟨(R Z2399 u102 102),Z6110,(R Z2399 u102 102),(R Z2399 u102 102)⟩,⟨Z3264,(R Z6762 u118 118),Z3264,Z3264⟩⟩,⟨⟨Z951,(R Z4564 u100 100),(R (R Z7543 u88 88) u116 116),Z951⟩,⟨(R (R Z1759 u100 100) u102 102),(R Z5429 u90 90),(R (R Z1759 u100 100) u102 102),(R (R Z1759 u100 100) u102 102)⟩,⟨(R u113 Z2632 113),Z6256,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3555,(R Z7039 u88 88),Z3555,Z3555⟩⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u12 12),Z3817,Z7178,(R (R Z167 u8 8) u12 12)⟩,⟨Z1133,Z5135,Z7698,Z1133⟩,⟨Z2112,(R Z5583 u90 90),Z2112,Z2112⟩,⟨Z2965,Z6456,Z2965,Z2965⟩⟩,⟨⟨(R u76 Z498 76),Z4204,Z7274,(R u76 Z498 76)⟩,⟨Z1314,Z5243,(R Z7812 u116 116),Z1314⟩,⟨Z2300,Z5859,Z2300,Z2300⟩,⟨(R u127 Z3165 127),(R Z6624 u118 118),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u15 Z735 15),Z4354,(R Z7459 u118 118),(R u15 Z735 15)⟩,⟨(R u32 Z1504 32),Z5351,(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨(R u108 Z2491 108),Z6148,(R u108 Z2491 108),(R u108 Z2491 108)⟩,⟨(R u127 Z3298 127),(R Z6796 u88 88),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨Z976,Z4660,(R (R Z7565 u88 88) u116 116),Z976⟩,⟨(R Z1817 u103 103),(R Z5472 u100 100),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2670,Z6302,Z2670,Z2670⟩,⟨Z3596,(R Z7080 u118 118),Z3596,Z3596⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3653,Z7106,(R u65 Z27 65)⟩,⟨(R Z1017 u88 88),Z5058,(R (R Z7630 u116 116) u118 118),(R Z1017 u88 88)⟩,⟨(R (R Z1918 u102 102) u103 103),(R (R Z5511 u90 90) u100 100),(R (R Z1918 u102 102) u103 103),(R (R Z1918 u102 102) u103 103)⟩,⟨Z2806,(R Z6358 u88 88),Z2806,Z2806⟩⟩,⟨⟨(R u72 (R u70 Z284 70) 72),Z3868,(R Z7206 u88 88),(R u72 (R u70 Z284 70) 72)⟩,⟨(R u32 Z1193 32),Z5185,(R Z7732 u118 118),(R u32 Z1193 32)⟩,⟨Z2155,(R Z5668 u100 100),Z2155,Z2155⟩,⟨Z3008,Z6504,Z3008,Z3008⟩⟩,⟨⟨(R u108 (R u76 Z606 76) 108),(R Z4257 u90 90),Z7332,(R u108 (R u76 Z606 76) 108)⟩,⟨Z1390,Z5296,(R Z7850 u116 116),Z1390⟩,⟨Z2354,(R Z5974 u88 88),Z2354,Z2354⟩,⟨(R Z3224 u118 118),(R Z6696 u118 118),(R Z3224 u118 118),(R Z3224 u118 118)⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z4416 u90 90),(R Z7508 u88 88),(R u113 (R u65 Z853 65) 113)⟩,⟨(R (R Z1552 u90 90) u96 96),(R Z5396 u103 103),(R (R Z1552 u90 90) u96 96),(R (R Z1552 u90 90) u96 96)⟩,⟨(R u113 Z2536 113),Z6194,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3456,Z6829,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3719,Z7130,(R u65 Z64 65)⟩,⟨Z1052,Z5085,Z7651,Z1052⟩,⟨(R u38 (R Z1950 u6 6) 38),(R (R Z5546 u90 90) u100 100),(R u38 (R Z1950 u6 6) 38),(R u38 (R Z1950 u6 6) 38)⟩,⟨Z2875,(R (R Z6394 u88 88) u118 118),Z2875,Z2875⟩⟩,⟨⟨(R (R (R u72 Z404 72) u80 80) u88 88),Z4122,Z7231,(R (R (R u72 Z404 72) u80 80) u88 88)⟩,⟨Z1280,Z5204,Z7753,Z1280⟩,⟨(R u108 Z2176 108),(R Z5773 u100 100),(R u108 Z2176 108),(R u108 Z2176 108)⟩,⟨(R u127 Z3061 127),Z6546,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u79 Z658 79),Z4296,Z7387,(R u79 Z658 79)⟩,⟨Z1429,(R Z5319 u103 103),Z1429,Z1429⟩,⟨Z2377,Z6008,Z2377,Z2377⟩,⟨(R u127 Z3252 127),(R Z6746 u118 118),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z917,(R Z4484 u103 103),(R Z7525 u88 88),Z917⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5413,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2575 113),Z6232,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3519,(R Z6853 u116 116),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3764,Z7157,(R u65 Z126 65)⟩,⟨Z1087,(R Z5110 u90 90),Z7677,Z1087⟩,⟨(R u38 Z2044 38),(R Z5571 u90 90),(R u38 Z2044 38),(R u38 Z2044 38)⟩,⟨(R u49 Z2930 49),Z6426,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨Z466,Z4180,Z7251,Z466⟩,⟨Z1299,(R (R Z5225 u90 90) u100 100),(R Z7784 u116 116),Z1299⟩,⟨Z2241,(R Z5834 u103 103),Z2241,Z2241⟩,⟨(R u108 Z3116 108),Z6588,(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨(R u70 Z705 70),Z4322,Z7436,(R u70 Z705 70)⟩,⟨Z1491,(R Z5337 u90 90),Z1491,Z1491⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6122,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 (R u32 Z3268 32) 63),Z6768,(R u63 (R u32 Z3268 32) 63),(R u63 (R u32 Z3268 32) 63)⟩⟩,⟨⟨Z961,(R Z4580 u100 100),(R Z7548 u88 88),Z961⟩,⟨(R Z1763 u102 102),Z5440,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u113 Z2636 113),Z6268,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3564,Z7044,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u72 Z179 72),Z3828,(R Z7186 u118 118),(R u72 Z179 72)⟩,⟨(R Z1154 u31 31),(R Z5150 u100 100),Z7708,(R Z1154 u31 31)⟩,⟨Z2122,Z5591,Z2122,Z2122⟩,⟨Z2972,Z6464,Z2972,Z2972⟩⟩,⟨⟨(R u15 Z531 15),(R Z4216 u100 100),Z7279,(R u15 Z531 15)⟩,⟨Z1345,Z5251,(R Z7816 u116 116),Z1345⟩,⟨Z2319,Z5867,Z2319,Z2319⟩,⟨Z3184,Z6632,Z3184,Z3184⟩⟩,⟨⟨(R u79 Z749 79),Z4362,(R Z7472 u118 118),(R u79 Z749 79)⟩,⟨(R u32 Z1511 32),Z5360,(R u32 Z1511 32),(R u32 Z1511 32)⟩,⟨(R u49 Z2509 49),(R Z6162 u118 118),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3320,(R (R Z6803 u88 88) u116 116),Z3320,Z3320⟩⟩,⟨⟨Z980,Z4676,(R Z7575 u116 116),Z980⟩,⟨Z1824,Z5491,Z1824,Z1824⟩,⟨Z2700,Z6312,Z2700,Z2700⟩,⟨Z3615,(R Z7085 u88 88),Z3615,Z3615⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39035 ok39035)
