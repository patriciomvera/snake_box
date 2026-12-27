import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H4_R1_H1_R1_H3_R1_H2_R1_H3_R1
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
private def s39058 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3522841) (lf 1004423673115541524) (lf 57349)) (node (lf 121506572230805) (lf 5637767203) (lf 882782498147827724) (lf 121506572230805)) (node (lf 8389107765) (lf 9150666008041444212760) (lf 8389107765) (lf 8389107765)) (node (lf 106994141370981130044981282) (lf 1117005965339246638) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 92918464454791) (lf 3490127) (lf 1004413779524010034) (lf 92918464454791)) (node (lf 12081004676) (lf 9150287701274697891856) (lf 1044916484390387732) (lf 12081004676)) (node (lf 129207314800843) (lf 1008892084881096732) (lf 129207314800843) (lf 129207314800843)) (node (lf 16913350828) (lf 963872580610654266) (lf 16913350828) (lf 16913350828))) (node (node (lf 13892706443) (lf 3383707) (lf 1098986069003329604) (lf 13892706443)) (node (lf 7583686697) (lf 79170474967056) (lf 9002839868166017318962) (lf 7583686697)) (node (lf 120410953375891) (lf 927833887852838952) (lf 120410953375891) (lf 120410953375891)) (node (lf 16712130743) (lf 1117012562409111636) (lf 16712130743) (lf 16712130743))) (node (node (lf 5838675991) (lf 927848736896958504) (lf 765686707470549000) (lf 5838675991)) (node (lf 101717107957911) (lf 8264916047727113371672) (lf 8117513256112264724548) (lf 101717107957911)) (node (lf 9224371956933029609626) (lf 94563637755948) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 14093889000144529899614) (lf 1098953083654496264) (lf 14093889000144529899614) (lf 14093889000144529899614)))) (node (node (node (lf 1597575) (lf 3244331) (lf 1004410480183771174) (lf 1597575)) (node (lf 221207) (lf 119859854393428) (lf 8560280119092047478796) (lf 221207)) (node (lf 1630403) (lf 6862963500321660567580) (lf 1630403) (lf 1630403)) (node (lf 6912794663) (lf 1117024657037197358) (lf 6912794663) (lf 6912794663))) (node (node (lf 2885804043) (lf 3359067) (lf 891817741928415288) (lf 2885804043)) (node (lf 7046766631) (lf 6641602564839673528336) (lf 828753594928267302) (lf 7046766631)) (node (lf 51132727140365) (lf 6641602578033813061672) (lf 51132727140365) (lf 51132727140365)) (node (lf 16175194345) (lf 981897974504865868) (lf 16175194345) (lf 16175194345))) (node (node (lf 87970662170764) (lf 107212048007184) (lf 945866978798223434) (lf 87970662170764)) (node (lf 92487031301390908245950482) (lf 1008885487811330064) (lf 1098979471933276216) (lf 92487031301390908245950482)) (node (lf 64327672045589) (lf 9150593959243499175976) (lf 64327672045589) (lf 64327672045589)) (node (lf 16712130793) (lf 9150593986731289870426) (lf 16712130793) (lf 16712130793))) (node (node (lf 31337759301653) (lf 963877534184423468) (lf 990866690986704904) (lf 31337759301653)) (node (lf 66524279136281) (lf 810731501447970840) (lf 9002956974950468698186) (lf 66524279136281)) (node (lf 68725987057741) (lf 1116987273641623596) (lf 68725987057741) (lf 68725987057741)) (node (lf 9445859000902036996286) (lf 76972189777932) (lf 9445859000902036996286) (lf 9445859000902036996286)))) (node (node (node (lf 10000375941) (lf 3359035) (lf 105014769451050) (lf 10000375941)) (node (lf 1826967) (lf 1135030264486920288) (lf 9002776801278559600660) (lf 1826967)) (node (lf 12027736546106338197510) (lf 1008892084880785436) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 13282196226605860044900) (lf 981883680853688372) (lf 13282196226605860044900) (lf 13282196226605860044900))) (node (node (lf 24740957921293) (lf 3195235) (lf 107758515421244) (lf 24740957921293)) (node (lf 15637749897) (lf 79170474721296) (lf 891803991053746214) (lf 15637749897)) (node (lf 131405532717199) (lf 92364614254632) (lf 131405532717199) (lf 131405532717199)) (node (lf 16846315699) (lf 1008926169741606988) (lf 16846315699) (lf 16846315699))) (node (node (lf 12013756563) (lf 878304192119652376) (lf 990907373118521426) (lf 12013756563)) (node (lf 1482805) (lf 9150666003643397701648) (lf 9002956965054864048184) (lf 1482805)) (node (lf 1843415) (lf 1135001672419229740) (lf 1843415) (lf 1843415)) (node (lf 16980599019) (lf 860264503768612872) (lf 16980599019) (lf 16980599019))) (node (node (lf 10805780617) (lf 131954482479150) (lf 9002677717688710758412) (lf 10805780617)) (node (lf 101716973658265) (lf 83568521478168) (lf 101716973658265) (lf 101716973658265)) (node (lf 1135030266232520860) (lf 98961684070446) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 17249018081) (lf 1004423672578670604) (lf 17249018081) (lf 17249018081)))) (node (node (node (lf 10134560903) (lf 3293509) (lf 1044940128319766570) (lf 10134560903)) (node (lf 10805813393) (lf 8855121781696298680336) (lf 990873288056471572) (lf 10805813393)) (node (lf 1613961) (lf 8264979100320919928860) (lf 1613961) (lf 1613961)) (node (lf 8255266891) (lf 9298167918430513791028) (lf 8255266891) (lf 8255266891))) (node (node (lf 95118293049477) (lf 3375481) (lf 134155384815676) (lf 95118293049477)) (node (lf 3020251149) (lf 9297969740255699828752) (lf 990885382684377130) (lf 3020251149)) (node (lf 62128917192721) (lf 9297978760649094119464) (lf 62128917192721) (lf 62128917192721)) (node (lf 139104933028083) (lf 8265105228598277226574) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 83418980840616371656237060) (lf 878304192388087836) (lf 5460866824533992112136) (lf 83418980840616371656237060)) (node (lf 101716973740181) (lf 756688305382555672) (lf 134148203872316) (lf 101716973740181)) (node (lf 67626072694859) (lf 7896026213243641315372) (lf 67626072694859) (lf 67626072694859)) (node (lf 14020102025499227422780) (lf 1004410478170505224) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 1286173) (lf 963877534855512118) (lf 828739301277106188) (lf 1286173)) (node (lf 855786745484361882) (lf 1008889885857841176) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 12986944728738600452128) (lf 1008908577555300398) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3293449) (lf 105013293056020) (lf 3293449) (lf 3293449))))) (node (node (node (node (lf 548869) (lf 3522845) (lf 1098983322371915796) (lf 548869)) (node (lf 121506840682637) (lf 123158389325900) (lf 9002893890470824935436) (lf 121506840682637)) (node (lf 68723570810909) (lf 6715371533333206204444) (lf 68723570810909) (lf 68723570810909)) (node (lf 1990891) (lf 131948912214062) (lf 1990891) (lf 1990891))) (node (node (lf 92918464454789) (lf 3342673) (lf 990889780932476978) (lf 92918464454789)) (node (lf 88859811120682653817520134) (lf 6641584550441164013584) (lf 9002956945263654748180) (lf 88859811120682653817520134)) (node (lf 981897982089117834) (lf 8265105201110486532124) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 7584210991) (lf 8043708259921224646714) (lf 7584210991) (lf 7584210991))) (node (node (lf 9346855575561) (lf 3539327) (lf 122608834707526) (lf 9346855575561)) (node (lf 368681) (lf 1080943082922934288) (lf 882803388868755506) (lf 368681)) (node (lf 981902380672499858) (lf 8855364989270316662824) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 16577781943) (lf 1117024657037197396) (lf 16577781943) (lf 16577781943))) (node (node (lf 10268893331) (lf 981891932425502760) (lf 8117333079141820743688) (lf 10268893331)) (node (lf 9076653869361651925142) (lf 810731499300438040) (lf 9003002007648207601732) (lf 9076653869361651925142)) (node (lf 53332555817037) (lf 1080958476085723180) (lf 53332555817037) (lf 53332555817037)) (node (lf 2105567) (lf 1004384090159480844) (lf 2105567) (lf 2105567)))) (node (node (node (lf 873778601320824964) (lf 3244337) (lf 122606687223846) (lf 873778601320824964)) (node (lf 10551960966120767406094) (lf 138551552344148) (lf 7231871355800711905300) (lf 10551960966120767406094)) (node (lf 46734412128261) (lf 7895981168451274506268) (lf 46734412128261) (lf 46734412128261)) (node (lf 15638257831) (lf 7896026217641687826484) (lf 15638257831) (lf 15638257831))) (node (node (lf 9597722763) (lf 3490139) (lf 105015709139000) (lf 9597722763)) (node (lf 3825541129) (lf 7600833256674315042832) (lf 8560118003799113007142) (lf 3825541129)) (node (lf 12249052440094493409292) (lf 7600833269868454576168) (lf 12249052440094493409292) (lf 12249052440094493409292)) (node (lf 7852679251) (lf 1135020364117164108) (lf 7852679251) (lf 7852679251))) (node (node (lf 1543675923) (lf 981891930814890000) (lf 1004423676739420234) (lf 1543675923)) (node (lf 133602945179827) (lf 8043744265628499492880) (lf 8117450199120411656248) (lf 133602945179827)) (node (lf 1761367) (lf 9298275998224501112872) (lf 1761367) (lf 1761367)) (node (lf 136905641238713) (lf 9298240000213807661152) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 84626873552489231146975240) (lf 1080958476085649452) (lf 9002893888271801679880) (lf 84626873552489231146975240)) (node (lf 31339638497305) (lf 8855247886883911794712) (lf 1044956066809086032) (lf 31339638497305)) (node (lf 51132995575837) (lf 8265123224305089069100) (lf 51132995575837) (lf 51132995575837)) (node (lf 8658067553) (lf 1004410478438940684) (lf 8658067553) (lf 8658067553)))) (node (node (node (lf 13221666949) (lf 3178813) (lf 1004410480452206634) (lf 13221666949)) (node (lf 1318945) (lf 5756068777307456864272) (lf 8117369114535909539860) (lf 1318945)) (node (lf 13893165191) (lf 6862999529118679597084) (lf 13893165191) (lf 13893165191)) (node (lf 13282196226605860044840) (lf 927840484922605620) (lf 13282196226605860044840) (lf 13282196226605860044840))) (node (node (lf 80999653353768227677749252) (lf 3178857) (lf 111057050353724) (lf 80999653353768227677749252)) (node (lf 90067113590792198824411146) (lf 1080943082922688528) (lf 1044926379995037734) (lf 90067113590792198824411146)) (node (lf 1071978770998050958) (lf 1134999473395974184) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 66528306159701) (lf 1117015860944044108) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 1220629) (lf 963877532842246168) (lf 1098993770618060882) (lf 1220629)) (node (lf 33538661834773) (lf 702645107840745496) (lf 107757508788284) (lf 33538661834773)) (node (lf 1761433) (lf 7600869300864496861228) (lf 1761433) (lf 1761433)) (node (lf 16846315707) (lf 1004384089891045384) (lf 16846315707) (lf 16846315707))) (node (node (lf 3959660571) (lf 878304193998700596) (lf 7231871351402665394188) (lf 3959660571)) (node (lf 833265998702641304) (lf 1080947480969445400) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 794719) (lf 1080962874132037678) (lf 794719) (lf 794719)) (node (lf 3187075) (lf 1098983321835044876) (lf 3187075) (lf 3187075)))) (node (node (node (lf 13355835527) (lf 3227975) (lf 1099000916034355242) (lf 13355835527)) (node (lf 15100813457) (lf 6346382602065745772560) (lf 882786896194338836) (lf 15100813457)) (node (lf 1663051) (lf 927827290380402716) (lf 1663051) (lf 1663051)) (node (lf 1925323) (lf 1116992771199696950) (lf 1925323) (lf 1925323))) (node (node (lf 774704907479523466) (lf 3506553) (lf 909834889686761540) (lf 774704907479523466)) (node (lf 1417387) (lf 8264961079325340647440) (lf 8117450191423830261802) (lf 1417387)) (node (lf 1728595) (lf 8043618178033072422952) (lf 1728595) (lf 1728595)) (node (lf 138555110105330) (lf 8265123242996786741326) (lf 138555110105330) (lf 138555110105330))) (node (node (lf 86321931657349) (lf 963877533110681628) (lf 8117197971152999383048) (lf 86321931657349)) (node (lf 134702322573461) (lf 8855193843688383250456) (lf 1098999263142838332) (lf 134702322573461)) (node (lf 104576584825608357357895706) (lf 9150404810258172526636) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 16980599005) (lf 909801897895477256) (lf 16980599005) (lf 16980599005))) (node (node (lf 51129505521677) (lf 1116999922186387510) (lf 7748461250260765179916) (lf 51129505521677)) (node (lf 9224227823600260169882) (lf 8043744270026546003992) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 17248821469) (lf 113254932774958) (lf 17248821469) (lf 17248821469)) (node (lf 3244301) (lf 1004410478975811604) (lf 3244301) (lf 3244301))))) (node (node (node (node (lf 286739) (lf 3490079) (lf 860285396503117862) (lf 286739)) (node (lf 990879889489084564) (lf 113262784577614) (lf 8117477196528920117260) (lf 990879889489084564)) (node (lf 499769) (lf 756690504942682140) (lf 499769) (lf 499769)) (node (lf 7852597349) (lf 1080981565829988398) (lf 7852597349) (lf 7852597349))) (node (node (lf 92919001391241) (lf 3293523) (lf 1098983324385181746) (lf 92919001391241)) (node (lf 100066833784966) (lf 7600815242275805528080) (lf 6567806593440074252326) (lf 100066833784966)) (node (lf 44535388921925) (lf 8265123215508996046876) (lf 44535388921925) (lf 44535388921925)) (node (lf 16175194343) (lf 1135009369000935482) (lf 16175194343) (lf 16175194343))) (node (node (lf 5435957261) (lf 878287698908119056) (lf 1004423676470984774) (lf 5435957261)) (node (lf 335889) (lf 7896134284241535614992) (lf 1098976173398556722) (lf 335889)) (node (lf 51132995625029) (lf 1116985074618368040) (lf 51132995625029) (lf 51132995625029)) (node (lf 66528440393833) (lf 9150566962934502342742) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 12282159251) (lf 1135014319756378152) (lf 7231952413996934955016) (lf 12282159251)) (node (lf 3825655861) (lf 927825091356901400) (lf 8117513257211776352326) (lf 3825655861)) (node (lf 68725718605909) (lf 8265069181109560524844) (lf 68725718605909) (lf 68725718605909)) (node (lf 2056415) (lf 765688908842614796) (lf 2056415) (lf 2056415)))) (node (node (node (lf 4630585349) (lf 3309875) (lf 1044940128051331110) (lf 4630585349)) (node (lf 1564833) (lf 1117010368419266646) (lf 6567806583544469602324) (lf 1564833)) (node (lf 11953940565910645915652) (lf 9150359765465805717532) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 16577781927) (lf 7600896326860307644468) (lf 16577781927) (lf 16577781927))) (node (node (lf 11476787339) (lf 3375457) (lf 990896933730746424) (lf 11476787339)) (node (lf 12416524455) (lf 8855211853688846254096) (lf 945847186716327974) (lf 12416524455)) (node (lf 61028331806791) (lf 8264916056523206393896) (lf 61028331806791) (lf 61028331806791)) (node (lf 7718199347) (lf 131948912214092) (lf 7718199347) (lf 7718199347))) (node (node (lf 5570256915) (lf 1080971122617221136) (lf 1098989367538212938) (lf 5570256915)) (node (lf 102816619585683) (lf 9298122862643030704144) (lf 909828285167910968) (lf 102816619585683)) (node (lf 12618104422856248672278) (lf 94563100639276) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 9445854497302812360888) (lf 105014769737770) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 10330428900450345598984) (lf 107214597963822) (lf 9003001974662858768392) (lf 10330428900450345598984)) (node (lf 8120639513) (lf 819738700702728216) (lf 9003002015344788996178) (lf 8120639513)) (node (lf 105181121517887267174711324) (lf 9298167914032467279916) (lf 105181121517887267174711324) (lf 105181121517887267174711324)) (node (lf 1056889) (lf 909832137485139980) (lf 1056889) (lf 1056889)))) (node (node (node (lf 1543577607) (lf 3440961) (lf 909820589593149482) (lf 1543577607)) (node (lf 6509830173) (lf 6641512492847125954576) (lf 828743700665794580) (lf 6509830173)) (node (lf 8486466157489704943750) (lf 8855247889082935050268) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 15638257833) (lf 1008905279020630068) (lf 15638257833) (lf 15638257833))) (node (node (lf 81000834017453136196747268) (lf 3342697) (lf 115461539381308) (lf 81000834017453136196747268)) (node (lf 129205167038635) (lf 6862999522521609830416) (lf 828755793951522858) (lf 129205167038635)) (node (lf 62127843434573) (lf 8855247895680004816936) (lf 62127843434573) (lf 62127843434573)) (node (lf 66528306045013) (lf 1135043453861691468) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 46731190542357) (lf 1116999920173121560) (lf 1044956066809110620) (lf 46731190542357)) (node (lf 64325524332597) (lf 8043483061248158040088) (lf 1098986069003108412) (lf 64325524332597)) (node (lf 2039961) (lf 8264952087519248678956) (lf 2039961) (lf 2039961)) (node (lf 2072701) (lf 860285394489851912) (lf 2072701) (lf 2072701))) (node (node (lf 10537361547) (lf 981891933230809140) (lf 765688906493804556) (lf 10537361547)) (node (lf 1116994424494424216) (lf 7896134288639582126104) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 1843423) (lf 100060658843694) (lf 1843423) (lf 1843423)) (node (lf 3285391) (lf 1004393986301149204) (lf 3285391) (lf 3285391)))) (node (node (node (lf 7305658333200028598407) (lf 3162443) (lf 122607492366386) (lf 7305658333200028598407)) (node (lf 12148121769) (lf 6862891436130552741904) (lf 9002893894868871446548) (lf 12148121769)) (node (lf 58829979639883) (lf 1008892084881031196) (lf 58829979639883) (lf 58829979639883)) (node (lf 15772246187) (lf 1008906378532257846) (lf 15772246187) (lf 15772246187))) (node (node (lf 3154255887) (lf 3244411) (lf 945863680263340100) (lf 3154255887)) (node (lf 7449468971) (lf 837748700628860944) (lf 8560199070791429079082) (lf 7449468971)) (node (lf 50033618214931) (lf 927833887450169384) (lf 50033618214931) (lf 50033618214931)) (node (lf 138555110105268) (lf 9150666037728258162766) (lf 138555110105268) (lf 138555110105268))) (node (node (lf 6641530511650192507012) (lf 1116999920441557020) (lf 7748299118475156291592) (lf 6641530511650192507012)) (node (lf 16443154581) (lf 6641602569237720039448) (lf 909834882237677636) (lf 16443154581)) (node (lf 138003542139083) (lf 837764094328520748) (lf 138003542139083) (lf 138003542139083)) (node (lf 16980549853) (lf 1004418174752014344) (lf 16980549853) (lf 16980549853))) (node (node (lf 51131384569869) (lf 107214866645050) (lf 882782497342455820) (lf 51131384569869)) (node (lf 8389107771) (lf 9298122867041077215256) (lf 8389107771) (lf 8389107771)) (node (lf 876645) (lf 123151745384494) (lf 876645) (lf 876645)) (node (lf 3178773) (lf 909808494965243924) (lf 3178773) (lf 3178773))))) (node (node (node (node (lf 1204357) (lf 3227943) (lf 105014501015590) (lf 1204357)) (node (lf 270363) (lf 1080977173353726030) (lf 1044912086343876620) (lf 270363)) (node (lf 581699) (lf 9297915703657241051164) (lf 581699) (lf 581699)) (node (lf 7449944167) (lf 1135026961187029038) (lf 7449944167) (lf 7449944167))) (node (node (lf 6198790635083801870468) (lf 3408215) (lf 122607895019576) (lf 6198790635083801870468)) (node (lf 126456052375686) (lf 8855193839290336739344) (lf 8117333095634495160358) (lf 126456052375686)) (node (lf 42336231399437) (lf 9298167905236374257692) (lf 42336231399437) (lf 42336231399437)) (node (lf 1080995317913796814) (lf 9298167921729048674362) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 88520417976457) (lf 810727101253836816) (lf 1098987173548294214) (lf 88520417976457)) (node (lf 11216124825265393434640) (lf 9150512881256066826256) (lf 101160438956088) (lf 11216124825265393434640)) (node (lf 46734814781461) (lf 9150548923247225389096) (lf 46734814781461) (lf 46734814781461)) (node (lf 13872528070710259515448) (lf 9298167937122211463254) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 14429905047) (lf 878304193461829676) (lf 9002839845076273135624) (lf 14429905047)) (node (lf 3825655849) (lf 1116976278525034520) (lf 990902974870585418) (lf 3825655849)) (node (lf 68725718605853) (lf 963864884029325356) (lf 68725718605853) (lf 68725718605853)) (node (lf 2023615) (lf 1004400582834143244) (lf 2023615) (lf 2023615)))) (node (node (node (lf 9463472261) (lf 3359031) (lf 1099000915765919782) (lf 9463472261)) (node (lf 1564827) (lf 1117012567442522202) (lf 7453250299084138692628) (lf 1564827)) (node (lf 56630687948871) (lf 85767007617052) (lf 56630687948871) (lf 56630687948871)) (node (lf 66528037642343) (lf 9297996781644673400884) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 13624500363) (lf 3490145) (lf 1098983324787834936) (lf 13624500363)) (node (lf 128105521160359) (lf 819734300642885648) (lf 7453367402570055188518) (lf 128105521160359)) (node (lf 100949364644900102929432590) (lf 810740295393460264) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16443662515) (lf 1008923970718318668) (lf 16443662515) (lf 16443662515))) (node (node (lf 12013707411) (lf 878294296514854936) (lf 122610311200848) (lf 12013707411)) (node (lf 1089973376620331187) (lf 9298140877041540218896) (lf 990893079265935416) (lf 1089973376620331187)) (node (lf 14430134423) (lf 981879282806931500) (lf 14430134423) (lf 14430134423)) (node (lf 8255266907) (lf 111063492976714) (lf 8255266907) (lf 8255266907))) (node (node (lf 10805780629) (lf 13086916654) (lf 7231790286609372577804) (lf 10805780629)) (node (lf 136901614297269) (lf 837753099212242968) (lf 136901614297269) (lf 136901614297269)) (node (lf 139103322218653) (lf 819754091852234798) (lf 139103322218653) (lf 139103322218653)) (node (lf 17249050873) (lf 945860934504169484) (lf 17249050873) (lf 17249050873)))) (node (node (node (lf 4764852231) (lf 3178821) (lf 945860936517435434) (lf 4764852231)) (node (lf 270353) (lf 7600743184681767469072) (lf 882786895388966932) (lf 270353)) (node (lf 1908935) (lf 9297978754052024352796) (lf 1908935) (lf 1908935)) (node (lf 16712016041) (lf 8265105214304626065460) (lf 16712016041) (lf 16712016041))) (node (node (lf 95118293049483) (lf 3195253) (lf 122610311200828) (lf 95118293049483)) (node (lf 128654404575370) (lf 8043591143241168617488) (lf 8117396148228301717546) (lf 128654404575370)) (node (lf 62127843434513) (lf 819747496795750440) (lf 62127843434513) (lf 62127843434513)) (node (lf 112434676557187077582389300) (lf 1080977167783460942) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 83417800140907063963435012) (lf 878296495806578716) (lf 1099000919389798492) (lf 83417800140907063963435012)) (node (lf 93091568025198314593337364) (lf 6346436649659320827928) (lf 1098989367538040892) (lf 93091568025198314593337364)) (node (lf 67626206978131) (lf 6863008545114027376684) (lf 67626206978131) (lf 67626206978131)) (node (lf 68727329235005) (lf 105012487749640) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 14698111123) (lf 878304194132918326) (lf 9002776796880513089548) (lf 14698111123)) (node (lf 67624059232307) (lf 9150512885654113337368) (lf 67624059232307) (lf 67624059232307)) (node (lf 1843297) (lf 1135007169977434158) (lf 1843297) (lf 1843297)) (node (lf 3178761) (lf 1004400583371014164) (lf 3178761) (lf 3178761)))) (node (node (node (lf 9740061023700435124228) (lf 3391821) (lf 891817741525762098) (lf 9740061023700435124228)) (node (lf 98967590600836) (lf 7895909104260166680592) (lf 8117477200926966628372) (lf 98967590600836)) (node (lf 99739700883462732043010058) (lf 7896134290838605381660) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 16980517037) (lf 8855401025763917086774) (lf 16980517037) (lf 16980517037))) (node (node (lf 5301985295) (lf 3441021) (lf 1044942878508122180) (lf 5301985295)) (node (lf 3154485265) (lf 8855274904083629555728) (lf 1098971775352045610) (lf 3154485265)) (node (lf 102158438002440724053245970) (lf 1008898681950797864) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 7986667575) (lf 1080981565829988436) (lf 7986667575) (lf 7986667575))) (node (node (lf 810733704834072708) (lf 878300894658461736) (lf 6789149491433807593480) (lf 810733704834072708)) (node (lf 11437512781245968695334) (lf 7600833261072361553944) (lf 945863679390908484) (lf 11437512781245968695334)) (node (lf 120410684874907) (lf 8855274919476792344620) (lf 120410684874907) (lf 120410684874907)) (node (lf 1056863) (lf 1044940126038065160) (lf 1056863) (lf 1056863))) (node (node (lf 85837127663781805736280076) (lf 1080971125435793466) (lf 1044912086343712780) (lf 85837127663781805736280076)) (node (lf 68723570860077) (lf 9298140881439586730008) (lf 68723570860077) (lf 68723570860077)) (node (lf 843843) (lf 113255335444526) (lf 843843) (lf 843843)) (node (lf 3375385) (lf 945837291984273428) (lf 3375385) (lf 3375385)))))) (node (node (node (node (node (lf 90117) (lf 3375389) (lf 1044940126843371540) (lf 90117)) (node (lf 121506572230797) (lf 13086916684) (lf 7748515293456293724172) (lf 121506572230797)) (node (lf 4094009373) (lf 6346436651858344083484) (lf 4094009373) (lf 4094009373)) (node (lf 1925351) (lf 1135020364117164078) (lf 1925351) (lf 1925351))) (node (node (lf 9731907719) (lf 3178833) (lf 122607492530226) (lf 9731907719)) (node (lf 1368103) (lf 9297861653864642740240) (lf 1098959680724140052) (lf 1368103)) (node (lf 120410416439435) (lf 1080949679992766492) (lf 120410416439435) (lf 120410416439435)) (node (lf 16913399980) (lf 1080966172667117626) (lf 16913399980) (lf 16913399980))) (node (node (lf 13892706439) (lf 3408255) (lf 1099000917779185732) (lf 13892706439)) (node (lf 385041) (lf 963849490866470928) (lf 97861904072754) (lf 385041)) (node (lf 133605092909203) (lf 7896134297435675148328) (lf 133605092909203) (lf 133605092909203)) (node (lf 16577880279) (lf 1080987063388209236) (lf 16577880279) (lf 16577880279))) (node (node (lf 5838659603) (lf 92364614205475) (lf 7231889363602151653384) (lf 5838659603)) (node (lf 135801968418983) (lf 8855211858086892765208) (lf 8560235113882099269700) (lf 135801968418983)) (node (lf 9224371956382669815962) (lf 963864884029259820) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 2105595) (lf 1099000913752653832) (lf 2105595) (lf 2105595)))) (node (node (node (lf 1204363) (lf 3309867) (lf 1004411579695415334) (lf 1204363)) (node (lf 778267) (lf 123158389325908) (lf 9003001976861882023948) (lf 778267)) (node (lf 1663171) (lf 774704902915325980) (lf 1663171) (lf 1663171)) (node (lf 16040927463) (lf 1135039055815114798) (lf 16040927463) (lf 16040927463))) (node (node (lf 5033287691) (lf 3391835) (lf 1004411580903374904) (lf 5033287691)) (node (lf 31338833174537) (lf 6715389541134645952528) (lf 7231952430489609371686) (lf 31338833174537)) (node (lf 51132458639373) (lf 6715389554328785485864) (lf 51132458639373) (lf 51132458639373)) (node (lf 17248952553) (lf 1008919572671742028) (lf 17248952553) (lf 17248952553))) (node (node (lf 87970662170760) (lf 927848735286345744) (lf 1004418179181199434) (lf 87970662170760)) (node (lf 92487031319405306755432466) (lf 1080943082922999824) (lf 7453367412465659838520) (lf 92487031319405306755432466)) (node (lf 64327135043605) (lf 9298167911833444024360) (lf 64327135043605) (lf 64327135043605)) (node (lf 16712130745) (lf 9298167939321234718810) (lf 16712130745) (lf 16712130745))) (node (node (lf 18143619751945) (lf 981891932693938220) (lf 1098953083654209544) (lf 18143619751945)) (node (lf 3825639465) (lf 7896017195049270280216) (lf 9003002010946742485066) (lf 3825639465)) (node (lf 53332555702301) (lf 1135001672419541036) (lf 53332555702301) (lf 53332555702301)) (node (lf 2105473) (lf 122604942229516) (lf 2105473) (lf 2105473)))) (node (node (node (lf 1155205) (lf 3391803) (lf 122606955495466) (lf 1155205)) (node (lf 1564815) (lf 1117024662070427760) (lf 6789203541226405904404) (lf 1564815)) (node (lf 12027736550504384708614) (lf 1080949679992455196) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 108807751488355205487820840) (lf 1008905279020564532) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 42333143965709) (lf 3228003) (lf 122608700391484) (lf 42333143965709)) (node (lf 1044936279962468488) (lf 963849490866225168) (lf 909818389563260966) (lf 1044936279962468488)) (node (lf 131405532684431) (lf 1008898681950552104) (lf 131405532684431) (lf 131405532684431)) (node (lf 16309182643) (lf 1080983764853276748) (lf 16309182643) (lf 16309182643))) (node (node (lf 14161240211) (lf 107212584878104) (lf 1004423677276291154) (lf 14161240211)) (node (lf 33538930286643) (lf 9298239956233342550032) (lf 8560280143281303289912) (lf 33538930286643)) (node (lf 16711950551) (lf 6715425585324827770924) (lf 16711950551) (lf 16711950551)) (node (lf 16980599003) (lf 630578720997998600) (lf 16980599003) (lf 16980599003))) (node (node (lf 12416393353) (lf 136352529055790) (lf 6272640659568023879692) (lf 12416393353)) (node (lf 136901614280873) (lf 963853888912982040) (lf 136901614280873) (lf 136901614280873)) (node (lf 138553297944732) (lf 963869282075574318) (lf 138553297944732) (lf 138553297944732)) (node (lf 17248952545) (lf 1044940126306500620) (lf 17248952545) (lf 17248952545)))) (node (node (node (lf 11208302727) (lf 3342661) (lf 1044928579018416170) (lf 11208302727)) (node (lf 15100813469) (lf 9150269686876188377104) (lf 1044916484390223892) (lf 15100813469)) (node (lf 15637979273) (lf 8855274910680699322396) (lf 15637979273) (lf 15637979273)) (node (lf 7181262891) (lf 9298239976024551850036) (lf 7181262891) (lf 7181262891))) (node (node (lf 6346382602072256233604) (lf 3408249) (lf 891820491177246788) (lf 6346382602072256233604)) (node (lf 33538124898317) (lf 819734302119346192) (lf 1044928579018129450) (lf 33538124898317)) (node (lf 12396716473473078771788) (lf 837761894768394280) (lf 12396716473473078771788) (lf 12396716473473078771788)) (node (lf 136905641320629) (lf 8855401038958056620110) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 86321931657363) (lf 107212853313564) (lf 6272523563778688778248) (lf 86321931657363)) (node (lf 134702591025331) (lf 756688305919426584) (lf 990907372917112892) (lf 134702591025331)) (node (lf 50033349713947) (lf 8043600165833586163756) (lf 50033349713947) (lf 50033349713947)) (node (lf 14020088513050675216444) (lf 891817738707189768) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 33537051025429) (lf 981891933365026870) (lf 7231952416195958210572) (lf 33537051025429)) (node (lf 1126004372998078634) (lf 1080947480969510936) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 12987084341976450695200) (lf 1080966172666970158) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 3326217) (lf 122605479100436) (lf 3326217) (lf 3326217))))) (node (node (node (node (lf 90119) (lf 3359007) (lf 1098959680724262932) (lf 90119)) (node (lf 121506572181645) (lf 131954482479180) (lf 9002902897670079692812) (lf 121506572181645)) (node (lf 95509714816837451367415836) (lf 6862945485923151052828) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 1925315) (lf 136347495596078) (lf 1925315) (lf 1925315))) (node (node (lf 9731907717) (lf 3162451) (lf 1004423675128807474) (lf 9731907717)) (node (lf 100616656707719) (lf 6715371526736136437776) (lf 8560280123490093989908) (lf 100616656707719)) (node (lf 1053955576127045770) (lf 8855401011470265925660) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 7449960527) (lf 8265069188806141919290) (lf 7449960527) (lf 7449960527))) (node (node (lf 18143082815497) (lf 13086851107) (lf 945864779774967878) (lf 18143082815497)) (node (lf 368657) (lf 1116971880478769168) (lf 8117477217419641045042) (lf 368657)) (node (lf 1089988771729391762) (lf 963862685006069800) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 16577650871) (lf 1135043453861691476) (lf 16577650871) (lf 16577650871))) (node (node (lf 10268893319) (lf 1008913530189774888) (lf 8560054936911655288840) (lf 10268893319)) (node (lf 9076653869361651826838) (lf 819738698689396760) (lf 9003056050843736145988) (lf 9076653869361651826838)) (node (lf 68725987057755) (lf 1116987273641558060) (lf 68725987057755) (lf 68725987057755)) (node (lf 2105535) (lf 860278797688422412) (lf 2105535) (lf 2105535)))) (node (node (node (lf 1089541) (lf 3162419) (lf 1004418176765280294) (lf 1089541)) (node (lf 1319067) (lf 981902379597906006) (lf 747678907372978196) (lf 1319067)) (node (lf 11953940565911115702338) (lf 8043555121041219354652) (lf 11953940565911115702338) (lf 11953940565911115702338)) (node (lf 16040911047) (lf 8264961099116549947444) (lf 16040911047) (lf 16040911047))) (node (node (lf 10403029131) (lf 3539291) (lf 122607895183416) (lf 10403029131)) (node (lf 7046897705) (lf 774698306382430224) (lf 882796790993616934) (lf 7046897705)) (node (lf 1695823) (lf 774711500521963560) (lf 1695823) (lf 1695823)) (node (lf 7852679219) (lf 117653516222540) (lf 7852679219) (lf 7852679219))) (node (node (lf 1812111379) (lf 1008913528579162128) (lf 1044946171204460618) (lf 1812111379)) (node (lf 102816485367955) (lf 8265105194513416765456) (lf 8560172056890246201400) (lf 102816485367955)) (node (lf 65426781003847) (lf 810742494416715820) (lf 65426781003847) (lf 65426781003847)) (node (lf 16712114361) (lf 9298276029010826690656) (lf 16712114361) (lf 16712114361))) (node (node (lf 10330320810210796666888) (lf 1116999921515298860) (lf 990866690986868744) (lf 10330320810210796666888)) (node (lf 66524279119897) (lf 9150395792063801491480) (lf 1098999263142838352) (lf 66524279119897)) (node (lf 68725718556701) (lf 9150566939844758159404) (lf 68725718556701) (lf 68725718556701)) (node (lf 1056893) (lf 891817738975625228) (lf 1056893) (lf 1056893)))) (node (node (node (lf 1613957) (lf 3350935) (lf 891817740988891178) (lf 1613957)) (node (lf 2214830105) (lf 6198790635077291409424) (lf 828743699323617300) (lf 2214830105)) (node (lf 15503909063) (lf 810733699934355484) (lf 15503909063) (lf 15503909063)) (node (lf 13282196226605860028456) (lf 8265069185507607035956) (lf 13282196226605860028456) (lf 13282196226605860028456))) (node (node (lf 81000833945388945089052676) (lf 3211625) (lf 122609103093820) (lf 81000833945388945089052676)) (node (lf 90068884478223274941366282) (lf 1116971880478523408) (lf 1098969576328790054) (lf 90068884478223274941366282)) (node (lf 1071978770998018190) (lf 6715425583125804515368) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 68727597867109) (lf 1135030259721961548) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 29138736029715) (lf 981891931351760920) (lf 1098993765584724050) (lf 29138736029715)) (node (lf 64325524299827) (lf 6862891440528599253016) (lf 945863679390810172) (lf 64325524299827)) (node (lf 2040033) (lf 810742496564248620) (lf 2040033) (lf 2040033)) (node (lf 16846250203) (lf 860278797419986952) (lf 16846250203) (lf 16846250203))) (node (node (lf 6107144219) (lf 107214463926324) (lf 747674509326467084) (lf 6107144219)) (node (lf 1116994424628740264) (lf 1116976278525280280) (lf 1116994424628740264) (lf 1116994424628740264)) (node (lf 778331) (lf 1116991671687872558) (lf 778331) (lf 778331)) (node (lf 3195139) (lf 1098955282677751820) (lf 3195139) (lf 3195139)))) (node (node (node (lf 11208417415) (lf 3260743) (lf 860288695843356722) (lf 11208417415)) (node (lf 319523) (lf 702640709794234384) (lf 7748515297854340235284) (lf 319523)) (node (lf 50033081294923) (lf 85767544733724) (lf 50033081294923) (lf 50033081294923)) (node (lf 1925291) (lf 1135007169977614390) (lf 1925291) (lf 1925291))) (node (node (lf 774704907278172292) (lf 3539321) (lf 909834883244310596) (lf 774704907278172292)) (node (lf 11611234445) (lf 8855256889685120040976) (lf 8560172049193664806954) (lf 11611234445)) (node (lf 50033618231379) (lf 8855274917277769089064) (lf 50033618231379) (lf 50033618231379)) (node (lf 1135043461982863540) (lf 8855446074954330406990) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 99516339658901) (lf 981891931620196380) (lf 9002641686692668473352) (lf 99516339658901)) (node (lf 12416622741) (lf 9150341748868272947224) (lf 1099005860212703292) (lf 12416622741)) (node (lf 104576584825607806998102042) (lf 9297978762848117375020) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 17249050869) (lf 1004413776705437704) (lf 17249050869) (lf 17249050869))) (node (node (lf 33537050976269) (lf 1135014320695902262) (lf 8117396131735627300876) (lf 33537050976269)) (node (lf 4094124085) (lf 8265105198911463276568) (lf 4094124085) (lf 4094124085)) (node (lf 15101304993) (lf 5637767214) (lf 15101304993) (lf 15101304993)) (node (lf 3260685) (lf 891817739512496148) (lf 3260685) (lf 3260685))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3522847) (lf 1004400584578973734) (lf 77978150488493595035746308)) (node (lf 990879889489084556) (lf 963883583041880142) (lf 9002920912068589207564) (lf 990879889489084556)) (node (lf 1441222253529727008) (lf 8264898035527627112476) (lf 1441222253529727008) (lf 1441222253529727008)) (node (lf 7047258181) (lf 1008926169741606958) (lf 7047258181) (lf 7047258181))) (node (node (lf 10268844169) (lf 3342675) (lf 1098976173398679602) (lf 10268844169)) (node (lf 126456052383911) (lf 756683907872915472) (lf 765703200144965670) (lf 126456052383911)) (node (lf 51132727140427) (lf 9298140883638609985564) (lf 51132727140427) (lf 51132727140427)) (node (lf 16175194319) (lf 8043744288718243676218) (lf 16175194319) (lf 16175194319))) (node (node (lf 5435957257) (lf 878294295977984016) (lf 1044943978019749958) (lf 5435957257)) (node (lf 925737) (lf 8043708236831480463376) (lf 882806686598266936) (lf 925737)) (node (lf 64327672045651) (lf 1134999473396285480) (lf 64327672045651) (lf 64327672045651)) (node (lf 70926621122665) (lf 9298140915524447191126) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 14429642899) (lf 107213926809644) (lf 828737103596027912) (lf 14429642899)) (node (lf 31339772813353) (lf 981868287690653720) (lf 9002956972751445442630) (lf 31339772813353)) (node (lf 51133398294557) (lf 8855364991469339918380) (lf 51133398294557) (lf 51133398294557)) (node (lf 2056383) (lf 1004396184787566604) (lf 2056383) (lf 2056383)))) (node (node (node (lf 1409392645) (lf 3326259) (lf 1044957720237375526) (lf 1409392645)) (node (lf 1826977) (lf 1135024766928781398) (lf 6789167512429386874900) (lf 1826977)) (node (lf 97926681115943859833552900) (lf 9297933718055750565916) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 15503777959) (lf 837768492375031860) (lf 15503777959) (lf 15503777959))) (node (node (lf 13624270987) (lf 3408225) (lf 1004423675531460664) (lf 13624270987)) (node (lf 11342766217) (lf 9150359758868735950864) (lf 990883183661121574) (lf 11342766217)) (node (lf 44535523106831) (lf 8855211866882985787432) (lf 44535523106831) (lf 44535523106831)) (node (lf 16577896691) (lf 136347495596108) (lf 16577896691) (lf 16577896691))) (node (node (lf 5570453523) (lf 1116999919636250640) (lf 1099000918181838922) (lf 5570453523)) (node (lf 133603213631667) (lf 8265123208911926280208) (lf 8117477220718175928376) (lf 133603213631667)) (node (lf 12618104422856248573974) (lf 927836086473179180) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 2056315) (lf 105015306608690) (lf 2056315) (lf 2056315))) (node (node (lf 10330428900450345582600) (lf 107214866432046) (lf 6272559594774731063308) (lf 10330428900450345582600)) (node (lf 66524279021593) (lf 8264961083723387158552) (lf 9003056058540317540434) (lf 66524279021593)) (node (lf 139103322218715) (lf 9150666019036560490540) (lf 139103322218715) (lf 139103322218715)) (node (lf 8657969249) (lf 909804096918732812) (lf 8657969249) (lf 8657969249)))) (node (node (node (lf 2617319431) (lf 3506497) (lf 1004413778987139114) (lf 2617319431)) (node (lf 2214797329) (lf 6715299469142098378768) (lf 7748461254658811691028) (lf 2214797329)) (node (lf 1630405) (lf 9297969746852769595420) (lf 1630405) (lf 1630405)) (node (lf 16712081641) (lf 1080962874132299828) (lf 16712081641) (lf 16712081641))) (node (node (lf 81000834017453136398098436) (lf 3285391) (lf 122609640030268) (lf 81000834017453136398098436)) (node (lf 129205167022219) (lf 810727102864588816) (lf 7231952432688632627242) (lf 129205167022219)) (node (lf 44535523155985) (lf 9150395800859894513704) (lf 44535523155985) (lf 44535523155985)) (node (lf 66528305913909) (lf 963883575726997582) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 46730922074117) (lf 1135014318682636312) (lf 1044957723861254236) (lf 46730922074117)) (node (lf 64325255864341) (lf 8264843990133075312664) (lf 990900775847247932) (lf 64325255864341)) (node (lf 136354475983000) (lf 8855247897879028072492) (lf 136354475983000) (lf 136354475983000)) (node (lf 68727732084829) (lf 1004400582565707784) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 12550643867) (lf 1008913530995081268) (lf 7231889365801174908940) (lf 12550643867)) (node (lf 1531963) (lf 8043708241229526974488) (lf 1531963) (lf 1531963)) (node (lf 1827035) (lf 1008906378532012078) (lf 1827035) (lf 1827035)) (node (lf 3293443) (lf 860280997248581652) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1122313) (lf 3195211) (lf 882810542271004722) (lf 1122313)) (node (lf 11611218053) (lf 702640711807500304) (lf 7748524305053594992660) (lf 11611218053)) (node (lf 50033081278475) (lf 1080949679992700956) (lf 50033081278475) (lf 50033081278475)) (node (lf 16980517099) (lf 1116992771199762486) (lf 16980517099) (lf 16980517099))) (node (node (lf 5301739535) (lf 3375485) (lf 1004418178778546244) (lf 5301739535)) (node (lf 3154436111) (lf 7600896307069098344464) (lf 945849385739747370) (lf 3154436111)) (node (lf 63227757748243) (lf 92364614500392) (lf 63227757748243) (lf 63227757748243)) (node (lf 2023543) (lf 9298239990318203011150) (lf 2023543) (lf 2023543))) (node (node (lf 702645114753925252) (lf 1135014318951071772) (lf 8117233999950018412552) (lf 702645114753925252)) (node (lf 1098979476296319124) (lf 6715389545532692463640) (lf 7748542345840383574084) (lf 1098979476296319124)) (node (lf 121510733373595) (lf 7896044227642150830124) (lf 121510733373595) (lf 121510733373595)) (node (lf 1153060609606975708) (lf 990896930509520904) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 85835946946058649289785356) (lf 963877535123947578) (lf 76971183144972) (lf 85835946946058649289785356)) (node (lf 33539064504349) (lf 8265123213309972791320) (lf 33539064504349) (lf 33539064504349)) (node (lf 827459) (lf 131948912148526) (lf 827459) (lf 827459)) (node (lf 3277077) (lf 1004413777510744084) (lf 3277077) (lf 3277077))))) (node (node (node (node (lf 1597573) (lf 3309863) (lf 122606687060006) (lf 1597573)) (node (lf 270359) (lf 1117005970372755534) (lf 1098955282677628940) (lf 270359)) (node (lf 614467) (lf 774704900902060060) (lf 614467) (lf 614467)) (node (lf 7986815079) (lf 1080987063388209198) (lf 7986815079) (lf 7986815079))) (node (node (lf 1138699) (lf 3424599) (lf 882810542673657912) (lf 1138699)) (node (lf 1384489) (lf 9150341744470226436112) (lf 8560054953404329705510) (lf 1384489)) (node (lf 51132458688525) (lf 9298239962830412316700) (lf 51132458688525) (lf 51132458688525)) (node (lf 1974385) (lf 9298276008120105762874) (lf 1974385) (lf 1974385))) (node (node (lf 720655664502898824) (lf 878300893047848976) (lf 1098987168514957382) (lf 720655664502898824)) (node (lf 1466419) (lf 9298086833846011674640) (lf 945857082320977976) (lf 1466419)) (node (lf 64327135158293) (lf 9298122875837170237480) (lf 64327135158293) (lf 64327135158293)) (node (lf 13872528070710259417144) (lf 9150666042126304673878) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 7896026202252887867526) (lf 107213927055404) (lf 882780298319200264) (lf 7896026202252887867526)) (node (lf 3825655833) (lf 1134990677302951960) (lf 1044946171204337738) (lf 3825655833)) (node (lf 53332555767885) (lf 981879282807242796) (lf 53332555767885) (lf 53332555767885)) (node (lf 1958111) (lf 860288693293219852) (lf 1958111) (lf 1958111)))) (node (node (node (lf 10000343173) (lf 3424567) (lf 860285396771553322) (lf 10000343173)) (node (lf 1826971) (lf 1135026965952036954) (lf 765693305882492948) (lf 1826971)) (node (lf 47834057990151) (lf 927827290380156956) (lf 47834057990151) (lf 47834057990151)) (node (lf 62129454243881) (lf 927840484519936052) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 7453250302387237781643) (lf 3514795) (lf 1098979471933562936) (lf 7453250302387237781643)) (node (lf 128104447402121) (lf 837748699420803088) (lf 882796791798988838) (lf 128104447402121)) (node (lf 100949364644899552838074382) (lf 819747494782418984) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 16577880275) (lf 1080981565829988428) (lf 16577880275) (lf 16577880275))) (node (node (lf 14161191059) (lf 878296495538143256) (lf 127558314950736) (lf 14161191059)) (node (lf 1089971177462849682) (lf 8855446040869469945872) (lf 1044936275599687736) (lf 1089971177462849682)) (node (lf 16577650887) (lf 1008900880973807660) (lf 16577650887) (lf 16577650887)) (node (lf 8255135803) (lf 115461539487826) (lf 8255135803) (lf 8255135803))) (node (node (lf 101715094446217) (lf 117660831105070) (lf 7453151215494289850380) (lf 101715094446217)) (node (lf 101717107875993) (lf 8043618169236979400728) (lf 101717107875993) (lf 101717107875993)) (node (lf 138553499295962) (lf 837768490630152238) (lf 138553499295962) (lf 138553499295962)) (node (lf 17249050865) (lf 945832893937762316) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 4764917767) (lf 3195205) (lf 990896932791222314) (lf 4764917767)) (node (lf 6509830161) (lf 684626313834856464) (lf 909808493555843092) (lf 6509830161)) (node (lf 1630345) (lf 837755297698627612) (lf 1630345) (lf 1630345)) (node (lf 1117024664621465768) (lf 8265123228703135580212) (lf 1117024664621465768) (lf 1117024664621465768))) (node (node (lf 86321394720901) (lf 3277173) (lf 127556167467068) (lf 86321394720901)) (node (lf 128655344099466) (lf 8264952072126085890064) (lf 882798990016872490) (lf 128655344099466)) (node (lf 62128917192781) (lf 8264961092519480180776) (lf 62128917192781) (lf 62128917192781)) (node (lf 112434528969722038816768052) (lf 1117005965339295822) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 83418980732527781374738436) (lf 107212853067804) (lf 1099005865245966440) (lf 83418980732527781374738436)) (node (lf 11363716797751741530132) (lf 756688303369289752) (lf 115454224498748) (lf 11363716797751741530132)) (node (lf 51133398278171) (lf 819749695282135084) (lf 51133398278171) (lf 51133398278171)) (node (lf 14020102025499227619420) (lf 122604673794056) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 12550627467) (lf 107214598144054) (lf 6789203536828359393292) (lf 12550627467)) (node (lf 67624059232283) (lf 9298086838244058185752) (lf 67624059232283) (lf 67624059232283)) (node (lf 70925010313297) (lf 102259682132014) (lf 70925010313297) (lf 70925010313297)) (node (lf 3211529) (lf 860288693830090772) (lf 3211529) (lf 3211529)))) (node (node (node (lf 9740061028098481635332) (lf 3359055) (lf 1004411580500721714) (lf 9740061028098481635332)) (node (lf 12081004712) (lf 8043483056850111528976) (lf 9002920916466635718676) (lf 12081004712)) (node (lf 99740291179273090748661770) (lf 8265069172313467502620) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16913400042) (lf 8265123229802647207990) (lf 16913400042) (lf 16913400042))) (node (node (lf 9731956875) (lf 3506557) (lf 1044942872669577284) (lf 9731956875)) (node (lf 7583686701) (lf 9150422809263519252496) (lf 9003056036550084984874) (lf 7583686701)) (node (lf 102158438020455122562727954) (lf 1080956277062467624) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16712130803) (lf 1117010363385823316) (lf 16712130803) (lf 16712130803))) (node (node (lf 810733705035423876) (lf 878301994170105896) (lf 747672308961034248) (lf 810733705035423876)) (node (lf 11437512781245968695318) (lf 774702704428941336) (lf 990899676335702084) (lf 11437512781245968695318)) (node (lf 9224371956933029675210) (lf 9150422824656682041388) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 1007735) (lf 1044909887320743944) (lf 1007735) (lf 1007735))) (node (node (lf 85837127663780156267462668) (lf 1116999922454822970) (lf 1098955282677465100) (lf 85837127663780156267462668)) (node (lf 68723570860061) (lf 8855446045267516456984) (lf 68723570860061) (lf 68723570860061)) (node (lf 843811) (lf 963883575726948398) (lf 843811) (lf 843811)) (node (lf 3408153) (lf 1004418175557320724) (lf 3408153) (lf 3408153)))))) (node (node (node (node (node (lf 155653) (lf 3391773) (lf 1044916484390510612) (lf 155653)) (node (lf 88521223348365) (lf 117660831105100) (lf 8117450174931155845132) (lf 88521223348365)) (node (lf 8389107757) (lf 756690502392545308) (lf 8389107757) (lf 8389107757)) (node (lf 1990887) (lf 119852807913518) (lf 1990887) (lf 1990887))) (node (node (lf 10268778631) (lf 3211601) (lf 945860937054306354) (lf 10268778631)) (node (lf 30239724216359) (lf 6346436645261274316816) (lf 8117513229723985657876) (lf 30239724216359)) (node (lf 129206509461643) (lf 1134992876326518812) (lf 129206509461643) (lf 129206509461643)) (node (lf 1957999) (lf 1116994970222952506) (lf 1957999) (lf 1957999))) (node (node (lf 927820697673220230) (lf 3441023) (lf 909835982755938374) (lf 927820697673220230)) (node (lf 925743) (lf 981863889644388368) (lf 990889780730888242) (lf 925743)) (node (lf 133605361344659) (lf 8043708250025619996712) (lf 133605361344659) (lf 133605361344659)) (node (lf 16577880247) (lf 1117015860944044116) (lf 16577880247) (lf 16577880247))) (node (node (lf 5838659591) (lf 107213658685480) (lf 7453250292487068925960) (lf 5838659591)) (node (lf 7010591510958326464662) (lf 9150359763266782461976) (lf 9002956971651933814852) (lf 7010591510958326464662)) (node (lf 1810525) (lf 981879282807177260) (lf 1810525) (lf 1810525)) (node (lf 2105591) (lf 860268902083624972) (lf 2105591) (lf 2105591)))) (node (node (node (lf 1597579) (lf 3326251) (lf 1004413778718703654) (lf 1597579)) (node (lf 188431) (lf 131954482479188) (lf 6272640663966070390804) (lf 188431)) (node (lf 1728707) (lf 7600833263271384809500) (lf 1728707) (lf 1728707)) (node (lf 16577798375) (lf 1135043453861691438) (lf 16577798375) (lf 16577798375))) (node (node (lf 5033385995) (lf 3440987) (lf 909832140437930040) (lf 5033385995)) (node (lf 57728185999399) (lf 6862963493724590800912) (lf 828753596270444582) (lf 57728185999399)) (node (lf 12249052440094493458500) (lf 6862963506918730334248) (lf 12249052440094493458500) (lf 12249052440094493458500)) (node (lf 140753663541480) (lf 1080977167783411788) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 87970662154376) (lf 107212048072720) (lf 990902981514461258) (lf 87970662154376)) (node (lf 102816619602099) (lf 1116971880478834704) (lf 882806687403638840) (lf 102816619602099)) (node (lf 12544200348022960848916) (lf 9150666016837537234984) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 17249018101) (lf 9298276025712291807322) (lf 17249018101) (lf 17249018101))) (node (node (lf 31338296188949) (lf 1008913530458210348) (lf 7748515291257270468616) (lf 31338296188949)) (node (lf 3825639449) (lf 8043591147639215128600) (lf 990907372917112912) (lf 3825639449)) (node (lf 68725987057693) (lf 8265105209906579554348) (lf 68725987057693) (lf 68725987057693)) (node (lf 8658067577) (lf 882810539720867852) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 13221601413) (lf 3506491) (lf 882810541734133802) (lf 13221601413)) (node (lf 1826959) (lf 1135039060579942512) (lf 801722101559345172) (lf 1826959)) (node (lf 14430101703) (lf 1116978477548290076) (lf 14430101703) (lf 14430101703)) (node (lf 13282160193960349040680) (lf 1080962874132234292) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 42334217707533) (lf 3309923) (lf 108864469516348) (lf 42334217707533)) (node (lf 1400875) (lf 981863889644142608) (lf 945847186716491814) (lf 1400875)) (node (lf 1071978770998051014) (lf 1080956277062221864) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 9224480056519836713138) (lf 1135026961187029068) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 14161436819) (lf 927848735823216664) (lf 1044950569250971730) (lf 14161436819)) (node (lf 31339638579221) (lf 9298275985030361579536) (lf 9003002001051137835064) (lf 31339638579221)) (node (lf 15101255833) (lf 6862999537914772619308) (lf 15101255833) (lf 15101255833)) (node (lf 16980598971) (lf 1004379691844468744) (lf 16980598971) (lf 16980598971))) (node (node (lf 6789122479188201341064) (lf 138551552344110) (lf 6789149493632830849036) (lf 6789122479188201341064)) (node (lf 136901614280857) (lf 981868287690899480) (lf 136901614280857) (lf 136901614280857)) (node (lf 138553499295900) (lf 981883680853491758) (lf 138553499295900) (lf 138553499295900)) (node (lf 1157563659344281824) (lf 1044912086343999500) (lf 1157563659344281824) (lf 1157563659344281824)))) (node (node (node (lf 13355786375) (lf 3162439) (lf 1098983323848310826) (lf 13355786375)) (node (lf 10805780625) (lf 9297843639466133225488) (lf 1098959680723976212) (lf 10805780625)) (node (lf 1908873) (lf 9150422815860589019164) (lf 1908873) (lf 1908873)) (node (lf 1958123) (lf 1008906378532192310) (lf 1958123) (lf 1958123))) (node (node (lf 702640716170477700) (lf 3424633) (lf 891820484734795844) (lf 702640716170477700)) (node (lf 4094009357) (lf 7600878292670588829712) (lf 1098971775351881770) (lf 4094009357)) (node (lf 12396644407632502292496) (lf 7600896320263237877800) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 139104664576181) (lf 9150548944137946316878) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 99516071190675) (lf 927848736091652124) (lf 6789032397843495747592) (lf 99516071190675)) (node (lf 12148170901) (lf 8043537104443686584344) (lf 1098993765584617532) (lf 12148170901)) (node (lf 104575551798932480008470554) (lf 8264961094718503436332) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 14020102025498824769596) (lf 891787499385962504) (lf 14020102025498824769596) (lf 14020102025498824769596))) (node (node (lf 51129237069845) (lf 1008913531129298998) (lf 7453313345080875483148) (lf 51129237069845)) (node (lf 1126004372998078618) (lf 1116976278525345816) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 106390194929471084095471648) (lf 1116994970222805038) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 3178765) (lf 882810540257738772) (lf 3178765) (lf 3178765))))) (node (node (node (node (lf 155655) (lf 3408159) (lf 1099000914557960212) (lf 155655)) (node (lf 720662262378037388) (lf 136352529055820) (lf 909804095912099852) (lf 720662262378037388)) (node (lf 1564859) (lf 756690504405811228) (lf 1564859) (lf 1564859)) (node (lf 1990851) (lf 138546787287086) (lf 1990851) (lf 1990851))) (node (node (lf 10268778629) (lf 3195219) (lf 1044940128856637490) (lf 10268778629)) (node (lf 127005875314855) (lf 6862945479326081286160) (lf 9003001981259928535060) (lf 127005875314855)) (node (lf 1053962173196812426) (lf 9150548916650155622428) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 7449731119) (lf 963872580610719802) (lf 7449731119) (lf 7449731119))) (node (node (lf 1140957193) (lf 119859854393379) (lf 1004418178912763974) (lf 1140957193)) (node (lf 925741) (lf 1134986279256686608) (lf 990889780731052082) (lf 925741)) (node (lf 1089990970752647314) (lf 1008898681950863400) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 9150697582724241866934) (lf 8265123247394833252438) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 12282175639) (lf 1080971124227833896) (lf 9002776794681489833992) (lf 12282175639)) (node (lf 9076653868811560468630) (lf 837753097467314200) (lf 990900775847329862) (lf 9076653868811560468630)) (node (lf 53332555816989) (lf 1135001672419475500) (lf 53332555816989) (lf 53332555816989)) (node (lf 2056439) (lf 1004393985764278284) (lf 2056439) (lf 2056439)))) (node (node (node (lf 872488965) (lf 3195187) (lf 990896932522786854) (lf 872488965)) (node (lf 1319063) (lf 1008923977362178134) (lf 7748380189865518874644) (lf 1319063)) (node (lf 11953868503918561476612) (lf 8264916049926136627228) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 16040911015) (lf 9150404814656219037748) (lf 16040911015) (lf 16040911015))) (node (node (lf 11476770955) (lf 3277149) (lf 945860937456959544) (lf 11476770955)) (node (lf 7046766601) (lf 8043555114444149587984) (lf 909818389160493094) (lf 7046766601)) (node (lf 44535523139655) (lf 7895981175048344272936) (lf 44535523139655) (lf 44535523139655)) (node (lf 8255332435) (lf 119852807913548) (lf 8255332435) (lf 8255332435))) (node (node (lf 3422724115) (lf 1080943082922598416) (lf 1044957722653294666) (lf 3422724115)) (node (lf 133603213615283) (lf 8855401004873196158992) (lf 9002893914660080746552) (lf 133603213615283)) (node (lf 47834326425623) (lf 819749693805674540) (lf 47834326425623) (lf 47834326425623)) (node (lf 17249018089) (lf 105012756471820) (lf 17249018089) (lf 17249018089))) (node (node (lf 10330428900450345598996) (lf 1135014320024813612) (lf 8117513223126915891208) (lf 10330428900450345598996)) (node (lf 3825541145) (lf 9297969744653746339864) (lf 1099005860212703312) (lf 3825541145)) (node (lf 68725718491165) (lf 8855446056262632734764) (lf 68725718491165) (lf 68725718491165)) (node (lf 8658034801) (lf 891789698409218060) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 1105927) (lf 3375425) (lf 1004411579963850794) (lf 1105927)) (node (lf 2214830097) (lf 6346364587667236257808) (lf 7231952420594004721684) (lf 2214830097)) (node (lf 14430036103) (lf 810733700471226396) (lf 14430036103) (lf 14430036103)) (node (lf 16175145191) (lf 8855364995867386429492) (lf 16175145191) (lf 16175145191))) (node (node (lf 81000834017446539126980612) (lf 3228009) (lf 6375997500) (lf 81000834017446539126980612)) (node (lf 90068884532266470469812234) (lf 1134986279256440848) (lf 9002956955159259398182) (lf 90068884532266470469812234)) (node (lf 8781650092016033906830) (lf 810740297004122152) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 68727597867093) (lf 1117024657037197388) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 46730922074131) (lf 1008913529116033048) (lf 1099000918718709842) (lf 46730922074131)) (node (lf 64324987412501) (lf 702645109854011416) (lf 990899676335603772) (lf 64324987412501)) (node (lf 1843353) (lf 7896017206044386557996) (lf 1843353) (lf 1843353)) (node (lf 16846250171) (lf 1004393985495842824) (lf 16846250171) (lf 16846250171))) (node (node (lf 6107389979) (lf 107214463991860) (lf 6567806579146423091212) (lf 6107389979)) (node (lf 1116994424628740248) (lf 1134990677303197720) (lf 1116994424628740248) (lf 1116994424628740248)) (node (lf 778327) (lf 1135006070465789998) (lf 778327) (lf 778327)) (node (lf 3219847) (lf 1099000914021089292) (lf 3219847) (lf 3219847)))) (node (node (node (lf 13355901063) (lf 3293511) (lf 1004403883919212594) (lf 13355901063)) (node (lf 352291) (lf 6641530507245635469328) (lf 8117450179329202356244) (lf 352291)) (node (lf 58829174317131) (lf 963856087936237596) (lf 58829174317131) (lf 58829174317131)) (node (lf 16040943819) (lf 927841584434233398) (lf 16040943819) (lf 16040943819))) (node (node (lf 774704907479523460) (lf 3187075) (lf 1004413780731969604) (lf 774704907479523460)) (node (lf 1417357) (lf 9150404794865009737744) (lf 9002893906963499352106) (lf 1417357)) (node (lf 63227757764691) (lf 9150422822457658785832) (lf 63227757764691) (lf 63227757764691)) (node (lf 136355885498548) (lf 9150593980134220103758) (lf 136355885498548) (lf 136355885498548))) (node (node (lf 99516071190661) (lf 1008913529384468508) (lf 666607515668217864) (lf 99516071190661)) (node (lf 16443187381) (lf 9297915701458217795608) (lf 7748524331441874059332) (lf 16443187381)) (node (lf 121510733439179) (lf 837764093791649836) (lf 121510733439179) (lf 121510733439179)) (node (lf 141304224719069) (lf 122604673957896) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 51129237020685) (lf 107214866579514) (lf 8560117989505461846028) (lf 51129237020685)) (node (lf 4094124077) (lf 8855401009271242670104) (lf 4094124077) (lf 4094124077)) (node (lf 1153045214564941984) (lf 117653516156974) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3326221) (lf 1004411578487455764) (lf 3326221) (lf 3326221))))) (node (node (node (node (lf 1106053) (lf 3162407) (lf 860288695038050342) (lf 1106053)) (node (lf 990878240020267148) (lf 981897981551394894) (lf 945832893065330700) (lf 990878240020267148)) (node (lf 1597507) (lf 8855193845887406506012) (lf 1597507) (lf 1597507)) (node (lf 7852564549) (lf 1080983764853276718) (lf 7852564549) (lf 7852564549))) (node (node (lf 11342585993) (lf 3424597) (lf 1099000916571226162) (lf 11342585993)) (node (lf 126455112851590) (lf 7895963147455695224848) (lf 7231889380094826070054) (lf 126455112851590)) (node (lf 44535388921869) (lf 8855446047466539712540) (lf 44535388921869) (lf 44535388921869)) (node (lf 16040943823) (lf 8265105217603160948794) (lf 16040943823) (lf 16040943823))) (node (node (lf 82209907356971112272592904) (lf 878296495001272336) (lf 1044943972181205062) (lf 82209907356971112272592904)) (node (lf 7583637521) (lf 8265069165716397735952) (lf 891813885987225656) (lf 7583637521)) (node (lf 51132995624981) (lf 8265105207707556298792) (lf 51132995624981) (lf 51132995624981)) (node (lf 66528306077753) (lf 8855446079352376918102) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 12282159239) (lf 878300894926897196) (lf 8117396129536604045320) (lf 12282159239)) (node (lf 31339772813337) (lf 1008889885857529880) (lf 9003002008747719229510) (lf 31339772813337)) (node (lf 68725718605901) (lf 9150512896649229615148) (lf 68725718605901) (lf 68725718605901)) (node (lf 2023663) (lf 860285394758287372) (lf 2023663) (lf 2023663)))) (node (node (node (lf 4630618117) (lf 3424565) (lf 1098983323579875366) (lf 4630618117)) (node (lf 1269911) (lf 1008926176385433690) (lf 765693304540315668) (lf 1269911)) (node (lf 13222035588) (lf 810733698323693596) (lf 13222035588) (lf 13222035588)) (node (lf 9076870068535266164902) (lf 8264979113515059462196) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 11476885643) (lf 3440993) (lf 1044940129259290680) (lf 11476885643)) (node (lf 15637749927) (lf 9297933711458680799248) (lf 1044926379994873894) (lf 15637749927)) (node (lf 61028197556295) (lf 9150359772062875484200) (lf 61028197556295) (lf 61028197556295)) (node (lf 16846332147) (lf 138546787287116) (lf 16846332147) (lf 16846332147))) (node (node (lf 10134659219) (lf 1135014318145765392) (lf 122609640030288) (lf 10134659219)) (node (lf 133602945163411) (lf 8855419019271705673744) (lf 9002920936257845018680) (lf 133602945163411)) (node (lf 14430134471) (lf 94563637510188) (lf 14430134471) (lf 14430134471)) (node (lf 8389615707) (lf 12818571324) (lf 8389615707) (lf 8389615707))) (node (node (lf 10268893333) (lf 13086851118) (lf 6789068428839538032652) (lf 10268893333)) (node (lf 101717107974313) (lf 8855256894083166552088) (lf 9003056064037875679324) (lf 101717107974313)) (node (lf 123709890977949) (lf 9298239971626505338924) (lf 123709890977949) (lf 123709890977949)) (node (lf 1056881) (lf 1004413776973873164) (lf 1056881) (lf 1056881)))) (node (node (node (lf 4764803079) (lf 3522881) (lf 105014769614890) (lf 4764803079)) (node (lf 270361) (lf 6862873421732043227152) (lf 8560117993903508357140) (lf 270361)) (node (lf 15637995717) (lf 819740899725983772) (lf 15637995717) (lf 15637995717)) (node (lf 136905372803241) (lf 1135006070466052148) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 86321394720907) (lf 3482023) (lf 120959097602108) (lf 86321394720907)) (node (lf 102266125508746) (lf 7600869285471334072336) (lf 7453313361573549899818) (lf 102266125508746)) (node (lf 62128917192783) (lf 6863008542915004121128) (lf 62128917192783) (lf 62128917192783)) (node (lf 68727329169461) (lf 981897974504915022) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 46732801155093) (lf 756690501989851164) (lf 1098999268176199772) (lf 46732801155093)) (node (lf 64325524299797) (lf 8855139800492854706200) (lf 111056043720764) (lf 64325524299797)) (node (lf 1794139) (lf 9150395803058917769260) (lf 1794139) (lf 1794139)) (node (lf 68727732084797) (lf 860288693024784392) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 14698127515) (lf 1080971125033140276) (lf 7305676342096147333132) (lf 14698127515)) (node (lf 33539064487979) (lf 8265069170114444247064) (lf 33539064487979) (lf 33539064487979)) (node (lf 1827031) (lf 1080963973643681838) (lf 1827031) (lf 1827031)) (node (lf 3318163) (lf 1004396185324437524) (lf 3318163) (lf 3318163)))) (node (node (node (lf 22541666230281) (lf 3260747) (lf 882803389875388466) (lf 22541666230281)) (node (lf 12148088965) (lf 7600761199080276983824) (lf 909808493958610964) (lf 12148088965)) (node (lf 58829979607051) (lf 1116978477548535836) (lf 58829979607051) (lf 58829979607051)) (node (lf 16175161517) (lf 8043744286519220420662) (lf 16175161517) (lf 16175161517))) (node (node (lf 5301723147) (lf 3391869) (lf 990899676537126980) (lf 5301723147)) (node (lf 11142328842320922066958) (lf 837748701165731856) (lf 990885382684540970) (lf 11142328842320922066958)) (node (lf 102158438020456222141603906) (lf 963862685006004264) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 8121147479) (lf 981902372551442516) (lf 8121147479) (lf 8121147479))) (node (node (lf 810733705035423890) (lf 878296496611885096) (lf 9002677715489687502856) (lf 810733705035423890)) (node (lf 1499191) (lf 6862963498122637312024) (lf 8117477227315245695044) (lf 1499191)) (node (lf 138003542139035) (lf 8043618180232095678508) (lf 138003542139035) (lf 138003542139035)) (node (lf 1056891) (lf 990866691188293640) (lf 1056891) (lf 1056891))) (node (node (lf 85837127537679366701088780) (lf 981891933633462330) (lf 945832893065166860) (lf 85837127537679366701088780)) (node (lf 68723570860085) (lf 8855419023669752184856) (lf 68723570860085) (lf 68723570860085)) (node (lf 876647) (lf 136347495530542) (lf 876647) (lf 876647)) (node (lf 3293461) (lf 122605479264276) (lf 3293461) (lf 3293461))))) (node (node (node (node (lf 1138823) (lf 3162411) (lf 882810541465698342) (lf 1138823)) (node (lf 270351) (lf 1135020368882270286) (lf 8117513225325939146764) (lf 270351)) (node (lf 680003) (lf 6641602571436743295004) (lf 680003) (lf 680003)) (node (lf 7047274567) (lf 1117015860944044078) (lf 7047274567) (lf 7047274567))) (node (node (lf 2885787659) (lf 3490135) (lf 882806688410271800) (lf 2885787659)) (node (lf 3825541159) (lf 9297915697060171284496) (lf 9002776811174164250662) (lf 3825541159)) (node (lf 51132727140421) (lf 9298275991627431346204) (lf 51132727140421) (lf 51132727140421)) (node (lf 7584211049) (lf 113255335444556) (lf 7584211049) (lf 7584211049))) (node (node (lf 720655664502898824) (lf 819734300642795536) (lf 1099000917913403462) (lf 720655664502898824)) (node (lf 32439284441139) (lf 963849490866536464) (lf 990893079265771576) (lf 32439284441139)) (node (lf 64327672045637) (lf 8265123222106065813544) (lf 64327672045637) (lf 64327672045637)) (node (lf 16712130805) (lf 9298276023513268551766) (lf 16712130805) (lf 16712130805))) (node (node (lf 1253401) (lf 927848737165393964) (lf 909801896486076424) (lf 1253401)) (node (lf 8120639543) (lf 6715425574329711493144) (lf 1098989367538090058) (lf 8120639543)) (node (lf 68725987057749) (lf 1008900880974118956) (lf 68725987057749) (lf 68725987057749)) (node (lf 1958079) (lf 1004403881369075724) (lf 1958079) (lf 1958079)))) (node (node (node (lf 1122437) (lf 3506487) (lf 1004400584847409194) (lf 1122437)) (node (lf 1237135) (lf 1080987068958376032) (lf 8117333085738890510356) (lf 1237135)) (node (lf 12027736550504854511682) (lf 85767544487964) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 66527500754985) (lf 98961684267060) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 1155085) (lf 3539297) (lf 1099000916973879352) (lf 1155085)) (node (lf 12416524425) (lf 79169937850384) (lf 7748515307749944885286) (lf 12416524425)) (node (lf 131405532717255) (lf 837761893560336424) (lf 131405532717255) (lf 131405532717255)) (node (lf 16577880243) (lf 1117010363385823308) (lf 16577880243) (lf 16577880243))) (node (node (lf 12013723795) (lf 107212584632344) (lf 134153237332048) (lf 12013723795)) (node (lf 1089973376486105234) (lf 9150593946049359642640) (lf 1098979471933440056) (lf 1089973376486105234)) (node (lf 14430036119) (lf 1080958476085477420) (lf 14430036119) (lf 14430036119)) (node (lf 114248065300118170422165562) (lf 120959097626716) (lf 114248065300118170422165562) (lf 114248065300118170422165562))) (node (node (lf 10268876937) (lf 119859854393390) (lf 7748299120674179547148) (lf 10268876937)) (node (lf 136901614297257) (lf 9297996766251510611992) (lf 136901614297257) (lf 136901614297257)) (node (lf 123160135155868) (lf 98961147199534) (lf 123160135155868) (lf 123160135155868)) (node (lf 17249050849) (lf 1004418175020449804) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 4765048839) (lf 3227973) (lf 990885382885965866) (lf 4765048839)) (node (lf 794657) (lf 8043465042451602014224) (lf 81369229656084) (lf 794657)) (node (lf 15637995657) (lf 837755298235498524) (lf 15637995657) (lf 15637995657)) (node (lf 1925227) (lf 9298140896832749518900) (lf 1925227) (lf 1925227))) (node (node (lf 95117487743109) (lf 3309941) (lf 127558314950716) (lf 95117487743109)) (node (lf 1417261) (lf 8855247882485865283600) (lf 909820588183748650) (lf 1417261)) (node (lf 53331750395921) (lf 8855256902879259574312) (lf 53331750395921) (lf 53331750395921)) (node (lf 112434676543674628493180980) (lf 1135020364117213262) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 83418980840614172431630340) (lf 878300893853155356) (lf 1099005860212703327) (lf 83418980840614172431630340)) (node (lf 11363716799950966136852) (lf 6641584554839210524696) (lf 120952453726268) (lf 11363716799950966136852)) (node (lf 67626206978123) (lf 7600878308063751618604) (lf 67626206978123) (lf 67626206978123)) (node (lf 14020102025499227619388) (lf 882810539452432392) (lf 14020102025499227619388) (lf 14020102025499227619388))) (node (node (lf 14698111115) (lf 927848737836482614) (lf 801717703512834060) (lf 14698111115)) (node (lf 11585104750433446281242) (lf 963853888913047576) (lf 11585104750433446281242) (lf 11585104750433446281242)) (node (lf 53332555735073) (lf 927843783054671918) (lf 53332555735073) (lf 53332555735073)) (node (lf 3227913) (lf 828743701672427540) (lf 3227913) (lf 3227913)))) (node (node (node (lf 9740061028098951421958) (lf 3408207) (lf 909832140035276850) (lf 9740061028098951421958)) (node (lf 11544100996) (lf 8264843985735028801552) (lf 945837291111841812) (lf 11544100996)) (node (lf 99740291233316286277107722) (lf 8855364982673246896156) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 138554573144236) (lf 9150593966940080570422) (lf 138554573144236) (lf 138554573144236))) (node (node (lf 9731956871) (lf 3539325) (lf 1044957722250641476) (lf 9731956871)) (node (lf 385065) (lf 9297996761853464100880) (lf 828760191998033970) (lf 385065)) (node (lf 102158438020456222074355730) (lf 1116985074618302504) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 16712130791) (lf 1135024762163740756) (lf 16712130791) (lf 16712130791))) (node (node (lf 1237015) (lf 878304193193394216) (lf 6567806576947399835656) (lf 1237015)) (node (lf 11437512781245968597014) (lf 7895981166252251250712) (lf 1044942872669454404) (lf 11437512781245968597014)) (node (lf 8191345281055680184474) (lf 9297996777246626889772) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 1007711) (lf 1044957718224109576) (lf 1007711) (lf 1007711))) (node (node (lf 85837127663781805736230924) (lf 1135014320964337722) (lf 7305793435686459179020) (lf 85837127663781805736230924)) (node (lf 4094074925) (lf 9150593950447406153752) (lf 4094074925) (lf 4094074925)) (node (lf 942187) (lf 1008919572671741998) (lf 942187) (lf 942187)) (node (lf 3424537) (lf 990896931314827284) (lf 3424537) (lf 3424537)))))) (node (node (node (node (node (lf 286725) (lf 3490077) (lf 1044957719029415956) (lf 286725)) (node (lf 121506840682645) (lf 119859854393420) (lf 8560172032700990390284) (lf 121506840682645)) (node (lf 8389107741) (lf 6641584557038233780252) (lf 8389107741) (lf 8389107741)) (node (lf 1892547) (lf 123151745450030) (lf 1892547) (lf 1892547))) (node (node (lf 11342520455) (lf 3244369) (lf 1004418177570586674) (lf 11342520455)) (node (lf 88859811084653856798556166) (lf 756683905322778640) (lf 8560235087493820203028) (lf 88859811084653856798556166)) (node (lf 1053962173398212802) (lf 8043744272225569259548) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 7584211023) (lf 1135009369000869946) (lf 7584211023) (lf 7584211023))) (node (node (lf 1187857) (lf 3506559) (lf 1004413780866187334) (lf 1187857)) (node (lf 7583686673) (lf 1008885487811264528) (lf 1098976173398392882) (lf 7583686673)) (node (lf 1089990970954113218) (lf 8265069178910537269288) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 16577781975) (lf 1135030259721961556) (lf 16577781975) (lf 16577781975))) (node (node (lf 5838921751) (lf 963877533915988008) (lf 765686708812726280) (lf 5838921751)) (node (lf 9076653869361651925158) (lf 9297933715856727310360) (lf 8560280149878373056580) (lf 9076653869361651925158)) (node (lf 53332555817045) (lf 1008900880974053420) (lf 53332555817045) (lf 53332555817045)) (node (lf 2105583) (lf 666609717040283660) (lf 2105583) (lf 2105583)))) (node (node (node (lf 1597587) (lf 3359023) (lf 105014501179430) (lf 1597587)) (node (lf 778263) (lf 136352529055828) (lf 747678906030800916) (lf 778263)) (node (lf 1613893) (lf 774704903452196892) (lf 1613893) (lf 1613893)) (node (lf 15638257863) (lf 819754093865517108) (lf 15638257863) (lf 15638257863))) (node (node (lf 5033517067) (lf 3473755) (lf 1004413779926663224) (lf 5033517067)) (node (lf 57727112241161) (lf 774698305845559312) (lf 8117396146029278461990) (lf 57727112241161)) (node (lf 12249052440094493458444) (lf 774711499985092648) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 1990771) (lf 1117005965339246668) (lf 1990771) (lf 1990771))) (node (node (lf 1204243) (lf 963877532305375248) (lf 990902975072010314) (lf 1204243)) (node (lf 100617462112403) (lf 1134986279256752144) (lf 7748515317645549535288) (lf 100617462112403)) (node (lf 12544308438262509879316) (lf 9298239969427482083368) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 16712114409) (lf 9150666047623862812768) (lf 16712114409) (lf 16712114409))) (node (node (lf 31337759285257) (lf 1080958476085461027) (lf 8117450172732132589576) (lf 31337759285257)) (node (lf 8120639541) (lf 8264952076524132401176) (lf 1098993765584617552) (lf 8120639541)) (node (lf 68725718556749) (lf 8855401020266358947884) (lf 68725718556749) (lf 68725718556749)) (node (lf 8658067569) (lf 882782499154460684) (lf 8658067569) (lf 8658067569)))) (node (node (node (lf 1220741) (lf 3522875) (lf 882798991828877354) (lf 1220741)) (node (lf 8191210140627507527822) (lf 1135043458626453624) (lf 801722102901522452) (lf 8191210140627507527822)) (node (lf 15503843527) (lf 1134992876326207516) (lf 15503843527) (lf 15503843527)) (node (lf 13282196222757368004648) (lf 1135006070465986612) (lf 13282196222757368004648) (lf 13282196222757368004648))) (node (node (lf 42334217805837) (lf 3342691) (lf 122608834625596) (lf 42334217805837)) (node (lf 58827831894059) (lf 1008885487811018768) (lf 990883183661285414) (lf 58827831894059)) (node (lf 999912930287337614) (lf 1116985074618056744) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 2007157) (lf 1080987063388209228) (lf 2007157) (lf 2007157))) (node (node (lf 7748434236364146507923) (lf 107212584943640) (lf 1044957723190165586) (lf 7748434236364146507923)) (node (lf 64325255864371) (lf 6346382606463792283672) (lf 909834881834975292) (lf 64325255864371)) (node (lf 2040023) (lf 810742496027377708) (lf 2040023) (lf 2040023)) (node (lf 16846315739) (lf 860268901815189512) (lf 16846315739) (lf 16846315739))) (node (node (lf 1269787) (lf 878301994975412276) (lf 747674507984289804) (lf 1269787)) (node (lf 136901614182553) (lf 1008889885857775640) (lf 136901614182553) (lf 136901614182553)) (node (lf 1826911) (lf 1008905279020367918) (lf 1826911) (lf 1826911)) (node (lf 3162371) (lf 1044957718492545036) (lf 3162371) (lf 3162371)))) (node (node (node (lf 11208351879) (lf 3211591) (lf 1098971775352168490) (lf 11208351879)) (node (lf 15100813465) (lf 6198808649475800924176) (lf 7453367392674450538516) (lf 15100813465)) (node (lf 127556637982856) (lf 9297996768450533867548) (lf 127556637982856) (lf 127556637982856)) (node (lf 2056427) (lf 1080963973643862070) (lf 2056427) (lf 2056427))) (node (node (lf 774698310208405636) (lf 3449251) (lf 1004411581708681284) (lf 774698310208405636)) (node (lf 11611234445) (lf 819734302656217104) (lf 882798990822244394) (lf 11611234445)) (node (lf 12396716473473078771728) (lf 837761895305265192) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 139104933028021) (lf 9298122896727891165262) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 99516339626131) (lf 107212853379100) (lf 630578718649188360) (lf 99516339626131)) (node (lf 16443154611) (lf 8264898033328603856920) (lf 1044956066809086012) (lf 16443154611)) (node (lf 104576584825608357357961242) (lf 8855256905078282829868) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 16980599029) (lf 1004411577682149384) (lf 16980599029) (lf 16980599029))) (node (node (lf 33537319477261) (lf 1080971125167358006) (lf 828739302619283468) (lf 33537319477261)) (node (lf 1126004372998013082) (lf 1134990677303263256) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 12987084341976450596896) (lf 1135009369000722478) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 3195149) (lf 882786897200971796) (lf 3195149) (lf 3195149))))) (node (node (node (node (lf 155659) (lf 3440927) (lf 860280998456541222) (lf 155659)) (node (lf 8117288054694580748428) (lf 138551552344140) (lf 7748542315054057996300) (lf 8117288054694580748428)) (node (lf 1564855) (lf 7600815248872875294748) (lf 1564855) (lf 1564855)) (node (lf 133056612319426) (lf 1008923970718318638) (lf 133056612319426) (lf 133056612319426))) (node (node (lf 11342520453) (lf 3277139) (lf 1044957721042681906) (lf 11342520453)) (node (lf 127005875298439) (lf 756683907336044560) (lf 9003056024455457079316) (lf 127005875298439)) (node (lf 8634058124478159274122) (lf 9298122869240100470812) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16175194347) (lf 1008908577555513402) (lf 16175194347) (lf 16175194347))) (node (node (lf 44531361882121) (lf 878285499884830736) (lf 990900782491205702) (lf 44531361882121)) (node (lf 7583670289) (lf 927820693713305616) (lf 1044932977064804402) (lf 7583670289)) (node (lf 8929206034056095482002) (lf 1080956277062533160) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 2039929) (lf 8855419057754612645974) (lf 2039929) (lf 2039929))) (node (node (lf 14429659287) (lf 1116999921246863400) (lf 828737102253850632) (lf 14429659287)) (node (lf 1515577) (lf 83567984361496) (lf 1098987168514834502) (lf 1515577)) (node (lf 51133398294605) (lf 927836086876094508) (lf 51133398294605) (lf 51133398294605)) (node (lf 2056431) (lf 860280996711710732) (lf 2056431) (lf 2056431)))) (node (node (node (lf 1409359877) (lf 3227955) (lf 1004423674323501094) (lf 1409359877)) (node (lf 1319055) (lf 1080981571400237142) (lf 9002758786880050085908) (lf 1319055)) (node (lf 11953940561512599404548) (lf 8855211860285916020764) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 16577781959) (lf 837768491838160948) (lf 16577781959) (lf 16577781959))) (node (node (lf 13624254603) (lf 3318163) (lf 1004418177973239864) (lf 13624254603)) (node (lf 57728185999369) (lf 8264916043329066860560) (lf 91264834306086) (lf 57728185999369)) (node (lf 61028331806795) (lf 8043555127638289121320) (lf 61028331806795) (lf 61028331806795)) (node (lf 8255332403) (lf 123151745450060) (lf 8255332403) (lf 8255332403))) (node (node (lf 5570207763) (lf 1080943082922860560) (lf 1098989372571549770) (lf 5570207763)) (node (lf 133602810945683) (lf 9150548910053085855760) (lf 8117459206319666413624) (lf 133602810945683)) (node (lf 12618104422856248672326) (lf 837764092583591980) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 16712016057) (lf 105013293342740) (lf 16712016057) (lf 16712016057))) (node (node (lf 10330428896601853558792) (lf 107214463729710) (lf 9002956938666584981512) (lf 10330428896601853558792)) (node (lf 8120639529) (lf 7600878297068635340824) (lf 8560280157574954451026) (lf 8120639529)) (node (lf 105181121531399715726983244) (lf 9150593961442522431532) (lf 105181121531399715726983244) (lf 105181121531399715726983244)) (node (lf 8658034785) (lf 1004411577950584844) (lf 8658034785) (lf 8658034785)))) (node (node (node (lf 1006706695) (lf 3408193) (lf 909832139498405930) (lf 1006706695)) (node (lf 270365) (lf 684626311284719632) (lf 7453313349478921994260) (lf 270365)) (node (lf 127008023109831) (lf 8264952078723155656732) (lf 127008023109831) (lf 127008023109831)) (node (lf 16712016103) (lf 981883680853753908) (lf 16712016103) (lf 16712016103))) (node (node (lf 81000834017453136398098442) (lf 3309929) (lf 14965932092) (lf 81000834017453136398098442)) (node (lf 102815948431499) (lf 6715425569931664982032) (lf 8560090984400371990570) (lf 102815948431499)) (node (lf 53331750412365) (lf 810740297540993064) (lf 53331750412365) (lf 53331750412365)) (node (lf 68727597867061) (lf 1135039055815114828) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 29139004497941) (lf 1080971123154092056) (lf 1044956072647655516) (lf 29139004497941)) (node (lf 33538930286613) (lf 7600761203478323494936) (lf 1044942872669356092) (lf 33538930286613)) (node (lf 16711950489) (lf 8043591158634331406380) (lf 16711950489) (lf 16711950489)) (node (lf 16846119099) (lf 860280996443275272) (lf 16846119099) (lf 16846119099))) (node (node (lf 10537361555) (lf 963877534721294388) (lf 6789167508031340363788) (lf 10537361555)) (node (lf 1116994424628641944) (lf 927825091759816728) (lf 1116994424628641944) (lf 1116994424628641944)) (node (lf 778319) (lf 837769590141796398) (lf 778319) (lf 778319)) (node (lf 3227907) (lf 860278798225293332) (lf 3227907) (lf 3227907)))) (node (node (node (lf 13356032135) (lf 3342663) (lf 105015306321970) (lf 13356032135)) (node (lf 417827) (lf 6715317483540607893520) (lf 8560172037099036901396) (lf 417827)) (node (lf 43435877294091) (lf 981870486714155036) (lf 43435877294091) (lf 43435877294091)) (node (lf 16040943787) (lf 8265069186607118663734) (lf 16040943787) (lf 16040943787))) (node (node (lf 1171471) (lf 3219847) (lf 122608700489796) (lf 1171471)) (node (lf 3154468903) (lf 9297978747454954586128) (lf 8117477213021594533930) (lf 3154468903)) (node (lf 63228026216531) (lf 9297996775047603634216) (lf 63228026216531) (lf 63228026216531)) (node (lf 138554908754100) (lf 9298167932724164952142) (lf 138554908754100) (lf 138554908754100))) (node (node (lf 99516339626117) (lf 1080971123422527516) (lf 7231790284410349322248) (lf 99516339626117)) (node (lf 134702591025301) (lf 774702701878804504) (lf 9002902928456405270596) (lf 134702591025301)) (node (lf 138003542139091) (lf 7600896322462261133356) (lf 138003542139091) (lf 138003542139091)) (node (lf 17249050845) (lf 945830694914506760) (lf 17249050845) (lf 17249050845))) (node (node (lf 51131384569877) (lf 927848738104918074) (lf 9002839847275296391180) (lf 51131384569877)) (node (lf 4094124061) (lf 9150548914451132366872) (lf 4094124061) (lf 4094124061)) (node (lf 843877) (lf 119852807847982) (lf 843877) (lf 843877)) (node (lf 3457297) (lf 909832138022010900) (lf 3457297) (lf 3457297))))) (node (node (node (node (lf 1138821) (lf 3211559) (lf 1004403883113906214) (lf 1138821)) (node (lf 990879889489035404) (lf 1008919579315667022) (lf 990868890010124300) (lf 990879889489035404)) (node (lf 565315) (lf 9150341751067296202780) (lf 565315) (lf 565315)) (node (lf 1892455) (lf 1117012562409111598) (lf 1892455) (lf 1892455))) (node (node (lf 11342651529) (lf 3359063) (lf 105015708975160) (lf 11342651529)) (node (lf 1035927981128999046) (lf 8264898028930557345808) (lf 7305676356389798494246) (lf 1035927981128999046)) (node (lf 51132458688581) (lf 9150593952646429409308) (lf 51132458688581) (lf 51132458688581)) (node (lf 16040911055) (lf 9298140900131284402234) (lf 16040911055) (lf 16040911055))) (node (node (lf 79724190736521) (lf 107212047761424) (lf 1044957722384859206) (lf 79724190736521)) (node (lf 925713) (lf 8855364976076177129488) (lf 909828284765143096) (lf 925713)) (node (lf 64327135158341) (lf 8855401018067335692328) (lf 64327135158341) (lf 64327135158341)) (node (lf 13872528070710259515496) (lf 9150593984532266614870) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 14429642887) (lf 878301994438541356) (lf 8560117987306438590472) (lf 14429642887)) (node (lf 66524279136309) (lf 1080947480969199640) (lf 945866977925791818) (lf 66524279136309)) (node (lf 51133398229021) (lf 9298086849239174463532) (lf 51133398229021) (lf 51133398229021)) (node (lf 2023647) (lf 801717705861644300) (lf 2023647) (lf 2023647)))) (node (node (node (lf 4630683653) (lf 3506485) (lf 1098969576328912934) (lf 4630683653)) (node (lf 1269903) (lf 1080983770423492698) (lf 7231889370199221420052) (lf 1269903)) (node (lf 1630279) (lf 837755296490569756) (lf 1630279) (lf 1630279)) (node (lf 1908841) (lf 8855274923874838855732) (lf 1908841) (lf 1908841))) (node (node (lf 13624369291) (lf 3473761) (lf 1044957721445335096) (lf 13624369291)) (node (lf 101716168335497) (lf 810727101253926928) (lf 1098969576328626214) (lf 101716168335497)) (node (lf 100949364644900102929465358) (lf 9297933724652820332584) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16443662547) (lf 981902372551442508) (lf 16443662547) (lf 16443662547))) (node (node (lf 10403094675) (lf 878287699444989976) (lf 120959097602128) (lf 10403094675)) (node (lf 837769598330101906) (lf 9150566924451595370512) (lf 945857082321141816) (lf 837769598330101906)) (node (lf 16577650899) (lf 963864884029014060) (lf 16577650899) (lf 16577650899)) (node (lf 8389615675) (lf 107764958093380) (lf 8389615675) (lf 8389615675))) (node (node (lf 10268893321) (lf 113262784528430) (lf 666609714691473420) (lf 10268893321)) (node (lf 101717107974297) (lf 9150404799263056248856) (lf 101717107974297) (lf 101717107974297)) (node (lf 139103053766813) (lf 9298276000423524368428) (lf 139103053766813) (lf 139103053766813)) (node (lf 1056865) (lf 122604942393356) (lf 1056865) (lf 1056865)))) (node (node (node (lf 2617368583) (lf 3547567) (lf 93464864358442) (lf 2617368583)) (node (lf 6509830169) (lf 684626313297985552) (lf 9002839851673342902292) (lf 6509830169)) (node (lf 13356277897) (lf 7896026204447548293148) (lf 13356277897) (lf 13356277897)) (node (lf 16175145129) (lf 8043744285419708792884) (lf 16175145129) (lf 16175145129))) (node (node (lf 95117487743115) (lf 3178869) (lf 120952655151164) (lf 95117487743115)) (node (lf 128655344107691) (lf 810727103401459728) (lf 828755795293700138) (lf 128655344107691)) (node (lf 53331750412305) (lf 819747496258879528) (lf 53331750412305) (lf 53331750412305)) (node (lf 112434676557187077582389332) (lf 1008919572671791182) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 46732801187861) (lf 878294296783290396) (lf 1098999263142862940) (lf 46732801187861)) (node (lf 11363464596172608782356) (lf 9297861658262689251352) (lf 990902974870536252) (lf 11363464596172608782356)) (node (lf 51133398278219) (lf 9297969755648862617644) (lf 51133398278219) (lf 51133398278219)) (node (lf 70926889558109) (lf 1004403881100640264) (lf 70926889558109) (lf 70926889558109))) (node (node (lf 12550627475) (lf 1135014320561684532) (lf 8560054939110678544396) (lf 12550627475)) (node (lf 33539064487963) (lf 8855364980474223640600) (lf 33539064487963) (lf 33539064487963)) (node (lf 1827023) (lf 1116992771199516718) (lf 1827023) (lf 1827023)) (node (lf 3326211) (lf 860285395295158292) (lf 3326211) (lf 3326211)))) (node (node (node (lf 9739988966106397196292) (lf 3293515) (lf 1004410480989077554) (lf 9739988966106397196292)) (node (lf 12148121733) (lf 702640712344371216) (lf 7748542319452104507412) (lf 12148121733)) (node (lf 99740291233317385855918146) (lf 1134992876326453276) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 16980467885) (lf 8265105215404137693238) (lf 16980467885) (lf 16980467885))) (node (node (lf 5301723143) (lf 3416479) (lf 1004423676336767044) (lf 5301723143)) (node (lf 385069) (lf 8264979093723850162192) (lf 1044928579018293290) (lf 385069)) (node (lf 102157552558725185994768402) (lf 981877083783921704) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 8121147447) (lf 1008923970718318676) (lf 8121147447) (lf 8121147447))) (node (node (lf 810731505810817156) (lf 107213658374184) (lf 6272640657369000624136) (lf 810731505810817156)) (node (lf 31339772796967) (lf 774702703892070424) (lf 9002920942854914785348) (lf 31339772796967)) (node (lf 138003407855819) (lf 8264979109117012951084) (lf 138003407855819) (lf 138003407855819)) (node (lf 1056887) (lf 1004423672310235144) (lf 1056887) (lf 1056887))) (node (node (lf 85837127663781805736280084) (lf 1008913531397734458) (lf 990868890009960460) (lf 85837127663781805736280084)) (node (lf 33539064438813) (lf 9150566928849641881624) (lf 33539064438813) (lf 33539064438813)) (node (lf 942183) (lf 138546787221550) (lf 942183) (lf 942183)) (node (lf 3326229) (lf 945860935041040404) (lf 3326229) (lf 3326229))))) (node (node (node (node (lf 1204359) (lf 3195179) (lf 882796792805621798) (lf 1204359)) (node (lf 778273) (lf 117660831105108) (lf 9002956940865608237068) (lf 778273)) (node (lf 1614019) (lf 6715389547731715719196) (lf 1614019) (lf 1614019)) (node (lf 7047274535) (lf 1135030259721961518) (lf 7047274535) (lf 7047274535))) (node (node (lf 5033271307) (lf 3539287) (lf 1004410481391730744) (lf 5033271307)) (node (lf 2751782921) (lf 774698303832293392) (lf 801731997163995174) (lf 2751782921)) (node (lf 44535388872717) (lf 774711497971826728) (lf 44535388872717) (lf 44535388872717)) (node (lf 7584161873) (lf 963883575726948428) (lf 7584161873) (lf 7584161873))) (node (node (lf 79724123619464) (lf 878301992559493136) (lf 122609103142986) (lf 79724123619464)) (node (lf 63225878437907) (lf 981863889644453904) (lf 1044936275599523896) (lf 63225878437907)) (node (lf 51132995510293) (lf 8855446054063609479208) (lf 51132995510293) (lf 51132995510293)) (node (lf 136905775554745) (lf 8855446081551400173658) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 13745439023113) (lf 107213927120940) (lf 74772159889416) (lf 13745439023113)) (node (lf 31339772715033) (lf 810731500911099928) (lf 8117513259410799607882) (lf 31339772715033)) (node (lf 53332555767837) (lf 1080958476085788716) (lf 53332555767837) (lf 53332555767837)) (node (lf 1827007) (lf 105012756185100) (lf 1827007) (lf 1827007)))) (node (node (node (lf 13221568645) (lf 3522871) (lf 860288695306485802) (lf 13221568645)) (node (lf 1564823) (lf 1117015865977405536) (lf 8560054943508725055508) (lf 1564823)) (node (lf 12027664488512300269574) (lf 981870486713909276) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 66528037642341) (lf 963869282075770932) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 15944059559947) (lf 3162467) (lf 107764957872188) (lf 15944059559947)) (node (lf 15637881001) (lf 927820693310390288) (lf 9002893904764476096550) (lf 15637881001)) (node (lf 113813078204559) (lf 92364077383720) (lf 113813078204559) (lf 113813078204559)) (node (lf 16846315731) (lf 1135024762163740748) (lf 16846315731) (lf 16846315731))) (node (node (lf 14161207443) (lf 878301993096364056) (lf 134155384815696) (lf 14161207443)) (node (lf 1089973376620322962) (lf 9298167898639304491024) (lf 8117513249515194957880) (lf 1089973376620322962)) (node (lf 9076798001593970114710) (lf 1116987273641312300) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16980599027) (lf 127556167467103) (lf 16980599027) (lf 16980599027))) (node (node (lf 12416393365) (lf 123158389325870) (lf 8117234002149041668108) (lf 12416393365)) (node (lf 136901614297241) (lf 927825091357147160) (lf 136901614297241) (lf 136901614297241)) (node (lf 1135030266232520860) (lf 927840484519739438) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 17249018097) (lf 990868890211549196) (lf 17249018097) (lf 17249018097)))) (node (node (node (lf 9597689991) (lf 3260741) (lf 1004423674591936554) (lf 9597689991)) (node (lf 10805813401) (lf 8264825971336519286800) (lf 945837291111677972) (lf 10805813401)) (node (lf 1908933) (lf 7896044218846057807900) (lf 1908933) (lf 1908933)) (node (lf 7449960523) (lf 8855446060660679245876) (lf 7449960523) (lf 7449960523))) (node (node (lf 95118293082253) (lf 3252619) (lf 134153237332028) (lf 95118293082253)) (node (lf 4094009387) (lf 9150395787665754980368) (lf 93463857561642) (lf 4094009387)) (node (lf 62127843418129) (lf 9150404808059149271080) (lf 62127843418129) (lf 62127843418129)) (node (lf 112434676557187076642734132) (lf 8043744299713359953998) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 83418980840616371454885892) (lf 878301993364799516) (lf 1099005867393450088) (lf 83418980840616371454885892)) (node (lf 12416622771) (lf 6715371531134182948888) (lf 127550328799292) (lf 12416622771)) (node (lf 51133398212635) (lf 819749695819005996) (lf 51133398212635) (lf 51133398212635)) (node (lf 114852675792889672658288700) (lf 882780300131205128) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 14698373275) (lf 107214598209590) (lf 7453286323483111211020) (lf 14698373275)) (node (lf 11585104750433446215706) (lf 981868287690965016) (lf 11585104750433446215706) (lf 11585104750433446215706)) (node (lf 12987084341976450695248) (lf 102260219002926) (lf 12987084341976450695248) (lf 12987084341976450695248)) (node (lf 3260681) (lf 1004403881905946644) (lf 3260681) (lf 3260681)))) (node (node (node (lf 9740061028098951421956) (lf 3457359) (lf 909824987639660594) (lf 9740061028098951421956)) (node (lf 12080971908) (lf 8855139796094808195088) (lf 990873288056635412) (lf 12080971908)) (node (lf 99740291233317385788735498) (lf 981870486714220572) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16108044460) (lf 9150666024534118629430) (lf 16108044460) (lf 16108044460))) (node (node (lf 13892722831) (lf 3359103) (lf 1098986074036666436) (lf 13892722831)) (node (lf 3154452497) (lf 927820693310636048) (lf 828760193340211250) (lf 3154452497)) (node (lf 133605361377491) (lf 1134999473396219944) (lf 133605361377491) (lf 133605361377491)) (node (lf 16712130775) (lf 1008926169741606996) (lf 16712130775) (lf 16712130775))) (node (node (lf 3691192343) (lf 107213658619944) (lf 6789167505832317108232) (lf 3691192343)) (node (lf 101717107957927) (lf 8043555118842196099096) (lf 1098986069003206724) (lf 101717107957927)) (node (lf 9224371956933029675162) (lf 927836086473424940) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 974943) (lf 1098983321566609416) (lf 974943) (lf 974943))) (node (node (lf 86322065875085) (lf 113262784528460) (lf 7453367388276404027404) (lf 86322065875085)) (node (lf 4094074909) (lf 9298167903037351002136) (lf 4094074909) (lf 4094074909)) (node (lf 876579) (lf 1080977167783411758) (lf 876579) (lf 876579)) (node (lf 3490073) (lf 990873288258060308) (lf 3490073) (lf 3490073)))))))
set_option maxRecDepth 524288 in
private def p39058 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x20364068228aa1b00dc218550ba8c210c2a84c83d113b22ec44e483b91ce20eaa83c265024554160e9820caa070a44a80c01504fd53fe36d94fd886253ee43088dca45f04b4a585229a45248baa7cc7f511b953de0338294a9eb19cc30754f383ba05eaa78c06f0c661142218c417086153be3038021052953b62e487b70bc550de26d9436a57b1edc2cf815129961d04a75522d8e8616dc3b9450b884a142a914d229245a148c95e52298a36145c91454eb849e0fbc0e481f6a9d3146c9c053838a46146c9c154e783ba03ec12354e38f5e1734a6d84eb1142228c48088f711622264a7185e2a9cb07242e694db09d62284451890111ee200c44c81f729c7086c29854e18f5e167ca6594df84a2537645e81f71013215c40454db839a1cec2758566a9b3024ca6bc265038953563a283e28bcf17242f354d38d221a3c30754d1881e06341c254cf84a2167c2e487af0bc61c5ca66c8b511cb239c47254cb8b9209442cf85e2a9930ebc1d8839d16bd45b61d783b1127145868b694c903de07c48b054c9a2e607ac8b4516da2da459c0f691a0a98f4a349c48519276152c620b803702ba51842184ced982e0fbc676450b8d86142a5dbd4b1176d4b36a5c8c6507da30c295fc1d101b20832917d22f259a146495f54c5a01a453428c9102a98749949b2851926a1142e0a2850aa983530464b859b18e953062cf85a91d9150963dd9425293e183aa5fc98f075a2542a5ed1f5236e14648f854bb87de27eaa5cc40307de35eaa5bc04305da09f21f2c40d07c952d61158235038952ce01e8063013120964258824a9630eb41cd8cdea95f08cc12081c4a95b012c21a4bb7976e0e645b554ab82761432a54c01b00420262a53c5d50ba2154aa52c1db07cd528e0318296a943174c2ea8506a93f18c431687a0864309bc190549d84be0712a4dc4250276142aa4cc74507c9525e230934aa92b31d41f78e84a84b1eeca125493884a142aa48c27d291f19dc307548d8c3a0154323807b2917233c3f0c8af0fc152264c083ad1289521e1d68942a417482c90984ad24354dbe9b79377095a4dfaa42c62905250f9e20683e6a90710343a283e6a903074c109547f8f4a1b3c3af547d84c2037c090547b86ce0a02a3cc6130c8d0b26136809d059110b620b842ca8ef09b404e82cca8eb184c218547385620e2414c54718942127c24a93749c5b0444089916497574f845d5839b076238b25d5d3e117560e745ce546f808e05c2a36cec31d9e162c763546b881a1ad435c83e2a8d309b405382cc90c322bc4305467809609fa3fac8af0fe951960218280a8c7105c25181ed2822507ca30c8630fef212c3fb545f809609f2a2ed1ad2362145c8d340898c660222a2dc15703ed13262e880ff099151663d58412a8af17243d984e10bc951561b8944ca8a7127c0878b06a8a303b43dc87a0905710842eb85d508a10b2e05382ca824b23b4415411f824a08bc08f544f86d65136023827ea89703fc08e5449828a143aa23c031085e01dca22c7db10b5510e018842ea85b10842eb942d205151061bf8088a87f00a49f48335071150f6021827ca87702bc24454398baa4fac01481cf048d50de27084d515fd209e4808826a86b08c4121811c900b17242f281f50e8322cc39fc8f7100903b63a0873f0c1d03a6074801701d950ce057848aa863072c2b4542f815e1232a16c06f08a150ae334867ea853214c45cc8bb1171509e39d81cd07b9509634787a0a847174c206874f0f41508636181450675085e359860f0dfa1bb210ac2150456085aa0fc34d0a465076096815ea837188402e84428fb723bc3ed54198e8a1e82a0bc1ad282b225c48087f88fa31f4446d86dca8271c2c0cc838890e321c44768858a823185401b85230865503e35186a10f415036360874f0679502e28d812f02bd502612882290bc6202c48088b08fe7234c3f9540783021bd4a02c1b10e36500e3ff88bb11d150060bf86f706fa1c6c41c890111c105ee3a1857e82eb05ec00c81748e5b1c8439687a0a7ff1b6c2fb8646a7f749941b6924a8e9b1d341f14135826e04d4123427986d60ac413c53f98c3e4fec3238815a7f220529eec36927b94ff62eb84c890db22bc436486591da21c23e4c7c910c94fee00380010c3e0a1a9f9c007000a0d2c9f953f991da23229fbc41f08692076476881ca7eb219c439488f8fa2223a004c0090002232e30e84408f9b1f3446553f387aa1aac19148678f9a219a40bc81711de20b2411c7d5104521de47788168fab1f5443b53f191da2052417c82f1043237c41053ef8c3e191a9f6c13b02f11fbe46a87eea7d7064c0cb8028a7d306540c88028a7cf062c0c48028a7cb1d0c0ea857e811301bc14b40818102022401453e3874e0e441d18cdea7c30e9c1c883a5176d4f7e8f5810d23294f7609c86b906754f6e116823504254f669ec932909324cca9ecc49b09464c8a9ebc6110e2a1b5a9eac1d303a24f1a9e9d3d327aa4bfc1a5933ca7ab0d441a19310a7a74c0c98c834726c14f46010860705314f3e117823704254f3628e851126814f2e50384eb14094f263c5878303a60f929e1d3c313820c0c49853c7827200a4306833ca78b0c1418b8abaa7870c1418b8916a78326d41828a0aa77f019c0358246a77b0c1418b8acaa777011421a53b9808205e29dbc25d0825) (ReplayFast.packedGroup 6 0x57e611b858091831f3446055f7885e57d606695f38fda218aaf8c6472bdf1f3442d55ed80e60a0caf5c637058557a604a8122901b060440655e7842a4f3c10995e70239567e131959eabcf00ec04195c0abcb119435255e381720b62ad6c40d2b59017e01d805f0051578622284c4abbf017c04c55dda9ce545aaedc2370245576633c80e8ab6f09440a895b72995548e0ea85b50425372e07d81209aab077c1f24cd3837a05d256fcadf1aaa0bdc6e54adf85da2b7c08f9523012a334aaebc03d0501575622484caaba705440fa55d1914622caae7c1f92b9b201c42955cb8f8655e2ae4c07308cd571e0ce948cab8b225c45885e68103073c0e88080a873036ca1c55c380e606c2ae0c1cf03a200a2adfc283058556f635b949a90fb228c43e55bb83a6520aadcc5e72b6f543c0d94adf95be0c0c6e555b5856a5152ad9c7030f4156c623595af8d1a12daad6c74907ca56ae35e87a0ab53011c14055a783920fbc0fc55a5808e0712ad1c5a50f521792ad0c1c90e6e0f7aacfc7c30bd9567633582d6ab37037cab0559984ba1edc2f355978ec2565646d884eab2705a40b18028ab23231444d8532aa9b1ef4aa6558f8bce543c0d8558d87162eaaac5c073024556260e481f90e7e22cc2f0558781220994ab69585847a0712ac1c73b08d615a2ac0c4132a4e06c2abfd3e9071555f607c84b8aaf71d3c2c155798cae1a92abbc0952abd55d60a881acaae7037406b8028aae317142c0556f8df2061c299556d8122099408d556b831a0e22ab4c0fd0245203639f880caacf1d84ab2c80911f9558e32b941eaac3025408f555f81fe048aaaec1cd0ad1556e0c6838aaab3024ca834447888e183aaabc0630529555607f84cb0d4a117622e8122aaa754642f255518c520a52aa7c1810361553613185b90bd9552e3fd81aaaa9307542c055478a364de2aa2c2370239550e39a8568aa83116c091553f909623eaa9ec15103ed54ee42988b90bcd54e63a081f8aa6f072c0fc5535a8521792a99c0392a6302bc075552f83f21d042f2552d8f8e2162a95c2690bd954a601e827e8ff71cfc3fd55278ffe214aa92c1cb0e6a13ac2b3552385fa372aa90c88f10bd547e45a889b0a61547646d88f0aa37545ca8cc76129cf236c45954e5917253b2a71c101048d536e4308810a97f20944095475918622c2a39c7d71161017e02f8061048d518e3e98810a88f08a446354438d26132aa1fc01d013150c630a94fea85b1cd4457541f8d261a92a04c5a52a2d50060a286c3067945b600a801f02f12ede46d87649213164ca724907a8e60a52482c40f287d240e2e4940892031bd4a71480584a2201247fc417288d178e3d785e291ef0e84a0048f58ba6539a477c5cb29b523b6018947491cf45b4a5f4435884610d246fd4c9176d23562ea942c9197105ca2148bb806e518a165c663059522be2e59430915310644654857806e507a166c26d059911fe20d847e8bcb17242f2443d883210f2221c41908850a261358288850f09ac143447b883611ea191c26f064510be20b842e8857105c2154433882e10ca27cc41d09f110fe20c843e8883106422044f5883a13d227ec41d09f913de20e84f68acb172c2b245698b9615a225bc5cf096d203e42b880e90ab215c42a484790ae211a41fc857107d200642b8800845322ec11448079176201a440c8bb1101212e45d88a88fff22ec3ff40139096004a3f6c84b0fd91f8e42587e29067212c41947d3915e1f4a448c8af112121fe46a887e912b239c44a483591ce20d244dc8e71135236e47b88f4914723dc451487991ee21e2421c8f71085230e48088c28faf24043eb48a19202228244bc901112d21ee480887a908324044204839920220e2469c8d311b522b646988ac8e7b237c39e488791be221a414c8df10511fa646f87e8910b23bc44248bf91da22fa3e3c8ed0f8d222e476888a8f0324243c048f192061e02463c9070f0123164828780918723fc3c0473d91e21cf2300c8c30c0123064608600917f22fc3004813918e1802408c8c50c0108a64088228901f204c114480b901e08a23ebc80b0451004e3eb80128fa71f4c00947cf8f9e004a3e5c7cb00251f1e3e380128ad7172c2b545678b96159a297c5cd0a5d14c62e685308a67173429944bb8b9e12ea25cc5cf097111e620d847888fb106c23e4477883611da27dc41d09f5545e2e485e28bbf17242ef45e18b921782a79c5d329e553b612e94eca9ab1034a6a417b8ba605eaa59c2b329654eee20f93baa95b107ca565499881a5262a55c425295551063199440a8af096ca2b54698cc651a2a1dc423287551263619448a85f108ca175411882e5042a19c4232865506e20c941a8e9b10343a653e58b6e4f9213cc04704f113362eb84ccaa2b108c9dd457b8ba615ea247c423091d12262118488890f108c24344c78bae131a262c5d70989132e2eb84ca870f103c1c3438b881e0e2a1c6c40f0719141e212850687d310341f443e3881a0f8a1f0c40d07c1143e212850e8a131094284453f8baa14fa1c2c40f07090e26207838888a31084228448b8846122a246c42309191436212850c8b07174c2c1457f8ba615fa2bec5d30af916062e985808bdb17442f654f1884253c2a50c4252941504e2079412aa2701249fb54f7a9ee048aa88c1ad2a1f22d43fec8e70ff9)) (q (ReplayFast.packedGroup 6 0x3e411456ad873a294a842d49321095aae20796a98c6601bc14c56a78c06007414c56a58cd250bab51c01d01c95a86ae681f6ad3f187421e569d8ada50bab4dc0a70cc611f281ac7710dd140763ff81aca03306fc1e750118d6e1ba2807c40d081e3f3e0a286c3067d3e2e334867a99a70e6c66982f706162b2c0488b9899a72e1469f809106062aca2f8d0190be2334a7a5c40f1c730e6c6b445f19c7217c4121823104720db41af836b203240d48088fcf2d363e2c10681eb201e4074a2f82bd1e96046c172810d14d1403e0f586ab025a17c41a088570fe2049419183d52062403ab4dc5f106be404480c8e39081a090c11894b7057a40c480782df07aa34bc1818123154940c6206959c9c7317c413894b7206238e2b4cc39d07360574a7c86daa06340c47e78f8b0be208c411c835f2032083480881eb203217c4138840d05d2403c1ea8c0b05fa30dab4acc4705fa3062818c5f120320dac66945f18be240547c5802d006a3d2c230901c9c73334c80c45f18be238e2816c3031b9138e671c90151f163f3c20682310472406410681eb18a61034207902c9c733f3c206840f203238e4816c355069240d480886b9067138e680a8fcf081a08c411c90191c72083461a8c4907da307433c830518a1405617694649c7310340f583ef08063e2c1768d448feb0fbc71c45f1808e0a042f89035081e1034b0890110fea090c11882e9201e0bb480c834b07aa36ec2088303202a2b4415e811aa04f027406845f1808e0a041768f8b0be2544c80e849f204d334e20890148be3011c14082ed1f160ba4807809d0be20b7406880cd03c204346698f4a8be3011c14082dd081e1034b089011046208e43f287e7103a1f3480c82e905da403c7c583d528ee17c42fa865d20625a54816821303e2316ab4ac40d0ee23a1c717c4011c5d40c6023828105da3e2c3fa829b2d2a40b43b886f10cf61c3c34d86550c8640c2b4bc3d506455a56251951320395a4e3b886f0aa135424b3056918ee21bba629cc4907e2314ab47c70f07995a2e30e9478ad0b14d4a4d5683827605da5d6cba7174a162c5d647f5ad0a103cb4196812022519c80e968f2d0a103c81a944d1f9e5a2c01b85232d221aac1908831024a1fd446b815d0db606741d883c920295a46b40834d20215a3eb4890350c2a5a3ab48d685081e5a0eb418ccb05fa36e2b47d46720395a3601f93f6ad1710342078127025a0cdc80856898732333aa8fc51f0a32547ca76568787320e6c5ae5685ad0e103cb42855107915a16b42944d1f9e08fc118901504fe00f47a581c5034e0e645ae5687ad0a103c56f83cb073a4052b42d6812022103cb419035069a0d1c7e79015037e0f22b41d6812022103ca2a8fcf068a405439583caad0310342078337003209fab3fc40f2cfb018c148567b88025162b3cc7371185140e281853eab5713ac235858f273d1b0636095aa8ec31cdc3b05677874e1b3c99e5675818609340fc56738f8654aaad7c0f92b5d111e2408446ace31bd40c08532ac33096c07996190bcd59be029803100f659b6a22842cacd71bd40c087af04ae06b43fc87ff112e23a4299871b086e18dc233566983be1d3c2bf54e78f52539ab33c0fb01fa00a2b32c1c90e6e0f72b31c58908d6133c9cc56618df2061c1be565f8b4a07e2b2ec1812cb71bd429856598b5a559a421c84311e1595e2d2956787f6559ab2ac5e72ca220fc45e5653a7d200a41938388aa7354e4a8b563d874258f2b28c3a102fe1bdc1be564f8dea592447488b9113a179c10d8530ac9b066429f4b578b162d5ab25c2570361553e12b954eac931bd438c564782fe06046b0563d82fe58f2b22c1cf0419050e2ce8c76827f050c09f8246ac8716842d1858919255906b2085a10b4a2d32b20cbcd0b462d5ab1fc5a10b46166c642563d8f5e563e12b958eac77005400e80eaac73095420087ab074a104ab1bd637167a133c58c563789ba134c7765635881a074c12356278b6a17b2aeac1030d265752acdc1d307cd3c9e39a87b7039a15a445588a110aa211c47993b7284e0d1c3af4edb9db6135c5924ec9aa9a589c793959b1dda1344764559b9e4e136c26a8ea69e4f5534acd8ef19de23c9ab19d4fb0dad58360c3960cac630d94ad4562f815a58b2b13d59b2a9a589c1309576ac5b19ac16c559b8f76558cacd954d2c5a58bc6d782f71c3958be2678e0105ee3652b16cdf505ee362ab15c2d9016202b4090559b8cf25534acd96269de33b342678ef0ac4f589c59e8b4109b62c2ab14c1d32931589eb1384dd09c23b32b13cf2709be3b22b12c39115d9588e35c86ecac4316e41319480ac3f072c2c9945aac37061c37c8229107a0deaa39c5c9030251cc2f341a990161ff40d45421a842076419b428980a60a22a10d4212c360ce2b0ec1f7044206a264bc7350ec1211642281f698eb31d464b85ad1d9131d62d285a118e9586e360857ea81b1e34a068388ac3312dcb0bc87f116d585618e9426ac27167412b94e6a34747ec08691a2ac2304e419b54e7aa2e539c3af55538f52554ab07c425084615f2b06c6f906f5582e36a81572519582640381f6ac0f1e0c3c385812c0b08dc9fe5565aaca07e2422c8071089559e0e487372ace07e2b01c7fd10155806309842eabff55943af55fd90821f5c1ee817d06360e22afdc84b1089) (q (ReplayFast.packedGroup 6 0x123425588a910de1f244198859064610c4099851d215a13ce2b690b088df09bc01896ab2cfe105c206840f0526180c148801d05b6185c02682dd047e08c40ce846f214240fc0e294552172425c35583d51232429424584ab115221bc3f182ad00f511be0ce96ab081e540c1a082930522007c00e804d289e5c0c2378feb245e4462237c26f0062105c206860305b6185c2378fd31fc240241ea86ab09e604cc7fb89191fde122c246856d09563ff4454851d0eb21f4443549198cc652fca3444f3881a0b6c7e9826f064620c443687d30882029c255848b1fdd11be0ce8605025a52c428c852322921524a49433f80625aac20b840d081e0a4c3018291003a0b6c30b8605003e0134b5a82cd169641e4835903b289e5c0c1368fd72122148c21888590f92110422184ab0a52122c83e8663014e22fc3e384f321090b367bc967f081e0cfc16682910526540c026861720960abc237838f081a1e2c207879919aa246446f8b5f0e621b9c0d3837119c20fc47f04919881e103466a823f046207140b585510a9a05246048cd919be336c0e483ef29c111be1578031073601ec3f188d1073a51e2236c2af0062218c42d87e30f9a01ec1d09478859b59fc82596ab2dba0b1c13896cf053659fc7bc833f059a2d2c1218231081e11bc176811b1f2a11b4086891d07222462237c33f16963de414d82c704e20b3413782ed08db00c4237842f08623d2c236900288df1874018840f10c6216c3f187cd2dd251e40ce870f175511b602a861d0062105c207846f0e1e2eac376819d0d4e1adc03d8fb90fb214443e488bf088211b42558faa88df015430e8031082e103cb45948d119206740d387c91f0a11040bb84ab024e008c00f87c7053211bc301848b1f61400e1c7878b081e1e643988fc917561c54ae34f4b80aa1874018840f1e9651e4322870f0e2a2eac0ce807b0fb21f8c3e48863088210bc25584d10946126489e8fab881e1bb437886050c120a6400e848b0ee244927a5c0550062233c3f096e0867f5bfc7bc967f1eba0abcb5590e3058e2d2c2079503067e3d2ca46802d2e013d2e1c7823f0462103c38a94c921fe0dc40e2433f871e1e2c2078799033a069c46f8fe528aa1cc2166c40f002a09cc14842c79ef22d2c80196ff20060ac414d915b2d56103420782c7218a00c47d58f4b214240fc887861d00aa01e408380e70136007401180af0532429430186050cc60cfc835867f0d36425c32282df07aa232440e82cc9e975aac1639003056243147d5803105365b743c5879900aa5ba403c81a71e961cc427684111fc13d2e18583b11e953eae01896ab20060ac414d80470086443c889810d1f0a5b447d5511380f201fc02a81a71fd5443e8508f9b00aa5b82862d67f1eaa412e2088f589ec72a84364c3031a550b1e3f188d12cfe0b1c0158031006e5b1c7a382791eaa13b4b7382ab28f113b61b88280858f1f8c468886322b659fcb558431085e400c14d82b1058e13b4850861d0c8a1a6c341867f0ee219a48588497214913b680182b105361f8c468967f0d921874b4586450e1e13b41b8869b08221a0c3b88fe10a3e4352276c23f0462103c27646c9ad565b72276c2812b4a2eaa163c7e310c610bc218840d0f161e6439882c70d9213b488c87150a3a148c8878feb04164b3486244ed8fc6218c21886c911a21f643e484170c3a5a2c32287152dce1a6c832805504da110c29496b10cfe198c0538609117e1f1c27681272d7d1b2646884172172428481f861d2d1609b432286c90d36204c32e867e858f234420b840d048608c408d8f6321723d54850903f1f361874b45826d05c204343648aa5153e0b1c4094f63848608c408d911309325ac488c8f6320961c54170810d15655ac630e968b0c8a1c5434d942b225d444e7d58fc90e2a5a2a7bccf7922255a9e3018680a227400cb6c96b0a007103c148801504f93de687c970520c25aac889967f1ef20154018824304620b7417690db1f86046c04e810d2d4e01e43ee87e9019207ac80196bb082242d2b53cfc32cfe3de408690db081a08c411c829b05525ad485a908d2d760f54801820d03d629c28adc40d081e0b5cb5382d496972d2c87c861522b65c0cb6d570585d240c2b81c40f05620db4a8156dbadb62d2eb3f823f081a08c411c840f0c26184487f8f5d2dfe0a44149950328aa5ad4a5b801d0c060db47f281c520e63e9410682db213642fc0d381eb208a0f545a5570185da3e92b3fc2b32cfd5bfe15896e4adfb0c0c64f56fb8f3a1e2c35256f98c0619eab7bc7cd28f15bd637496f38c1219eab78c1812c925bbea0181ac9ce70e6473956ed8cd250cab43d68719955bae00a8176a45f148c91756e980aa01eab73cf7f0e2a3d52b72d09b082242fab71c72b2d255b860868078adbf42c428890acadbb104486256dba16a5b6620890daadaf1814377568f833a5a3ab6ac10d0f8e1f9406456d3803e05dab65c86d2d96122ab5ac40d081e0a44149801f2d695b4602a81a700f55b3e206840f06720cdc302801f05315b3605682daad9712ac22056c9813a0332b63d6ab081e185c30e829900c63d8ab62c5bb0ada14fab61c40d0ce202e416d56c1913a231ab5fd49322915af6331847aad770ac4a2756b98aae31bab5bcabd060a2c22b5ac605067d5ace447886aad630ac485a56af8b9e) (ReplayFast.packedGroup 6 0x1c3c17793f8a2b756347de93ef0c26588c8ad87e310c62344218912f0a221c3cb498fc0ac471744119823b0ba605d410995ef8ee216eaa3bd58d1f7a3f1c9f786130ba217547e694770a2e10c4431885b0fc61f348ad912f2b8f1c3c2a9558d8baa174ca0c5503827251baa3bd3f504821e243cb80311e8a54a40de82bd05663e74398958ca7eb3f1c7d186130f121e5ca3b8031006e3d147c493f5037a540aa64c731294d51de1a08fc727de184ca3b8f9d299210c442d87cd225e1c3c38a8fcd06e20d9c7c48f992b4b04b4a589545833a529aa64c7890f2e52fc7c494c92a07529c1b88730a99352fc7c485d50ba60dc40b28fcd0a12145c7de54bf8a4614647e68fbd29731adca5054779f46184c9fa542f841a16f29f7cfa30c260aac7ce93f527dd506609d8508a7eb0d041b5836d06be3e247e68f99006e148c7ebc6ab025a10c442c886310be04943fb8fd6a7df0a6c15695291e89455621294489f5f45547d7515b8baa175c0ce81bd1e8a5ba403d8faf00a64556a788f8ca293174c2eb913d8cd2121a897c6130baa175cb458faf29e24fbc7c651259b1a361c2c58d84a2331ea43b25113990a162c63f474f8e9e077c1f3510f8d5e1cdc19150e98b421c64a669516a1c717242ce86cd0bc6437ea66871896af2d445ab8b52a1a31eeca0c50c587760e2a856d5ef0c8942961159544a14301741434831813e126c418509189f20034221507d89d2161483e50858e8615ea83ec57b0aae126c75650798aae3ab282cc7070c1d4156334848aa09f06742a9504b8e861e82807c5bb03aa1712804c5bb0b8a400e0ea85829ffb187402a84409fef187c1444fef90ee1f2a7f5c70b2c9920a616781db07c120661b4962286330a1c18c882910313f8602081791fb7008c0754fd791a60c8c42b83fb0db93f4e2098fc991d61c627e1c02301cd3ee63eb884c9f2b04cc35884fa9f1f35141f78c1c9f0b19a43404f7f8e561bb27bcc72b0de123ae42a88ea9d2f3a5c74c858d18cd212619188331025102e2058323024a212202bc26b0142015c0094f418aae13ea3f8ccd30fe23de2669c40d081e3dfa3f8cf95082e3e1480782c72e0a1fc47dc8f8f0a2e334c7cd835f2d020a6c15e82bf1e823f0c02988ed0c3e0bbc42c8fb1a7e20a1a7cfc40d081e0d94b084cd388223e7a5c5c7310e2a4b323f8d7050d8e403c206878b0f3252dc17690152c620d041af8b8b1fa6416481f9041006e148c09787f1281605740d38f4f05821cc4830871529711fc609786a90a461fc43f9888b10be13eca0885552d4a413c248905497170bb41638b8b1fb6425c29182df05de34d25c5d01506820bb4a5b84111fc2434401b85230d5204bc7f082c7047e08c420782ef19a607147ac81a72d322e2a669c6c70f16103c3cc82c10e62436c38a8cd31bad3eae0d394b09f0b3e1430a8f959f4a40541af96e49f0b10342078f791eff1ae41b383389ef33f2480a835f21be104485c4f4b803a039a7a3c0190046039266fc72f079d247603c891d050d335617790449697103433596cc923b0c1c32248318aae11f2412c61d00aa191403c84d9088117c630e84aa8a5301e4a45864489e7203c44f965c89571a7c322446f8c3a191219fd3f508f50c7e1cd8d2c858f17c420782c7056a521216dd44508610b360188431288a01e2163d4ad0be25aac207967f16963de416382dd059a0cfc14d82b104e2426c7aa90a12d9e105c30e805520d609bc23787c9088614a416d865d0c06182445f82990d62007c27942dbad5642847aa80550f92110c294826f213600c420b840f104a42843e4844109562074137840d05b63d2c245903f117e42940539469063e1f1a412c09b003a008c14c86050f8e04cc279d493215911be01887d905da443a19fc2cd058e3de45a5967f2d56103c14882932a065ad4026801d003e180c302861706820cfc7ae8f551ea2513cb818f471efe00dc096852319aa0674a58433f881a103c14986030522007416d95030682185c02696b5059a0b1c16e8b4b2d560cfc871909b20e6411420c944f2e0609bc7f290ff217e04b435583d512320c8c87496cb10610cfe206840f0526180c148801d05b6185c302801f009a5ad4a8182cd058e0b747bc8b4b2d5600c419f846f123a335466f85fd0d623e54850903f1fb642b484b83d51f0a21bc3e4882510b251dca3484311f36429428f84f3285d3e56206840f0526180c148801d05b6185c302801f009a5aacb8190092232419486f914907aa3e1443787c9104a2164a3b946908623f24897851f285e15b48aa4f85888614a4a494cdf84de105c206840f0526180c148801d05b6540c1a08617009a5aac66f843110b21f2409288bf1e965c0c804906521be04b4b4b4f4b881a0b6c850903f0882198c255848b2149337e1378417081a103c14986030522007416d86170c0a007c02696ab19be428481f8fdb0a3e146485890ad292614342b68529214a110c331886d1021337e1378417081a103c14986030522007416d86170c0a007cb81900920ca437c28f851907aa45548a489190a1a15b48974cd585ba24741378417081a0b6c1a0840f0d5633541e7870f29fe148c28e85171fc23ff47fb850d0ada3fbc7e983d5123133563638372923b09bc20b840d05b60d041b59455214240fc85c90970d560f5448c90a50916)))) (q (q (ReplayFast.packedGroup 6 0x2c442758b1280af457c45d8057006a00dc7e39007299242dc1b590148ce30674b0a45afa99a1c6a02bc161033a585402b456782720796023817680af457c02b86a903ca1854219885f11a61b5c2b387510ce2454a2b3c55727e9015e0f2915f0c2a10cc42f88d310b2049443181610baa171c2e99147084a512484780572b1a401a02bc6ab0fee185420b834d10ae04b436e86db0496072c8878323064216642b383fb02fe2294455883b108e203cb2880572b4107968af86150866217c46988630fee2164092841702c217542e985af228e1094a24908f04de1aaca7c91532b1a401c1a68857025a1b6c12581e5064259ac2d286dcacd717442ea85c70ba6175c7868ee9030e597407b964d9136202aa7cd15f10be234c43187f70c2a53e43a885d50ba61094a24908f0ba256342df900703c2215aa7cd15f0baa174c2129449211e1aac0b0819d0ba2571c36b45afa2be1854219885f11a621644458161033a1aa427a84fb025e16bca6494f90dae585638794a6a99305840ce87890f2e0e3ca6454f982c217442e98eff0302095c3d493efaa22545a2d7c16122be1854219885f11a61aa442c888b09f604bc8038127115a06742d7803b29f20d040b881e127de16c2a03c3b3280d16be30a84330d52217c46985af29f34fbc36e45af8c2a10cc42c888b0d5213ec097816109ea217cb0a85af27df1d6486e45af915a234c30a84270b5e59ac36b4bf580ca20aa45dc5230a2e2fd480347d18fa2217a0f6c341202905860f68fc70baa174c0b09147084a5124ac68509294252e484790070032049c353915f069a0dbc8a9852127ee43f430a94b086df0d342e885d3277622ec2dd85bd21fa1d440f086150dba53e442b416183da3f1c2e885d327de457c354836f22a64eec2dd85bd21fa1d440f0820b21ba185428b900706aa00dcb408160a7df1fac8a9836fa29244b42ab836f0a2a14449f7900686df452489682450ba208cc2e985d71dfe3b5489d84ad09ae445caa08b1e83db452489685d306de1fac8a9849b03da43f4a5c91470aae144475641ed8fd645240f6912cab2b043c2568b1283db454c24d80bd0baa08cc11d85d327ee544c00c9007041e14240f696b9228d1fae3b8867086df0dbc8af87eb22a6542caca96152c9959fe24c8432ab2b56348a386a9229244b404f836f0ba2174c02393f721fa126401a86150a2e10cc431885f0fda234c36e87510b7e0784aca82dd01a158561a890dcaa1702f4a81c5d1046608ec2e9942e917717542e985230a3643f48a393f7003214223f5d15f229244b404f849b2c2a22eca85900703da03443f587f32a0559360df90b6ac2b00cca8590069177457c45d950ba292457cac691470a2644b4a2fc79120f922ee16e90071176517c87e48bb8a4207b48a4912d093622eca08908f10c65ad43fb9147025e056aa2fc36f0096517c14083c12d1a52baa81c03303da14840b0835521b951b62ea85d30bae122424380230c12143a338c5d10ba616ea05cc5d30bae02e4338848e9dc71ae419e4b4f969e2fca5e9c5d30bae2f4c2758bce97eb56348a34b4f89aa2fd21b7c5d306de17445a787510b752ffe097950b02b52fe62e985d70912005c9fb4bd7899e13545e44bc5977e136c5eb4b518ba2175c5f08bcf09aa2f8a07bc0f501ee1f1a5a7c5d10ba6175c5a78bf317a62f14267913a969f45248968b4f1dc6175cac68b5109d6451a5a7c5d30bae45248968b4f17f22f6c2358bcc969f401c8a4912d06de174c2eb877122be2d3c9dd90fd0a462f7c5a8cbc108d62f3a5a7d0dd200e08cc11d85d30bae3f1c10681eb169a2d442358b4e86df17442e991532c9a0dbc5ff4bad89aa51b25abc8db0eb90dbe8a996150ba2174cb268b572a0608cc11d90dd04220dbc2008bac97ff2fe4b3f8bfe975b17442e98bacad6b17542e99154ad63128c219564dad2e08cc11d96232c995a6609c8176ac9b5934b4b8174ac9b43748a985d1046608ec2e99007042207bc5a9964d16a15a5e3c887892d2e1dcab40d4f90db959362c48b4caa07540cb0ad64d2c2a457ab26d1530ba25a048a985d10ba62fcc5fc85a11789540e8a985d10ba6540cb2696992d2e2d5e5ab96b117e616945fc56b18b1a16645ff56978ba21754b4b5699aa0659348a987910ba21754119823b21ba08441b483e517765a5e37385529777174cb4b8bbb07e22fe2b4bc5d12d035a045ff859117c15a062c5967f8b0e2f9ab26d1530ba2174c5d38ba50b122e7aa81d64d216e43741a0834f0686401ca81908eac9b0d04119823b2c47405410956158f221e24363877289db011c276559582d656a25f6c5d10baa175c5e88beb09aa2fb2771cee327f31e6c3c486a4a7df544c87e4ee39dc64fbc89d4ee38ba217542eb8ee31dc24fe475c4ee39dc617542eb913b09aa136c74f54778fd21f72771c5d50ba6175c7718ebb1e1e4fe623593f5a29244b2421c73b108658529f7c5d10baa174c2eb8f0d1e1e135476f515bab2a1d7a897c13b0a1d3e367e386131f464fbc9fa8f8d1f1200dca5f843110b61f34897870f006e52fc21888630fc61fdca53819d22b63f341aa8ccf2962025c006807b1e89456e37886ed0ee21adc35c8fc11f7a3e640f7812f0692057a7c6d3f51f8e4fbc30985d10baa51dc8ad80311e8a56a4a2a81bd05d20acc2a98f931f1a) (q (ReplayFast.packedGroup 6 0x32eac6810d019504c6323807b0e221c4cb60965c8197128c28e80350c2610cc43187ed019607c48694109806a184c21988630fda013c08482cd019a0abc15382dd215e09e4815400f8bfa17d421d8a7b0022128c01a80570c2617542e385d70a2210cc42c888b06ae44cc0b88f6b09763e5427a84fb001e00340988fc708da40940f4d4f108cd042e251803503d2042c065446d90b24fc42518035054e3fdc14385db08da03e4b0d44bb894600d430985110866216c3e6885927e21f242fa85d50b8e175c39c855b09763ff488394f1204a014c1538ff7050e59bc32382cd0c8a1bdc344817f0e26042408594468977128c28885c70eae1a2c2ad8739094600d430985110866217c46988630fda216444587c90bfa162c36b87110e26230c46388b1110217fc25d85b10a5a1d4a2ffc21d01ea19042f345b1910208a42ee84b682e329ec1ab913308760044251803500ae184c288843310be234c42c888b0f9217fc2fe85f5082e171c0b887390ab6116c88385b10d161d4c278852b0a5a03dc3ab858b0dae1c4c46382290bba447a3abc5d11d5d1d4e2fe85f52121190625180350b1a19022d8c45b220e06f403985d10b8e175c21e84410a5a016488f8ea3177e1774b0181aa82e3128c01a86130a2210cc42f88d310c61fb442c888b0ba6175c7ca84fb2102003c0938ea1037a00ec2e885d30b621c548538361223e05c476081e10c83135c06545b18dae1d648654357887629ec00884a3006a015c3098511086621644458663222e0d5c83490fd21290d5e2fe8a7b0876004428884a3006a015c309843310b2222c2ab84fb024e445c42f88ad11a602f4119823b06ae00ec0de85b10db60d0410981708b6306f438a85b086af29ec21d80110a2217f4251803500ae184c21988591116155c27a84fb0306219404f8479222e216c3e6885f11a6218c3f685f50f1217443cb85d30ea653fc36b86410c8e1d643ab87d517ee1cc41c78bdf1dfe0d5c12b901d106d2fde2e885d31e422fdc2d284d50752563c43ac07501951f562a88f008ea7015c38987110bfa53222d8c5d30ea651bc0f085b10d9e39023a9c36506d641b2008d58d00ae43b488190f30c221aa428987530e2a427cad080110cc64124174836b2b5100462ab841b106221d43ea888f1022004427d55a18baa175c30f861d2b234084a7890e6a993197c2e38661118e22742ab84f509f6060ca3bc533086e119a2edc1e90216176c0654753a206563487980570c22532483b85130aae1aa420d85c728ee13d427d80110306568441888750faa234c40886d70c32186c30e87530eae5642ad0c66321fa4122a64c5130d52445ca3bc88b11ae1b5c3ac90c2a85f157c2ae9446a7eb17542eb903929e24472897c5d50ba644ba8afc1390679451eac69142887729ec21d8035005a43dcb468f7688774564ac691430d52015c3089129013e44eca8990f70a2e12642ea85d30bae3aac7568e9d086613c4238843b10b144ee136826f20be422c87ec2e92c6141f62ea85d70c3e18746c2d02f29e2444253dc05714f6544c8a3907d1b0a43da21dc865083610ec23d4d85893200d402b86132972450c04f841b0baa174c2eb8d851d563ab474e8a01086613bc278847110b210ee3e388bf009a10ec87e4d85893252e48a1915f1b0a1b1c05e82330476174c89d93f51d8a0dc4720821321b2102463753f58ba21754119823b0ac213ac75c8ebf0f521d6c47d88b92996084c636513ba972450c2e885d30bae19e49fa84eb1d823a8489d8ec2a7eb17442ea85d71d723a7c75d913b89aa44e26c2c5d50ba636142758d82a0fb451c04f849b20fa184c01a913b085e218c3f6912d01a2457e16e84eca25b17442e98593225944ee24d80bd227541f624d94b9017a1e442e882330476174c879855720fa3b042cf821318dd454e3f68863085d451ea5c80bd224644a487684a30a2244ee2e882330476174c7568eaf0b1a084c6354a7ba97202f412282330476174c8008ff3041e3fec2ab913b18fe14447f4968d1e923fd408e810f14f544ee7f9900129723fec2ab849b0f2241f42e885d3225b167c76051178aae3e5287ec6171056444286ec6b902720da419e50b785d213b2847c2bd2a51401e2e985d728753f1e2e985d71d413df647288c48963095c40784b091771dc42e045dba8ee01e20b0d3bb0ba208cc11d85d32a2650ba02bc5db21fa015ca89900680af176c87e805702c206742e885d52d1a154c7be872b034e42da2edc0572972451c2ed851111753dfe17684ec8bb7015c2ed836d1f8e1ae47bf4fc7a1ba015c2ed836d202a3f1c120823304761e5c8479117071a5aec803820d069207ac6265117a11e015c2ed836d202a3f1c0b0819d0f220914119823b07ca0f2415e8f7d0236043456b8ae7063a2bd22edd0b708224372258c4b10bb61e0245dc7eb22a50dbe02e86210881015e2e885d50ba6457c02b911721fa452430a912d092e12648a98fc7117616f42dd81e104161d44803803703da44ec8a384252892528484786a706dd44ee35496812815445e89d805727763f1c24a93f4975b17442e98bac80af015c87e93bb00ae43f4230805721fa445c5fc912ca22f532402b90fd227612b42299116a9f31424a50801f0c0a20aaa64cf7d1f8e091411985d72276047457fc10f15fd2c462ea85d30bae) (ReplayFast.packedGroup 6 0x1c8a4835708e23ed480a83710ee60b52238c4930922544c87b4357a002124c7f94007801e001c7c4901505da016c1ab847108fb403402b87910f1208cc11d879706be08447f183e717163f7a238d00d1faa40043c8823b1fb20fa47f1846d8f221e242e882330476174c3ac83d504221dcc74b43578ba6003c7c496a51fe6016c7ea82ed008640043c88233047651ec7ec83e904223f8c1ea93f90cfe180c30480eb0baa174c2eb801d004620ac2878fed1ff612b42ab8e8880b70bb4b1740078f361e443c480070cd60ba485b87730d4a19f2003c0570f361e441228789046608ec1f380070866563402d8357202a3e4c7d18fbd02421a9434f846d21ba3e6409883d50606378a236cfa30f221e242e885d70ee63f343ac8f29175a3bca1abc23b0f220f9c02b87890f2e0dc41b2836b0e621dcc16a8f931f463f347cc83571f390b563cd878905da1a94341405ba7763f02003c0570f121e5c2e984170c263e3402d90152d4a52dc1768007000a0d041b8836506d61cc416a912920be41f486c91592116198c35583d510910b56309846d2b1a05c4288842b10b2222c16a87150d523d04853446d853608ec3c883e708da4384834909507aa0b7c6bd446d8c261474215885f10b6234c3e693fe886708ec3c883e700ae1e243cb904921ee3ea4861901506e20d941b591030e621dcc83b909f06af1d641ea87151d35016e02b85d32c023e3442c885f10b64054b5294b71116234c3e6834106e20d941b5829b00b641f485991590e2a51e202dc61300b6563416a81710a3a1c5435486dd0eb2426216ad133229a42542ab85111f29016e30994792d1617dc30f93f50a3a53fa02cc2ef0631003e8a4800f00b2016c01a84b12b1a544c8798057017a091411990ef02421a7c08881318baa174c1ab405b80b2016c16e8791047658c41f2959d05ca0b84821405b80b2544c02b84710c22563405e8791048a08ec02d90ed21e6568420d86a9008e430c23e82e901760f9c824826d0cc6246430083d5104241dc165813906ca4f1c19b82ef04fe0a2c810405b80b6127c24c911e80b7563402b86110f2208ec25d95a92c620d041f282d508da016c219885910c6217c09287ed11a604c425980cc85ab026c16a852c8967044489a90cf21061aa425944bb80ae1844174852d08da016c21984bb10c61fb40668111219d016e02b86112b1a02f412282330a2e448c7b8805b037a116c090913510b252cc88687c920560dbe256836e8977015c308958d0866218c42f87ed11a6033425d81110d5244d2296c09f013a414a25dc0d1080e0ffc36e44b38dba04cc1fd83228963544c2e885d308fa19e42dd447da18656a4208836b213d11eeaf980d088e3003c02c847b08e21fac899447b85ba0b9427690e088e311ec24c847088f7544c3f5910288e3027c02b86130fd644fc21781112be911b63098441821a57da21dc61f00a60a9c143435796462cd42758b2c84f31bdc4614171a29a1c54857413181a2409c04d809f05aa414a02dc499085d0166a85800e802308342df400f80ae29ec00790011fe6004480690011fd202f4119823b041e016480690011fd2147424d85d31d590166084851d0c2200d4b58885f11a621643e4841b0baa171c2e985570aba3fec21294491fb209bc35580590e221c4c45f865f08e2231c44e81310a5e14c402d8440826317442ea85d71dc2163463c41098baa175c30f861d1fa253c47f640598d561b5c3ac8fe28023015c0088ffb0aae3fd405e82450466174c2eb845308c23fb47a4811d2b29004620f809f083617542e994491fb25284284826f0c0a049c00f968d10563d247f68ff5005a12b402a87cb10ce3ff2007ca7b017a09142e882330ba6175c21d800f2b1a00442298461023a016489a910d1ee212b40878b0f162a161c589405994f610ec007801100b2144c89f80bd048a08cc2298461223a04747c184ad021e2c4202cca7b0876003ca2f801180ae44cc008810900b21c54853810b837e529a084d1332b1a448c28980bd048a1e242e885d50466171c3cb85d30bae1cc40df911f08a611848838f6b023a043c5878a5b16422c7c58e84b303021ce42ad852b09610166899958d2246144c05e82450ba2175411985d70aa63c1488f81bd023a3b6a008d58d224644cc35480570c22144c20e80cb223e1284500881110da1f8488f80bd048a17442ea82330b8e174cb4684531ed60474883802d021e2c7402a8ffd0a5a14ac259807716422c7c2ad85590961003e21d8a7b00ae563400884170c2600d4251800f00b2448c89985110d5210cc42c80cb117e09b4137905321fa4202065c5d50bae187c30e902529e2441a02cc4a3006a015c30984172b1a17542e385d7013e032c8a680590a3a23b4084885910c6216c3e493f110ca1f8c3f687cd08fa11ec085855d055a04c488694f12056187c0298ff7050e59bc32386450dee1a240bf8713285d04c630e8055096a04c422140cb894600d4288883110e210ca02cc0570c2656348a68f710a3a116c219910d10b221940b8847a801f10ec53d8011094600d402b86132b1a17442e385d30bae17f40079123229a027c28e843310b2217c46980cb1ee206f422d910d04f2016402d9135095a3a847518bbf0abe162c2ee87d727ae1fe40d84279ab1a116c88687c9224622a40b8c4ad2269))) (q (ReplayFast.packedGroup 6 0x187c30e804f0bb62fd430f861d009e176c07a83412046032e1599528809f18dc027800681471574863404f8c3a187c07b93f5295a568401880f50c3617bc2fb85d10b8e174c291834d08622164431885f11161fdc3f188d301425ad432f804f025e13e40ad84fb03c2072c028863d0dae1d442cc85c120f9013e30f861d01ee4fd407a834d01425ad432f94ad2b4200c42f785230862216444585f7029613ec0d1861d0c3e52b4ad080f727ea03d41aa85230296013c0cf85c70c3617dc01885ef08622164445834d01425ad432f84f90a66227c40785632292032a050c5d50bae16c2027c0310bde10c442c85f90bf6013c3e380a10146032c05c904281ef187430f80f70216042439594ad2b4200c407a83410c3617bc2fb85d10baa171ca5c86f10aa6197c0ce8519025e10c442c886311161fdc3f184f909f6056c0e58051053618ec31e8f090cf209ea028c07f00f60934028804f2c9a14ca07bc637000e187430f855b00e60524a5781a70c3a187c34593f5055e52b4ad080310bde17e42fd85d10ba6175ca5c94a70cbe1c3c28c812f08622f845e78bdf10b2218c42d80f70fee1f8c3e6815b00f6192c0e5858d00a21ecc481468b81ea18dc1a980068c830ac4a3385d10baa174c284801f0bff0a5c1db83b90aa503d607a85fe8c330db4158946681eb187430f85fd01ea0696291851927ea52e432f40f58bfa00dc30e861f034a186c2f785f70bf217ec30b85d50b8e175c30c93f50e5610c442c886311161fdc32094f11056116c02685db2b4a404cb5a83630cbe04bc27d84f92962057c3e381cb030214cc0d1868b01ea5932320c5fd006e17bc0d2861d0c3e18649fa872b0862216409285f70c2e408c32095a520f61ae41b1833b003e0ac414b464186ea0dfc83d812d064118662fe80370c3a187c0d2861b0c3217bc2fb861729fe1c4c31e8641204620ac22d88d5009a176c08982cc8c8300dc218885f11a61b74a7f838f0baa171c2eb94f105621904462883b0db241ec1bc835f06fe332a36cc03708622164092812d06425944a5846418bae1754a788755218d17d610585bc8b6341eca789012834b187c30e855b0bde17d4b5a81a50bb616c42fe8149034e52bc32f86d92b4219041b38ba08c83114c32046d9825e14647d5465f8baa175c81594f1221917f631b80068b6318dc00387890f2e18dc39881a50ba217540a494af0aa506962fa96b50c3e18742ad85ef0bee116c88685b10212197c2fe81a527ea1c5423094ff2b4106962fa861d0b62042430f855b08c25684b5a861d08b644342fe865f025e186c2f785f70bf217ec2e384312962216443181a50342222c3fb84fb09f2057c29981cb113e203c07b83670d17175c72445fd8a3217f232fc0370bfb1184ad045f58c3e18742ad85b1021217f481182410f2e0e2430b85f50c870acca5145f58c3e18742ad85b10212176c0d382af0bea17f43c8878904761e5c31b94a70e6219045d08b630dce09c41f290c717ce2dec1fc8bb88c831874a5c910d0a3217fea5695a08bfb187c2f786170baa174c2eb94f11056116c8098f4d08a6007c09681a72b4252c428c8509205517d612087970712187430f8617295e116c811809729451776415804d00f5176e2ea85d71ece53c47a645b18c6e11b60a4846c8abf1cc42a9455d8baa175ca78901a8ab717542eb90a329e2405a2acc5d50bae3eba297d3f10fb114b6304868089770bac259c0ad05b1042e395810a8963144424b907888e33e347d4400788da015c003835708e24eec7f4861329723fec20e8109202a52dc176877106ce0a6c34186811fb21a6c32e826f0d6211f6460864488e30d5c2389015296e0f041e194a688e3015c2368357000e40347ef87150ba2174c80a94b706820a6c1b996b51ff61aa42dd861102121d4436c93bb11b25bdc7f4446d800e0d5c10585d10ba616f21abc00f06ae3e22219c1bd294d0b560d68171aa4e104a003c00f0f2208cc11d85d3000e05c47c4900100865a941768ff305aa51ec7ec83e504223f8c07594b9015a3fec7ea855707aa0b7c6ba42d5801e001c0b8900d1f120bb480a804320021e44119823b04223f8c07580ad1faa0f9c23e846d1fb105c63c8878905aa10cc238877302e2015c3c4879722923ed48659133202a1d641b58731214e1c54768447186e240541abcf8d2a263ea20b8c7910f121dcc21982d50ba605c480a8fa31f9a56343ac8fbd0aae3b120b8c2d500ae1e443c4823304761e5c1b2836b07ca1cc40b88fa304263f347ce8715292905c63c4879706d61cc43c8877308660b5402b85d10ba60bb41ab8681224a1824335912f02e2438416f906882e3174c28e8eb30e2a05c484c85570eb23b12219c2d500ae1e443c4823b0f2e3f0486c901505da0dc41b2836b0ee645641f2873121661c547428d8b07f23b4216ac0570f221e2416a841b08663f0483e913b202a52dc176837106ca0dac14d877322b2422c85986830d02184435587150d361974460864288670b5424b8471216e544c219447188e240547db44718f221e243b982d5092e015c3cb85d306d61cc41ab8fa31f9a3e74ac687590e2a3ef42ab8f2486af0bb4340866b277610ca16ad14900ae1e443c485d10f2e174c7da9129219640541b8836b0ee644cc39890a70eb21c5479585891e49001e00787910f12) (q (ReplayFast.packedGroup 6 0xcc0d1812f0862218c3fb909903d6057c1a080cb055a3d5a295c4ef00a2184c1c986370a563e7400380f5034600dc7a2843110c6216c3f187cd0abd14ae2218613072618dc0078033034604bc21888630fee14ac2b18f5701960d0484c85c183d6057a2b1c04f0c2618dc00780330862216c3e686470e1e052403994af294d14ae028804f0c2618dc0078033034610c442d87cd0c8e191442c8443025e1b1c1c984190562158c3d685d50b8e175c6808d0b0d0e14ac2dfcf7d2c91158e44586ad09f61ce44c188be8abf013c323870f2a8a5ba2221c4ef00a2184ca5c86c70726013c31b8fbd001e00cc0d1843110b2218c42d87c90fc61f342af90af0ac6191c32287ad01ea3dc402a96e908865974b2485b1912e23822b1d4b901ea0ab47b8455f8c6e003c01980510c26068c21888630fc61fdc1c98563055e157a2b1c0332da2157e7b880cb02160d04869908703d65072277c051297213bc2fe81a3006e157c309843110b61f3415585f12269157e02884ef0bfa00dc0d194b9072642bc2af80f51ee1157e309843110b61f3443187e310b21f241568825226913be3098637000e068c01b812f0862218c3fb9015068205740ce94b70c6e001c01b8613034610c442d87cd009e17442ea829b2b8e191a1d4c36d056209fa1c9c637000e068c2b185c12042184c2ed90390b7e1a9c1d494b106820e4c38786ec8727158c2e090210c26068c02883a9296216fc2ed90390c6e157c218885b0f9a16c481585d50ba65a2c1c98efb09de3c021c9c2410f2e1cac80b838b072615445d843a98b6240ac2df86b12026176c81c81a300a2170481086370abe184c218885b0f9a09043cb819d0752529c387872b2d16405c1c5839f06ce389a2dfc5db2072068c02885c1204218dc2af86130862216c3e688630fee216444585b12056158c12085d10f2e174c27d85f72962057c0ce81e10bba529c817870f0e5616fcb45901707161b9c14d96891c4d17de0d185c1204218dc2af86130862216444585630b6240ac27d88630fee17442e983a902b607842ee85f70b7e40ba1d4c5db2072068c02885c1204218dc2af86130862216c3e6819d294e1c3c395968b0752405a2fbc1a30b82408431b855f0c2610c442c888b0ac616c481584fb0bb640e42ee8771205d17760d185d10b1a165c75745db8346170481086370abe184c218885f11a616c481585630d52176ca5886710db5176e1aa901a8b8316c481581a3029201442e985d720522fe481284ad1daa155c81793bb2a0516c60d1814900a209042ea87970ba6175c31b842509d251241c685b12042118481494b929421424050860900460e3c2479025095a3b4c73686f9030e542429845b18baa174c21294492026158c0d185d10c6e184c2af94b9294240e4353834d29fe52c4387904e8ac717542e9812f025a40ac8aa90128abf00dc003455b89a2341a287c5d10baa1cac0e18552834752b431b850f034605242e885d50ba6156c2b18523298a157c81c45638ba217542e9902121e6157e15885092942006400f86050bfe09fa2adc149048217543cb85d30abe40842ad90f28abf052412085d50f2e174c29194c52072156e2129449294202841c486050c85068e28794ad00a209043cb94b921e640ac30980370ab6068c0a5c0630566052a0d1d0af02923dc4a5781a28ab752e428f91430ab30db4b71450fa95a146428a851b22061fac87b41a5802a0a520d1d4a7055e069c387948c833f09043cb8063056603d40a5c10b033d00462e882330476174c9dd8010814700bcb6840a18f1217442ea8797295e157a028c0510c2652b428740518c6e001c0a580510142028c0d2850e8147001c81181490bb61e242e885d50f2e174c88493f90146156ca5781a70aa62fb439894b90cbe13ac5a78bd281470ac4a33836d27ea146c32f94a10c0a1902050d4ad0a1e105c0a585db11da216c3e6804f0ba2175405085530e1e0ab4a3c40a1882e052c2ed88ed10c61fdc02890230c6e001c050802f02920674a5794b102b60ac41a08637000e09fc021855903d6028a028c637000e05240a585db0346197c20e805127ea158c2e08015009620ac287860511da216c3e685b1294e1bb41b694ae8b8318dc003805127ea158c0d1865f083a052c2ed802f02924fdc28788ed10c6216c3f187cd0b62529c0ce94af06da09fc376829b0c0a17722d8c14b0bb6013c387872b28f20abc2ad45638346197c28c856280a3068c32f8637000e146c0d1865f0296176c1568050834717542e994f880a310840d18637000e02840a585db005e171c20e85b10e1e1c44a53819d08a6143c476885910c6222c3fb87e309f213ec0ad81cb00a116c60a585db009e191c467886111da158e229850f8baa175cac840a1825e04b4287865f0d8602822aec37f0795052e22d90230296431c07a84110ab5143e2ea85d3024e04bc287865e8297116c0a541a38baa174c35486ab0cbe5124050414ba0464fd43088637000e0acc01e952904fa0d040a5855b06be0284355812d08c2431c87380370a46068c42c84308347049419183d505d241320a5c63727ea1e243cb838f0e62052a0cfc3890521052e38a8637000e0524119823b05d2052ca5b820c8297431c3c8823b07ce0aac676410b86ce032a084c5192cfd03de15b955681eb0db4065404f8c2e) (ReplayFast.packedGroup 6 0x1cfc0a78f09175a088408681f2a123537c2f247418e82545a3aec75d0ef61c62436c86d212150be3d4859d2a2d50a604a8f9c9cff0ec41cd8e7ea83b50540d854178b4a101c750540388d64e5a9ffc39d01a54fe619294988fb705fc32047cb80f21f6c3e553f58b0215ec0ec9492a7cb16143b953d787fa3bca979c5a325e54ede3db92f3aa6a20c2964c2572ca94b063d985dea27716cc2c0512f9a860ffc60f512d829e06ca892cb6f060a2e0a891c30d05ee2e5a88bc0551d1211ba889c6f707421c6a886c5a70ec9442607f9506a20f111434c50e3ac0606b20b8c255029e0ffc0b881aea1bb05041234bb7976e213a868c6f702fe5012867c3ff1d4143160ef81d70a1942de0d894030e31429e0cc838aa147145c97950a19f3a39b67368c54a12318848504cb3849e101ca2c421b8396559464b42199fee32ca0fdc4cf1b1106ce0fd821903f906be0d9821b035d41f60ab94e0a0f30724a70502b849a169441b902b116a22cc08687fd0e7e5872826c22103ed40ce41d8640a057169441b874103f940a67268add09ae397a812c09311bd3ff63d8901c9f3b0c347ce4d099a123ff468f5023a046465c1509178a0470ab414f92a8a0432da41cd8cdca03b0954ac0501785ee37ca809c0af01cd042e275810a9fef0c347fb4ffd899e33ea7fbc30905ee33127f6c06f05293f46a22807e902b187c21d88150c893f1e58b8b3b099e2c2273cc18102fe39e27d7c6f716253eae17b8e1a9f2b095c7ca4f9d86160bdc5644f958dee05fc3d785e7116a1ff441d88e50c8206b41a687188bf349bc2fc928e9f270554369835c9f1b1e9436787189efb1bdc0bf944680c3018c030838c9edb133c7934f67874e0e446b44f4d82fe563a436c81b10da506a7a0c83b2cc13cae0868aa69e530e745b94f2784aa3a5a792c26104d230b2784d5110bcd3c060d6822103e53bce12e8e969db7505c2994ed5847a046a750d4ed285220c274bc7b72a7620c2744d48b00f11cf639d94748c031cf43004e859a96368c3678da09cdb0c1418b8a9e9c93055461345dd8bba1a62720c3051a61034e37b871a819f034c00180ce9c4f00c403c94451195341e0e983e499db2ad41f88aa4996733b465982fd1a7933b61898305193d31565588bf9860634f25fbc6cf074e4c825f6cbed08020fac6be4bbf8dee20e45df4bf587ce566c0ed80ea97db355c1f88d4497cf00c4029843b0a5f14bc03c4bdf84c208325e9d0ad085d2f3e4618bbf91c21c6248ec05310b2218c42d93f10fc61f3448e4bbb87c60f9405a82d8977336d41f88d7897631734b0d4bad84ae56e25c5c4011e4d2d3e12b9472920b1834482419f8b0e067a084c03702112c4e3d290e29623135cb0c4b0f84a2597a53dc7a92c2528062d5960a9307188c2ff456384a2158a0aec58d02b92526309950c92331034868490381f256c2476c1cd2b0523662c995248bc717242f145fd832a17f246ac5a92259234e1538ff69183063486245038e06140a456c3fb2cc922a6131962690e3098ca91483784a2568a20bc41711d90b2e13682ca90631edc9db482b858254a231dc03d0c75209607f94429043174c9f24393872640ca3f5d2f705de4b223eac22b046e04823abc61d0c3e4b023aac01b29a51d4e30988ca8e7333c426b8cf88e2715b42464711826a05e236dc58729d91b6613095e68d1700ec0de81768cbf188c31287a08c871ae41b186ec8c831bdc1bd463d8b6a567a31dc2c104f9186e0ea857e8c331e543c786c529a517fe332860e80d301a412345fd85160e2a2fdc26101fa091a2fcc51d0a464a2a2fbc61f050d17c6360833c8bbb175c07f82468bb709540d645c1884218cc07645638b1a545a2afc9490c1d1576127825904aa2922295c5c90b9a3c5a277c4eb0b264a12221c3eb07de313a1d4c6950c1d0e7e35c86e885b702dc2b9848c855f09a409041a384be561c04880db01aa4f9c0e2415d839605720cfc8ef2ba217820afc25103ed057612881f882b7093cad3414b8f5e5922098d133017241a2085c7af04ae5714b2e40118d721baa007d4b9072609142e882330bae18dc00381490346003cb468619295e4fe4008810b1ee23db4091869f02623b6426b8f02821718dc00381a7215e42ac122823302461a7c0898130802309141198be302460c5c52d400f8c6e001c0d18011001e52e41c9805121e604bc0cf8f61005e042c84f81a72da21f7c3f9815d069e430a085c00707520ac40218fa9029208cc11d90c3041a07ac6084011801e0e4c31b8007034600440cf82ad1ec1004614d94550c6e001c3c882410ba21754119823b0f2e5a34a33861906ce52bc1c483e50aa61b9c008821102160abc7ad8f77177607bc1cf8c54821717442e99099216607bc07ad1131901003e2778443001e052c1578613072618dc00381a3006e04bc218885910c604943fb80f502be032c085834120e217047cc414b801e0e3c22184ef0c260e4c12087970c6e001c0d18037025e056c21888630fee052c0afcf5b1e8a0d3c2e0415b8062014430981a305b65b4207ac12f0d620d14a58839f0641003e2218637001e001c09781a30e5614ac14d84ef072603d41b1855c81eb00dc309843110c61fdc14d80f506da0f440ce94b102b6057c1568f5a82bf07ac1a48f98801f14ac22184ef0c260e4c31b8f9d001e))))) (q (q (q (ReplayFast.packedGroup 6 0xa406d811e935b168c6c046c98b46362225cc9ad0c1d078eb90947b2a1a5b1c55686c909722ac434983b103c62a8ca7f80d290db0ec4b1c86cf1f91034e12b9495299a034a0f1c693291a2a7c3498aa901f20ec448a94d30f0e1e5477981e314d25d3cba38aa119da5b7419486e5245a06640c885090c31078e1d88ef307fe078c550817d2db912e6b638aad0d92543412b947b05365c843428bf90d26549c07984d7292a22c443d84b91a8238e44364d41955a0ec43ca8aad2a1a095cb908bf90d26549c26b9495116a20ec3d7878f288a0c0c4c98d2b2b2a3504a6996dd06521b940be837302923c22556d52314991b261c7950d28f65c843648ab1153e2454a699751079a2a8c0bf86f7155a2aaa0f1c7af04ae1724a4a8ef31e1222c40f187d6955b1a4c55487af04ae1e1ca888b1314d22ad4372922d155a523455396170db55d4634983b515425d4c534974f2ea15d4e34983ff2ea35234793574f87d65d1c552544787fe511a364d50d04ae0e3ca3d829b2e421a145fc86932a4e03cc26b9495116221ec25c86c910db0c0c12b9495116a1ebc4c98d2d29a64b24b84886c8d930e3ca3d83b50d925116a8694452e965c845fc86932a4e135cba38f2706065d361f58d2eae8f1a3c3c781d32b360f9416c83332e8d5116b908bf90d265112ba5c303183551163d783ff2889034e3d780d2ae931a3c3c783e507ce0cb416c9747804a534aa22d48d28895d161928388ae87367c6b3958782fe5442abed4652b52561aab6c29905851f2e132879d0f1e1e6c3c3949f0532019c0c5956d048e071405e81c7029207d2052c87b01f255f4ad787d700aa02943e557418c161a62b9fc1c907e6516ab9ed50f2a2d5cee11a83e8ae73095c58955b982a253e2742d5b91d0a355ab9bc6650cf95cd60bf86f72e095cce0e9832507c95cc604a82c2a09b41340d6572facf21cdc1fd972d91e61d7a478c8a311e1188e311865aae571e743cd820102de5ca6b338246908b22b41fd81c910895c9e429880729d55c960aa86d306b55c8e1828c1aae431a6ca6e571f860a34d2b8ec3051a555376332867ea88f095ca2395110b3e532c11094dc87531a5c1d4571b8da6495ab8cc25d2e314f969f29516ae331edc1ce97178bce5c2445a5715865a0f92b89c7a50d9a1c62b88c01b004a03aab87c3a505a95c366ad8d47184605fc37b824b2e095c2e36981570186470216ac25505a95c26472960d0d8e5922b83c9950c1d5c160aa86d329f10b560a783ff05a95c0e16183c128c9205e020817286f71bdc0bf83b104aa22d445888bd0ffa20ec47288c310aa06b40d8837d06f64ffc2098155029a014c1ec85f7102e0c8ab80d5651b555bfe1948386adfb1e1c3ca83c30dc61cc271cc3b11c715bdea32811eabdb1094361860e81a74b24b1e95ed01a55ba64d5860eadcf267430756e5934a183ab70c99f0c1d5b761948388ac1b1be40c3878f0f2a226c41d960cadb7154465a56d9865255aaa88c25702a25444a654f4182fe095c7a056d186660f92b67ce4916e22dec0ab8b46ac1b14c4b0684e906361b127a0c5e72b1e22d414f8f40ad9b245430756cb85fa34d2b63cab3060634faa86d50d155d5a363d4968cad83031c0ad56bf87e21cdc366875ead7311a4ab240b189660b64058956ca1bf1ebc369859b21bd5ac61f58ef2a91b1764a4655358b421004a9a9458a5e709741ff92f2ad1b16842ef568b8126047a742c6d31d095a266548ca7120632bab40c59b0b3e308aa46d48d29fd057612885e11166031c39f815cac2f585c481567f85fa3a84658566fa926160a664d66f05ee0c24664566f9a820bf465b4ed19da21b4c723548b84ae166c291948aacd736446c38d771b5221f6476887d120559966a489031a9d597e2c182350a7d59560aa8c10aca333cc0aa8cccac9b05540a88c34ac6f095c0bf948aac5f1b343678ba0ac4f586c705961d8daa2b7ab0dc6cf0d9a3702b0cc015003a09840755615880a0ec4a2c5613861232faaeed5dd0ec11d7647288db0eb93c9e1d88f26a25b031c896560b86120bdc5ad560388023a82afbccb505fa34faafac7a52c721004af3c6cf176d571e1d883a716e157162038c2ca1bf437c2ef55b98d9e1b346a555a799620bf469d4d33ab4e0bf46998d30ab4f569c65355b196b20bf45b750e98f4a168412b94e70ef643a2ad3ccb1099e32a2a7bd55729ed34ce69984cf1a7544363d286cd22191d76367875cab4b095c58986cd0ef629eaad1c2f7158d568617b8a4eab071edc12a9582ab2b34ac1d88f2707e2101c6978c1b03a60f9418d83250fb634b2ac8c3b528e5560e2d085e52b0322f442a9638aacb16dcaa45545860634c2a93c3031a6554961818d40aa470c0c5b7550d860634ea579caf7099e2bcaa85d6371615542655f84cf158d29d653e84cf14e953fe5548aa7099e2abaa7cd6ef0e31537e6df84d31b795326a648df109a637f2a64c4d709ba37a2a57c0c5018230e2a4ac7af0bcd523626b84dd1afd360e6c385411b05522ea8885e0a8f751eca45830905fa2a7aa45d47b150a0bdc543547b86220c2cb7e5473864a504aa37c19907191ce62ec84dd0e714466aee9118a8bf024c8845449830e14c2641d44919063142a24c14f02a2394a641c15519053926a238e491839511e0a781511a95511612b85e71166) (ReplayFast.packedGroup 6 0x2fb41e68bbb2e0e100425c49a184aa0ffc16a84130442214c403945a904f054412a84070b565164357c85110a61ff4403904c87af2664a6942f58d221a3cb7086cd0d221a3c25c8d410f4a078e0bf86f729f1057eb90815f17061a4c5bc8b8104ba2e145b7878f16f6078c17a8b8716ee166c26785e3116221ecad7890308d255945bf42f584ba1ebc2ce85e3116622f446d88552d7e2dd4baa95c72cf62dc20f1cb7b0d262de407c8b810f5e24eca698795168e532c2cf88b5117a226c42a81e3170e0bd437283d71d420e3c1ce8b7306525b74a09861902fa2df4274965a87af1b945a3878f0f0e0fbc3b98b751aaa16f217ad5c716e20ffc41841e38f5e532c45988db1162209c2cf878f0d0a1e54a0b96bf071e571c1ce8b75065a2dcc1c38389050608d417a82c507d1057e0f1972107ae36cc0af95f683570e9456f415f82be30c43498d951b5e1edc12b8d3f0f1e565476485e71b1622c443d95af120611a4b80415f82be36dc4d594d30d1e36bc6d092bd1af606ac196974929aa102e25987d4835736843db8adf074a511a0afc9ab29a61e546d785a5080e1edc12b8da12a2e505c0a888b511660e3c71c83a50ffa1cfc56f815f03665b7411080bd045a08f40d5807302350f5e0f1972117720f5c6d6840b2b4d15ae23581cd0e76509c4d0856a881734ec2058c2d1e4a1a4c6c880f90b9e2694a6982550f621e3c3c386850f2a361c35797550dca48b43b98d771b5216140e688ed0e7622ac42588c7101e1bdc0be8d65076a5b72357cd871b3a1a4c6c889a529a609541d887b10d1e354436981552de236943648da9090e163c23586af0d7258ac3b895bb25de4d5c98583d51aed1abe3498d911b0e36a42358d9d0b1e1a3c2438d3b24f64e8c99a820b2a260f3490993772e8e127cb35440b8d26364407c89a529a609541d887b108161abc6a849a189d20c6c30c46af934a534c37286931b22173c6ce81510d5e35940bf81ad0ff220e43eb8641038e072418d94991aed1abe4d294d30f2a0ed419496dd0c32504c0be84e91b4a06b4a0a965c881709541ff841310a6201c0a78d9d05aa05c4b0f8221030201cc6d4945b03e6369427f8585017a42940bd43d797720f5c55094dd0d221a4c34783410f5e095c1d889a108161b1c3728d412dce1bdc38c88e91172525426794fe88170ec40f087af04ae17243a8878f0f0e1a143b9922d0b0a3a84a8b88b511621ff441d887b1ab605fc37b81ad0c82230c357812d07b2102a4d0c1e32eaa1a4434787af153e1b94b7094d3084a266c4d089991042166c48089a2953f5d5434882610f1e1e1c3ca8773245a1614a8b88b11142358c30683290c322a7ca7b83b52dba504c6b94a9f84c21e5454f838d1ae706442844d638d221a4c34794d32dce266c4cc88ed13452a861eb8bb903c6571ca6e8aa10d261ebc12b8d6327ca3bcca4a88b51162239443d8d730d8e1adc38c88210dee356a6b9c6930d1e09843c3922d1ae658acadd53e58d264f926b1c6910d1e1ebc12b96e12e0e5cd46a04d5d8f1e1e1c3b94aa183c62ee41eb95c729ba1a4c3478d5d1ac61adc41084872e865d1c6b987712e9a0fac550574d9ada35d4b318d6e9ae7095ca4a88b110f635cc69596651a8d5d0e79393e5a88a34ca6b1cbb907ae537434987af04ae1e3c3c38d632e8e48b43b985852a2e22c443d8d731a5635246a384cf2cc935ceba683eb1ada35d4ac38d6e9ac7078c1eb95c729ba3574306869304c21e3c3ca8f271a66195c04a811f0246036c9dd966708ce0cd42a985350d893576348868f0f5e095cb7097070da60554b7894d3134310942108feb13411b2627f882087af2ee43648d731c720f5c9f24d5b9a5a35746ad8d632b0f133c48143d78d261ebc12b85c90f1e1e1cba186e52eb21dcc2c295170b7a22d445e883b1aaa561c6108c1f183630940bf864101f20f5c407558787de3564ac38d709aab0cb46aa57438d221a3cb708d4102fe54444ac94d2a7cb1ebcb909743185d35ce6b993e4aeb750f413e803d023d35ce3d782570f1e1e1c3ca96172eb61b9419487730d8a161427495170b7a22d427f889b2cba36646b992bd18515d6e348868f2dc2534c4ac92bd13315d6634983b11d425a046c78f6d1b015d16348868f2dc2534ca658958a7cb0ec43ca87af2e42086461783b51b3e4af4a888d7902fa5d12364cbb903c6571c36487af04ae1e3c3c38e492eb244bc0bf86f7035a53e43fe86c7116a4f927c7d75d2eb63e3abaec6910d1e1e3c5dd970729a60ffc4ac54ff9336534a364d7212b8e1b24348868f03c61e3c0ba8e492eb25d745dd96e10dda5c1c36994feaebb5d6c6a58c1d257a3512badc3ff07d63082bacce4904ae20c442888530ffa20d440381ad035e0884039811f017a07cc6138f9318391b266178d5307fe1b247504bb9ae422ee4aca8dacaeaf0e241c3819505292eee1998bbaaeab074cba4575387e235c2ba8d4130aa55d3e45988db0eb5585e347878f064a5696ba483e303b60b625dcd721177256563478680a9ff495c1e89445812a5bda5dcc2570f1e36d46cf83b1282e56945898c2f1772100437b8d532e66359a819d03310153f2611e81229a83265ca6945bf8e6e1bd42df4bf9847a0482550cd49099e351a54fc6910d1e1e540cc838d2bda3fac210954129a6113422d80fb066a)) (q (ReplayFast.packedGroup 6 0x57ca6e89ad0d221a4c347878f0d9234ec4d28d912dca3544a8695a70da61ec41d3835d185a34d46b286f70e3223a444086811b0e4f9448195af2d7236a24cac4ff0d890d761d387b10da6055c12783ff0826214441a835c8d93057ca6e89ad0d221a3c54f8b7f1ec634ac4ca970704ba0bf46508d351a861bdc364839d1626355a364cd430d1e1a44b838d2b0f5e1a4c6a393e50b36177cb8c88b11a9a21ec36496649a6b024412f879d0f361e540c683bb071252742fe833502d24f54b944b7f874e09ec0af94dd135a1b4c54f87af0d2609745bf959519da4f942f388b51162239443d871902961bdc6a08d610d92356a676c25d0f5e1a4c55186f70e3223a445c948d0bcd2a8e696830315452dfea6e815f0f2a06341dd83892afa1a4c5be86b9291a4cf254fc7af02be53744d686910d1e1e5454f8b7f1ec65c1c60e82650122167ca6588b511ca33b41c7839d1a860634ab581c5066a4ee408f4ced983a1ebc347878f0f0e505c7508d571f1e0fbc8978d450dee1c6436387732c56309e3a785bc96ff0e9c36987af184e2dfc60f86f70e3223a445c968129d9309e36986910d1e1e540c683bb07122dfc4ac860f1f1e1ae49904a9f953e34ac17e8ca0953f0e9c54f8b7f05fa306a5bfc59f04512a7e6018c9f0b3e0ffcb3f49ad9b3a2ee45b786910d1e5b844cf86930f1e1a143ca89ad1a960f04b6c8d5f073a2dcc348868f2dc21a4c6c78c27154235c41f78ef3099e36024d6c25d1a6a363c07c87af135a1a046c084cf0bce22c443d84b708d2559454f49ad984e26b41144b7b87822dce0b581a292771674b0145bfabd64ffa114c3a7219d057e114972117061a3c0af8aad2ce656c42df8ced168d16fe134868f2c5659cc2c28b850f622dec3498b791276534c3c786850f2a16fc6a78b730dee0e745b88b870b662ddc5bf88f115422dd25b8c24f080e516447597128b7f093c3d895c716e2055c36983ff082621444298835100e0d64b9f945b06362dd40e383e8845308a469f97211b661a4c6ca80f91356534c347815f0f2a5b1cafb96730b7e33b461845bf84aa09a46d085cf02a216fc56f8d4f1c7235a4413817f1b6e06b42d987f91b56072c3eb45bf8b0a09541d283ff05ea209c3ba8db70b66362c6d5961f08d6200c45088ae84530ec40af822929ba16fc347967319db16e434045bf82be08a4a6e86931a925d54aa68b6f28f61a1455a87a519da549caa285cf0b4e16fc1818d2d1a5e1bdc39b951d2d7d16fe1da85be99db1e945538aa519da169cb5f88fd10aa095420945bf8d9a1e9434295272a8a173c269933d0dd21ae4a0983031a6e16fc6974d4982be08a4aa68f6316de2ad46a48755154d35263aa95449857119408f4bf58c0a182434c475584aa1ec4b3d85a7080221b4427877b11b651fa17ac14f07fe1aba114c3b105ea08a40af94dd0d261a146a496730b0a16cc6ae8755184a25646118c2b183e1ec4a6986f711e22a8461048f18b9e23b439d88f08eab09a4347962b2ce616cc2c286930496358c0a887b10d5e0fbc3aa8aa11ab234bc6b78d7502fe03e42e781cb21c51d563c7875507ae2fd43ea97489ac7092c34886930d1e34d46c796e11abe366c3d880f90b9e05fc0e5880b2e1215046cc4d5d82be537411482f51a9209a43ca8d5d1836256417e94d31a9e300a6aec68f0d22057c6ae87952ce6161413481510f621abc1f796171a5e0f5c17e8d4f194935760af82690f2a5b845dc8d4f876a358a6a4d4dd16de30a40a887b116fa1b946ae85850d5e0fbc5508aa5060634ba357c24b0d5e104a614d74b14d12eee2d9877296fb1a4434796cd29a612e6181899285eb057cae38e4905ea309c60e87b104aa1b4cb78854118510bd672481752b8e08a40af94dd0d261a3c17a83cd097259cc2c285b3090e493c54f87b113425c346a4846b1a9d2a7e6c78d8108d6366a25cc2f5079a39240ba95c71ec60ffc92542f5ab8e08a40af94dd09720bd23fdc22d0bd912e61258e492ce616142d984b90f623e3c4d084131a9e214c0e596088973366c3d88f8f03965a8420942f584963924a6e8b6f0f623e3c209885110a61ff440381ad035e08840fb81f30b523caa114c3b10f1e057ca6e868f0d222a7c34986850f2a1fec17a974b183630944ac8c33184e29a43d8825505fa03e42e794d304d2300cb158d63183e05fc37b82292e250bd63fd878f02be53743478691153e12e45be96730b0a0bd225cc6910d1e057c3ca8b7d04d259cc2c2962b1776332425c8d63adba08f4af44bbb8d221a3c3ca8bbb02a25b8420396dd02fa08f4ac58ffc9777092c348868f0f1e1e5441396e117765b74194973a97775d4c6b8972728b11fee3c7815f29ba1a3c3488a9f0d261a143fd974b183630946198c2714d21ec412a82fd01f2173c3668269180658ac1da8c1f02fe1bdc38c822991d2238411488392cf2071c3208c2106360fa23fdc78f02be53743478691153e2df4b39858517760bd634886930d1e0bd40a896e11b46101c5508d6285eb1a4434782f5097235ac550817f1afa176c3fd94ea85eb092c34982f51542209cba98d63849634d46c78d5f1ae2516407c85cf02fe07247dc4bbb876a33244138bb9ad9632aa5becab5104e2dbe69a830315552ad6a928ab495431a3c3c7832d2b492a7eae381751c921bc4742926524ae) (q (ReplayFast.packedGroup 6 0x3784372922d0ad6384a259c68f2b762a8425996211b8d26b64cb86931876310461e8b7d2ce616142d98c3f11da3e4c5dd499798722dfc6f8437b814a0c241ed8693135a2ee41fe82df07da0dec5be89972eaa26bca6949979366534a1bdc3b10d0a1a9c5dd899706f63704baa8dde86f7172412a87b10b360deca8b4997932e36e4ba38dba932f1a4cbaa89971b9e377465e83b5099e4b5a5ddcc35154230da5dcc3b11d423db42cd8df8935b0f6c3478693014a1e3cb098c391bd626b41fe83ed1b7a5d546ed49ad87623a842c38def012a26b4ab24b7f8b7259ca1edc0a507b61ec41d8824b0806104c429880716fe59cc2c285b30d5e05446f58e05018e54da5bfc3b10f6237c44ba8e0687b71ec41d880a508060f6c75085a31bd52df64ad94d296e75d546f24b0f845a2fe255dce07156b0ec44134aa5814a2a94556c30b2b412a9655280a52b2a3e72552c0a506162a8c0528a9f1f3a1a4c55f891729a60ec455295a3156a2adc5508abb07da2ab255ac3b107fa2ab67b68abc954b0ec412a87b1154a2adc1fe841310a6201c55e8aad2a9a29aa556d12d0b522b02552c255122e534c3498abf0f1e1e1c3728aa115762af41f6841310a6213442588410ad62eec5624aa385ee029254fc2f706162b2a53dc4ff0c3129d653a8a728e7b172439e8562935b50cc08f49ab8e6e51d42f349a98f3a1e6c16c80ad01f6091c08d817d2b85269e2d1952e8e8316943a08b0e934b03ec07549978cde0b5a4cac66f2bc50f6e12b859f07b60544a65951105ca22cc110873f03e925d620181510b521aba484c1810dea23161d5970491035bbc38d483d8d9a078a2d7c151199d0f6ea88822107b5102e1968d0687b70544a7040d38742034a0a9d4950dea16ba058c641107a20e445c87ff11c2178c0d685210e31029605285510161029605880a502a6102c1ed480b87fe587a1edc3db0162152ca8643db816202940a983db0817102c32a87950f0e1cc434794450f971b9c340440b878651121edc0b1014a054c32a87870f2a2ab45b7825707b6102cb7e87311ec61b8455a87a90b3a5604a8b440b82a602c41de840b02fe2a8a205c15301620f0c7b18155071e095c0528693291a1edc78443db96fa02920a9c0b10aa2054c058854b2b4d054ead880a50162194ca3d86910d1e1e3c3c3879504ae054c3988bb911021b1c35c86e10dc633243d4859d2a2e22cc46d876517da0f94205946a82a7054c12b80a501621a44349868f071e2ee444083c90dc6151c3e59647121225d4baa82fd0b921a146548ca3194a1edc07c86f92c1a202c462885107b620c24bac2fd18061edca884909814a17643498c9f1a5a1edc6998f4082a7029405886530d221a3c3c3879502a61cc4bab86b91101054e05883b904f5029605885512e422e0c6cf89092e42095410c829b1a7a02c4342854b012a36b43db81531ace05fc1cd9511014a30bc6c981fb84c2557a0a9d7210f0e02c42a58dad0432025432c8795077a151c3988da7030225d4aaf9721043202c42a38da703021e1c3ce879b0f1e025432c82c3293e1e5439886c70a9636b43db8255053634f43428d930d3219bc05283a50822354c37383671b6a0f8c53d87371af1029608389a9134e07ec2e485e71e12563c458814d02a602924bac7b7045a09841c48c2f06ce54441d28d5292135c8462a47cb995a0bf469b43d9831a0eecab5963103890f5e1f7890886bb5514553415f849e0ffc20940b1816215340af40b1a9ba0d746d78da12bee5b1c34786912dd226ac0af83d718622dec0af868f0d225ba4b6395f707ae30c405889ab15be34d47b395951d9256ec77983eb1af50f5e048826513561e541eb8adf07822a7a1ebc7b704ba167ca6583ff11663a8439f838f1ece5cfcab583331af50d760af94dd135a0d741eb89a52a1a569c132809107820f645b98c2c87b31e5434786912dca1b246b2839d0dee0f043d886931b22173c69d878f0d0a093c5b88db10dca2a846bb83ef0392104c4288853109a5c24b5788c31b4a05f439d81c51b5258c44ca43d786ba057ca6e89ad07ae0e3c1ce84110f9605ac1ec89971546068c4ba47cb8f2a1f2c30686c9154625d41328091153f09d4a83823d2cce05960b281c48f971a44347879516fa3504440826501220634ab581c529a60c940a4895920f226621ebc15f29ba26b41ae825d0d221a4c34783d702d60f643e5860d153e0f040d18aa30dee2c4c55a86e519da0dccaf6948d24a2146c99b4a9faeaa09743d785c90d261e3c3c3868512ea1bdc5898cc90dca48b43b98d330b0a177c458887b11862a7c17e9688953f34bc39d8d388f97057c0b594dd0d221a3c5be888101220f042dfd49d047a541a1ecc16b04be1a443478795031a0edc36481c516fa024444043d78f5e17243ce878f0f361a143ca83d70b7e2a845bf82fd1a7e0f0454f80910f96307c61086f72d0253b475088b5116220ec46183d9281e56fc1bc47cb812209743ce878f0f361e542cf94cb11661cfc3e5940f05852a7e5bf830318522a7c5524d3f98062a7c6524b7f983634bc54fc59f07de3a824bacd2d05fa328a2dfc6910d1e2df444083c1012235043d7974529a622d49e888e50b7d2206307899305fa25d21ebc795031a0edc36483892e8a534c19288bd12b20f5c42a83ef10611b261db96d886bb) (ReplayFast.packedGroup 6 0x3a5c8978ae107e22b4292ac4cf14ad2b9657284cf15c548ce9198af107e22c32919c5d9099e2bcc1f88b1aa1d30974874512fa25e3a5a916c53f0aa544beb3d912d87d62bf2884c421083e119a874cdab1d2d438e18b90dd86063822867c31706063a5c1f58de2a0f33a5c1f5904da78a2be2816c2d50d9e24ec20090e9160107ce18b830303e6310a6b8c3171ae104f609e80289f9317645a28b0b2a1609743db95349ad717645a28d6b04ba1edcb3d88531172542c2f24da19b4224ca7dcc4dd09ae3a9a7d5c7b725e53e3e1818df4988b0c0c6224f63a776119a712c3031c493d0617792a49677152459d41538f5e054a795c317060637cc70487551c453c961828a6a9e030bb41974ed587620c0c1d38b888a1b05142864ec99d920e941d38a629d932b7c1d88a509d0b0c0c1d3839d1b71375e18183911bad392672483a7073a2b3a724d62515bd38de18194c89c0b09c41974ddd82d652726eac15b2b9a351a4d4c78f0f2a0c944d483e49b6b16b45854aeb8332154a55ccab915d52bb657683b12d592bb6531839b15d936ce36786d3164d36ae6d58401080e29b26d5ca8307fe2b826d3ca6315022d144138b249b470c0c12c8d471692101c5cd4da18606270a6cdc22b0bd93666181893c9b1f08ac2e185ec9ae30c0c6ea4ab9860a2ae255bcd71156d35ee18b902c9ae30c1456e4b438496053c7804b2d89ba1384566c3031be50b565668305168506ce40381b283e7053c16a822103e52b0e59d8b2d15852b1e6b88ac696770c0c59d4d71862e35c259dc3171c212b1e5638b3a965b0c145964d7586062e526b9c3031c392e661818b989ae30c0c70d4b4196824ef41818e2096834ef45a04a6194c20c5c1828a4e972f2b740af8a7e94c329841818b96958f0c145634d6f802a5a8a6b5cb3d168a16945404bf9812a2fe26b4cb0f071935960b3820c9ac71e3c3ca965e9ac34cf492883552631357e203821a927f0e7449f4d5da82e31a24f4c39b13d1356e02e83189ab3495434f92509aa31694aee4d4f864a20a209ec79d0f3604f486e4d4d84d2352e07f81209a930e2415b838c9a8f1ec42094b7d88422df26a0cd4118ee35161f88c5a9a83505c1f78e869a7f04ec0b94d3b8c56114269cc3051be92df62118b7d1a6f03fc2634c0189a231ea5dace7f18020e745da4d35825a1f1a699c5fd2ca5327e1168ed49803327c6004d2d86924c02676d32124960d3497e4cc9920e0b0a64fc3051731326e12a96f098cf2f241828b8e98ab17f44824c5187d60ffc2008c66987f08b47e44c3b83020b520fec3ff02be57340fe4c1f8b5a16647604bf9865e2fde176811e97db10045fb41f3849e0ffc0af95cd03e52eee17483e697732ee462883ef1c6d2ee61ff83eb18c52df6303974096e72dcc1828b7b87fe10046234b7387fe100464d4abf8f3a1e3c3cd8787157d2a46336848a8e7302ac054824686f71ce454884cf151d0cbe1bd947b06f60864197968b04ca024c3c7879d0f361e54a2f8691024603f4a0793bb1543119c2a4845086f702941bd8f9d065e15345504abfa93e0a62550c0a505ee0c34197809104ca0dec3ca8fab13822a84052830d05ee0dec71089c1065e02446ea839d157e37245bd8c431c12100c2cf8ea0957f44246ff839d27ae133c6f94165a7ce05940144aa1877606341c481c50272048c08f80412ccd0dee197854d06f50f6637a972e86f70cbc052879d0f1e1e6c3ca959506f60f6446083bb05ee2a84a1296d90f2a23043498b7c954713fc29f43d987b20f0434880970cae0b0c13a829900de4fdc23343d98d221a4c0528aa307b22dcc1c7830b156e2afc9eb84cf15790dee1bd832e96fb025c32b82810a92012c0f44b73812e195c1618299154b00541404aa18616245a1ecc30b158d0dee3ca826501220f64348837a934b07fc075437b8122541c08f80fd0532195cb81432f814a0dec891837b014a582c3478aa515420cbc1348095023e048c340954d04ea2692197caa1154a1a3c34880950cae047c3408275065e4fdcb8880eb08ce53d400e85530dca14d430c832906be55b2550d445154926b611595da935308d41c4432f96fe098404a8657023e048c06d93bb08ce154c210853529a6599c372832f0c310dee05282f706f5265e02080eb12eb008c0b9466fa47e490438a92328ad71b4c932437bae422a94052837b1c4215ac6218df312ea19bcaa68faa8cdf38241d8825504c2166c2f18ea1116a0fb43fe8de32b76074c33789a892eb0decb908df31c4202947118255080a585442788db221a3822457c3b10b463a822b5c37b2e4238840528e091be612ce3d883b112e90f6e26785e086f71a4c55280a52b2a0dec4e18e0129a637d41ed8e1d2ce62dfc2c285b31c16311470b81510806031c23581b31006228447688af1bca1dd455081ab12e90f6e6fa83db188a12cc1fe83ed16e62b7a259c2550d26380426787b70bce22c445088411386534c3c38ef3074a2b7cbaa86e51bca48b42b58e1687b71a4c70084cf0f6e09544e194d30806168c06385e511661cfc896815b15be2a846f2437bab2a2a9405283db06f612cc1fe83ed132e2dfc6e397551bc1265e5dd8b7c8967265c1d882550f62104c4288853109a20d44258841135a2dfc7038bb9137e12cca694bb9906a3e4a259c60d0d2637f43c384b31b8e)))) (q (q (ReplayFast.packedGroup 6 0x380c70c8e0d09a611ac369939c90db05c40f987552b3e161431e883506060cbc33c869317f221c44d08f8f1c2e2c643bd8de4906b05c40f98755065e19e43498bf9106a295c5328a592b3e18f42c28a5d0ef62c6452a483582e207cc3aa832f0cf21a4c5fc88352b3e18f42c28e05163221b4afa8ad515a62b643bd8ad090db1ec412a8ae1164e24242a08b30906b05c40f98755065e19e43498bf910e22684585959f0c7a161459b877b16322bea3bdc7ab07e223b4a9f87608eab0cbc0b881f30d261a4434786790eaa21b45cd883501e62e643d28d990f1e1a141818259172a53245c7860f0b421794458887b096e11a4235877b172521b63aa832f03e619e45fc886d291a0d6c3d8827129d62c64565486d8eaa0cbc0f986930606532433c8e0513522c645624755865e07cc33c81710d261a443478bf90f1e1d5452b8a6514be243c5278a6314b216843d2825d099e183c2f288b110f656bc481846914ba1dee80184ff0aa51d5619781f30cf21a4c5fc8e051d9229d43bd8b3f15b61d54583477b95762fe40f98693065e381433c8ec914ea1ec412a8b1b163229ec919967b0d9e21b4427877b16ad2c66197817115f31e3c57c4abb97f207cc349832f02e2381433c8ec914ea1e3c55d8af985d2566a565c6cf060658e42008de1109e1cdc5ab4ac584a6525445e885507624c2a4d4c1f30d262fe44d44abb9d925434540c7b1225d29ee56d8ae115aa2b4456983f11ed929d6a468fc915bd26a6a468fb910e22b7cac18f8e82e30cbc0b8867903e5269e06189a6915b0c0c4ad4837860626ba0fec303171105c60b881fd1c0a2e641818b9b0f4a20dc5c48b8f080e22b436788eb8b5a2eda456ced51b4521464758f8c906f0c0c5a4483586062e422aec303171907f60b88bf914c629943d281f30d262964527890f149207f42ae840714ae16b441a8a5514ea294476495e72cf520d620385cf0f4a1a143ca81c90ec223ec47988fd2d5e2104b3c885502fa22b437b84130636294c1c783889017030cab3417197f205c4702880b188a0ec4181947e90172a045418a6d1d9236acb1c87b10ebb21443ae884e86b338b48f3810d232505c64d4817106b207cc3498f0106062ad42038df9101637aa0b8ce0506b226a41d883030f6237345bd815f10a2214c3fe880702e204345a1480b8186134c8f9435993522fe470283591b562ad456b86cf029e20da1accbf91c0a36ac76489a9049607cc348868f126a2b843d88d47029e30ec4288853166220d4403860f0de236cc593835910160c6c53d8b3894eb1a44347878f0f0e183c6aa832d1b1e0f924d4c1f317f21a4c4d089a9157629d44384abb89a63e3a53acf01080e47cc0618f8e93532fe40f986931342173c438824b0f2a2b2c3d5840701f229d41c78ec915da26a457d81c90e6e57f44798db50ec129d65fc8da693432c641818e0090e338945a2483782ea1bc49324409a8023faa0fec1f30d262fe4702883703fa35d45fc81f30d26381441b81fd1ae60d6c1818abb188107f65fc81f30d26381441b81fd266a4ef20fec25d15be2e646228e250b4a1ea4204814f074a07f4088902a906f20dc59e8a5f167e29f455a8b20906f3b2412e8871149229445328a592cf6214c45c9255106d21c66d587b70826214c45c88711e4e2c6c5cb8a7490e335ac56f435b8606387a0f9cf0117f20cbc3ce879b03e62d04530835b10e22b1456382630b7208549e7813504e22682562c253165a09c46bd83ab219e094c5969495116a20d43c781d307ca0c6c18b90dd07565c92438c35b17f229845a08e051e5635ea1adc32f03e63c045fc8e0510e20d6c56382630b72084c10a81cf134309cc0bb435b83e621c45fc8e05156e3b245308f0104ae2684584835b15f241e41f58ea10b0a128424e82152a2647c21adc787156e2d043d8878f03a60f9418d835b042a20643b9435b84ae1614a8b8b23116a1b4c0aa883506b526865fc942517f207cc5a08e051d9226845308ab704ae136c83c49a194c22adc3c781d307ca509418d84db04ae525445a88352e4a4f52438cbf903e62d045308f011c0a3b245628ac7156e0b5436787b110e2268459a963908021cd442788db0ebe164459149a19e0207cc5fc8b411c0a3b245628ac710e2298455b82d5134250942ca95f4958b2adc8168a6093430c1456241f3a8122fe45308b4113420cbc1388d7b07561ec41818c4302e204340f95409862e26827c9c5ab2a792e5e3d2940893432fe45308b41065e1ec41388ec9156e26845cb8a7f10a20ffc41a8f93164526865fc832f04e23c945308ab71d922d043d88305158250942d489a09ae3111429f4ab99ae22ae2538c3ff07d629c25cdc3031735549e2da9548aa4b1eac3ad550d967e2c1c56d8ec90eab1d5459054ff92560c0c4df54eb8606371aa70c3031ba552366b98b3c83fb053c0fe547f9872311c61a8755187951d62c788f0a8b70fc42038a70a88f134c77554458d9e1e9412c83a72cf623acb245425860a2af2795c3ab1e5507ce1d587b103e54f964708f8c9c470c0c71153d796464f561828ac0a7a3199433d4b1b9636133c58653c584b652529deced51d2d4cd626e84d7060637a274bc25b06063a5c5bd8c35282e3732985c25b06063a5c985967b07d6379a985cdbb07e23732979c3b11ed944be12e953b04ba) (q (ReplayFast.packedGroup 6 0xdc29194fd0dbd342664e8aca97372dec04188431631156e6848b9b09b6156a682c2fd06263822680c2fd1bfd33f644287e697fb0ebc5fe4cd9873a3362678d3f520aa008ca4994f299d709a4a254ce988d613ac93b4cdd839607246744cdb9a02341467288ef1a05303e6068c1509a2303a66bc399075e39f264ecbf905fa0c4c7508c4307de378a316c62d05252fe617e83131c3526ae13089ab04250d8e1b18bf898eb1e5446f88e72dba0e2c316949098cb2da41828b5a98c732ec1828cdc988b0c94a6a4c3b9fd6154a5fcc3cf28de154a357c1510d5d2f9e67e839d19ad2ede5ac83b119692e6e67c84d519e12e6629a8146972f336c1ce8d209727029cb5e4b91a9e641525c6c51d0a2246ba5bdcb45023d14be01680530a5d2d5e7588eaf09aa3a725a9c2ef15f52d1642194b6968733041828d0e967b1cbc2334b3b96c20ec467e4b37a49a495c28b9252965b04bc28c94b0931f263c1ce897a963714649624b198c5a0a5257dc2a717cd2be657c85230a324d0257cd32d0a364c9a579caf322de45c428b917495e72bcc2918519235d2bce8d4851b23492b960208d3e959f00647ed4acb958a3a845658305180a0fbc65e4acb99d60fbc60a4ac59a3e0c146614abb95760c4c17e89c0957726341828976954702ac0754a818f66544253dd33b254a0a9c8c94a75919600c47e84a5d806e148ca18450d8d86143252acaa30b79210e4218bf8949f163475649e984ea00a24d5c20d02ce5caa4d0ce391e522e1249fc3a103c523ae758859f18e523061f784031ad91a6634c8c2f07da318a0b8c84d02e121c6942851724d921b6138867e909b0ec449f48438cb21e1c3ca83c3106119063208c6107da30b241fc7870f2a20c637387308d33100c1f78d788c83100c1f78d768bfb2aec2a9455d8aba127424993468abb4d5c248934c894f097412a824f16a50fce1f983f1080e31821f9ce9907de32621adc5e5094e096643c88b2845331d4a608f0a83e718846ad417193d225420afc15f07e2101c632415f993a0fbc74d401182e215340b88f0117f20cbc3ca82290cf20fcc0af83bb2ad607cc00894ff06b6534cb6c86b929d61b3cb3b81110226025c8b54011865e05c4114815f077607cc3ca86930cca1a44ab5854907e619e478093351c0a004412c855d012e29722aec33314aa183a12cc25b0d0a20dca698333060626aa0f9c1710452057c3ca832f077655ac1f9867917f23684a6996d9066607ca0afc3f304520cbc2ae82711d0a09c433c85fd0f620d6ca7594e10d9e1bdc13894eb0cf20d6c349868506060964b3d8dfd1be221342e7815f2cf2310457c8de08bfb09c433c8a4f06061a4c99a82710cf23bcc74b840107d62be46f3455d865e08a413883f30cf21a4c5fc948d15be3e3c4388fb904b616843d485e5117a21546eb967a87e708a435086930d2205c43ca809707e60eec2fe94ad15410fce1f98e05065e08a433c869317f21a1472486990aba1ec459f8b15160e2ba436784010b9e057c53e8af90c822bda0afc40111d6057a2aec7af0b9219e4349868504ba157457c8a8116362b94b3d86f7109a59e45798af08abb1ebc3498dab1062213c46d90e916361b3c2ae87648d332fe47028e4907e60cbc1148679107e2b6a1f9ce05065e08a433c869302e22fe43ca8da1291a2b7ca858b0b10e229d4a69825d0b4210041c78e492aa655ac39b833315f508a65fc8b41158e08a41f986991af62cb41d3886c8d332fe40b8866510861e54460828d07764f0cb6c860e8bff126499843f38cca210c0b8879511820a3434c83bb0bfa55ac0c6822917f22d0456393c3209a38144d08ab705aa17fc35c809707e61e743c7879b0f0e097ca4e877302d24f1c10094e2908708a45fc8ac716822ae44218e051af62cb453d4abb8c56441a53dc39710db096c867484397f208a45a08f010d0a381472496b7156e413455c86f7158e1ebc18e85c907d621b44218ea109b616142508b3528424772436c25d20f108a65fc8171278619943ca822907762304ab58333051a183a114cbf902e24f0c332822917ea1a644c1862b012e20d6a568466845305c45fc93c3158e381455c8b41045235ec1cb825b0cca1a5c596860f16761ebcb8b422997f205c45a08ac727863c041978e05156e21b441a96b70b4608a252ec68504b60c0c4d583a714ba1b3c8cc810d23dd29761d38a5c93571ebc2e48dc31b9a26ac6dd41f3a91a21c4181825b15be10046f287371c16589c0f94a5dad62379a527ce850606096c6dc8a4f1b99295618189c5288a26ea428c8512cf5293e7d78dc093571bd44d549a9880244b241fcae1159e09747d78ad68c831cdc3204781867618349f346418dee0e5c18e8781107e211c110c64104420f72436c78f0f361e5412f81d32b3608341f282cf02d2058cac993e710da58d24d3c3171c450fce41a83f3039241f49eb49a197f22b1c5a0904d0e6e2adc1fa825d03fa4f5a436c067020623045fa833a906b3c9453f475584b6269a2aec5a50b4229ca0fec6cd03e71674a734171865e07cc0b887550cf220d44368b9b17321e94acf858504e207f458c962f0aba0fd43b288fd10aa096476a967a90db20d40b881f30eaa0cbc33c86930d1e0c0cacf863d0b0a121c70286f110da2684b0d95f51b7a36fca6f8dc508d64e724d0cdcd1bee) (ReplayFast.packedGroup 6 0x17342e48d829c2f0b740744e158b9a3aaa705ce09282210ac28b8e0a9c23041c34f84e69c1b172c2e485b72a9a3b02705cfbb1f0e5a147d648cd8b9e172c2e4856d22561244465885910b62194442847909ca138c04f80a7020e1a6c7e2906305d603a42db868290bf172c2e685c91dea150477f47dd8a2e10c4a9084f58b96173435484f489ef02bc01441fb840e34fa032c1bd15c9002603280092016172c2e694ad220200dc24f849d09223f2c8ab91310cd250cc057969d229604bc28c84f7111e217c218861322ba0bb4021863b01ce07ec0754457821e37fa051c0a9015e4ff2032c0a300ca1f748ae40a380ca457444187c91c12446c05184532201019622b8f810b9e17240328869110e044c272406588ae3e0405191010b9e173403244578146440422b846322b9115e46688830f92028c8808e0908ae446a704c5cf0b9a5a7a466c7dd08ca45723eec5c90b9e2332051c0a32176002480580370b9e17342e487dd085e17bc309915d08b2119415f911b1f0252dc21e8fcb10d2043c44384e48fbb173c2e685c910b2216c3e4888509c61a7c8ae845908ca1f72051c009201600dc2e785c9014645743098e048147002480580370b9e17342e4845908ca446c7c08055034e10fc43788690fc6221c0518077062a138a702c42f10b6380e44288cc80cb115403248cd8d3e138a3eecf8100cb446c02a843e80130024a8991008017221c46640098b9e172c2e685c9008e1f747e58e031c0a4574309800b1f021a7c2718883110a1f24432888b10b610bc0018005001211e488d9131084201940578029027604e48a590930d6213f2005ce0522ba0ab40054e058fba3f2c02382ed04fa18ec14d800b1f011f767028f81006a127c02385cf0b92044427287dd110a0b0442d960122b91f7601a849f0b9e17243ee4e05806a127c02385cf0b92002c087829b0fbb139444487ed04fa0b7417496c920cd002e02380310b9e172408987dd00f2002c02990371c0a3f2c24f84e5111222143f6885b019a1d4c16e915d056a09f2702c03102261f7403c8053206e173c2e48e0309ca221442d875322ba0ad4a5b4e03808e12742488e028fbb011c2e785c90fba221c272849f093a12447e58e03a2ae44c4176820b2a610c8635883209c030ba4b1642c985ca0f5417782c89bff00b403c404b80960a026fec7b30bc937e627084d91c9504ae12e93b6825304ac094812d2065379637083a89bc7103c38087a09bbf19d4307425384a601d4a034dd78dfe1cc26e2c7c30d2617b411784ca9b8700647e149d7a77e0a62367c6cf1452291c36989d68d9f370451386cf13993706366961c9b7f1afc35d87a09b773ad471e86cf1d652176443885c9b731ad435987a09b4f1d141f44d8f8e6a16443ad4d599e320fc474a4d1f82a206b4a0a85309a2f1bf437d860e9a131efca7a86fb0dc21cc21dfc3bf2ab533763e186a4998b02f41064a998d261eec13095548a0b42a47cd849f2135117607f845d104901fe282858280fb01fc000807c950f2a1c66283031531336e87193d6993b18bc3d04ab79af62ada543c317060a2a1a2fcc781270617e263ac16b042931960c681c48f03347c9c54189831206343c04c638b221b34a634c3d845e08dc06f8bdf1aca05bcb334c1588021eac8ad9638981f19340764c0baa9a2ccc26d8b04980b06341e84bf9801e015a5f3c65517631efc3524b9b980a0c1460a4b7d87e2302a1b1c42106c52b165fc8ac496f70a7415592b49203161c4804b3b859e5292572c20b15c92b2e3a1913a94ab1c14b6e47db87421f6a364c7050d91102e3a4840a93571d0cab248eb8e16429a281c6331fd9064e0c98502909309bc424484397ce0e641d78e688bbb1e743ea85dc907f0eb41d78be487af0c4c1828cbe86c718ac30741f196760ebc6d341a983521dc45bd8363107e020c04988430f0e1e54a958b190aa6429c46f884316f606a404187870ee254ac58c8363107e022c6c793f70dca19e431194b706ce0ba41b887d529aa2f7c5be83a915960f5c8f3933b264a4c6495281f109460a8460643d78ab62fe418982fd11d6168c62141a99b1e0ba442194b70f1e1e1c3b985850cf22dec1b1883f0c46022c049879508c2116c3ea8b0f07ce31d45cd838b16fa26ac52a82690b6615046a6812117ea03bc28381a9267a4b5c9929319266e4a941778517187906a60398bb1029206a418982fd188638447048e211bc6385437a83d68353303c6328c6319ba092c0bf81af0ff206a445085cf19b52ec61b9831b17620c4c17e8c431c12378c1f78d089763303c6328c6319ba092c5d88d0b1a2e2be46ac4a558f2a1e3c3c387730b0a188c56583a914aa154a565cc9d26764a941508aca993b32742ad483f88ca20fa6dac4a3093a479a6d3c3ad1795368e01e827c86c70d8c33c8d8f96f6210c045827c9af335fc6c384d51b1135d674183ef18e535ce5178a3709d62892336c66d090d23064608c229adb0bf46f94d6b80c62c626b4c4972419356e2cb85a31dfd355628d92029a13530c68494970a3649621b1cb7b01062d140e188430f2a0d8c2a583cf16320d7c6b44c3d9bbe0fbc61e4d1fa76614649474d098a2e148c92f436396f6070c42187951736342437383629a130d7c5a287d5161e2df44d5884329321e3c3c387730b0a0e3c68446df8c2a))) (q (ReplayFast.packedGroup 6 0x16142348003108a114c22c90fb0cf25a9424f83f8908b17342e585cf1dbe510c05987138cd21232381cb310d9a2cba2a7c4230b9e171c2e68e9f1d563afc63684810d9a1b5475e8e3f1a2e153c5e181510e060ea426582430f411c0e10f85cd0d8a0c6c19688451d0110d60048669086a121c24680b30b9617242a08547088a510c77f85bd1d8216ec79084cb1e3e1b4c26f8c0b0352396a317c0b7091915ce3bf821f044e1de4a0244e38f2a12f429f44798742504c73d44358a8211e42418009000619a421a85730ae215b427185230a2e3fe431791448d7b03fca3e462f9e76108c2e385c90c5e3eec24f84c9281e19ec3b78e0d0cbe1e8430784bd032614fc116818f00be05d40d494531edd18be10580410b8a039407f8549088a05d40d484ca89c711e40018669086a109c21185c70b923abc24f862f09c6139c7e2462f8b9210347968b4b0fe2188e7988f331d1e0f5479a44e3884619a42e484351d5e127c23c856d0b8e138c7dd84e785da3892271c4230cd210d42b8800909ea222c46b86a9099218542e3940f0cf61d443b786d70cbe1e84387847f8022196a23cc009000619a421a85710ada108c2e785c70b9250cc23c849f1f8a3cb47dd84c90a2e503c33d85b31dad10d62a0843488af005c4ba44358ada00242718457086a11e222bc4e30012000c2b6847f09ca19a4211848308ad1396a89845f228a146c8024457888a151c00180090b9e173487d90f121ca119428d8f5f1fce015421f886f0fc6132429f823d27d6132c02086231f4e0a6c22b44358cd2108c00185cf0b92122ca198eeb002e137c21a8b1521f6119422c84c9193e14fa271c5710cd2138c2b68423088a510c11e8e230a7d138e001848b002e10d487d8f370846171c264940e88ff15b42a0847e89931894381860e88ff151c2e785c91dae000c00487791e0a15242228be11fd639c447b94ad0b9a43c487284f52d66506a23cc5cf0b923a8c2d985431d3a3aa43668ea683f7172c2e68ef4800752b400140658752131426580af020600a2005c6690c1d000e005800900ca11e424f849d05da000c23f86690c223efc0fd8fbb0a2e1f7427a8031099222320fdc56d0e26005c01180b3016e3cb42e3885f0a12148c29c8f87048e06e40fd44798b9e172423c8031006a0bb434f84e311061f2470484e688f3002430885cf0b923812001c6110b9e17242488e050922173c2e585c9000611e470188728993139c4338e0888ff18441768fb3093e00d423f885d085d019600486110b8e019424f849d09220fe423b91271e72132430486670cca19ac82890c909ca18bc35e91210a461dbc7f887a10a6e526a35ed0510c12184427291210c5e148c7f8820b15ca526c2a285c48c5f184482884e5224218bc35e843110b21f242858e090a6a441235ec0372c623fc2317d05120fe1d341ea85cd0b923a3c2a08e8c89cb145c3ee84f5006e224c7f888332c624fcc83f44c99e7218442e3867f0d021eec3a890c909ca1a9c3178dbf0d824484264907e8c5f016c317905089cb19fc2e784e50d261a4402d96e705be4142272c6810cfe1eec31b86a488ef19a433f8681008621a21fcc5c71f663cb47df86690cfe1a043dd87510ed23e8423b83f909ca1e844ca8f910c5f0b7c05244e58d4e1aec35e8fbb1f2e132628b834b09ea1b7444888dc88ef1eec79685c70b9a172434887a10c5e1c1c23b84cb0166123438985b31f76145c77b44778b9e17342e484870b663b821fcc4230c1d019600485cf0b9a17246c183f900ca139427181070d3619fca6e865d0c1219a426480e908ee030463495e118d913262e585c92a9a26ac76044778c22173c2e58fb308ee21cc432886710b2382a032c6110b9e172c44188850f92219442d8e09085e232ca08842b0056000c01a851d0a2e11e4264867f00ca139c434d531015e50cc54c80e689cf3eb422d8f4280cb3ecc89391211ed201947f844c98c1219a489091052d0a3fc21fcc0090c22173c2e585c90d021a0c32e86090cd21a6c2718883110a1f24432885b1c1211dca08842b220a3fc428b96852241002e31b83f91f4e002c2648d8305ca4302264c49521d619a433f86810f761a9486082e50149002e1fc8fa7001643947048869110e11fe2e785c90d3e0444273400b87f23e9c00486110b9e172422d8f5f021e1a7c156800b09ce1c544448cfd213a1f8c7f396bb1bfe014c80f43f985da18dc26483f90cfe1a043dd847f283e173c2e585c9286626ac774447f8d36173c2e480e9020e139c441886500b6411c23f90eb008654c223fc5cf0b96029c331847e87f3173c2e585c90cba199c334866b21d6411c053847f10e6219c4428e0921ca0fe470880e887f338b44d583f89c5b173c2e585cd0b923c342228ee887f3173c2e490c12b3638b42228d911dde0fe47454e2d8b9a172474a8da507f23c62264c0090b9e172c2e68e2d0cba180c33386650cd219ac8759047014e11fc43988671c124394264954d2a4e217c2a0854b1e261b3478844c981d258ec2648e398a821142716c5cf0b96173433f86812a9a03a4b3985410b663b7cb5286930991389633f86810d261eec3a187a11c471c0c82c4cfd8066173c2e482dd05d2411c860869f022202740f584e719fa032270dc6030cfd002e2e785c902260ab4273800b0c95386600f81729b07) (q (ReplayFast.packedGroup 6 0x1bfc3c682430b8e00046dc8237206a15fa2bbc243047a171c3d084450a7e15dc26244c38f2a0c0411e84c30a7e000435b842507510c063658301089e111426384cb00021b4427186b700151b463a18001046a14e43b8857e8d9700042a3844528865bd234bc22d041913d62a793fc89cf16acaff8f92889f1a5c22784ca8603172c2e485410a8e1114a2184cb1c263c7c18080111a39002e211800a897f0764014400d846e12fc2c14003ab2e104a000c5cf0b9617342e48001001a000c7868ee91c26139c29a84c50d260c1478f44e7800200342e785cb0b92000c77485cd1e1a38b421ec4c5098e1e54004c23d0a7d000e0008003001210f42738845098a131c3c782370b05139e21e800109ce1314000843d09ce1094006869309ea17342e486cb1e29139e273800300121164229845b21f63dec30a851d119a4542365c5cd0b9234dc59584df1d7115ce3a185828ae31314263878f2bf113fe2bd857d0f1e581221ec4e7001a00242e785cd0b923b8421e8eef0d9a151c77641df83be55ea21ec00d0006000427385c90b9e26ac63d85cd1dc215242e685c90b9e3b845ea81510a8e10f477644e7801a000427385cf0b96172476b8eff144611141fc8d6309eb13fc1d444e7801a10d62e685c91ded00362a58541000600242e585cd0a9a003478881fb17d21b34789954d190e054421e400d8a82000400485cd086a003427a44358f7a139a006c001001a10d4280856da1d6127489345018922124c87a44358002000c2b8400d8a9a15040008003001200342d98501086a15b42b8d3bb08be3f1424a912a8adb000400190fb08b213142a7c69327a11406004800d0002173477e8efb0d96153c22985008a9f131469b8693163a137c77c45018006002422c845b108a43ec4668f7a89eb3af475f86cd1d55139e2d98d9b159510d624e8517093e124429191271f663fc4572912087f313149fe8535089e08dc03b858285ff358c26240778e8e1d2c30740658d264ff2000c0770a820002024cd391d9900060008003001217240329151009243ec24e851d1d5d0126032800305fe0004001806522a200242e484a11d5e4fdc29080492009019622f842300ee172421a80010012139c03284f50b9e172475185cb1d82120c03b8001084600242e385350a0215e427f8eaf07520fe428e84cb1ffe3cf47df822f01fe514c02f8f7480cb173c2e48ea30b963b042a785350a0213fc757806507f214740208ffe8a9f172427aceaf0a2e14748a044e78012108c0008077086a173c2e48ea30b963b042408f3721ea172426485cb1d82171c86087591d961d0ca078ec70b920c146f8443580ee139c24e84a109ea117c05790552d4a19a479b8423086913d622f8fa689cf117c0008077084643d424f8fbf0cd25a94a198f3d086b171c27340778002108c00180090b9617342e484f500ee3ae4786848109063bdc2a7856d08be15c421a8fff21ea450424f850b0af204ec7df805b008200a4aea905d211217342e4867b1b4e3a541ea90d68ae317242e68ef7093a12842d485a70a263e9c6448f1921e2016cadd850b208e430474a83d520e915b60019151093a128487d82ffaa2a3f1203bc001000600242e6854b0a9a01dc70a8ebd17860ec42a782fe80ef15342a5800109ea000c00485cb0b9a01dc3e187bd0ada153c2b884e51e2115c62e686cd087a2fc22b6c5cb0b9a3bd4272c4810cf501de2a6854b0002000c2e6952b00ee3bec5ee8b1d0762044c2b94077800217b4131952b0a9a152c00180090b9a153c2728b2f191a137c2d48f1b22a2195c03b44e58b961734366843d17d213945f8454f8a420fe422f915089eb000400485cf0b9617342e48edf1dc210fc7728ed30d9a3b9c3de84e58e861dca21fc5cd0b92173c2a58ee0887b0ec417f44358a2e117c87a43f98a46148487a42ff8efe087c1138779110107d607f84ca800310d4001800907f215b442284e5001a000441286530cae0bfc2e685c91dee2c7477d8d0b0a9a07d45ee42ff8ada139432b8653108a003441285cd0b9210f47078b2b05fe345221ec56d108a15c42c285cd0bd215342d985b50e06153c03b86cd1a362fc40fac075076615ca03bc223043e089c2e68c8d17de34640a880c303ea01d4aa5400d8b9e17342e48ee10a9616cc7698ee50d9a3b9a000c00900060fe42b684e508ca117c42285cf0b9a00048788f6f221618540188055087e1f2442c842f093e3eec176942a8003002400183f90ada211424084e508ca117c2b884350846172c2e385cd0d5210f4000886f10d61f8c44784f509fa145c28d8005001a049c0998f371ebe3f9c83a811300ee01e40ce86d10c9e197c2f485528da30a6c2328f5f0c1e196c368872f203e0a8c84e46d18cb60a4c14a855106525baa21ed0e50da23d92000c5cf0b9a10f421f85ef000201543ee8f5e89cb21142e785cd222a4514272846121f6185428b87dd09ea000442e44e5a28a211488a85cf0b9a119c7bd84e500aa13d442ed6b3087d2116229845b08b23dec87d91450da300c430a87dc87f310d400180090b9e172c2e385cd0b923adc76f8f0d03f617ac2a5854d1e222fa436686d31e26395caa68c8702a20fe478784df165203fc0d484cb08b611646758f3f200a04d440b43f9886a17342e5800903f61724786854b1e221b3478986d11d6e) (ReplayFast.packedGroup 6 0x151ca69800d20961ba20cbc0010012173c2e585c91dd21b440ea85cf0b92002450b85cb1dd23a8c280803f0c0650cc2b6403f80ee002c2c0400d8f7e065a004c001007e1c940068009032f1eec3744009800200fc392819700121db43e2418f831e154a004c009007e0004b03876b1f15065e004803f0f861ef42f484e52c0d00260f1803f032e07ec2e585c90b9a3c341c787870f0a11142a4800917e6143423c41fb832e00fc3c380010d8e1dfc2e5821f044e1de42e685c903c63c34222854909962fcc07f90b702262cca0f1c197007e1ef4387800d0dd200020cbc03f032e172c2e685c91e1a1f0478841978a8200fc00085cb0b921c94790400d807e1e1c3c280010d8e1ae435b800d032e1f043de818f0f0a1dfc2e5821f0ef217347898f1103c63f4c2e685cb071e1c7c1ce956b1ce9078e2e585cd080e0fc464393c91d25065e2e4800d0b9600fc3c2878700021adc2e6818f1e1900360f1800d007e1e0c3c380010d6e065cb34861b0afe08ac11b84cb043e1de42e685c90ed61114aa08ef71e32322474a8b2b0b52202a0f1c00d007e1e0c3c380010d6e065c2bf8237099617342e484451d71003601f87830f0e000435b800d0f861ef47c54197807e00043b6877d043e1de42e685c9032e078c2e281fb0e4a1f120fdcf191dee1b1c3df8f170de2102c6ac87c911fa21546a383b1073a2fac3648e7683c717a401f400d898a00349fe4197807e000435b87870f0a063e22280098012132a01fc00106020bfc35b803f088a10f201fc1fb007e172c2e48eff0906000417f86b70c1a0f7418081fb007e1b1c10f87790b923abc1fc879d0d2612f426084e31e063fac1168197031e4fac26f8e7117c22c842a3808b1e0a04741d0943903c617146408b45029e39421fcc6b30d72171c2e48db928465b0c31142ff860210d417f83a907f2120430787070aee113a17fc4250846108417f443583f600fc2e585c91dfd0f762e581fb0b920f7401f8efe87bb0c041ee84ff0a6a15c21eec30107ba08dc26085770f1a14dc2bf43dd86020f743c7844509950f762e3800106020f74227800a87bb1adc2bf82350472138c6dc430183f600fc21a41fb8a8207ec2c2803f00021b1c3bf877d0b961de42e68ef50b663bf43ad88f90a9a152c4728bdd1df60ec438c41fb8a8200fc0fd952b007e0f741808e1487bb173458e43018bda08acb07803f046208bc00085c70b9a137c77c86931b8a36e422393fc807f172c2e683010a5600fcaa683dd190e15e42d9952b14f2137c64586930d950f7618083dd0a56000436386cb0f1e153c2f6822b04ce1d2cb07857f0d6e0ea23a5c77f0b96087c11387790b9a1c7cadc8be88e3f172c2e683b117d11b2e180852b0b9a153c2f6952b045e132c22c86a51585153e01f8771000100fe2e6803f060214ac2e58f131152323c1ee80010d8e1dfc10f82270ef215345f8848d82a20ec4a7c403f80020f7438786e90d661ad42958301007e22a424685790b4e153c454877f0b8e1de42e687a12846103c62f8c5709fb5afc27ac39d11f22394b89448d80020f7438786e90d661adc35a86a7073e1bc41a085cb0b8e17342a787a11e763ccc09984fd112620cc19183fb1e6901161ce8b70807f00041ee870f0dd2182429583010b96173475b84f527ee005c022803f08a6123467584c516521a4c26f8f0e89eb172c18085cd1d6e00041ee870f0dd21acc35a85c70d961a4c3d082431e6e13d4b52849f1e591b2eb7a80008af31734636452b87ba1c3c18080010b9617342e48f0d0a5615e43658c890dff1ba4368c6b50d6e186a365c5cd0b923c642e385ab1e7a5bd43498db90dd115e6180852b07ba1c3c00090350b8a1bc42e485cd0b8e102cb7a86931b72356479a452b860200043b885cb0b9217347868743145a171c29584811d721b2c64485a921ae15e4b3486d08af3435c2e585c90b9a3c343a1850b0af20f94368c3ef1d291b2e3a181d510421adcade860f075208441178231193a132a295d3f50d6e13fa1eec6cb0b920c042e683dd17d6154429543dd86021b2c29585cb0b92173478680010dfe32241ee8e5902aa1b4478c88212b7a3cbc38f46d18b9a1b2c2e48301000214ac1ee8e5908021d443658301000214ac1ee86ef0a9e171c79a8db887bb17342e48a2d0b963c34363877d0b8e088c10f87790dce1b8c78c83a90da21d2ca118e950f9223cc47e884110aa0f74a2c831b071e0eb41cd8d151cee378c1c3828d00ed1f263af85a71d711d2e3808e771d720e6c2d3915b08251b462e685c91e3228b42e58f0d1ab210146d286d10e9d1c7e2e685c9145a172c78685c70e8637946f187a11cee1c7c1ca8fdc8dff05440f0819d0b9a172451685cb1e1a1df42e38223043e1de437f8f190e8637943738e5902ea0e947978fdd0e3e1e82365c3010d960002381d5ff2ce91bfe36384c28da30b4468b94228d9715342e585cd0a963c445f788a91d7a32342d481510d9616cc2f68fff045656f40bd46cb8b9a32345f786c70efa088c10f87791e3a130e20384e68603130c18085410b9617242a38f20860317242e583010986150422280ff1666152400086c70efe172c10f82270ef217245f986cb1cf60e8408990b68d971c3c3638feb0d6e14343769413071e0ed485b80751a39130e18084c30aee14dc26183010aee)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2b0242ec2e1006a0444b64484186260bf4420484586220bf455e484186222b2204cc03d04e20262419c6ab0645207e99d849f23d9202e01a86130c3e2f4a3eec32f0d021eec35247c9873a2a2a067c6130222033a3e0c2e501a11e9e3c287950d491dfe1ea8d2e890b12149fe477d83025074b3847798d2634ea3b6c0ff00c91d76385946e8eab11140fa474b86da0d9ca09447985de11e238fc88b09f51bfe9b4852326990efe38083be8db707241fd81f88437166410d44098812504a368c6090ddd1b2e6288c52863b0c7497e462d8baa56ca2b4c5370e1912de2d4973e843b11ac39d81cd11da15a4453821d10fe12da311d62907ca1d2437745ff84c208422e3c17f101d16de2db8bfb178e13445ea45b797ae2f122bcc58908d615a22bbc70507160e3419483d08ad31794ae885688adb0a8c153871a8a9f1d24b8a454389ba1d52280d015023d13de3d3876089cb18b4a4286a484430fd4110448995f22cda180cdbb1b823b4210cc9430051080610081ab179508061d383b1173d04d604a82012a561f043c2813504c60862100c201026a098c2f4854b012a119410c87950d4a0f5a10cc03b02422c3c07d821907120e341e894ef02ce00a210cc03b0272599c34594ef06c20e2a100d54d043208040ff959f09ed086604a83012b3e087c10c4301812a152c180836b07a10c860998320860302542a581350602239c10585e908ca0254aa68263161e048424486a50d0630f4a9444898f2a35ac1c5430184161184131848909fd04d613181350bda082c272854b012a11841e788df06021c4c27f4301810602542a5854109ca00ec0a4954d0a020c0446f8542860333cc5b08cf70052059c180454385fa37dc6f68df51bd62e3c36687ab193514ae1828e668a0305c45068a03141e276c4a182550f4a20f227fc4ff23c6479c24891e489ff13fc9928495264513fe24f85fe89cb098c09a85ed0416372a09ac5410bd21f0c3c5954d04c6174404184e5026a066c12381ff09ef123436c44e5846e045c10943d787ae35b467d40cf893e454c06744c18c06196a25ec6070cb51236305867a891335346e5848889071c041c44385864e0e12240d5c1041911e67f7828681a300cc0f580d088ab0e6c5c1444f881a08c411c90bf08aa40c4822844f05be1044697909b07d60f541f78d2b20e6306c1b08473998a1fc222ad0bf046208e417482ed208a113c7d2845520e6334c7cf90ff1fca08341aa81eb186a10441af909a88ab3e94163840d046208e420783d50592373c40f837710ee426c22a944f1fca08340f58c3688ab0b1c15e82bf1eba10ec87c4337881a103c1b08336889f3354163442d98d63ad42d28eae841f44e421680570d3e1e6c3c486a5041e113c7bb803d04fa0acc817845500b6417c17794291a7911561198789048a1e6c89c842d00ae1a7c352820f1f8204840888f9d1561083e216846d000e015c89c879b048a1e24119823b0d4a1a7c17681211f82083c86c811103d629fa227c42d000e00bc23c8073089e015c89c879b048a1e2411985d30bae1a94091869f055a044c58b892d125e01e459a87d90f8e11cc241442d885a11947bb442d89ee44e42728fc10222115487b8035097a10b443187ed091a0b9486c442d88aa43dc2728fc1006a12f4465842d0c2a12048ac94b9289a130227bc2452272139411981211f82044422a90f7006a12f4120879705360ad415f82c1071642cc7bb847900f2389c3f1861510c64564216872709023922272c45521ee12f489c84651eee11e40188113296e405414d84812cda01e225ed139093e12f47e04463808e09f222ad14922524eec22a9111227212b412282330bae3f0424a812108c62bfc7bb44e385d209f2261c26d013a1f1a240c48122b20dc4a5c84c1a00214648a144bf89b6364225ec5d30bae1244a1d9128891b0334b64809f20be02e48944483a29244a2240c5230a2e451c80044798baa175c02980551b09113e097812d21165ad48a144478ee247da21fc4db1bf910d63d583a70eba5162205c7a9223108861cb831d0dee1cdc9f28839108208821fcc5870db65744477439f8b2223ba180cccd060233fc39a86d50b223052180ccf506021fe41cf43ddac52074ca40821100825a621cfccf5199a59440c08255074a06b2180c4eb0302225c29887772ca233341d285db2e1e1ff460688b50db6553467c42ff91462262111c15504ae06b210fc26101be084a0cbd4d30d49002612895388003173c00080090b96065c2e685411dbd07ee61e947c80030bfc1808197000207ecaa686fe83f70bfc0cb8009000207ec3de87430bda08ac2bf86b70a8233c20fdc19700120004363877d0b9e088c10f87790b9a07ea180c1970012150c21f42ff832e002400086c70efa173c111821f0ef217342da85b303f715042a68ee718f23b4c2618bd082f716cc0bd41978b92173c004819718f607ec00041dd83ba12fa113c03909ed07ee2e685c90b9e3b84363877f043e089c3bc85470a923b5c776848d17a9065e2e785c90012172c77481970b6e3bbc2c285cd1dc20004363877f0efa1de42a385491dda0e7c5ea875b11f2239438c838f0742504c7374197832e4eec0cb81e3aa2608520cbc0010012173c2e585c91dd21b440ea8a170b9a3b842e381971d4600fc38382130462098458a84df1dd6) (ReplayFast.packedGroup 6 0x148c907820b24ed203667e8a270a8228c42a68951168a286c013801b084610944b8817302a220345fd8ce91471203667e854d12a225c412589332ce6108c2128a470b86077c4fd83fb03922032629c423084a314c51c81df17f616d44fd8a4712e20fec0e4824f1019342e2a28172901b33f45a28a1b138603e42e78a270a9a15044a88a31101a3e4a629ccfd168a286c513841f084610942358d0b26e524ce67e8b45143624cc26980250036108c2128d1b1a2a4e5c23584991472314c90a4d1b99fa2d1450d893309a6009420f801b08464dc42358a390b6a25c407280c32401345667e8a270c1a009c00d85170a3215342a08a3109d628e45fd863d0dd205cc9414cfd944e1834012841f003610945218cfd141a2f54523954d12e2345449980e509be030c90a9201206a346628b921a9a2b2f545238bfb147228345218a270842108c2128d371436134423593971a1713ac2a08a3099fb290c51380250036283424687bd17f65534a958a3912e20394499858f0186137c90b44f188461094ad54439887213c4a314cfb8c22205267bc2571e11322630989490c3a536a0aec40302b9243e21084231911158e3d785629207240c4874cf5860a24f261ec421084a1bd461e4cf18846109446196790e6a26cc0ef89bc99d70244a6b4cd5875e505a5f8c421084a1bd437b8bf099a726fc183892a99a317342e58a2a97e7108c2128bf2999b108421289dd1fd6284a5f4c421084a2fa2481cc35128920ce48189c28fb71bdc3ed88330e3133160ef89fc987b1bdc61e4cc3884210944d88feb137532fe2108425130e3fac4bd4cb98842109437a86f717ad327e6cc890e993728ac7f589e2991f162c2d08a06991b1edc3d58a409917093c3da8d5e8d6326fc1828a3c82671ac40994c8981fe1332643cb450cf531fe24c935898f70c1c40284dd168a282a63cc0270042009400d821898db11aca164c5f84761e82417c38f29a2239c191c701070d04ce09983d5064620bca3447f583be170a365c6cb0fe91d063d4874098af1a244da4c538b6a03924bfd48712fd30f64f58feb14650686306860b0c0e1084212817d034214fc2af418984c2009c012860b003656ecb14963505b2062406f81772a0921f62c4887c986b10842118d368ae7108c2128572986310842624bd58ea212325a2c42108462d122ccc59917aa25ca605c09508cd2fee2d98bd097e7252c0ef894097e327947f58a2c97df3fac4ed4beb88d628425f4c91f1fd6249a5f0cbe1147e1ecc5214be18f5a1ebc51e4bdd8846287451d8a412cc6283a5eacbd514812f5e4af8feb12d12f562c68a3a97a3108c2129084979713742698a168b332f2c2cc85a514692f2e4b6858b12d52f165e285ab0b4a288a5e2c9670b3a25b25e1d223021a46c25dfd59f01c916d62da8b1c973f0fec3b044bd883e1084233855109792e0e17680e6845b08d4116821096ff2dfc18882fd122d2dfe489830312ed2d563298466968b1a4c2624b31ab3e59cc456c8ad12212c760ea960e95cb169c2c78a3a897312e448a82f7122d12e618584b8843f259c10f8a2315ca59cc492830b166219e44cf4ae5843e288c2bcd54d0919087e2bc821f03aa28840e989f1163a267c5728a290cf22ca6512830513712b961f88b288af3087c0ea8a2103a627c411b81c715ca288c2bc892501be2cbe4cf8b1d85ee26e22bcc7b704ba1cec58e8a1109ae15e45014b1d8842108c266869316392cae508966314052b96595967301be2894186899e843f2b945118b2f043e2494acf8b1c9663567c2464b2f95ca288c597860b1662289433f80df166f0c5c4924b31804a006c5bf867901cd2bfea4c874506d21dca572cae5139a2cd44a38b2f166e2d544f893f92932277c5988aff0f6e2d1257fd5bb0e8a182c57f4b458d8e1b9c5138bbf16892d56b078a2116aa2dc62c48a0296ab1edcb078a210e76073457289cd166a251c59b825716c2172ca8b88b111421f5caae8b550352249407889b896c31084212817f03022c8a5aac421084603bc2668a1108d6280a5a2c31b064a1f6c4ef4b37843e2caa59ac25f02d6084210fc60b043e1a02598cb2f15ca27341cd89df064a016c1f04b2f84260984595cb2b1249120e192848296570c0c4dc4b29883e108c2c591f7269a4d5c24c8a029647277c7f58a1e963b289418389b895ff1dcc17587bb0cfd2b961a08ae504be588a572c341004e006c0bb901504292b7692d92610aae497a46cc73511b21e9436688a12e592b360e78167042116c637a83b12cba16c438c4943928633e2565cdb7282e30c2365c4070d951fd63658c510fe92b261888b0695830fc40fe4a798ede1da43d0489991322a3a4caca9712eb0c0c6614943981a505c67f492f8f765a9a496c1c90b460fdc063800891fb4dfc9418519274d23de1f8876091bb16242d1859b18fd23362d282512aa5232e2d0859b1a25229e66883051971228e33286670f4122661818cbe9127505c533488d8daa2232448c6b70ddd223e2018a82911b1674205400d8d6e0032444cc8316aa055c5d44887ab820984123812101aa4fa2442d349094647ca441ccb11806505c65b448582021212440c6e10c1d21fe72f84dd15b921de59183111a1d21ce5668b0890df127c01a842e90d70db48474869807606ec0bb48678f7e065a42fc2fd0622)) (q (ReplayFast.packedGroup 6 0xbc6178892106160c5c4cd867914150bc60788573046e2fec210842305e2131c5e5892b099e248a178c1890f6203c45e885850ae6071c5fd860d0c16181c12783ef05e20524848892b06160c5cb72867914790bc61f782f1004a03c400d8425104203945e885850ae6071c5fd81890c160f7c1fb892b125a3a8448a83af12261a1e33c886c87ef107c21280c329790f7e0c4860d0dda0f7c4e9854312350f7e1d38fab2e1624aa178c0f10ae6071c5fd81891446280c49287af07de150a133c541140908762a08a128343107c211842526ea4e0423584eb142505c620f8423084a4dd49cf851924f103c610e80f10f7a009400d8421084655340d085ed2a5608bc13380e5098e0bc40b8896712ca24442c7846b09a64e620b8c59702e2249450880c309a6485a0b8c3ef0b2e0624306860b0c0e05c40fb855f09e225120fbc7b103ed0bc60c487b1004e0084012801b1406258c10c859307de07de1d886ae834303c4aa6821d031216141fb86870342282c4b18b4513fe26d434680f9039a1cec2e580270042009400d8421084a1ec412783ef05e228147f5854513b63df410c41a187ee1614078954d043a06844e0895b168a26dc47688ab10125b0433c899283430fdc2c280f12a9a08740c481a112de32e45a289650d1a1ec447841a18d0e0fdc2c280f1043a07342e581890f62093c1f78803168a05c41788a1311da1a3407c88ab11e2203c40488550de607dc6a3854d03410bc63d881cd0e76172c37a88ef1156212c42388c705e20f7a0b8c3ef049e06243d881cd084210947f5854502e2104c4298807109607dc47681511289200e3d8842108464f0c69b8a190d1a23c437a8541145d1a1e1fb8585043a1cec2e58189144a280c21f8b45142223b442589b90d1a1ec446343f78b0a08740c4842108461eb41fb843f10061a1434384c5142110fe0c48421084a10fa401ca030842108c4788a111a6e2cda1fbc1890f5a1614078954d043a1cec2e58421084610941fb89631972200c46388f110962594477843d12d1200e21084230d0a1a1c26289648bbb480468c92148b131eb4210842518ae231c223c6f50dee2fbc50243f78d364f0c1fb869b27810fde21084231a6e0fbc1278585043a06241fb80bd02b6200c39f88a1109e23b44778d47073a33321fbc0f104d206243d6821d0ba2108c2108d370d3616143058607060a2c3c09085dd048629e44db86f30d0e23c210ec833144203c433c89a3168a285421084232a9a25ac1fb8a072e2216a406384472416107c21291f10a2e47d2078c0f1043a162433c89a290fb0be44de458985ee26f210ec0f1043a1b6ca7688b1114221f44768b450b1121f636d8189084210945018901140a3fac4ed839d1d4219e41f6899a8db7161c5b84589831228444808ccd073a19e475083ed133908760788a0903121ec45a28a17043a1a344df44cd89d6512221fc6f50dee2c8a13cc41f0842302a078cbe10312108421286db01e2280c5048a0b18ae281c49089010b92161c39d945704f22812078c1890842109421f8a25147a28dc4e08931120217240e680f109ba096c51793c51fd622f44f385c70a92253a21fc87d087e25c466981cd0e76172c5f081890842108c2c484db0bbe22f445c89ab118e1a1434484cd1372245c077890104b6330c4dd85c70a9224f24d5c6f50dee330c1838be890fb2f8443e8687043a25c64de8307125121f651e8a371382133c43e46db986a10fc36d89710d0e1a344e0497197c20874419ca37060a26f2406c421084a1bd437b8c9a8db7173c5f08189084210945018a091416315c50389010b0e135439d8a05258209e67f588b104f2276a10ec6db0b12133c10e46db83122fc4a3a8a22887f2f840c48a11142e286450a89ff0b92240426d85870e7633342ef86f71172231c34489b68313108c513880d147e28342cd8da1087e1b6c52184db258222c445988a111b606244fd897109ee20ca0c4c6db091a109421181df1472203451f8a0d0db6290c26d8a270b364b04458887b087e368468a85d7121e03fc0d4818892e3203451f8a0d0db6290c26d8a270b364b0445888a1087e368421183f11067291c4d58a3911da30d450d46db887e36844068a3f144e28342cd8421084610944128a1b099e1b6c51c81df104227ec52387a92d1a22cc46d88f68db7203451f8a0d084236844128a1b099e289c2cd94ed116221ec419443f9b4228344068a3f0842108c63685bd147210fc4129663143510fe4b88c6d1472072c4e186db101a28fc1288da1144e28342cd8a4317c2136c21f88051162055c43d8adf0352243c68ac833143531b64e186db12e2203451f8a27141a166c211842503be15cc0e38c6d17c252ec0044c6d93f6270c4068a3f12e209446d08a27141a166c21088251436133ca5d95889387283436d860b0c1a181c4b880c72dd219e4521830513851b6e4068a3f12e209446d08a27141a166c2108423084a291c2e2942f091a22c4459882511421cfc50d8c6d1472077cb0789fb045608dc36d80bd024133f6902921d0a2e488a674c423084a160c807857a98a7107c21293790a464e9a518d2830a2e49a2406c80d141924ce2108423084a49dc93e84ad24e5203667e8b451436289c3068423084a24ccb398c530a8228c440685b52a9a28e4374846b09d64e5c9d0849f12a3) (q (ReplayFast.packedGroup 6 0x1b3c131950502d6251c1d8836b266104d65a28a1104c6109421181df1442165439a85cb004226e434688c311e6325c202899f01be1534a828135023d056e078800913e21d44212842303be28842ca8025003607842e183f709ce0394b398c8b144903c600489f103121e943a884250846077c5108595144616ec10f85631166236c2038c9680130f640ad81cd01e20f7c00489670b6a28842ca860b0cf62d143bd8a1087bf056c0c487a507b2073451185a114460e7e47b94e511f508962d084912e9e5a320e6c18902b60f642d383df039a08945f887a5044a5afc27a89e4839b062400480f102b60f641ef84ef0b6a0e7c2d386cd0f4a1cdc37a86f703990e7e2d386cd0f4a5afc47c88e52e260e7442689e30a8a0e7c4f044ef8b4e1e9465c84fd12bd0f7e1ec815b0b4e0624366860d00121ba4013841f0036109427784f7163a531c0b9854d07bd13de2a184ef084210947f583d902b6169c0c487a50e6e03c42ba85b512d2173427b88c30d0a108421184c512ca1a344ad457589de10842128feb07b2056c2d381890d9a1e9400480270b8a33a42a9818d044a5afc51688f911ca59241c783af281a262c04b8ddc8a8713bc0ad818901e232e42da822517e113be1ba83d902b6169c0c486cd0f4a1cdc00484ef0dea073640681cd0aea150caa145758c1611ac6438ccc89df10842128feb02b606241ec8009091a33442d387a50e6e2d142778a1509ee230c34689bc89ef1e9447996be89df169c36687a5073e284c478868d13750e7e2d38737073d0f660c4815b0f4a1cdc210842507b213bc2da8a03140e1b342c884f71fd628141cfc39f0a872284479875a89ef280c0ad83d909de06242da8a0713b61bdc0d98a050a8a16443d28c7907425c4c47188db2d7d13be078896287bf03c40c4815b12da08944b343d98312056c501822514110bfe1d09738844b1cdc12e8ac08367133417f839e82b700245078009084210940d98feb146603c44b98189145207f40ad8a3b120223bc2758a41114a226cb2e83d882b7002451480f112e607f4210842503663fac51985cd02b6062461e85b509de290450e87af09ed07f62c28b1d15c906ce078800912e628a40d98a410b6a283c572800901e225cc0d98a410b6a28ec0c48a2902b627ac0fe8a1d141e30f447688a5113608920fec5cb187a10842118425168a271452283df0f5a231c44e84cd087a28ca0d9c00901e225cc0ad8189187a28a421084230b921ebc2a18a3b0b0e240451981b31162230c34281fd098a28720fec587120228cc0d981fd1161150e0c487af0b920024078897302b630f458e84ef0b0a287450784f7899e177c45888c30d1a2712277c00901e225cc211842520061e3c61843df8d1a1a2450e8b451489089626682f083fb22844768a0e8367178c12b854912a5056e21184250e661cec8018a3a81e3078430680090dd20624013841f003610941d982250b8607f439b83fb02b6281c50180f118c623640b985451409056e0fe83fb0e6e00240f082250b860ecc30686e90312009400d81b314420f7c1fb84e701ca056cb398807144a23ec27b44e7884612349088b4517d50fde061848d2ce624921efc1fd07f606243d28a2304a235420d9c7a5083e108c21286cd27464ec49c4875f093214640d988fa83fb00240f082250b860ecc0c48c3d141e28ec39d83df14821ebc2b1873d11621a1445088ed143a243c0fe43df945228ec0f08027003610942a6817312a6054427782f18a8228ca112c2f10e6e08941f7800914520ecc0c481f707b315344a943b3876616b42d48a288767283c2d58a0285e308940048189084610941ec82f10f1a1e542c1857b0b0a0ecc1ef87d487b3108c21287830bd215ea178c22508461094178960f0b061e3c1d98585001206241ec83df817a243c3d8824f02b6559c4038c3d143a27142e7868d118d0f6624695e5023d0ece0f0860d00121ba40c48025083e006c210842301ca0ecc2468b4507b2249449a89230d9a482c9b78499093e4e721ecc009091a2d1406185850392183400486e903120fbcb3a880711f60f6451487a5173d0f66211841f084210948868a1d09a6482c90a851724010ece0e480090312009c01080250036283c50189210f4a0fec366824d09ce153410c42f1844a08ac2f682f10472174c2ba87a100222dfa178c421084a08d429f8239046e08942e980090312182c33d9673055e16142ba80bd0f421a1417887b1049e056cb2c8807187a28cc2e688c685e300240c48a0f140628143d286cd0b9a0f62112c1e100121714674960f0f1a1ccc0fe8421046a109429f83f70aa507f61f781c90012062407881fd1446290449585a90f4a1b3438141fd83921ebc12885431aa224d2078c1891412283c501825103f900260c480f117a21614112800907be0ecc17843df817a093c1f783af1ba9002611282f101e22f442c28573038e2fec0c485c7017a1ec41f7800907be262a2e3c2f101e20ece3ea8572844b0bc40788bd10b0a15cc11b842510422fec0c4896d12c6259c1d9822512ae0f7e04a89ac8767108421184cf098e2592112c7af0bbe22d445e88e50f5e32e40e383f7126e095c1ef83b3044a1c6478486c70a36314a1fbc2372ab10f7e2e48421084a2d3c2e38bd685e30bc421280f1104224441ef831712dd0f7e185867912b1) (ReplayFast.packedGroup 6 0xde426789ef142a248c0b88491240a06842a486792e22074c13083dd15fe17fa0b8cbd1026a01145a28379099e285400489ef01e603c4013801b084610949cf817102ba13ac40c822514250de609a8b4517a203cc0788009004e006c4fb8a35142e13d4278817102ba28b440c82258a9258a40b940f381e216142cd858f01e62f4451a41cd8a32082c93d415d883e108c2129375273e145c9d14045808a03c4306841f084610949b8939702ba14449ce90352731057620f8423084a4dc428b93968217108c9ce404581e200240c4860d004e107c00d8423084a011408581df17f616d437489fd0d9a4dfc9d3851902b64a0a085c045026a2d1407881890c1a042c374814d0d9a0574012801b039a59cc5df41cd883e10942e1820b11f9057620f84e70765053651d846b1439042e0048135008a2d140a680f10c1a042c2dc821d039a19e481a846b12d605744d1421d8b7207e609a8025003619e407541cd826a2d142dc896501e2183433c9035133a057606383b2829b27d423589ee821703cc012801b026a59cc078959f01ca0fdc3a287c3168a1dcc085846b09d60872085c1350cf2009430582d9087d03ce09a80f10b0a16a4598404581e201142c281cd17a207f2022c0f1001206242118425008a077c4fb87af0bbe22cc39f80f3104215cc4b081c704a2042c24c95d303f220144a085190a4615244f984112c9d042e2128009104206243d785df116621e409a8679084a108c0ef89611332031c25440f3831200242128423008a077c4fb87af0bbe22cc46d80f119d227f439986cd0eb5011609a8b45021604d400484f5008a27bc50a80f30b7a16ec08ad5bb004a182c33c82d881e706243d780f10c1a107c07986e9143a1b3439a8225271103ce00489ef026a18343a287bb01e61bb43b940f38cf226740ae896503a62cd2022c1890f5e177c45a88e51076042c09a800908d620344fa80f313c604540a6896b008a1d143dd87730d8e0e7438c40458312203407880451475053600489f501e20f7c0c4411593c600244fa8189101a1ebc078860d004e107c21285bd0b7658a418d833b27fe0e741bc816b0e320a84363898907821222079c00908d627d408580f10312053427b80f30b7a13bc2dd40f383121ebc2ef88b70fde24a443e89a301e6096c00489f5026a03c43068025083e006c1ef896b01ca030c08a92050cf201cc28b86e917850f7e40681d3166a0f7a27bc00913ea03c40c4860d09ee13bc37485bb14761b349d544f783122034078841f084216f44b5809308ce4dec31b8517299d13be3a2880d2e660f7e1ef89d0829b11ac2108425031220343d785df116a23940858135083e05344948093274a119c2de86370cae13bc38d414d88d60c0c4de410b826a00245a2810b128a11ac5f9410b831204d45a284f501e2053427b846b0216333227bc421084a30ec4f144f5946a11ac50b414d83120e8437b81350d3603c4004841f084210943d785df2c7a4b247ca9637116a053441d88e50fb6444c38c856d105a184428d85230f9a11bc9b6413581e200240c48423084a04d44fc81df146e13dc5f08a3d09ea35cc2c7841f0842108c212843d1432133c23593710bbe53342a144f5826a13dc51e8425084600244fc81df146e108427a8a2f087a286426794028a8710842128feb13ce1bdc2a4894f02fe0e84a45871889eb06240788135001227e4212842303be28dc2c784f509ee28f42a1841f0ac24e04af793848ac306240788135001227e4212842303be28dc2c784f509ee28f42a186f503a6183427e86ed0dd252649fc86431032279c0c3951f073a494a2a1c6f5084a108c0ef8a370d9a1b4c52289d50e8a5ccc4f384cd112e22c4a7644fd884610949d08491274d13de2bc84f581e204d42128423001227e40ef8a370b1e06244b781cb09ea28f427b8a1908d615046b98a2f0aca229444d854d2cba253a27bc135084a108c00489f903be30d44b78025083e006c211842501ca24c406184f71ae6480c9078491242913de2108423084a10f227ac135084a108c00489f903be28dc4b781cb01e2163c0c48025083e006c2ec87af299616f4458887b1382561c50c8c3501ca24c41fb80c3240a146463d44ef83120e3c1d383af11ce263c4bc818d1bb9139e24c937e8767107c21285dc83fb0ecc2d381fd12e510fe07895bb17a225ac2d494d50312183420f84230dda190c62289e3073a4f648f543f7883e108c212939f2702126490e415b8a9a05ca09ac189026a1bd437b8305198504d62118425026a077c0ad4135861a0c1409a899287bf0e9c86f413583121eb409a848d00121ac426d80f1039a177c45a88e5060a22c42e48751082a108c21283df0e2e1c6431f869d0c72104446183f726c64d5c2b086ad0cc2243430043f78c1a108c212903526b24d942b089bc87bf062407883050da62aec13889ae87b34d3428b9362843f1e343b941cd8b36163c51a4135891a04d40adc009060a26ca09ac13502b656ec175962082b70c1418b81cd122e056c08f41cd826a0baca418025003603944d6815b812a2aea09ac60b0cfd03c659480f1145219e459740f1801227c4078843f03121e940ad8bd512ce04d4492830b133e0bb40c48423084a00244f881df144203c421f87a50c1a1d44374815b17aa2d14508846b12ce04d449284d3273a)))) (q (q (ReplayFast.packedGroup 6 0x26442ce839e826b1edc12a84d50bce22cc46d84650f6e0024085898513220fc42ce8760822b151c004410b8f7220c2077c39b075a25ea072c4b901ca03ba079c659058503be1cd83ad074a25ec13889c681cb002425c80d1071e0eb41d280e50f7e03bc1388d7b123503be489831713190396004854b0a8e03941388b7e81cb0024380860d084a25e44e989c9139e273432c92bd07f21cc44ae89d110421bba068c39b01a2039448f8303136103961cd80d1071e0eb44bd80090042181c14c89b1060a279c32a973081a30e941d680d101ca25e448d80f1001103961c783ad01de0392078c65904f103be0048325090608d413880250c160b641f040e587a6056a068c3a5075a0f4c41b815b06060c2c1388992817f152c00440b18e020e2a022c7a92a2d00260c480bf076203940228963008a280c00480f12c520c6c05f80d1031202c407980bf033a03bc30680270842109461d833a81e700240788745008a5ccc4ed40b184ae1ebc37b817f01610026022800913d90396022800913da009c05f819d003607840b980d104ae06243d780ef008a107c2108423084a077c50185bd02a2167c942926d0aa6145c7f5893f13b50346077815c817f03bc02280090312009c0108025082a107c00d8423084a27b4501890b1412053410c81df0db6152450280f30dea042c490825b0bc622d444d8895022a14c44b185bd01ca060c0c29381243a00d406080bf0f9e1f1c3f4885926c610bc06886150a4d042e010801b008a009c01282190a9203cc50280ef1412053436d810b022a22d4a764115808a00244f681d301e2062437a80ef1412053436d87af14061834212889b112a239426689db27f21bb44e586d326ca1c641a785268217008400d8045004e009410c8093020e06242a48a050dea03cc0778a09029a1b6c3d78425084600244f681df083e10844b185bd0ac64e449c091ad116a015447f88e50c2a184c38b40ef8a8203c4022954d01e603bc4ff854d008a258c50180270042009400d821902e6054449940ef81e20534022954d12c6072c0798a0517f633440c480270042009400d8421084634dc263892101de09342a68219030213ca079c04501e6280a078c045141e053409a81890d9a1e9408a85cf01e2183437480450842109439a8d8f021605c447984b5088e230a0b8c421271d05760228a0882b753bc4be8325105d05360228009084610944f681df140d045602284210846109408a843d13fd045609a80450312045409a80f10c1a1ba40228425274e03ce07993ca826b011450140f1808a280c09a8171008a062408a813501e21834374815b02ba10940a693b082bb002421184250b322f14662414d81e204d40ae860d0dd20734256815b00120624013841f0036108c2128511298e05cc0fe89ef03be05320fec421083e1094a6381bd08462d1426280110979056e30686e9004e107c00d842503fa0874288815b298d0876013801b084a4ec428f815b251107f6013801b084a147428b852302b64a120e6c421084a073428e8517272107362108425044904d6078815d0c1a1ba42108423084a073409a81fd04c617b43c384c5043a12b4112d3930a224e5210ec04513fd07f60228a09008a07345078135163a057430686e90312108421184250b3a4e549d884ad029a2d1469b843d1ae607e62708920829b05342758a14839b03cc0e6414d943a285c6668a13029a15244a241cd82ba000430686e9008a06242108423084a283c2dd8a070f4a1b3439a81cd09d628147f5843d0a8a276c4ff8c790dee0e842578bce839b000402281890842108c2129393095a27fc5a2843d0a9a282c5028c790b122274b2e40f1808a0024211842501e201140c481150c1a1ba4022841f0842108c212936f270a073427589ff087a28120e6c045140d05c60228009084610943fa89ec82bb183437480450312107c211815d022a4dda0aec0450012108c21280f10c1a1ba42128423026a4e84022815d140e13ac133415d8c1a1ba42118135084a4e8428885bb02b9053637b82fe826b01140c481158d9a283a079c0450012108c21280f183be27b2022c00903121834013841f00361084211842501e204d40228b4501e61ba408a814d03be16d44fe89ef0d9a4dbc24884fd0a9a14640b9927a829b03c409a80450c1a03cc37481fd022a05c40c48423084a170c0a681f9093e08749d081cd2425087621184250a2e25420fcc41f084610949b993770d9a28ec27582f0829b03cc0788135008a18343748b450312182c20f8491092a0534366920905da1a020b8c025083e006c211947102ba59ccacf849101ca481208ac0f101e607f430686e9026a01145a280090312107c211842503f2077c2dd8bdd02ba1b34248938881e704d40228b450012108c21280f302e207e40ef81150b7907e64fb84cf13dd068624f821c82e303cc02280f10c1a108c21281710342127c0fc920f206a087628b921283f355340fc41a18846107c0b8842526e6553407980f10c1a009c00d903526ee146c0ad926682e30114aa68bfb01e604d45a280f10c1a009c20f801b084210942488495043a47f49019035095a482450a851b09d646e46858a1281e703cc0228135004a107c00d842328e205c4aa6967301ca4844248920482e32f44022841f084651c407981350f762d1407880091796) (q (ReplayFast.packedGroup 6 0x240b243a980120ea20d1c00903450fde004861887bf002436c43dd8012260a1edc0092ccd0f4e004965287670024ac9405f8012017a1c2c0092ae50df600494f486f30024a6943378012514210bc009042d03b600480ec866300249f4431d80124f9a184c00927d500a6004802885ff002430742f58faa02ea178c12d0d56212216cc2c70726091a142c78f0d4909e611c8c5e84a31eac1cf422584a20892133c2510e81086624f885c83b3095c10c415d83ae05720c8c191070901fe0ec807e84b71a54242424d82720cda000c00120ad08963d48d50843b1c1462a42198b360f6a0fec3a505e907ee1d88ffc83f3162c5c541df8e0a24120e6c5a91ab5072e0e78d64838f1ec49ff40ff81fe4ff20d9c3eb07220c720d8c0012199067e24c8035204d062639b859508d655720c2c6f90365060e004826502d2564cb3380d5023905c63b287750ec5057619883e8829b002485280db2b8104d600481fa822b1c7439287a080b30154310829f00b103e627084db154d03c637e863481df00dc5ff40e5880231da068c5930b56167c79140b190822a1a03ac5830afa1d0c2e24027804e10041ff8c84804f39542038c4c804b343460894171a25006e43b831706262a4a004c00900ea006c18289ae803701d400d8025060a264a012c0750d3609c455d40218c2a10c200dc30d00e900261a08009004e006c08a80250b0a152c2a88177004202c45168a1f01de055407c40b18042006c004802501621544013834102ee152c212842303be034420f8421030203c44fb8a23026a1224397846700e601d406887b501c904d6306969081f30344004841f084a49f4928872b146103c60108009022a00942a8858500ea03bc078950f258100860048115004a02c42a8854b0aaa161403a894d01de4b04459873f004103c6068841f0842592c07895c8816300242a58115068201d40688009004e006c21280b1145a28d42a88a2302ee25340aa84eb24a649f4397869f250d02c60128585022a0d0403a80d100121834013860b083e181c00d8421084a15440bb80ef01e2119c03980b1062e251c2af894b120613ac49993370e56314a078c3410012006c32c827e81df01d4210842309aa138448180f101de249469b8a1081e3284c61a892681df01d43d980d104ae06040aa93ee804b04540128425084615ec3c1960f045617b45e88b1d084215c40ef834100ea1834013801b02f21bbc07780f109aa28444b28a01143903c630683410dde006c013817914462904500896c81df18341a086ef01a23144779936114461b5452040258682002430680270c16181c00d80250a9615440bb80f101de28b450f855f1456161c0aa927e81e301d407881f9141103c603a84df09b624aa077c01b004e0d04004855102ee152c068841f084203bc511894714421b6c058933900e62cf2077c07501a203bc2758a3512961ecc05f40ef883e10949bc93a50a3e49f2012c0090aa210842118d37068203440048027083e006c21281770a96009407784670e4e1cbc24440ef80360d0404a827e804b108c5118b2b144100864a380210036009c012821912962fcc077893704a212da077c0750d361094410848c817f06040aa8cf6816301d43d980d12b1e2eb40aa8b6080eb01d405f81830012152c05880d10c1a009ca7f84b901de0f0c19d8be7168a1e3c33c8ce90b762f74a0b8c8f115a3a8468383f108022722077c0090f7e1964306827117ce1e5433c86ef0e6102fe9e1800901e201d605880d1001201d407c80bf13ce0454077854b145e253c51e818704ae06c43fc88392cc20a144e040bf8012045432980bf01de00243df86a50d0a034417e8309029a26c44df89bb132605fcb2585c90f6e1be433c87f919e2271207cc0090aa202c403a898d12f603e4a54815c81f303440048421104a26044bb85cf01f20454077854b130e24e44c581810df2592c12b89850ff21ff444b87d7116a13340e3942f131215cc4c840758012154403980b101a2002408a854b02ba01d461a81351432253c4f38a2f144a28f473c86f904ae282c267859b0bc222d441d829f06f901d60b8894f00ea24c20b8c07302690576004841f08422d544c640e587d64072058c00901620ef400d83b904fd02c60728b7f00120394a7780b1296e2c3a072c00901e24f0c004870101de05740b880e5030702540b840e58012039430680210cf20264377417180121954884415d80121c04072860b00361f2c140415b8b420e7a068c0d102b6057404a80ef026a33d44a7415d801215440688c9e82b70344077814d92720bf449e40ef8aa20022068c0090a96034407783a5135e0c1409a89d481cb1efc32a873081a303bc09a814d01ca03441cd89e681cb0e6c4f240d1829a04540728c3502b6095c0728c3501a20e6c4ec89dd13be27ac1f8873709aa1674aa9415b84ae0344212839b13b227744f089df09aa067c95e89e31042257a0a6c0e501de04d40048c3501a20674212837502b619640a6948904aa0eb44c68cbf12fa262c4c284d5033e4af44c4882112ad05360ad80090cb205320adc0ef026a00241c78701021612320a6cc8d075a03440ce897f12fa262c4c888cb073d04d6004841f08422d52077c0e501a206741c78009075a0e942a58c35012a5224077897d131625e438087b7026a2634329810b130a) (ReplayFast.packedGroup 6 0x1c41a081311f9a03bc8478f8281df07ac019809f229a04bc20e80710b8e0d0402880ef056240e413582e52da903be0288033013e4534097841d28ce440ca6286130932105c42c886301de1f1c3f6887512a90da60388341057e0ce6174827a8513004c03885c70682434c7f190e1083a04bc35c84f306720b9c7d180b92196027c03885c71fc6004c870886b1eb600bc35c834100ae2fe40278051054e09ac3e9881b05120dd419d80231c010ce600990e10d7201c41a0879104760f9c167cee30672006413f83bd0c85004e03885c70baa174c1b49155059e001c1aa84391f460b9c821826d00250b9e021834105ce0a02009c5d30baa01c42e3836922aa0b3c003835508723e8c869812f0d52107402b8611009e139c40984411eb600bc0288013014e401c865444180e20d0484744398ba6175403885c706d24554167800706aa434c09786a9083a015c308804f068200cc21c904304da027427388110fa6014422044e78ba6175c331857c8873174c2ea80710b8e0da48aa82cf000e0d541a0843921860ba402544398ba6175403885c706d24554167800706aa02e4865809f0066434c02b86110682042421c8441a11e3d6a21cc5d30baa01c42e3836922aa0b3c02b805110b61f3443187e310b2174c2ea80710b8e0da48aa82cf000e0d54869812f083a015c308804f06821f1c135839306fe0ab42784369854641c41aa8fd8859f0d0403882bf04fe00542e4804304f620ac2e394670b960b3c1aa90d31eb6430c7d190c70d52146c30a805508622164432888b09f2132420e85d30bae44f417490cb2086198c0538499172609b421c42cf868201c415f827f008609ec16e882b0b8e519c2e585d30bae3d247f48f890c2a44f41748ff31faa029c24c844080e30a8c03883410f22090411d879720da0b3c85e909906aa3f7c00385dd0716584487e83e6859f01c4151906d0d720d043cb8241059e2fe4141838b0676006419c82810f2208ec5dd42cf8b3201c415185e720d90a8e1a082a3069201c41a582cf000e157c10787272d250b3e80682cf08d90a8e038834105460d3484c90e10abe5b8c10743518abe0584107434394c2055466d42d1821a014c3098b531c4e126409842cf899a42f2151c07121323f8c266800681e30e44529407180e203c41a0879f0f221e2415184e7056a069413f42a380e208cc1a080f110560a8c120838f038a1e5c1c5872727c10a8e03880f10682104402395b50abe083c1b4838f0f2e09041c59455105617442e9901b20e20ddc2fa8f5b0466091408d8fa31572043432a8e4880e303c41a082d10506180415182cf068e0d441c780470f2e09041c5882b0f2208ec0389070859f0e3c07883410546011c300879704820b44141838b10561e4411d90e106864254038c1392c220f9c167802908b201c2151c38f0f2e0904168828307160d04078882b046607142f486071f06173c151860b87222d7a303c35306a23f8a2f4c23304820d04078882b071e07143cb82d105060e2c2f44601871e1e5c12082d105060e2c0788341105608cc13d95a9038a17a632c93e085a30d0407882d106a60d447f185dd20350b46078834120721774168900c81e3001c1a9834f01e22fe487040f1800e0d4c07882d1869e4382078c007068a0d3c1a08283071e17a4838879704820e2c3cd879104761ae4377833b067200641f3828104fe0b4424282c308b603c22f4c6ed0d7241c22f3c7271031178e1a6922e8b9f42f42e7900c8bbb0ad4a2645cf834e3e0a2e5c5cb006e00c47a445cb9fd200bc7b045c98baa175c31384508b8f133423645b58e5e40622d9c3af1ce516c6432969a8b3309041198727294e11940e241278baa174c093812f0a1245322cac6a70d521aaca5090868953097437a84a88b1b1cbc1e84563963e167459c455f8abe1614119823b0426158c80a457da27a432a2b1c5850476158c2af8b350af916261cd8e648ac7158c2e885d30af23b0476585911d5d15f62c296968af315e42ce85871d8915e675a858b1d5915d60c08cf68ae715c463b858b18dd15c62c685a51d89155e2ab85151d59157e2b185d30abe15b62b6859f149d15b6637858718d51596304867e8ac745242b18493092e43bc8a485630936124c9dd8fb68ac7158c88f84a127763ed2028c05300aa01422b1d0ed093a447a2b0c0151e95157e2e885d30abe3204638858f1921157e2e885d311aa073475745458dfa1bec20f45438b6654aa298c3f11d41149e01c95de852b53dcb0c829489fb1b8c17f44fb97ce1954b7e8378877f09543d890d086d3206409c93dd06d20efc0bb44f9825e146427c44f7980a0e3227ac75d079913ce39486ec89e3191cb47807a80e30904122807080d301b403444ef84be52d410644e78506527c3148bf88207040c01444cd857e513a264c12f09f5131e05589a4897b1e543c387308307058c0c144b98d3e044c03e87e311a212de32585ef0c9112d63158c9c895f13ac2d844a9874e2142004c00910cd12360048886890b0024440403f801200fa113c009044d120e004948e80ef002403b4481801213220eec00903b9111e0048480832f00240cb443f8012570221ec0091a1110be0048d16884b0024abf442380123792210c009181d107e0048dde827b002409e4415801227a2040c00901010fe60048d3282cb))) (q (ReplayFast.packedGroup 6 0x19e035806700ad0b1626884be8577148c42b946100410a96011817685470a8c15292890a3a49aa152c5110a2649c2151c87125190a261da83f884f74f8c6658069873a2b7a003c00700d109b600395de848f001c2934245800e12d208ac0070229090600388a28477001c53c4233800e1232107c0070e59071600385f0833f001c39c4161800e36fa0afc0071b71056600389d6827f001c388412f800e17ea093c0070cbd046e00389188217001c3604109800e04fa02fc00700bd03be00395ac819b001ca4f409d800e0cda03dc007281d01c600387a080af001c12340558caa042c37e843c809f590c2b94013a38e0acc8b3400f8c0a1aec1c68d492aad001e007809d000d003e04e9149002601c401b805700aa580443187ed009e0a6c213800f00f652dc6d1847105ba027c08880cc80f701c401b805700aa580443187ed009e0a6c0098071084e003c01e94b709c611c410c905280ab01c4027829b0026127c2489149296e3ed2027c071006e004c2af820f0ba2174c027809d00ae184cb00886f08621244a5f85230b76401c3b89132809f027442d87cd002601c402b804f0c2612aa009c0710026015438780ef226a52e4ac696b5227e01ec7fa40ef80aa1c3c007846500ae013c03880ef227e143c5fc90ab054a51e4467800710c214644a440ef80aa1c3c007846500e2004c3548a5d000d0156038800f08ca015c30985d10baa10cc7fa904f00a9028603182bb2aa101c61a880a1001e116c87390ef229243b425685d10bae01c40778eea80e343bc007845b21ce452487684ad014201c47d481090bae137426d8b17012a52da084c5d7001e3a94077c69f08ca015a038c00f0abe083c05e846500e20d5a050c00f0f361e24af2409d88ca003a03dc59514b901c60a4950280ab004c596913529725ad489f80b9210501461d78a62801f0144007846d008e09fc02a8013048a195ca838ab680ab003c2368051008e09fc2e885d50cb2154a007c05100aa004c12282410466071404e94a70ca6196413f8043023a003c56b8e53062a333a007c00f00aa01c42e785d50ba6014404e823304820714a53865904fe0064284865308be1224579807b034e145c7f440718baa174c028809d0466090402a81c5294e196413f80190a12194c22f800f00262e84038807b0911027600780550141014602a82410ba21754119809d00a207142a94051813a157c10785d10ba60144a53409d813a0d943c480550abe083cac68797001e1e443628731008e17442e986590c9e09f424185ba813b003c3cb80550f121cc42af820f0cb252dca81407ba29a3fec8798f71226a069c2918b5080a305ac2de400f801e015c02a8013048a08cc028859928aa195c0918ab680e3004c2ea85d317422e942758ba280a3003c02b805506e21662019c3af02bd003e02a8637000e11b4019855f041e003c0b0909e801f015431b846d000e00cc03894b9001e52b4879400f801e0a9c31b8007034e0144017807b0fbe1fcc009855f041e17442e9812f02b2078445d407180aa18dc003846d0066157c162820e806708cc12081c5001e013ca5c85d10baa00dc30980711eae3dc415285190066154a038c037046609040e2804f0ba2175402882a70aa61c3ca3c88cf0fc2218403d8417034e1464857405580aa157c2ac820e80ab03bc14d82bf000e0ac41c9810900ae184c01b8427009e171c02a8051013a148c09394c505a25284a5f946d0c1212ec899811b20d1015614d838f1f06148c02a8f830c26004c03886ab0bc619c452e40558d5204bc3098037009e0274009843100aa52c452e885910c6222c3fb84f92816092c3be4109a95a0422098c54f05fd042607782bf00ae013c1588393000e0a6c2e387910476174c2eb85cb1ec20144084835f04e241dc1f2812d227a43b408d959d2091046e20d826b014e11e2084d0151ec2091400982330ba6175c08d8fa9021a44f456c8ad521da11ac56940ef8b8e52dc2af9503041d02e630a85e2813b0a8408440718baa174c7a991551ee1015602e826b025e013c20c85d30bae25246448859123a197444587c70992026c23a848f1ed500ce38795f10861004e1518013006652e4b5a90948067004c03882a30abe083c0199095210e41c44358f5300aa015c5fc809d02c241da04ec2a7009e01c42e382a31fb200bc098405580e2171c1518fd9005e04bc20e8341057e519c13d827f20ee0b7400a80430b923e6483d81eb00aa0274174903c813b174c2eb84c30fca44f40cf90808067004c03885c706821e4411d85d30bae0a2405c83e7006620ac15f946704f609fc2e582dd002a005c00c80430b920cf4771911d0c1240348a68fcd20d23e0c881841900aa123c09781eb098644cc3f2819e80671e4411d80b907ce004c16794ad000e00cc220805700e2171c077914d20d23e0c88194c5083a04bc136809d00a254b420b42cf8f2208ec05c83e700260d0407790151f9903be03883410d720b3a05cc289002601c42e38341046608ec173820d06d2015c003804f01de21ac5fc8339053602e47a28fbd005e0d447d481318c261464084c91d082d02e61228071046621ac173811b000e015c05c855f041e04c47b88f6b013e10e43e087ed10c60b1430981088873157c1078499058b05847b04131800e07ac172810d05d229a2077c2e7058a) (q (ReplayFast.packedGroup 6 0x13ca12dd2ad256612c49584233878202bc16e83c3065e1a943e184a704ea0af408f95310eda1eec3c18107001a0d7c05a83e106da0dac1c7869b05360b7c1f992cd000203acb1d83372d4e026c32e823304b609ac190812922fa462c8c2826f231904a61358053005e01e43ec87e311a204a497892cf083634d2094d3f1005e014c135861f0bee234c32282f30be604a43e3432184d648fc9189241247209be30f86ab0c22106c23e425ba53645dc912929d005e18442299117252d08ce16f846708a2171429a9571034a10140278af30bf211c497441ef80a607bc01780790fc6218c468823325f6504497542338c3e11c4322861125d907be91f8471246d069694a9177244a4a749489299006207ba05ac66b1c02567405a94990d0102be00680af09760b0a057cf9d015e0af408f419da3020b848b340af9f3a52b416e83c3065e09d4a9880ff06be016c15e8aa3015e119c075963b10da1324054860309e2048c228826906a1046e1af836b082a2e6422840af85ba0f84009c30d0d31003616e81a5015e0b74a3d82b1015e0b748508013033a0032009c23305620acc12d80af05ba12e4ad4828105c20b9400b8e010b0215f4237400d85060b1c137800d00260cdc30486650705004e12d82dd056202bc85082b30236160400982e125ca4b8c2be84188027096c0578283002646dc22081a70641003613782dd056202bc850825b09da046c2c0800d05c24b94971871509f62a7a006c25b05620b7405790a102361604006826f85ba08cc15880af21420acc12d82df05ca09bc276811b0b0246cc8b181a708df13bc556426f85ca0b7c16e82b1015e4284159825b04de046c2c091b322c6475c8ec81a708331c54190caad0aa22a7a137c2e505be0b7411982b1015e428414d825b02d60d94556811b0b02475c8e691d904de1aac1908715153e1efc380873086430b7c17291d723b2184416e90a10d365aa48ea83b1083218742378a9f11921efc39888bf0cba10ba16bc111021a467a119c0af05ae08ca0f7c1ef05750b5e16b80af091a0c8425cc0af04b60b74ad48281002e3804158858108220a0c1638013236e069c5568551065e2a7c22086ed09ce1bc2219c11323e50c8606280c705ee29aa16bc2dd015e4284246832104b60ac416e811b0b0213ec3ee8669001a0b8496f849525b9046e700866b05ae007405a86810866046a190c2dd21420ac403e819d8ce6015602a87dc823719cc70082d7003a02d408d93f90c620a62006c4fb056202bc54f82dd065e1a943c2825b0506004c22084ed06ce46dc0d38aad2ad6003203ec30b0a1d003627d8341053647e400991f302262bb40ce84b900fa11043ec8367001a04948ee91f5073a0c82220c44123f116062c082df05ca473a12dc0af05ba096ca3d455da46e48f424b92388707199c08a86e884fb0a0c163810b0706090417f425ba95a0b7402180af01ce405407490a109f61f7412d801d096a0a6454f848d00b6404c15982b105060b1c2338aa129e22ab4a0985350e9615741b2820904fa0b7c278448d8616123213ec66f0b2a069c13e4595a5ae12248bf852902262c0213ed18b0e2a4632057c2dd015e069615a8629034a09f22c0d1e105c24b422bed181034e48d22aec70b0332067c1e940af85ba5d6c04a80af023d0d4629a80750b7902be9dd8043202a016c1588095135a30fc057810708ce5aa4319806f14aa0bfc33286690cce03fca78854128261c2c3a5853506ca0f4c2c180d50b7a13c4264837d0aba155c2b9835126ce17e42164573a3422bcc2164557a68e4d3492c855726950d46309875306a2216491a8add0b62496a2aed31d091210b2278c55d09e24d222afc031057502be16e80af056a5d6a2acc167023914a696c92d3092e4b52057c2df05ba5d6c04a811f187e26b480a805b0a5213ec19786a50f0a1e0c3dd87c307ce4eec80a84fb00b6010c158809505ba119cb548289071202bc06a80a306ce0d9432092cd29e219bc29a95710b76101402794c70a464ba2294c2dd2eb6025408f93bb05ba5d6c04a811f29ba010c80a805b056226b461f82df05060b1c23396a90c66295417f86690cce03fc1f394f10a8214ec29a854704820a242c187c50ede0354264864111ba4ba4977849125e9149e3c687830e61101620284031909143e202888e89e700c402984f289f314d4a78432b865600a2279c0791c4e1f642f78fb0861f11c41878afa89e315749ae849726a9139e3b5815e89930c3480b44c3a8f612fe32b90a089773e7404a8ff6896b180c30280090fb912ae3098bd288e3014c30f82ad0062184c238448f888a154a246c2f7157911e630f84758c2642b4437433b80320cea238c8150c8a0be4744446d8a8e1142235c0530c3e14a20dbc1b70382015a220c71523f510e6066829888671e3c1bc96d1157d08ce16e947a832b04e40144039881e0e2c11e8195187e2c3c01c8232886310c42198a5102ae2922219c15102aa29b2218ca5b15ae053c53b4427ae3a354a034cf6700d2350a20ec1dd0afd0fe621781a901390486118824302410e4e5d1839b1c510cee085833a86e301dc2c0436982421f540a383da86af075c0144351834e0aa453a4339825e58ea19bc2710d0104761ed811c862b08bcac242e7881e063402b42d18e9e1432167c3b71bb901ae36685ab02e1) (ReplayFast.packedGroup 6 0x339c68685311a250bde852943528960bda249c4a1092612748ff44f389923b04757859318e1132646e856c898f119c1228aa08977007422844b98b5a304a237c3a308dd07ee38381fa827b36d499c849f23d5042609e802902120fda13dd3e304f512d600382d28963305c1ce8c08895b161c649448d87160e341af83d088d70cc418e83ce86df0a9c235433f8c0a1ba2053c663014e12b419f836e88fb103c17f80e702165d5a238cb5d074e2daa13dc27b08df0ebc56f444199c20e74694419983321c2c192838c887709940b294d6886755dc3b682612a61106633980ed05ad1016073838887d3039cab54383a6fe551c9344351810655a2197d64d1692055c5c4416d82be1baa0b2c16d02c90c86120867e861f0104263430b8e920fa217dc49124210be60cf80ea816b007405a42f7800e1142179c16129250b969dd82d285c3565435242df8f7606a435242858f060a1216ccc8311122f8a16bc0e700e10b4e23385471a750b3660c8b6d1a52348c4578cfe852f01c406680e7052d09be54e86cd153509ae28f82a284cf0a8c29194c684b7051c01440f1874a03c2121ca5b07362b9a119c62d0e0e0bfa113ca771642505c59341fb889618d20f7c257111906c65938ad7164a2b9c1108af4834b158c2c3858b164d068e0278ea083371464291921e825346e48e085172379039e384870505fd038ea1b84dd1f8d02d6011819a815b50dc56d40ab83525cda04fc2310486048a03ec25f0419015601a84aa805f10bc3984013836a06e402b400180020b74006d75b28f5000616e8013005e0154000863b098656a40ce4001805e000400682dd2bae0b0a02ad015005f004c16e827500aa00bc31d84c304c215640ce402f8026000400682c3012a0b7413a80551f3a025c043843f09f60cbc352845b0f0a18d40558e01005e567202ac2dd013e130c00980550002068c04f8657001a0b74891826100fa18ec13a812307b6064416e86590cae0004264942b2776028c1868e7e81474c4c98b8491263101f6000809f0cae0b7426482df0822016ca15845f00f9027e000800d0586025424682dd04ea039c8098f9d013e13ec1978a9f0d4a1e2c230800d00020b0c04b809500262ab403984f10412067c0be81fa813f003400082c308c2000400682c3012a0b7413a805b012e404c16f848d1f3a027c03ed2d525a6124496b407991d6154a02ac27500260b74102816700f252b402a801302ce082c000800d05860254043822709e2123202ac01302ce081416e827500aa01e631d84c307b6048a02ac01327760b7c0b3816b0416000400682c3012a021c1138415015a3e74246809f0a51000600682dd057e0af4000804b00aa0a0400b8e0100f1015680a8001857a0afc00981e106d60db41af80b5000252b400680e300aa04a2000c2dd04ea004c03e800103a2039a000d3bb05ba0f0c197807d1f3a09d415e82bf0002039c0d2801d01461a9425a84670f16114429e819e834b004c16e827500fa1234809820909e104a68bd92ab253e489c2af92b68003003416e80b500fa0f041da8275057a0afc16f80e71b86007405480010362066c08dc53d08cd000600682dd078602d403e829b057e0af41b5836d06be3e74246827501ce0b7c8098a9f071e004c1248209034a157416f869b0136000408d830b0251046e8c49183093a461a03ec2bd057e004c16e80d504c255dc03e8c3f135a048c25a80fd27760af415f811b08cd01f616e83c3016a004c1af836b076a09d415e82bf0d0621b42b28603135a098406a82dd065e00342ff93bb03de08cc0d8805705b20b7c2278f5900fa436a119c24307b608ec2b4814683df08fc184870d047506c602b82d9089e418403e8f4e816b0b741af80b4833b42945ef413188ce14d42a9407981c608cc02ac19d04b60b84971807d25b500be169813080570724133401385ba00ac26182dd005618ecb7b82dd005618ec08f802b04ea196432b82bf05360b7431d81b12a62016c07586832906004c22f82dd099218ec006802f05ee01548cd919d0922467a02ac0a90992041c16e95592246015498981a7132e496202ac053006201e43ec93f1050e0c342f78e21188612cc166402fa5564ab424892ae80270b74009402b85ba00bcaeb8055005e0a6c16e804b001a4054140801700563804071819d046612340f782f9295e096e8fc807d23e107be02980790fb24fc417b8a6b0876031c8fc40e385be0b948e191d722c601f48e940af85ae47ca03ec30f05f611c202ac0950a0200be00680af005e0b0c04a809700fa0154055c581013f2ab427d83b1153d015601780af05ba19ac02a833680fb003401782c3012a385a017c0af04ea0a6c00682dd071e0f0c1b583c106da0d7c15e80b5013e06c454f8aad04aa01f401780ab01c506c655190a4813f0b7400680af06be0f0c05a82bd06da0f041b5838f053607bc54f8aad04aa01f4074802f84661a6c16e87dd0cd206740d8825b04d600bc02980790fb24fc404f82e105de17dc8fc409fa3a24b7404f812884d70b5c2194233a5260b848e3407d85ba01f433987dc83df0b74057835f07860cbc05a82bd06da0dac34d82750536041c08f86a52a621e0c3e187bb0eda08ccb1d96a7295a07ba12dd263246a49941778cfa83df003423384510b8a14d4ab884f10ae6155c12d81ef05de))))) (q (q (q (ReplayFast.packedGroup 6 0x8f405a81088057019c015814504ca01ec0488c65031a103ca83811f01f603f402081c680cf051403d802b0122019c13280012a0e03ec07e831502ca01a43df8655014a0b0a03dc0010baa019c03d85c7196a0e9c650802b031a103c0158265028a5a2c049835129b2067c0b2407b80021754033802b19460e74b6d406780ce195c0c485d50b8e000465a806700f600aa0c4c02b0baa00042a6818880cf00ac0a281990122019c16141c787660be2033c02b04ca0514a838c3f023e019c07d843b28c90666015831b0baa000417087c3031332c42ea8001196e171c65a81450056099404985492ab20d4461f8cad01f60c54254843b076615ca052c6a500ce2afa015c5d5000202940c4802b0cae2eda015c1890cae175400081c719460624015864d0331071e00085d516b2029465a8255031218dc0bf83bf038e01cc47487ff035a0524a1e8cab033a55d460141a7ab8e06ac5c24189805604ae00087bb0b610296329814500561eec3528691087900ae01586572eb500e617781f2805702943d3803905060b1c0c48145000208cc04a828d051630fc08f89ad199202f480a8043064e58c419483250d0210cc14485e706f219a40cf8cdd049204ac01582930b8a0dc410d804f2356069c93f42938762173c6d7402b970216040154233807208cc08f96a7052908ce01c96a72aad029601c8283058e029404a8c3f023e26b4b53833905310296b53829280730514b9887a7031205142ea800116b232dc65a82550762029466e8cb1110600e41728ca28313194c296800882bb1efc27e86a482b708cc0384145828a0a0c163815b04ca019c0ae82b705720eec4d68285087224bc0ac415d828a056c2f8814502b617bc18d96a680cf0a0c1638063135a019a0adc145076a00040ad87bb02ba0ae42d8415d828a0ed40ad815d03120b7a1dac2690f8615041a883b5056e0ae4abb811f277607a21dac283058e53dcaa882850199056e0a2815b056205760a283d10f7e194c35286911ad60a5408f415b82b6051415c82b7023e0ed4b548f6282b70e3c2ea8001110609840a296a729ed054e3df83b9078613920a2c14502b60c6c32b815b028a0c6c326815d02a600041e58199814a066218dc093013e09941a8968b06361eec14293bb098d0c6e3b68d4b2abe2a64a994153828a056c1c785d500020f141e082df196a01ee2ea8001194e18dc33980930a9a517c210809f196232a403d825d099e12040a98cac828b051432b815b02ba0c6c2ea8001196e32d400085d51942153465884a90a9232b218dc38f0baa00041db83c1194632dc65a85d500020c6a0a2c15b07ea05140488500828b0fd40ae815b0baa000465083cb0baa000465b82852d16024c2a680bd00b605144d68cb104ba0f9c20a43f582ba056c2ea8001076e0f046518cb70baa000465a815b071e0c6e2a68cb104ba0b967d78caa82bb15440adc15b0cae05720ccc40f0f7610620aec15d0b1a056a0aec15b02ba195c0c4ccdf081e06a43dd85e882bb1754000815d076a32dc1dc8cb50f4a2d640c487c30a8232ac65686cd156a12bc60188a9195d062600085d502ba0ed45ac8255196e0ee465a815b0c6e0e3c658888304c211746548ca7099e4bcc0a983f1195a0664652415d82b6195c66f415b82b60fec172815b02ba14042ea800107720ed465a8b59196e300c55a8caa82bb056c21a8500828b175400082612abe32a408f8c3f050a1e9c09180db00b65bb41c683db194e0c6c0ae8145194a400c1fa8caf031257eca13443582b60b94130811f187e1e9c09180db071a0c9c1ed42e582b60b941fdc11f05be4052172c15b071e1754000811f135a0a1405e805b05ca0924134826107ce105480a8043078654c43b6812a843736c461685991b52165410d412b800214b409581970f4610d46c38db1185a59646bb422587f6089221acacb086a36346198d971afa0fbc9794435a82e308c6128c2107e24bca20accb71962300c65287ab2cad0b960ad811f013e30fc4d6955f0246067c07e82e5202a0d7c20a836b028e5a9ca5684670a6a1142172c12301fa557c08f83cf0f7e0b920adc5dd02b60b7c04a83d083b3100421a415b83b202542ee83d10baa000465b8285071e056c3e182e082b732c4a0b815b2e66300a0ecc09503b104ae5c085ab025507661e780010baa2d64651817f00e60e3c2ea80010f7e076435286931951076600085d50a9632c4655964b0ffa22d40ec8ca68be318a42f7c26529ed17a632684188bcf035406d80288bc752dc08f402b970e2dd40158b468bbb1efc35285d7800202922eac29b2eb5171e3df80010ca616c605286a485cb0b94352412b8b62171c09545d3a8e64b322e8c50308cd173e6ca84cf1b15172e3a180708b93591c0d645c796ee133c5bc45b1970e16845bb45ab970e0fc45ba4599ab8a36c20b7c16702de00a22cac7b10f5636da2c0cb87080e2d1a2bec18104ae54440a887771db515ce6ab9417183915b61d783ad1709056e6588ca7194a1ea40ad4569acfa116c31a44fd8d1e1a4427e84bc8ac70a0c149855f858e03321b7c61106dd15769bd94712409100e19683330791084611a80bb066105360a6821087db0fb42018c5a8973168425c455987da100c624453d881e0cc4014805702820e3203fc02920aa01fa294c02320a914663d4951a8a1f) (q (ReplayFast.packedGroup 6 0x198c20d87570c220f5417842cd9516583454a42598d4e0964144c31105fa542212cc24f05424df49408a5d2759093e95d92cb14ba48aa0f9c5c509e20aac08483f2834700ac08c84650f4e0f3c066803d296611ac2464199849e169c64c41538286093c640411988c219d401580cd08ca1e9c01e95292966026421295d50916046446f82df0dc6002208cc4ff01bb211444c40d7903e4caa066c017287d022e2b68bb680d30a54955406190be0182031d3612692148c92e406195260c0c660405da64a4944291933c805700ac33c805d04d215041a8806119ba1a4c69d80631ec6047a031c02b00ba018466e8693050a09a41a896730f86022c03180df01ae170c03f819680c70174134806119ba0254b39808b00561a4c14283510f860abc07d9529032e04d403f85c280c3017413483512ce600ac326845d08ca047c06f85c30056017408f80dd187e027c134841f00ee01a202ec05d019a1c0403183f502a6018408f8c3f071a140c7b14061819a1efc0a986a500ba1c0403183f50056018404581991ad6035c08c81170a79066602e80cd0e021efc03183f50d4a2c3c6b5838c82a7194c06640f786620e22066c199023e0334015867500ba018c0e183e8819b30ac03183f500ba103c01587d5161e1e9c33c82852a520e241c6813501ee03343d1838f08c2054c1f281a283e3128424e91f0834707cc1f981a3110a07c20f9c143051207c62e281a326b9075e01483db05e9072625282590bc9054e0f8815300cd068e25382cd031207cc0d181d703920bf425081f71c390b36209884f11b606247838c811d1e16b43b042ab80f64e6490b849926f501ee249807a84d70d9413f421b8a2a09ac9c241c985fa086c0eb81c91bc107c60f88942816b34441d88b62814b1a84351862908f9018e0cc8063016a2092031d68b0056017433a80e706fe029403182df0d720022052c02b0cea039c20786a10d46042c587841f0c520e2a031c02b00ba0fec194841f0c2e0c94193837f0cea039c33c83f50d362c3c08f8135032e0e2c3d1806301160f4c1ed836509c60d9c17a8469014a0ebc0f882cd073e133c01982aa875f047c0158679052a4b44925932126324c7c8f08611075e086624f8523085657cc10c40a58516029498c931f23c211d41d7c46126250aae155935e873f0ebc1d68bd8859b0eb45fe40a5859a100c0f884b9073e177c05288b10e6e21ec67295af19790e7e20184cf073e3392201cd2107622d9a1bfc05d06fe0ee41fdc3f52a52047a1c0d1a1055a4d9a1bfc05d0056103c1bf86a10d46042c133437f80ba0dfc1c0802b0cea039c1fa8577083e0de431a80b588b6047a052c0a501690fd60cc9560878b526c2c143bf874e0e945f242fb827a0bec25091e280bb00ac176956100b90ed61da8ba707222eca1dac39b074a38aa0b2c589178d01760b2805c876733646884385a3260a7c952405d80560bb402e433b858e0a7c7aa432da31e0a7c95042b7865a0f8a144c2950515017602e811e82830a74163405d88ca017415b814100560bac1428288828300ac175828507c60f9c0a0808307090ce68ca82ad26850c6e19d827e856f0adc02e42df8f7e1cc215bc02b05d20a143ea83e685274c7c156918e80bb00ac176811f2a52047c01582e9052659f416f805d00021a6c083902508b60adc14592a125a200e498a42b786320a5615b829486334a84150931e852704d4015428b85260a2a17dc13d26510b968f5849526650b86421894285bf00ac17687bf00ba1a9408f84fd2a510176015867900b90ae615c844307fe38d215cc44318c10ade17e840707de379a14ac2fd186e0fc46234293880e0fbc677428b96fa3062127c5a90b5a3c1a10dc21b03ae32cc12785ad2b9d0a264d683e680bb00ac176805c84cf193420f423389e2019e0338bc68457100c1f1405daac2017408f81c30a960f3a02ed68b00b9071e127800280bb558402e41a39a462d9c68688271825019e7658c71104e3aba001c7ab0005017602e838f00ce075c0f981c7104e068a10dc2fd1c3d07ce5b382fd1729075e62082fd1825071e68682fd1c0d068e70f82fd1a45017602e819985da00aa0c4c1431d41017608f809500ba059633c802a82a70bf461c8df519aa37da02cd35323424acc02c92e0828b531c13394e90545050e2ec963f028501762f181c300ba0f3a0a1c42d0b3a167c63b41098b42168cb4a40b58a32233412b8b4c814b1ea4a8c968c81231ea4ba785e480f71574a3882fa80cf00ac09a83c880bb0f241c781530e56178c32987bf0d4a151c34980010d36041c039808308b6022c23080670456098408c80090bb217143db807b00ba0244750854f1a8102462ec9641085a56dc0a1405d8f6e133cacc88b110f60174b2085a10b463d3462c405da7524e3490b92c726f61d5c02e8499054256bc18c407b80f602446ae8ea880f71edc12e807a812316842cd8edc80cf1efc35286930f3a00ac14283410f6e1c3c2ec8067016a04d40cb8091014a171435380692c864b1c9bd866d27524eac52e966305422eb45b240b58d4a019c04884cf014b1a94349879d00560a1409a819700d2068c6a0854f03ae0e143ea40918d4a00ac03386930f3a0a143db825d026a065c034804f00f7545c45a807b1a060bf46fd407b8ffa5834aa78bae80d323d403f40678f3a) (ReplayFast.packedGroup 6 0x3bc16183850cf219d4017815d07e20e6419186b90ddd0fc603c80ef02ba4054018438581de0e8a185ce6b07362f32022c7a92e9e011216dca9d07e22a32077c65300f303bc16d82c300f10b6e32b80ef00f301e446f408b8cae022a077c0ef061600c681182c300560a140188359027a13fc54b85850cd20b6c0008a850cf20ba454e83e707090e8e16181a28617016c077869b06164b5c7a0845c861703bc161902308ce00ac24780cc81df00ac35086a30cae1934077848106b2076c33a8679083e037409e850509fe161416d810b06160a7c54b8a9d070b14c4546429f87460a7c24f8384853f459414f91c4891b2a5c5338a9d044a2a32240c657296d076e32b81a281df1a8c350866b05fe0ba4ace80ef03b658b20f9c1f3254e0bbc96c44718586110a235ca9711262a72221c02b01b900c6015869b088600c4547423d99f233fc606822519c5084611e8210821f2acc1d88a4c81670a6ca5b4031816600c40879191101645e2018d16523c600c423591c48167465c08791ec80af02cc02b446b8c3e11aa237c10b02be0dca235d1ed0956478a0f9d329268646540f992a688bb4cec99292a5232607ce30981f280ab4d0c02a932e888729ec99d9325254a202c8f3443d9b0e35fc26b8aa68873046c2a9443586960d54921432b96760cac1f1439d86060e7465d40b5907e02d21d6c15f0dd101461d6805088670c0c66343a3a3220a7c951439987320e8cb43442b8856031c0628a76885731ac0608b00884b1f2454d4421805603a2101ca4b07622a6a003c203000d0b9617293388837039c1c343a3874a182a1ccc3a3075a0e645ce42fb875203fa09ec2fb027a4c9220cc4df09b62b6a209c3a909890346068859d0959100e71a83f11cc10d5e6a7835707c1094e7598b0119e62f0475587b104a50cee74383ef18ed0aee26f944685570ebc20383ef1d2101ee03d82ab06760aea1fec491093e066c8dd43f5a9922af20e6c1cd19010f6e2688ed686f7136c2688e4a86d346dc24a925a86cf4e9497a939902664c32072c0e51896101c72341c79c6639547288c4d0d961cdc2d281c681cb0ffc072433da68e4d2424a91f08677128c6b44235846a1a5a190c1dd0b05071619e8bf50389003ea5b800e8613133c6c942a38612116c29f421b86421a0a0fdc1fb01d905160a282a30a42086a17ec7990f161cc20ebc1d7114d090612087670cf9015630e8054801f003ca9441d78626075a16bc7b90e6106be3db81ae855f0abc1fe42cda73a126490d42bba402126c9b842afa86e2c2426b8ea484b338ec72284d51c8502b68148df9015906be0d782572e79075e17e8dc880d34df4034939a8357397c2678e4c83231b4433d413588de11c41d881aa8173130433f40a1881e1c0412040839c8a2b4c2708e42801f1184007403d8f721dca00fc40f05ad003e00f837b1b460ba405883db0106116c01e800f024207d405c854b083202843348f8b227a10bc3dc85ca81430dec00f84ff04b2104cb3e8119053a028205cc01f06f6368c17480b1026a0cec1ed845b03ea0484587803d017219a47c59055227a008c1668ac50832168c0c888df01ce101420a836526ba485c0f5927e83234c648f381eb02e6494205cc37b09fe075c12c88df0322100c1e940a187ea4082034c4992431003e00f800f07720dec6d180b10a960f6c562872f0e4615a409a8121013a106a007c3cf06be0dac435845b003e00f40588b0f01421f545ef837b1b460ba41f0833b07b607d415d82690a820abc1b480fb001e141c82a82cd0cf6180caab8069023202e45a1828b00c502e668282a100c648640f5928080d30cec0348b4305160d9c05c869f269d01a668280b900d20a849a7920703d649ba05cc491093e477c8dd921302a202e215dcac517be0cec2d1840f0832106c15d867701ce105219dc33b06262e6a15dd35d242e4dec93f93ab05764c3220dcf8b021217141554419958a156c18984cf1a01046608c91cb09324b0a20ac1a90475104e38083d288071c24aab43fd960e3a8c26c8ec687f7362407c8d86857707ac15d40a189820284073848c87eb0c1465d839b16b50f9638e8725048219ea1edc1a927a10ebe62e83f119090e866f583051d6100e698a931f26324a8496883190d3e00e21b3c3671a4d0e7e6398c6909aa31c21bdc01f07ad0d9e6878b69156a349219dcb9b05fa310a190c76b06410bd63ae855285970b2c411969a84b303ec17a424b8f4a0962115c24b04550bc61fe8558815700ac05542bb806e0aea007c6c3001d0b3e2d18570819f00d4067426b808e09aa0a0c14106750ade3a482b6831b063416742cd8f7a150a153c08f010e00a2136c2830abd068624881a084b30e8441e41d383a6188a115c1811a3d033e00080ce83e70a9c40a401f803e068e015947a82334aec95c84952391022e000808a803f0bb400f40cd86f6265204cc41f06f218d200fc02b01ba068c08c872b0056151c2a5845b08c21efc32986a5001203343498a911ad61e7433a8285085e1c3c1c7867900c200f4a9482e901320d7c1b58341077208ac026801f0d8a13a428481f303c208540ea858504da092412c89950d261a9c015869b06f6018c2f0824f116a225416682f108520d9c3ab84b706ff23249f88303050d0d9e987928105764eb2178d2e70a4a4dc49be937f2612))) (q (ReplayFast.packedGroup 6 0xd16579810d02510c6e176811f016209c4016811f071e152c2a08467086e2adc5308b4115860d0c37a81810a66227c40085da857710b49a8429f82ea2adc143834319b615ac5a0428796e62ada13cc01100e108ce20a876f053900b6174802c844751740868cfc83f7051418e832d051506260c48232839b06fc1e883c90e460e32016c2ed005906b61a2831c8337132418d81cc805b047c01641879be20c14763414badf23e2c2e28370805b00b41b6802d0e56190c37896930dda19dc3b3876b0d661adc0c3821508fa2b1c008846709ce09e40a5857f01c6132489b4187837e5aec24c4135a93650643028370819f5aa4233402d87b200b2029c51f0a3a4fea016c0cf053e055c233818719b621040948af3033648a4016810d00a6187c6ff87d927e20a1c17781350d3e0dbc23a92ec830f0ac4a204157837e159a067c467019e038c0a5c437071e111466d8ab701622b1c56182b102ae2ae40c3956f113e225c40088e1044629842a88b410da6052a067c1fb035a033a157c2af248e0d5498842af86920d2c94140cf88ce0e3c33d80cf0e9a1b2c1a982150f6e110480785bb14c2100c66d8ab702aa14d424941fb88ce06b41c794d5019e336c0fd8083042a1da41f8843301c70abc07182ba886710dc1c78449156e02c45638ac304e60ac421f815708662ae453081872ade505411141fb88ce10dc1c78ab701622b1c1588157157207ec2478ac283f707ec1f8448f891e061cab78551113e2984400822282af0eec1de8498819f119c057849d19b6055c0678ac7042a16147504157855e0aec26d8fc6819f10dc2228ab7158e2b0c0ab86d3168215442188a61236e4964931857d019d055e932936b26a247ec0ab80ce893b018c9b0930324ba0d3456b449b804e1b2c196814484af147492c41ad871e05240df944f2d7612645638a610a8e0ef412b8ac31572060437c81ad0ff2225ca3b447d84fe0f2c00a80e7003e2c6423e449989ea154a1ecc27101610ae641483d881070ae45dc84db0105124e5638a610aea2b0a117c237045e0832247cab915862d0456386f7030e14cc44b88b12b310e3600b8177066204e41c64481860a37da1f5c3eb08022ef215dc2bb162a13447e341038202040a041c08305722ee42708a70843f1e1410f447d89ee0f2a238cb91227911be28394930a524fd222ec26d090511062e2900f0865068624f8491034110ce0df807c885b31fc8fd442180421854b1942a595e6066c4699228802f005c1524419964e101c53b4403adf23e2c01941a18342483a1f8c53b0a6a112c362848287c7049c32d40ed81da1dca1ecc331071907ae94581eb244107ee3c781fa82db05b40f884a326910ece0b0949a874f4ed49c38517275d0e8e1ec9368873b2e348d2851323510e1672a858b1c9d0df620083eb1d210d762c3859d1cb90d4e201834788020fac74c41cd89920734279432d8e9e14341964345868a166c2cf8c4a868b313c2d48e42865b0f8c1f086bf21890c7637f9260863713cc2c785a919210bd626d963685d70bd41e742d199321644648415382a610b2154c0151c310a7e286874f28010a763c687950f32056a13dc6690c5d09be1688fce83e707cc04142038e2616f403d41f3883221fa02ad1eb00aa4ca2009c43f0025066e3c09383250e145c93741418b760512019c0770b0500c61018372800f001c2a880070062050407080330586066c0b4827e83370504018800700f301e427741298252066c6aa9208834716cc1d9416da3e247cc24e91f6806300cc1618031016719e40d14031800e15340b680330586001c059802b0f4e556c0188843084a11045cb84b10972137406185c5242d05b6019902308220a720a0c0330745042655780c3185902ce01595d9021200cc05982c3000e108433a82e10281042634d803302da108417580b3058607cc003802b01ba04242a6897508d505060158425073a05020b6c007084219e40b642679e8e4ee20afc15f06a60d1c922415fa4ca0d14983414188662a6a070c37d01c100ce32b8032815f02bc088811322cd00ce00394b70282068c18e827b0cf20384174864d083e0adc019815e82db15342e24141a96e001c015835903460c7435086a30cf20504133944d063605b42778dab065a33b45444267a96e068c33c83590056099ca2a80dd053e0184137835c84cf00ac0a086a30d4211bc133403380660a76154829d22f50df60b58078863b556c3828625083d0b86073955a82bf19d435186a10056153432685c508fa0b8409e842509622e5c06185a309ba485a09ad2e721464be2070c16b09dd01e607080d9063a5272003c0790a96057c161800700f21f0c3d3819711be5bfc09a42f397ca0e9c5d0424b80320bca003c15f049601e43e1800709fe1a9434886931522150425d8466800f057c03c87c300561a943ce86910d26150423384511ade098c003959e86bb4cf48f7849f2659092e238815f8cae194c03c815f11be1a843e1802b0c9a11f433a947a82bf194c0af4185961a2c045788ae316060614582415f80f21a843e1802b0c9a52dc0a0815f28f619e433a841f02c20d6423e80dd00c20a7c57c8a9b14962a745458255049505061ac81410a0a2a3a0afc6a102be0df41d642038a161222028c05104050c8e000835c82bb04348d340ef8002548a03cc0790f7e) (q (ReplayFast.packedGroup 6 0x1da07bc03b015a1544007854b0b8a403c10380e58f7e194c35284670d2608da056c1d5004500eea5682ed0075013e0278e511cc2169c721404f809e38f42ce8e46809f166c2d08e54807700ec01181d50cea19643df854b2ac61a6c1e183c7077a0a6c1c7870f05d20ac48478be7032e0a14169804d003a122c027807b042a03940c4404f8b0a16ec1d484130aaa013c15780ad07ea0c0c5808b0d12762c1a056c0ad068e0da4057833d0576148c59040ad9d4213744d4404f815a013c07ac0f51c96134c56d40f589ba0a1a056c6a705ba0c6c1278353050e02b49cd92f700d21fac16540ad896e23249f883030bed013e1fa830315a500ee01181d52a2615143df956307860f1c32c8be7032e0a1401d82d304e65b4a011c04f00460e341714023809e0f6407b80ad0046013c2a8854b05d252dca3380f481ef02b4011804f0cb2154429385470a965bcc17494ad05da3e2c10a93f500f60a740cd85070aae4da4930935d23ee083497040f5842a0a740f740ad815a013c05840ad8aa2152c2a38659097a149c011804f002e05d4b79949b0c361c4c13982e905da05dc9e7813927fa038c9e980ac8047013c011407784f63942027c6750ca610bc16f40238a9616ec80780f51f16013c20196f900ee5bcc1ee86590a8e1544b37872108b2083c2858019004603dc12b90a906e60e62027c0f51f1617142dd85270a8e400c2858373202a08bc02780e3055e2ada07ad00f0b765be4b798f8b0a8e0862056c21d015a03d209fc86f093e04fa171c527005e00f216ac4670a06001a168c14307e502ee11780ba859f0f94b7a429f8d16064c376421d843a0d7473085911cb50a760ba849a850f2b841288ad0805f19dc3b7802e84f739541288e3284cf0b3c1a6415786c2055a11bc79d096908ae33b8686843301dc1e2420d8c2a08620a6c261029907465bd831881eb4d7490b92f505c60d9a068c0f501a20b4205ac20d2c8a13bc0e880b4843b0e1472842118ca20bfa0f9c45b296618d20f2c28b015e12320aec15d2409073e1ac84311b56492a089c113022245a20e2d3cd2659033e06782c280734c648f08111007106e61f688c0831f08441c4417d800226820bdc0c3155503e607c83fa80af09ec02b871282bf166c1ad40f982be03e426e8ab082bf2abc26f8dac803742841ec801a8277181438297568037075400d8ab705aa2fb45a0401b83aa006a069c25f00f24afcb2280b5811a0214014401b803619dc069954d01c60bb417495bb0276057c03c944d008e058c05a83e9002211d4b5484590585057e04b95288277006c069954d03e6038c33b813b289a011caa680110aa65a0c0c7814b8f0a0a72069c01b05da034c131854d0b72084c10a81cf03c9034e55b801b016209cc17495bb05da19dc069809709de02d49e940d3827605245638b4102f629843d880d319ee2ae40be81770272101209fc03508f504ee0bd8342816b058c0b4825f22be584410e840f03a2084c173876f0202071200dc0b103aa09c40af801b02ea04ec1a1404fa7a23e2c9fe401b85d2152404b801b03aa02d4138813f296a004466d94ad158e07540dc828702961714027831c8373103c33b948307d2039ca00823b028904fe20781d52a2606e48b68273027e4fb40bc8237004604e40ef956b07d20f843c686770cd21b2c1e285c519b6066c1d1415f84e22ada05ac271093209c40ea80b505d252b455b8cdb16822ae436983972642495c244834904de4c0209bc41100c502d604b827100360754a89826705d209cc0bc93ed027204dc1f08ab727a6020c0578e4926364c4c990851719b501461ce945c804f1b2c013832d0911006e058854d04e2006c14f403182be33b200dc0310a9a15040ea822b016a014413894ad003502d633b80e70a9a115c154827707a501461b9827105da52b4285800f016a0d14028422b83aa15340ba849302773b2409d817b96820eac530417383025c3a09dcadf02760c1c1d88b8882770ec45d440318a9a15040ea849d04e20bb4a56827711be003c00d81730276115c09b817b0e2608aa00dc031003508ae1ac84ff16022b8c5828a7314ae2c2c1158b02893b153424cc1d5175605d4249cab706872d0466d83432e3508ae27586f704550d3660f834c891f516c57e83ef150511f66de83051c89029e9a9935725c2029c95940bb83a202ea209c5c50b7609bc80143a9ab36309a1c6c6590161089e01380af044d0d5e15b8357051e0bfa081c10307524ff20ead4ad005904d6a0c81d5026907be66d8ab705aa29840f78ac6834b06941c64257ade63e2c20980e28377148412b403b837600ec434968302721b1223ac1030995068615d833d0a2e06849ad400380062c9a224cac716822984b1e8ab883bb0774019402d805a10de0e182bd001d025604a8093001d10ce3de952a885b35d41f783051bb50fc663983c9860a30e216ac9a705a90d3676585971e45089656d8ae114da0894568433386660ae2016c2ed023e02c415f802c855f0abc92e9361069a4c0a099d25d2476491c93a813324f90e361c68b2083d70e048b082ad03d50e3659f859116650a8624186b70d6648b208cc119054201a21b8c371178649841a5924884432cfc574822115ed0dc65e18355069a4c1218dc0af0939043690b810d235500b6016854d06350dbe8b9810d237d) (ReplayFast.packedGroup 6 0x443a033c3eb06fa05540d7405181ea0142027c06700ee013c0b2830b00d3102c39b8e2e809f013c03480f080ef00a40348165008a0c2a034c04f00d213741da4069a4560d3c957404f809e03d49158b1b257500a60138029008a29941ca8aee80cf4aa495191c5254a184c09f40618de21efcab1854703d20b0a02cc271003b008c001801d0de21bbc3df85510d6a1ae4007813b0ac652b4003401d804652b402c801d037a0b5200ec003004652b402c85510dd21b2435a9011067e153433a82d50382116c04694a305d252dc05a82b70b8a01b40098061047a007410181012885018614a81d080b3003c01182d480a7021c029821480af4c7c989931923c211e49504053845a10fc06c8147054d00960128e4b1cb238ac3d595250d1a1be4a8e4051812200941818ae08053297c60a8b3e8047008c7bc8002804b371c0488dcc80470db4001401d851603349ae401384ce0342001c01d000619e400d40038006008c009854d001e007423280768027008c0018465050a1184009867505d20cdca5b8277001e15240de81c3010a034c1b9832b0b8a142c0a28153055602948fb811126b9000e00980230cea007416e82e9066e009431b864d0d46117c350841f056e00a42a6854100a2103c073801f0652058439987472eae52dc1a0838f06d6014cacf85ed028a0aac1248253015e05b400140538b8617ac11a805700c2037402981a1068a0b6a029c85f01ba04a4029849507fa4dcc9bb851b24cd014e1c181330a460b32028d485079e001a014c023004a193420f86a108b21a8c0098675066e52dc174801d0052103c3648161187500a615b845f08b21a6c16e9485000e0f3c2208c75005201e416880ae8053123c02c816d01b9009600980230cea0cdca5b82e9003a00a40338053056e1d3c20f94ad065a16ec0288089015a31d40cd802500d24f7a012c38f06d60092056c55311be0f3c0a5844b0a7e4f7c9ed819a81132a2c5498a97153a2a6c21286f704ba2c4a028c01d004619d400983370052019c17480530e9e0cb4a5b831100a101a611181a280a316eca5681a5070201a463a841900a20ab41d3406991be0f3c19c40678a9a0f3c07240538052008c33a8013066e52dc00e80670b8a079403494ad02a6050c1f98cd705260dac0dd805326a101a6034838080cf004c01180290cea0cdca5b801d295a019c1e780070112119a033c0ad01c100a6009827705d2008c33a80e700520c941ab82b88053004c0118675066e52dc174801d0052019a036c57f083a15ec05b95d50915019ea5680670f8615342a08cdd08ce065c3498d3b00da140c2bb4067a95a171405d80e5071e0edc03380f703d60e041d7848f17860dbc291815c81ef07ec28740e5a95a0b5205dc36b06ca504c1f485528053004c011801d031a19d40738277066e52dc17494ad01ca0d7c1358329064e001c20f8379051e18cc66e80290176154a072c675066e52dc072854119ba098c31e83f703961422072d4ad031a19d419b97510ba20baa052caf516420944593406782a6050c0cc806681330cc46a48335083e0a3404c40798226043200ac3031b79004ea5680132a52004c00a854d00f20e3c0df82e9296e11040568227093602bc031831d08d607c40a18ac8804b051401240798046001c14182c7002a004c33a82d50c9a1a8c350841f02160fa42724013a95a0bb400a80230a9a195c04b854908ce004c03c83bb071e007422080ad044e051428582e909360cb40724079850a0b0c18a8079296a53c417482ed00ca171424d80a507ce11a4057850b044a15fc0a28b1f16422bd40fc8b268027025c32b84670a921e9c0df81b504e60b0cb5594f100de18cc20f80cf120e077c19a8101002605e2072c5c501ca06b418e8229028606ec8d1822081cb17140e3815306e206c2056c1bf08820852052c5c509360f8401881ad009d01361818dcc802b005400e83d10046195c00e80770046195c00a908f295a00741588467050a1e9c17682730536154c2258535083e1b140ab838f079a0dd4199804d0b8a0514113404d842a161402680a506fa02bc7508b20814b2bcc9148129054a0d14297404d809e0d14013c28715b500560118027001e19d4a56827f000e005414880a505a9009e0118657003a09cc17482ed295a02b422d82b30f4e026403b845b0aa623ac026819317560a9c05d85c5004e04f418093208177085411a96c5017502b6011801d000e1e9c142846700de18cc20f80e5015a05d42e281cf053a02bc76440e599ba15043bc40adab36154c29a86c52d3202b4027837d015e3b245928db3264102b624483451d9101de0088cdc809b005cb4182a28047006c00ec01d004600ee33c81d4803b52b401d80ad0cea1efc3298551001e0134352869305a6007424594b700f60372034c311091d013603b803b015a19d43df86530aa2003c2a5869b00461c3c80785c501ee0d041dc81970d4a119c072854f0d260b4c0448209009a0074245811900d2018208cc0cd05120372034c6a7049e018c06e80690232187c25b837f05b503de05687bf0ca600ec2a8800f0d4a1a4ca8082d280ef00ec05686750f7e194c2a8800f085e151c01180f700ee0d840cb82850d4a1b1434982d3003a0aa4245813480ef00ec05687bf0ca6154400780230d4a119c34982d30a0600540e6404f809e)))) (q (q (ReplayFast.packedGroup 6 0x3c12382b300be11840cf90a12b3e13ec04c85530a72024c01140998f4e13ec1c3817c8127024c0e293448127024c99f85172651024e9e68513264d005eb5b831710e5003e007801680730bb44cb400f8462003c3c5820b0bd9003e007820b002f010400b805508ae0bb4075401781ae005a007c0d7001e005e17690a0801f2d2c05e93bb0fe2035c7bf82c70506041c02a800f002e00e41c782fd2e62026201cc44f058e00e4846906b20762d4ca2782bd1ea100e622787930f161dcc04980390eb242e41b5802d2b51024e163904121b6425c5a9944f057a3d6201cc09320ca40fc1a5836b0071024e163840d0125005e0078b4b017a4eec3f88f7f058e1e4c206878b099a1dcc00b90b9212e40fc835875901270bbc1ea8de6802f2d2c163809306ee005c17784112081024e208906e802f01542078dd91ba61684049400fa776113c06b8f7f001e1334858841121a9003e1638b4b20b60bbc02a8107081e453c57d8f73001e0af489b90b105fa005a06bc79d0f161a9432b82c70506103c232845f0b6a001a069c43d01a62abc2678aa881a7134c26e8d9081a301540158bab17ea007a03cc02b00f1033e1868ef0819b0334b2a8c06819b053c2d740838106033419d81b90cf210b2041c08300560f246ba40cd880e3512065c24b27ed032638082d68177003c02a8002816f00ac0014085810a00b203ac2bd00e900c601884351a5a495a05ac2f3077e0ec456f40af800602b606f80a6810f0afc04340ab82f63602054c5a90b463672030cc2900560182053c0552ac20296007811e813737cc6f884d51bd1026620788de812737441cd8b8e8123097412a8bc6811f023c182831e811f015401584551acd0236029806d02a20182044c0952abd021e15a82c1000d02160158012810730e41818a7280ff5d6c03ac11f202a0dac15f807480fb09a4aaf40798cfe19a417d40778a56374203ac11f202a0bb41af80ab078626b461f83410086015401593bb00ea03542ff86830b7201da03ad53101fe4eec61f805b05f209a402a802b000201d4036806100320544098813280ef119c2a98131089a096a030c00100c101d6015805280e700ac034406d80020154015912480d300047208d8880b300041828c1b07de34ba02bc23b0b7a14dc03a40538002014a02ac055037a027c02b405580ae016411c807d01be5d6c02c8057047201f411f805519d5015e049805904ca01cc034805901be5d6c02c826500ae01b4039c16902c6060c08e818b025e037c187406d8b7e0162034c19d00b1019e76c84cf1e0501660498bf700b100be3b8802e80b3024cbad811f04ca01640918c3f01f603f418a843b1fc10186b918c2e80b30afc08f8057008609941618283058e0be40da802b1c36013a02bc11f00ab0f0480a4053ae3e367a028d31b2642145c989404f85060b1c63294b502b101366008c94808b18543e8403b8f1a1e0c12040399b9a0c14731402984b20dec0d540199af20b141848dac8027004c15e8018804f0004b6340198032009600190a08033000c00980190f7e558c1e1865717622a9416940198026004400980190f7655e200cc0030026195c01287830f86119c013852d28ca1a041408669003200a403d8322805316ec80790090a6a59ba013c46700260f042a9844d0a6a004c00196a706da0dac19b82750cd207740a08022804b000c29680130cae065a011c00116dd00760548104802751ec001c0250aa2000c0098023004a009c00e867904e252b437686b70ee2004455b8cdb16822ae427383972dbe113a013c76b0ece19dc1f482e10d721172012d4ad0026008c00e827105da000c3b587670cee19e43b880250cb21214370842f0a8e09b42a580f303e6108c23780e308e201ec1d0847d004e0e945304027a6724c942889336804b004c011801d04e20bb417480030cee1dc4012821105820ad435c946b08362eac09e835915a62b8c0d98af0804b0074138800300260ba41768023004a032c3b587670cee1dc422d8217004e17b41188278804f19dc37686b908362eaca35860500e619e416e85530542112414f8235010600e2012c76b0cee1dc437686b9019e504c20287fb0aa5008e01d8012803b004c00ac6790161004e00a80030026064200bc69f176900561ec80138006008c00986570ca61a8c35083ad295a103ca428465000d004e01186750d36000c00e829b00b2224437886ef2dae085c3df85470aa2152c35c95630026544c0ba801700c2074c153848b010e023c22d809903ba0a642dd82ed00f6061400a857906a6059402b401580f6015400a8e37061610049ae4013800619d402c86f10dde1ad4011801d0f7e558c35c854b0aa2151c387821711220a6c34d86c705ba0ba417694ad04e651ac0308073010e116c0658be7070e1a14012806d00a6121c00986cb00f6029c9ae40258b0a17142dd81e1088e400c03f824908d2026c0278051004a059418580690089009601283b5004e1dd4a8b88b311b600a4588804d074a2f6a026c40102e100a61218029099e0e9452c40298392057c21480c90fca1f9c40e87cd096e4bdc9af82c9261d009e1da80290f6e0e941c88b11175d00961c9802701ea173402680250e6e1dd47188b111c690096048802480a3015c1a98067004e005401380d7096e232409280f500a2013497f9251025a) (q (ReplayFast.packedGroup 6 0x1dbc3a883410166544c03b80ab26424c6c02893130d5200d401040ab8ee200e405180b302920d0406480590b0a036c055854b0aa202f403080f901ee079c2f088b50ffa172405840bd817a005c0628a7f14fa29bc17a8a48817b03040638b031612295c5838181150102ce3b8806d295a142c24480990155028e05e80590ee2006c02c8e1b007201542a980950bd60bdc41a40598cf2175c01c876f0d4900e601c8657016500e63b880cd0036116406f81f500b6119422f876f0ed201c4066865b002a029c4d696ed29060374051803900b22ee201cc01500aa00e4077c01500fe08ac0464059814e037422f845901be07d4b7680a300b611944d69483002a0bb402c40df8ede1da4038847f019b196438787690092117c2a5855101de033400194dc819b1dc43a881a901be05d403f82d9002e0c4c26d80cd16cd03be05794dc81bf513403f933d264a358436f40db802a01540158001001a109c00b951310da265c33484fe81ab5b3c0ba807e81a705d4b6781a700fd030e9dd8461023d02de00080d281170054341407fa4a201fca56924c80ff022c8da80170086124492782ed00fd022e24f801680d71dac035402791d60a3402f4009816e00240158001021e009c1d880ee801300540048609016e1a02004c0090ca602dc045404d809a0e7a058cb7701862932029d3bb03c5005600a80b101aa014c3b884ed042a4054373876b0022428206ac0d500a6006c00a86570cf204aa06ac015015e1ee42eb957900a602bc8504015802a014ca3d401580a60052058c0530005022603a975a807b149c01e4053814e4eec06f80f5022e03f402984ed0ee20532029c0df2eb6000407a811701fa00ac04480d501b601d4029819502de4f4c213405381be5d6c07a811700ea00ac0448053026e02c207ac261012a048a044c2610112553405380df01e901fe334807e81ef04246c340eb8ee20204374407780ee03aca5585370ade01aa07ac0010031013e027800680230044abc4099805602940294025804a0262065c0250195015e012805681e7009416740f1804a0f8a075c0250765039e01282328077009401d409d804a0272072c025082902fe012821a815b00940ad409b804a0be2048c025036d023e01284e6810700941224081804a045203bc02502c101c6012812680d700940384069804a0a5a024c025041d00b6335805b00061a0200bc0e7005a023c03480490f62005c12a806b01360e84484808080d7023c1d0801704aa00b404780490f6201a4073806b00ee1bdc0bf88c5010101ae047806900d602bc1f84077811e01da035c02500d6023c073802d00221c2c041859f0b26061c3de80710e860242035c06b011e1204767408383c200b40478049002e1ec407381f703fa020cac8847c81373aec1828dec81233b0c1828dee802f023c00b805518cd01ae047801700aa00b4024806901ce01ac04881d9010309c423e406b811e005c02a802d0092026c1008081080e32cc42788db00d60e82040c09b011e005c1348055005a012403480e7015a0c147228bc9010231ca056c0551b7a2e3c61c8081abea037c2c280810425026e047809b00d100b6016808f805602dc191402d80d2005c056801700aa023c1828bc9017e3914639814f07fe05d401640bf811e0c0c072809b84e2039a047c0e7011e005c02a8b8f000234c41388dbd0a96026c1d280be8137152c6f987b500aa2e3c04d86bd0a8e30e40b98dec817f039c0008d31011e005c1388dbd00aa2e3c6f887b7017d039e22183d6817f151c6f580bf1bd9023e00080b71a6100b606b802d011d03960008073154d00b60168003012a047c176802d805a4974072925b09224eec92c40e588ee00b203fd4b7202a404c015886c805b00942eb91b724ba039424f84a124b24984a158f8508be1e9c11d4013804a004c015802d012a01fa055c42b01560182058c05d00a5019e0338b5680db01141b94041804a1dc41674025a95a0094020804520290106020863700da02c4b7d90a081630bb4012406d804a0bb401580251696000402082c700da40fc17790a90d3e34f2012c0e70162025401280410c6e5bea05dc0bb001902c60208637058e0a0c1618007286a02c2073c437286a004a020c0e705da0102073c0410242000a020c0eb21b6039c020806d212d03ae206959d01e603ac3f8800101e103ae05e80ea81e71034163959d046208e4830800108220bbc85a8d2f07aa0fbc8468061049a11ca078c0e7008203c4036903e81e30b1c206841105de1dfc83540eb8242130a047c07306450106020800c80db01b4000840f011d039e15f840f008a1cbc1e5409f8a4618547eb4093806e148c0104045808a024c15e8da2812752b404980750025024e022975b0025011613882ed01250086022802080eb027c03a408d80560232049c093000503961b4925c81c71b74a7d84168033006401580d28103020485240e1800619fa033c06709b60f6a026c04d09b6133c63e405b80b6029a06ec0dd01ae195c03440dd81ae003206cc72f0171035e00180a5812a2fda04cc64f07f1024e02a80a4810f19a43ee405fa82609f4475400f85da03a4176800f097e118a020c0872141003e0208b83001e0bb480a820b040a05ac02f90a1295a067ca1e959f09f610e202fc1ff05da40541b2816702d60814105836b09da) (ReplayFast.packedGroup 5 0x5a00ec00b0006007200cc019009a12cc067401f80561a0c0058003086601542a98005000201cc00e806101524d7499c93a92756268438a85d2803b001404a826100a60f7c566801d08cd002e005809501110036022804a800b001404a807500560364002800ba95a0212002c005202a029a002c025005206a4002864f00921e3404e40058052000c2198095004e0034312801f002a1b9400280dd00a2002c85282e5007e066a00fc0290046003600680290352007c01380030866016c04a805508b2154c02a8015187e14fc13a826f1a7e01b2013c02b017200a4001843300aa009c3c28aeb056a0e2a013c651004e00a400180ec804f00a4001843303520154015876b0ece03c40138552805300ac341802584e252dc05340238006087a00ec44d0bcd003e01580e9004a405402293bb0bae010c015800f0d4a1eec3e1802b20260a146e185612d4e14b4081843f003a02dc00b802900124c949988497267203ac02e80228053097c048804e804b195ca1e40218056022a00fc76700d5006e00f80030ede1dc401080a10035008600f800301c1007e3b787690cf219cc2eb801e800b01540be4003800a025402a80030ede1da40108677004a00bc2a994ad023602b40a580e7005204c46b880d106c5009600280210cee015401584590052154c32c8025014e07b40eb402980b61da400283a90cee0154001854701ce10245d54021800a015401580030ede1da4010807129ba01242a9805f02f900860028095005600543b785bd1c3600849dd942b29ba429401980570195008604a811f012a119c015856500b61da400283a900aa000c00a876f0ee2265c0f680211bae14ec03c80e50052034c05a82f100c5008601580152c76386c2b2807908a10016002867704d2025400a80a7187e010c04d40058056029433f40038ede1da401c8003012a001441a8269012a020c03e83511c71001601c8059000a19dc017800300aa02bc2a980e702ea01fc16c8305065e0262001c003000b0054a568771004202348f7803923da184402c875123c600c48f480350d52145c03f803700361c3c2a586d7084216f446b80050aaa1c7a01bc61100aa02540ba91650682038a018c08d0042478c02c80390ede1dc40188093003500c68f091ef097a375c03b850b00fe476c0188037013d024e3b78055000200342eb80d500ee03ba046c0e900a30154567881700a100d68f791e123c647a41aa86a90125008600a877100b21dbc01c80211bae006c01a8051811a01fa01ac7690a8216f402a876f02ea0aa422b81a90eaa01dc82a80470641008600a80a30042154400080d48043028c3b88039097a))) (q (ReplayFast.packedGroup 3 0x2c229800701ae00140168681001e011cb188669031e5aa2006c459283d001600587bb0ce6114c002869308b6001c03785c12ac601a2002c4530016001422d8006800b114c33c86730f7600ac005806f0b8253c427c80ad002a2afc074801b0009002e06b800d00250016238807b002d000e0618003000a025402a802b08ce010400580f30ed61d9c33b84330106120c24285fd011d002e001802b0186001404a804108ce015401d8683017e537404084330a76154a001c0d7000a002c01580190d06000c01e40198032002c02a80210002034a00cc00b00561a0c2b28003086601542a98079003e019c2db801d0032) (q (ReplayFast.packedGroup 2 0x2c00795d709f6025c2eb8011002e1f74ae587bb0cd201ec27f80090b890016a5680d703b6119c06b800d000a002c22d845908a65a9c003806f09f238e42368013050a021c8044013800a114c3408669002e003c03d400d88b6004c00687bf0f86002c22280d7000a1a043348065062a154a009c00d0f0a) (ReplayFast.packedGroup 0 0x1ae000c0008e6d000a118405d865701ae)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39058 : (runProg 6 (evenMask 217) (s39058,get4 s39058 0) p39058).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H4_R1_H1_R1_H3_R1_H2_R1_H3_R1.H3 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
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
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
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
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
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
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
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
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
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
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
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
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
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
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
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
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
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
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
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
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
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
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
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
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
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
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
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
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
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
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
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
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2468 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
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
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2512 := (m.upC 48 0 [49, 32] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2516 := (m.upC 48 0 [50, 32] (by decide))
  have Z2517 := (m.upC 48 0 [50, 16] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2520 := (m.upC 48 0 [52, 16] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2532 := (m.upC 48 1 [50, 32] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [52, 32] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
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
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2979 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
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
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3149 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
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
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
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
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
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
  have Z3869 := (m.bitC 60 2 (by decide))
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
  have Z3938 := (m.poolC true [37] [16, 32] 0 1 (by decide))
  have Z3954 := (m.poolC true [44] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3993 := (m.poolC true [7, 25] [16] 0 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z3997 := (m.poolC true [7, 26] [16] 0 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4037 := (m.poolC true [7, 55] [16] 0 0 (by decide))
  have Z4039 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4121 := (m.poolC true [13, 19] [16] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4225 := (m.poolC true [19, 41] [16] 0 0 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4301 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4303 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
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
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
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
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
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
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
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
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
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
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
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
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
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
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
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
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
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
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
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
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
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
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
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
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [30, 46] 1 0 (by decide))
  have Z5883 := (m.poolC false [9] [30, 46] 1 0 (by decide))
  have Z5895 := (m.poolC false [20] [30, 46] 1 0 (by decide))
  have Z5903 := (m.poolC false [24] [30, 46] 1 0 (by decide))
  have Z5911 := (m.poolC false [29] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5923 := (m.poolC false [36] [30, 46] 1 0 (by decide))
  have Z5931 := (m.poolC false [40] [30, 46] 1 0 (by decide))
  have Z5939 := (m.poolC false [45] [30, 46] 1 0 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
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
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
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
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6319 := (m.poolC false [20, 36] [46] 0 0 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6339 := (m.poolC false [20, 51] [46] 0 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6419 := (m.poolC false [24, 36] [46] 0 0 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6435 := (m.poolC false [24, 45] [46] 0 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6447 := (m.poolC false [24, 57] [46] 0 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6491 := (m.poolC false [27, 57] [46] 0 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6508 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 45] [30] 1 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [39, 45] [30] 1 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6650 := (m.poolC false [39, 57] [30] 1 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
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
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [18, 20, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [18, 29, 40] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [18, 39, 40] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [20, 36, 45] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [20, 39, 40] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [24, 36, 45] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  intro h24 h32 h82 h87 h88 h94 h96 h100 h102 h104 h106 h108 h118
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u18 := (R u82 Z864 82)
  have u36 := (R u100 Z1818 100)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u114 := (R u118 (R u113 (R u82 Z2574 82) 113) 118)
  have u54 := (R u118 Z2753 118)
  have u63 := Z3230
  have u127 := Z3231
  have u81 := (R u113 (R u82 (R u65 Z847 65) 82) 113)
  have u31 := (R u63 (R u32 (R u15 Z1563 15) 32) 63)
  have good : Claims4 f s39058 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3439,Z6156,(R u1 Z3 1)⟩,⟨Z704,(R (R Z4593 u102 102) u106 106),(R Z6994 u104 104),Z704⟩,⟨(R u32 Z1513 32),Z5054,(R u32 Z1513 32),(R u32 Z1513 32)⟩,⟨(R u49 Z2524 49),(R Z5486 u87 87),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z173,Z3686,Z6420,Z173⟩,⟨(R (R u82 (R Z915 u81 81) 82) u114 114),Z4766,(R Z7155 u104 104),(R (R u82 (R Z915 u81 81) 82) u114 114)⟩,⟨Z1911,(R Z5174 u106 106),Z1911,Z1911⟩,⟨(R u118 (R (R Z2804 u102 102) u114 114) 118),(R Z5674 u102 102),(R u118 (R (R Z2804 u102 102) u114 114) 118),(R u118 (R (R Z2804 u102 102) u114 114) 118)⟩⟩,⟨⟨(R u79 Z341 79),Z3881,Z6567,(R u79 Z341 79)⟩,⟨(R u24 Z1189 24),(R (R Z4869 u102 102) u106 106),Z7577,(R u24 Z1189 24)⟩,⟨Z2122,(R Z5285 u106 106),Z2122,Z2122⟩,⟨(R u127 Z3051 127),(R Z5845 u106 106),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u15 Z519 15),Z4224,(R Z6782 u94 94),(R u15 Z519 15)⟩,⟨Z1370,Z4948,Z7755,Z1370⟩,⟨Z2345,(R (R Z5383 u102 102) u106 106),Z2345,Z2345⟩,⟨(R u63 (R Z3247 u31 31) 63),Z6027,(R u63 (R Z3247 u31 31) 63),(R u63 (R Z3247 u31 31) 63)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3521,Z6256,(R u65 Z27 65)⟩,⟨(R u15 Z731 15),(R Z4656 u106 106),Z7031,(R u15 Z731 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5076,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2610 49),(R Z5506 u87 87),(R u49 Z2610 49),(R u49 Z2610 49)⟩⟩,⟨⟨(R u1 Z206 1),Z3733,Z6458,(R u1 Z206 1)⟩,⟨(R u24 Z977 24),Z4785,(R Z7332 u94 94),(R u24 Z977 24)⟩,⟨Z1939,Z5194,Z1939,Z1939⟩,⟨(R u118 Z2886 118),(R Z5791 u102 102),(R u118 Z2886 118),(R u118 Z2886 118)⟩⟩,⟨⟨(R (R Z403 u88 88) u104 104),(R Z4016 u102 102),Z6607,(R (R Z403 u88 88) u104 104)⟩,⟨Z1259,(R Z4885 u106 106),(R Z7642 u94 94),Z1259⟩,⟨Z2155,Z5308,Z2155,Z2155⟩,⟨(R u108 Z3105 108),Z5864,(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩,⟨⟨Z568,Z4292,(R Z6835 u94 94),Z568⟩,⟨Z1404,(R Z4972 u106 106),Z7807,Z1404⟩,⟨Z2362,(R Z5401 u106 106),Z2362,Z2362⟩,⟨(R u127 Z3263 127),(R Z6059 u94 94),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3589,(R Z6306 u94 94),(R u65 Z66 65)⟩,⟨(R u79 Z753 79),Z4720,Z7081,(R u79 Z753 79)⟩,⟨(R Z1788 u36 36),(R Z5098 u87 87),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R Z2668 u36 36),(R Z5554 u102 102),(R Z2668 u36 36),(R Z2668 u36 36)⟩⟩,⟨⟨Z261,Z3767,(R Z6495 u94 94),Z261⟩,⟨(R u82 Z1012 82),(R (R Z4806 u87 87) u106 106),(R Z7363 u104 104),(R u82 Z1012 82)⟩,⟨Z2019,(R (R Z5215 u87 87) u106 106),Z2019,Z2019⟩,⟨(R u113 Z2956 113),(R Z5807 u102 102),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u65 Z449 65),Z4076,Z6659,(R u65 Z449 65)⟩,⟨Z1288,Z4901,Z7677,Z1288⟩,⟨(R u108 (R u100 Z2273 100) 108),(R Z5326 u87 87),(R u108 (R u100 Z2273 100) 108),(R u108 (R u100 Z2273 100) 108)⟩,⟨(R u127 Z3152 127),Z5954,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u108 Z609 108),(R Z4360 u87 87),Z6900,(R u108 Z609 108)⟩,⟨Z1434,(R (R Z5022 u102 102) u106 106),Z1434,Z1434⟩,⟨(R Z2398 u102 102),(R (R Z5424 u87 87) u106 106),(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨(R u127 Z3296 127),Z6088,(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3639,Z6338,(R u65 Z116 65)⟩,⟨(R u79 Z786 79),Z4748,(R Z7124 u94 94),(R u79 Z786 79)⟩,⟨(R u108 (R u100 Z1859 100) 108),Z5134,(R u108 (R u100 Z1859 100) 108),(R u108 (R u100 Z1859 100) 108)⟩,⟨(R u49 Z2717 49),Z5583,(R u49 Z2717 49),(R u49 Z2717 49)⟩⟩,⟨⟨Z290,Z3858,(R Z6532 u94 94),Z290⟩,⟨(R u24 Z1079 24),Z4825,(R Z7440 u94 94),(R u24 Z1079 24)⟩,⟨Z2050,Z5246,Z2050,Z2050⟩,⟨Z2992,Z5824,Z2992,Z2992⟩⟩,⟨⟨Z485,Z4144,Z6713,Z485⟩,⟨Z1317,(R Z4928 u102 102),(R (R Z7717 u94 94) u104 104),Z1317⟩,⟨Z2312,Z5346,Z2312,Z2312⟩,⟨(R Z3201 u54 54),Z5992,(R Z3201 u54 54),(R Z3201 u54 54)⟩⟩,⟨⟨Z671,Z4448,(R Z6971 u94 94),Z671⟩,⟨(R Z1494 u94 94),(R Z5038 u106 106),(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨(R Z2476 u44 44),(R Z5450 u87 87),(R Z2476 u44 44),(R Z2476 u44 44)⟩,⟨Z3357,(R Z6126 u94 94),Z3357,Z3357⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3458,Z6166,(R u1 Z7 1)⟩,⟨Z712,(R Z4608 u102 102),Z7000,Z712⟩,⟨Z1519,Z5060,Z1519,Z1519⟩,⟨(R u113 Z2534 113),(R (R Z5491 u87 87) u106 106),(R u113 Z2534 113),(R u113 Z2534 113)⟩⟩,⟨⟨Z179,Z3696,Z6435,Z179⟩,⟨Z941,Z4770,Z7162,Z941⟩,⟨(R Z1919 u102 102),Z5179,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u63 Z2815 63),Z5682,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨Z354,Z3886,(R Z6576 u104 104),Z354⟩,⟨(R u32 (R u24 Z1193 24) 32),(R Z4873 u102 102),(R Z7590 u104 104),(R u32 (R u24 Z1193 24) 32)⟩,⟨(R Z2131 u106 106),Z5289,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u127 Z3062 127),(R Z5850 u106 106),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u79 Z539 79),Z4236,Z6789,(R u79 Z539 79)⟩,⟨Z1390,(R Z4952 u87 87),Z7765,Z1390⟩,⟨Z2350,(R Z5387 u102 102),Z2350,Z2350⟩,⟨(R u127 Z3251 127),Z6032,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u81 81),Z3547,(R Z6268 u104 104),(R (R u65 Z34 65) u81 81)⟩,⟨(R (R u15 Z741 15) u31 31),(R Z4672 u106 106),Z7058,(R (R u15 Z741 15) u31 31)⟩,⟨Z1730,Z5082,Z1730,Z1730⟩,⟨(R u113 Z2624 113),Z5515,(R u113 Z2624 113),(R u113 Z2624 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3739,(R Z6466 u104 104),(R u65 Z221 65)⟩,⟨(R u24 Z987 24),Z4791,Z7340,(R u24 Z987 24)⟩,⟨(R Z1950 u54 54),Z5200,(R Z1950 u54 54),(R Z1950 u54 54)⟩,⟨(R u49 Z2920 49),(R Z5795 u102 102),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u1 Z408 1),Z4032,Z6616,(R u1 Z408 1)⟩,⟨Z1265,Z4889,Z7648,Z1265⟩,⟨Z2189,Z5312,Z2189,Z2189⟩,⟨Z3112,Z5870,Z3112,Z3112⟩⟩,⟨⟨Z586,Z4303,Z6847,Z586⟩,⟨Z1408,Z4976,(R Z7827 u104 104),Z1408⟩,⟨Z2366,Z5408,Z2366,Z2366⟩,⟨(R u63 Z3267 63),Z6064,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3598,Z6312,(R u65 Z70 65)⟩,⟨Z758,Z4733,Z7103,Z758⟩,⟨(R u100 Z1798 100),Z5103,(R u100 Z1798 100),(R u100 Z1798 100)⟩,⟨(R Z2672 u36 36),(R Z5559 u106 106),(R Z2672 u36 36),(R Z2672 u36 36)⟩⟩,⟨⟨Z268,Z3793,(R Z6503 u94 94),Z268⟩,⟨Z1044,(R Z4810 u87 87),(R Z7380 u104 104),Z1044⟩,⟨(R Z2027 u104 104),(R Z5221 u87 87),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨Z2968,(R Z5812 u102 102),Z2968,Z2968⟩⟩,⟨⟨Z459,Z4100,Z6670,Z459⟩,⟨Z1294,(R Z4906 u87 87),(R (R Z7690 u94 94) u104 104),Z1294⟩,⟨(R u108 (R u100 Z2277 100) 108),Z5332,(R u108 (R u100 Z2277 100) 108),(R u108 (R u100 Z2277 100) 108)⟩,⟨(R u127 Z3163 127),Z5960,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u15 Z621 15),Z4376,Z6922,(R u15 Z621 15)⟩,⟨(R Z1441 u96 96),(R Z5026 u102 102),(R Z1441 u96 96),(R Z1441 u96 96)⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z5428 u87 87),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3318,Z6098,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3645,Z6348,(R u65 Z127 65)⟩,⟨(R u79 Z793 79),Z4752,(R Z7130 u104 104),(R u79 Z793 79)⟩,⟨Z1871,(R Z5157 u102 102),Z1871,Z1871⟩,⟨(R u118 (R u113 Z2732 113) 118),(R Z5623 u102 102),(R u118 (R u113 Z2732 113) 118),(R u118 (R u113 Z2732 113) 118)⟩⟩,⟨⟨(R Z297 u102 102),Z3863,Z6538,(R Z297 u102 102)⟩,⟨(R u118 (R u82 Z1109 82) 118),Z4834,Z7449,(R u118 (R u82 Z1109 82) 118)⟩,⟨Z2083,Z5253,Z2083,Z2083⟩,⟨(R (R Z3012 u106 106) u114 114),Z5828,(R (R Z3012 u106 106) u114 114),(R (R Z3012 u106 106) u114 114)⟩⟩,⟨⟨Z496,Z4168,Z6727,Z496⟩,⟨Z1324,Z4934,(R Z7729 u94 94),Z1324⟩,⟨Z2319,Z5350,Z2319,Z2319⟩,⟨(R u118 Z3211 118),Z5999,(R u118 Z3211 118),(R u118 Z3211 118)⟩⟩,⟨⟨Z686,Z4464,Z6976,Z686⟩,⟨Z1499,Z5042,Z1499,Z1499⟩,⟨(R u108 Z2492 108),(R (R Z5473 u87 87) u102 102),(R u108 Z2492 108),(R u108 Z2492 108)⟩,⟨Z3375,Z6132,Z3375,Z3375⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3465,Z6242,(R u1 Z15 1)⟩,⟨(R Z720 u94 94),(R Z4624 u106 106),Z7012,(R Z720 u94 94)⟩,⟨(R u32 (R u24 Z1617 24) 32),(R Z5066 u106 106),(R u32 (R u24 Z1617 24) 32),(R u32 (R u24 Z1617 24) 32)⟩,⟨(R u49 Z2543 49),(R Z5496 u87 87),(R u49 Z2543 49),(R u49 Z2543 49)⟩⟩,⟨⟨Z184,Z3704,Z6446,Z184⟩,⟨(R (R Z964 u81 81) u87 87),Z4776,Z7294,(R (R Z964 u81 81) u87 87)⟩,⟨Z1925,Z5183,Z1925,Z1925⟩,⟨(R u127 Z2837 127),(R Z5692 u106 106),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u24 Z369 24),Z3980,Z6588,(R u24 Z369 24)⟩,⟨(R u32 (R u24 Z1199 24) 32),Z4877,(R Z7617 u104 104),(R u32 (R u24 Z1199 24) 32)⟩,⟨Z2141,(R Z5296 u106 106),Z2141,Z2141⟩,⟨Z3073,Z5855,Z3073,Z3073⟩⟩,⟨⟨(R u79 Z550 79),Z4252,Z6819,(R u79 Z550 79)⟩,⟨(R u32 Z1395 32),(R Z4958 u87 87),Z7783,(R u32 Z1395 32)⟩,⟨Z2354,Z5393,Z2354,Z2354⟩,⟨(R u127 Z3255 127),Z6043,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3560,Z6282,(R u1 Z39 1)⟩,⟨(R u79 Z745 79),Z4688,Z7069,(R u79 Z745 79)⟩,⟨(R Z1736 u36 36),Z5086,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u113 Z2635 113),Z5524,(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3758,Z6478,(R u65 Z232 65)⟩,⟨(R u82 Z998 82),Z4796,(R Z7347 u94 94),(R u82 Z998 82)⟩,⟨Z1983,Z5204,Z1983,Z1983⟩,⟨(R u49 Z2932 49),(R (R Z5799 u102 102) u106 106),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u1 Z424 1),Z4040,Z6627,(R u1 Z424 1)⟩,⟨Z1273,Z4893,(R Z7660 u104 104),Z1273⟩,⟨(R Z2212 u44 44),(R (R Z5318 u87 87) u102 102),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3119,Z5895,Z3119,Z3119⟩⟩,⟨⟨(R Z590 u44 44),(R Z4320 u87 87),Z6880,(R Z590 u44 44)⟩,⟨(R u32 Z1413 32),(R Z4984 u106 106),Z7839,(R u32 Z1413 32)⟩,⟨Z2373,Z5414,Z2373,Z2373⟩,⟨(R u63 (R u32 Z3271 32) 63),Z6070,(R u63 (R u32 Z3271 32) 63),(R u63 (R u32 Z3271 32) 63)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3616,Z6319,(R u1 Z90 1)⟩,⟨(R u15 Z762 15),Z4737,(R Z7111 u104 104),(R u15 Z762 15)⟩,⟨Z1817,Z5112,Z1817,Z1817⟩,⟨(R u100 Z2683 100),(R Z5568 u106 106),(R u100 Z2683 100),(R u100 Z2683 100)⟩⟩,⟨⟨Z272,Z3800,(R Z6510 u94 94),Z272⟩,⟨Z1058,Z4814,(R Z7423 u94 94),Z1058⟩,⟨Z2033,Z5232,Z2033,Z2033⟩,⟨Z2979,(R Z5816 u102 102),Z2979,Z2979⟩⟩,⟨⟨Z472,Z4116,Z6691,Z472⟩,⟨Z1301,Z4916,(R Z7696 u94 94),Z1301⟩,⟨(R u108 (R u100 Z2288 100) 108),Z5336,(R u108 (R u100 Z2288 100) 108),(R u108 (R u100 Z2288 100) 108)⟩,⟨Z3177,Z5978,Z3177,Z3177⟩⟩,⟨⟨(R u79 Z646 79),Z4404,(R Z6935 u94 94),(R u79 Z646 79)⟩,⟨(R Z1446 u96 96),Z5030,(R Z1446 u96 96),(R Z1446 u96 96)⟩,⟨(R u127 (R u79 Z2437 79) 127),(R (R Z5434 u87 87) u102 102),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3324,Z6108,Z3324,Z3324⟩⟩⟩,⟨⟨⟨Z139,Z3661,(R Z6408 u94 94),Z139⟩,⟨(R u82 Z901 82),Z4756,Z7136,(R u82 Z901 82)⟩,⟨Z1885,(R Z5161 u102 102),Z1885,Z1885⟩,⟨(R u113 Z2745 113),(R Z5634 u106 106),(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u15 Z308 15),Z3869,Z6547,(R u15 Z308 15)⟩,⟨(R u24 Z1133 24),(R Z4840 u102 102),Z7465,(R u24 Z1133 24)⟩,⟨Z2096,(R Z5277 u102 102),Z2096,Z2096⟩,⟨(R (R Z3017 u106 106) u114 114),Z5835,(R (R Z3017 u106 106) u114 114),(R (R Z3017 u106 106) u114 114)⟩⟩,⟨⟨Z506,Z4184,Z6742,Z506⟩,⟨(R u82 Z1334 82),Z4938,(R Z7741 u104 104),(R u82 Z1334 82)⟩,⟨Z2329,(R Z5356 u106 106),Z2329,Z2329⟩,⟨(R u118 Z3220 118),Z6008,(R u118 Z3220 118),(R u118 Z3220 118)⟩⟩,⟨⟨Z691,(R Z4488 u106 106),(R Z6982 u94 94),Z691⟩,⟨(R u32 Z1504 32),Z5046,(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨(R u49 Z2510 49),(R (R Z5477 u87 87) u102 102),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3412,Z6139,Z3412,Z3412⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3501,(R Z6250 u94 94),(R u65 Z21 65)⟩,⟨(R u15 Z726 15),Z4640,(R Z7019 u104 104),(R u15 Z726 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5072,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2595 49),(R Z5502 u87 87),(R u49 Z2595 49),(R u49 Z2595 49)⟩⟩,⟨⟨Z188,Z3718,(R Z6452 u94 94),Z188⟩,⟨(R (R Z969 u81 81) u87 87),Z4781,Z7303,(R (R Z969 u81 81) u87 87)⟩,⟨Z1931,Z5189,Z1931,Z1931⟩,⟨(R Z2855 u87 87),Z5704,(R Z2855 u87 87),(R Z2855 u87 87)⟩⟩,⟨⟨Z390,Z3993,Z6598,Z390⟩,⟨(R u24 Z1205 24),Z4881,(R (R Z7636 u94 94) u104 104),(R u24 Z1205 24)⟩,⟨Z2145,Z5301,Z2145,Z2145⟩,⟨(R Z3094 u44 44),Z5859,(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R u79 Z557 79),Z4268,Z6828,(R u79 Z557 79)⟩,⟨(R u32 Z1399 32),(R Z4964 u87 87),(R Z7799 u104 104),(R u32 Z1399 32)⟩,⟨Z2358,(R Z5397 u106 106),Z2358,Z2358⟩,⟨(R u127 Z3259 127),Z6052,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3572,Z6292,(R u65 Z62 65)⟩,⟨(R u79 Z749 79),Z4704,Z7074,(R u79 Z749 79)⟩,⟨Z1782,(R (R Z5093 u87 87) u102 102),Z1782,Z1782⟩,⟨Z2652,Z5531,Z2652,Z2652⟩⟩,⟨⟨(R u65 Z239 65),Z3762,Z6490,(R u65 Z239 65)⟩,⟨Z1005,(R Z4800 u87 87),Z7354,Z1005⟩,⟨Z2002,(R Z5208 u87 87),Z2002,Z2002⟩,⟨(R u113 Z2947 113),(R Z5803 u102 102),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u65 Z440 65),Z4056,(R Z6640 u104 104),(R u65 Z440 65)⟩,⟨(R Z1283 u81 81),Z4897,(R Z7669 u104 104),(R Z1283 u81 81)⟩,⟨(R u108 Z2219 108),(R Z5322 u87 87),(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨(R u63 Z3138 63),Z5923,(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩,⟨⟨(R u108 Z604 108),(R (R Z4344 u87 87) u106 106),Z6891,(R u108 Z604 108)⟩,⟨Z1424,(R Z4995 u106 106),Z1424,Z1424⟩,⟨Z2390,(R Z5418 u87 87),Z2390,Z2390⟩,⟨(R u127 Z3291 127),Z6078,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3632,Z6326,(R u1 Z101 1)⟩,⟨(R u32 (R u15 Z766 15) 32),Z4743,(R Z7118 u94 94),(R u32 (R u15 Z766 15) 32)⟩,⟨(R u108 (R u100 Z1852 100) 108),Z5126,(R u108 (R u100 Z1852 100) 108),(R u108 (R u100 Z1852 100) 108)⟩,⟨(R u100 Z2693 100),Z5573,(R u100 Z2693 100),(R u100 Z2693 100)⟩⟩,⟨⟨Z281,Z3843,(R Z6520 u94 94),Z281⟩,⟨(R (R Z1072 u81 81) u87 87),Z4821,Z7430,(R (R Z1072 u81 81) u87 87)⟩,⟨Z2040,(R Z5240 u106 106),Z2040,Z2040⟩,⟨Z2987,(R Z5820 u106 106),Z2987,Z2987⟩⟩,⟨⟨Z480,Z4128,Z6700,Z480⟩,⟨Z1311,Z4921,(R Z7711 u94 94),Z1311⟩,⟨Z2301,Z5340,Z2301,Z2301⟩,⟨Z3196,(R Z5986 u94 94),Z3196,Z3196⟩⟩,⟨⟨(R u79 Z657 79),Z4424,Z6945,(R u79 Z657 79)⟩,⟨Z1454,Z5034,Z1454,Z1454⟩,⟨Z2454,(R Z5442 u87 87),Z2454,Z2454⟩,⟨Z3351,Z6120,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3672,Z6414,(R Z164 u36 36)⟩,⟨(R u82 (R Z911 u81 81) 82),Z4762,Z7148,(R u82 (R Z911 u81 81) 82)⟩,⟨Z1893,Z5166,Z1893,Z1893⟩,⟨(R u118 Z2794 118),Z5640,(R u118 Z2794 118),(R u118 Z2794 118)⟩⟩,⟨⟨(R u15 Z320 15),Z3876,Z6558,(R u15 Z320 15)⟩,⟨(R u24 Z1185 24),Z4846,(R Z7473 u104 104),(R u24 Z1185 24)⟩,⟨Z2107,(R Z5281 u102 102),Z2107,Z2107⟩,⟨(R u63 Z3037 63),(R Z5840 u106 106),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R Z510 u106 106),Z4200,Z6767,(R Z510 u106 106)⟩,⟨(R Z1363 u31 31),Z4944,(R Z7748 u104 104),(R Z1363 u31 31)⟩,⟨Z2339,Z5360,Z2339,Z2339⟩,⟨(R u63 Z3235 63),Z6018,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨Z695,Z4504,(R Z6989 u94 94),Z695⟩,⟨Z1509,Z5050,Z1509,Z1509⟩,⟨(R u49 Z2516 49),(R (R Z5481 u87 87) u106 106),(R u49 Z2516 49),(R u49 Z2516 49)⟩,⟨Z3432,Z6147,Z3432,Z3432⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3451,Z6158,(R u1 Z4 1)⟩,⟨Z706,(R (R Z4596 u102 102) u106 106),Z6995,Z706⟩,⟨(R u32 Z1514 32),Z5057,(R u32 Z1514 32),(R u32 Z1514 32)⟩,⟨(R u113 Z2530 113),(R Z5487 u87 87),(R u113 Z2530 113),(R u113 Z2530 113)⟩⟩,⟨⟨(R u100 Z174 100),Z3689,(R Z6424 u104 104),(R u100 Z174 100)⟩,⟨Z917,Z4767,(R Z7157 u104 104),Z917⟩,⟨Z1912,(R Z5175 u106 106),Z1912,Z1912⟩,⟨(R u118 (R (R Z2805 u102 102) u114 114) 118),(R Z5677 u102 102),(R u118 (R (R Z2805 u102 102) u114 114) 118),(R u118 (R (R Z2805 u102 102) u114 114) 118)⟩⟩,⟨⟨(R u79 Z344 79),Z3882,Z6568,(R u79 Z344 79)⟩,⟨(R u32 (R u24 Z1190 24) 32),(R Z4870 u102 102),(R (R Z7581 u94 94) u104 104),(R u32 (R u24 Z1190 24) 32)⟩,⟨Z2125,Z5286,Z2125,Z2125⟩,⟨(R u127 Z3056 127),(R Z5847 u106 106),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u15 Z525 15),(R Z4225 u106 106),Z6783,(R u15 Z525 15)⟩,⟨Z1382,Z4949,Z7756,Z1382⟩,⟨Z2347,(R Z5384 u102 102),Z2347,Z2347⟩,⟨(R u127 Z3248 127),Z6028,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3524,Z6260,(R u65 Z28 65)⟩,⟨(R u15 Z734 15),(R Z4660 u106 106),Z7033,(R u15 Z734 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5079 u102 102),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2621 113),(R Z5507 u87 87),(R u113 Z2621 113),(R u113 Z2621 113)⟩⟩,⟨⟨(R u1 Z207 1),Z3735,Z6460,(R u1 Z207 1)⟩,⟨Z978,Z4786,Z7333,Z978⟩,⟨Z1942,Z5195,Z1942,Z1942⟩,⟨(R u118 Z2896 118),(R Z5792 u102 102),(R u118 Z2896 118),(R u118 Z2896 118)⟩⟩,⟨⟨(R (R Z404 u88 88) u104 104),Z4020,Z6608,(R (R Z404 u88 88) u104 104)⟩,⟨Z1260,(R Z4886 u106 106),Z7644,Z1260⟩,⟨Z2156,Z5309,Z2156,Z2156⟩,⟨(R u108 Z3107 108),Z5865,(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨Z576,Z4296,(R Z6838 u94 94),Z576⟩,⟨(R u32 Z1405 32),Z4973,Z7814,(R u32 Z1405 32)⟩,⟨Z2363,(R Z5402 u106 106),Z2363,Z2363⟩,⟨Z3264,(R Z6060 u94 94),Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),Z3591,(R Z6308 u94 94),(R u82 (R u65 Z67 65) 82)⟩,⟨(R u79 Z754 79),Z4724,Z7095,(R u79 Z754 79)⟩,⟨(R Z1789 u36 36),(R Z5099 u87 87),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2669,(R Z5555 u102 102),Z2669,Z2669⟩⟩,⟨⟨Z262,Z3769,(R Z6496 u94 94),Z262⟩,⟨(R Z1021 u88 88),(R Z4807 u87 87),(R Z7370 u104 104),(R Z1021 u88 88)⟩,⟨Z2022,(R Z5218 u87 87),Z2022,Z2022⟩,⟨(R u113 Z2958 113),(R Z5808 u102 102),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u65 Z450 65),(R Z4088 u102 102),Z6660,(R u65 Z450 65)⟩,⟨Z1289,Z4902,Z7682,Z1289⟩,⟨(R u108 Z2274 108),Z5327,(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨(R u127 Z3153 127),Z5955,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u108 Z611 108),(R Z4364 u87 87),Z6917,(R u108 Z611 108)⟩,⟨Z1435,(R Z5023 u102 102),Z1435,Z1435⟩,⟨(R (R Z2399 u102 102) u106 106),(R Z5425 u87 87),(R (R Z2399 u102 102) u106 106),(R (R Z2399 u102 102) u106 106)⟩,⟨(R u127 Z3298 127),Z6090,(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3641,Z6339,(R u65 Z117 65)⟩,⟨(R u79 Z788 79),Z4749,(R Z7125 u94 94),(R u79 Z788 79)⟩,⟨(R u100 Z1860 100),Z5135,(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨(R u49 Z2719 49),Z5585,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨Z294,Z3859,Z6534,Z294⟩,⟨Z1084,(R Z4829 u102 102),(R Z7441 u94 94),Z1084⟩,⟨(R Z2051 u36 36),(R Z5249 u102 102),(R Z2051 u36 36),(R Z2051 u36 36)⟩,⟨Z2995,Z5825,Z2995,Z2995⟩⟩,⟨⟨Z486,(R Z4156 u102 102),Z6716,Z486⟩,⟨Z1318,(R Z4930 u106 106),(R Z7719 u94 94),Z1318⟩,⟨Z2313,Z5347,Z2313,Z2313⟩,⟨(R Z3202 u54 54),Z5994,(R Z3202 u54 54),(R Z3202 u54 54)⟩⟩,⟨⟨Z677,Z4452,Z6972,Z677⟩,⟨(R Z1495 u94 94),(R Z5039 u106 106),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R Z2477 u44 44),(R Z5451 u87 87),(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨Z3359,(R Z6128 u94 94),Z3359,Z3359⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3460,Z6167,(R u1 Z8 1)⟩,⟨Z715,(R Z4612 u102 102),Z7008,Z715⟩,⟨Z1525,Z5061,Z1525,Z1525⟩,⟨(R u113 Z2535 113),(R (R Z5492 u87 87) u106 106),(R u113 Z2535 113),(R u113 Z2535 113)⟩⟩,⟨⟨(R u100 Z180 100),Z3697,Z6436,(R u100 Z180 100)⟩,⟨Z951,Z4771,Z7167,Z951⟩,⟨(R Z1920 u102 102),Z5180,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u63 Z2820 63),Z5683,(R u63 Z2820 63),(R u63 Z2820 63)⟩⟩,⟨⟨Z364,(R Z3938 u102 102),Z6579,Z364⟩,⟨(R u32 (R u24 Z1196 24) 32),(R Z4874 u102 102),Z7608,(R u32 (R u24 Z1196 24) 32)⟩,⟨(R Z2133 u106 106),(R Z5292 u106 106),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u127 Z3063 127),(R Z5852 u106 106),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u79 Z543 79),Z4240,Z6790,(R u79 Z543 79)⟩,⟨Z1392,(R Z4953 u87 87),Z7767,Z1392⟩,⟨Z2351,(R Z5388 u102 102),Z2351,Z2351⟩,⟨(R u127 Z3252 127),Z6038,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩⟩,⟨⟨⟨Z35,Z3553,Z6272,Z35⟩,⟨(R u79 Z742 79),Z4676,(R Z7061 u104 104),(R u79 Z742 79)⟩,⟨(R Z1733 u36 36),Z5083,(R Z1733 u36 36),(R Z1733 u36 36)⟩,⟨(R u113 Z2632 113),Z5517,(R u113 Z2632 113),(R u113 Z2632 113)⟩⟩,⟨⟨(R u65 Z225 65),Z3741,(R Z6468 u104 104),(R u65 Z225 65)⟩,⟨(R u24 Z988 24),(R Z4792 u106 106),(R Z7343 u94 94),(R u24 Z988 24)⟩,⟨Z1977,(R Z5201 u106 106),Z1977,Z1977⟩,⟨(R u49 Z2921 49),(R (R Z5796 u102 102) u106 106),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u1 Z411 1),Z4036,Z6619,(R u1 Z411 1)⟩,⟨Z1267,Z4890,Z7649,Z1267⟩,⟨Z2203,(R Z5313 u87 87),Z2203,Z2203⟩,⟨(R u108 Z3113 108),Z5871,(R u108 Z3113 108),(R u108 Z3113 108)⟩⟩,⟨⟨(R Z587 u44 44),Z4308,(R Z6865 u104 104),(R Z587 u44 44)⟩,⟨Z1410,Z4977,(R Z7829 u104 104),Z1410⟩,⟨Z2367,Z5410,Z2367,Z2367⟩,⟨(R u63 (R u32 Z3268 32) 63),Z6066,(R u63 (R u32 Z3268 32) 63),(R u63 (R u32 Z3268 32) 63)⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),Z3613,Z6314,(R u82 (R u65 Z71 65) 82)⟩,⟨(R u15 Z759 15),Z4734,(R Z7107 u94 94),(R u15 Z759 15)⟩,⟨(R u100 Z1799 100),(R Z5106 u102 102),(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R Z2673 u36 36),Z5562,(R Z2673 u36 36),(R Z2673 u36 36)⟩⟩,⟨⟨Z269,Z3794,(R Z6504 u94 94),Z269⟩,⟨Z1046,(R Z4811 u87 87),(R Z7382 u104 104),Z1046⟩,⟨(R Z2028 u104 104),Z5222,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨Z2976,(R Z5813 u102 102),Z2976,Z2976⟩⟩,⟨⟨Z462,Z4104,Z6671,Z462⟩,⟨Z1295,Z4909,(R Z7691 u94 94),Z1295⟩,⟨(R u108 (R u100 Z2285 100) 108),(R Z5333 u106 106),(R u108 (R u100 Z2285 100) 108),(R u108 (R u100 Z2285 100) 108)⟩,⟨(R u127 Z3164 127),Z5966,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u15 Z622 15),(R Z4388 u102 102),(R Z6925 u104 104),(R u15 Z622 15)⟩,⟨(R Z1442 u96 96),(R Z5027 u102 102),(R Z1442 u96 96),(R Z1442 u96 96)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z5429 u87 87),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3319,Z6099,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3647,Z6402,(R u65 Z128 65)⟩,⟨(R u49 (R u1 Z827 1) 49),(R Z4753 u87 87),Z7131,(R u49 (R u1 Z827 1) 49)⟩,⟨Z1873,(R (R Z5158 u102 102) u106 106),Z1873,Z1873⟩,⟨(R u118 (R u113 Z2733 113) 118),(R Z5624 u102 102),(R u118 (R u113 Z2733 113) 118),(R u118 (R u113 Z2733 113) 118)⟩⟩,⟨⟨(R Z298 u102 102),Z3864,Z6539,(R Z298 u102 102)⟩,⟨(R u118 Z1112 118),Z4835,Z7450,(R u118 Z1112 118)⟩,⟨Z2084,Z5255,Z2084,Z2084⟩,⟨(R Z3013 u114 114),Z5832,(R Z3013 u114 114),(R Z3013 u114 114)⟩⟩,⟨⟨Z497,Z4172,Z6730,Z497⟩,⟨(R u82 Z1328 82),Z4935,(R Z7731 u94 94),(R u82 Z1328 82)⟩,⟨Z2321,Z5351,Z2321,Z2321⟩,⟨(R u118 Z3214 118),Z6000,(R u118 Z3214 118),(R u118 Z3214 118)⟩⟩,⟨⟨Z688,Z4468,Z6978,Z688⟩,⟨(R u32 Z1501 32),Z5043,(R u32 Z1501 32),(R u32 Z1501 32)⟩,⟨(R u108 Z2493 108),(R (R (R Z5474 u87 87) u102 102) u106 106),(R u108 Z2493 108),(R u108 Z2493 108)⟩,⟨Z3376,Z6134,Z3376,Z3376⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3467,Z6244,(R u1 Z18 1)⟩,⟨(R Z721 u94 94),Z4628,Z7015,(R Z721 u94 94)⟩,⟨(R u32 (R Z1629 u31 31) 32),Z5069,(R u32 (R Z1629 u31 31) 32),(R u32 (R Z1629 u31 31) 32)⟩,⟨(R u49 Z2544 49),(R Z5499 u87 87),(R u49 Z2544 49),(R u49 Z2544 49)⟩⟩,⟨⟨(R u100 Z185 100),Z3706,Z6447,(R u100 Z185 100)⟩,⟨(R (R Z965 u81 81) u87 87),(R Z4777 u106 106),(R Z7296 u94 94),(R (R Z965 u81 81) u87 87)⟩,⟨Z1926,Z5186,Z1926,Z1926⟩,⟨(R u127 Z2840 127),Z5693,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u24 Z372 24),Z3984,Z6590,(R u24 Z372 24)⟩,⟨(R u32 (R u24 Z1200 24) 32),Z4878,(R Z7633 u94 94),(R u32 (R u24 Z1200 24) 32)⟩,⟨Z2142,(R Z5297 u106 106),Z2142,Z2142⟩,⟨Z3082,Z5856,Z3082,Z3082⟩⟩,⟨⟨(R u79 Z551 79),(R Z4256 u87 87),(R Z6822 u104 104),(R u79 Z551 79)⟩,⟨Z1396,(R Z4961 u87 87),Z7786,Z1396⟩,⟨Z2355,Z5394,Z2355,Z2355⟩,⟨(R u127 Z3256 127),Z6044,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3561,Z6284,(R u1 Z40 1)⟩,⟨(R u79 Z746 79),Z4692,Z7070,(R u79 Z746 79)⟩,⟨Z1737,Z5087,Z1737,Z1737⟩,⟨(R u113 Z2636 113),(R Z5525 u106 106),(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3759,Z6480,(R u65 Z233 65)⟩,⟨(R u82 Z999 82),Z4797,(R Z7349 u94 94),(R u82 Z999 82)⟩,⟨Z1984,Z5205,Z1984,Z1984⟩,⟨(R u113 Z2940 113),(R (R Z5800 u102 102) u106 106),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u1 Z426 1),Z4044,Z6628,(R u1 Z426 1)⟩,⟨Z1274,Z4894,Z7663,Z1274⟩,⟨(R Z2214 u44 44),(R Z5319 u87 87),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3124,Z5903,Z3124,Z3124⟩⟩,⟨⟨(R Z591 u44 44),(R Z4324 u87 87),Z6886,(R Z591 u44 44)⟩,⟨Z1414,Z4987,Z7841,Z1414⟩,⟨Z2377,Z5415,Z2377,Z2377⟩,⟨(R u63 Z3272 63),Z6071,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3618,Z6320,(R u1 Z91 1)⟩,⟨(R u15 Z763 15),Z4738,Z7112,(R u15 Z763 15)⟩,⟨(R u108 (R u100 Z1846 100) 108),Z5114,(R u108 (R u100 Z1846 100) 108),(R u108 (R u100 Z1846 100) 108)⟩,⟨(R u100 Z2690 100),(R Z5569 u106 106),(R u100 Z2690 100),(R u100 Z2690 100)⟩⟩,⟨⟨Z273,Z3823,(R Z6512 u94 94),Z273⟩,⟨Z1069,(R Z4817 u102 102),Z7424,Z1069⟩,⟨Z2034,Z5233,Z2034,Z2034⟩,⟨Z2981,(R Z5817 u106 106),Z2981,Z2981⟩⟩,⟨⟨Z474,Z4120,Z6692,Z474⟩,⟨Z1304,Z4917,(R Z7701 u94 94),Z1304⟩,⟨(R u108 (R Z2291 u106 106) 108),Z5337,(R u108 (R Z2291 u106 106) 108),(R u108 (R Z2291 u106 106) 108)⟩,⟨Z3183,Z5980,Z3183,Z3183⟩⟩,⟨⟨(R u79 Z647 79),Z4408,Z6936,(R u79 Z647 79)⟩,⟨Z1447,Z5031,Z1447,Z1447⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z5439 u87 87),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3325,Z6110,Z3325,Z3325⟩⟩⟩,⟨⟨⟨Z141,Z3663,Z6410,Z141⟩,⟨(R u82 Z902 82),(R Z4759 u102 102),Z7139,(R u82 Z902 82)⟩,⟨Z1886,(R Z5162 u102 102),Z1886,Z1886⟩,⟨(R u118 Z2781 118),(R Z5636 u106 106),(R u118 Z2781 118),(R u118 Z2781 118)⟩⟩,⟨⟨(R u15 Z309 15),Z3873,Z6548,(R u15 Z309 15)⟩,⟨(R u24 Z1135 24),Z4841,(R Z7468 u104 104),(R u24 Z1135 24)⟩,⟨Z2099,(R (R Z5278 u102 102) u106 106),Z2099,Z2099⟩,⟨Z3018,Z5836,Z3018,Z3018⟩⟩,⟨⟨(R Z507 u106 106),Z4188,Z6744,(R Z507 u106 106)⟩,⟨(R Z1337 u94 94),Z4939,Z7742,(R Z1337 u94 94)⟩,⟨Z2330,Z5357,Z2330,Z2330⟩,⟨(R Z3226 u94 94),Z6014,(R Z3226 u94 94),(R Z3226 u94 94)⟩⟩,⟨⟨Z692,Z4492,(R (R Z6985 u94 94) u104 104),Z692⟩,⟨Z1506,Z5047,Z1506,Z1506⟩,⟨(R u49 Z2512 49),(R (R Z5478 u87 87) u102 102),(R u49 Z2512 49),(R u49 Z2512 49)⟩,⟨Z3417,Z6140,Z3417,Z3417⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3505,(R Z6252 u94 94),(R u65 Z23 65)⟩,⟨(R u15 Z727 15),Z4644,(R Z7021 u104 104),(R u15 Z727 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5073 u87 87),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2596 49),(R Z5503 u87 87),(R u49 Z2596 49),(R u49 Z2596 49)⟩⟩,⟨⟨Z194,Z3719,Z6454,Z194⟩,⟨Z970,Z4782,Z7304,Z970⟩,⟨Z1933,Z5191,Z1933,Z1933⟩,⟨Z2859,Z5707,Z2859,Z2859⟩⟩,⟨⟨(R Z400 u88 88),Z3996,Z6599,(R Z400 u88 88)⟩,⟨Z1235,Z4882,(R Z7637 u94 94),Z1235⟩,⟨Z2146,Z5302,Z2146,Z2146⟩,⟨(R Z3096 u44 44),Z5860,(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨Z562,(R Z4280 u102 102),(R Z6829 u94 94),Z562⟩,⟨(R u32 Z1400 32),(R Z4965 u87 87),(R Z7800 u104 104),(R u32 Z1400 32)⟩,⟨Z2359,(R Z5398 u106 106),Z2359,Z2359⟩,⟨(R u127 Z3260 127),Z6054,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3575,Z6298,(R u65 Z63 65)⟩,⟨(R u79 Z750 79),Z4708,(R Z7075 u104 104),(R u79 Z750 79)⟩,⟨Z1783,(R Z5094 u87 87),Z1783,Z1783⟩,⟨Z2654,(R Z5551 u102 102),Z2654,Z2654⟩⟩,⟨⟨Z244,Z3763,Z6491,Z244⟩,⟨Z1006,(R Z4801 u87 87),(R Z7355 u104 104),Z1006⟩,⟨Z2003,(R Z5209 u87 87),Z2003,Z2003⟩,⟨(R u113 Z2952 113),(R Z5804 u102 102),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u65 Z441 65),Z4060,(R Z6644 u104 104),(R u65 Z441 65)⟩,⟨(R Z1285 u81 81),Z4898,(R Z7670 u104 104),(R Z1285 u81 81)⟩,⟨(R u108 Z2223 108),(R Z5323 u87 87),(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R u63 Z3140 63),Z5931,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z605,(R Z4348 u87 87),Z6893,Z605⟩,⟨Z1428,Z4997,Z1428,Z1428⟩,⟨(R (R Z2395 u102 102) u106 106),(R Z5419 u87 87),(R (R Z2395 u102 102) u106 106),(R (R Z2395 u102 102) u106 106)⟩,⟨(R u127 Z3292 127),Z6079,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3633,Z6334,(R u1 Z103 1)⟩,⟨(R u15 Z767 15),(R Z4744 u106 106),(R Z7120 u94 94),(R u15 Z767 15)⟩,⟨(R u108 (R u100 Z1853 100) 108),(R Z5129 u102 102),(R u108 (R u100 Z1853 100) 108),(R u108 (R u100 Z1853 100) 108)⟩,⟨(R Z2695 u114 114),Z5577,(R Z2695 u114 114),(R Z2695 u114 114)⟩⟩,⟨⟨Z284,Z3847,(R Z6522 u94 94),Z284⟩,⟨(R (R Z1075 u81 81) u87 87),Z4822,(R Z7434 u94 94),(R (R Z1075 u81 81) u87 87)⟩,⟨Z2044,Z5243,Z2044,Z2044⟩,⟨Z2989,(R Z5821 u106 106),Z2989,Z2989⟩⟩,⟨⟨Z481,(R Z4132 u87 87),Z6706,Z481⟩,⟨(R Z1312 u18 18),(R Z4922 u87 87),(R (R Z7712 u94 94) u104 104),(R Z1312 u18 18)⟩,⟨Z2302,(R Z5343 u102 102),Z2302,Z2302⟩,⟨(R Z3198 u54 54),(R Z5988 u94 94),(R Z3198 u54 54),(R Z3198 u54 54)⟩⟩,⟨⟨(R u79 Z658 79),(R Z4436 u102 102),Z6959,(R u79 Z658 79)⟩,⟨Z1457,Z5035,Z1457,Z1457⟩,⟨Z2468,(R (R Z5445 u87 87) u102 102),Z2468,Z2468⟩,⟨Z3352,Z6122,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R Z165 u36 36),Z3680,Z6416,(R Z165 u36 36)⟩,⟨(R (R u82 (R Z912 u81 81) 82) u114 114),Z4763,Z7151,(R (R u82 (R Z912 u81 81) 82) u114 114)⟩,⟨Z1894,Z5168,Z1894,Z1894⟩,⟨(R u118 (R (R Z2800 u102 102) u114 114) 118),Z5643,(R u118 (R (R Z2800 u102 102) u114 114) 118),(R u118 (R (R Z2800 u102 102) u114 114) 118)⟩⟩,⟨⟨(R u79 Z328 79),Z3878,Z6559,(R u79 Z328 79)⟩,⟨(R u24 Z1186 24),Z4847,Z7487,(R u24 Z1186 24)⟩,⟨Z2108,(R Z5282 u102 102),Z2108,Z2108⟩,⟨(R u127 Z3045 127),(R Z5841 u106 106),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R Z511 u106 106),Z4204,(R Z6768 u94 94),(R Z511 u106 106)⟩,⟨(R Z1364 u31 31),(R Z4945 u106 106),(R Z7750 u104 104),(R Z1364 u31 31)⟩,⟨Z2342,Z5361,Z2342,Z2342⟩,⟨(R u63 Z3237 63),Z6019,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z696,Z4508,(R Z6991 u94 94),Z696⟩,⟨Z1510,Z5051,Z1510,Z1510⟩,⟨(R u49 Z2517 49),(R Z5482 u87 87),(R u49 Z2517 49),(R u49 Z2517 49)⟩,⟨Z3433,Z6148,Z3433,Z3433⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3452,Z6159,(R u1 Z5 1)⟩,⟨Z708,(R Z4600 u102 102),Z6997,Z708⟩,⟨(R u32 Z1515 32),(R Z5058 u87 87),(R u32 Z1515 32),(R u32 Z1515 32)⟩,⟨(R u113 Z2531 113),(R (R Z5489 u87 87) u106 106),(R u113 Z2531 113),(R u113 Z2531 113)⟩⟩,⟨⟨(R u100 Z176 100),Z3690,Z6426,(R u100 Z176 100)⟩,⟨Z922,Z4768,Z7159,Z922⟩,⟨Z1913,(R Z5177 u106 106),Z1913,Z1913⟩,⟨Z2806,(R Z5678 u102 102),Z2806,Z2806⟩⟩,⟨⟨(R Z349 u87 87),Z3883,Z6571,(R Z349 u87 87)⟩,⟨(R u32 (R u24 Z1191 24) 32),(R Z4871 u102 102),(R Z7584 u94 94),(R u32 (R u24 Z1191 24) 32)⟩,⟨Z2128,Z5287,Z2128,Z2128⟩,⟨(R u127 Z3057 127),(R Z5848 u106 106),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u15 Z530 15),(R Z4228 u106 106),Z6785,(R u15 Z530 15)⟩,⟨Z1388,Z4950,Z7758,Z1388⟩,⟨Z2348,(R Z5385 u102 102),Z2348,Z2348⟩,⟨(R u127 Z3249 127),Z6030,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3525,Z6264,(R u65 Z30 65)⟩,⟨(R u15 Z735 15),(R Z4664 u106 106),Z7053,(R u15 Z735 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5080,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2622 113),(R Z5508 u87 87),(R u113 Z2622 113),(R u113 Z2622 113)⟩⟩,⟨⟨(R u1 Z212 1),Z3737,Z6462,(R u1 Z212 1)⟩,⟨Z979,Z4787,(R Z7336 u104 104),Z979⟩,⟨(R Z1945 u54 54),Z5196,(R Z1945 u54 54),(R Z1945 u54 54)⟩,⟨(R (R Z2910 u88 88) u104 104),(R Z5793 u102 102),(R (R Z2910 u88 88) u104 104),(R (R Z2910 u88 88) u104 104)⟩⟩,⟨⟨(R (R Z405 u88 88) u104 104),(R Z4024 u106 106),Z6614,(R (R Z405 u88 88) u104 104)⟩,⟨Z1262,(R Z4887 u106 106),(R Z7645 u104 104),Z1262⟩,⟨(R Z2158 u44 44),Z5310,(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨(R u108 Z3109 108),Z5868,(R u108 Z3109 108),(R u108 Z3109 108)⟩⟩,⟨⟨Z577,Z4300,Z6842,Z577⟩,⟨(R u32 Z1406 32),Z4974,(R Z7819 u104 104),(R u32 Z1406 32)⟩,⟨Z2364,Z5404,Z2364,Z2364⟩,⟨(R u63 Z3265 63),Z6062,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3595,Z6310,(R u65 Z68 65)⟩,⟨(R u79 Z755 79),Z4728,(R Z7096 u94 94),(R u79 Z755 79)⟩,⟨(R u100 Z1796 100),(R Z5100 u87 87),(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R Z2670 u36 36),(R Z5556 u102 102),(R Z2670 u36 36),(R Z2670 u36 36)⟩⟩,⟨⟨Z263,Z3773,(R Z6498 u94 94),Z263⟩,⟨Z1023,(R Z4808 u87 87),(R Z7377 u104 104),Z1023⟩,⟨(R Z2024 u104 104),(R Z5219 u87 87),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨Z2961,(R Z5810 u102 102),Z2961,Z2961⟩⟩,⟨⟨(R u65 Z452 65),Z4092,Z6663,(R u65 Z452 65)⟩,⟨Z1291,Z4903,Z7684,Z1291⟩,⟨(R u108 Z2275 108),Z5328,(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨(R u127 Z3154 127),Z5956,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z612,(R Z4368 u87 87),Z6920,Z612⟩,⟨Z1436,(R Z5024 u102 102),Z1436,Z1436⟩,⟨(R (R Z2400 u102 102) u106 106),(R Z5426 u87 87),(R (R Z2400 u102 102) u106 106),(R (R Z2400 u102 102) u106 106)⟩,⟨(R Z3316 u96 96),Z6091,(R Z3316 u96 96),(R Z3316 u96 96)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3642,Z6346,(R u65 Z118 65)⟩,⟨(R u79 Z789 79),Z4750,(R Z7127 u94 94),(R u79 Z789 79)⟩,⟨(R u108 (R u100 Z1864 100) 108),Z5136,(R u108 (R u100 Z1864 100) 108),(R u108 (R u100 Z1864 100) 108)⟩,⟨(R u118 (R u113 Z2727 113) 118),(R Z5621 u102 102),(R u118 (R u113 Z2727 113) 118),(R u118 (R u113 Z2727 113) 118)⟩⟩,⟨⟨(R Z295 u102 102),Z3860,Z6535,(R Z295 u102 102)⟩,⟨(R u24 Z1090 24),Z4830,(R Z7443 u94 94),(R u24 Z1090 24)⟩,⟨(R Z2052 u36 36),Z5250,(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨Z2998,Z5826,Z2998,Z2998⟩⟩,⟨⟨Z488,Z4160,Z6719,Z488⟩,⟨(R u82 Z1322 82),Z4932,(R Z7722 u94 94),(R u82 Z1322 82)⟩,⟨Z2317,Z5348,Z2317,Z2317⟩,⟨(R Z3203 u54 54),Z5995,(R Z3203 u54 54),(R Z3203 u54 54)⟩⟩,⟨⟨Z678,Z4456,Z6974,Z678⟩,⟨(R Z1496 u94 94),(R Z5040 u106 106),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2478,(R Z5452 u87 87),Z2478,Z2478⟩,⟨Z3372,Z6130,Z3372,Z3372⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3462,Z6168,(R u1 Z9 1)⟩,⟨(R Z718 u94 94),(R Z4616 u102 102),(R Z7009 u104 104),(R Z718 u94 94)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5064 u102 102),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2537 113),(R (R Z5493 u87 87) u106 106),(R u113 Z2537 113),(R u113 Z2537 113)⟩⟩,⟨⟨(R u100 Z182 100),Z3699,Z6438,(R u100 Z182 100)⟩,⟨Z952,Z4772,Z7169,Z952⟩,⟨(R Z1922 u102 102),Z5181,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u63 Z2826 63),(R Z5687 u106 106),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u24 Z365 24),Z3954,Z6580,(R u24 Z365 24)⟩,⟨(R u32 (R u24 Z1197 24) 32),(R Z4875 u102 102),(R Z7614 u104 104),(R u32 (R u24 Z1197 24) 32)⟩,⟨(R Z2134 u106 106),(R Z5294 u106 106),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨Z3068,Z5853,Z3068,Z3068⟩⟩,⟨⟨(R u79 Z544 79),Z4244,Z6792,(R u79 Z544 79)⟩,⟨Z1393,(R Z4954 u87 87),(R Z7778 u104 104),Z1393⟩,⟨Z2352,(R Z5389 u102 102),Z2352,Z2352⟩,⟨(R u127 Z3253 127),Z6040,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3555,Z6278,(R u1 Z36 1)⟩,⟨(R u79 Z743 79),Z4680,Z7062,(R u79 Z743 79)⟩,⟨(R Z1734 u36 36),Z5084,(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R u113 Z2633 113),Z5519,(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3746,Z6470,(R u65 Z226 65)⟩,⟨(R u24 Z989 24),Z4794,(R Z7345 u94 94),(R u24 Z989 24)⟩,⟨Z1978,Z5202,Z1978,Z1978⟩,⟨(R u49 Z2929 49),(R (R Z5797 u102 102) u106 106),(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R u1 Z414 1),Z4037,Z6620,(R u1 Z414 1)⟩,⟨Z1268,Z4891,Z7651,Z1268⟩,⟨Z2204,(R Z5314 u87 87),Z2204,Z2204⟩,⟨(R u108 Z3114 108),Z5879,(R u108 Z3114 108),(R u108 Z3114 108)⟩⟩,⟨⟨(R Z588 u44 44),Z4312,Z6870,(R Z588 u44 44)⟩,⟨(R u32 Z1411 32),Z4978,(R Z7831 u104 104),(R u32 Z1411 32)⟩,⟨Z2368,Z5412,Z2368,Z2368⟩,⟨(R u63 Z3269 63),Z6067,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨Z88,Z3614,Z6316,Z88⟩,⟨(R u15 Z760 15),Z4735,Z7108,(R u15 Z760 15)⟩,⟨(R u100 Z1800 100),(R Z5108 u106 106),(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨(R u100 Z2679 100),Z5563,(R u100 Z2679 100),(R u100 Z2679 100)⟩⟩,⟨⟨Z270,Z3795,(R (R Z6507 u94 94) u104 104),Z270⟩,⟨Z1048,(R Z4812 u87 87),Z7387,Z1048⟩,⟨Z2029,(R Z5226 u102 102),Z2029,Z2029⟩,⟨Z2977,(R Z5814 u102 102),Z2977,Z2977⟩⟩,⟨⟨Z463,Z4108,Z6672,Z463⟩,⟨Z1298,(R Z4912 u102 102),(R Z7693 u94 94),Z1298⟩,⟨(R u108 (R u100 Z2286 100) 108),Z5334,(R u108 (R u100 Z2286 100) 108),(R u108 (R u100 Z2286 100) 108)⟩,⟨(R u127 Z3165 127),Z5968,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u15 Z634 15),(R Z4396 u106 106),Z6933,(R u15 Z634 15)⟩,⟨(R Z1443 u96 96),(R Z5028 u102 102),(R Z1443 u96 96),(R Z1443 u96 96)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z5430 u87 87),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3320,Z6100,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3649,Z6404,(R u65 Z129 65)⟩,⟨(R u49 (R u1 Z830 1) 49),Z4754,Z7133,(R u49 (R u1 Z830 1) 49)⟩,⟨Z1874,(R Z5159 u102 102),Z1874,Z1874⟩,⟨(R u113 Z2738 113),(R Z5625 u106 106),(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R Z299 u102 102),Z3866,Z6540,(R Z299 u102 102)⟩,⟨(R u118 (R u82 Z1121 82) 118),Z4836,Z7452,(R u118 (R u82 Z1121 82) 118)⟩,⟨Z2086,Z5256,Z2086,Z2086⟩,⟨(R (R Z3015 u106 106) u114 114),Z5833,(R (R Z3015 u106 106) u114 114),(R (R Z3015 u106 106) u114 114)⟩⟩,⟨⟨Z499,Z4176,(R Z6737 u94 94),Z499⟩,⟨(R u82 Z1329 82),Z4936,Z7735,(R u82 Z1329 82)⟩,⟨Z2326,(R Z5354 u102 102),Z2326,Z2326⟩,⟨Z3215,(R Z6004 u104 104),Z3215,Z3215⟩⟩,⟨⟨Z689,(R Z4480 u102 102),Z6979,Z689⟩,⟨(R u32 Z1502 32),Z5044,(R u32 Z1502 32),(R u32 Z1502 32)⟩,⟨(R Z2504 u104 104),(R (R Z5475 u87 87) u102 102),(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨Z3380,Z6136,Z3380,Z3380⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3498,Z6246,(R u65 Z19 65)⟩,⟨(R Z722 u94 94),Z4632,(R Z7016 u104 104),(R Z722 u94 94)⟩,⟨Z1659,Z5070,Z1659,Z1659⟩,⟨(R u49 Z2549 49),(R Z5500 u87 87),(R u49 Z2549 49),(R u49 Z2549 49)⟩⟩,⟨⟨(R u100 Z186 100),Z3710,Z6448,(R u100 Z186 100)⟩,⟨(R (R Z966 u81 81) u87 87),Z4778,Z7297,(R (R Z966 u81 81) u87 87)⟩,⟨Z1928,Z5187,Z1928,Z1928⟩,⟨(R u127 Z2846 127),Z5694,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨Z375,Z3988,Z6591,Z375⟩,⟨(R u24 Z1201 24),Z4879,(R Z7634 u94 94),(R u24 Z1201 24)⟩,⟨Z2143,Z5299,Z2143,Z2143⟩,⟨Z3086,Z5857,Z3086,Z3086⟩⟩,⟨⟨(R u79 Z555 79),Z4260,Z6825,(R u79 Z555 79)⟩,⟨Z1397,(R Z4962 u87 87),Z7793,Z1397⟩,⟨Z2356,Z5395,Z2356,Z2356⟩,⟨(R u127 Z3257 127),Z6050,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3566,Z6290,(R u1 Z42 1)⟩,⟨(R u79 Z747 79),Z4696,(R Z7071 u94 94),(R u79 Z747 79)⟩,⟨(R (R (R Z1763 u102 102) u106 106) u114 114),(R Z5088 u87 87),(R (R (R Z1763 u102 102) u106 106) u114 114),(R (R (R Z1763 u102 102) u106 106) u114 114)⟩,⟨Z2645,Z5528,Z2645,Z2645⟩⟩,⟨⟨(R u65 Z237 65),Z3760,Z6482,(R u65 Z237 65)⟩,⟨(R u82 Z1000 82),Z4798,(R Z7350 u94 94),(R u82 Z1000 82)⟩,⟨Z1989,Z5206,Z1989,Z1989⟩,⟨(R u113 Z2943 113),(R (R Z5801 u102 102) u106 106),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u65 Z434 65),Z4048,(R Z6632 u104 104),(R u65 Z434 65)⟩,⟨Z1277,Z4895,Z7666,Z1277⟩,⟨(R u108 Z2217 108),(R (R Z5320 u87 87) u106 106),(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R u63 Z3127 63),(R Z5911 u94 94),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u108 Z595 108),(R (R Z4336 u87 87) u102 102),Z6889,(R u108 Z595 108)⟩,⟨Z1422,Z4988,Z7850,Z1422⟩,⟨Z2378,Z5416,Z2378,Z2378⟩,⟨(R u63 (R u32 Z3273 32) 63),Z6072,(R u63 (R u32 Z3273 32) 63),(R u63 (R u32 Z3273 32) 63)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3619,(R Z6322 u104 104),(R u1 Z92 1)⟩,⟨(R u32 (R u15 Z764 15) 32),Z4739,Z7115,(R u32 (R u15 Z764 15) 32)⟩,⟨(R u100 Z1847 100),(R Z5120 u106 106),(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨Z2691,(R Z5571 u106 106),Z2691,Z2691⟩⟩,⟨⟨Z275,Z3830,(R Z6518 u94 94),Z275⟩,⟨(R (R Z1070 u81 81) u87 87),Z4818,Z7426,(R (R Z1070 u81 81) u87 87)⟩,⟨Z2038,Z5235,Z2038,Z2038⟩,⟨Z2984,(R Z5818 u106 106),Z2984,Z2984⟩⟩,⟨⟨Z475,Z4121,Z6698,Z475⟩,⟨Z1307,Z4918,(R (R Z7705 u94 94) u104 104),Z1307⟩,⟨Z2295,Z5338,Z2295,Z2295⟩,⟨Z3184,Z5982,Z3184,Z3184⟩⟩,⟨⟨(R u79 Z648 79),Z4412,Z6937,(R u79 Z648 79)⟩,⟨Z1452,Z5032,Z1452,Z1452⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z5440 u87 87),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3326,Z6112,Z3326,Z3326⟩⟩⟩,⟨⟨⟨Z158,Z3666,Z6411,Z158⟩,⟨(R u82 Z904 82),Z4760,(R Z7145 u104 104),(R u82 Z904 82)⟩,⟨Z1891,(R Z5163 u102 102),Z1891,Z1891⟩,⟨(R u118 Z2783 118),Z5638,(R u118 Z2783 118),(R u118 Z2783 118)⟩⟩,⟨⟨(R u15 Z315 15),Z3874,Z6555,(R u15 Z315 15)⟩,⟨(R Z1155 u31 31),(R Z4842 u106 106),(R Z7470 u104 104),(R Z1155 u31 31)⟩,⟨Z2104,(R Z5279 u102 102),Z2104,Z2104⟩,⟨(R u63 Z3024 63),(R Z5838 u106 106),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R Z508 u106 106),Z4192,Z6747,(R Z508 u106 106)⟩,⟨Z1341,Z4940,Z7744,Z1341⟩,⟨Z2331,Z5358,Z2331,Z2331⟩,⟨(R u63 Z3232 63),Z6015,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z693,Z4496,(R Z6986 u94 94),Z693⟩,⟨Z1507,Z5048,Z1507,Z1507⟩,⟨(R u49 Z2514 49),(R (R Z5479 u87 87) u102 102),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3418,(R Z6144 u104 104),Z3418,Z3418⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3517,Z6254,(R u65 Z24 65)⟩,⟨(R u15 Z728 15),Z4648,Z7023,(R u15 Z728 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5074,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2597 49),(R Z5504 u87 87),(R u49 Z2597 49),(R u49 Z2597 49)⟩⟩,⟨⟨(R u1 Z200 1),Z3722,Z6455,(R u1 Z200 1)⟩,⟨(R u24 Z975 24),Z4783,Z7306,(R u24 Z975 24)⟩,⟨Z1935,Z5192,Z1935,Z1935⟩,⟨(R u24 Z2866 24),(R (R Z5789 u102 102) u106 106),(R u24 Z2866 24),(R u24 Z2866 24)⟩⟩,⟨⟨(R Z401 u104 104),Z3997,Z6600,(R Z401 u104 104)⟩,⟨Z1236,(R Z4883 u106 106),(R Z7639 u94 94),Z1236⟩,⟨Z2153,Z5303,Z2153,Z2153⟩,⟨(R u108 Z3100 108),Z5862,(R u108 Z3100 108),(R u108 Z3100 108)⟩⟩,⟨⟨Z565,Z4284,(R Z6831 u94 94),Z565⟩,⟨(R u32 Z1401 32),Z4966,(R Z7802 u104 104),(R u32 Z1401 32)⟩,⟨Z2360,(R Z5399 u106 106),Z2360,Z2360⟩,⟨(R u127 Z3261 127),Z6056,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),Z3578,Z6300,(R u82 (R u65 Z64 65) 82)⟩,⟨(R u79 Z751 79),Z4712,Z7078,(R u79 Z751 79)⟩,⟨(R Z1786 u36 36),(R (R Z5095 u87 87) u106 106),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨Z2656,(R (R Z5552 u102 102) u106 106),Z2656,Z2656⟩⟩,⟨⟨Z247,Z3764,Z6492,Z247⟩,⟨(R u82 Z1010 82),(R (R Z4804 u87 87) u102 102),Z7356,(R u82 Z1010 82)⟩,⟨Z2015,(R Z5210 u87 87),Z2015,Z2015⟩,⟨(R u113 Z2953 113),(R Z5805 u102 102),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4064 u87 87),(R Z6650 u104 104),(R u65 Z446 65)⟩,⟨(R Z1286 u81 81),Z4899,(R Z7672 u104 104),(R Z1286 u81 81)⟩,⟨(R u108 Z2224 108),(R Z5324 u87 87),(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨Z3149,Z5939,Z3149,Z3149⟩⟩,⟨⟨(R u108 Z606 108),(R Z4352 u87 87),Z6895,(R u108 Z606 108)⟩,⟨Z1429,Z5001,Z1429,Z1429⟩,⟨(R (R Z2396 u102 102) u106 106),(R (R Z5422 u87 87) u102 102),(R (R Z2396 u102 102) u106 106),(R (R Z2396 u102 102) u106 106)⟩,⟨(R u127 Z3293 127),Z6080,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3635,Z6335,(R u1 Z104 1)⟩,⟨(R u32 (R u15 Z768 15) 32),Z4746,(R (R Z7121 u94 94) u104 104),(R u32 (R u15 Z768 15) 32)⟩,⟨(R u100 Z1854 100),(R Z5131 u106 106),(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨Z2700,Z5580,Z2700,Z2700⟩⟩,⟨⟨Z285,Z3848,(R Z6524 u94 94),Z285⟩,⟨Z1076,Z4823,(R Z7436 u94 94),Z1076⟩,⟨Z2045,Z5244,Z2045,Z2045⟩,⟨Z2990,(R Z5822 u106 106),Z2990,Z2990⟩⟩,⟨⟨Z483,Z4136,Z6707,Z483⟩,⟨(R Z1314 u18 18),Z4923,(R (R Z7714 u94 94) u104 104),(R Z1314 u18 18)⟩,⟨Z2303,Z5344,Z2303,Z2303⟩,⟨(R Z3199 u54 54),Z5990,(R Z3199 u54 54),(R Z3199 u54 54)⟩⟩,⟨⟨(R u79 Z659 79),Z4440,(R Z6960 u94 94),(R u79 Z659 79)⟩,⟨(R Z1470 u31 31),(R Z5036 u106 106),(R Z1470 u31 31),(R Z1470 u31 31)⟩,⟨Z2469,(R Z5446 u87 87),Z2469,Z2469⟩,⟨Z3353,Z6123,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R Z166 u36 36),Z3682,Z6418,(R Z166 u36 36)⟩,⟨(R (R u82 (R Z913 u81 81) 82) u114 114),Z4764,(R Z7152 u104 104),(R (R u82 (R Z913 u81 81) 82) u114 114)⟩,⟨Z1896,Z5169,Z1896,Z1896⟩,⟨(R u118 (R Z2801 u114 114) 118),Z5648,(R u118 (R Z2801 u114 114) 118),(R u118 (R Z2801 u114 114) 118)⟩⟩,⟨⟨(R u79 Z331 79),Z3879,Z6560,(R u79 Z331 79)⟩,⟨(R u32 (R u24 Z1187 24) 32),Z4848,(R Z7567 u94 94),(R u32 (R u24 Z1187 24) 32)⟩,⟨Z2109,(R Z5283 u102 102),Z2109,Z2109⟩,⟨(R u127 Z3049 127),(R Z5842 u106 106),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z512,Z4208,Z6780,Z512⟩,⟨(R Z1366 u31 31),Z4946,(R Z7751 u104 104),(R Z1366 u31 31)⟩,⟨Z2343,Z5362,Z2343,Z2343⟩,⟨(R u63 Z3239 63),Z6020,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨Z697,Z4512,Z6992,Z697⟩,⟨(R u32 Z1511 32),Z5052,(R u32 Z1511 32),(R u32 Z1511 32)⟩,⟨(R u49 Z2518 49),(R Z5484 u87 87),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3434,Z6154,Z3434,Z3434⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3456,Z6160,(R u1 Z6 1)⟩,⟨Z710,(R Z4604 u102 102),Z6998,Z710⟩,⟨(R u32 Z1516 32),Z5059,(R u32 Z1516 32),(R u32 Z1516 32)⟩,⟨(R u113 Z2532 113),(R (R Z5490 u87 87) u106 106),(R u113 Z2532 113),(R u113 Z2532 113)⟩⟩,⟨⟨(R u100 Z177 100),Z3691,Z6428,(R u100 Z177 100)⟩,⟨Z940,(R Z4769 u87 87),Z7160,Z940⟩,⟨(R Z1918 u102 102),Z5178,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u63 Z2814 63),(R Z5679 u102 102),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨Z353,Z3885,Z6572,Z353⟩,⟨(R u24 Z1192 24),(R Z4872 u102 102),(R Z7587 u94 94),(R u24 Z1192 24)⟩,⟨(R Z2130 u106 106),Z5288,(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u127 Z3061 127),(R Z5849 u106 106),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u15 Z531 15),Z4232,(R Z6786 u104 104),(R u15 Z531 15)⟩,⟨Z1389,Z4951,Z7763,Z1389⟩,⟨Z2349,(R Z5386 u102 102),Z2349,Z2349⟩,⟨(R u127 Z3250 127),Z6031,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3536,(R Z6266 u104 104),(R u65 Z32 65)⟩,⟨(R u15 Z737 15),(R Z4668 u106 106),(R Z7057 u94 94),(R u15 Z737 15)⟩,⟨Z1712,(R Z5081 u106 106),Z1712,Z1712⟩,⟨(R u113 Z2623 113),(R Z5514 u106 106),(R u113 Z2623 113),(R u113 Z2623 113)⟩⟩,⟨⟨(R u1 Z213 1),Z3738,Z6464,(R u1 Z213 1)⟩,⟨Z980,(R Z4790 u102 102),Z7339,Z980⟩,⟨(R Z1948 u54 54),(R Z5199 u102 102),(R Z1948 u54 54),(R Z1948 u54 54)⟩,⟨Z2912,(R Z5794 u102 102),Z2912,Z2912⟩⟩,⟨⟨Z406,Z4028,Z6615,Z406⟩,⟨Z1264,(R Z4888 u106 106),Z7646,Z1264⟩,⟨(R Z2159 u44 44),Z5311,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R u108 Z3111 108),Z5869,(R u108 Z3111 108),(R u108 Z3111 108)⟩⟩,⟨⟨Z579,Z4301,Z6844,Z579⟩,⟨(R u32 Z1407 32),Z4975,(R Z7822 u104 104),(R u32 Z1407 32)⟩,⟨Z2365,Z5405,Z2365,Z2365⟩,⟨(R u63 Z3266 63),Z6063,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),Z3596,Z6311,(R u82 (R u65 Z69 65) 82)⟩,⟨(R u79 Z757 79),Z4732,(R Z7100 u104 104),(R u79 Z757 79)⟩,⟨(R u100 Z1797 100),(R Z5101 u87 87),(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R Z2671 u36 36),(R Z5558 u102 102),(R Z2671 u36 36),(R Z2671 u36 36)⟩⟩,⟨⟨Z267,Z3774,(R Z6500 u94 94),Z267⟩,⟨Z1038,(R Z4809 u87 87),(R Z7379 u104 104),Z1038⟩,⟨(R Z2025 u104 104),(R Z5220 u87 87),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨Z2965,(R Z5811 u102 102),Z2965,Z2965⟩⟩,⟨⟨Z455,(R Z4096 u106 106),Z6664,Z455⟩,⟨Z1292,Z4905,(R Z7689 u94 94),Z1292⟩,⟨(R u108 (R u100 Z2276 100) 108),(R Z5331 u102 102),(R u108 (R u100 Z2276 100) 108),(R u108 (R u100 Z2276 100) 108)⟩,⟨(R u127 Z3162 127),Z5958,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z618,Z4372,(R Z6921 u94 94),Z618⟩,⟨Z1440,(R Z5025 u102 102),Z1440,Z1440⟩,⟨Z2401,(R Z5427 u87 87),Z2401,Z2401⟩,⟨Z3317,Z6092,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3644,Z6347,(R u65 Z126 65)⟩,⟨(R u79 Z791 79),Z4751,Z7129,(R u79 Z791 79)⟩,⟨(R (R u100 Z1867 100) u104 104),Z5137,(R (R u100 Z1867 100) u104 104),(R (R u100 Z1867 100) u104 104)⟩,⟨(R u118 (R u113 Z2731 113) 118),(R Z5622 u102 102),(R u118 (R u113 Z2731 113) 118),(R u118 (R u113 Z2731 113) 118)⟩⟩,⟨⟨(R Z296 u102 102),Z3861,Z6536,(R Z296 u102 102)⟩,⟨(R u82 Z1108 82),(R Z4831 u106 106),(R Z7446 u104 104),(R u82 Z1108 82)⟩,⟨(R Z2055 u36 36),(R Z5251 u106 106),(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨Z3004,Z5827,Z3004,Z3004⟩⟩,⟨⟨Z491,(R Z4164 u106 106),(R Z6720 u94 94),Z491⟩,⟨(R u82 Z1323 82),Z4933,(R Z7727 u94 94),(R u82 Z1323 82)⟩,⟨Z2318,Z5349,Z2318,Z2318⟩,⟨(R u118 Z3208 118),Z5996,(R u118 Z3208 118),(R u118 Z3208 118)⟩⟩,⟨⟨Z685,Z4460,(R Z6975 u104 104),Z685⟩,⟨(R Z1497 u94 94),(R Z5041 u106 106),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R Z2479 u44 44),(R Z5453 u87 87),(R Z2479 u44 44),(R Z2479 u44 44)⟩,⟨Z3373,Z6131,Z3373,Z3373⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3463,Z6234,(R u1 Z12 1)⟩,⟨Z719,(R Z4620 u102 102),Z7010,Z719⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5065,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R (R u113 (R Z2540 u81 81) 113) u114 114),(R Z5495 u87 87),(R (R u113 (R Z2540 u81 81) 113) u114 114),(R (R u113 (R Z2540 u81 81) 113) u114 114)⟩⟩,⟨⟨(R u100 Z183 100),Z3703,Z6440,(R u100 Z183 100)⟩,⟨Z963,(R Z4775 u102 102),Z7171,Z963⟩,⟨Z1923,Z5182,Z1923,Z1923⟩,⟨(R u127 Z2834 127),(R Z5689 u106 106),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨Z366,Z3976,Z6586,Z366⟩,⟨(R u24 Z1198 24),(R Z4876 u106 106),(R Z7615 u104 104),(R u24 Z1198 24)⟩,⟨Z2135,(R Z5295 u106 106),Z2135,Z2135⟩,⟨Z3071,Z5854,Z3071,Z3071⟩⟩,⟨⟨(R u79 Z545 79),Z4248,(R Z6818 u94 94),(R u79 Z545 79)⟩,⟨Z1394,(R (R Z4957 u87 87) u102 102),(R Z7781 u104 104),Z1394⟩,⟨Z2353,(R Z5390 u106 106),Z2353,Z2353⟩,⟨(R u127 Z3254 127),Z6042,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3557,Z6280,(R u1 Z37 1)⟩,⟨(R u79 Z744 79),Z4684,Z7067,(R u79 Z744 79)⟩,⟨(R Z1735 u36 36),Z5085,(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u113 Z2634 113),(R Z5523 u102 102),(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3756,Z6472,(R u65 Z227 65)⟩,⟨Z990,Z4795,(R (R Z7346 u94 94) u104 104),Z990⟩,⟨Z1980,Z5203,Z1980,Z1980⟩,⟨(R u49 Z2930 49),(R (R Z5798 u102 102) u106 106),(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u1 Z415 1),Z4039,Z6626,(R u1 Z415 1)⟩,⟨Z1271,Z4892,Z7656,Z1271⟩,⟨(R Z2210 u44 44),(R Z5315 u87 87),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R u108 Z3117 108),Z5883,(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩,⟨⟨(R Z589 u44 44),(R Z4316 u87 87),Z6873,(R Z589 u44 44)⟩,⟨(R u32 Z1412 32),Z4983,Z7837,(R u32 Z1412 32)⟩,⟨Z2369,Z5413,Z2369,Z2369⟩,⟨(R u63 Z3270 63),Z6068,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3615,Z6318,(R u1 Z89 1)⟩,⟨(R u32 (R u15 Z761 15) 32),(R Z4736 u87 87),Z7110,(R u32 (R u15 Z761 15) 32)⟩,⟨Z1808,Z5111,Z1808,Z1808⟩,⟨(R u100 Z2681 100),(R Z5567 u106 106),(R u100 Z2681 100),(R u100 Z2681 100)⟩⟩,⟨⟨Z271,Z3799,(R (R Z6508 u94 94) u104 104),Z271⟩,⟨Z1057,Z4813,Z7420,Z1057⟩,⟨Z2032,(R Z5228 u106 106),Z2032,Z2032⟩,⟨Z2978,(R Z5815 u102 102),Z2978,Z2978⟩⟩,⟨⟨Z471,Z4112,Z6690,Z471⟩,⟨Z1300,Z4913,(R Z7694 u94 94),Z1300⟩,⟨(R u108 Z2287 108),Z5335,(R u108 Z2287 108),(R u108 Z2287 108)⟩,⟨(R u127 Z3166 127),Z5970,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u79 Z645 79),Z4400,Z6934,(R u79 Z645 79)⟩,⟨(R Z1445 u96 96),(R Z5029 u106 106),(R Z1445 u96 96),(R Z1445 u96 96)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z5431 u87 87),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3321,Z6106,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3651,(R Z6406 u94 94),(R u65 Z130 65)⟩,⟨(R u49 (R u1 Z831 1) 49),Z4755,Z7134,(R u49 (R u1 Z831 1) 49)⟩,⟨Z1875,(R Z5160 u102 102),Z1875,Z1875⟩,⟨(R u113 Z2739 113),Z5628,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨Z300,Z3868,(R Z6544 u104 104),Z300⟩,⟨(R u24 Z1130 24),Z4837,Z7464,(R u24 Z1130 24)⟩,⟨Z2095,Z5257,Z2095,Z2095⟩,⟨(R (R Z3016 u106 106) u114 114),Z5834,(R (R Z3016 u106 106) u114 114),(R (R Z3016 u106 106) u114 114)⟩⟩,⟨⟨Z502,Z4180,Z6738,Z502⟩,⟨Z1330,(R Z4937 u87 87),Z7740,Z1330⟩,⟨Z2327,Z5355,Z2327,Z2327⟩,⟨(R u118 Z3217 118),Z6007,(R u118 Z3217 118),(R u118 Z3217 118)⟩⟩,⟨⟨Z690,Z4484,Z6981,Z690⟩,⟨(R u32 Z1503 32),Z5045,(R u32 Z1503 32),(R u32 Z1503 32)⟩,⟨(R u49 Z2509 49),(R (R Z5476 u87 87) u102 102),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3395,Z6138,Z3395,Z3395⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3500,Z6248,(R u65 Z20 65)⟩,⟨(R Z723 u94 94),Z4636,(R Z7018 u104 104),(R Z723 u94 94)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5071,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2594,(R Z5501 u87 87),Z2594,Z2594⟩⟩,⟨⟨(R u100 Z187 100),Z3716,(R Z6450 u94 94),(R u100 Z187 100)⟩,⟨(R Z967 u81 81),Z4780,Z7298,(R Z967 u81 81)⟩,⟨Z1929,Z5188,Z1929,Z1929⟩,⟨(R u127 Z2849 127),Z5701,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨Z380,(R Z3992 u87 87),Z6592,Z380⟩,⟨(R u32 (R u24 Z1202 24) 32),Z4880,(R Z7635 u94 94),(R u32 (R u24 Z1202 24) 32)⟩,⟨Z2144,Z5300,Z2144,Z2144⟩,⟨(R Z3092 u44 44),Z5858,(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨(R u79 Z556 79),Z4264,Z6826,(R u79 Z556 79)⟩,⟨Z1398,(R Z4963 u87 87),(R Z7797 u104 104),Z1398⟩,⟨Z2357,Z5396,Z2357,Z2357⟩,⟨(R u127 Z3258 127),Z6051,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3569,Z6291,(R u1 Z44 1)⟩,⟨(R u79 Z748 79),Z4700,Z7072,(R u79 Z748 79)⟩,⟨Z1765,(R Z5090 u87 87),Z1765,Z1765⟩,⟨Z2647,Z5529,Z2647,Z2647⟩⟩,⟨⟨(R u65 Z238 65),Z3761,Z6484,(R u65 Z238 65)⟩,⟨Z1004,(R Z4799 u87 87),(R Z7352 u94 94),Z1004⟩,⟨Z2001,Z5207,Z2001,Z2001⟩,⟨(R u113 Z2946 113),(R Z5802 u102 102),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u65 Z437 65),Z4052,(R Z6638 u104 104),(R u65 Z437 65)⟩,⟨(R Z1282 u81 81),Z4896,(R Z7667 u104 104),(R Z1282 u81 81)⟩,⟨(R u108 Z2218 108),(R Z5321 u87 87),(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨(R u63 Z3128 63),Z5915,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u108 Z600 108),(R Z4340 u87 87),(R Z6890 u94 94),(R u108 Z600 108)⟩,⟨Z1423,Z4989,Z1423,Z1423⟩,⟨Z2384,Z5417,Z2384,Z2384⟩,⟨(R u63 (R u32 Z3274 32) 63),(R Z6076 u104 104),(R u63 (R u32 Z3274 32) 63),(R u63 (R u32 Z3274 32) 63)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3620,(R Z6323 u104 104),(R u1 Z100 1)⟩,⟨(R u15 Z765 15),(R Z4742 u102 102),Z7117,(R u15 Z765 15)⟩,⟨(R u100 Z1848 100),Z5121,(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R u100 Z2692 100),Z5572,(R u100 Z2692 100),(R u100 Z2692 100)⟩⟩,⟨⟨Z276,Z3842,(R Z6519 u94 94),Z276⟩,⟨(R (R Z1071 u81 81) u87 87),(R Z4819 u106 106),(R Z7427 u104 104),(R (R Z1071 u81 81) u87 87)⟩,⟨Z2039,(R Z5238 u102 102),Z2039,Z2039⟩,⟨Z2986,(R Z5819 u106 106),Z2986,Z2986⟩⟩,⟨⟨Z478,Z4124,Z6699,Z478⟩,⟨(R Z1309 u18 18),Z4920,(R Z7708 u94 94),(R Z1309 u18 18)⟩,⟨Z2300,Z5339,Z2300,Z2300⟩,⟨Z3189,Z5984,Z3189,Z3189⟩⟩,⟨⟨(R u79 Z656 79),Z4420,Z6943,(R u79 Z656 79)⟩,⟨Z1453,Z5033,Z1453,Z1453⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z5441 u87 87),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3327,Z6118,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3668,Z6412,(R Z163 u36 36)⟩,⟨(R u82 Z907 82),(R Z4761 u106 106),Z7146,(R u82 Z907 82)⟩,⟨Z1892,(R Z5164 u102 102),Z1892,Z1892⟩,⟨(R u118 Z2788 118),Z5639,(R u118 Z2788 118),(R u118 Z2788 118)⟩⟩,⟨⟨(R u15 Z318 15),Z3875,Z6556,(R u15 Z318 15)⟩,⟨(R u32 (R u24 Z1184 24) 32),Z4845,(R Z7471 u104 104),(R u32 (R u24 Z1184 24) 32)⟩,⟨Z2105,(R Z5280 u102 102),Z2105,Z2105⟩,⟨(R u63 Z3025 63),(R Z5839 u106 106),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R Z509 u106 106),(R Z4196 u87 87),Z6764,(R Z509 u106 106)⟩,⟨Z1343,(R Z4943 u102 102),Z7747,Z1343⟩,⟨Z2338,Z5359,Z2338,Z2338⟩,⟨(R u63 Z3233 63),Z6016,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z694,Z4500,(R Z6988 u94 94),Z694⟩,⟨Z1508,Z5049,Z1508,Z1508⟩,⟨(R u49 Z2515 49),(R (R Z5480 u87 87) u102 102),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3420,Z6146,Z3420,Z3420⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3519,Z6255,(R u65 Z25 65)⟩,⟨(R u15 Z730 15),(R Z4652 u106 106),Z7026,(R u15 Z730 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5075,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2598 49),(R Z5505 u87 87),(R u49 Z2598 49),(R u49 Z2598 49)⟩⟩,⟨⟨(R u1 Z201 1),Z3724,Z6456,(R u1 Z201 1)⟩,⟨(R u24 Z976 24),(R Z4784 u87 87),(R Z7321 u94 94),(R u24 Z976 24)⟩,⟨Z1937,(R Z5193 u87 87),Z1937,Z1937⟩,⟨(R u24 Z2878 24),(R Z5790 u102 102),(R u24 Z2878 24),(R u24 Z2878 24)⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),Z4000,(R Z6604 u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨Z1254,(R Z4884 u106 106),(R Z7640 u94 94),Z1254⟩,⟨Z2154,Z5307,Z2154,Z2154⟩,⟨Z3101,Z5863,Z3101,Z3101⟩⟩,⟨⟨Z567,(R Z4288 u106 106),(R (R Z6832 u94 94) u104 104),Z567⟩,⟨Z1402,(R Z4970 u102 102),Z7804,Z1402⟩,⟨Z2361,(R Z5400 u106 106),Z2361,Z2361⟩,⟨(R u127 Z3262 127),(R Z6058 u94 94),(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3579,Z6302,(R u65 Z65 65)⟩,⟨(R u79 Z752 79),Z4716,Z7079,(R u79 Z752 79)⟩,⟨(R Z1787 u36 36),(R Z5097 u87 87),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2658,(R Z5553 u102 102),Z2658,Z2658⟩⟩,⟨⟨Z249,Z3765,(R Z6494 u94 94),Z249⟩,⟨(R u82 Z1011 82),(R Z4805 u87 87),Z7361,(R u82 Z1011 82)⟩,⟨Z2016,(R (R Z5213 u87 87) u102 102),Z2016,Z2016⟩,⟨(R u113 Z2955 113),(R Z5806 u102 102),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u65 Z447 65),Z4072,(R Z6652 u104 104),(R u65 Z447 65)⟩,⟨(R Z1287 u81 81),Z4900,Z7674,(R Z1287 u81 81)⟩,⟨Z2241,(R Z5325 u87 87),Z2241,Z2241⟩,⟨(R u127 Z3151 127),Z5943,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u108 Z607 108),(R Z4356 u87 87),Z6897,(R u108 Z607 108)⟩,⟨Z1430,(R Z5021 u102 102),Z1430,Z1430⟩,⟨(R Z2397 u106 106),(R Z5423 u87 87),(R Z2397 u106 106),(R Z2397 u106 106)⟩,⟨(R u127 Z3295 127),Z6087,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3637,Z6336,(R u65 Z115 65)⟩,⟨(R u79 Z785 79),Z4747,(R Z7122 u94 94),(R u79 Z785 79)⟩,⟨(R u108 (R u100 Z1858 100) 108),Z5132,(R u108 (R u100 Z1858 100) 108),(R u108 (R u100 Z1858 100) 108)⟩,⟨(R u49 Z2712 49),Z5581,(R u49 Z2712 49),(R u49 Z2712 49)⟩⟩,⟨⟨Z287,Z3854,(R Z6530 u94 94),Z287⟩,⟨(R u24 Z1078 24),Z4824,(R (R Z7437 u94 94) u104 104),(R u24 Z1078 24)⟩,⟨Z2046,Z5245,Z2046,Z2046⟩,⟨Z2991,Z5823,Z2991,Z2991⟩⟩,⟨⟨Z484,Z4140,Z6708,Z484⟩,⟨(R u82 Z1316 82),Z4924,(R (R Z7715 u94 94) u104 104),(R u82 Z1316 82)⟩,⟨Z2304,(R Z5345 u106 106),Z2304,Z2304⟩,⟨Z3200,Z5991,Z3200,Z3200⟩⟩,⟨⟨(R u79 Z660 79),(R Z4444 u106 106),Z6963,(R u79 Z660 79)⟩,⟨(R Z1471 u31 31),(R Z5037 u106 106),(R Z1471 u31 31),(R Z1471 u31 31)⟩,⟨(R Z2475 u44 44),(R (R Z5447 u87 87) u106 106),(R Z2475 u44 44),(R Z2475 u44 44)⟩,⟨Z3355,Z6124,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R Z167 u36 36),Z3684,Z6419,(R Z167 u36 36)⟩,⟨(R (R u82 (R Z914 u81 81) 82) u114 114),Z4765,(R Z7154 u104 104),(R (R u82 (R Z914 u81 81) 82) u114 114)⟩,⟨Z1897,(R Z5173 u106 106),Z1897,Z1897⟩,⟨(R u118 (R (R Z2802 u102 102) u114 114) 118),Z5650,(R u118 (R (R Z2802 u102 102) u114 114) 118),(R u118 (R (R Z2802 u102 102) u114 114) 118)⟩⟩,⟨⟨(R u79 Z335 79),Z3880,Z6566,(R u79 Z335 79)⟩,⟨(R u24 Z1188 24),(R Z4868 u102 102),(R Z7571 u104 104),(R u24 Z1188 24)⟩,⟨Z2121,(R Z5284 u102 102),Z2121,Z2121⟩,⟨(R u127 Z3050 127),(R Z5843 u106 106),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u15 Z518 15),(R Z4220 u102 102),Z6781,(R u15 Z518 15)⟩,⟨Z1369,Z4947,(R Z7753 u104 104),Z1369⟩,⟨Z2344,(R Z5382 u102 102),Z2344,Z2344⟩,⟨(R u63 Z3242 63),Z6026,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨Z702,(R Z4592 u102 102),Z6993,Z702⟩,⟨(R u32 Z1512 32),Z5053,(R u32 Z1512 32),(R u32 Z1512 32)⟩,⟨(R u49 Z2520 49),(R Z5485 u87 87),(R u49 Z2520 49),(R u49 Z2520 49)⟩,⟨Z3437,Z6155,Z3437,Z3437⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39058 ok39058)
