import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H3_R1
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
private def s36385 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3162419) (lf 120957285662756) (lf 57349)) (node (lf 2214830105) (lf 981891933633462330) (lf 2214830105) (lf 2214830105)) (node (lf 40136939708425) (lf 1135006070465789992) (lf 40136939708425) (lf 40136939708425)) (node (lf 7315742795) (lf 7748299118475156291592) (lf 7315742795) (lf 7315742795))) (node (node (lf 79791760605869320014209030) (lf 3408241) (lf 945849387484594218) (lf 79791760605869320014209030)) (node (lf 7315218445) (lf 900799095143464976) (lf 7315218445) (lf 7315218445)) (node (lf 50033618231379) (lf 837768492375031860) (lf 50033618231379) (lf 50033618231379)) (node (lf 68727329169461) (lf 990866692060708872) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 1224996691971784712) (lf 107214463729688) (lf 1098993765584617532) (lf 1224996691971784712)) (node (lf 33538661720085) (lf 138546786926616) (lf 33538661720085) (lf 33538661720085)) (node (lf 66526426865689) (lf 1135020364117213262) (lf 66526426865689) (lf 66526426865689)) (node (lf 8389615675) (lf 9002893890470824935436) (lf 8389615675) (lf 8389615675))) (node (node (lf 84628054252200188107210772) (lf 131954482479144) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 102816351084699) (lf 837755296490520604) (lf 102816351084699) (lf 102816351084699)) (node (lf 193522637176864) (lf 1004403883919212594) (lf 193522637176864) (lf 193522637176864)) (node (lf 17249018097) (lf 118757188632596) (lf 17249018097) (lf 17249018097)))) (node (node (node (lf 1335435) (lf 3506491) (lf 828753594928267302) (lf 1335435)) (node (lf 1466531) (lf 1135019269370642508) (lf 1466531) (lf 1466531)) (node (lf 43435877294091) (lf 981894675969933352) (lf 43435877294091) (lf 43435877294091)) (node (lf 1957999) (lf 9002749773083725561864) (lf 1957999) (lf 1957999))) (node (node (lf 11476770955) (lf 3219847) (lf 108863597101106) (lf 11476770955)) (node (lf 11745452175) (lf 7896017190651223769104) (lf 11745452175) (lf 11745452175)) (node (lf 51132995624981) (lf 1080962874132299828) (lf 51132995624981) (lf 51132995624981)) (node (lf 1117027414004498612) (lf 7453223273088327909388) (lf 1117027414004498612) (lf 1117027414004498612))) (node (node (lf 14161207443) (lf 136350381572120) (lf 118760409858116) (lf 14161207443)) (node (lf 1098979476296319140) (lf 918834384642424856) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 12765696388745191309338) (lf 9298276037806919712880) (lf 12765696388745191309338) (lf 12765696388745191309338)) (node (lf 70926889558125) (lf 6272631656766815633428) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 14698111115) (lf 981880387217866798) (lf 14698111115) (lf 14698111115)) (node (lf 8389107765) (lf 8043591149838238384156) (lf 8389107765) (lf 8389107765)) (node (lf 1925315) (lf 1826876) (lf 1925315) (lf 1925315)) (node (lf 3408145) (lf 747687702123823140) (lf 3408145) (lf 3408145)))) (node (node (node (lf 11074084997) (lf 3490125) (lf 115459861659686) (lf 11074084997)) (node (lf 88859811120682653817520134) (lf 1135024766928781398) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 51132458688581) (lf 131948912214056) (lf 51132458688581) (lf 51132458688581)) (node (lf 8855513644349823500462) (lf 828737102253850632) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 112710479093899) (lf 107212047581200) (lf 990893079265771576) (lf 112710479093899)) (node (lf 63225878470707) (lf 1080943082922999824) (lf 63225878470707) (lf 63225878470707)) (node (lf 102762974726248130400518164) (lf 1116992771199762486) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 16577781975) (lf 93467883945996) (lf 16577781975) (lf 16577781975))) (node (node (lf 83418980840616371454885892) (lf 918841536836894748) (lf 13288439878) (lf 83418980840616371454885892)) (node (lf 101717107859607) (lf 1080973869248479256) (lf 101717107859607) (lf 101717107859607)) (node (lf 6241869909) (lf 1004393985764278284) (lf 6241869909) (lf 6241869909)) (node (lf 139105000128732) (lf 765693304540315668) (lf 139105000128732) (lf 139105000128732))) (node (node (lf 121506572230797) (lf 963877534721294388) (lf 121506572230797) (lf 121506572230797)) (node (lf 1630403) (lf 8043699236229295472668) (lf 1630403) (lf 1630403)) (node (lf 16443547813) (lf 14966997074) (lf 16443547813) (lf 16443547813)) (node (lf 3440925) (lf 7969795170742057713700) (lf 3440925) (lf 3440925)))) (node (node (node (lf 11208302727) (lf 3318163) (lf 8117396148228301717546) (lf 11208302727)) (node (lf 1400875) (lf 963849490866044944) (lf 1400875) (lf 1400875)) (node (lf 120960038027460) (lf 9297969756748374245422) (lf 120960038027460) (lf 120960038027460)) (node (lf 16846332147) (lf 8117450172732132589576) (lf 16846332147) (lf 16846332147))) (node (node (lf 5301985295) (lf 927848735286345744) (lf 9002983986652628320312) (lf 5301985295)) (node (lf 33538930286643) (lf 981870486713761816) (lf 33538930286643) (lf 33538930286643)) (node (lf 9076798002144061571270) (lf 1080973869248577608) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 16712130777) (lf 7969822179145682452492) (lf 16712130777) (lf 16712130777))) (node (node (lf 14429642899) (lf 107214463729704) (lf 134155183489116) (lf 14429642899)) (node (lf 66524279119913) (lf 117653516222488) (lf 66524279119913) (lf 66524279119913)) (node (lf 68725718491165) (lf 1004421474092253204) (lf 68725718491165) (lf 68725718491165)) (node (lf 2056431) (lf 9002839851673342902292) (lf 2056431) (lf 2056431))) (node (node (lf 188431) (lf 981884785264377910) (lf 188431) (lf 188431)) (node (lf 1630279) (lf 810743593928343592) (lf 1630279) (lf 1630279)) (node (lf 16712081639) (lf 6789032397843495747592) (lf 16712081639) (lf 16712081639)) (node (lf 3375401) (lf 1098968476816998436) (lf 3375401) (lf 3375401))))) (node (node (node (node (lf 155659) (lf 3424565) (lf 945846088949710884) (lf 155659)) (node (lf 270361) (lf 1116999922454822970) (lf 270361) (lf 270361)) (node (lf 119310502125765) (lf 963870381587218472) (lf 119310502125765) (lf 119310502125765)) (node (lf 16846250187) (lf 9002677715489687502856) (lf 16846250187) (lf 16846250187))) (node (node (lf 900799099506311300) (lf 3506545) (lf 1098971775352274986) (lf 900799099506311300)) (node (lf 7315365901) (lf 963849490866176016) (lf 7315365901) (lf 7315365901)) (node (lf 133605092909203) (lf 7896107282434980642868) (lf 133605092909203) (lf 133605092909203)) (node (lf 112434676543674628493180980) (lf 6789068428839538032652) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 10805715085) (lf 107214866432024) (lf 120953527566396) (lf 10805715085)) (node (lf 93091568025198314593222676) (lf 1080959575597105176) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 66526426767385) (lf 1080981565829988436) (lf 66526426767385) (lf 66526426767385)) (node (lf 16980599003) (lf 909804097791148044) (lf 16980599003) (lf 16980599003))) (node (node (lf 1269787) (lf 138551552344104) (lf 1269787) (lf 1269787)) (node (lf 102816283967642) (lf 85767544438812) (lf 102816283967642) (lf 102816283967642)) (node (lf 942183) (lf 1004413779524010034) (lf 942183) (lf 942183)) (node (lf 3187075) (lf 7969939277134040809492) (lf 3187075) (lf 3187075)))) (node (node (node (lf 7158066364012550996100) (lf 3178821) (lf 882796790993616934) (lf 7158066364012550996100)) (node (lf 6778331173) (lf 1080977173353726030) (lf 6778331173) (lf 6778331173)) (node (lf 120410416455883) (lf 112155823800360) (lf 120410416455883) (lf 120410416455883)) (node (lf 7584210991) (lf 7969741112153366380552) (lf 7584210991) (lf 7584210991))) (node (node (lf 11476885643) (lf 3441021) (lf 11946262578) (lf 11476885643)) (node (lf 96218744414351) (lf 7379517363785671557136) (lf 96218744414351) (lf 96218744414351)) (node (lf 51133264076869) (lf 9298122882434240004148) (lf 51133264076869) (lf 51133264076869)) (node (lf 8121147507) (lf 8117306059743079727116) (lf 8121147507) (lf 8121147507))) (node (node (lf 7748434236364146507923) (lf 89620666974236) (lf 7969939303522319876164) (lf 7748434236364146507923)) (node (lf 1098979476296204436) (lf 1080963973643681816) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 138003542139083) (lf 1004393985495842824) (lf 138003542139083) (lf 138003542139083)) (node (lf 68726792364093) (lf 90169885884436) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 33537050976269) (lf 1116999921649516590) (lf 33537050976269) (lf 33537050976269)) (node (lf 516155) (lf 7379517370382741323804) (lf 516155) (lf 516155)) (node (lf 1597603) (lf 1004411581708681284) (lf 1597603) (lf 1597603)) (node (lf 3522833) (lf 6789167521225479897124) (lf 3522833) (lf 3522833)))) (node (node (node (lf 13221601413) (lf 3162451) (lf 9002956955159259398182) (lf 13221601413)) (node (lf 1035927981531652258) (lf 1117024662070427760) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 51132458688525) (lf 1117010363385823272) (lf 51132458688525) (lf 51132458688525)) (node (lf 202317723713644) (lf 828737105475076104) (lf 202317723713644) (lf 202317723713644))) (node (node (lf 112710479093893) (lf 107212047712272) (lf 7748515317645549535288) (lf 112710479093893)) (node (lf 100617462112403) (lf 9298140877041540218896) (lf 100617462112403) (lf 100617462112403)) (node (lf 12617969311018801217558) (lf 9298276005921082507318) (lf 12617969311018801217558) (lf 12617969311018801217558)) (node (lf 2039929) (lf 765688909715030028) (lf 2039929) (lf 2039929))) (node (node (lf 810733704834072708) (lf 107212853379100) (lf 120959835799626) (lf 810733704834072708)) (node (lf 1107986675685277862) (lf 112155823800344) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 68725718605909) (lf 1004411577950584844) (lf 68725718605909) (lf 68725718605909)) (node (lf 1056879) (lf 6789203541226405904404) (lf 1056879) (lf 1056879))) (node (node (lf 121506572181645) (lf 1080971125033140276) (lf 121506572181645) (lf 121506572181645)) (node (lf 97926681115943860034904130) (lf 927827290783072284) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 7449927719) (lf 16376389748) (lf 7449927719) (lf 7449927719)) (node (lf 3359007) (lf 101166076067876) (lf 3359007) (lf 3359007)))) (node (node (node (lf 11208417415) (lf 3473761) (lf 972870983906459690) (lf 11208417415)) (node (lf 102816082649227) (lf 1134986279256260624) (lf 102816082649227) (lf 102816082649227)) (node (lf 120960037978252) (lf 7896107279136445759534) (lf 120960037978252) (lf 120960037978252)) (node (lf 16577880243) (lf 891787500258377736) (lf 16577880243) (lf 16577880243))) (node (node (lf 13892722831) (lf 1080953530431176720) (lf 945863679390810172) (lf 13892722831)) (node (lf 33538661834789) (lf 95660598951960) (lf 33538661834789) (lf 33538661834789)) (node (lf 9076798001593970114710) (lf 9298239987019668127816) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 141303956283609) (lf 9395732492) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 963870385950048390) (lf 107214866432040) (lf 9002984000946279481426) (lf 963870385950048390)) (node (lf 12416639157) (lf 138546787287064) (lf 12416639157) (lf 12416639157)) (node (lf 139103053652125) (lf 1004400584444756004) (lf 139103053652125) (lf 139103053652125)) (node (lf 1958111) (lf 990873288056471572) (lf 1958111) (lf 1958111))) (node (node (lf 1319067) (lf 1116999922186387510) (lf 1319067) (lf 1319067)) (node (lf 98531217821732469624815622) (lf 1080959575597105192) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16175112393) (lf 76974940848136) (lf 16175112393) (lf 16175112393)) (node (lf 3522857) (lf 7748515306650433257508) (lf 3522857) (lf 3522857))))) (node (node (node (node (lf 1204357) (lf 3473719) (lf 990882085223497764) (lf 1204357)) (node (lf 1319057) (lf 1135017068199903304) (lf 1319057) (lf 1319057)) (node (lf 13490512009) (lf 102260219002920) (lf 13490512009) (lf 13490512009)) (node (lf 62129722712141) (lf 6789140484234552836104) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 109960827576452) (lf 3309941) (lf 891810587452342322) (lf 109960827576452)) (node (lf 1351139265865924620) (lf 6641611572038928285712) (lf 1351139265865924620) (lf 1351139265865924620)) (node (lf 1089990970752647314) (lf 918833285667848244) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 139104664576181) (lf 7748299120674179547148) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 3422724115) (lf 112163272884248) (lf 108864805060676) (lf 3422724115)) (node (lf 99517816152213) (lf 927840484519739416) (lf 99517816152213) (lf 99517816152213)) (node (lf 16644776150) (lf 1135026961187029076) (lf 16644776150) (lf 16644776150)) (node (lf 16846250203) (lf 9396125708) (lf 16846250203) (lf 16846250203))) (node (node (lf 6107389979) (lf 837765199141748782) (lf 6107389979) (lf 6107389979)) (node (lf 1126002723126591642) (lf 1116978477548240924) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 1990885) (lf 97863783145522) (lf 1990885) (lf 1990885)) (node (lf 3482023) (lf 8117540251321749930004) (lf 3482023) (lf 3482023)))) (node (node (node (lf 4630585349) (lf 3293509) (lf 91266713354278) (lf 4630585349)) (node (lf 125355399856260) (lf 119859854393428) (lf 125355399856260) (lf 125355399856260)) (node (lf 120410282221707) (lf 113255335444520) (lf 120410282221707) (lf 120410282221707)) (node (lf 16175194343) (lf 7231889363602151653384) (lf 16175194343) (lf 16175194343))) (node (node (lf 1155085) (lf 3359103) (lf 972875383295377458) (lf 1155085)) (node (lf 1433745) (lf 837748701165731856) (lf 1433745) (lf 1433745)) (node (lf 48933972254741) (lf 9298239976024551850036) (lf 48933972254741) (lf 48933972254741)) (node (lf 7986798647) (lf 747674507984289804) (lf 7986798647) (lf 7986798647))) (node (node (lf 29139004497941) (lf 810737553593761820) (lf 8117540277710028996676) (lf 29139004497941)) (node (lf 65424633258023) (lf 102260219002904) (lf 65424633258023) (lf 65424633258023)) (node (lf 138003407855771) (lf 1004411577682149384) (lf 138003407855771) (lf 138003407855771)) (node (lf 114852675792889672121417788) (lf 9002749779680795328532) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 85835946946058649289785356) (lf 878301994975412276) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 2105529) (lf 7527109337371195686940) (lf 2105529) (lf 2105529)) (node (lf 7315693605) (lf 1004421477313478724) (lf 7315693605) (lf 7315693605)) (node (lf 3326229) (lf 7748398213060121411620) (lf 3326229) (lf 3326229)))) (node (node (node (lf 7231862348606289805445) (lf 3408215) (lf 7231925411090868355114) (lf 7231862348606289805445)) (node (lf 31338833174565) (lf 702640708586242064) (lf 31338833174565) (lf 31338833174565)) (node (lf 59928551661581) (lf 1135026961187029032) (lf 59928551661581) (lf 59928551661581)) (node (lf 1974511) (lf 972852292208787464) (lf 1974511) (lf 1974511))) (node (node (lf 918820095555379338) (lf 878300893047848976) (lf 108863999754296) (lf 918820095555379338)) (node (lf 133602810945683) (lf 783712100156669976) (lf 133602810945683) (lf 133602810945683)) (node (lf 135804250415315) (lf 1080966172667183162) (lf 135804250415315) (lf 135804250415315)) (node (lf 13872528070710259515448) (lf 7305712370893166362636) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 810733704834072708) (lf 1080971123422527516) (lf 118761349382226) (lf 810733704834072708)) (node (lf 1515577) (lf 1117004865827602456) (lf 1515577) (lf 1515577)) (node (lf 6241820749) (lf 1004392886789505044) (lf 6241820749) (lf 6241820749)) (node (lf 974959) (lf 7748434233061047418900) (lf 974959) (lf 974959))) (node (node (lf 990879889489084556) (lf 1135014320561684532) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 97926681115943859833552900) (lf 981870486714220572) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 2023655) (lf 122610042896472) (lf 2023655) (lf 2023655)) (node (lf 3522847) (lf 828752498637864996) (lf 3522847) (lf 3522847)))) (node (node (node (lf 1122313) (lf 3162467) (lf 7305793452179133595690) (lf 1122313)) (node (lf 1053937981793255562) (lf 7526974222785304559632) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 1504262753983447054) (lf 1080959575597416494) (lf 1504262753983447054) (lf 1504262753983447054)) (node (lf 9224480056519836713138) (lf 118756383326216) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 13892706439) (lf 1135014318145765392) (lf 1098986069003108412) (lf 13892706439)) (node (lf 64324987412517) (lf 109955994943512) (lf 64324987412517) (lf 64324987412517)) (node (lf 48934106603545) (lf 1080976068271833164) (lf 48934106603545) (lf 48934106603545)) (node (lf 136905641107641) (lf 1098955282677465100) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 48929945346057) (lf 113260637044776) (lf 9003002018643323879512) (lf 48929945346057)) (node (lf 136351858475188) (lf 1135024762163740696) (lf 136351858475188) (lf 136351858475188)) (node (lf 1135028616763637916) (lf 1004411579561197604) (lf 1135028616763637916) (lf 1135028616763637916)) (node (lf 8658067569) (lf 7748515297854340235284) (lf 8658067569) (lf 8658067569))) (node (node (lf 1269911) (lf 900827140340645946) (lf 1269911) (lf 1269911)) (node (lf 127008023060679) (lf 900818886352863272) (lf 127008023060679) (lf 127008023060679)) (node (lf 136355549855972) (lf 9002641686692668473352) (lf 136355549855972) (lf 136355549855972)) (node (lf 3506477) (lf 9002893903664964468772) (lf 3506477) (lf 3506477))))) (node (node (node (node (lf 1204359) (lf 3359035) (lf 7969759143044550311974) (lf 1204359)) (node (lf 417827) (lf 981896882039767116) (lf 417827) (lf 417827)) (node (lf 14564270217) (lf 918844280247222312) (lf 14564270217) (lf 14564270217)) (node (lf 8389533805) (lf 90169080578056) (lf 8389533805) (lf 8389533805))) (node (node (lf 5033287691) (lf 3449251) (lf 97863783120946) (lf 5033287691)) (node (lf 11142328850567594852390) (lf 7379508356586416799760) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 64327403610195) (lf 9150512901047276126260) (lf 64327403610195) (lf 64327403610195)) (node (lf 139104664461493) (lf 6272631652368769122316) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 10403094675) (lf 117658683621400) (lf 111063828348996) (lf 10403094675)) (node (lf 134702591025317) (lf 1080962874132037656) (lf 134702591025317) (lf 134702591025317)) (node (lf 51133398278219) (lf 9298140915524447191126) (lf 51133398278219) (lf 51133398278219)) (node (lf 2072701) (lf 972854492574449676) (lf 2072701) (lf 2072701))) (node (node (lf 14698127515) (lf 927848737299611694) (lf 14698127515) (lf 14698127515)) (node (lf 4094124061) (lf 783712102706954268) (lf 4094124061) (lf 4094124061)) (node (lf 1990887) (lf 1004421476508172344) (lf 1990887) (lf 1990887)) (node (lf 3260681) (lf 9003001981259928535060) (lf 3260681) (lf 3260681)))) (node (node (node (lf 4630683653) (lf 3424585) (lf 7969876236634862157862) (lf 4630683653)) (node (lf 30239724216359) (lf 138551552344148) (lf 30239724216359) (lf 30239724216359)) (node (lf 8634004080183119200394) (lf 1117005965339246632) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16040943791) (lf 801715504489578504) (lf 16040943791) (lf 16040943791))) (node (node (lf 5167521805) (lf 3506559) (lf 1098976173398786098) (lf 5167521805)) (node (lf 16107552912) (lf 9150485859658302554128) (lf 16107552912) (lf 16107552912)) (node (lf 64327672045589) (lf 918834385179476022) (lf 64327672045589) (lf 64327672045589)) (node (lf 16712130775) (lf 747674511205515276) (lf 16712130775) (lf 16712130775))) (node (node (lf 83417800140907063963435012) (lf 837759151358033948) (lf 9003002007648207601732) (lf 83417800140907063963435012)) (node (lf 93696104730989123407757334) (lf 927851479636181016) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 9224371956933029675162) (lf 1004421473286946824) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 1153060609606975708) (lf 7748380189865518874644) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 85837127663780156267462668) (lf 927848737702264884) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 581699) (lf 9150485866255372320796) (lf 581699) (lf 581699)) (node (lf 2007269) (lf 1004421477447696454) (lf 2007269) (lf 2007269)) (node (lf 3473689) (lf 9002776810074652622884) (lf 3473689) (lf 3473689)))) (node (node (node (lf 4764852231) (lf 3277145) (lf 828755793951522858) (lf 4764852231)) (node (lf 10920724715757726105608) (lf 837748699420622864) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 121509793849541) (lf 7379508373079091216430) (lf 121509793849541) (lf 121509793849541)) (node (lf 7852679251) (lf 7453367386077380771848) (lf 7852679251) (lf 7852679251))) (node (node (lf 1140973579) (lf 878304191582781456) (lf 12348915768) (lf 1140973579)) (node (lf 8929043885775664726162) (lf 918820090991050776) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 135804116164807) (lf 8855355999663247949896) (lf 135804116164807) (lf 135804116164807)) (node (lf 13872528070710125068344) (lf 9002812825677532119052) (lf 13872528070710125068344) (lf 13872528070710125068344))) (node (node (lf 5838675991) (lf 1135014318951071772) (lf 120960775323736) (lf 5838675991)) (node (lf 31339772715033) (lf 981897974504865816) (lf 31339772715033) (lf 31339772715033)) (node (lf 6241755165) (lf 1004410478975811604) (lf 6241755165) (lf 6241755165)) (node (lf 2105591) (lf 7231952420594004721684) (lf 2105591) (lf 2105591))) (node (node (lf 270359) (lf 918841538581725238) (lf 270359) (lf 270359)) (node (lf 918844288368394372) (lf 9298140883638609985564) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 16040911015) (lf 6051162634893771505672) (lf 16040911015) (lf 16040911015)) (node (lf 3309861) (lf 945846087204700196) (lf 3309861) (lf 3309861)))) (node (node (node (lf 40134926016521) (lf 3178861) (lf 909820590465564714) (lf 40134926016521)) (node (lf 2885984269) (lf 9150287701274697891856) (lf 2885984269) (lf 2885984269)) (node (lf 1071978770998050958) (lf 819754093865517108) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 68727597867093) (lf 945830695786921992) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 9346855575561) (lf 13086556184) (lf 14496235580) (lf 9346855575561)) (node (lf 64325524332597) (lf 117653515862040) (lf 64325524332597) (lf 64325524332597)) (node (lf 66526426882073) (lf 9298140910026889052236) (lf 66526426882073) (lf 66526426882073)) (node (lf 16711884985) (lf 7748515293456293724172) (lf 16711884985) (lf 16711884985))) (node (node (lf 48932092846101) (lf 117660831105064) (lf 48932092846101) (lf 48932092846101)) (node (lf 67624059232299) (lf 1135039055815114776) (lf 67624059232299) (lf 67624059232299)) (node (lf 1827023) (lf 1099000915631702052) (lf 1827023) (lf 1827023)) (node (lf 1056881) (lf 9002893894868871446548) (lf 1056881) (lf 1056881))) (node (node (lf 1826967) (lf 102265520816186) (lf 1826967) (lf 1826967)) (node (lf 8486466154191170060422) (lf 963869282075574312) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 136355549839560) (lf 6789068426640514777096) (lf 136355549839560) (lf 136355549839560)) (node (lf 3440943) (lf 8117477209723059650596) (lf 3440943) (lf 3440943)))))) (node (node (node (node (node (lf 155653) (lf 3277107) (lf 11006738468) (lf 155653)) (node (lf 2214830097) (lf 1080966176089964602) (lf 2214830097) (lf 2214830097)) (node (lf 48933166964745) (lf 900819985864507432) (lf 48933166964745) (lf 48933166964745)) (node (lf 7315742763) (lf 7969660047360073564168) (lf 7315742763) (lf 7315742763))) (node (node (lf 79791760605869320014209028) (lf 3441009) (lf 972870985248866346) (lf 79791760605869320014209028)) (node (lf 4093943821) (lf 918813493921382416) (lf 4093943821) (lf 4093943821)) (node (lf 102158438002440724053245970) (lf 9150422829054728552500) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 112434676557187077582389300) (lf 9003001974662858768392) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 1224996691971768328) (lf 100066497314840) (lf 990910671452045372) (lf 1224996691971768328)) (node (lf 64325524299813) (lf 810743593928343576) (lf 64325524299813) (lf 64325524299813)) (node (lf 8120901705) (lf 9298140911126400680014) (lf 8120901705) (lf 8120901705)) (node (lf 8255135803) (lf 108861046964236) (lf 8255135803) (lf 8255135803))) (node (node (lf 84628054252196339615170568) (lf 136350381572136) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 138001260109995) (lf 900805692213231644) (lf 138001260109995) (lf 138001260109995)) (node (lf 193522637144096) (lf 97860763222066) (lf 193522637144096) (lf 193522637144096)) (node (lf 2105593) (lf 120956211920916) (lf 2105593) (lf 2105593)))) (node (node (node (lf 1597579) (lf 3326269) (lf 101166210285606) (lf 1597579)) (node (lf 1351717) (lf 113262784577614) (lf 1351717) (lf 1351717)) (node (lf 58829979639883) (lf 1080973869248479272) (lf 58829979639883) (lf 58829979639883)) (node (lf 7584211051) (lf 6272640657369000624136) (lf 7584211051) (lf 7584211051))) (node (node (lf 13624254603) (lf 3375485) (lf 891810590002561074) (lf 13624254603)) (node (lf 16040452267) (lf 8855247882485865283600) (lf 16040452267) (lf 16040452267)) (node (lf 64327135158341) (lf 1116991671688134708) (lf 64327135158341) (lf 64327135158341)) (node (lf 1135041812513980596) (lf 90169349013516) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 12013756563) (lf 136352529055768) (lf 120959433146436) (lf 12013756563)) (node (lf 1098979476296319124) (lf 927841584031383576) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 121510733439179) (lf 1004379691844468744) (lf 121510733439179) (lf 121510733439179)) (node (lf 68727329366109) (lf 6789140490831622602772) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 14698373275) (lf 981891932828155950) (lf 14698373275) (lf 14698373275)) (node (lf 68723570810909) (lf 8855247889082935050268) (lf 68723570810909) (lf 68723570810909)) (node (lf 1925283) (lf 122609640030268) (lf 1925283) (lf 1925283)) (node (lf 3440913) (lf 91270471270436) (lf 3440913) (lf 3440913)))) (node (node (node (lf 13221568645) (lf 3359055) (lf 118758396592166) (lf 13221568645)) (node (lf 127005875364007) (lf 1080983770423492698) (lf 127005875364007) (lf 127005875364007)) (node (lf 59928551710789) (lf 136347495596072) (lf 59928551710789) (lf 59928551710789)) (node (lf 1974385) (lf 101164197019656) (lf 1974385) (lf 1974385))) (node (node (lf 86321394720901) (lf 734172510832263184) (lf 101162318004280) (lf 86321394720901)) (node (lf 92487031301390908245950482) (lf 1116971880478834704) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 1761367) (lf 1135007169977679926) (lf 1761367) (lf 1761367)) (node (lf 16577781943) (lf 7748398199865981878284) (lf 16577781943) (lf 16577781943))) (node (node (lf 83418980840616371656237060) (lf 927848736091652124) (lf 972886378411655238) (lf 83418980840616371656237060)) (node (lf 135802102669479) (lf 1117002666804314136) (lf 135802102669479) (lf 135802102669479)) (node (lf 6241869901) (lf 1004403881369075724) (lf 6241869901) (lf 6241869901)) (node (lf 140754468896988) (lf 93468420816916) (lf 140754468896988) (lf 140754468896988))) (node (node (lf 88521223348365) (lf 981883685752750132) (lf 88521223348365) (lf 88521223348365)) (node (lf 1663171) (lf 8855355975473992138780) (lf 1663171) (lf 1663171)) (node (lf 15369543845) (lf 14967046232) (lf 15369543845) (lf 15369543845)) (node (lf 3473693) (lf 9002812838871671652388) (lf 3473693) (lf 3473693)))) (node (node (node (lf 13355786375) (lf 3375457) (lf 828755797172748330) (lf 13355786375)) (node (lf 3959808043) (lf 981863889643962384) (lf 3959808043) (lf 3959808043)) (node (lf 112713499443340) (lf 819750795330633774) (lf 112713499443340) (lf 112713499443340)) (node (lf 16443662547) (lf 882780301003620360) (lf 16443662547) (lf 16443662547))) (node (node (lf 9731956875) (lf 107212048072720) (lf 990893080339775544) (lf 9731956875)) (node (lf 31339638579237) (lf 1080949679992307736) (lf 31339638579237) (lf 31339638579237)) (node (lf 8191327264458147414166) (lf 1117002666804412488) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 16712130745) (lf 8117396131735627300876) (lf 16712130745) (lf 16712130745))) (node (node (lf 12282159239) (lf 100066497314856) (lf 16375513196) (lf 12282159239)) (node (lf 66524279119897) (lf 119852807913496) (lf 66524279119897) (lf 66524279119897)) (node (lf 139103053766861) (lf 122605479493652) (lf 139103053766861) (lf 139103053766861)) (node (lf 2056415) (lf 882786895388966932) (lf 2056415) (lf 2056415))) (node (node (lf 516119) (lf 981891933365026870) (lf 516119) (lf 516119)) (node (lf 56630687948871) (lf 900815587817930792) (lf 56630687948871) (lf 56630687948871)) (node (lf 16175128777) (lf 630578718649188360) (lf 16175128777) (lf 16175128777)) (node (lf 3424553) (lf 7305793448880598712356) (lf 3424553) (lf 3424553))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3359031) (lf 9002956954059747770404) (lf 77978150488493595035746308)) (node (lf 270353) (lf 1135009371618508858) (lf 270353) (lf 270353)) (node (lf 13490512069) (lf 1080963973643681832) (lf 13490512069) (lf 13490512069)) (node (lf 16846250155) (lf 6125057697579801018376) (lf 16846250155) (lf 16846250155))) (node (node (lf 900799099506311300) (lf 3539313) (lf 828760191998033970) (lf 900799099506311300)) (node (lf 1351112876378849292) (lf 1080943082922639376) (lf 1351112876378849292) (lf 1351112876378849292)) (node (lf 1089990970954113218) (lf 8855337974269622157364) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 112434676557187076642734132) (lf 666609714691473420) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 720655664502898824) (lf 109962102112280) (lf 1098999263142838332) (lf 720655664502898824)) (node (lf 101716973740197) (lf 819754091852234776) (lf 101716973740197) (lf 101716973740197)) (node (lf 103972048106303450790821912) (lf 1117010363385823316) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 16980598971) (lf 115458116829196) (lf 16980598971) (lf 16980598971))) (node (node (lf 3959660571) (lf 810743601377476654) (lf 3959660571) (lf 3959660571)) (node (lf 137451504287914) (lf 963856087935942684) (lf 137451504287914) (lf 137451504287914)) (node (lf 106994141370981130044981282) (lf 14966734898) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3195139) (lf 8117513229723985657876) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1089541) (lf 3195205) (lf 11140562982) (lf 1089541)) (node (lf 88255274414891845003001860) (lf 1117005970372755534) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 129206509478091) (lf 1080976068271767592) (lf 129206509478091) (lf 129206509478091)) (node (lf 7449927759) (lf 747672312182259720) (lf 7449927759) (lf 7449927759))) (node (node (lf 13624369291) (lf 3473789) (lf 134152364916786) (lf 13624369291)) (node (lf 131403384971431) (lf 819734302656217104) (lf 131403384971431) (lf 131403384971431)) (node (lf 64327672078421) (lf 9150566944242804670516) (lf 64327672078421) (lf 64327672078421)) (node (lf 8121147495) (lf 738667311950757900) (lf 8121147495) (lf 8121147495))) (node (node (lf 1220629) (lf 107212853018652) (lf 8117513256112264724548) (lf 1220629)) (node (lf 1499191) (lf 1116992771199516696) (lf 1499191) (lf 1499191)) (node (lf 121510733373595) (lf 1004400582565707784) (lf 121510733373595) (lf 121510733373595)) (node (lf 114852675792889672658419804) (lf 7748371182666264117268) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 51129237020685) (lf 1135002774548742190) (lf 51129237020685) (lf 51129237020685)) (node (lf 516151) (lf 7527091322972686172188) (lf 516151) (lf 516151)) (node (lf 8929278100447367282850) (lf 909834881834975295) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3178773) (lf 765702100633337892) (lf 3178773) (lf 3178773)))) (node (node (node (lf 11074183301) (lf 3293523) (lf 972868786225610790) (lf 11074183301)) (node (lf 1035923583015338118) (lf 1135039058432458864) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 59928551710733) (lf 1135024762163740712) (lf 59928551710733) (lf 59928551710733)) (node (lf 1657395039200723052) (lf 9002839845076273135624) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 702640716170477700) (lf 783715955024183312) (lf 7969876246530466807864) (lf 702640716170477700)) (node (lf 133602945179827) (lf 9150666003643397701648) (lf 133602945179827) (lf 133602945179827)) (node (lf 12618104419557713788950) (lf 918836584202731578) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 66528440164409) (lf 9002776796880513089548) (lf 66528440164409) (lf 66528440164409))) (node (node (lf 85771907383428) (lf 963877533110681628) (lf 13556875338) (lf 85771907383428)) (node (lf 1107986675685277846) (lf 963882476215304216) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 51133398294557) (lf 14966423564) (lf 51133398294557) (lf 51133398294557)) (node (lf 1056831) (lf 801722101559345172) (lf 1056831) (lf 1056831))) (node (node (lf 720662262378037388) (lf 1116991674574110772) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 97926090784102505085681668) (lf 8855364982673246896156) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 7986798663) (lf 1004421478253002834) (lf 7986798663) (lf 7986798663)) (node (lf 3440927) (lf 7748461263454904713252) (lf 3440927) (lf 3440927)))) (node (node (node (lf 13355901063) (lf 3490145) (lf 990885382684377130) (lf 13355901063)) (node (lf 129205167055019) (lf 702640709391581200) (lf 129205167055019) (lf 129205167055019)) (node (lf 1695823) (lf 918829987132964910) (lf 1695823) (lf 1695823)) (node (lf 16846315731) (lf 111059801817096) (lf 16846315731) (lf 16846315731))) (node (node (lf 11745222795) (lf 1080971122617221136) (lf 972885277557686332) (lf 11745222795)) (node (lf 33538661834773) (lf 98959536488472) (lf 33538661834773) (lf 33538661834773)) (node (lf 1777753) (lf 927853679062138956) (lf 1777753) (lf 1777753)) (node (lf 141303956283577) (lf 972854491232043020) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 13745439023113) (lf 109962102112296) (lf 990907373990936658) (lf 13745439023113)) (node (lf 136901614297269) (lf 981902372551442456) (lf 136901614297269) (lf 136901614297269)) (node (lf 138553297944780) (lf 1004403882979688484) (lf 138553297944780) (lf 138553297944780)) (node (lf 1153058960071049438) (lf 81371108704276) (lf 1153058960071049438) (lf 1153058960071049438))) (node (node (lf 1319063) (lf 1135007172595253302) (lf 1319063) (lf 1319063)) (node (lf 118211393167559) (lf 1116988373152940072) (lf 118211393167559) (lf 118211393167559)) (node (lf 16711983305) (lf 7969624018563054534664) (lf 16711983305) (lf 16711983305)) (node (lf 3375405) (lf 7969876235535350530084) (lf 3375405) (lf 3375405))))) (node (node (node (node (lf 1335429) (lf 3506487) (lf 1098968476817391652) (lf 1335429)) (node (lf 303139) (lf 927853686511222860) (lf 303139) (lf 303139)) (node (lf 14564270277) (lf 1080966172666970152) (lf 14564270277) (lf 14564270277)) (node (lf 7584194667) (lf 738665109706276872) (lf 7584194667) (lf 7584194667))) (node (node (lf 1138699) (lf 3252619) (lf 11945869362) (lf 1138699)) (node (lf 1351139265865875468) (lf 783705505637187600) (lf 1351139265865875468) (lf 1351139265865875468)) (node (lf 8929206034056095482002) (lf 8855355988668131672116) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 139104933028069) (lf 7969660049559096819724) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 5570207763) (lf 113262784528408) (lf 7748524331441874059332) (lf 5570207763)) (node (lf 134702322573477) (lf 98961684070424) (lf 134702322573477) (lf 134702322573477)) (node (lf 136354006221000) (lf 1117024657037197396) (lf 136354006221000) (lf 136354006221000)) (node (lf 16846250171) (lf 134149814779916) (lf 16846250171) (lf 16846250171))) (node (node (lf 10537361555) (lf 900827139535339566) (lf 10537361555) (lf 10537361555)) (node (lf 4094124085) (lf 1134992876326158364) (lf 4094124085) (lf 4094124085)) (node (lf 1876163) (lf 1099000916571226162) (lf 1876163) (lf 1876163)) (node (lf 3383707) (lf 972858890620960788) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1409392645) (lf 3342661) (lf 1098969576328626214) (lf 1409392645)) (node (lf 1026919682161262724) (lf 131948912214051) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 129207314800843) (lf 963883575726948392) (lf 129207314800843) (lf 129207314800843)) (node (lf 16175194319) (lf 93467615510536) (lf 16175194319) (lf 16175194319))) (node (node (lf 1140957189) (lf 3383707) (lf 9002983983354093436978) (lf 1140957189)) (node (lf 1974447) (lf 7527172381168909221904) (lf 1974447) (lf 1974447)) (node (lf 64327403610133) (lf 9298276004821570879540) (lf 64327403610133) (lf 64327403610133)) (node (lf 7986667575) (lf 7231871351402665394188) (lf 7986667575) (lf 7986667575))) (node (node (lf 46731190542357) (lf 878300893853155356) (lf 972885278900027460) (lf 46731190542357)) (node (lf 93694038668630720082395158) (lf 1080966172666970136) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 138003407790235) (lf 1004413776705437704) (lf 138003407790235) (lf 138003407790235)) (node (lf 114852675792886373586534460) (lf 747678906030800916) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 85837127537679366701088780) (lf 837768497676632116) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 17181376672) (lf 837755298235498524) (lf 17181376672) (lf 17181376672)) (node (lf 7852564549) (lf 122608700719172) (lf 7852564549) (lf 7852564549)) (node (lf 3375385) (lf 7969759141945038684196) (lf 3375385) (lf 3375385)))) (node (node (node (lf 1006706695) (lf 3424599) (lf 7748434245155675324458) (lf 1006706695)) (node (lf 22542605918217) (lf 79167521751056) (lf 22542605918217) (lf 22542605918217)) (node (lf 59929625468941) (lf 1117024657037197352) (lf 59929625468941) (lf 59929625468941)) (node (lf 2105585) (lf 990866690986704904) (lf 2105585) (lf 2105585))) (node (node (lf 918820095354028164) (lf 819744752043212816) (lf 115461069619256) (lf 918820095354028164)) (node (lf 102816619585683) (lf 810733698323546136) (lf 102816619585683) (lf 102816619585683)) (node (lf 119311441748119) (lf 1135009369000935482) (lf 119311441748119) (lf 119311441748119)) (node (lf 113643749955258445950812216) (lf 97865930522636) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 98966516703364) (lf 1116982328255512604) (lf 120960372670546) (lf 98966516703364)) (node (lf 31339772813353) (lf 1135019264605519896) (lf 31339772813353) (lf 31339772813353)) (node (lf 8389369941) (lf 1004400583371014164) (lf 8389369941) (lf 8389369941)) (node (lf 909375) (lf 7969795161945964691476) (lf 909375) (lf 909375))) (node (node (lf 990878240020267148) (lf 837769597188259894) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 125907840344261) (lf 1080949679992766492) (lf 125907840344261) (lf 125907840344261)) (node (lf 1892551) (lf 1099000919121363032) (lf 1892551) (lf 1892551)) (node (lf 3178789) (lf 9002839860469435924516) (lf 3178789) (lf 3178789)))) (node (node (node (lf 40133852209159) (lf 3260771) (lf 107763548586026) (lf 40133852209159)) (node (lf 1053944578863022218) (lf 7600761199080276983824) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 131405532717255) (lf 1116988373153251374) (lf 131405532717255) (lf 131405532717255)) (node (lf 2007157) (lf 9127690248) (lf 2007157) (lf 2007157))) (node (node (lf 13892968591) (lf 89620666875928) (lf 13288128572) (lf 13892968591)) (node (lf 64324987412501) (lf 112155286634520) (lf 64324987412501) (lf 64324987412501)) (node (lf 5973401673) (lf 1117004865827668044) (lf 5973401673) (lf 5973401673)) (node (lf 17249018073) (lf 7305793435686459179020) (lf 17249018073) (lf 17249018073))) (node (node (lf 18143619751945) (lf 113262784528424) (lf 1098997064119713880) (lf 18143619751945)) (node (lf 1531963) (lf 1080983764853276696) (lf 1531963) (lf 1531963)) (node (lf 138553297830044) (lf 14966620196) (lf 138553297830044) (lf 138553297830044)) (node (lf 1056893) (lf 7969876226739257507860) (lf 1056893) (lf 1056893))) (node (node (lf 1269903) (lf 918836589504331834) (lf 1269903) (lf 1269903)) (node (lf 118210990497927) (lf 918833285130780712) (lf 118210990497927) (lf 118210990497927)) (node (lf 131956832239816) (lf 6051198663690790535176) (lf 131956832239816) (lf 131956832239816)) (node (lf 3522861) (lf 108862657576996) (lf 3522861) (lf 3522861))))) (node (node (node (node (lf 1335431) (lf 3391803) (lf 8117333095634495160358) (lf 1335431)) (node (lf 1351843) (lf 1080976073842098252) (lf 1351843) (lf 1351843)) (node (lf 972888033719779464) (lf 927851479636181032) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 7584194637) (lf 7969732104954111623176) (lf 7584194637) (lf 7584194637))) (node (node (lf 5033385995) (lf 3506553) (lf 1098976173398392882) (lf 5033385995)) (node (lf 11142328850567594852366) (lf 7527082309176361648144) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 48933972369429) (lf 9298086853637220974644) (lf 48933972369429) (lf 48933972369429)) (node (lf 1135043461982863588) (lf 6789140486433576091660) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 12013707411) (lf 117660831105048) (lf 8117477227315245695044) (lf 12013707411)) (node (lf 134702591025301) (lf 1116991671687872536) (lf 134702591025301) (lf 134702591025301)) (node (lf 67626072694859) (lf 9150666042126304673878) (lf 67626072694859) (lf 67626072694859)) (node (lf 68727732084845) (lf 9002983962463372509196) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 12550627475) (lf 95668451049518) (lf 12550627475) (lf 12550627475)) (node (lf 8389107771) (lf 7527082315773431414812) (lf 8389107771) (lf 8389107771)) (node (lf 1892547) (lf 122607895412792) (lf 1892547) (lf 1892547)) (node (lf 3293449) (lf 1098959680724369428) (lf 3293449) (lf 3293449)))) (node (node (node (lf 4630814725) (lf 3457353) (lf 9002893904764476096550) (lf 4630814725)) (node (lf 30239321546759) (lf 981902379597906006) (lf 30239321546759) (lf 30239321546759)) (node (lf 8634058123378647646346) (lf 1135020364117164072) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 16040911055) (lf 7969795155348894924808) (lf 16040911055) (lf 16040911055))) (node (node (lf 5167620109) (lf 3539327) (lf 882806686598266936) (lf 5167620109)) (node (lf 1466419) (lf 918813494458548240) (lf 1466419) (lf 1466419)) (node (lf 64327135043605) (lf 9150503894947532996662) (lf 64327135043605) (lf 64327135043605)) (node (lf 16712130743) (lf 6567806579146423091212) (lf 16712130743) (lf 16712130743))) (node (node (lf 83418980732527781374738436) (lf 878304192388087836) (lf 1098986069003436100) (lf 83418980732527781374738436)) (node (lf 101717107957927) (lf 109956800512024) (lf 101717107957927) (lf 101717107957927)) (node (lf 9224371956933029609626) (lf 122604674187272) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 140754468946164) (lf 7969741118750436147220) (lf 140754468946164) (lf 140754468946164))) (node (node (lf 85837127663781805736230924) (lf 98966985932852) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 614467) (lf 7600977378459460927516) (lf 614467) (lf 614467)) (node (lf 1876165) (lf 122608834936902) (lf 1876165) (lf 1876165)) (node (lf 3490073) (lf 6789203550022498926628) (lf 3490073) (lf 3490073)))) (node (node (node (lf 4765048839) (lf 3359067) (lf 7231952432688632627242) (lf 4765048839)) (node (lf 1333096278779019300) (lf 900799095143333904) (lf 1333096278779019300) (lf 1333096278779019300)) (node (lf 112713566560397) (lf 7527082325669036064814) (lf 112713566560397) (lf 112713566560397)) (node (lf 7852679219) (lf 107761266884616) (lf 7852679219) (lf 7852679219))) (node (node (lf 1140973575) (lf 900809545336029200) (lf 134152767569976) (lf 1140973575)) (node (lf 8929061900174174208146) (lf 927827290380009496) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 118211661586583) (lf 9150503904843137646664) (lf 118211661586583) (lf 118211661586583)) (node (lf 16712130805) (lf 828739301277106188) (lf 16712130805) (lf 16712130805))) (node (node (lf 5838659603) (lf 95668450738216) (lf 14496399448) (lf 5838659603)) (node (lf 66524279136297) (lf 1080977167783411736) (lf 66524279136297) (lf 66524279136297)) (node (lf 8389369885) (lf 1004413777510744084) (lf 8389369885) (lf 8389369885)) (node (lf 2105583) (lf 101165002326036) (lf 2105583) (lf 2105583))) (node (node (lf 270351) (lf 927848737836482614) (lf 270351) (lf 270351)) (node (lf 8412634141899923931268) (lf 9150666010240467468316) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16577781959) (lf 6124949611188743929864) (lf 16577781959) (lf 16577781959)) (node (lf 3326245) (lf 972867685371576356) (lf 3326245) (lf 3326245)))) (node (node (node (lf 40134926082057) (lf 3244397) (lf 115460130095146) (lf 40134926082057)) (node (lf 7315218469) (lf 810727101253877776) (lf 7315218469) (lf 7315218469)) (node (lf 1071978770998018190) (lf 7896026217641687826484) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 68727597867061) (lf 9002956938666584981512) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 10035172900632860393480) (lf 95668450738200) (lf 14764703804) (lf 10035172900632860393480)) (node (lf 31339638464533) (lf 119852807553048) (lf 31339638464533) (lf 31339638464533)) (node (lf 5973385289) (lf 9298276018015710412876) (lf 5973385289) (lf 5973385289)) (node (lf 9445854497302812229816) (lf 7969876222341210996748) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 48932092846089) (lf 119857706909736) (lf 48932092846089) (lf 48932092846089)) (node (lf 94905178124558541550665754) (lf 1135043453861691416) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 193522637176920) (lf 1004410480183771174) (lf 193522637176920) (lf 193522637176920)) (node (lf 17249050873) (lf 111060607123476) (lf 17249050873) (lf 17249050873))) (node (node (lf 1826959) (lf 107214866645050) (lf 1826959) (lf 1826959)) (node (lf 8486466157489704943750) (lf 981883680853491752) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1925227) (lf 666607515668217864) (lf 1925227) (lf 1925227)) (node (lf 3457327) (lf 909817291930681380) (lf 3457327) (lf 3457327)))))) (node (node (node (node (node (lf 286725) (lf 3309875) (lf 134151425392676) (lf 286725)) (node (lf 270365) (lf 1080971125435793466) (lf 270365) (lf 270365)) (node (lf 48933166948361) (lf 918834384642424872) (lf 48933166948361) (lf 48933166948361)) (node (lf 16040943819) (lf 8117233999950018412552) (lf 16040943819) (lf 16040943819))) (node (node (lf 110510650499207) (lf 3457393) (lf 990885383758381098) (lf 110510650499207)) (node (lf 7315365925) (lf 927820693310341136) (lf 7315365925) (lf 7315365925)) (node (lf 102158438020455122562727954) (lf 9297996781644673400884) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 112434676557187077582258228) (lf 1098953083654602760) (lf 112434676557187077582258228) (lf 112434676557187077582258228))) (node (node (lf 9731956877) (lf 107214597963800) (lf 118754504278076) (lf 9731956877)) (node (lf 64325524299797) (lf 918829986595848216) (lf 64325524299797) (lf 64325524299797)) (node (lf 5973286937) (lf 9298276019115222040654) (lf 5973286937) (lf 5973286937)) (node (lf 16980599027) (lf 111060070252556) (lf 16980599027) (lf 16980599027))) (node (node (lf 84628054252200188107210760) (lf 136352529055784) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 138001260109979) (lf 918820090991149084) (lf 138001260109979) (lf 138001260109979)) (node (lf 843877) (lf 122607492366386) (lf 843877) (lf 843877)) (node (lf 2105585) (lf 9932996628) (lf 2105585) (lf 2105585)))) (node (node (node (lf 1335443) (lf 3350935) (lf 7969822193439333613606) (lf 1335443)) (node (lf 3557105701) (lf 963883583041880142) (lf 3557105701) (lf 3557105701)) (node (lf 50033081278475) (lf 1117002666804314152) (lf 50033081278475) (lf 50033081278475)) (node (lf 7584211047) (lf 747672308961034248) (lf 7584211047) (lf 7584211047))) (node (node (lf 11476787339) (lf 3391869) (lf 115460666966066) (lf 11476787339)) (node (lf 11745419407) (lf 9150395787665754980368) (lf 11745419407) (lf 11745419407)) (node (lf 46734814781461) (lf 1135006070466052148) (lf 46734814781461) (lf 46734814781461)) (node (lf 1135043461982748852) (lf 7748371178268217606156) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 14161240211) (lf 138549404860440) (lf 13154222148) (lf 14161240211)) (node (lf 9002839869819446395028) (lf 100061195714584) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 138003542139091) (lf 1004384089891045384) (lf 138003542139091) (lf 138003542139091)) (node (lf 68727329366077) (lf 738671706776043540) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 8043618171440365453450) (lf 1080971124630487086) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 8389107741) (lf 9150395794262824747036) (lf 8389107741) (lf 8389107741)) (node (lf 1990851) (lf 122610042732604) (lf 1990851) (lf 1990851)) (node (lf 3457297) (lf 7969741127546529169444) (lf 3457297) (lf 3457297)))) (node (node (node (lf 10000375941) (lf 3408207) (lf 11140956198) (lf 10000375941)) (node (lf 127005338427527) (lf 1117012567442522202) (lf 127005338427527) (lf 127005338427527)) (node (lf 42336231399437) (lf 138546787287080) (lf 42336231399437) (lf 42336231399437)) (node (lf 1657395039200723052) (lf 7969822176946659196936) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 112709673787525) (lf 878287698908119056) (lf 1098979471933276216) (lf 112709673787525)) (node (lf 92487031319405306755432466) (lf 1134986279256752144) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 48934106587207) (lf 8855401025763917086774) (lf 48934106587207) (lf 48934106587207)) (node (lf 16577650871) (lf 7969759128750899150860) (lf 16577650871) (lf 16577650871))) (node (node (lf 99516339626131) (lf 85767544397852) (lf 115462277578826) (lf 99516339626131)) (node (lf 100617327796375) (lf 1135017065582231576) (lf 100617327796375) (lf 100617327796375)) (node (lf 8389369947) (lf 882782497342480396) (lf 8389369947) (lf 8389369947)) (node (lf 1056891) (lf 7969759133148945661972) (lf 1056891) (lf 1056891))) (node (node (lf 121506840682645) (lf 981891933230809140) (lf 121506840682645) (lf 121506840682645)) (node (lf 1728707) (lf 9150503880653881835548) (lf 1728707) (lf 1728707)) (node (lf 1892455) (lf 14967079004) (lf 1892455) (lf 1892455)) (node (lf 3490077) (lf 828752495416639524) (lf 3490077) (lf 3490077)))) (node (node (node (lf 11208351879) (lf 3408225) (lf 882798990016872490) (lf 11208351879)) (node (lf 3959775243) (lf 1080943082922508304) (lf 3959775243) (lf 3959775243)) (node (lf 120960038027404) (lf 837765193840148526) (lf 120960038027404) (lf 120960038027404)) (node (lf 16443662515) (lf 9002893888271801679880) (lf 16443662515) (lf 16443662515))) (node (node (lf 9731956871) (lf 963877532305375248) (lf 909834881834975292) (lf 9731956871)) (node (lf 31339638579221) (lf 1116978477548142616) (lf 31339638579221) (lf 31339638579221)) (node (lf 9076798002144061571222) (lf 1135017065582329928) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 136905775325369) (lf 828739304498331660) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 14429642887) (lf 107214597963816) (lf 8117540285406610391122) (lf 14429642887)) (node (lf 66524279021593) (lf 131948912214040) (lf 66524279021593) (lf 66524279021593)) (node (lf 121510733389981) (lf 1099000914557960212) (lf 121510733389981) (lf 121510733389981)) (node (lf 2023663) (lf 9932603412) (lf 2023663) (lf 2023663))) (node (node (lf 516111) (lf 1080963977066709046) (lf 516111) (lf 516111)) (node (lf 98530627489893313900199942) (lf 927837185984806952) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 16711999689) (lf 7231754255613330292744) (lf 16711999689) (lf 16711999689)) (node (lf 3457321) (lf 7453367401470543560740) (lf 3457321) (lf 3457321))))) (node (node (node (node (lf 1106053) (lf 3408183) (lf 972867686713983012) (lf 1106053)) (node (lf 10805813393) (lf 1135014320964337722) (lf 10805813393) (lf 10805813393)) (node (lf 14564270279) (lf 1116992771199516712) (lf 14564270279) (lf 14564270279)) (node (lf 15772246187) (lf 6272631650169745866760) (lf 15772246187) (lf 15772246187))) (node (node (lf 109960357789828) (lf 3178869) (lf 9002839868166017318962) (lf 109960357789828)) (node (lf 1351139265865924644) (lf 1116971880478474256) (lf 1351139265865924644) (lf 1351139265865924644)) (node (lf 981902380672499858) (lf 9298059832039456702516) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 139104933028083) (lf 7231790286609372577804) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 1204243) (lf 109964249595928) (lf 134148204101692) (lf 1204243)) (node (lf 101716973740181) (lf 900818886352863256) (lf 101716973740181) (lf 101716973740181)) (node (lf 136903762043081) (lf 1135024762163740756) (lf 136903762043081) (lf 136903762043081)) (node (lf 16846315739) (lf 118756651761676) (lf 16846315739) (lf 16846315739))) (node (node (lf 6107144219) (lf 819750800632234030) (lf 6107144219) (lf 6107144219)) (node (lf 137451504287898) (lf 981870486713860124) (lf 137451504287898) (lf 137451504287898)) (node (lf 1892581) (lf 1004418177570586674) (lf 1892581) (lf 1892581)) (node (lf 3285391) (lf 945837292856688660) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1409359877) (lf 3227973) (lf 972868784883204134) (lf 1409359877)) (node (lf 98967120789636) (lf 1135020368882270286) (lf 98967120789636) (lf 98967120789636)) (node (lf 113813212455051) (lf 1117004865827602472) (lf 113813212455051) (lf 113813212455051)) (node (lf 7449731119) (lf 6789167505832317108232) (lf 7449731119) (lf 7449731119))) (node (node (lf 13624500363) (lf 3506557) (lf 945853785531105330) (lf 13624500363)) (node (lf 131403384971407) (lf 8855256889685120040976) (lf 131403384971407) (lf 131403384971407)) (node (lf 51133264076821) (lf 9298140896832749518900) (lf 51133264076821) (lf 51133264076821)) (node (lf 8121147479) (lf 9002749775282748817420) (lf 8121147479) (lf 8121147479))) (node (node (lf 15944596496403) (lf 783715955829489692) (lf 945863681135755332) (lf 15944596496403)) (node (lf 31339772796967) (lf 1135007169977434136) (lf 31339772796967) (lf 31339772796967)) (node (lf 138003407855819) (lf 1004403881100640264) (lf 138003407855819) (lf 138003407855819)) (node (lf 114852675792889672658419772) (lf 7969732111551181389844) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 51131384569877) (lf 1135014320159031342) (lf 51131384569877) (lf 51131384569877)) (node (lf 516143) (lf 819740899725983772) (lf 516143) (lf 516143)) (node (lf 7852630117) (lf 14966882372) (lf 7852630117) (lf 7852630117)) (node (lf 3277077) (lf 7231889378995314442276) (lf 3277077) (lf 3277077)))) (node (node (node (lf 13221666949) (lf 3424597) (lf 9002983976757023670310) (lf 13221666949)) (node (lf 1035927981061849222) (lf 1135039060579942512) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 59929625468997) (lf 1080983764853276712) (lf 59929625468997) (lf 59929625468997)) (node (lf 202318730371182) (lf 882780298319200264) (lf 202318730371182) (lf 202318730371182))) (node (node (lf 7526974222789667537028) (lf 878297594512916496) (lf 882806689282687032) (lf 7526974222789667537028)) (node (lf 102816485367955) (lf 9298275985030361579536) (lf 102816485367955) (lf 102816485367955)) (node (lf 12618104419557713690646) (lf 8855355991966666555450) (lf 12618104419557713690646) (lf 12618104419557713690646)) (node (lf 66528305946681) (lf 801717703512834060) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 98966516703378) (lf 981891931620196380) (lf 134153975529546) (lf 98966516703378)) (node (lf 1107986675685179542) (lf 981896874993221656) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 68725718605901) (lf 1004421473555382284) (lf 68725718605901) (lf 68725718605901)) (node (lf 1007735) (lf 7231925398996240449556) (lf 1007735) (lf 1007735))) (node (node (lf 8117288054694580748428) (lf 1116999922052169780) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 97926681079912863791333380) (lf 9150512887853136592924) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 6912794663) (lf 122609640243282) (lf 6912794663) (lf 6912794663)) (node (lf 3473695) (lf 7969822192339821985828) (lf 3473695) (lf 3473695)))) (node (node (node (lf 13356032135) (lf 3514795) (lf 93465736609834) (lf 13356032135)) (node (lf 837765199679471754) (lf 6641530507245635469328) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 61028197556295) (lf 927837186387722286) (lf 61028197556295) (lf 61028197556295)) (node (lf 16846315699) (lf 909801898767892488) (lf 16846315699) (lf 16846315699))) (node (node (lf 13892706443) (lf 1116999919636250640) (lf 990899676335603772) (lf 13892706443)) (node (lf 64325524299827) (lf 100059182333976) (lf 64325524299827) (lf 64325524299827)) (node (lf 5973401685) (lf 963882476215369804) (lf 5973401685) (lf 5973401685)) (node (lf 16712114393) (lf 990868890009960460) (lf 16712114393) (lf 16712114393))) (node (node (lf 48929945346069) (lf 109964249595944) (lf 9003002015344788996178) (lf 48929945346069)) (node (lf 16711622839) (lf 1080981565829988376) (lf 16711622839) (lf 16711622839)) (node (lf 121510666272924) (lf 122606552842276) (lf 121510666272924) (lf 121510666272924)) (node (lf 2105473) (lf 1098959680723976212) (lf 2105473) (lf 2105473))) (node (node (lf 1319055) (lf 1135014320695902262) (lf 1319055) (lf 1319055)) (node (lf 127007486189767) (lf 819754091852234792) (lf 127007486189767) (lf 127007486189767)) (node (lf 16712081609) (lf 8117197971152999383048) (lf 16712081609) (lf 16712081609)) (node (lf 3391789) (lf 8117450188125295378468) (lf 3391789) (lf 3391789))))) (node (node (node (node (lf 1597573) (lf 3522871) (lf 6789167522324991524902) (lf 1597573)) (node (lf 319523) (lf 112163272949836) (lf 319523) (lf 319523)) (node (lf 119310502109321) (lf 1116994970222805032) (lf 119310502109321) (lf 119310502109321)) (node (lf 68726792478797) (lf 7231862342004387381256) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 2885787659) (lf 3375481) (lf 972875381952970802) (lf 2885787659)) (node (lf 1433647) (lf 6715425569931664982032) (lf 1433647) (lf 1433647)) (node (lf 51133264076883) (lf 9150503893848021368884) (lf 51133264076883) (lf 51133264076883)) (node (lf 139104933028021) (lf 9002677717688710758412) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 5570453523) (lf 10939432984) (lf 8117459212916736180292) (lf 5570453523)) (node (lf 134702322573461) (lf 963869282075574296) (lf 134702322573461) (lf 134702322573461)) (node (lf 16644776136) (lf 1135039055815114836) (lf 16644776136) (lf 16644776136)) (node (lf 16846119099) (lf 9002956940865608237068) (lf 16846119099) (lf 16846119099))) (node (node (lf 10537361547) (lf 918841538044854318) (lf 10537361547) (lf 10537361547)) (node (lf 33539064504349) (lf 6641611578635998052380) (lf 33539064504349) (lf 33539064504349)) (node (lf 1876131) (lf 122607895019576) (lf 1876131) (lf 1876131)) (node (lf 3178761) (lf 9002983966861419020308) (lf 3178761) (lf 3178761)))) (node (node (node (lf 4630618117) (lf 3162439) (lf 107763280150566) (lf 4630618117)) (node (lf 1026919682161262724) (lf 131954482479188) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 8634058124478226456770) (lf 981897974504865832) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 16175194287) (lf 7969759126551875895304) (lf 16175194287) (lf 16175194287))) (node (node (lf 1946296333) (lf 3441023) (lf 990889781804892210) (lf 1946296333)) (node (lf 16174669969) (lf 900799095949033488) (lf 16174669969) (lf 16174669969)) (node (lf 64327672045637) (lf 9150422830154240180278) (lf 64327672045637) (lf 64327672045637)) (node (lf 16712130803) (lf 91268860657676) (lf 16712130803) (lf 16712130803))) (node (node (lf 46732801155093) (lf 819744752848519196) (lf 9002983993249698086980) (lf 46732801155093)) (node (lf 93696104730989123407855654) (lf 1116994970222805016) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 9224371956933029675210) (lf 14966390792) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 139105067245789) (lf 7231871355800711905300) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 85837127663781805736280084) (lf 900827139937992756) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1597507) (lf 7527172387765978988572) (lf 1597507) (lf 1597507)) (node (lf 7852564517) (lf 1099000917779185732) (lf 7852564517) (lf 7852564517)) (node (lf 3408153) (lf 8117333094534983532580) (lf 3408153) (lf 3408153)))) (node (node (node (lf 2617319431) (lf 3490135) (lf 801734199408476202) (lf 2617319431)) (node (lf 31338833174537) (lf 810727101253746704) (lf 31338833174537) (lf 31338833174537)) (node (lf 12249124504285601153036) (lf 1135039055815114792) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 1990771) (lf 74774038937608) (lf 1990771) (lf 1990771))) (node (node (lf 918820095555379332) (lf 878301992559493136) (lf 118759604551736) (lf 918820095555379332)) (node (lf 6863008549520194945170) (lf 819740897712504856) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 119311441649815) (lf 9298140900131284402234) (lf 119311441649815) (lf 119311441649815)) (node (lf 13872496543863466033208) (lf 7748434228663000907788) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 1237015) (lf 1116999920441557020) (lf 14093746258) (lf 1237015)) (node (lf 31339772813337) (lf 113255335444504) (lf 31339772813337) (lf 31339772813337)) (node (lf 6241820701) (lf 1004403881905946644) (lf 6241820701) (lf 6241820701)) (node (lf 14093889000144529899582) (lf 9002812830075578630164) (lf 14093889000144529899582) (lf 14093889000144529899582))) (node (node (lf 990879889489035404) (lf 878304194132918326) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 112713432342661) (lf 1116978477548601372) (lf 112713432342661) (lf 112713432342661)) (node (lf 1892519) (lf 134155384815724) (lf 1892519) (lf 1892519)) (node (lf 3195173) (lf 909817289648865316) (lf 3195173) (lf 3195173)))) (node (node (node (lf 22541666230281) (lf 3309923) (lf 882798992701292586) (lf 22541666230281)) (node (lf 8633913991695749628042) (lf 702640712344371216) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 1071978770998051014) (lf 1135002771931168814) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 66528306159701) (lf 134149546344456) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 7600842263877932630150) (lf 107212852920344) (lf 13556596796) (lf 7600842263877932630150)) (node (lf 33538930286629) (lf 113254932480024) (lf 33538930286629) (lf 33538930286629)) (node (lf 8120901719) (lf 1135019264605585484) (lf 8120901719) (lf 8120901719)) (node (lf 17249018041) (lf 7453367388276404027404) (lf 17249018041) (lf 17249018041))) (node (node (lf 31337759285257) (lf 10939433000) (lf 1098999263142969436) (lf 31337759285257)) (node (lf 33539064487979) (lf 1135026961187029016) (lf 33539064487979) (lf 33539064487979)) (node (lf 1827035) (lf 1004418176631062564) (lf 1827035) (lf 1827035)) (node (lf 8658034801) (lf 8117450179329202356244) (lf 8658034801) (lf 8658034801))) (node (node (lf 1826971) (lf 918841538850160698) (lf 1826971) (lf 1826971)) (node (lf 8486466157489772093634) (lf 927840484519739432) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 136354878750920) (lf 6272559592575707807752) (lf 136354878750920) (lf 136354878750920)) (node (lf 3359023) (lf 7969885242734605287460) (lf 3359023) (lf 3359023))))) (node (node (node (node (lf 1597575) (lf 3440955) (lf 765703203366191142) (lf 1597575)) (node (lf 1368227) (lf 1117004865827602499) (lf 1368227) (lf 1368227)) (node (lf 1663051) (lf 109956800512040) (lf 1663051) (lf 1663051)) (node (lf 8389501005) (lf 8117306057544056471560) (lf 8389501005) (lf 8389501005))) (node (node (lf 9597722763) (lf 3539321) (lf 107764085456946) (lf 9597722763)) (node (lf 11142328850567594819598) (lf 7600869285471334072336) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 51132995625029) (lf 963869282075836468) (lf 51132995625029) (lf 51132995625029)) (node (lf 9298276040563618513076) (lf 738667308729532428) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 14161191059) (lf 119859854393368) (lf 909834884116725828) (lf 14161191059)) (node (lf 134702322458773) (lf 1135006070465789976) (lf 134702322458773) (lf 134702322458773)) (node (lf 50033349713947) (lf 9298276023513268551766) (lf 50033349713947) (lf 50033349713947)) (node (lf 68727732084829) (lf 990868891083964428) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 14698111123) (lf 107214061338670) (lf 14698111123) (lf 14698111123)) (node (lf 68723570860061) (lf 7600869292068403839004) (lf 68723570860061) (lf 68723570860061)) (node (lf 1892515) (lf 1099000916973879352) (lf 1892515) (lf 1892515)) (node (lf 3326217) (lf 6272640672762163413028) (lf 3326217) (lf 3326217)))) (node (node (node (lf 9463472261) (lf 3162443) (lf 108862791794726) (lf 9463472261)) (node (lf 56628540153895) (lf 1080981571400237142) (lf 56628540153895) (lf 56628540153895)) (node (lf 8634058124478159274122) (lf 117653516222504) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16040911023) (lf 801715507710803976) (lf 16040911023) (lf 16040911023))) (node (node (lf 86321394720907) (lf 95668450910254) (lf 12348522552) (lf 86321394720907)) (node (lf 32439284441139) (lf 963849490866536464) (lf 32439284441139) (lf 32439284441139)) (node (lf 102762974726248130400632900) (lf 963870381587464246) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 16577880279) (lf 6789167508031340363788) (lf 16577880279) (lf 16577880279))) (node (node (lf 83418980840616371656237074) (lf 900827138327379996) (lf 115462009143366) (lf 83418980840616371656237074)) (node (lf 101717107957911) (lf 963880277192015896) (lf 101717107957911) (lf 101717107957911)) (node (lf 9224371956382669815962) (lf 1099000913752653832) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 1153060609606975708) (lf 9002758786880050085908) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 86322065875085) (lf 107214463991860) (lf 86322065875085) (lf 86322065875085)) (node (lf 680003) (lf 918820091528314908) (lf 680003) (lf 680003)) (node (lf 1876133) (lf 14966931530) (lf 1876133) (lf 1876133)) (node (lf 3375389) (lf 801730897652367396) (lf 3375389) (lf 3375389)))) (node (node (node (lf 9597689991) (lf 3391835) (lf 101166478721066) (lf 9597689991)) (node (lf 1333096278779019272) (lf 918813493921251344) (lf 1333096278779019272) (lf 1333096278779019272)) (node (lf 121509793849485) (lf 810743596075876398) (lf 121509793849485) (lf 121509793849485)) (node (lf 7718199347) (lf 7748515291257270468616) (lf 7718199347) (lf 7718199347))) (node (node (lf 3154255887) (lf 900827137522073616) (lf 9002956965054864048184) (lf 3154255887)) (node (lf 8929061901273685835922) (lf 85767544340504) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 135804116164759) (lf 9298077857433082495048) (lf 135804116164759) (lf 135804116164759)) (node (lf 136905775554777) (lf 7231952416195958210572) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 5838921751) (lf 107214061027368) (lf 134154915053656) (lf 5838921751)) (node (lf 66524279136281) (lf 1117005965339246616) (lf 66524279136281) (lf 66524279136281)) (node (lf 68725718556749) (lf 14966489108) (lf 68725718556749) (lf 68725718556749)) (node (lf 2105567) (lf 7748461254658811691028) (lf 2105567) (lf 2105567))) (node (node (lf 221207) (lf 107214598209590) (lf 221207) (lf 221207)) (node (lf 1026930679425286276) (lf 9298239962830412316700) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 16577781927) (lf 6272523563778688778248) (lf 16577781927) (lf 16577781927)) (node (lf 3162407) (lf 990882084149493796) (lf 3162407) (lf 3162407)))) (node (node (node (lf 79791760605864921497911300) (lf 3285391) (lf 11409391658) (lf 79791760605864921497911300)) (node (lf 4093992973) (lf 819734300642836496) (lf 4093992973) (lf 4093992973)) (node (lf 8781650092016033906830) (lf 9150404814656219037748) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 66528306045013) (lf 972852293551194120) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 1224988445433233416) (lf 107214061027352) (lf 884796) (lf 1224988445433233416)) (node (lf 64325255864357) (lf 131948911853592) (lf 64325255864357) (lf 64325255864357)) (node (lf 8120901717) (lf 963883575726997582) (lf 8120901717) (lf 8120901717)) (node (lf 2056315) (lf 8117450174931155845132) (lf 2056315) (lf 2056315))) (node (node (lf 84626873552489231146975240) (lf 119859854393384) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 94905178124558541550600218) (lf 810733698323644444) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 193520221224992) (lf 14966636582) (lf 193520221224992) (lf 193520221224992)) (node (lf 17249050865) (lf 7969903248337021779988) (lf 17249050865) (lf 17249050865))) (node (node (lf 999887088542466190) (lf 963872585778118714) (lf 999887088542466190) (lf 999887088542466190)) (node (lf 1646665) (lf 1080962874132037672) (lf 1646665) (lf 1646665)) (node (lf 7449976939) (lf 7231790284410349322248) (lf 7449976939) (lf 7449976939)) (node (lf 3506479) (lf 115459727441956) (lf 3506479) (lf 3506479)))))) (node (node (node (node (node (lf 155655) (lf 3326259) (lf 7969939285930133831716) (lf 155655)) (node (lf 2214797329) (lf 1116994973108994106) (lf 2214797329) (lf 2214797329)) (node (lf 1477229061188665352) (lf 100061195714600) (lf 1477229061188665352) (lf 1477229061188665352)) (node (lf 16040943787) (lf 666607518889443336) (lf 16040943787) (lf 16040943787))) (node (node (lf 79174032212100) (lf 3482023) (lf 9003001993354556440618) (lf 79174032212100)) (node (lf 7315169293) (lf 79170474672144) (lf 7315169293) (lf 7315169293)) (node (lf 133605361377491) (lf 900818887158333492) (lf 133605361377491) (lf 133605361377491)) (node (lf 112434528969722038816768052) (lf 6567707499954620760076) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 9731940489) (lf 102265520603160) (lf 1098997064119550012) (lf 9731940489)) (node (lf 64324987297813) (lf 95663149137944) (lf 64324987297813) (lf 64324987297813)) (node (lf 8120901657) (lf 981902372551442516) (lf 8120901657) (lf 8120901657)) (node (lf 16980599019) (lf 8117477196528920117260) (lf 16980599019) (lf 16980599019))) (node (node (lf 84628054252200188107194376) (lf 138549404860456) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 138001260044443) (lf 927827290380107804) (lf 138001260044443) (lf 138001260044443)) (node (lf 942181) (lf 1004410480989077554) (lf 942181) (lf 942181)) (node (lf 3162371) (lf 134150351650836) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1597587) (lf 3547567) (lf 828753598149492774) (lf 1597587)) (node (lf 2751766533) (lf 981897981551394894) (lf 2751766533) (lf 2751766533)) (node (lf 99740291233316286277107722) (lf 1135017065582231592) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 7584211023) (lf 91268592222216) (lf 7584211023) (lf 7584211023))) (node (node (lf 13624270987) (lf 3416479) (lf 118759201898546) (lf 13624270987)) (node (lf 16040452263) (lf 9297969740255699828752) (lf 16040452263) (lf 16040452263)) (node (lf 64327135158293) (lf 8855401024664405458996) (lf 64327135158293) (lf 64327135158293)) (node (lf 2023543) (lf 7969732107153134878732) (lf 2023543) (lf 2023543))) (node (node (lf 14161436819) (lf 138551552344088) (lf 134153572876356) (lf 14161436819)) (node (lf 1098977826827436180) (lf 963870381587218456) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 121510733439131) (lf 1004392885984198664) (lf 121510733439131) (lf 121510733439131)) (node (lf 68727329235005) (lf 7231862348601457147924) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 1286173) (lf 1116988376039227438) (lf 1286173) (lf 1286173)) (node (lf 11658900734477227950108) (lf 9297969746852769595420) (lf 11658900734477227950108) (lf 11658900734477227950108)) (node (lf 1990819) (lf 134155384815676) (lf 1990819) (lf 1990819)) (node (lf 3490065) (lf 747687705345048612) (lf 3490065) (lf 3490065)))) (node (node (node (lf 11074117765) (lf 3457359) (lf 134151559610406) (lf 11074117765)) (node (lf 819750800901554310) (lf 1135026965952036954) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 59929625469003) (lf 1080981565829988392) (lf 59929625469003) (lf 59929625469003)) (node (lf 1657395039200723052) (lf 8117396129536604045320) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 112710479126669) (lf 89619861667856) (lf 107764488110136) (lf 112710479126669)) (node (lf 102816619602099) (lf 9150548910053085855760) (lf 102816619602099) (lf 102816619602099)) (node (lf 12618104419557713788998) (lf 9150666024534118629430) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 9150697582724241866934) (lf 8117333081340843999244) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 99516339626117) (lf 85767544659996) (lf 118760812511306) (lf 99516339626117)) (node (lf 828762948696850582) (lf 927853678659469336) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 6241869853) (lf 1004410478438940684) (lf 6241869853) (lf 6241869853)) (node (lf 1056887) (lf 765693307761541140) (lf 1056887) (lf 1056887))) (node (node (lf 121506840682637) (lf 1080962877555081268) (lf 121506840682637) (lf 121506840682637)) (node (lf 1613893) (lf 9298077833243826683932) (lf 1613893) (lf 1613893)) (node (lf 7449927751) (lf 1826924) (lf 7449927751) (lf 7449927751)) (node (lf 3522845) (lf 7231952429390097743908) (lf 3522845) (lf 3522845)))) (node (node (node (lf 13355835527) (lf 3440993) (lf 11408998442) (lf 13355835527)) (node (lf 7181131819) (lf 1116971880478343184) (lf 7181131819) (lf 7181131819)) (node (lf 990904631520952460) (lf 900815588623450158) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 16577880275) (lf 108860778528776) (lf 16577880275) (lf 16577880275))) (node (node (lf 11745239183) (lf 981891930814890000) (lf 13153894460) (lf 11745239183)) (node (lf 64325255864371) (lf 1134992876326060056) (lf 64325255864371) (lf 64325255864371)) (node (lf 9076798002144061472918) (lf 9150548940839411433544) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 17249018101) (lf 882782497342455820) (lf 17249018101) (lf 17249018101))) (node (node (lf 14429905047) (lf 102265520603176) (lf 972892975481421906) (lf 14429905047)) (node (lf 11511308765289616048152) (lf 136347495596056) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 139103053766813) (lf 1004393987374891044) (lf 139103053766813) (lf 139103053766813)) (node (lf 2023647) (lf 972858889278554132) (lf 2023647) (lf 2023647))) (node (node (lf 10551816850932691550222) (lf 1080971125167358006) (lf 10551816850932691550222) (lf 10551816850932691550222)) (node (lf 98531217785703672605851654) (lf 95663149137960) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16712081637) (lf 7453115184498247565320) (lf 16712081637) (lf 16712081637)) (node (lf 3506473) (lf 107763145932836) (lf 3506473) (lf 3506473))))) (node (node (node (node (lf 1138821) (lf 3424567) (lf 9002983975657512042532) (lf 1138821)) (node (lf 1319069) (lf 918844288233209928) (lf 1319069) (lf 1319069)) (node (lf 119310502125705) (lf 1135007169977434152) (lf 119310502125705) (lf 119310502125705)) (node (lf 1126030764498567338) (lf 6567779555349635563528) (lf 1126030764498567338) (lf 1126030764498567338))) (node (node (lf 109960827576454) (lf 3277173) (lf 882803388063383602) (lf 109960827576454)) (node (lf 1351139264657915916) (lf 1134986279256391696) (lf 1351139264657915916) (lf 1351139264657915916)) (node (lf 1089988771729391762) (lf 7600977391653600460852) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 136905641320629) (lf 81373255860236) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 1812111379) (lf 112161125400600) (lf 7453376426261984362564) (lf 1812111379)) (node (lf 134702591025331) (lf 918833285130780696) (lf 134702591025331) (lf 134702591025331)) (node (lf 14564376776) (lf 1080983764853276756) (lf 14564376776) (lf 14564376776)) (node (lf 16846315707) (lf 120955675049996) (lf 16846315707) (lf 16846315707))) (node (node (lf 6107127827) (lf 878301994572759086) (lf 6107127827) (lf 6107127827)) (node (lf 137451504222362) (lf 1080949679992406044) (lf 137451504222362) (lf 137451504222362)) (node (lf 1925349) (lf 1004421476105519154) (lf 1925349) (lf 1925349)) (node (lf 3293443) (lf 9002956945263654748180) (lf 3293443) (lf 3293443)))) (node (node (node (lf 2483101701) (lf 3260741) (lf 990883183661121574) (lf 2483101701)) (node (lf 125356406513826) (lf 117660831105108) (lf 125356406513826) (lf 125356406513826)) (node (lf 129207314784459) (lf 1135019264605519912) (lf 129207314784459) (lf 129207314784459)) (node (lf 16175194347) (lf 765686707470549000) (lf 16175194347) (lf 16175194347))) (node (node (lf 7453250302387237781643) (lf 3539325) (lf 9002956961756329164850) (lf 7453250302387237781643)) (node (lf 1071952929991475342) (lf 9150404794865009737744) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 64327403610181) (lf 9150666023434607001652) (lf 64327403610181) (lf 64327403610181)) (node (lf 8121147447) (lf 6272640659568023879692) (lf 8121147447) (lf 8121147447))) (node (node (lf 15944596496389) (lf 878297595318222876) (lf 9002956971651933814852) (lf 15944596496389)) (node (lf 30239992635415) (lf 918836583665713176) (lf 30239992635415) (lf 30239992635415)) (node (lf 120410684874907) (lf 1004410478170505224) (lf 120410684874907) (lf 120410684874907)) (node (lf 114852675792889672658288700) (lf 738671709997269012) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 51131384569869) (lf 819754099167117364) (lf 51131384569869) (lf 51131384569869)) (node (lf 1515681) (lf 9150404801462079504412) (lf 1515681) (lf 1515681)) (node (lf 7315693637) (lf 1004418178778546244) (lf 7315693637) (lf 7315693637)) (node (lf 3293461) (lf 93469494558756) (lf 3293461) (lf 3293461)))) (node (node (node (lf 13221798021) (lf 3359063) (lf 801734196187250730) (lf 13221798021)) (node (lf 8486322024707295297670) (lf 1135043458626453624) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 51132458639373) (lf 1117012562409111592) (lf 51132458639373) (lf 51132458639373)) (node (lf 202318730371180) (lf 9127297032) (lf 202318730371180) (lf 202318730371180))) (node (node (lf 918813498284261508) (lf 810737552788455440) (lf 9002893914660080746552) (lf 918813498284261508)) (node (lf 133603213615283) (lf 85764591550488) (lf 133603213615283) (lf 133603213615283)) (node (lf 119311441748167) (lf 981886979388637242) (lf 119311441748167) (lf 119311441748167)) (node (lf 13872528070710259515480) (lf 7231925394598193938444) (lf 13872528070710259515480) (lf 13872528070710259515480))) (node (node (lf 98966046916740) (lf 1080953531236483100) (lf 990902975944425546) (lf 98966046916740)) (node (lf 1107986125593821334) (lf 1080976068271767576) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 68725718605853) (lf 122604942622732) (lf 68725718605853) (lf 68725718605853)) (node (lf 1007727) (lf 97866467393556) (lf 1007727) (lf 1007727))) (node (node (lf 990879889489084564) (lf 1135006073083625524) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 97926681115941660810297348) (lf 963856087936303132) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1958119) (lf 1099000918718709842) (lf 1958119) (lf 1958119)) (node (lf 3490079) (lf 8117396144929766834212) (lf 3490079) (lf 3490079)))) (node (node (node (lf 7305658333200028598407) (lf 3539297) (lf 1098971775351881770) (lf 7305658333200028598407)) (node (lf 1053944579064422562) (lf 7379400270195359711248) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 1504262753983479822) (lf 963865983540953134) (lf 1504262753983479822) (lf 1504262753983479822)) (node (lf 16309182643) (lf 115457848393736) (lf 16309182643) (lf 16309182643))) (node (node (lf 11745222791) (lf 1134996725959720976) (lf 107759387836476) (lf 11745222791)) (node (lf 29140480991253) (lf 102258474024984) (lf 29140480991253) (lf 29140480991253)) (node (lf 66526426882133) (lf 981896874993287244) (lf 66526426882133) (lf 66526426882133)) (node (lf 16712114361) (lf 76973062193164) (lf 16712114361) (lf 16712114361))) (node (node (lf 31337759301641) (lf 112163272884264) (lf 990910672525819992) (lf 31337759301641)) (node (lf 16711622837) (lf 1117010363385823256) (lf 16711622837) (lf 16711622837)) (node (lf 138553297944732) (lf 1004410480049553444) (lf 138553297944732) (lf 138553297944732)) (node (lf 8658067577) (lf 107762072190996) (lf 8658067577) (lf 8658067577))) (node (node (lf 1826977) (lf 900822190994817082) (lf 1826977) (lf 1826977)) (node (lf 113812943986823) (lf 837768490630152232) (lf 113812943986823) (lf 113812943986823)) (node (lf 1117024664420122824) (lf 630578721870413832) (lf 1117024664420122824) (lf 1117024664420122824)) (node (lf 3457325) (lf 882795694166409252) (lf 3457325) (lf 3457325))))) (node (node (node (node (lf 1138823) (lf 3277113) (lf 765703200144965670) (lf 1138823)) (node (lf 352291) (lf 963882483530252364) (lf 352291) (lf 352291)) (node (lf 13490495625) (lf 1135009369000722472) (lf 13490495625) (lf 13490495625)) (node (lf 68727060930637) (lf 7305649318299359805448) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 2885804043) (lf 3424633) (lf 990889780730888242) (lf 2885804043)) (node (lf 11142112669538808283150) (lf 6862999522521609830416) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 48933972369477) (lf 9298077846437966217268) (lf 48933972369477) (lf 48933972369477)) (node (lf 136905641205941) (lf 6125057699778824273932) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 10134659219) (lf 13086916632) (lf 891820485607211076) (lf 10134659219)) (node (lf 101716973625493) (lf 981883680853491736) (lf 101716973625493) (lf 101716973625493)) (node (lf 1794139) (lf 1135043453861691476) (lf 1794139) (lf 1794139)) (node (lf 9298289549712696230074) (lf 8117540246923703418892) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 12550643867) (lf 927837191689322542) (lf 12550643867) (lf 12550643867)) (node (lf 68723570860085) (lf 7527055294175667142684) (lf 68723570860085) (lf 68723570860085)) (node (lf 1925351) (lf 1004418177973239864) (lf 1925351) (lf 1925351)) (node (lf 3211529) (lf 990873289130475540) (lf 3211529) (lf 3211529)))) (node (node (node (lf 2483200005) (lf 3293511) (lf 7748515307749944885286) (lf 2483200005)) (node (lf 1368103) (lf 136352529055828) (lf 1368103) (lf 1368103)) (node (lf 8043708269824413548682) (lf 1080977167783411752) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 16040943823) (lf 765686710691774472) (lf 16040943823) (lf 16040943823))) (node (node (lf 42333143965709) (lf 3473791) (lf 9003001997752602951730) (lf 42333143965709)) (node (lf 1974417) (lf 7896107262643771342864) (lf 1974417) (lf 1974417)) (node (lf 51132995510293) (lf 7896107283534492270646) (lf 51132995510293) (lf 51132995510293)) (node (lf 16712130791) (lf 7969741114352389636108) (lf 16712130791) (lf 16712130791))) (node (node (lf 46732801187861) (lf 878301993364799516) (lf 990899677409542212) (lf 46732801187861)) (node (lf 93696104730989123407855638) (lf 918844280247222296) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 8191345281055680184474) (lf 1004418174752014344) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 141304224719069) (lf 91269397528596) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 85837127663781805736280076) (lf 927840490224205876) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 565315) (lf 900805693018800156) (lf 565315) (lf 565315)) (node (lf 6778560549) (lf 14966898758) (lf 6778560549) (lf 6778560549)) (node (lf 3424537) (lf 765702103854563364) (lf 3424537) (lf 3424537)))) (node (node (node (lf 4764803079) (lf 3211609) (lf 9002812842170206535722) (lf 4764803079)) (node (lf 31338833158153) (lf 819734300642705424) (lf 31338833158153) (lf 31338833158153)) (node (lf 12249124504285601103884) (lf 1135043453861691432) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 8255348851) (lf 1098953083654209544) (lf 8255348851) (lf 8255348851))) (node (node (lf 1171471) (lf 837759150552727568) (lf 120958627840056) (lf 1171471)) (node (lf 8929061901273753084066) (lf 900805692213133336) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 135804250415255) (lf 918844280784126024) (lf 135804250415255) (lf 135804250415255)) (node (lf 13872528070710259286072) (lf 801717706734059532) (lf 13872528070710259286072) (lf 13872528070710259286072))) (node (node (lf 3691192343) (lf 1134996726765027356) (lf 134154512400466) (lf 3691192343)) (node (lf 66524279136309) (lf 963883575726948376) (lf 66524279136309) (lf 66524279136309)) (node (lf 8389369933) (lf 122605479100436) (lf 8389369933) (lf 8389369933)) (node (lf 2105595) (lf 828743699323617300) (lf 2105595) (lf 2105595))) (node (node (lf 270363) (lf 900827140072210486) (lf 270363) (lf 270363)) (node (lf 1026932878649893058) (lf 1134992876326518812) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 16040911047) (lf 5460866824533992112136) (lf 16040911047) (lf 16040911047)) (node (lf 3260709) (lf 11006345252) (lf 3260709) (lf 3260709)))) (node (node (node (lf 40133852274697) (lf 3342691) (lf 108863060230186) (lf 40133852274697)) (node (lf 4093992997) (lf 8855139796094808195088) (lf 4093992997) (lf 4093992997)) (node (lf 999912930287337614) (lf 7379517383576880857140) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 68727329415253) (lf 8117513223126915891208) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 1187857) (lf 10939072536) (lf 990902974870536252) (lf 1187857)) (node (lf 33538930286613) (lf 5637472280) (lf 33538930286613) (lf 33538930286613)) (node (lf 5973401625) (lf 9150548943038434689100) (lf 5973401625) (lf 5973401625)) (node (lf 141303956054201) (lf 107761535320076) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 48929945329673) (lf 13086916648) (lf 48929945329673) (lf 48929945329673)) (node (lf 67624059232307) (lf 1117024657037197336) (lf 67624059232307) (lf 67624059232307)) (node (lf 1827031) (lf 1004421475165995044) (lf 1827031) (lf 1827031)) (node (lf 1056889) (lf 882786898073387028) (lf 1056889) (lf 1056889))) (node (node (lf 1237135) (lf 927848738104918074) (lf 1237135) (lf 1237135)) (node (lf 8486430125394151096454) (lf 98961684070440) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 136355549855944) (lf 6567707497755597504520) (lf 136355549855944) (lf 136355549855944)) (node (lf 3408175) (lf 111061680865316) (lf 3408175) (lf 3408175))))) (node (node (node (node (lf 1204363) (lf 3473723) (lf 801731997163995174) (lf 1204363)) (node (lf 1400995) (lf 1117004870861127756) (lf 1400995) (lf 1400995)) (node (lf 50033081294923) (lf 963880277192015912) (lf 50033081294923) (lf 50033081294923)) (node (lf 110016824881924623630630988) (lf 738665112927502344) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 10403029131) (lf 3187075) (lf 882803390747803698) (lf 10403029131)) (node (lf 11745452199) (lf 810727103401459728) (lf 11745452199) (lf 11745452199)) (node (lf 64327672045651) (lf 981883680853753908) (lf 64327672045651) (lf 64327672045651)) (node (lf 1135043461982863540) (lf 7231862344203410636812) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 12013723795) (lf 131954482479128) (lf 115461874925636) (lf 12013723795)) (node (lf 828761849185206420) (lf 900819985864507416) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 12765696388745191374874) (lf 9298276025712291807322) (lf 12765696388745191374874) (lf 12765696388745191374874)) (node (lf 68727732084797) (lf 1098955282677858316) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 12550627467) (lf 963877534318641198) (lf 12550627467) (lf 12550627467)) (node (lf 4094074909) (lf 810733700471226396) (lf 4094074909) (lf 4094074909)) (node (lf 1990891) (lf 122608700391484) (lf 1990891) (lf 1990891)) (node (lf 3375377) (lf 6789149506826970382372) (lf 3375377) (lf 3375377)))) (node (node (node (lf 10000343173) (lf 3391821) (lf 111061815083046) (lf 10000343173)) (node (lf 88859811084653856798556166) (lf 1117010366271782998) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1679437) (lf 119852807913512) (lf 1679437) (lf 1679437)) (node (lf 16040714415) (lf 9002812823478508863496) (lf 16040714415) (lf 16040714415))) (node (node (lf 112709673787531) (lf 89619861536784) (lf 972878680487854136) (lf 112709673787531)) (node (lf 32439284424723) (lf 981863889644453904) (lf 32439284424723) (lf 32439284424723)) (node (lf 102762974726248130400632852) (lf 1080963973643927606) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16577880247) (lf 7231889365801174908940) (lf 16577880247) (lf 16577880247))) (node (node (lf 83418980840614172431630340) (lf 918823944650850332) (lf 118760544075846) (lf 83418980840614172431630340)) (node (lf 135802102669491) (lf 981894675969933336) (lf 135802102669491) (lf 135802102669491)) (node (lf 1810525) (lf 1004392886252634124) (lf 1810525) (lf 1810525)) (node (lf 140754468946140) (lf 6789167512429386874900) (lf 140754468946140) (lf 140754468946140))) (node (node (lf 121506572230805) (lf 963869287243235380) (lf 121506572230805) (lf 121506572230805)) (node (lf 1614019) (lf 7896125283639350624284) (lf 1614019) (lf 1614019)) (node (lf 16443547845) (lf 1004418179181199434) (lf 16443547845) (lf 16443547845)) (node (lf 3391773) (lf 97867541135396) (lf 3391773) (lf 3391773)))) (node (node (node (lf 10134560903) (lf 3473755) (lf 7969822195638356869162) (lf 10134560903)) (node (lf 1333096278779002888) (lf 79170474541072) (lf 1333096278779002888) (lf 1333096278779002888)) (node (lf 121509793800333) (lf 9150395804158429397038) (lf 121509793800333) (lf 121509793800333)) (node (lf 16577896691) (lf 7969876220142187741192) (lf 16577896691) (lf 16577896691))) (node (node (lf 5301739535) (lf 918841536031588368) (lf 972878681830260792) (lf 5301739535)) (node (lf 1482805) (lf 963856087935844376) (lf 1482805) (lf 1482805)) (node (lf 135804116066455) (lf 963880277192114248) (lf 135804116066455) (lf 135804116066455)) (node (lf 136905775554745) (lf 101164465455116) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 12282159251) (lf 98966985670696) (lf 14764834908) (lf 12282159251)) (node (lf 31339638497305) (lf 1135020364117164056) (lf 31339638497305) (lf 31339638497305)) (node (lf 68725718556701) (lf 1004418175557320724) (lf 68725718556701) (lf 68725718556701)) (node (lf 2056439) (lf 828743702544842772) (lf 2056439) (lf 2056439))) (node (node (lf 221199) (lf 963877534855512118) (lf 221199) (lf 221199)) (node (lf 1026932878448541828) (lf 9298275991627431346204) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 15503777959) (lf 6567671468958578475016) (lf 15503777959) (lf 15503777959)) (node (lf 3309863) (lf 90167201726500) (lf 3309863) (lf 3309863)))) (node (node (node (lf 79791760605869319544422404) (lf 3375473) (lf 134151828045866) (lf 79791760605869319544422404)) (node (lf 7315365931) (lf 837748699420753936) (lf 7315365931) (lf 7315365931)) (node (lf 1728595) (lf 7379535397975390371892) (lf 1728595) (lf 1728595)) (node (lf 66528305913909) (lf 9002983960264349253640) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 1224996691971784716) (lf 98966985670680) (lf 16375513148) (lf 1224996691971784716)) (node (lf 64325255864341) (lf 136347495235608) (lf 64325255864341) (lf 64325255864341)) (node (lf 5973385241) (lf 1080977167783460942) (lf 5973385241) (lf 5973385241)) (node (lf 8389615707) (lf 882782500026875916) (lf 8389615707) (lf 8389615707))) (node (node (lf 84628054144109948558278664) (lf 131952334995496) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 94905178124557991190806554) (lf 819740897712603164) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 1585337443753328672) (lf 14966669354) (lf 1585337443753328672) (lf 1585337443753328672)) (node (lf 2105597) (lf 115458653700116) (lf 2105597) (lf 2105597))) (node (node (lf 1318945) (lf 963877535123947578) (lf 1318945) (lf 1318945)) (node (lf 48933166964805) (lf 1116991671687872552) (lf 48933166964805) (lf 48933166964805)) (node (lf 8255283307) (lf 81372987424776) (lf 8255283307) (lf 8255283307)) (node (lf 3522863) (lf 118758262374436) (lf 3522863) (lf 3522863)))))))
set_option maxRecDepth 524288 in
private def p36385 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4b36135838a87bb010c1ee46318baa17d2317c6310c5e16aa965c2050aaa4b263bb926d0d9e4b1e43388979132225a961c2050aaa15fa6f6d2c31bda06b40d78dd69bdb38140d48deca58b17542f852c39bf6378c0d58e52a58300fc0434b3595ca0e6459a52738b8649ca95fcf79226a126c89752bd9f3244e4252916ca5770edc01c813f24ea0f3a247c66f091d4ae62bb86c107e2139a95bcf3d2092129481d51019eda440425290f0891f049c24752b598862d9c03a8ac2a5672614491807511d92ae65a1807515714ac61e1860d0b554abe0228090a55b166c00e824ca3c301248f052ab8082018404343df809e0f7a954c11d09214a9e00a801d010d4a9600c8086a54715dc28852a185ba00a4134819f071d4a7e3ad873ea53b0184126529b8aea15dc24552998bba17643b542c384320b0a94bc3c5023a123a94ac70b0719482e3be920aa5271dfc1d95291878a123a3cdc8610f354a3e01f808ca51b0f0420685d307ed46b610e85d504911fd68d687f4a517037414e5289841a15a494252878e160e3a942c19703a14a0e30680ad04e54a063b7867b0e5d49fe31e86390b550f2e1db83ca9e3b2acc05a8bb49e132b9405a8a669d133c240bd81771d113c2677081751d253c1e7838f091dfa110c78e4f099e0e3c242208efe9e13111c783cf091e0e113477a505f9c5a3cfc0bb905e889311242229136a4fb00d493d4235843608d293dc5af07a120c64308830a4f3170c02782328f5f21843d752778ca619443b5422d808e08b211ac047046949d641987b1904a1ec2939c04f0461462e2ef918aa4e304dc0da526f83ee0aba122c761048a0aba936c4fd0afd49ae3bf873ea4d318a4933c869110e221432652658c520eb406e829aa4c722944538880a4c318a430c864aa4bf1de42c0525584360c7492a525d90021eaa92dd2330ef61daa92cc6e30dea1daa92bc177096604fa400c89f100149560258232a4a703a40855251a4a216d42d8913aa4a33fbc2d68ff0a49f493c89285b322c5493e2d685af224d49360938492866f0eac19b524b8f2e20aa924c4ed09ee2d22923c0310799092e10e806d054e092a922c4ed09ee2da2921d12108a23c32920c0a3086d48fe0cc8195086d48f62bb91930052064c0fe523b91661fd291cc581036648de43287bf914e1efa8e6c507239948463579210a46b1de431384710c9a46b442152338e0e1c142d540d58c0a1902068c0d1001e0352918c21d049548be0518438a31708748c5522da45644949109118a45748ac22284431e2148ae8a584511e0948a612990029cd7396c73984431cd5489e2dc86ef0be1489638485670e7d488e0c68520a443112c2218ef6a43f18a4326521d8c5208e414e44798af203cc23c521b814610ea90cd219224a113c7885219889a114c77b52179e1e457c228912290d721b443552158b7a484e0238230a4230eac11c8629053a078419c520f8e0606441bd520d8e26482e317876aa41315d438a876aa40f19bc09382d883ab197c2d586b70d41074e0e981e903a9481617984bb02220502901c5cd00b60fa2900c7d50f2f22843cb51ff9f9a437c8fec285217d47ee0838086a3f342fc2de8fcd050a437a8fbc70b0ed547d642788b30f6547ce3c48828a3e300f408380ce9127032c0de81c303f921ee449887aa3df190c15c51ed8b2a163c13851eb8e4a1a223c6c78d111e1a228f4c6c502ce0d2a8f3c017001e022a8f2c1c90295478e2d9803909760f428f0c45f07bd477e253811302814776362816709c9476e10281e70afe1f244598862a3b31f5c3d6c87d0f59475e36d86e70ed5475602483daa3a7056435681850dae47463dd886d1135473e20c808ea39b0eac0ab86af0672472e36b880b116622520a9c5bd045d05360a980110299024605080ca811f0244006808ea3931b84379876aa3870f0c8e151c78baa0d04034824ca38b46ec0a451c38c1a02b421c51c1877e104c1ee51b78e260e2a002c005000646da8dfc0a1053e09c28dec149003e46ec08480caa377046408b81fc88f318fc23c51b98af218fc23e474384fe3ed21ecc3bf07b11d063a087570e8546161108315230946de32d82c2a36b15e423c51b38fbe20de4308836a3630a7c15c51af8c8617ca8d6c8b310fd20f644f883c906b0efc1ef47898f1220d28d5c3bf0b860f7a8d2c3bf2349200e3c68802a353086c18b822ca34f0efc1ee51a58b7e0f7a8d1c11b02a108c610d82308fbb227c3ee51a1843616f4118519f843608d28cec21b0b7a08d28cdc20900ea46662c091978206465643487a5910e1e928c9c16102ca00a28c8c16302be00a28c7c709033214e28c6c0dd0201462e036824c83cb07940ef870106fa1cc43c9c8191166228a3c8c6290ef20374105858110c621a43c9879110b61e94442852101fe112c3255189861a046c16c46a5816a03ea34fc6a50b221a7a8c3c4ff09fa13b45b751858236199416c518383d607c40e84cf796a213dc67b508d832a066421d4fbb8eba1d6c1e083c308f90b9e0f681f303a10b86170908d05ce3f84171909a85c33eec17c82e105ea3f0a8c0c75722ff065c1c642e785ce0bf47de508da2fe3eee84682ed06063eea846cfd305d242328bfcfc521160bc4862517d8eba019403481fca2ef01248bb517b808a05428bcc3b709620f2a8bbc45b07bd) (ReplayFast.packedGroup 6 0x8149a2535d8c4e32629adc42908f14d363b8934d04894cb638088a70c52098c43f923b10324cb414d41e58e021cc40f288a326b348ec14d535783461c5429d535587d611da327c3eb08f61d9427346498c9e1d243245353840a16029a8c58104122c6a9a6c86510d2223c442934ca69f01d458d534d8e621d3c325534b84c60a6a9a4c55119454d1e020919ea68b09149a1d237036d4d0643587fca67f037c237533d8f4a040299dd32f0c994ce60c581b6a66f155465153358146034a999c2b7195d4cc6384853a839b04ac0e6532fa652160a996c1df06f94b460c686ff25a14cae313864ca65321ac44453278c5a0a72992c5d525394c8e2e985f4a6431fa4445531f82024c763d4864ca6371e943e153198afe4c5e3989315911e2192989c245232a0402988c0c703994c3e025919ca61b21cc43152f5833232aa974c78f10c54b7603a80b50205466610580b923314b2e02e805f03f94b2600587cea32f465c12252bf81fe192c3d4c7a911154a86319847aa51700f4065927d802e021a93dc5b325e949b611c8f9ea4c30fac273525781be0402923c041233948e63b992198ab615fa90bc1270cde0b6a908c00d00320542905c221254146f602291bc9127011444947918a861e4279ec21d1e79481635692dca3a713f496451cd840a48e28dfc35b242145e627c91d29177087497448b989fa4b2a45bd037257d22d6016925691671ddc93648a78ee24982452c35d2399228690c92168d4b080c35244498896112244fc45124f92266383920a910f0eb4945486d876e49ea430c3b7248d210601c920487d3087c8df429b875a0a6a19cc3b907d10cd61d5833884830854120423f842a08fa14ec3ad05390a5e1d6829686670eac19a429987560cca115c3ad0531084e109822a858b086416243cd876e0f32413c03922f10f261db83c887a30edc1e84483877a120a1f2c3b907c90f9e1dc83e68f97209c3e54815904e20523ffc8270ffd1fce41387f28fd3209c3f447a9904e1ea20f3c86d03cd1f1643687c4904b21b442047a790da1e9a3ddc86d0f75208e41288228fb720943ed479d904a1e72403c825100d002e430800a909721844254885910e2212423c887108d20ee443883a8ff7221c3fd47ef910e1fba3f2c8870fc9213644c884c9013226440448539132214a41cc8991071223e45388a490bb229c42e483f914e20fa40dc8a710351fb645387ec90e722cc439478f91661e3a42dc8b310b5213e459884e908722cc421481991662062405c8b3101521f643e888e90b321f442c481790fa205a42bc8a110ad21c644f88708f0f227c3c34849913e21223aac8b70ea922c645d875490ef22e43aa4875916a1d52439c8b10ea9162e439858a90e321c42c547d190ee162a3e7c8750b15079e3e781e68f9b1f340f347cb8fa2079a3e4c7cb03cd1e3e3e481e680171e3c005478b8f16002a3c3c78700154c2e026883486ff0ea41bf437b87520dea1bec3a906f9109e1dd8426890b0ef424252ef843e4bba1eec3bf07b94a7e3b0929ea53b087494e51e1877e47821efc3bf07bd4ac610f92b0a513031c94452a9878a4aa2116c21b04590916105925e81df03bc122523f878648fa920c3c324814936337924ca4370f0c90d51e3876e478a907c3a9241d054e10d8152a45f0f0c91752038772480a8eac3bf23a94b9e2dd91c0a31f159c8c751a9809646a2117c21b045d11f62bc847c84db087c1364271843e09c2137c21f04dd45de1e1917687b70efc1ed45358aea14d21ebc3bf07ad10f61e1843c886f0f0c21b4435878610d28c4c221231111de2bc847688eb15e423a447b8af211ea245c3c50915093610e824c84930874124424f843a093a139c21f04e50b5611082d485b3088416c4493878a124a246c3c50919091e10e824687f30f041fc44e98aee13a2273c57709cd13962bb84e485bb088416e42d784420b5a16dc22105b509d610f827487f70f041fd43f787820fda1fac3c107e910e61e1843888770f0c21d4491878a1242270c57709c1138e2bb84e28a7b15d429e45398aea14e229bc5750a6d14ee2ba853aa11b0f0c84652ad87824b9a94dc3c525354a0e10f92828b5316a495652558b82495293cc21b24f147762bb91dca40f088490351c7843a471a984c04d23494c1e01f92a502914c162dc869ca6070444161925d02814c060c092ff90ce1ede44c87b6a09b080c05a86a503be06c281dc55319453cf62ea824c8497177c1254f359e6a3cf482684b120754bf601c83cea5f7050497cd275079d1f8e44c87e290ab21b442a480f9132203a97bc197039508ce1238249001a163411952f58d0e4bce1e792f19062224295bc11125753ce679c92b6a5df0a840528270a5db48ec3f052eb8f5e2242974c06501d648c2973c06d0bbe0fea075c0ef01d600a21e7c3b7079d4b9600a859304614b8e2cd801d246140de81b8499096612bc7b85037a06e129c2518f72a06f3e2425d91289e771c242b3873c891f0f142474f359e6a40e425d8f3a9e6b12cc2578f349e734b8c79c84bb206d4b8e25384a31e694b8610d85d52342003412652df894e44aa96ec77725a6120442d885d1166229c431885124da4b6e0ec84caa5b31ddc27e85552586081496bc86f036a1f1e41387c6a5ab06d414481b2a5a7064438192d18902147a967c70b0715)) (q (ReplayFast.packedGroup 6 0x5b42c1541b807a032a974c4f702b24ba42c1541980ee0612a0bc1dd06f9505609882010369504e37f8730a8231eec409540f8ebe1afc36292970a7150360af8346a81711bc4238868a8130af490753ef8aa608249f7540582ce139a9fdc55326994fbe27f93d18afe4c5439753cd902a22c20f2c26303c94c5e3b99316a7930f141e18536886310c40d0853aa75f4d7c0c253a78ee2080c30c80b5257d4e469c8817ca73b14ec0f991b4a6ef1f1441048af83161c0445781b6a6bf1edc3e4534d8c324d329a8c04501954d3e0f9853aa5eb074c17381d1021600fc04293daa05f46ec0a74cb3807e4b2c0144cafa20e3d9c25d90ea995700fc651d2cb010d325698a857e9907394c81782531fb9317e30691b497ff1c249af4b1b8e161cfa552c3ef08ed273610284ff02664f2496149cb807e053a412caa5163608344e689cb056e0ac46578c5f0c52320c06380bd018604141168c950c362ffc94994050ef2192c444887f10d6209491d8ca31966150c6558575033207f2659c58121f640040ed82770535328e58d8aa5018e3254058820d0a7e07240e0857b08ae328c0fe84b11ab92ffe55282b7195e2c6c64180c7192a186c11681070562317c3148bff1966229c73990fd200621fc13b8253247608aa641caa5056e32bc1588c5f0c522c6c106934f25261de46418c9525ea186c325888910d64d42641cc5f154a2c6c1068569251207440e98c83032a46a49fd534f99662a9458d820d056e32bc1588c5f114e22244358771275e4d429a4c2771d454cce0d1838ca3db163c2cf86a0a07717041174ba584e209b4306937696372e945528b1b040a1dfc15b82b1195e317c3bc921f111221ac9f74c7da33a08bc00791ec963732cc5d28b1b174a4ea45528869110a0ac462f88a726652a969a793cd154a4f441598caf045a4e9c9a48aa518fa4f349a793d1056632bc11693a7273a40ea9aec3ef08f540ee4e589cd18fa083c81d929327a24f3406480c1280a0acc6578779045a4d3c0588aa50416073ca04940b26ba371c0fe540b84fe0a146b98faf0542224aa04c9cb139a31f4107903b25264f449e680c9018250141598caf0ef208b40588aa5041636847eb889305424d74a03c27b20cd50168c88370a8071c1c13953a78ef243ec9d39401850a40029e8cc7d279a02c45528c5f27a24d249e68c5f045a4d3c81d8c7d018249ac383870b04e2320c131906727ff3ebc142907ca7f74fec131826d1d814f369a7903b18fa083c94981d323524f349db53fb9906317c13682631f5e0a0c83353b79e1e43ec1419000a69f2a9463e903b0a7e15a464a80b927a2317c15993bd195d40ee9a780b118fa32cc55293b7195e0acc62f903b27a14ede6598773154a186481d93a784164ee42c0534f996631f41078aa504161dcc9d7858110d21e949d38caf0566317c5ff80dd269e04029d3c773154a082c63e820f275e160499bc869110a4d9264cc5b90d4131f664c8caf0ca24fec6598c99195e1df45528ba5016a4e9c63e4c99a66e47bc11680d127f632cc3bf8aa5174a080c64c93a7268a09148008869050a4eda9fec13303654cde5d28aa5016a4ff499b8f0ea7fb2a945d28bff016a080c29f934f232d4fee5528ba5016a080c9fb8caf0566317c06e93f981fe1e9443493a8a7ef0e9430c90fca7eb46549d553f390ba21929f8c20700ea04029f7d3a70b0132660588aa50a7e1174122847910d232643d293ed81be03fa9f5d38f079d4fa631380df257d4f9e20e8478a7cb213c4318582a7c721ac2c053e18b7a17d29efc629243a4f763fa864aa7b7064c0ca8028a5eb14fc2a192f4a7b3186c32553d782ae06129eac19903a11ea603c86490f52040a1a2c1fd068a0aba3e6c7a50f99211642e8844a7a721fc32553d18416037407f879f0f4a48ec43485810e921dcc14d8cb304c2098c64193cf832e4a1a9e6c53f03a24e760cc939ca797160c9e4d2ff030d4ece2df86a0a4cb18a406e886310d248ec3d2888524ca4ecc07f479183221c0c3c853c78eb21d7c39f535d81ae03cc9ae92bea78b1af43b553c3883e4f06316846e8cd319a43b553bf8c5a0a6a9dec61b277709149dcc869276f221432453b5841e4a129d9c2810c954ec6389838ea75f14fc2a292f5a5ea07429d6c0dd0c524afa63ec2030566317c5ff80dd01fe1e7c3d2923b10d24ea42c08cb30e920a6c443826104c608e46418c7d0e164a1c1c581e903ea4a4c19f876aa757037407f53a98ab61dcc2c053a78a7e151c39f870919554e9629f926aa747062c380837c907720ec43453a184c60df29cfc07702014d269a48c94a73b32ac2a08ca2a7371c249ccc19926bd4e5e997864aa72b082c03b85052727160c97f8184a71302d49c453918f6e1e8a9c7c7db10654e3603b850502064e2e8ca8582a713037413180ff24ca4e1e91d879ea70b1c0c20f8520a707038423853818ab64d129bfc7150a794d1610280b5048a4d1443481df0f4a03fa99fc627267d4df620e8464a6f7004416c5379808a03329bbc1a30a7522be39887c7115d4dd61438ec0a6e70644381837ca6e33b141439082a63706dc98d80fea6df17540309230a62f4c5c2c0536d8baa48c29b5c15903092c6e1008b1aa6d3066429d53678c4e11ba9b2c6190c914d8e0f9810aa6c306342a786ff0a414d7e214853aa68b) (q (ReplayFast.packedGroup 6 0x15e469892ad1a5135062bb85791a8155d61869530aae71f743ca5571861a55be08d956d808a053a9f5c03b27d555ae0508270aad31bc49515503893a1104a81520180aa4802ab3c4f50a0e2c528fdc03d23f5559602491a6a32f082c8cb5495808e5252ab1c04b0461558600f800f0295557e16f814eaabb00fc952814eaab71abc43955598aee143a9c5c0df041636a69c581009af735ec9568da8aaaf54946d75329a652192a43ac89710e933f627f8cfcaaab0c64117555388ba4902aa8c05b0b9a0f9aaa7c65925d6477aaa6c2092a971ddc2bf9549a58e1b5a02cc0590f0d551e0ac820909ee1dccaa2d3010afd45e61b29178aa871d8c3ae857508be1cec2b5478d8f1a20baa72d4e5106555062ba8bd70a8e3442a9fc5750af254f6056860d087954ee33282daaa7300cc08983bd094a04ec44f5537802e032aa9ac5750af210dc21a800f0b1e20d211ac5c1046954ce2bb8575249954c608d814eaa5f04fc975d2eb0d112b8657085470ab62dd29dfc0e1277d54b63b1875d26121ceaa95c57716c154a610292670b0134662bb85750a8a154c68348578aee15d468685411a3104ee93a813a9057215c41555278ef2499c12255258aee15d4a9055238cc64a6aa90c11d0919547e3648510a9c3196c08883cf105220cc41788010f625382926c3c52499352618382129a8335249568d40aa3b1dcc399551b97ae54662a28bd0aa2f1c540d1838e800b16cc4468891100220c400283cea887154c33c88b326c74b1c3694ae1a8862b828fbc77d23ed2b1e0f493629097141c56344838f5e212c09f84f90905545602d823eaa271be42fa54e98baa53a2a88c2791c6d37de6fb82f105e637ca6fbcdf7060e383aa87c5d307ed54362cf8272aa170a0c72a55098ec214d2a83c3050352477aa82c7090a69540e28c8ceeaa031b042d554ff99e6141c5a454fd8b2e48c2a7dc60d087553e614f9230a9ef003c13854ef8a2a53bc3c0876aa9eb15ac0cc8572a9e715ac2b994f1833214f2a77c5150d72143aa76c2f11e9d53ae18291eb035222443d791dea9d30cec12654e78e161ceaa72c7b1027d538e34c873aa88b1b14a225423862a508aa70c87d047b0b14420839d0d1108ee10a823b047a4b22a6fc5b90d4553760bb807e900f1bc434f47d1858a201c3e854db823a052aa6cc58f29af167c34d54d58b721a6a92ec111007204fc92e82c2a9a71e1c3d554d18fba08faa67c011003e033aa66c017019d47ae253865923d5532e26683e108f553262c885990be9479602291e4a98f05e409f54c58cc64a428e0c5b92381530e109938f079953062cf8274a97f1bb42f754bda4960f3aa5dc4c325211f3e41b87cea9731e7403f54b7801a08c2a5ad1d103014ade25d92b6a967015c03f54b18b3e1a72a57c00d0032053a9f5d3eb042552b602b817500fd33de30680ad04e9049667b8125169533de26184f519ed52ae97588b4958f2b1c27b8a66a95303840f340cd802e0332a53c063011952960bd807ea61716ec98554a3882617da2dfc5bf23c15286331869aa93f104c1ebc5bb07ad5276093866f05b9010e20b804307b5526e2dd841323a952662dd9497809220d2973c04d25cd22c6314822b0fff1ffc45854958b8208c2a49c26f04da52462c7800f0461523e02591a0a91b04fc9758686a91707248bd5489814209b2a43c0570671521601b813f23b2084a32ec5d307f1045632e81150905520e08e814e87bb105c1ee54818cb61a1a1eec5bb07b951fe33192a8a8c313e4a30547d87521c04439547b891213a2334c66d0cd151e63808730a8ef3d6c86d83071f914f0607093c0a817082c06f940b0b0551d6063820d03a151ce01782570b6a0bf4900c07f2402084aa38c1a30e2a14e29e8c77327a151be1048077279551b607180e5005151ae3b985450b0151a62a1841f22914fb610593eca8cf082c2c154658d66057419a53a3874a098c9d154638ab606daa30c1590d5a132aa2fc80f1039517615d8673064d516e580861915f951662ad8c44a8af16dc1e75455a62a1cca457c39d115d19164338869112e221436b87510c89514e40a886e9a3b141c27b8d1ca8a3464401482c90695513e72481771ebd5136102818d0a8e4d0e9a1857ea6ef08149bb543d86ba50f2a1cc89503160e74380942699cf50e45b384fb16852dbe5b78ce69d2706b40d78e92a8971ab4a1f889b10d6215496d8582a8934a0c10f853d0152067413985a100512dbe2828b6ea88f1864399544582ce13a29c9c2092725510e2a28ae6a62f1bfc98b544184120612673d44119ce141c59e544189ea13dc5a14b6f8a0613cc5b7543f8d5a1b4aa1ec1572869453e0c981caa2373c1c224911b08a2453a092c50719ed0486092812103f950ee2ab85590a862f62671c50509fe338aa1cc50309fa2ceaa1bc5570ab215445eb54358eee08242839392a867065c0fe535d81e218cc9ae5431832e0e3aa17c199085e14ea9ebc07727ad317e138863718bd50b631f80f308f550ae026814ea853098c1c982bd209d509e40c837ca737158c9cd5425832e4a52a11c6650d4110c621881a3174a0e3a9e9c1f325de0e3a9bbc18b0e06151c1be9377036d17e643993d28bef17dc2c685f8a843037c10193f8a83f465407f53e98ef2082c9f447cd8f9a03faa0ec20b02021e7c3d2878f10d2) (ReplayFast.packedGroup 6 0x5956273965509c159ee0528270acf34a4429e4cfb99f619fc64b4845a70221149c256778a7a07c42745675826a2e228fad1f5288159ce10481572cc959c633c867b162559be3408824ac7702ecb1d5363a6c615eab36c48122ad59ae2b4873e837304cc0dc53698ace4da2a5ad4b50da51cce3bb83a10c3a19ec2ab8732acd31ddc2c15667803e006407a5665a60215f2b31c2c723d154760b3834e992b3254a8e566182ba132aa2ac55b27520e8ca2a4ba3acc659845d15663826204cc6505661826a2f4ab2fc0752879597691b857eac131ddc6294bd589fe2f52a76d4ed200a3ca41798fbeab2748dcac941bb83765822b2dc06308ed3f8e7f19514a79b0eac35993cd28c956ae09895aaacb31dcc2a9857eacaf0834ac8565582c21242b29c157272559461639294ac9f02ec2ac9648ac9b07c41a7564b82ae570a3c5c07d0f2e1e2ab24c20526730e6499c56478a7614d40ce9290ac8b1ab426656438ef2160ab20c157030158fe3bc857aa9c7538c3d9563d901e0cd2b1dc131037158e627b8d08ac6f00ec1e85635a37605a2b19c6af06ba1b5ab18c779272d58be1f58640a6bf4d7c0c0562d824607f2b15c1a3033612428e8c5070eee06148e886d2ac53059c1a656278076084a83dc4a320f558962829466aa2b1734a8a5623a0e641dc2008e32a9c7202c19a511782421242734d1171cfa39a41ff8e62a22f538c88b84032265538e2008405228537de37c85f68377088c6fb8e0905de38fa0dcc1b903ae06ea0c3c7610eb6538a0c1c18703b2060ab10c1dd0369346e5bb84f71a35497625d832d0cb64972b0fc0690499587623080ce9ff7485c1a74fef9fde3aac2228ffaac372bf462984f9188d586657e84ff1881585e678861919e957ce3bb95f299bb186430d8cdca7cb12049f256158ac61ce2b09cfff1fce101470c47f38fe6222ab03d60716ee13fc689561183460e427f2cfe51ff63fbc2209010ac1f01b4918560d8c32186c617560b8a0e2992b04cdf71c4133160ac81571989581e28384fd16c95816357944299cf01ac26a83f899c7338c67356038412141c35781570eee160c43387b7101e225cae1818105e61b4ab00c5072b090c2609a867f061157fe0078017011954de3bb82090a0e160a7fac00d2a6d3f8e3ef88372405385e7fa8fe31c2a0ffc70b4fe3880610147f1536b89f24daa7face1b1fd610047fa483b9076160aafed3010b0557ee09a8180abf306040ee81b0abef1c0c98655f5803e032aaf9c5031ff355242c14fed8d5e1b5a7f2cff91fda111c7f24ff9888611347fc55f1861a072aaf6c0312bd957be20880632a1d57b603e924b10c157ae9638582abd31174917537ba6f60e3243ac8750dad579e44b888285570aac3204ea19d423f942258e9e9d4311442218ea0abcb028406754d3a9a60502af1c11f05b157861c79431033e034aaefcc2b0c3a3152162c65b02220b12aeec295047d576e08882c2abb3005c13855cd815209c29e5c2092795512e27a944aa5d30824974538d840e4e3296ec20325b9572635e95c8ab2b1504aca554f8942553a8f5c30523d5510e3b79442a9d716b4a7553178a8a4c5aa37c50528dd511e3b89446a8c70814a3153ef8ee64fba9ebc20727ad10c638a8430a65b0e6c996520589ea4812ad2c4af2b99246e102891aab2f082cad2552d8a8e565aa83c10728354f9627a93e4a95315a4a964d198066541a42bcd1910ad4f0e1d694a899c7141c671538581c24f0a9c0c19127094b461d293808a97152c9684233843608ca90ec3ad2439575e3bb88a4aba316dcae8547b8d7a51eaa17c565285d4ea610293a897ff158c5ff53998aca4e62966c7132599227e1db889eabab01048d055d381d24a828c7c575231d574601d83cca66b012422d9334ab9f101425883ceab9b16cc20283ceab97148c21d55c98b4e16948c9802907e6139a97ac20d25e94a3e21680ed08ed103e031840f251d50163629404ab8f173c2e8876aab8b199418786a0a9f31754a7c40438b76010aa21c4fd2885570e35783368a73066429c55c18c0a10f2adfc565092156f603381fcab7756ec67284ff168956ee27d850516d156e6adc8f5305d23cb2adcc30105d63f02adbc20d01ca07f2adac36b049153b6a7682ef060e42aaa76d4ed1f0d56ce18681ceab632fc4ad7c4fb17ed56b633482daab2315e407481fc9237151c2bf49199232246c2d550f789ea564251fc4f7147d4396872844d088643da872d0ed088e4392ad5cae5026a2f5271dce1b1c760ba472855a98c1a02b42b485670875569e31b85aaab4b0374a0f8244ab4718643b8864aab43037c3138470ab3f0284139559d841a031c929559b841e0ecaaccc6272a4d562624d84b3096256246da5597831a564aacac4ed25a64fcc2be546b841651aaac9c205036d56463bb943e87bf170c1ef42c38cb60b0a9f2c77704124f94a30558f860e0bcc6b4558d8a8a2d4a08ac4c50229562e27a8c3cab13548c6d75587909e2252ac2c7772899560eac18d6906023612ac1c2ef05d635b2aa1c5bf2a8555562e09554aafb1704abe54ad805a52b2ac0c73b0add553e182954e9af715dc2bc8d7aaaff2be42768af6aafb010411854c78226126ca63557b894e1a1aabcc03d020e022aaa7c1ad0e4e553aabbc31924f14ab627b8c9c827f00dc09f4d298aee)))) (q (q (ReplayFast.packedGroup 6 0x82497f4a3fa30e5b1c6854921aeea28fc49057758a0e13d448c56c78a0e5b1ab94d75b2e515db6bad976d1e2209e480157738a4e0692bb8c0a90702048c0d25321a642097a7d8c5cf0c813b0e45b90370962125c7c74ea5975a08e45cc4e9f9d3e3b0c7d8827d1d4a128c7564ec3850609dc76184a31d95530e2db803b29853be62538ef8aedf3a5c13e8f9c9d3f3a7c13b82831d7d402ebb7900b1e615dbe25184bb1e555d4e01c803b1e515cfe2d9803909764bcc345573dae7e5cf2753cea72ea5061e3288186aedb5d6c83e576b8ef24ca4b1f45d98bb20922b1cd63916ca13b45b6563989fe58e2bb4c34d05b95d9e3bc93290b015d968c3976395ee141c6215761a88a1442155c5d905555d7e2e7975d8b7a17cabadd75b26eb09ec9ba575bae763a8abacc2831d91061e0c38f60aeaf16f4b4c4e2b9c563f44bab8e1e9c575d64bab82511c555d667248253204d5d5e12b82551f4d5d567e88ee504f2418ab60c20502665b02b9dc28105123eaa0c3c36f030d4dc6baa973a9d4f4dc47d982811d4d48a682292291ce55d5614082871c195d4e8418f1904f240320c3c1872d315d461028209159d4b2624d84ad22d93eb625984ab09323e2a74fcfad04fa3a7a7dcc28304ee3aba6eec2771bb93ec67dc8fad09463ec27b0c2112525016e02d92c89eb33d647b084a31eb94aee08984a525755c66194971906415d3e2ec9230ae9b400c2218ff6ae9717641539230a02b405425d84a521b9405686784a7219139ee813827b2029382673d8dfd1c02128c7044e7bae9612ec2528e7aae9739942538e5ca01712948054ff19fd23c9c2538ff0ae931a542fa57478ab2564e1029592a04b338c8fc4e459c8a3f341299024ae8b39c47ff825320855d0eba18e27ae8a389c70c574584aa095c7d15743a0463f241298e42ae8318dc90d96e69c4f0944713573f8a06141457f573d984a13f460e573b9bba09ec6ec55119bde544470f537184f64dc2b9ccf2d02ea3f32239c47301a95cde13b9104ade700e425d927a8cdf19bcb7957358b62084ab99c5af24a138b6716827b1c21416e82d827b1f8d40f602b80552079336e66b8b370a02336ab98c6070c815cbe3bc9266addf0814b77572d8a8e33bab90c7792e415cae40f87fb277d5ca6777906d04f23f7ab93cbbd09fe2b62b92cf1121fa09f483e572382421232b90c61b272d5b7e13193bead171d942eb968b2dbd5c7e3b49116ae3b3e2c2518f74acef59dc2884bd597aa2b92b8dd3b92c7d59deb3b856cae33046c0a552d7a5ae15fab8bc3352df208aab8ac20127f9579eaf38646ae2722143234f5782ee3d5a685cd0b09ee2d9ab88c6950df55c3e2148476ae1b141c27e96c6ae1702fc0629190833f4b3c0cf9294ae1307ac0fb810aae0f0f041df841aac5b1d840cd962d07215c1622a883f10c958be2eb962eabd7155c2c0511d8a7e4a1288dc77709ea57ac87b4f078cf213f42a993d088933c1c88d844908a6113c88e424180b6090290cc76f0a0e4862b81c3630a0e5a9ab80c11902955bfe95c85aaadfb0fac27456fb87e613a2b7cc7fb10215bde1808f86adeb223c3954ff98eee1ab427a8ff8ade7049c24856c5858e5b141c656f1841657caafcc201026257e2066c00d01995b8673896e121a959de3b087652ced5bbe0c59592abe3065caf8838cac5b1da408f962c907720ec20356ed84124742b75d0ab05d24012b74cfd721260bc487f4d1b9a36141c27a8b6cadcf03a423b56e581ca01bab71ce712242100489f56e182ea3e02b6fc5d707e95b5e2c696d6adbb04dc5b356db8cfe59c45b456d99ef63e142218f6e8db35a2436c5503a28e44848a8950322b15b5608d96d4adaf163c32056d5a8da169416c56d3813e02740fe56d18092032ab67c60704e15b362ac8c28ad9702a40fe536389fa4d8ab64c1bd01a55b1e27a8b60ad8b07c41a554b586ba52d2b61c76f0a0e155c2bf56218266157c3b984ff2c414fbe380839b27dd5b0627f85552cc957deafb891aa50319ec3bb9280acbb151c0c691daa8c7156cb2e9462ad7f181c137568f82b21ab428083632d1d52d63b794b4ad7b1404b4756bb8c32186c64b54b584021404099867929695ae60998bf6ad6f011c04856b58ec21d6c39d56b3ad02077496c517f859e45fa96cc13325b11eeeae18813101621ac3dd88951166060425c86d2ad6308e4a3255458ee65512338c5cf0be5121e2438670ad5f545c2b656ad8b32167c32054b582ae1abca5a56ab83164f0a999c2cf26655aa61a5834902c648c2ae6c38b2b9a0e320cfc19f04e15a9e3b981310ab65882b52c18b072a49c2aa2c20909fe04d42a99544ad470824a2156a1832e0b1c1c6569f843a08841a4569d8c0e55aab4dd2c70da95886100857f10ce21943db87bf2c420602940d2810afd5a662e785f0ab4f18ecad356979c3205d47945695859e0e32b49c76f0cf21b4a97fd2ff02fd3e367c684971eed5a4600a802301a55a3e09a867f29695a36022814aad171394270816507ed5a261e283c109c15a1e11083c50cde16aab42c1c101a55a0e182900ead0313fc104813326024b0a3a3c7030322147a36cd19309cd1b5636c87470da959fe3b9967e81eb03d40fe53638eee19fc2a89362acff155c2bd567d84723ce2940c86710ca225c44786d30e9a4a02ac9d5930af9) (ReplayFast.packedGroup 6 0x48ec5b087e310fe15dc12d86472d964dd2199cb0730822cc41318af704721abc1a880f701ba0a5c3fc87fd101e225c43587a728ca0ccc19a8b61057605540ec85772d96610c29f87770b01610e57b82e703a646a4c215845960e1dfc107929330822cc41318369164a2bdc11c97ab16ce1abc1a880b1308e611452f58498ad21d02c23caf704725eac5b386af056e031c5b28b490eea18a430d971703c24f7ac22c0dd052e1fe43fe880f0f4e0cd40ec80feb0870d4452f857703fa0654c2180b1112603ec19380790ce62cec3bb93ed0da62d54275864eb0875d6cc218327037e1d02c21c31b03a615a45a480b91d915b2e13680a52d9561063859425307f0c3c39d51cba79e2cc41c982631f55050e5b48af70d92050c8e5869f162659c411283a102a63f828e5c4eb0f0a566c1a8876f05662c1c15b8a5f01ba2bdc107857706d22c9435782390fee2cc48e587ff832e0ccc19a82bb02aa0e341c494330e264bba0a1c7852b360d445b4876f05662c1c15b8a5f01ba2bdc10786c902860da459286af04721ffc59887f78736098c38082970ff21fdc407881b282f505c19a47ff81ba065c3ff875f28620e3413082bb052e60f6b7c83328fff065c06e8577241a1ffc13092ef052e07f43fc81552c791ffe0cb917f01ba50c4a8b83890dfa595415d87ff06662d5440983eb10d6338ca33414396d22bdc34f8b132ce20dc411283a10d8a3f840a191a9045a4bdac1dc5070a7e1e149d4854716d260e65b187090e7d60de1b496288ed31d843b4875b2b8e489a9c8c35f00ea081c098939125b960d62828582b06718a43bc92672f414e261019388b06314942454f59a02a3d62c15d82b1e2533ee67d882506ca2fca67dc35f06c630b260ccc192cde33eac17c5990b2217c2488c911121e00a2c16c48128c1439687290fcb057449c2289162ac6b58d40fe5829b0120c82c13c2891d35609630d861d1a29608e2cb858f0be160862cd85930be1607e2ce85950be15e1e10f9786b03b5014b079628b0371aec1a542c985920d1ac0cc5bb0ba6102c2fa5167a7b6072a2e1c04f0b860f6a4e5d1bb13953e367c68f93226612948b34f8d9f1a12c424d912caf131ddcbd34217977a156c67a4095842e02543c34215809e5e2202dc21500b5605e2bb857908165fb2bf0c0172fc132563b98c94a15f295c52c82bd14a9121608984a70cb212127a8d0af1eaa128c7a850af89761294857556fa84a065c942956f039d605635c84e090bb2174428534386de0eca31ec63d0ed506861029342833b06840ce581386260e32c08c36d2b35144e2068512b01f068c38a838cb01b01241f691a6b0171bb428a58098b2a169c34d5807837e052ac02d369029906760ce8028b0071e0c37d580189c613840fb876508f55ffe1069252affb11d423b876503ee13a2bfdc1f30a795fe6384853cafef18cc338534f88ea11dc3b0934eafeb174c274537f83464dfabf9c70d0e2216aabf8c63323695fbe074847aafdb174c1fa57eb802600940a557e9853e583abf3c04701955f9614a8fe286230c44a9855018d7a5402a53c041294d5f8e00c814aafc3003c04357df852a0ae2beec09d014646d2bedc5c50be55f66020808cafaf16ec41a56ff877e0f4cb7f44278c02109abeac6272fa71554a944cf7ad7e33dc8da47e984723fb412d87e911395f4634686932b4d5f3e35d876aaf9b089430c8fd0af97081c03a91788a131424b1954fb815a53eabe1c06d2f855f262f385e10b555f1e53d807715d55f16586807515315f0e2ef83f6af8301ec03c8a5489cf1b0427357bf8b2e163c2fa57bd8cd20b5a5c1cb8300ea2b5abddd7bb1472293c33f89d0af7759bc51b867b137959be33c966e837701d40dd57b98cd6199c3b557b78d7a1dac33584e8983333d4648867b19e51e4e3c9837c95672cdc55980751831197e330865f0ed55ed610183a5016a06da2a4c6ff0a921caabd9c145028e03aa993c0e1264d5ec63ae81ef076536666cc81fcaf5f18b411c88868d6f1adc35a85aaaf5b0f84a1657ab8f060dbcacd57a98c4e4c7abd3c6ad09f21b5abd2c6b907d649840fb847aac8b056427c9644af0b03cc31f978508f15e8e997921ea833081ca0c579f8bca5e7abd0c77928cd5e7e2f59232af3b1dec39c579b87d650b2bccc77528ce219c4348897110a1b3c3a8864caf2f0894149408384720cd2040c6b909cd0006041800101015e562d988410cb64baabc9c3fd2dc65e46024978f8b76469abc6c1470192074abc5c5db0ed55e262e191a6af0f08741575785a5060ababc1c6292f011fd632587f505395e063ba864c8fff0eb431687ff0539476601b821323b204e2bbfc3c3077e1182bbec6630915018e031808aaef7182421a5779ab3e5de4139533b8bc617a49194ffb8eea4cea0a1c167280a4774b078ffa827b179c2f092328007050c001813caef302a40e857778ba610442f955298ef254a2ae7c02d2b9d47ae2d691eaa9d700cca7552058a824812155c6070555592e1ae964aa6671c5499953838c5a4e0aad2c0312b4945fe387917ea6d31c249b456298d8a58a2b07c5df2c1d51ee0b0947aa85f1c44a1747d184321f42241c113090522c61d688b0a7bf0eb49ef57498ec21d6c2e7873b0d325d22b97d72f2c855dd686c8edf08a2431a97fc2871f51461e3bb857e9a17)) (q (ReplayFast.packedGroup 6 0x67e158822b0422067c1b69292833f08cc3bf819f0ec20844321871d8e761da4949429787d65b9a0cfcb0702862b7415b8b650c52067c2ba8b630a8e54a20cfcb6704561dfc15b8b6504224a4c1b482970e161dac39d86bf067e1a842c7819e852f08ac58386290eea050c56e821125260da4589839f1662062c326952910fe14fc40c926b0dfa0df2146c28d0fe6191a115c22b04670adc5b2422b84662da43bf8b2504220a5c9a18b1315ee0d4c11287ed0e3a1d443f5823904564bb412d47ed8efe08449a18b1305760af4598870b252a4b3c94981f501520ac4b67876b0dbe1cea38ec23316d20a5c57b8b250efe08449a18b1306a61c743f5c2b1160d1c763148239307a08aa14bcb6704662da43ba8b250d5e1dfc1588b0715ee18a411c835b04561fe445888970dfa1b44147c6730e750a2e0a1855b15b908ce15b8b650c321dc45928af705622c1c11c862927ba08aa0a1c71d16ca0acc14b8b4902862d9cbd58b1315ee08941458b6907422c1c3c1820f0666566c59282390fd608cc11691ad1f4108ce119975b1f42092412385972bb108ce0d391a924f24674117828f0466074c8a78f332052003c2c785910b82065c75890332b7e0b54a9c827105020bcc82947eb95ee2c1c5928239162608947eb823320611c760a18b672f562c4c1458b6915ee1c745a482970c2e0ac452f83a1044a02e47ef822d1ddd1c760a18b672f562c4c1458b69041e1fac5aa87f70e3a297c30c93e9041602c43f6471d8fd62d540a18b670e3a0db45928af705162da43b887fe8fef1fac5aa814316ce1c741b68b2515ee0a2c5b487710a7e1fdc52f87ff85622c1c30c80e127bd1fae0a18b6715ee5eac589828b16d21fac29f87f714be567492387fb874218641128fde8fef050c5b3828b16d25eac58987f587424d323f5c14316ce5eac1458b69041e1fac52f861915ee2c4c10587ed045a0e841128fd68fdb4a140e88b3103320e5c98b8b628fd715e4063959d01d2272c0e9471d82862d9c2a6c7832b35050e1458b69041e1534598839b02860ac452f82b316ca186438e959b0eae4d342ab85450a7e2d245b18199273207445aa80b127d1050e2a68b31160e0a2c5b487eb02862c941b4959b0f0a4cb45b241438a9a2cc4583826305162da4380876f0d5e050cacd878516ca22c411c8af68a9b1fac1458b690ede083c0cb871d2b361d5c3c294312d422d941308b250d5e1fb458382970a9a2d2452f947515ee159411c8b630dfe22c23f6c28b16d21fac38e959b0f0a2d9430c87572d422c948c082bb2862083cbd882a115ee50cc1ad81550c92570c3aac81511151c763f58369164a1c7415981428e3b1fac5b2828b16d218641b48b250d5e0d443b781430562297c32488831112221444b886b0da23fb435783ab0ede1b24b638ce3048a5e6c38e8b550c4e1d523f5c28b16d22c4c1d096710d921a7c3f58af706c243123f5c28b16d22c4c1d096710d921a7c57b8225041e3f848ce822d045e0a3c0078ef10b1e065c13987e5a21a0a04837414386a20a2c5b4876f160e1f945b282b702862bdc52f8b612d8e08e4a32881310d6519a3f2c35105162da43b78b070c3218a457b82390fda1fd22a6c6290c320374105932d257e49942c08b3101624472199c78330210a5e1458b690c3a2bdc583820f052e0ecc3b687830f0a155c5b38b650c525d9cb8d81db09d65b1c9ef981d16490a5e1458b690c3a2bdc583820f06a20ccc58983692f562c945b382390d5e1dbc3f58b310fda1fdc408854d0fca1fec14b827704b51fdea32952b0ffd15364068811111e1fec14e82970e9e098439895170a9a2d8a3f6c6af0472078406e833514be204415b888516ca18a432347eb87361c0413187f703be07841be945f06690cce1458b690c3a2bdc58383a1044a0ccc598870104c61fb41468b650fe21fac15b87a71032297c1be80dd0172075c07f433395ee08941458b6907420b7c30e820f032e3f7c147d1a9045a072a145c20f25260ccc589828b14be0ac415b8b0715ee2d9488b8629051e2d2430d87ed166255bc29f87792ece192c0ed935910fd1fb6314822507260a343f587ed24762064440829b03be0df43a28646851f2bdc1128b070ad2031ca3a92892306074c0fa96cb2352472a145c3331626083c949877f051e0acc5838af7044a0a2c5a485692ade1d0439f870704de40ec8e5428b81ba02e4b9d9117044a1fc43fe828b05360a5c9df83930c4208e45aa8b31164a15e4a12833f23ed5cee06e87a726eb082c07f428f96ca083c3bf833316264a4c57b8225051e2d242b4956f16620e4c9ba873f0e0e5de4b9d9845045a3f5ac22d8451d395cee058973b308b46a40e9537586662c4c107828f169215a4ab78b3107262bdc112929326ea02c40e991a91fad0a3e57b83331626089410780b90c364dd459893cf2ade098429f828f0fe2610e10598418ef24f8a9bac22507260a4c3f688810c91445e1308263279e2cc27fcc0f32f72445a199c20f25260d443bf83692f562c945b383ab0d5e0ccc15882b314be2d9410596f11ff22cec5b093752f362d529bac7750c4e5664326853f110621fc44b88730da21bf439ec6730e790ccec228b070efe083c94998411662098c1b48b2515ee08e4bd58b670d5e0d441998a5f056e2d943ba86292e2e08ac0aa815d0ff2) (q (ReplayFast.packedGroup 6 0x45224a0c023002a032c4a0584b9492446c51e5847926e51144a55421816a50826eecde31bba3762a82c3c3078a5412c22c6272c6125061df83c308ce11244a0896f004e00740118015254e244403a814b1bd94e9e06f8627274d37f62ad8553129124f64a48dfd127960fe0118015019d60f628696898d725a22c1dc8690f4a4fb2c1cc28927d93fee2818ffaaf4715949e4577b8c2e192abbcc63f07820f0c079847caec707c40f581ceae7707b4157508587820f0c319847c9cef459489884a322e138063a1910920d609ec7ee47439c021d0c8084e5d877e0f148b29131094a3e42700c277050a42126fec8f507fa00741df8015118a022403b8e011bfa39842528e049bfb128424e8dfc9c030efc1e28e011cee12dc72e53c983324f22b89c9bd12915c0e3198474acd74fb49c393be937b26f40f9819914620efc1e083c308ee288ca3484611429598e1e083c301ba037cb3155c38efe083cb3549bdab8626f448b96c704125b6cbd5952b12ee28dc09583650eee57f2b63c50709ee5b1c51b86b9145d5b6e1e083c502ae0564b3456c789d613dcb448a2ea37303cc8dc569585666082b38c38f07121d5cb35d5b32b3559a64ee9445145d598e51191b91339591e1818fc0ab870b7c0138015029e54aa0b1c36d0d760d2c1a481f902c65d2c3b555bf832605140e755398cd6122aa95c20f039d514e30b97669fdf082490c94532c953a867508feeaa3b1dac2968b30a9fb140c2838b0ca963062c2ac83990176068241dc77910755296890915d09763e02290c4450a4120ee281883a97a3150c2ac855117a152362ab8551188951e6283815706ba510207ad6d301e951961d19702992b1a0427f8c94a8bf0bf417a9106a88f13f45fb4c958aa63252a13c4fd2ec54fae5d18ae3026e2c629f3d0f115f94f7e291856ea7bb163ca584127824e4772803cfeb200e129479653c582c212229cec66309214e6634686930b5543c6629836317f932be65790f11ec612bc7b650f1896212cc87853899722141c567535995e6141c61652f989fa13b462452f38d721b141b850cf8efe539a864d0c90932433a976cf7909563dd295fd2bf1f2612bc7cd52bf896212ec8b9528984e209b48fac60b071947be979868889131ae427243f187820fc40b084e5091216aa8a3d147088a3c32241c49b0905472e2db93eaa23b13d41b2815923ea591288bc2050a8e160241cc56908d1101eb2188671072101a876c7790a0a5e8a862c20b2cd140a697c80029e971b14a8e4cf787d65fba5b3c17b29652d8e02a825529492d862f386b696ab02b4306827096635ee42484b258a525dea4e5c663122b148c24848ab85e20c0c1838f4a915322a41778301213522a67b682e91ea9222e88584bb21d9220e0c5839d036d217e3bf966a908f09b40768cf6902b163c2cf86a29023167c248480d8aee4f123ffd4270f7911be33482dc833f107c38181912702067c42f81db108e11ba3fbc659022652323f9c2a524611fb626f83fa8fd703a432783eb2e12106c22d96e682070a7ca7e83e881fb03f40ed810285270eac0ab87ca851b07c41c6419f8b024fcc290414385262d9448a8917051a2d9c0a18add033e297c2f68b3b016a080c57b807902061e9443493a916d204f404787691626054c1cf82251c251da63c186950e751ce63a6837a8527067c8f7819f14be050c56e829325a22da2149c19f14be050c56e80b504060a4c5a4861b0ab2497c9f4886516aa20fc38ed3e708a90a4e1468b670f06050c56e8915122e0a4c29f854716c615d438487390d261a3493f876b0d721adc21796468527067c52f814315ba0a345b38783268a0e7c1cc8b1316621a54a73428d833e297c0a18add016a0a345b292d116d21dfc1498af70e3a4d14acc919707322d5403c8b3116761c2c39d979b0ce65b1cbcc471d851a2d940cf8a5f02862b749688b690efe14fc2a3983885270a4c5a4819f14be0a345b2814315ba02d458393892b2e2cc429f854708622d8a149c19f14be0a345b2814315ba186c2ac93ba851b067c52f814315ba02d4101828d10d21e949d582b3160d0a363bb858330761602145c4290ac618cc9ce425984aa1b5a119c70f2d290796385926a833f0ac40f28b67033e09840a18add160e098c59882b72a2e2d945b187750c5208cc12c8b6905160e94115c6190456504a12cc19f04c208443bf870b259e60fc9494233856e067c583826316620794130821104664a1c96781f525261c2c3bf8371067e1c743b5423382862b74589839f056e2d940f28b6716d21a7cb6d861922190796108878326860ac457b8b1303ca2da4112814315ba0e7c0cf826104222c1c1318b31250e4b3c949819b06da0b6459285990b2208e4124822f1f4107961198af7162608940a18add074608440f2835106da2c9414687eb04720962146c6190ee22c4c0a18add07460a2c0cf826128f2504c598951716c5096630c88a9114622ac3f1923b0fde0964993829300e22d54058925283cb0ac45838629028618643b88add16260e8c145814d03ca08aeb8988aa83cb186457b8b13044a511c0a98f2f05fe5f320cfc2b1160e0adc5b28629033e2da43b8828b045608440a18add074a18640f28b310ed20ecc3c18b6715ee0814323828d111208944358b13230e598cb63476986d22c4c57b82250519) (ReplayFast.packedGroup 6 0x54351942502a16186b8389b5044a25b2c2cc593002a467ac2ac6290c4e2654bbc8a12b09b18a43138a2b2ef226a2c21c75f0eae1beab88c77b2e2109062e68240aff30efc1e29037226a5a567ca84a522d15a3e3af873aac3b1004781541f93da5114520527187560eb44c752238046168413893ce908b150c4224ec38ac65412750c3c107865b9a74fd2230e8a445a6fcc3c3078a5fe24f4c4eb1d8526e606e80b101fd26161058941a83e16022a5c55b040a1dcc276854b27e615fa468d691245922be1e083c32e051fee1cf927083770ac40dd476d877e0f0c063856908cd06eebbc85a5004e164c00a894111a222bc3b6832b130a0b6415987fb037627248cf89e9111227244dc86270046168400a95a31bf227424f4c53f308506ee0dd85a50656009c16c8593002a467c01185a113d237e6a12856904e6033cbb649e991a2260429f87f5131106ee112832b0b4a009c16c88d10a7e27a4c1f8569037527a62c98015233e234429f9779077e0f0c4f48ea11426566450d49e9877e0f0c23141bb8b4a164c3518015233e009c9539855029e06ea3fdc2b311a214fc4a8824510d21e943fd88f4930b0acc4c288d12ef227a4c26894312b225443b897a9125527a6c2688f4930b0accc2688f511a2081c3bf853f2ef261344a189512c3a24ac9a1807512aa1dd474f47fbaef2250c06f8207020201d4495476d915e2504468853f00460efc00a83c30ff637e43b6877f2d2a5de41b482b32c3a0eca3b6c3c1078a27a4a228369056626144a88981147a5eacacd807502b229243b684f906ca4e4a4c2d7792d1e26144a18a2512e65eacbe58a2a930b5a3c10386272f5224ac4c489792f56261427c984b8c3258c2bd4c20700ea3a7ab47c76d0ee2566c4ac561d840e083c4a1892b12a2037c03a931293d3081cbbc893713b627b4bd589e90ede259403a8e9f0566279a74fc0df2f5137e64a088af0ff6587448288af1282234429f97791bf2250c4ac82b312a2189cad19843111137e61b4894100461684bd5959b0eb21d5c97296c504e637e42d28593077e0f14b94869b1d3e050a6fcc5a50b26072434d83288ff737e4b4787fb30b2612ac2fc343049961662d28593002a467c482836d124e240447c89230d3a0e84c2c585d8cf63f82c2cc67b044a3f82c25c8d10a7e5de4159959b0f0661641e083c5149a2724524898113ce082c33d8361288a612ac2cd8590c324d341d089b90c4e616e1059766b0b356645165855924e24043fa891e8ff7164c00a89330566467c49589510ff62562b47cdf92c3b23d4013801d00460efc00a83c30ad2033c9168910abe323d419989049bf3234401183bf002a0f0caf8961d254e5a3c6fc836d2d2b24dc2b480cf245a27626fcc593002a467c013984f12660524495807506be37e470883011c815a3e468853f12aa4acc159856930a2466450f561d8d925a52af8c8d10b4a164caf8961d0d921a74c2a83630d92164c00a919f254e5a3c4b2837100ea0894708568f8ede081c1e083c5288a616403a89792d1e25dac2cc67b0742395ac2ac363040e5de41e083c5145a27b406f9445148226240ac84f900ea061499e87b8ac3b57c42c98015233e2344953961d13da2624527822500ea0d7c1b68e10ac3b57c446892a72c3a01d4959985512555876b0e892b130a61561998964ac3b164c00a919f044a0e8470955f191a20f041e2893313a226c4a2289c112c245e41998824a2f301d4103876f22f122be4a095f1115d4e9e0ac84f7272522be15988ae940b24749bf8908915f234405a81a70046005406582030a7e5de41e183c5115e28a452680df01fe1e843df97b511060634502937f148522be46880b5040614fcbbc961d115e28b450680df03160e6498d48af816a080c3b88619115e4e9c4fb561d878a0f0c9bf81a7077e0f0c2318570abe32504468853f056657c4101977907860f1405a961d14524fb43d087a50f7e21a4b248581140a61449bf836f148627241cf952cac3b02d4bbc961d30aa25cab0ec0b52ef2587403a891330ab4fb48ca8244ac3b02d48cb55f1834e0acc011801501961dfc468853f2ef20ecc0f492a7016a57c41cf83992c3a09148cb88690f4a4fb4489807512e5587648f89811392281403a96511bc20d644f355f1816a4d146f1891f00ea2602472ca17052651144ec48d191a20acc47548d591aa511447248d18a7e2344462977911c2189ca9448d983d20eca468d77911c214fc2d28027004600541e183c5041e587446a83ab11a223b43bb86af056623ac313985710c621cc37e985529e2236447381970dfe0e3447882d90ad2613c06795f0b0af54dc460585587860f1437e870329e2239a468c2b30a7e587446497ab11a2164c00a919f0b4a009c16c977911c20f0c47586270ef261542b4942526d2237c46c819f11cd615647887fb11d55876b0e833311d958761e083c5288a2394107977911c213d4b0e88d106d24a4c15988f111d6189c30c976aac3b0f041e2944511ca1ab427a877711920d84aa4857a92832504159977911c223ac46087790c4e0824326888910d6497cb0e88e2a4cf499c2bd58538b26166c2f9561d8aaa150446293c911cd2506b0e8940b0a31ddc3bc8a48b09f083c949561d85665874c26d7ab304158760138015029e008c1df8015078658740e951498886))))) (q (q (q (ReplayFast.packedGroup 6 0x5a2433b8a3111be289cbbc8ea1143d237e46f923b0c4e06ec4d180e12695237eb44886325865e844a6876d11cd1e4624096608cef61443c888df1d422384313867691c361442ae83c1078a23844aa899f8d5a1abcb34495587525a24afb89490ad226f2470d8510a825a2493348df8e060ea42ae88e3240a235435788df10e6218cc2b48df8c4e18a4470977911991e460c8870307521574b44820b2f42218c3c886ad2b2a237a3c8d6892f42218c2ae83c1078a1e44517944513ba1abc46fc8730c4e18a4c338a228f235a24bd088630a821e4446f86af10e6189c3148a252ef2267a46fc8ed2a4d1e46b4497a110de218c10583c1078a1e4447688730d4e13a40aa87cb01ba037c46f48ed8c4e18a446fc9db2ef261b23c8d6892f42218c35788730c4e18a40dd83c107860f14bfe8998833f61441d4855d07820f14504819f142a286cc2a8a1911be48142a08703048a255450b419f8aba0f041e183c5033e23b43c88a3514864814bfe8a3c8f23067c4769779146e1c0cbbc985107521574b4483c10786150c2bd886b0f225b1c43b47918d5a1abcc36879111a928deb448a1f934660cc473419fb0a25a241df81bb143e189c0cf8a311346239c2a8820b2816565cbb380b12441287e52188451349282675088ed141206ec50f8a2b8c4e18b44d24a1fb0a25a240cf8a3114861544b1f8869110a4f62504d85107521574b4483c1078a285450d9855143248142a08703142e58fc4aad44510c6556c4ec419f8a86067a476d85107521574b448a231452289c90285410e06276c2bd86af10d621dc33bc629037626622aec55d11da28222aed1750cee0f0c1e2937f12aa15ac2ae4955878a0f0c9bf8a452d1219dc50f9175149228dc2a8963f10c6210cc268955135228ac20f936703b65c824d4d779244523b6b448677143e45d45248a370aa258fc431885b12aa23b41e189a9149e4da45229381256526a6b448677143e45d45248a370aa258fc4348885309a6144bbd495591da19dc50f83c10786518c2b68a4512aa574ca348a2a92ab2554a318a45031a26a451b8677143e1544c2891372399518e4aa8677143e5a241e183c526fe28248ba9851296145d615b88ec9353255433b80bb143d23b64768677143e28dc2a89689041615f443487a501724eac4d4977927da28aa7bfc3c3078a14f4a7a85348cef28dc1df83c30cee29248ba8a450a8206ec4d4946311da3dfcacb5463837626a4a318869110a218c91d9175148a19dc524984d30a25a247508a2b0c964efc30c827f0502293ca26876d12a9518e51b9175148a150433b98512d1215ea959cea1145545d68ba97a312a945d67618a4f078a0f0c9bf8a090cee6144b4483bf22e919deb4483bf07860f1433b937f1d86282452787732efe15944aa9175840a0e740c58f7f28c5447e10781972ce119debbf8a450cee15a44aa8205146e1504b44857d031a081451b854110ca1efc89b83bf078606cc7bfc0b108c519de52285a50b261a6c527856f056e19da491c3bf078a447c25d91568cef0f1437f8a370a825a24476946b10ce218c3db885b22ea147c0ee89232ff2455c51b86770d0214541df83c507fa3dfcb79911e924723b410596890256248c959817ea2eb0efc1e1917530fb07242315175946e0efc8ba84a7094a449a8baca37077e45ae7c384a31edd44de09989228abb16942c9869b143e292451b83bf078a293c2ae861722d644dc2519174ade30d6cb78587b841257f2c3cc7771235250e06f80dd12865de449758778c52189c47e9779122558ee1cf963ab0df0f041e286ad30dd61d62d285930b42166c1e083c50d5a1abc48c94451209561605a9584b0e70d7c1b28824ad870824b6158718f0a566a502c3c3078a2812468c43f077e0f0c46849db87820f144ed9445144923561e083c511a9507e1e083c502b2055ca0f50f78eee5a241e083c50da643dcc37c6af283d61b61e083c5131e51144cf586b87820f1435686af308d61961c4838b03d261063ab83b2adeb5bd443256b186a65ac286ed8411111432686484af092e4372b63c62108e920ae41583caad135b1cc32986b09d65a2427f84fd124561ae48b850709d65a2451b5865945e16942c985a10b366192c34c5ed0571619ebbc899cad8f13b4b638916b0cb13fc48c5863893612c487458618c5228a2c2cc35107653df635d86fa9cbb07d43b54a0f877e0f145078e5d094212dc8944a0f877e0f0c1e28f731efa3e247c88519093a283ac1dc0230b4209c497285a91d4e041c95356278b6e589ab83c61922b5451e35d8348a19706ec4ce5039832e0e2204cd83b2f41016604c8058941f28c4a8293c91bfa28e24f8c30306023e524dac7732cb916a61df83c12dc616a2146c2c706920d1c3af828c8b5327c4b838593077e0f0c4da89d70b5240e49098463228e283a81cc5932e0e166c2f98e7112da008c2d0890d00ea237415a899304e208e480c8fa504f6412a4dace71136a4b941b4970721aa25b47e0c2571ffd27c64da9707077e397c4b68fc12196095c4f84fc18b26166c7e0836b0be93f064b683bf0b5240e412989f1a5ca3faa4dad70730b226d42d2802730c261944eb82d91f820af44f88fdb1f820bb4adc9863201d6196b839861136a6194b83890d06be25b2c32d8591f9a164c2cd836d0be9618e2d280270b26) (ReplayFast.packedGroup 6 0x164c34d855d1246115a0adc3c5078628349bf8a472d120ed41e09445058e2904240913d099642941f1815b0fa122beb4492e5050a403a452c1a10b4a164c34d819f2d120efc1e183c5114a22bc893915722ba1274252916122d623344fb937f30fa15ba466c3c107860f14bfe8510915f06842ae96890cf228b4bbc8ea1115e26b44789833149922960d085a50b261a6c05b819f0aba0f0c1e289f514424dfc33c85530ad645820d0c19f0aba0f0c1e281a113f628e49bf876f14621bfc3e288a511ce288a452d6890aba28e41e283c3033e27ec9bf8a310a8a06dc3b788630dfe06843e2895510e51f161d690ca88af0f041e2944513da5a2449388e50412507c1ae9300863b1abc4b741b78eee15ea05bc1b7016e16942c983bf07860f1488c914503ae12948a68f7b0d420c747fb90f5050a452a0ebc3bf07860f1488c84a3228906de05b8551016e067c2ae968907860f143e2937f0eee15ec43287bf03ae463c6fc893b031208140db844527fa24220dbc3c507864dfc0cf918f127608146fc81890e1215743bb96890af6219441f87bf078a0f0c9bf893b087e00741df801528925a4405d8ebf08ae09fc0db41d78aba067c1e283c30f8a4dfc3bb9689016e10fc2d28593077e1a6c7bf8a0d0dfa19e40eb91268f8b60840cf88af0f8a244c20f8a048f8b1574c1088af016e1f14452841f27ca276a452c55d119a60823e2c55d2d121ddc2bd88670f27225cb19437987820f144ff944513a902de2ae80b7146a1dd41bc8a39033e27ec46890cb034e5c4cb44853f0af6218c42183c507864dfc51893851352288a05bc3791472067c4fd83c507864dfc518843f056e238cc1f85f9129202dc4578a23083e3c122fcc1bb24450de61e283c3033e27ec9bf8a31034210fc2ae8023077e00543b7861d06f20adc067922c86f328d437f81bb133a0eb431485f8851f08e445241d78aae110cb7a967e833f067c147855d06f2252433c8dfd0ede1c043e2839b1e0e1cbc0eb87928f8b0a3c0dd8263125d067e4a1828f2e264f242ae83790b4a164c0cf869b06e6009c01185a10cf2154c3e281bb05ba09d485b908706ea442a4b7c35d2d45250e29f855d06f21dbc38083a92d1225bc2ae894306f1265651598611331250e29f8701073619e43b796890e5e250c45647c58aba0de43b7870107525a243e2896f8342239c511894310ee255631690ca928721ac2bd48e7ad125de475088af133a238c51a97a10c524c323e2c3790aba19e41e083c5288a0cac3b787010f8a28ec0c8839b0e5e228c0dd8819274261b23e2c3790aba0e6c90286ad0cf21dbc3808f070e5e082c45188e7037651f475089a30c5a289a1bcc19f051e25641bc855d30de28e41d483c107861ddc4a18a470a82239443188730c421f1423a8a2c928715743bb819f051e25641bc986f07525a249e489430a7e28b42bd886310e61f1631687c49287067c147895907860f14a788761078211d2472c8b30412249a1bcc3c3078a1bf438194f1148d0a3e2d28593033e1a6c1b9855d2d12009c00e80230b420efc2cd83c503160a3c51c85550eee08142bf886310ca1efc47281bb04ea26b44a182dd13da093c1bc81b502563ce411c898886f30efc1e2837906ee414482b84a320a5250e147819f037626b42ae82052d121ddc51c85550afe218c47286fd07860f143818a470a7a07cc0f488650f7e5a944e8923b06d2250c1bc83b31f764efc5164943851e067c2ae8a3903164b6449348e58eee61bc1d488730f8a18b43148a2d115e29323e2c1bb13590a3e0d38dfd051e245c14790cb2db608040c593a310421f149e197b511c3288c75088e2851f0e742ae81a70b4a164c0cf869b004e0efc00a83c50cf2052c880419f833e3b0ca82853f051e238415b8ea1078a463cb4883bf07860ac49168a13132a286c316952891c3067ca82853f1bf20f148c783a90aba252449587772d1215ec433886f112e1ddcc3581892d1223d410488df06ca078436995fd0ce6129c491428f833e541429f8df903120f148c783a90aba5a2414788c50eee082c2bf886f128623d446fc3c1078a4ba414998468cef0f041e292e911c90a3e2ae8777078a067c8c786772a0a37e40f487091d8615d42ae968907820f0c3bf83b306a24a9c2d496770ed61a9c9618867112e0a3c3694677833e541429f8df903e606241d4855d2d12238cb31877723b65b6c48b41a18aba0f041e2899e833f15740cf86770eee5a241df83c3119a28644578a2711be239c231876d08c202c44a6853f03160e640d048dfad12519c431923b03765b7c4d148cdad120adc47389550376268a33bc19f056e15740cf86770eee237c0dd88e1240a008c00a80cf25ca4b8c01183730b4209d41e083c5119a265450b896f04c6511450489d8919b4b8c01183730b4209d450f986d119a2574b2f88fc943f5a24131895511922354504c239202e26f67dc976e92ab082c86280b927e9238601183730b4209d400a8a15133a098c15b88e3019e25dc97292e3233202e474c82531d5d237e2a08543142919de0cf83c3077e11842b484630046005415b80ca833f15741e083c3078a61440cf8677146a290c9028a3d11be06ec4d2862d2ffa28a246fc3c1078a481451e944513ce1abc381854107525a24afb887312a2218c459820b0eda23aa33bc19f30a2)) (q (ReplayFast.packedGroup 6 0xefc50d85512cca04d409989c92f5625421dfc379123e5a242d4805b04120a340ad8cc5146a022401383bf002a0f1437686f9202a3d640c0814b0f6e1db44339659149917e61bc891f00ea23aa2d0d3410af9152e02d85ed130115260ad854b0bf2614c2d0854901120efc20090c68b4300742cd824d056a022401185a112da275c4c9823925ca09c473d8f9e8bf35a2403885a90b4b1be402d454b8b4a23e42a5890c8b4b169446e807512d9169603d8077119115760449689030a060409a897700ea238a0adc05b06da056a2a5c0791181152604483c121a114760448e4282b7016c3c181bb02b5146e7168e4888db5a240dd983a88471acc3c840898112108c1fe9852811306ec9718015056e007421183fd0116022447c92e51c4d108e2118089121a016c2f680892d12230448f8457af421de44349269110a23f4bbc932b1225108e1a8805b049f1e0c05bc2110765022605b835100b61694013859b01120b6c12786bb03765aa2044c0b7004e169421182dd2d1202242d4805b06a200543c192e52b36052c376832488475a2404485a900b61bcc0dd805b06a2056a1dac1eb07650de62f6805a8113022408392e5016e008c2d082732ed90a36c1e805a8113022402d81bb30d1093e127896106aa2592127c35f06b226c2044c023016e16840dd8275003a005404483bf0782093c4b4896d12ba098cb11424f83764b94971801d002a022471341d7a6e254420d0c237053902de1a8805b03761e0c1d982110342075c05b88c901ba25720ebc05b0f06056e1d981eb25c6067a05bc1a106a206ec05b805b0f06566c0ad894924e227740ab83c507864dfc4c49689136a25f20d0c3510376016c3c1959b02b60ecc0f5835925c627740cfc6bb0699063e3b9857e82b70d4405b805b078a0f0c9bf9689004e0efc00a814b031e075c2b78a0f02b604cc7c58f7509461bb495e415bad12009c00a814b016e0f141e1937f0ade283c02d8783076608440ff81bb12b224bc4a6815b118a5964286886710c6252c429923b0902056426587510d66221c49b82370519063e1a880b7078a0f0c9bf83c1031e51140cf813506be009c00a814b0b4a164c3518989077e0f14340916b1f1d067e4e88933138a152c4e0418f8b4a0d4405b85930d46009c00a814b037600741df859b078a0b641278f39031e0d5419689331ea204cc7a6418f8b4a009c16c8351016e164c3518015029627b449b89b10d0204cc7aa82e3233e3cc205bc05b0f0606ec01185a10e160ecc0f48271071d016e0d083c50786067c9bf83b5031e08242ae87772d12016c4a4986b03ae5524459405b876a016c05b8379142a15a4b894379833e016ca1282bb031e1574b44837908465a242d280270b2600541e083c50d42053c16c97612ff1108e0cf819700b6509438580b72d4227642b495c286f308243bb86af02ae1eea0cfc3b5031e08242ae877700b602dc0cf968907820f144fd89f51276108c76185691402150445988670f6e225c22b81810256283c28884c32ec60de427486af0eb21d7c39e86d288af016c212c351309d0ed62ae8777031e016c05b819f2d120ed44fd89f525863b0c4338a0110a6108cb40835d305a0de2211c18f033e055c0ac8378876b0f141e1937f0aba1ddc0c79689037606841da87c514625b6c4ce965d01ba038447043b58aba1ddc0c7968907820f149618867112e5a044e6815500e216a428884e90d4e1b5a0d0c1bb031e067c2ae835106ba0d941b1896525c60ed20c7c9170aba1ddcb4481a1031e016c3b688f52586219c44b98750dae0f8e1a88f608343067c484805b0bf2016c0c78ec30342075c51885471291075e2a085551299068602d818f1d8615740d081d72d121ddc45992c3041623120ebc55d2d1228c4c3c89488343245c0eb81a1033e120450241d787c6219c44b855d0eee016cb4485a5004e164c01185a10b3600541e083c503ad0f8e0cf89088343067c4848867112e016c2ae96890b4a009c2c980230b42166c00a83c1078a06843bb81d7923261d40a5944503ae1b4c0dd877f30b207a4138928683af245c3398905003a0efc2cd83c50376093447c967d11f9068626185112d120f148a8418f816e009c00e8023002a24420adc027002a052c49e405b80b65a242ae81a103ae154c0db8865111e219c44b815b0eee16942c9869b031e1b3a1dac969051a25820c7c3c1078a51143a6872f0e561444457405bad1215740d081d70aa606dc4338897033e016c4ea86af2d260d6c4b4405bad1215740d081d70aa606dc433889710d61ddc45283c3078a4dfc02d83ab0d5e5a4c1ad81bb031e21dc37f897c831f18b44ae405b878a0f0c9bf89e3037616942c9869b02b615743bb81d703425a242a981b710ca223c2a486ff10c6210c433884d10d621bc452801d076a166c1e083c524e2093c4c7862d01c24f049c18877084a108c35386ad0d521aac4ef84e9120a055410487cb0a3a063c25e84bf209216bc01c805a83af056c2ae968903420f141e1819f141a4dfc5238541036e219c44b90f70b4a164c34d83c103ae27b4a22966d1481075e1ad898882b715743bb88a50342067cb4483bf07820f0c1e286790cfe19f433a97bb141a61bc9bf8a470a8206dc433886b10a6075c211815b13da0eac3c88a4107c6128c28d911108da21da1f1c1a10b4a) (q (ReplayFast.packedGroup 6 0x8a42ce82bf04760b04c0f922706de0d2446789b711fe1de4bd443498442086c1128fd71f7e0bb480242c18036086c10e801305810d1e06f8627066f1de4105931e847706d415f823a8583021cba1423b91d216542ce823b14060b044a783370726271cbd585f0866f006c10d821d00263f5c8158253010e393a160c0210026069c05a839901963ba215fc2b10369099e10d821f03ad099603c807b117d08ee110821f07120e2c0f987612f0d08a6079863f2f0d089e42e92d2830701d40c141b592b623ec1a3898d036a19344c888bd06b20d2411381b506de0cdc4c5422791f606d400d821b0026089cc0f82b70a02232a113c1b50036087410f8013044e405c1298e2f0cee021a113c227045222f43268991036a0d1c4c6826704ca09ec33a867d05820afc11d467d8442426233ac8fb036a006c10e80130cee232c04380751c490d26110821b043a087c7e2908b20b219f48104347868e0da44c5895b044a0d1c1b681b50cee19d21a3c221043a0d241a386ab8eb20ed2354c7710c321cb233ec26704ca0b0415f8229044e08ea0dac64d132206d41c9898a836b19f41b786770cfa0da44c688fb02ae0dbc4d386af12b60d440da88cb040e01d48e8467d8c9a2644110821b0cfa262c190831f0d5226ac1ce892d2f566022354d84f2fd519f63268991072a0e5c496984f135506d6110821b0ce606d41708321131506d61a881b50ce619344c88221043619f44c5832706de0da409589a7131a19dc47d815712b6006c10d821f0026232c043807502fa1ecc405964b06ea1a1e70682851c6d05f6103807502f919f60da864d0726264219bc95b044a19344c8822104360db434341b5866e262c0da892d0c9a2644110821b12b619f433b8333044a1a1e4c682bd1f7919f619b898b0442006c10e801312b619d4178901f04a6021c71c467592b6232c00d821b002623ec280c08700ea384a19bc1b5125a19cc32689910752088400d821b0b2a167400997ab134e0c84193835106d204ac47d895b131a266c0ab85010cf226ac3bf8f3b1342064433b88cb010e081c03a935f1ca217c42fa865101ae037c206847b132d06d63398221043606d447d833713160c84193835106d204ac4c681570cea19de15b981e8ceb256c47d8201119601d40be87b50f721efc3d2904c866f23ec0d380250436004c16f813102923c9411088aa836b19cc33b898b036a04c447d41b5933619cc33b864d1322062c47d8337040215540da43378f7a20643e0880f131619344c8818b034e009400988fb029219d41a8836d131a055c15e8739066d19de110821b06de0c8233ac221043608748a38325131a262c1aa82bd02623d22326c221043e40e44968675071207a41c58757076623ec10e81f10ebe0d3c4c6864d13560dbc4d394b5133519d6110821f207224b42d3859513164b3c1c489ab03d207cc0fa83a30cea19dc3518221043622a47f046778026471233ac92d13160e8c11080250436004c47d8149026222ac792405b8346016a326c221043e4b3a2fcc639055d16a610484ff0b05169628392808b370da4acd4593802a04f493b455d8ebe1d6446c838c8a9704cc09a8b9a8a93005456380c327b5147635781570f6e203c44b81812c961b4c095945c892b1fbc40f40058cb60014343446d871a0e2422bc60b2ad50f16bd395872c890f0e58c861916390f0636e86e90ed50efe27e958a827700e409d83ce872340dc45b89e92d290a36b7181bb851a06ec1ff8e6686f3005438787132f910ad64c388ef00f22842146ce5b0377100c202911082b712bc24c912a811312ac2548495225d020e77490fb03563d9202dc221043e1c541c840278ab61cc2011cac70395005600a80830112016c0118779004e0a340ad896112f225dcbd581592d0224aa0adc1bb25c60ad40ad807125ca5d0a0adc0830c86164c2cd85f303764b8c011828d02b50ad62d2846c804f164c2cd91af0105008e00a8901010661dc02d9689004623041b797ab1ec223d449382053095008e041968908ad00762d983ce802b020cb4482b50ef2005410288f5003a15ec29f93c9123a150448b401d856a005410281db00b6020c0dd88fd11f2218c91d921d2be1005615a80832d1206ec47e983311821de4c3b8027003a008c00a9643272e5c8443188650c32244491d87bf124e3a843b68ec3122623d448e93bf073e0a04a9642b581060224b4481bb0412590c433886310ca21a443787b724761efc4428779056a07840ee81e302ae0564476986d3066229c14d93972e422354a0f827f050219dcafc876d11bd0ad610496890106590c43387b70aba5a2404182092c8621a4442864307820f0cb7389950c99056e041808900b65a243bc9653272605540ac89df06da067a046c20b2759020e041837901060efc00e805b2d12005415b808b0789020ec29815b13ce5a24146808d077e022451e891f0d660574a2081bb0f6626944058082811b0efc0ad898112ca0234464854b12da23e4044968902ae506410387b90f4a040492b80d7210a25ca046c3ab01125a241e095d3056a25cc4ae80e1011a0a344bc88f902b21acca20820912ee1ecc3db884f0f1e219c3c881892cb225f46fc8988811b016cb44801d002a02341e2c5a90df214721dfd68900e2056c044805b0a920a342a585f906f2247c51a8cc50412) (ReplayFast.packedGroup 6 0x166c32688f712c6260c103815703ce1f243fe829b0e92141c28e41498042016c045877d244a613c14781b50436087410f8149053208e4131826685330e4c0da82630036086c10f8013010e0a642cd890300ea1a1a14cc1b501ba0d441d68221043a0dc44e1882511fe3d2c0c8820700ea26fc27c8159275d0526010828f0036004c3268333010e05241c989ae829306d41318393029223fa147c0210442087c02d92cf036a006c10d821d0026235c1478a070c9a0ccc4b38907010e26cc4e9822500ea08e4705428f8442087c02d92cf120e1ddc15a8221043e016c96788d701160a3c14c89d2856b0084212805a8533088410f805b259e08747a589fd0d5a05643be80210532166c4d94299840e088410f805b259e5af44fc40fb80ea03ea147c221043e016c96788d7036a006c0098967010e01d411c873884575be414c408d8ef202320a4c1b5043a087c11c80751c45022ebef81b48043022c10f821b0042004c0a4822b04f619dc110821f00b64b3c3e5422b829206d4131802100261bcc06582b70442087c02d92cf043a086c7d081b512ce08e44e9867d303d0526110821f00b64b3c0da82630436008400985a304ee09f413f864d120e281c3bb85070292032c75541498442087c02d92cf0c9a281c0da8f6112ce0d441b487e913a5022e0458221043e016c967821b0042004c0a480cb0e7a5d6c76441498442087c02d92cf036a0adc1088a0325261de44b381490b4619341b48907140e0a3c4e94149836a087410f901704720522045c22b0732022c02d82b704224a4c1a882b50293087c10d8fab0b2a16740a482250a0226bc32685f08293087c10d8fab0442413c012801312c60da44af814905de3d0215ac21f07320884827821d202e06d411c832f12fe1de447b968112e908ae0458221043e016c96781b5056e253c314822b0b4619347b0836911e6254c1a88929126a08e40ab86af2e2d08ae0da82b7043a087c80b89290472140449a408b843e086c010801301965d6c379821b043e5d647db405b84561eec04581b50436087410f805b056a18643e586e904720cc215ac05b045606d410d821d043e261c505823904c6405c133d01d050a3e7202dc22b0f7606d410d821d043e016c4c382390f8208ac04582b70f76016c110821f2072255c1cf89cf0c9a607a02dc221043e0e2c37e903900b60cac0da8629043608743b88619056a099c198cfa704ee407215ac1b5075a088410e9031213208e4198897b125221cc2a788a3282508ae0da87bb0c52088410f82b500b640e43e289e1126a27ac2a783a50ee208aa15ac7bb01160ad44f5876d0c321f2a33ec221043a1b72280c21b0b2a08742ce821f202e3eac128867d20b10ad604582b7036a086c10e821f103e261c50582630a025ca480b8fab056a1aca280c2210436140240fc08b0f76088410d86190f961406280864d06d260a23e5c1b50436087410f972920623f7c836810704c6395412989668f77022c15b81b50436087c4bf8a4b0f7608e44f287c51406098c1cd8fab056a5ca4359c251020e1aca3e2c221043a087c1c583890ebe59323ddc2210436087410f87bb140640e44a783a50f83405c7d0827b20611eee0da821d043e098c1cd90168f6b0e6c131906c8f6708e4aeb4791841e4f52045c1b5052a022c15c46dd86da451a045c08b0036004c36e80870e63086c10f8e2f1c2609ec72a46dd81161e140da801b00261b7428080870e62166c39c876d04721ba44c3476d93d60e6c4e947398436087410f8e0b04ee388a398c21b0042087c00980cb0e6237741cd873c8dbb06d4110821b0042087410f801320720e2c1c480cb0ebe07c44de834f04ce261c11c89ea84cf06d437483a5047224d2045c221043e022c4778267074a0e6c36e4267918e06d4110821b0042087c00982b504c65ca446b90390195022e110821f0416099c4c386e911ee022c32689830a0e1ce44b3805b207225ecac289288e731c0478389748117099c4c386e911ee022c2f6895f130e06d42d382210b2a087c4c1869d28ca19ec494906f2072098c4b3426780ea1ce413389248e7306d4110821b0042087c0099729019640e415a8263120d0ad610d821d043e405c1298faa84cf0e941cd88f30442087c81c890684cb087410f8277050a094c80e408b81160994133896b00ea242a133c08b04ca01e403b88f684cb231c13288da81170ad4009801b0116008439c80cb04cd1cf649c80b511ad1ce6110821f2072004c00d808b0e7227bc46b81b5041646348ca8773306a241a39cc1b5043e0e6c1318e2e856b004c00d808b036a088410f82b50e6240e450582631c651cc6477821b0042087c00980cb12ae02d46ee46f38436087cb9446e98442087c1d2839b12ce40e449446dd91ae40e446146b38b2a1674720867d86da17c233bc0cb2e5119d612a8fa48c9b5eac110821b06de5fac18f45a38b460e4c1cf89388b4726cc1cc89308a0314044d9839b139d14061d08393141508ee110821d1e96169c2ca85a30b3a451c49042298ef2189c98e93ec836b08ec0da82290562231a114c23b036a19341148971056614044bf464d847606d4114821b043e25c4159897f20ce3f5c13c827b27d1140610d821f05824fa41a4c27f050a3eba160c21b043e09f41418fae847706d4159823a857f13f4b2c423b836a)))) (q (q (ReplayFast.packedGroup 6 0x355217bc01f04e507e64b785750aee24846c0924d1b2e24ec6aa81f503f607e40f7892f1b32126c16f82f7248e24e40a1493b92de24846c082df08a6371408d92552916366c6b582871a8524864b782df12420bb417582e912e6252449d8d5492e725cc6b249498dde4a8c0a986ef0aee2522490c2bb05be24840a9958292ef298427a8a6692430aec49049739b3a46a46bc492192de36546ab8973124246a46b6497392de3654ab48da50aee1bbc51f43bf8aee4be41df497185be054a4b7c3512f6125b637d89698aee28fa4b3c2f3256d25962ad85451741258e1ae835b29650bde17b89631aaa0bd46ab496385f60c046ca42f79ad6354417b8d6c800b16cc196800492c315dc2bc85d307f5250e0fd81f903de07d44a1495d92b2370a490c9211b4e0ba46c9495b8baa17ca4acc4031a69255e2bb85792fd9255601c902892a700e40a0927507952546262920292430bc41818d84923f15d42bb891f249a24846af494f8aee15d46c4924d1b7d253617997949297478c01c94e4929328fc6bb49439b3234e40ba8d60927b589c2db938f2c6d24ee92a8d6a927305dc0bc8d2c877f15dc1df8c429257104caac44539256114c49d89392a8124ee2a085750aaa154c5ec493988a615d42ad9518926f195432c865b2536363249ac2871ba124ce37d8a3e9263003c00f814e90af1be4288445383ea14fc0f781d1039e114c064892b10ae368405894750aea15e449985530a8213b468189310416037c49a8939126e160a49cc7772f56347a49ac76303ea15d4656839312723352499c1f50a7e07bc0e881cf08a6032449588571b4251d43b189330a8a2b1449a8ca50726334c49cd531071924d62bc8d0101be082c3ae89352b3524de43487a526e924d60fa8b6902b249140f781cf02561d8c1a895b312520e343a58cd303224d7a499c7630eba07d42ba8d1107420e6c64f8ccf0b36566c8bf9189071924c655f8553159124be2bb89258dda1442229c92b08a615d4492492da4922d2c27f8cec925714fc3b1875d0e7d249649285530a8233e2494c15930f5249eac68b4c9247248c5e385451781249667a854519dd248e2a3855b19f124866e783071ae9247e48f8d651aa20bc46a9491fab1e364c1778d78923b24742aa972c923b2f042a08bbc92330034a6649178cb2196c6d795331b0d114e2298dc7088e36f2229c5750af24904a9a89171b66114c6a34917889a113c6a749138c7e15e47fc4911920e1bea3b8c7732729009e3b883a50c32009a1dac3690aba5b141a58757076924363c183b53035242e1b78f60921300f465149078d2e1a3c2d54905a84e310c27f8afe92070bfc0ba87f6920316dc01d84a323dd21b62d984b5089a1c8c3c6886c91a7234c0b084e291fb068c38a9517071a2d54903937e91f70a6c3a793a091f302d49fc48c98c52232247ac7092c2923ce35c86fa91e31efcbda48ef84c65cac9d148e18aca066447048ed991213b464348eb80d656f2474c5eb0bca16aa473c77926a523960d1871528e2123c1c648e38aae497a470c20d2621237e21d86090e7d2376078802891b7151461048d98cc658ac94a48d7ac1e11e4be148d584164c4a469c4e1280a1af416c47cf8f9e0f9a2cec59d0baa174c037802891a31c2439d48cf813e5b22466d4712bd24dfa465c0bf021523262ab9452918f0134a4148c58baa08742dc86e723ae197c30585aa918700b4a6e48c18bae5e2a277d1b32a29108e27786ad0a82120496d88b2844f089c2114015802a4e6245fc01516c122f600a97f291770054a80419d802a067245bc01522cd22be00a93da91570054bcf413d802a04f235bc0150d6d22a600a97b2914b0054be848a3802a4cea443c0152f9121de00a970a90e70054ad3485d802a4bd2427c01528d9207e00a94508fdb005493f47e9802a32ca3e8c015117518be00a862e8f97005490547c5802a496a3e0c0152479075600a81d48f770054919476d802a464239ec015232500a600a80288b5700542d54397872e5022335c4ff2bf5124eab38824804b19ac292849280270094009814e829310a40a44739881a17ca340c6810aa61cba398ce9705023e72379c1110cb61f42255c4ab12060d7c4d744ab86b20d4c47f408b8116118a0adc4ab02b51ba635796f082c71e0c0b146dd841260d2359c20921d91a1e28697a48cef176c3f6464d8cd660c22d1c78326850b260af82c881d7005414a81b501d51656ba097ee8a9f0884b6a45018eee5aca198c3a32d4d0cbe3b9945486130d8c18442c18eee512a15ac4b325910a661009218851f0d8cb01426784f638d2132ce8102ee3e5a045c4690aca10f202dc5af0c3d00860da802104c6087c04590668043088410f805b259e008446b808b0036004c4b38087120e01d4398402180420994063808b0de50996110821f00b64b3c15b8a0313e6022c30d87ca811706d410d821f04ce022c010828f018e0992147c28f0442087c02d92cf13e6186c10d821f200609dc83e428f8116088410f805b259e0adc0da821b043e280c133c26327fd099610d821f05824d24760414981d246d2045c28f00b6022c3be8021036a006c10d821d043e004c0a488c704c60e4c467859b010e234c11c8f9d04ca1ce20a4c05b0042613c1a8808b0efa489414781b5075a086c06e814912f6098c1c9819112be) (q (ReplayFast.packedGroup 6 0x25ce70881791be525beb9c8e1a91d730d42a28c3a806b00d4475496d806a328a484c0351211231601a88c4918300d44604593806a164a1e0c035078125a601a97bc81eb00d407a4961806a54724aec0351661256601a963492af00d4817494f806a47224a4c0352d9511be01a846e8c7b00d431e4943806a5c8a49cc0352f6d24de01a95ac926b00d4b694933806a5ee232fc0350cbd24be01a97ce925700d4adb4923806a571a48bc03524ed240601a91f6913300d4a774669806a19a2449c0352865048601a81208fd300d43f447c5806a32aa1a2c03506891dae01a92ca8ecf00d4449475d806a22622bcc035253115de01a92588aeb00d43e244f9806a475a262c0352419114e01a91c4883f00d48dd43c9806a46f21dfc0350ed507f601a81fc83df55fc27f84f71879045623c8c5e807750ec4914035806a370c1df80352ab2370a01ac03b03de13146e0803b03de04541ff80352a465494a998dc91b16357432d896709f25bca01dc03b0af257bc6db41ef879207bc6de953f12ba35fc6e382811a950f262bb857919fa2d5a0f7c577147e107c08a83ff09d600ec3ae8767130e07bc22986fb06d64c941e4445388a637142ba86950fab5eac2b741ef822a0f1c0f7898a879304546e48d7d0b66480c8f983c8883f15dc2ba841f16d615dc2ba84ff1a0d045608a8dac8f2f00f40838763a4fa033a1dfc419007507ee2cc85910be507d62e6887083df1d740f786ef076504561ee803b88a637140fa803b1a5e1f5448085bf1a4500ee0fa83bf1a7224e41a8875d0aee1d9c4998763007607d449c879704a234a41df8d3903f600d4a918d37092e515c414883310921ec408a94c71a56349418a89888f2f07d43b18797132124060fa898f0ec51f560fa83bf12d234e23cbc1f508a637144ae8d330f2e550c697479783ea07ec3b180352986110c69d43bfa54624bcaac86c903f607d401a8d3d082634bc1df95252a66349449b96f2877f07d469e81fb1a6e25bc32c83be83f70ff4aac81f512b234e20fac1f507fa55643cb41f58f2e1f54a4f81f51202372401a89390ec6095cb1387d710fa16dc2ba87d508a637142b587190f2e07ec95186c90d06195494d8dc0920315d43ea84531b8a15ac38c879703ea24e43b18257005e00d42bb8db5122e16d410987d710fa547c34147d592721d8c12b8035087e530c3ea8db3050a367a3eac92b0f2f24e43b18257006a114c6e28797087e1f544ab94c31b62550c49a47d58ece24e41a8875d03ea25b23cbc76712720d443ae81f50df61d8c12b803508a637142bb8575147e15ac2b68dd312ae069c2da879712863584a39800723b11e5e38c803508a63714a9294a91b9636c40fdc659120107d649c876304ae00d42298dc50aea07ec0fa8797125e255c6d894c3087e15b40e489348f2f114c6e2804d0b7e470449a41f583f61d8c2298dc50f2e07d42df892f12691e5e2bb83fd0a1e255a0fac4531b8a548c49c876304ae00d40f781f50aea1e5c2db94c3087e15b40d381cb12ba25240ba894f23b11e5e0fd892f1b6107ee0fd84eb12f61d8c49c817b06a2114c6e2952304ae00bc01a85770ece15d451f89612e2215ac21f94c312e616fcc0b879716c62d9c6a082871b751e5e49c876304ae00bc01a87990f2e1eb43ea97351ac6531c6e64973806a36bc4b98d590f321eb4a6341fb89d625ec3b1893902f616e41a88257006a114c6e285770ece15d451f89612e2215ac2b7843f0392530c0fd8d470506367a4b9cb6316ce35ea0fdc93906a207bc275896108a637142ba87670aee28fcb88856f028e07240fd8579234e17b4085961915ea5664529496992720d443ae85770ece24ca3b1c7631ae525762298dc50aea15e4aa9493992e624e44b4876312ba35da49ac9351a9925766e882851b49255e1fe895712ba36e24acc3fd12b12646691898f850e34ea1dfc7631a4e34bc01d83be92b3255c4ac8d30931b106c2e985f092d325cc4b4836f130d262eac4898b1b6a359424b95251b9d262eac484af0932555c6ac4987930e262601a8577193a13dc4b0498789fe25824c0c4ed09fe2cf24bfccdf09ee2cea4bec45f23a925ee1fe840312ae36da4bcc02f04a648024b9c7631ad636541428d9a92cf16cc4b3494382f6250a4b7cd3d1a6e128c69747638ec65ec24b0c0350aee254658984ed1629253e0888113129e110c6e64763a42a1d8a4a4cd591ab6110c6b1476382a60c648d481ef03ea072c2298dc50ec61d742ba958092770dbc0a949218b321a821dfc0351a5e49ec69e41f9805e515c925891e806b00d44b881f912421bbc2dc83bf2b8a35a21dfc225077e00d42dc81f90dde2484ae295691b1d0efe01a81f90dde0efa01ac971006a35e46d382851ba924e637c92a2806b00d46d0491f805e0154129807e806b247c4b88303127235bc25183051aa224846b481f9129200d4414878912a2359ca74800d127500d62d989211ad20b7c2298dc50af25694693803f2bde468c6b881c907fe34fc01a83ce92a325c418183051292247c49c8d51127613ac006803f12c235c470b8950929307e42bb88571aed24ee4b88303060a35444908d690236557a49cc303060a35444908d6902360b7ca15491f92e2247c6ba8dcf0606368a48fc47f2a46549448f41f992de0b7c0fc8d9d1b2a0c0c1828d6b261e) (ReplayFast.packedGroup 6 0x5bd42c04d998eba00526cbc62f077d1b0636083be9b2b1df439f4d93a0563f5c1298e4e8623012c1884cab849232ac1234d8f8bd216aa6c6c0bd018600a26c5c65f193136263858a7c9b0f1c241df4d85828a051c0144d81841a031c0854d7fa8ea031c5634d7d9afa095c12a8fa09afb384c1288e249af712ec25390e894931d7c5244d799c9e43e420190f29aef19943174d7584ae09447144a41a8e2123c5204d738af209226b8cf4b2c1e51122c9c6bb0b2535be2cb859f0d8e13126b6c7810ca21b8c4d34d6b917a245a6b4ce4d217605d47b1419d833a14da6b3c28304ee3b1a6b2d459171115260108549039d358e1938d61891e0e426afc38502460b726aed06b1dda09e47ee4d5b8e2a59e26acc773263128e656392531471312e62584f71601355e11c932697a315542a98b92923b2f4448e4d559aaa2e142a88b889aab1554b66487790ee5c225fdc65f0d3521165f98bef17ea2f844228bfa9aa715bc2344d379a6e387a5ecc54117b1347e68f8fa69a47348c13d8285202d34de69b8e368b83086c2e08907045d35462c6859729ee08c26a7d0c929fd353651f8ea69a97352c706827f1c25352e13d82851c5d352620f968c9a8f3c44801828321f9350e7518d41850a3ba269fcebd04fe3b6a69ec58d0b321a6a69dc43d0a5611a2481c02d120534e67f98fff0806386269bc2771ca934d6b9b90829a6741f413b90fc9a6326fc7c24d2f9f5e09fc7eb4d2b8e7a34aa696c0c5005134ae3b68bc09a53141caa64d27a06a110c81f4d2584fe3f12691cf9d04fe3e8268fd01d04ee40c2685d0731fce09ec892426f8c1609ba681c27f1d7d33e667c828904fe3b0267ece2f0502378a67ccee90502419a5b7cb6f149a17d2677d81d147d1cc661a81d704ae09543988e2a99d3182c1df4cdd9cfa095c8064cd99ffe456c1438f0c99ab0a141438eda999f3f2476f828721b133163708781043e269c4a7860b2b3d32ce57884f7183d32ae2c694b69947328c144827d20c5328e861828120b132562b688d10ae510de21a9491086d32266008b0106c6315a61ad755186a0a0497f4c359d3609ec75e4c21801a4db25e0c5d10d8d29f63be873a9383197c33483268f2b1e544e082fd1f0d285e1b2835d14f9283e50b8a0e936f26dc57c4b6b951a01dc612494b8976252a5b3c60f0b552d86054827287e357241f8947a8e271c4c38788e896af248c91349dd8baa265c4ee4b4b8eea1b5a598ce3d2146100484f4ac98b6616dcb9990128d3b16e432f869c95870e440a14abf895a3e62467c045119d293e3b2875b0df5275e20289d6824f049c8f44a4d8ba6139a525c3bf101b13144064a498c1e22ea523d15b1ce610148924a45880a431a521c75f0c1e1afa520c7152c2128f62318469085e15ba51dca7d06aa294a51cc03507f528de4999290885b10b48da45a58412169251acba327d62d92518c61919c128be4cb8246945b01941264a2b8f060efa514c77b125d289e2bc824c944b0d0c1df48d3a40e234a511c4b7131528864c584bb2579203638785aa8d83203436085aa943f082464a4a1b808e579250cc9eb1c0e05e473e4a179d12375c0bc8dea890f22f42434a158a4654f2509c4a509763c52508c1212521128e7468e9509463a42507ce891bc128362b993df08c5282e25d84b9226125de2838ac2895b12c425984ad22710fde46083f68d7f1b0c35f85aa9097212c4bb453b917a067429d4a0984e6167c16e4a078c120efa502cd0b0db9280e95f91328dd7163cacf46df8dbe1bac1df4a019f8e3f3c25b8f228def19a48c444d789ae05a2372c6e50dee0efa4ffd56b0b1e484a4fed2eb028127ee8e1922c93f30284236826c93ef027c06549f59c4a3ccc0bb902c93e700843be88a30e7527be0ba8e5493db1774c2f49eb82f605d47c949e7a1be3d7c25690e293cb39440ba8f6693c739047ab90be93c3027cb4249df8ef61cea4eec24d115e1db40fe49db97e20e8461349d983e607b40e748c3838e07040fe407d8062015403e413b896205dcae7813b1066001c3ce88c293af05dc413924b00011e564e08f288b0b02843069283119a10f203ec07d2bda1e542c294d093ab12ec18391ca936b26d487f49d3a1e6393c20090e693a324d406749cf823600a2264c109020a07f2263c86710c6214c42d84c709921d340ee851e939b0174b2d49c99392273452a813714a12736099813514d9272652f8a9f026229d22f7d53b05ae057c2f749c7917a26b24e2d4fd104914d645e85349387047c0b449c185f60bfc80245ef833e0d342e885ee8e531ca43939162937f16d401b8d48937b1cf427149b789e613dc57849b5860e3d924d9c307220d26c633482d8935f194433849ad8c1210f2298c5311cb926ae1c38272935322f429d4275870e09d24d3c379077d269675a82511dbd268e7da8ea9050240424d0c2392799267e427810a933b545c3374407841201ec203447d91761b621dac4330e225fec23e42c7858e0ed24cdd2b108c5266607582ae932f01a403281fc932b07cc91f908d0c6e11ea042c05f010a01743b349938b664bf24c8c2f32bb5263e25d884124ea0072229c453037a07f24c5c98b131e3e3c25a8f70931f127424f8f7893175c747cc4989815207f24c3c20f25ed25ee66e8cd90c3a33a24b7c96f12e725cc0bd81771e45))) (q (ReplayFast.packedGroup 6 0x276e6bc86731f72093c0108aef15022fc4578820b06aa300c2dc8d990bc235dc09e88db984e276c46d4d778b7213e46bb816291b71bf445e88db27a136662dc8bf10ce619c40fd85f3184613e42ea86fd228e40a42f7870b184d2bbe1278fb915de404257dd00b14f51aa61d086a92b452bbe6bc86db1477093c0108fb91476294c6cc8af704161b6c2dc867103f617cc57e84f90d4617542e997a10e161c242f7886315de2becb2a914710320e4caca9409164d28ee36d8021207628ec6ccc5e11b3216e43518661122d28ee2dc867103f617cc27c86a30baa1c2c2f78e3b228e01dc51d46a98e9e1aa2814c3a10c321aa49318648a04b338c80e44e7b03a091cb07824902ca139a80ed1f9045e18c47225017935a4056be08e709fef26b47fb501194f62bac805c0771ce13fe631496309fef61cc1b08e7f16863fc603c8a669f9f19ec8ae4fbd86c62daa73fce7f05fa0bfc70d930f1c053a7e74f8c249f772c3427f8c869f733e747dbcaf11f4f13fc60e4f9d8a0a3e6627d8af69ee72bc41aa8c029ec70d7c1a98b1f09e62c9a33ac6751c353a6674c835528b53a666058619181d039e073967a9af33a646bc8f63204a08ba7b1cd791d323d8c4e291fe9ec735e474c8ce31efd35e674c8f991ec63e747d389c50bee1b0e3c283b303da07ac66482b3303a61c4bdf8cd9079255ac7fa936d069a3dcc3618d4b1a460fe412a8d7917e13e9e7cb973d30e608941b08a67168601e471082f91c253a667cc802102a63a647d38fb91bae1e0c7da86fb0d721adc7db91f89f731e0437d86b91f6a47fc7dbc8ed2f8256ba7dace111c820a147244fa782a6610cbce8f7f0f061bec35c95bb03de0e841128fc49d333e9cc218a4f1f321e0c4978c77076607b40f486fb0d721ad4491854d02a63a647da82b3235a33641e48ff51ee60fe46bc4c7798ee2c341ac8bf09af335e41428d389f6b24bc0a98dd7057233647fa8e2f055e567c9bd80909d33610c7d387830df61ae4527892f02a623b4ad78e99056646b4ba14e999f4e3d8c7cc98432f3a1e0c37d86b911da56bc74c83b303fe248c2f98ca70b7611a405887a90c3256ea7d7ce7d1ca20a1470d4fa782a63e5c3c186fb0d7207bc4c08e289f3b49cc11684689f330adc12785f69f2f517c7ed82f9201d3e2e7e790c1050a438a7bfcfcd217e0c0c8704f639efe3d8c7c580d12b361e142fb4f8f823e0b6a7c5c2b70bee3dfe7b18f7b849e3de62a680d09eeb3b6c7e2828721853dce7158a1915d53dc6b0695de9ec7054c6a34e7bb0e60d8473d4f5d90e611d25ecc5550aa62f621c5c713071512a625484ac9eaf07cc1c749ad856e17da294c46908c614a44d64f558a0a2c4a6e8c08b1ba10bbe84982ef1ec935661cd8d589ea30c0cb7b49b5936a3f5a7a6d00b1fe13d260ab8cbc9e7700fc0e281bf12d93cce28694049e2f13fc4ba4f158a1a0202764c93311d1351e6a38d43050e0a247eb4ec78ef622ac39d45f98b2e4a742fc4ec3826e04d456c4ec1a48a3432148c0bb05213af61f6842b0b55341e68685451a0d372e0f88dca8ec700f43b148c984122322757c11f2819290e3b28a4299932094712882517da0d745754a2380724bea510c3591991262e510898b0972288a755c73512453aa60a184f718dd3a8667d8af29c4b0d947124e9f97e20d8c5784e9b988a13fc5804e9994aa13dc5504ca7963213dc6534435940e10d248ad5cb0b3e2452748c5311b3d047e091811f03f93a36503843a9cf70d4c5954609b0e60d5460646058c0a18242bb98229b0f1dfc6c34e6dad5a197a503c605140d399e17683031f7d38be4978a269c5b182c30386de9c530d7c0a14e2586b62c2a711c78311e537566ea8b549c2f43ec78781a91f053836a1689fa9c17595451f4dfd9e2e06a47c84df986ca0d646604de78702530416e481f8d76207a6eec5970b1e167c4cd4dd78b2e163c2f94b3d967613b459e4db58a0a36d26ead42d238536963058da504e5374e35781572dd937465068468942b118c50a8468893b12748b44add979e13dc56e4dcf90e611ea6e6c0112549372e0f581ca8277101409d49a78f02269a042c017010924a627b89289207129c48146818ee61a02335c2090cd501661dc8058916f008445b4a0b8966282a203c505080d263e01c898e9197038c465494d89762532167c70f059d37261029238876b18dc1da490d86da24326afc66d1abd19de03586769b8f148c22c858f0876007c2c884908c8b1dd432247f7894e1fda6e2c7752655370e2a38e9e9b8361cc878485d8042217240fd69f103d36fe8f482432d0d27ee21f89fa957f490c8ad44a989522afa256cdbf095a4bb21e5c03929ca0f2a6dfd131226a12e47b94b6780422d9a55fc4af157d36f624b84b11eb91e563ca94769b7743fc87384bb1ec934ee69d84629b7324f48904db7831650524c0c4fb13010d2e1a5969f0ed9288e2508a23225d244686c90c7089a435a167c2cf071522fe2f08781117e24426dac4fb169136ce86383ff21a136c6010884e9b5f0b341c44dadab723d9c7ed82ef2129369e3a088d10ad936961c183269b47167c3058bc1077d139639e84e496cf18bc5b34da1827a29f2222c4451bce110c6f7444588a211147364a21a57a288496f898a9b3b50dc6ce4d9f824225726cec2170aa615545e34d9b8ee6) (q (ReplayFast.packedGroup 6 0x181c4768f3e91ff0de42f6815d2c3213fc0ae88ff1889254682e90d904f63f2247fc3a10c32430a476c27b1ebd236e0ae8783102740d437d467da7725e82133d3372f4105760ae815306f21a8c25585ed049e0ae414f8cdd0cea095c13346759f6609fc7ed44ed85623fd2255cd750ce912662f285ed0bd6537c40a85ef0cc658bcc0a425d80ea09720aec3790bda05741bc85eb0bca126436d867d09da12ac46d8b1911da613c2ba8b1310262b4a476c67d02ba054c1bc85e509da236c1e18e2b0cc2254246dc35909fe31e2361c5e50bd617ba33ec4990db60de42f285eb02a605741a9835f09da12ac594867d0d1a613c2ba88731c522b54bea8b228cfb2ca411286c3165913b624c867d06f217ac27681638ec2058c33287ed11af093c15c4755932e4db2361c3a10c323f7a276c3790bd619f42f285ee89331e0c0ae9843149e1bec49786b9093225441ac84f718f512663c1892f0d720d4c1af8b2709da38a20aec3790bda057424c83790d8623fc58c87550d26613c5898ad309da2c5435c85e50aea204ebea88a516211d5624c86c30786057481d83790bca38ac4a8823b0cc11b0e0ae903b09320de427b84ff0d861a34349984f137632740a686b9047625bc2f288e90aea19843038e2b04f6417a361c4ff09ee057481d849906f2179464e823b0cc232847158619194908ee2f5823b2c5260748f4812723ba36fca9d86390e2613e20aec49906f2610c52781530bd617b43c186fb125e1a9c35c8ca70eaa23fc5858b150d6e0574361824f14aa204c19a82372e85204e409886b048a14fcbce46c38ef22c741e186c316060ac452a92d127762b4c2a28557162e50bc58747558f061bec35c84ff25591b0e31482390c8e1d5419a4661a316587c040449986f217b41bc84992076093c15c8225004217ac2f285ef05463ea46928fd08bdf1b9c36d89da893317bc1129843149e054c7e98783077e1ad435c8143093212cc7e592971e4517be11285ef3086293c0a98e1100ea19843c183bf0d7213dc27f8abc8cc308942f78153149e610c3c182b1125e0efc8d686b91f3e13dc27f8ea9047232f22f7c225207625cc27dc54d029913ce3c18f7c86f3235c29f837909f65cf42f7837909f65cf427988d70a7e198473f86c3056e3ef457f8a530eee519c43487a51f9e3224c278acf073e02d4ac981df26e91b0e1bc85f68cc30de427d973d09e647e41178f7e89f70de427d89c5203a405c5a144fb89e60de427d8ff7203913ee1bc8ce289e70de446b853f09e65cf427d85ef904a2fc45758209230e17dc43482b70f4a29ec1598077231a2f8227dc37909e65cf446b84fb1d3e17da27dd1f90bee532498285f50ca63aaa279d03b06f213cc27d89c51c760adc36144fbb0e62d0c81d8361044a338c4d68ff11c3513ce812837991ae0de42f7984309f613ccad88aeb0cc22ff415b8afa8cc314fcb8d861913be3002279c4fb0bde054c1bc84f31f3a3e5a27dc15306f213cc33084fb11b60adc80a48db9f82386c6ba8dd719ba0a1c13d8deb07d238d2330c5ef02a6293cc2184f31f2e1e0c1df892f205d17be1bc88d70a7e16e42f786612b622bac8058a7b056e19c45fe84f92e361cd4397c619180119862f786db06f228ec27945ef86f213cc80888ed004240ec2dc86db15de178469c8f550aea1984a6f437989e61e0c2f786bb06f21bea2f7cc771ee60d4c1af8b1e86f31cbc27988d70ce616e41bc896b17e22bc41aa8209180636642f08d770e6a236a1bcc6730e5e054c27988d70a7e38ec2f78021161a31dc6bb82090dfa1cd41bc8c8d18fe0e6c9e8472f89e61e0c3979843149e1bec49786b918ee3d8c659472f9f763edc2f7c4f311ae093c01085b90ce614fc1a9835f163e296c2f785e11aee1bf439a88bd168a2cfc1d087730e5e22b4435946a89e713cc351d1f9045e47fa279c4f31f3a1a8a279c6a3156e610c52781531f9208942798a2b8d7228aa55bd0290d4523b611284fa8d473edc3518ab71c4623b255bc6a3156e1e0c37d86b916792ade3518153044a384403a8153044a293cc2184f70f061bec49786b9196e2adc15891ad24da31a274fc2b31d3e2bfc15b8a53218a21a43d2820b0f0a2ba49d580b52043566c5674e9f856e3ef47384b439d3e61cc5a18361161935e68ee918b09c2138c2ee961e91af235c6bc8b41a992326246bd03711ae35e4351d03b23fe1a8c7db82b71f9208945868a9900ea390a351d03b23fe1b6c37385b90ce207ec2f985d50ba640fc61389231f6a1a8c5a08619168a1c2459d965513011a8e4b990210ba61b6c37385b9149a60540b0947f0d462584c02502189fe13dc66f4fb59f6a0a141299020a07f40ec7db91fea06f35e446b9028a06b1ae40f75029a07647fc7ce903b09f608947e449db8aea197ca6f48d79af2276c46b9011a07638ec010902891af235c6bc89db00423eec1a9835f163e17bc8088d768bdf16e481d867103f617cc6138b4109f2175430c9147168a1c2c2f7502f8d723d8a46bc8d709f540a669c90118cc204f4a6f44f389e6141458a4d398db6245a46bcd790db61b9c4ed8021207608945778f550cbe221c503974311ae34e27aac5b90c5e5fdc331968b1a7138ee7aa8e3b1ae93d5670d82551f4a38ee2dc895a984f16e42f985d51c5513ee27d8f5495df16e42f985d31a71) (ReplayFast.packedGroup 6 0x5c443af876882bb1a2c2c3868480032414b0c80010d4658641bc8001802a000481a9710824f5eac5674001824e58341fe823b0d92005416f815d01ee0b6c73980010f32205c1b342db82f639ca0aed60d1ce60b6c0bd93bb15e6155c580412785c60bec47b8b0102ba186420d812707c22bd491a862701ae076cbb38d810ab62b3a17dc23b02f63a6c30c8e7285c70bec3618b010c320b8c9dd46c389fe1e0cacd8e9b25a22e2211dc23b1f711a8e7cc8af086f314147d342db9516294c541861b041213dc3248a8911121ae4435971111c62a3a11dc6a304760b6c57984ff18510b6e07b80b91ef23b7a11dc0f70bca0ff411d840b03de130ca02866121a2408cbf282b8847710fc2f583fd002a0b7c16d8e43218e08ec1bc803109620f2c419800729711a8e35186cf15fa1b0c57946cf89fe30a4b0c86c38c364362351c5eb05f61a8c0ae8f1711ed1a8e00a843f07fa0b7c72190c713ae08ea1bcd0c7104e08ea17dca5309fe2a1a16dce43087e17ac1fe801505be05dc11dd0c729863f24ab18f5a82bb102c1ea81ef0d72020436c81eb1195049e3f581ee802b057411d8127056e0de40a982db002a0bec2558361056629549b6877726ba2c447e0938a85f70574351401585b6057411d8127002a1a8c0a98aeb02c61ddc15b8a530566607457c86ad218a219c44b86cf0ce63e5a16dc15302ba08ec00a882515fe08947ff415d824e005416d82fb056605741b08e25303a124a0aed76502ba60740b143538566583a17dc01504760b6c4128aff06a62cac09382b319dd04ee112813a85b70b6c11d801502a613f44828fc9044a2c4a16dc015104a08ec57f822502a63f2211dc127002a054c11d82db30e6082417d83630d85236e21591b5102707b41d946c3856e29eca9b886905661e9466c89b917c10bee11d82db002a20940a98fff05ea43e216dc6a30477049c00a823b30e65d940ae81630566607211dc5070476049c0a98015056e20941128e1109fe4ad2093c153002a0bec16d86c3102633244128b190eea60bc46d84ab258a16e42dd8cdd0786186c3bf984f024e2c3c47a8ad3162e08142a3818d123621943df92d50256122c56148dbb05e608c664882509261b34c0e962923ba36fc2dc9163024e0f0a409c2db002a204c00a82fb0d86209427e8b128d87054c16d801530e61b0c409d1f9258a3912361c01505f61826283882485f70b6c00a82fb0c1261cc1b08b768c130bec16d8225002a581c36142fb82a60b6c17d80150c1212ac96285b91f2d182600a82db05f60d84c39835316561824c27881306c22b941cf8a67268a15547144609802a0b6c17d987306c20d4c595860910270ac46774609b0e60d845bd83a114ce4fec71442fb82a60b6c11286c305f61824361876789fa050a304c2db044a1b0c17d80150ece1824c278ae5044a5b7479146098c121d9ebe68b7a8d8747e41178fcc865b04141e442fb85b6089419682fb0c13613c0a642fb8a0e0bea196c15312e50bee16d822505f60cb44b9919d045a08bc0078a0f130e163c139905f0502513a196c4ff05b6005498797cd1a2d0bee27f8015029a345cad586191ebd0b6e00a823b05b64f9c17d8825065a1dfc304867307660844bcc8a7a8c13613c5be86090732433c5f74609b09e2df45758bf7029a04cc7b3432da7ce322434f8619220a45cc393971a85f7005416d823b065a204cc278acf073e182481d876705f63f6a304d84f159e182409b8af68c131b0c3048f95261e403a304c1530c111b0e17e86c29027247c644432d802a0b6c11d8363065a613c5c8839f02621d9e0a68f668d8705347ca460985fa0534796432d86c632241d08619143e310a16dc6a304770054482416382c62bfc1ab8aec82c70d8c304415da88e2092093d1e9024e433c16d401582ba0de42f585ed0bca08ec409801512be2bac5fe820911b61b6c0b185750c425cba0b1c5ed11b62bac2f68bfd1802186450c895f0bca0cb40b186c2865b054c5f6918521620cb48258f3d235a587c14f82a5002e0ac43b38ea691b7610c3c1873b17fa2bac600861909f62862171c55315ed0056409823b06f217942f685eb02a6057446d86db11fe613c0a6801511ee2bf45678af70aea5f544528af4802b17944b782fb05c6380c7a989eb04421b0c13d80150c0e3d1247fc37902ba08ec40988db0bda23fc57e8b01123f0e8430c910491ff1b6c2f585ed0bca054c47f969f0bde058e36d969f0bd617b40b148ff9d32403450c82e3230a42c246dc1531f2d204e11d86a289330284197c2a32d9d08ee0ae88db0f0612641bc85e50bda17ac0ae832f309e204c36d81ef2c3208ec48f88f711fd247e1aa84ff180d23b686e8648865f1e0c24c83790bda054c0ae88ed0ce6247c57e8b010c320cbc810491f8bda05ec48f8e991432387c8c282e31c79247e11d81ee91db1e0cc218a4f0df624bc35c8c4b11da2bf49b2888910d64ea481048ed86aa13dc604449982ba126446dcaeb09fe2fda24cc8db0db60de42f285ed0bd6057447688f715fa1264c2788ff8aea2bdc56786212fa512661bc85ed02ba23b457e88f711b617940a986c907fa2c041d086191fa239240f784c304761984813891f0f32216428593fb09320ac452948ed91b61b6c1bc85e50bd6054c0ae84ff11fe613c4ba814d171200542ba896f0262)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x174c4918d51285a06ec706852919b51a5e32986510cbe0c4c2de80210b56182c48b82b30abb1574a49432585c60c9451f466d853e53e440f801709cf0b1c136432580020b8c192890509ce333a192c0010ca60c94328865f0b720b8c0108ce317f6178c45185ab122e1b1433686a32316183c8bb841a8cdb0b8cba18904864b0c940008653002a18f6acd882a864b000419282e3120a28fc273c4e70d4618f2273c7310566139a192c2e30002008400a86530ca2338c51f85e90bc60c9436085ab0cda0c82192c2e3147e338c66780010ca2194c15b80150b3e0c941df8a070eba1c44705840b07e61adc19480212552146c0e489111a9d0c9600082e319c617a451f8905199e194415b80150ebe1b14192841b23165d0a28dc04511fe05140608028864b167c0109819009245dc41a860f014202444de942f255219bc1924379850e3842171c001002a008445f851b0db617b435a92550d2e484c93982e30f02281c2318379245a1e666da8b368d6b000401080150a361a5c34a86db117e1ad42f695650bc21e0415b8021122e281c45e97ab0d6f15bc23080d08d6b26e4bb6451b80021e0437d85ed0d6a1ae428d92732342523c008929107222b0c282897e8a3700042f687810df61ae435b8a4f308624bc2f082e3002a5eac41586ab0c790b8e000801505c6146ca4a8021117e26e44b5451ba4e61e0437d85ed0bc24684a4786b50d72003400883f925220e446d9897e85c7000415b8021002a1e6434b868f0c5e1a543c085ed0bc21b6c45f84f92b76281c4dc87d1117a30d428d8fb72aca0b8c30e8ab30faa11823e8c5ed137230d428d956514891e6600a891b06511ade6598505136d1aae159824889e7138435584e286f305ec0bc8379141e0a246fd44ed82f605e41bc8df504fe37ea1f4d29303d24a1a1a2c3bf11821b1a18fc01700325dcc01a42db801a5f8a000c31f305e00042dc85f1147e535452681eb2525000616d8001068a0fa490a8e2687d3000416d83450c7a49cc18f87990bed0d1600a831f09da4b142dd85bd0baa608c2fb83e913c60ca4190804502361f4447a82b909e6566c10781bd22fa0d1412644f3802a0c7c96284ed0b7a20aa276d2c50b7a608cbb694f9053e576218fc001002a13cc90a8021047613b42dc86db0d1e0c7c71588d70fda13e44eb80a11372241c47482730ba656ec1c1980f2caa238a18fc01509da1a3c2dc823b004213cc90a85d50b5626e446b82a709f222f4bd582db0002005447f856f063e19bc6bc86b715c21d0c72982571fb913b6279921505b600042768e269057247c19444ed802a13cc52798430f065eac49784ec8d6f13dc27f817b02f2341c70244ed9e7a13b48d645c19056142a279c00105b625d48d0800f291e16f400a823b004213cc35b86db0d1e0c4c46b87ed13ae26e42e088e904e6174cadd980f2caa2604b1c897302851ade279800105b625d48d08011291e16f401080153086293c19189d70f06093c37d892f05721adc135846e93af1e0c12783b32e760ae2279c00105b625d400a92e109e60c4c48644f380020b6c4ba84f325c125d6bb689750c7b38ac6be863d0512376412a8e9692eb0a7c46b49738c320de24afc6b7300523deb5491ac8c7b094412b82871bb51246a1682b885f7037c47c42db92be0b6c00a863d0b720bec93991a1242a0c4c007801112d628c42489823305e17c413985d10ba6603c705449193721a3c139980f092236f40a142fb8c7a16e400088f70c7a16e400082fb184e17cc7e485d51f690bee31e801512be0c7c3328ccf004223a417d80a1065e25d217dc2fb000218f4010801512be0c7c33288e905c60b6c82d89db05f6179431e80150d2a1b9c667895f0b72008416d97ab049e275c15c8ff5117a0a9c71742fb800218f436d86e7004200544af831f0cca23a450385e50d2a333c2dc82db08165d0c2df89731f165eac17d853515c118f64af8015065248544b591a1001e16f40108a2b0bee375c2f998430d6e09c43c1863c9457257c00a83290b7a49cc515898c94633b7485d8289219928ae4af801506524684007921512d60cbc008927305b61e0c56186fb0d7228da500c26b0571279e2dc85f093c70a9c47a82b893b73ed40a184b11e45275e0a1856f15c2279c500827b20c126ee47489b98c0e25d630584f892e73ccc330496b994634fc772495fa91e1b3a48fc0452e31246e66797ab11ff5a34ab08119022e13249a846cfa1b242f4345c2851f91161e022858701210b6e16d868b242a1b3a345d48f05b70b6c4b98379050a278a342c11f05b90b6e27f85070002005416d8a3f2c0e1a1468b868b0b7223de96297428d0b1864342468b8e820c84342811b23ca1a2a47ac2b10697583c20d42db89fe141400082db11ea0d2c6138a312b7523d627f84f70a0a610c527834b1456337a1a5c001069600340228c350d1653e4715434b8bca0b6c27f8001002a5eaca6d814b06964f147158ec111c71864b1c48c58142034a413c04d2f1d207e14f91ac8fd749cc3ccc5bd13191b3e50783790512278a361c3d5018a0142351c29f09cd1a2e7ba8cd5304d1a1671590c31fa2139c14f827720c5161e08481051a910de650c944e869755840a58019103e093217dd4c5091e004400f801906963cf2171cfd11c56430c13b90630c0e231216dc0150477) (ReplayFast.packedGroup 6 0x567a0ddc1bb0a2a0002353c6b718011a8e67d8ea1161e0d845a846979dce419414090ee864b01d411dc7772715085e8608ee30512438a0ffc20b040a29420ddc8bf23420044007948f0bd208bc90a8217000210342f186530ca20adc01088130a2258a41599871076607fc0f481eb127216ac19281bb0bc617a415b80210b560ecc0f481ff0d8219cca6a88a324d61d74943853f047506ee4fd94930c1606ecc0990ce864b00842d5846908c614a434b899b0a7e281c1c7867304771a9c19286cb04761a8c5c8839918291a8e1ae91d3180d0c9619286a306ca0d6411d8cb507322eba351d1d30d45204e40992a091b70e941cd8b80847708ec4f7823b02ea33f20b1c1631cf6332245fc21700021444b148653056e566c46088bf2e86058a460c0d11a8d22fe0008511081a194c1d985e30bd219440f58939117e266cbb648bf887e0b7c2f185e9004200042888651081a194c10b83b303d624e42d581ed254207fcacd82b307fa02c447f83290ce65354451926b0eba14fc22e86a709a2292413082b72e861b2c45f88c111b60a14b4b48db91b63ddc0ba8e6291b7530c80484a51e5d23065f38a872cd630c245fcd692986384c0ba8f248d6f0e945be42178d6e4854329865105660004288948f0bd210342f183b303d624e44b582b7004216ac1d981e930e25dd411780012926266c3058a4b3026134453e8f590ae6085c6148143157601d472347d58a7e34a235bc0010a2200042068653076619440f589392b360accb1485e9056e333c3ea86a112a252248678b55291223f435b47d5856e333c068843f07fa0b7cba187d5117e3f1c14290cc917f530c7e447d59f8a530c85d471789d60002320d4ff09fe13f45a8463d83e207cc03745ef9266122a276c65f29a9058e0b18cc8898b13f441240bb898a02ec05c8a74898b2ef405a8aba89570d6c59043f98c161c5a189c1c901a10bee08f82d884773d0474582811ed5049e10f89b9120e17ba03ec3bf1246190202ace9103f90006000927307f1005649185aa8003005402a866d000216c4000801500aa19b490a867480ab13b417d8001002a1fac02a8cd904761314a47807d220a3c6450c8f930352049a03ec63d28b5015600a800105f613b43f5921500fa3ebc02a831321f20a145234313a42a584a02ac055087e3dea02ac4ab05be530c02a900c80fb0c4c7f5405591ae0a5433a84ab05be00c4a6185af1fb63e94430805500fa20cc07b879d00fe5eac95787d48fd7437c3f588c11dc11fae90a91fd1f991f462dd92c48e6302ec05c8a6a8c7b283c14489e48abb01ac39e89c289db0bec2fb87eb07f1131626284ed051239f412a904a89db394412a902c898b37ac12a8eb687f300047ff915b050a43e2189c7d122650bee31e8001002a0c4c17d927319b10c4e33685b085f70c4c00a8021117e17842f6863d0f02000466c91a1291e003446d82fb051a0fe435c86fb137216c217dcabf0bda13b42ae84c504aa0bec57844ed804222fc2cf85e70bc217b44cd8b3709da283a31ec313002a48540008675242a008445f8781137218f217dce8913d605d41408f44837706ec17d8c2d0a370d7460243138002146c90a85bd062617d41598d510b610c4e000851b242a0c4c2d8c5b10e62420c13e91048e630a2414090688b633b1478c827f1dd5157673e8deb050238d2262d01920960a0475b43138002146c46d851b24e6106c8d0800f291e194432982b700020054159959b04e2524c16384c51b4613642ae83eb0626433c39885b091b7485477090df11830a2485f451b8002005428d866d1d4e1ad428d46758cea34d4142827b20d119d633a900c8d6b0adc3c282b32b363fd49b6451b8002336428d97910d691f5650c828512dd1ad600a80010a360adc3c290d509560acc328959b01620ecc0f686b5051a11ec5f18a81183659ac7ff827721f11ad67fa85d32a1e17d4bee85b911b516c6b7086b48a37000400a90d5056e194c3ea851b0002336228dd59b00920ff401082df1fea02440688fff22b6146c13d85b11e8a406471a817512f11f56000801521aa12ac3ea88c119b1236e9a883289183194c31e47d58836178c2f486510ca60adc01080010cbe16ac3ea8cd92b3603447fa88db07f51f560008cd908360fcc2f182b7004217a432986510002197c2d58673002a566c1fe82df01a210fc5fd851b11464a4c39f875d03fe14fc35386cb12de2864a6187d1850a43aa365c14323a62bfa276c2b70f0a0accacd8b5508c63c72192cdf902850bee0dd836505c70d6465d41bb85f62d42000c3252342003400081bb05664db20ddc2e3147e000419291a10022523c90a85bd24e60b8cb1484ed0376241467185e308361b2c4b58731872237e456146cb8ca2194c010895d09b235aa360c59f06460ecc16e81e927611a5e294873b147906ee32886532342003ca4792150b7a49cc01081bb0bea106c1f589fb0d2e16ac305899b122e53fc26c89e88d2f00842cf86bd149609ca276c0010ca2194c192948f242a16f417182b70042005433983130cbe1a5c4b584ed30e20eccc3281ff03d607b45b792b90c9e16ac35186cb05f61d749e381430a7e474a17dc6b506b6295c5918b2d05f62b5235aca53159e2c04a108af48d472cd47848ee88d2f0004192801505c61a5c0ddc6532342003c90a92730bc6)) (q (ReplayFast.packedGroup 6 0x2e425f7d2c7169514ce05585331cb909d60548e5d0c1609d25f6d56b13f2167c17d4ac995924942577c4132f210b6657782d897cb545c867856e97c741fc13d900495db4cd45764671adae19c25ecc2891c25282637685f68a6714cc21d49218b1a24821c0c0a9023e0e045044a25854e28925e8c0a9070254347c74baf917613a25c0c11f17010aae15583be859f46dc16742ef85de0c9a5c6c277050a41d248fc91f05d20c0c71f4b8b806252f25c0c2fb2d5a26c257dcafb0d4d28e62e98a388f1b16cc3c64b758aee17da4eed16f22e21c9488142cf859e16aa4edc61d05210bbe0fe811f13b904a61778fbf13b63f5a076c1f7025203b25b7cf3b260d0d2e9b7834a968b2d54bb643498692364a5a1d209067e603a59fc653140d2cf6333891686930d2491445838ee6160a59dc1ff2a952cd667c972496572cac13e828920aa263c83a4b2b9656263c6818efe96573aec13f8ed6964f3c447c281a921f92c7e742844d1d05112e7318e590896379258bc43f0ae5234ea0288d2961b03440e389d096170fac7ae4ab59d463c4c1838e8e819700840148ab501952bee1cf83a117252be63808d58917b0e7c45e4aef873e0e4c5c04aed881211da24bc4971e551cae3b7872a95c334f4a50853c957b10242744ab7956e32442a98c96956f15442ab8ca493131de449440078f36001c03f449d9312127255ac8af025116961b185a4895313ac2544aa58232601a4eec0a91bcd03c60788aa48553019415442ad8c0e0ab2224c53f0891273e11089ce843b08744ee451d86ba14721f8c59107e12aa6101931a8f9f0ee43e74a498eca29222a4c20d0a9128162828a0488a7011422948df8146237a379c2f30de518965ec951a8c47188c31288709503151c62742d19eba11dc16880ec885b0fbc21649e993d2164494b46bf85961afc1a687ed24dd0fbe1f78a30934707fc8c3418386ca060a304c609134526de0f881f7136d1e066dd84a304fa1e0253ec2a30571296e5cf83a51949293e370917a949b02d4525c3a51dd9020e0418e1689bf137c0fe4a4785ee0efa16ccb7d07322fba091c2d905ae048c94342ad855a59ea304cd671ab913162628609162529162a18b7493e3047c16a497980ea4e4a439c87313e25a0c79641ff841207fa278cb1d09e232a231dcf6521f2393c0bb846f12f10fb61f6863b08e926cea1896ae92f33f5c72790ff12f240aa439cf6713663f6a0d7c8732369020e0d78082947b3e448b884a722c927a6a90819913d10aa6154824692f316d44bc4a3b823a26f2518c0ed08f528ae6dc8ffe885b00a4076842c93731ab44dc4a198e260e320d7c1ad035e3a3a177c2ef06020ba47a74a1380ea4472507cbd11ac922de10788b685db0bb47b290ff05e6424a4fdcc570ab62e42245c48b07211b4e3bb86d282b7123c0ad832693df24c4a7649eb838a0b6a4f4d2972a4216644d442ed85d63d3c18290aa85d70bac1768f8693cb07cc0f681ca93c724c40a7876d02360d3a4d3c33d067e269c72e81fc93b70bac79448dd8eee1dcc3bc8d2081db03b446e49d79cea094c82349c38c52189c5f248f991f25ba20e2c1c5037e07f24dcc7752bce2d2a4dbc0af0e7926d619388bf072126ae8ac915d096a44824d3c1fd070a3e3a4cec76d069d266e39e81a5005213a403381fc82b724cc94b40898112056a471cb1f00ea2aa224ecca50a8a327a044c089093a12d4471449d8112127489a49898a82154c65649819676307403a8ab492ff477451f415b9cee056c89c849722d9222e4458f6892eb066429b49738e1625a22eed60f049228bc2ec85dd03e207cc74884e892d725ac337496fa4d25e824b5d517242d24e61248a2f1abe15e248fce2105da383a113cb7f17162e341138b8092370b5cb568968920f5ab44e048f99cce5baa47ac8f511f20bb4b2348f9a1660ba480748f5a20e42541788fda91c7127c89448bf933a527245ecfdd1e4a06ac74e446f936a3d4480283051e5101560b386c500aa51121c1c0a913550bde305838305ee11ba29ec8bd0a79128e251888794263be4780482b8346603c1668d5a8ff3082c47c4781a0e641ec83f4731814a262238bc27b1e851b8600895f48d9724d49a8451b823624da0f3cc2d0a362bca0e6c7f90ffa1edc0f38181031207322f3d155094a3e122f0c4d112c10fe61c183f88ae3603c2b5450f8e622e1405a8a828793352c69b42178f0200844d389368377439c87a844321f900ee0dd80010bda085cc3881bb0f02194401080010dc2269c01d8153077e0acc137976d03761e0432882b70042000437089a70076179c2f08575076607b4376896902a60b841df88bd0e2e02c406883c90ade118450388871266262c5cf8c9f194a32042a383a52ddd00ee01d81bb0ca2008400086e10f020efc2f385e1117a15d437697ab0d96143c8d0948f0022354c2b888a112ba262c6148cb906b2050a409c20b031d143e0dd80010d96194401086e1134e1e041df82b304de5db210bd6290a1d00ee0dd86510042000437089a70f020efc159826f0076054c61a81bb0ca2000401d8153198a254201dc1bb00025eac36581bb0bce00842f086510f02000437083bf117a15d440985710076085a409c5e7004217843c086e1077e22f42ba8d528d975eac376921510551b060e4937889df13bcaa846b799d2) (q (ReplayFast.packedGroup 6 0x6c1f744878b4e121a17bc75705ed2e966598ba4831f154c0c749b18eca26c24fed55513f91fce03287f28337066c6d74e0b99f23602465ccf91195365e20894a68d7f00843be8d968443088435f49e389d6382a168c22105a1004e00989e28bc3178451b4e7d8dda13b22f3c4510bcd39ee0f48e9087e3169c1f843ef801a0fba50cc0211431121e2cc848685ef1d8417b482ba66620aa1c5c0210715049e2dc8126831f082427f818e9cef1cc41384e67936e50d272ec26307324dda17ac2f529852f8e5f191629cb300bc01b8dfe9c8b0664214846113521194c06934e9c7f0ad451e4e3b8826000259fcf9b1eda0a2474a9215050a3cc2124c5d50491181659f860484930db41244e35929e15dc0004e2f820e023a44cc6331131121e35e84868a731d8429c95c09c4b4a2c0004a4580760ae2493c9270aae2912711c1c90e8128865108b01181e0d7462b4a219c4628845bd4e2386ca0d6c59641d58eb21d7c3b281d49c3733e479d4e17822238460d684b707a300e40a0927507a1383e879907704ee3fca702d59f16c2072a24bc497200d380e05282ad196615da23ac475055a11da6fed12d2276129c7bb4dfb85463ec226fc4df077d37d62d986888cd3317411c8c78893719a424d4de79bce0a1c1428eb09bcf40c41418eb89bb7436476f90bd21b63d6ca7590d29b7f1544bb54dbd9b7a59d45be4dbd82625ae26dcc2012d5532f62de895a8af31d7c3ac8579197926c63ac833f136136d63c1836d1ef936ce32c957a9b43008434a8da09b631a546d4c77b1b4d140e06e87770a0601e46d44da391761382134c01f001e09a44cc4d99861608b24c9c4bb132535e62dc94be9aef0cec15891ac9aeb0bfc4a5406399f210440314d6b99f210440474d698df2528a5b1c40516c5359e1d781fc949f0b7ca76832d865a293a6add0b91ab63f0c142909a9acb33e48e74d5fa4e600ea6aec4130429356e84d92151db20a2485c4d5982ee12c420289549aa716f42e9840d2a25354667c808e9a9f485c7a54d4b932e3cf21e0ce8d003e25720eac3bf078247b40ea4d49838a1d0269fc7592d1d34e60108ec69a6f1cdc39a8695124617c2694c02111561da200ac7370e6a197c00a448bacaa122a618ce091e9a094c79c4c2783e6064c2ce4c1b80ee2a0a592c5bb12b51d0e7f28b8d0e8609dc142844120f10bc68198fa105e2407a552c20b231928e6b058aca934f07cc0cb8c268937269c17d4497893612c424b449b9fd2126c793478b91261e2a484c107121127f6abe80008ee314946cf41e38ee61dc40f1946e936f21a40f0933c90bb196c08889fc8f83055c1aa866a8bbb4f2c0f1c1e103ba078ca0e45d786da6072269ce75097637fa20ac779265e3712173c77524d254da0a5c7772f95046602582110296255a08bccf90096008408b8211023202f44cf41198096008408b884f07620ac410882b70f8204640a783690bba175c2fb4119809628e408bc2b1028a047408d8d7106e21be469440af822e02bc08c810502970b9c0a641199a0e045e08b88ff082a045c010831705620c341b7804b04221444ab0814b0e7a107c08c8c1a882b0dbc48282110096045c0a5841f020a2a9208bc021062e0ac4186836f015e012c0a281171b1a02f40de892b25121cf4bb285110ce9045e1b7811710ba145208bc90519b102be08b836f062e34dc0e4890519b234dc0258117028a30c41b7831703920084427851109a61cf428a81bf05620c6c18680af0efe061ca1285690e7633dc1378b25136d02be15880af1b02105469c8462815f15c469c80af04de53ca69cc0ad2ed934de0259701022e0ac418695612512045c47f83172ed934d63bc96089a53012ca4191dd06e24f140a74aa5a352336208bc04b04222a940a69575029e072420f8117056246a460dcc1b2ed934960e488fe9a0f012c1088956870f25241c382750c0e5732681c2110042267a51cc36f029d0fde65983be809700fc022804b001e003468383f70562084415b8a3907d65db41388d0330450fde15883f719665db21fbc3b10422494c1fb40d58a52118c06a83be9a0f0114158804b001e0adc6838d219bae09c4bb64d07807e0114158800f056e013420d86f9304609c4025976c9a0709c43058c0499fb36d466b4cfb86de093a67cc1072baa351a03eca0700f933beaea832899d3600451f4b45968a118a66fc021005133761af9440888f449488c844722451136226914899b7465407e4cd5811e0002162c2f30589332614f866d18f933162b481d281db07cc0764cbd8686092265dd18b145e07c40404cb7a506119a155c343055532d606388fe9967182c1384ca7a3064a144a44147841a07440a28147186106ae0d58e931bf906ae7b38eeb0356440a651c7512be525ce3bd96b512e6277a5f6c9f105f6065c3878bed071d327e0cb9488992f14441f9851498ff117c3a04c7b8142317a508c0c70045175e1f98a108047083401144738bae11ca035c06b02d131dec12961697a30cf45e84c699e96059c5e8cbd103f9284639e96e48f173e3c1a7466789a628421fcc66907f20efa2edc3b900ae1e2a26cc4d90bb6199c3634c4b8dda30d6c178c988ae350942b84c319b620712613cb61055d306eb3d91f512913026a6f873509f130162f297310aed112eba68fe6888b11142254a819502) (ReplayFast.packedGroup 6 0x50c1188b55001a10bc0d3856f051a10a41fd442f8f1a05dc8348eeb050244121e5c07d08160c6432689f30bda354c2de95d505560c2c18b82df04360da4159921308d2118c217839116aa0f2a217c785141a136442289e50ca239ea1e5c40b08c611a44f985ed07fa174c21f842f1ab61f5408881a907963c6a217c3fd0b6228fc146856f034e2caa019c033085d1f566ad811112a644ec1448f008c9b01f42e985bd090f0dbc2f8407d8b7a484c939807c885f00b401c8de4835705647a440ab9af6440203ec1ab04360c5c18c830b0b7a02ac03e836f0a2a27cc2f1851108d2118c14688450add0a3621784870b5506ae18b82ab2baa02ac03e836f056e0d4420d8369108a0a340d58ba917722b5c41a943c8357211415b87d519c606ac326853f11c62ae43578b3a8fab5cf45788c03184a06ac35787d48c9b39440d48dea8a5319341c8407d86de16f42f885d12baa118c118800f10220ac41089253076214a403e4845841e072a408c3b10572248ca1685288b330a4c44e963287973c041e58df08a57377c1448e3c879705dc1e544a18b5a16cc87740ab894202ac23144a183e616f4aea84a10b32167c69d847b0c665fdc2f886f9083512862de81f30436373c23184690a5654f459a42b59c7e0ad425c84a122d114be2568a0b095212dc8b84193832614bc408908c847b16cc088865b0479021e67c80868c27186c3098a1d10e11e3672b8e4d131e38e200ec78d003920d65c18a6e8e5f27842648b0c8dd70ebc92980d28d8f1bac90946a786564b821edc5bd009e104c1ed42ab862e0aac7c246718b5a1a24978889e83eb0ee40fa464bafb621c2155c3171eca485418b82891d1d0926726827f1c61089e7038e3d1d0a263c73140d383b600841588211056e034c1778cf91bae09241a440d3856e32f410882b107620084113960f01a60adcbb681070792383c2008b251a15089e15b8227103e32cc1554249844e09c2069c2ef01a6076c15882b70c9609242fb464b856e351c08380bf069232cc3388b7485df24ec4d640d383b60ac415b80d305de041c2fb8dd706da55ac8d6834885df0adc01082b104225db411386a681a70adc069897b07620ac4aaa873b219e09bc90a8b3481a7076c158821101a6003c00f95ff1a06027c8d0864a81a7034c363921504220ac406986c705de1dacbec46c783b60ac410882b71a42192e08384c924520d061a08a2e81a7192c06982b1056e34cc353cdd704e1034e363804701a5192e0f981f1056208444498193129234cc32586a70d8f33e456346a780420ac4083822d1b1a0da465596e48c97069c93995552352529c0118d990d4d076e0ed92150c951a9e7c290a9224a263c8b1464b842233e415881db05df2cd44ff8c7d02162b1c18580e32511089e007801f2bfe02844cf41db8c96089c4228835015e00841d882b104220adc35381db06de0da44838d47020a5a74ab58457014203142cb858f077e1b1c5fd873d05dd076e39781da8d4f0ec41588211056e0b7c42781291cda20540738bd105f5192e1138845106a02bc15b8f7121fa3e14801830103b702bc7c290fd0562270c13082110ef2192c444887f10d648ec35381db24be14fc6538c9f039d076e0ed820905362ba2353c9c30ef2192c444886b0d4e5d441b7925f1bf606b49c44845906a0ac415b8845044e3152422c2b7186e09845f493bf0ffa21ac57e818f188120d60578351056e5db40828107106a3604113884515fa2e3c6208c55074a5882422c8451a6618645c98c4502661c5a422cb010c3234ca41ac2b7044e3dc46994227815e0ec415882111d164a7c39f81e5278e1c24137976d020a041c6cf892b106a380448e85492ec635c4b7d8226906b0ac41d88e8b0e7e0794137976d0e12084494f81051b3e041c9e38845004235fc05f80c51ae220d44cd82269d1721141d882b71bef1cd45ab484580420ec415882110e765ad43a090cf04de5db40828771108a325405e80c3118635c439e8226908b0ac41d8873b219e09bcbb6892b1a7e008405f80c51ae2089c39e840d09d1089e275976d015e0ec4158851106de0db437889730e82433c46894ed108a14fc5fb8aeb018e1c5c0998226908b04a44224d718cea24ac1d882b7120a00844558b5713bd20d610881050242047c1d882b70562031401086f10a221cf46b883710d3234dc01093c72fea20d2495c2b71bee5db408383c9020a02bc1d882b104220adc33a973d06de0db45c086ef12561c5c0bb8aea9d1305dc38b4e5983ba21943df97149a6734cc80147179f0a1c5c7944e1f9cb23ca40168e18909f23e423780210236012c4278d0684b354dc43388970a0e1ddcaeb86af04b250f26fdc9c32c612f6691d880b237d273e6ec8bd91c3d24ae0a98d0729d9046608c80b6837f0b7c1b880210562012c6fd8119037e24c43b6892b139e06fc01082df06e237ec8d48e7fa5125db26fdc0bd037a371e3b684c8866b055c11c80dd00ea1a943d1879f101e48ec19a875105392456362875c906b1eec39f40379b8e20d400780111229001e01b89bf290a001c3ec4db38222196ca974daf8ace19ba5b1c1f103d607dc08f833d250e0b52333c113060a52ac8f54659838e199c46144838fae21f43ec8037060e19642418db287e3167c1f849db8c0e37ea018c03116c50fbe1d289da8037)))) (q (q (ReplayFast.packedGroup 6 0xb0c401858b0c02002c04d4057a42a089a005c0570432043c1618805106e002c1f39487012611ac35684391b5621d2087c3ab0d5e21d2073c3b90776026e04d907080b3007413f82df0556009403985ad003a1c94027805909760a344a64059803a064c144805881374454887810f2225016616f831706320aac012801d00e600cc2d68725079648541138d53005a025408883511dfa3514779821b00ae069c42e84a301ce3bd43008231027205cc0b5805910f248b430f40598772196c088821910021e1c02c887103ea264404d87c90b9658f2118c5ad0cb608643d5880103ea26443538eb2844f0a2477d421ba42a00740398025055600cc03e83190e4a16b401682df04360a3442e421b8e4a089c087821b245a2f1c0998b52844f0a24443421b9a7e5ad46c3856c8327007490a82891d7d039e03e83170326211204bc2b715f9025639285ad097206b442e407380e60c648b14073803a0c6490a82891e25014e13f82891d95007618c90ff0556013c02984a105be00cc01290fd21ce196c01681110976114444f867112960f44414882f0e42200443e8991058a520400e83b700e6142404a943880a7014c90a8eee80a7025c03e805307be00cc01295d50556439c4b3840513a6354c87c40538066009403e95d505560b7c0bb813321f20f6c6a990e713a6007632d802d003a264cb7987210e3620a441987b100a5025e03e83df012e180c07392151dcd039e2d680250cb60aac10c82df076e12ec420898f0f561ebc1fe887111221714a4086c927c1025e012865b055600cc01682df06a2039c25d93030756025a073c2ab006600b4012811105be039c0a087ab10020b141b9804f1dce1b1c83240e780fa0aac18c8317097212cc25383df111643ac773906521d2484c50d821b0b1e164407341a989ea461a04bc5ad0cb600b40888219076e12ec6ac894d10824c0c1e887210e361eac3d687af0c2a20042c58891058a1ac4a4088750dae172444a880b1032505a019c0332baa393a019d5d5035200cc13f8e32806706a403e82270b860aac01281112baa0c2c18c831705be025c11885ad0e4a08f44a692150066398211ec1a7043637b2118ce651d062c7c2d78e10812f06a4aea83190462485404b4231835201f411385c3004a57541558319062e0b7c32d85ad0e4a08c44468689096612ec7048e5f067208f43639213143645fc2c780e781ce1962118c1a900fa089c2e180252baa0aac40082c506e61b1c19c8725073225320d4c07d044e170c01295d505560c647428e551cc608c471b81a9129a210439387ab0f5a3a044008849105e0b148f183730d8e1114a7d810f0a2e121473c42318632575474282ab00fa089c2e18e630976009432d8e5505be0dd4162880510021ebc4468841074a37d2113c02500fa5754155831907fa08c47428e55044e38dc1ba82c5100a20c44c983df1cc5089eaea82311caa0ff403e82ab06160c6418b81a907be089a0d4c1a70352086c6f7423180fa0f7c18c95d50462395c012865b07fa01f4155830b05be39343c6803910da09240d38e530e3215ca118c3fd004a01f4aea82ab05be08c432d8725049248541ef833985123792124c0390976007211ec21b049108c6aea83191ce9086e02388c4812f0a246f84025abaa0c2c0128e39242a14aa012c30b004a01f41fe85c3012e427485384011aa6428204bc4052139009603e83df012e0094185908f242a086a04bc2ab005a0c2c18c8d5b004a16b42de807d2baa0b7c1a884bb079e20bc42c8097046208f46a985d3212a05dc6ac850b034e1b242f885f513e636742b99096847b360c25d802d0b5a0f3c4148789078e424402b920307ca521c80f862b0b12172cb79801d0d921c8438d863110ea13ac20d423185560c2c18c8d5b097600b401285ad079e20a404b878905be1c9400e85890462521c14492151da108c616f82ab06160c646ad8025005a16b46a990a71ab20c2c18c8d5b055612ec01285ad079e0b7c90a823c812f0c2c155802d012e0b7c18c8d5b004a16b46ac8177257612ec1e788330f6222d4086909309860c2c18c8d5b055612ec01282df0e4a06a400e8655242a4a4476a40978556025c11881a90616485476942318616424a087c52329f5025e26182ab005a009418583191ab60b7c04b88572129025e2d684bb1446043c4aa83cf10661ec48ef88230e4a5cfc00e94610cae214440d827f06fe0e9a012c30b0632356c03e95d505560c5c16f8351213238f46c8802d012e42c41ed8d530df2427c59890a30b6612ec1e78057105220cc3c487b107f60ce426191a10022011c76b82311a3242b40128741216a074c393844f178d00960129291167a60ba1fdc4bb0b12172c2e396f3003a1dbc38f8874812f0c2c03e809707be427a04bc30b0632356c2d982ab2baa0c2c71e82df1ab24854118404f809e01f48d54053931e259c1008801058a062c4c88111043200e41db88b507f60df42cc8053012e1e1a1fdc79310390f2e2598177005a36ca11ec82f10fa20cc3d88829100206a47898ed3097608f2146c7250cb61a24446880107320b12118d09903523b5a019c4b900660b7c391885d211e086e1448ece80fb01f42de85d304360dbc2fa421b8b7a484c03e840b08c611a418b83191aa60f2c657864d13e60ff42e985bd2baa0aac185821b0566) (ReplayFast.packedGroup 6 0x322a24fc0210c5d121615196be890733e400044758dde613a235cb1b0d6d113e27c8d8a889b046c4d841f5895212b429781f51f21111624d94ec888316e432f85aa885f16d424143fbaf7e532401094d50b723264ba4801485c717b432040e381c60d9425540e385c62d4203eccf901c601f4b848ac707f6051e0a3884481c701f410682b706a20ac4000810b24a65c2456380e30eaa067c1a694a330461d64045859b087248b4351407d804208341a88105018602f4000807d085e1db4b148eaf033e00a4289806e885f485403e8d7d06a2031c15b8f61016e093c1588a210eae608cab58e2b073650c430e861919990fee1a8824f02c50876b5d8c930c3a32c203ec351000202f406180c7020a083415b91a10baa08740cb88cf00fa0ca41f3c5b90dda17c203ec2b706a202dc12782b10eb260bc7c7807c87bf224c7c7435f832e073a0dac3fb160e0f9c0da835f07be2f9c1ac859318c50d7e1af8c7487cb0aec486435f87f60d7c1f28b9886bf2c1c1f397ab18ba0d7c5f343e5960e012c54993a910d21e941f243fb80962a4c58383fb18ce01dc282808f1ce20fec02583e718ce2a4c583807703c631d428284052f4231c40478207036a10bc63193d70f721e9492b8c6d027a2262217c36d1c85101603b820710ce21a43db87a5030a078419c43fb87ce012cc3443e7960e012c54983fb10ce1edc1f3807517cd0feea9b8c7287f3228c6ca43e787ce31cc0258a930eee141c2ee944087cf2c1c1f38c7287ef5e043a88b4a87cf0d945f343e5a5ba2f9a1efc04b05710cfe8d08328837f33e43614141855a2ef2025c14102a605041588c5d17ce08940258c73056e050c1b181bf186a3f4c33d8c75309e2e640a681311e4506fe67c804b056e08440df9823067e042c9779728867f0ac40a08c5d009631cc5f3822519f206fc15b8c351fc219ec63a9823305e0dc41088143020a55ac6838f6529da04c419f8d7716c61e2c5cc41bf809605041b882b118ba0e7c1c983a11732319463a81bf032e5094011833d0991012e67c804b02560ac41ef814118ba08441278333004604141168bed0dde53b2025c3df05622f9c0a0824f0666012c987822d0045012e0a082b118ba08940da8f29295e24c4683804b115e04142a78e7e87bf05041588c5d02860c5c5cc43db829a0f461cf8f64877b0e546db4141828233ec1de43c58c325d9a0a0c1430a0e0ac45f38365056e31c410886c9036a082420a831918da319c0748cf9021631ec1e883c50c4226e4b908c6f028231aa1e2c0e9056e31c43ba847b19ee0f841e28c6e87a30adc1588c710c3231d40c38f612fde002c1e7c40d0ce90ef61588c7282c31ae431f926107d646e40b0896130290eeeabb8d46856b0eec15a8fad167d0eee15a8a3d167e127c7c4423b94e22f1411d8bba806b06f46c281c30069087e10f89ba877318942a385550ab634421dbc2bb0ce60eae0958248874f4c3c00583b283eb12dc0fa437fa5220ddeb56893286eb567c65b4339840e4e7a193c75f10190c8e10096408137026c191809b05460c9a191c6f5061a15dc28d870b061a046c4d886f70a362d0c1fc409b861a046c4d883af01360ec4191409b867a2f4439892ef0542026c3299822842f194410b4327861a087c701836d075e341c4f88d6d05710c8e8c486f70ca260ba18ccca31ff50c5e0a6839f061704c47b24307855a0b160a68f6485871a4434c85aa855b069c1568b491d862c3a156c13102663242155d3150e5906be75e81ae851b12bc2588b3e850711348a5844122bd0926193800b064508f60059346846350b45aa8474844f16ec8bb421b87fa354210cd4f9053e005c2bc83f683eb12d459f41938b76174c20585f282e705cc0c98fe1050e44320c9c2830512404a0b9cead1e3e0a14778405380a6422413e8f1e82d702d45c7414199f2494c06288cb01d20adc1f58cf70e7a5c3c3b284e9305e5c7a09cccf92e11043e0a484292a11039e005822c81370ab41fb409582862b3c09b8aea800f16d41838006806f116401b40938d5e1b4a03ec5d511ed01ce0308cf92581016602c828504ee3d1a02ccf2f04fe3c8202bc00b24f1013e1d7896c8067002c923402d877a044ca694025956601e403d8a5c803b054c005c07d07be00740059124803b002c2de8073003a0aac019802d004a575416f83c70b6612ec02b804f056e01646d9807700f62a1a02cc2ab004a00740398059100a1ebc1d2884080b3007403985bd00160b7c1558025006600b402b840107fa12ec2d98111058a0e740a087af1122520436485f50ba6450202bc4bb0b665382027c3fd0be617dc2e986f91cd1002e2de802500e6196c00e821905560b7c2d6872500b2190c005888d112220c40278057076e09248f183fd0c22192a02bc025003a0aac039800b111a2004162837713220b7c2de80590c8609fc01985ad0e4a0f2c01680950cb6086403e83510126015c37c85f10b8a184a02bc2df0556009400e8073006616b439283cb00ad024e32186c90eea17c42e9810f0c460ef4073400b85be0aac012801d00e616f402c864304fe00cc2d68725079600b404a865b0222086403e835123d61a2434184bb0d921dd41ef85f70be2608c96283fd0b8a174c0738093001617f4313903d0f9e4442049c5ad06ee17fc379400b81ce16b432d8219021e)) (q (ReplayFast.packedGroup 6 0x2844cc46118ebe113c69f46039a6634bc14294068c031dfc9e3929f03a6276423582ae8bff041c06845fd87c256845af45f38c0e182c2bb45ef8bc6363a2f0ca03257e3ddc259913a87db1944220414ba47620640a5434999f2494a183c30702790bee041813c824f049c37d42ef8c6a18ccb3341fb8a0a1014b12411581920142069c2ef03f60ac40698b5501d231ec08a95ff0dd507ee6a883ed01a603a41588211056e07ec2fb86ef06de0bec1a480af29da2fc45f08aeb0d662ff21a4c0d301d20fb415883490bbb583c2ec847a87db0adc1f643f980420fe22e5c731070e4a222e4cdd52ed9171e7ae84770cc6199407645c388563d722c4c589010d00c601895a4899f3ddc1428f2688671bb4209851487eb133c903924d2d0e52741fa8433105500c6419879d006111162e984448b6b16f4991453b99f24aaa29ac779265215fa270c7110e1a23a2243cc9d162632845fb8a9f0ef213dc4bc4445881a339a20bc3dd1c750fb61b685f686430b7c1b842d19566009460d8af2858b2e8c1624229af825f1a0cec1331639047e16f84450f290426a0090fa812308a40489791082616ec8f09497018e02fc8bb82b7082e102c0249215196a042408280210652092463f811f305e121c9488a3f033a0ee48ac4229af22105c209836f0001024604885bb292e45dc01097910826102c024940504525b440508a4909c2558445f82488453030423e89bd0b3e50bc33792a90491024690a85bb292e31fc8f0917700420b44bc884170826102c0248091018200041b78a3f041e56fc01482292ec60c82114c20f147e000401080b102560c344f481bd12ea265c11482b313f219d2114ca3f00020d44ba282288643000490a824913b219d418680210cda01bc457952a812348542dd949718fe47848bb80212f22105c2058049064206741dc80911c010c86a6d8320833b0fb429b819d0baa18f2243c47d0db21b8cc1143ed8a7614d416d8321891e0922168d2150b765e4420582d12f22102c2dd822707da5c0c24342d180920c848bb82d08b63076c05b4599a1fa1c8c87d4593871e5da22c1c00b2339152ea02866088a33a3c7b784511f090d7e107835e8a5b174c39c4503881a35e2155c5830ee60aaa253d15f0e4a45821e0d04304a23ffa1a6d15122ba129c7c043398002104c01d43198ca60a761a8959a8487070406180bd1b8d01561f580f30c7e015211dc5531691075e3be92248297062c13188fa827b2b6409e81d7177e090c15b8a7102962e120ebc1d7176a04f411d8a71056e2f0c2c9859915b108ee09e859303ae2ed409e820b0632140c5e141d784861e140eb8a71027a1b245c28ad90a0e01d411d863307d65e6cb818b9704ce2eac3629445077e14b41e0426786ca1abca3c81570472538a121cad91786075c538813d09b22e120ebc13d056e2f0c56c86c903ae54dc4338897170a16c4bc041d795b204f4444886b2a6d04f6b938ad9027a2f0c0eb8bc506da2eac0ab835106de1de42a5987a83af2f141278ad914e216d409e8bc315b2075c5d581570ef22e141ac897883af2f14b9381d71b6a00044fe8cf9251633620ebcbc50d76075c1a681eb02aa5c9c09e8bc315b20824b218869110a219c3db8b8504862e5c1588a7100ea33742d18b9a848704f45e18779243d075eb93813d17862b64104964310d222143bc81d714e20ac490f8b9683af5c9c09e8bc315b20824b2188690f4a2e145e286bb0ef224fc03a926924ae03f45cb8bbb016218fc1218267178e15d414f8d650b7a075a09ecad9178a17b45e28339170a0a745dd8633056e29c4105893f176a14142e18583178e04f466a45c38b860adc53888690f4a1724080429d853a2e142e1c2b714e201d456c429d95b22f1419c82b714e2082c92b879f24762e142e18bab0d761e8c3db80df05662e5c316829d277e08dc1319629069a2ec45df8155058e13dc66e8b9a8b870adc2e18a7086730adc5388bc506da2b645d58b8500ea0ce415b8a71041618d43198b9717765ebc9c3925686730adc5388bc5170a2b6403a836d1756082c19c84f70a0a2efc5da86871776495c15b8a710f3e48ec2e1d7af0b8d0ce65e2836d17562b640ab82b714e22e1403a835128821ee43d285c3176a0ce42e4c0dd0b8f0acc5cb45c38bda2f122dac4ff177904f609e894e8a97152c5de45b18ea22f141b28507169516ae0a98fde84cf099c5e1459984120c622c9cad906ca2e12281c20b05662e142818b96891b5754000415f891a49342f7801902be5d3c1a7458baf360ae22c4c05d00be27aa2a7cb0f0c362c62298cc8d0c32322a114c2291516294c4c48a888453082c29893ed04521e946238c5515fa21a427b85828a6330ec57a8c3311d6551a297ccdb218902566de809488a7070c229452b880a15f2201cde908063c0a28dcdef1bb20a146f144d18bc228dc4ae89a909a214c2223c283088d12162428937003e12b408f45138142506a285c2a3077d1426349868d0fda28a227cc66f11b11366105877700ea141c1b2972f286a4f2c3a981e103ba507225cd00524f2449a091c5b9075e0ac4091836d2b89048e18786652bc6048c1b88e2d1ced09de02c8277094a420225acd231a3d12c60008cf9057112b6150826c894716e425144ab89d625fa254d1952f41128e23a95c5309d128662c8a993066) (q (ReplayFast.packedGroup 6 0x23462b984f0026031c0578cc48027023462b8569278e613c3bf87790c86083c15c9225189e004c0ca81970aba33141d385950a3218222cac2a304e61c1c1df455da44a313c15c8569037a180414f80e70a323802009c98303a2073c06480c10aba0a94454801306e115760958351130607f439e8aff12523122046c08d17d60ac454686190aba4eea046c619265a229c60a8889032e21ac0468a8d28ea2bfc29f820924bd0236314808d30b602c429f93b48abb154c62145198a82310a14dc5511885026e15b8a8d013630b4105878505662fac05c80dd27561e7c3d2923b10d20fdc62b9225189e150c2c087490536098413193cf18290fde3b995ea813714641fb855d0b2a14fc04d4595856e18bc546409b832e0acc1af93b5013611b22aec197130650c49d8870f0bdd14661598beb056e2a346218c1504c61464431923b1032210cb6f855d187216544238c5707364dcc8358565189d18be2ca82b30c5e1e1462b8c4306a22bfc482851907ee219c43487b70f4a18d4412966f074204d459f910b261e34940b946358416260c2cd8c0d02ae0604095835f130e092405880c90182117416693ed005203c461c462f98ae310c339869f15fe0c3c18d93ef182a065c23689868b2b1df42b48b1b056649acc24826f2aaa38022aec5530aa2150462b8c2d189e4e6c9b48c39083a4cfc9e08c5305662faa28cc90518862bfc104818f2f42315c629877d0afa15049128c4e896f219c43287b70f7e06040ee81b288af1554b608e590af90fde1a88aff08ae0fdc5c88c25056e2a341038505080a15f4242c5551885115e57f82b716d6023c6128351151a081caaa973d080a078c2be8c570a7e0acc935851b08ae0f221fbc2b716d6309454681e33092315a1f4c16d15fd0c4e0b580fc84b72bf45458077184508a611497c517e108ee0748cf907d64d54327841b266a5c2208cc76b010d009608c8b53047604645a98025169e096c52e82ad8c324eea12dc2b104b604f4579811916a600945a78619160a229c996887f11022cbc91d888f032e0ab45a380e1277e48741308b212a2e0e3c19982c7124e1bf45a88b0f0cf61caa156c25b027a04645a98025169e2c149968b2f032e595c12d813d02322d4c0128b4f160a4cb4597819715e601f4108861921fa43641d08341161e33e4005922884f702f406180e90422545c44990390b2a1db42ae425b82322d4c01293f7169d04665798313075e096c5a885a30231096e08c8025169e1dd418983510efe0da459086af055a0ac4582862917b208e43f0887f112a096c32386d104f619cc45886fd0e750ab6189836916421abc36483510efe00945a78a5d055a48945a68b490c82082c2a08bef11650ab609e831306d22c8435782ad0ce622e45a44313862619cc0128b4f1ec2297408c869516a21904bcc4313b09e0c1e3bf8da6855b1dfc6d38a5d055a2d440128b4f084a1904168d7a110ce21a444b888507ed0ab618382d1027a1a54587814d055a0f42168c2d1165e36a4385847513bd0b461688307af560462168c13d169215540128b4f07324d1452e890b060d04665878af3044a1dfc18982d1089a18941f4813d073e3a7405a811914b90fa610783e8889b40ec3a043e98efe074c1d38d4685a30c4c168877f161e14fc25b83af07d20e7c1c9813d165e1c2ca1292f7089a0efa1f4cb0f0a7e12dc1d7831307d20b443bf848520764c3c8ce8f650e76003c2278697060e27945a4877109764402242cb0f0a7e12dc1d783130efe1464317870b2eda113c24289ee8c5f1dfc39d8519804a37da25bc77f004a2d3cacd8f61027a29741cf934486271dfc0128623096e37dc25b822d05a21dfc5878af3044a34fc8678b2f0d6e0e4c7d58263160a0ac4a678313126e53b225bc22d07d20b443bf8b0f278e079428c8b2f0d6e01141c98d0b1c023d9425b8b488a33188c1d7822d05a21dfc5878af3044a4f1c0f28d87165e1adc5a688df07263eac7008fd504c614645828fd90562520c068976313a10fa6168877f161e0fa43118049075e18bc8d287408c5f012493c91a50e5e07dc24d811f0392293a1f4d27905a21dfc5798b0f2eda0fa4867844f003e24dc98594ec87d349e4112930907d218960e988bd0279113e3bf90cf28061cea1f4c77f0e6a113a168c2d11a8e188c3bf83e92d69188e3bf959b1ec203421f4c761004a2d5a168d03b2d6900961f48b0f15e60894168890f004a0e4c1cf8b2f0c5e04f2012c1530ca20adc0128e131aa25f846b285ed114647c47ed86a3122e04949798cce804b1e1415b802513e617b46c542d187d22c3c3c28b5305a22bcc1d082250bda19440a9869d30ba2d42168c2b705a2023c5a983e9161e188c107813d0746393a311caf316a60fa4587878507660e84112801d1c250fa65a482b714ba0fa45a897ab06de04f47bd8555016a36845a9857314950fa631182b714ba1ddc31283e906a20da45798b210d5e1ba459b95490eee082c2bf853f07f118be6c4862b894650921f4c6250eee188c3c282b714ba566c1d9813d03da0acc2aa80b52586219443487bf0f4a59249f68b2f168e5fc45aa83e88c4b0adc52e820b0f0a2d4c2a986252b3604f40688573149918961a883692c0a2c82311c2e30f310f5e20b83d685f7074c17d461581425b4228dc51b139e0a1ca854613803e) (ReplayFast.packedGroup 6 0x58640118a8b084a081c620820f0efe489462685410afa101461188690f4a15a49e382b9018630dc9f680b1198a074494283a7032a165430440c3989a3104011858b1226454c2408c46817b080c6e4923709a102be2ad810a812f1474605402380462e3c1e78c55012e1dcc057824f00260ac4a32850705322fa45fe886710c6225c40c93a318260b1cb198c0a815f0f3c62a8023171e0e9404b83512c423102011c3cf18aa025c011824f016e004c15882090a0e02bc05e80c318261c041cd8f071881030e3ac8987276a4604188856519b2144428a866f168a04e455e40bd815e008c04b824f0026141c10480b7079e31546158f7108922be4609898723020c446a340af80460ac45f48097049e004c2838209016e1d5c1e78c55018e02f4061810518563dc422496c315f2218c609923b2bc2098462f93bf186d008e67c80af079e315401082b1076216c45f48a11004603a47b88c7b04f61ed460943cf812e0f3c5fe8c41026a136c5c786a7873e0b1226dc77f309e0ac426d80af01ce16c40828c7b0e2d0f3e0c38f6112160ac426d81db01a6002c08297ef19ee31ecb0d83ce866b0d6419a469d8c4e1de4a054519a9ea14642b546978b72312c69b867085df0b5417789f08707182c1c1469399b2567c33a4085807e021c0428e2e8d1b37cc25d8e208d13256cba143f187aa0fc4b7f468599f215a46bf46838c52012a338c6ed1a7a0f9a1dec4f71b92219c44b87732f4d06be104857f246e0ef20a8c1af1b9d045e08b89e4815b33e4ace829707d62654b2b40a986ba0c8a041d279001e007c0a886710d0602a405680a101064edc2a0855317424cc45d34683a4f2180a338d279001e007c0a88b9f010602fc30a86028ccb007c007821119f2267a32cd5d508d749cc01d8c212341112629f843f0cb25234c27877f041e4f1c32d846b006a07440ca8e8d08924c243a0446b8a7e1964a46984f0cb64f1c3bf843f03a6237c3a0929f0cca11d4aaa846b2936241433a4665a78e1d0494f90e52aaa11ac3a1466186c6004a32dc20f03321e4401a81ce8cb310fc6aa46578e2638d22ccc429052d136e7b082110692076a268c55b016a220a1ecc69f1ab50a6e1768d9908dd02962cc90fe811345747ff830321f100d601a86ef0386011401a97ab12ae04142689483029e4f1490a9575121a195c0e4808903860114bd58957242a06f44138a19014902261a88089028606ac47c8486806b01142688021039206f40e1829b29060c6c01a80bd0182028c49a89e909b6047648485e919c60f64bc98e711356260201ac0450536520c18d811d0cae134401081bd038600d43f485e90bed0a6e32b85f70536070c0de89090636002c26880210bd200d405086028537070c02289570cb6041426883710956070c0228957242a24c432b95750042072432c93c70536267232dc371038606f40228957126255d401081c9281e267415287548cb31a7c47a849d22b1195e90a80452aea06f415989f90c05193e67186748bd3024420d44d18df2134428844e98df21452268c04509a2008439e80a12352180a268c04509d2520c26897ab0a2913460de84c90042070c0fe804509d2047407581c905720ec42f186510bd21342274c045037a55d40e181fd23521934274875f071a029605286028c9b1be427ac40d0a290bce00f8a3a835313d4a1f92c703510bae17582f31ec9192e36f91ec8c7b0324075463586ba374a317c45f29350c9e3ab8326868307c41a044858eae1212215c1f1085514ce5038532820f041c94543f18d7a0fc2309c00f0c2512b62f68d50814b029425645038ba6140a308c01d091918062de92c488a719444ed438183e60e0200dc01900350bbe15b82ee869f495418d814d100e1bc428892f309460dc40b3834f0efe4894a3f94452fd224843f984532ed90e1e0f483868abb15947224519b0122b82242c7610ee100562dc80148857065461342cf80420b3a1f4cc0919310e060f4838085370a9415c428b81a6023a04dc083114204f2046c6850491004e009808d13f6315c5c8809b18a60adc546810b8ff24ea40ef88f110c9026e0468c5700264fdc5c8408d80262e44242808d18a6004c5c8820501362a3405a824510ca21a43df87a501fe2bfc0ef810a8137026c0468c5300262e44145886f11cd0a2e57f87c70efe084405b81db056233e4074925318f602c4943818902175c54621409b811a34d40098b91040a30540c58c430aaa0e6457f890502664b5a046c2b7151a004c5c88205016a02346168559120a15f443487a505664eac5f5408d856e2a340098b91016a08140468c3901be4fb43d087a50f7e21a404d8c4f1502445c0c6857d0e961f341f481b281371df438485630e7d023615b8a8d0c660acc5f5808d2f7e026c62787090515026e0098b91016a08149d587a510d21e7c42d8e5d1b86305420e870b27a646d2046c2b317d61df431982b7151a004c5c880b51306228c2f483bf0516313c1fc8e5d182a36243088691002a0b1c2158b0b1add004e4c1820f002630b40468c530136186c62b984f05360ac40ed80d301d22bfc5f58cf904123fe408584eb2eca030c05e873d0c9d0a6e0098c2d011a314c30d8a8d05364eea04dc013185a155c30e808d18a6026c1588aff11922faa04dcc5327762a32009c01318a6023604d98708027))))) (q (q (q (ReplayFast.packedGroup 6 0xe64133881904da343cb00920f07ca344a136c29500962b04384826d19fe037c9d28aa884db1c2431f8bff1452009cb03974684cf0a540258ac10f3e4b720a5c1b5309e0b1c9498f6117a633440f48ac104c603741cc80b5029659ac9bb87bd19fe343cb278bff004d096e0c4818b2ca23342123c28d2949070e01a814c837307d402541a194f62df40578c00831f0d44939800125ce1e5419482290a9a0f2430a851a82e7194c1f6414187460c2a05dc0bb003a613a05dc4750176388c6a340bb817611d43bd94e713be1c1cc2183af1c0a180a05dc6f9309d01ee256800080f322ac23a979c804f30a405d8cd700f60d4401382b705660f5c55d81b500f20374552879f0f4a48ec4348025011e1b7401d87490341009e67880bb19ae1de4614807b004a38a467e817304121b74648972f10ca5eac0c7874f111e04f40138cf480f7009461480bb19ae01ec0a08abb01a633e47214141985202ec66b807b01ee023c0a08e730512393a0a0c0bb01ee023c6148cd700f637a47278e7304fe0a147198a1b1c3102ee0a08c29015a0b7c11280bb0372070caae879700665f8431288452eda261ca7a838316c20cbc325844e838705040568c29017608940128abb00ea070c70989cf07920e841c980a119ea332c315844e838706e40568c290176083c0d3802502822aec03a82df07fa08b4939822f235255546e589870b22279466583df07261e347b241b9815a30a47148225004a050455d807505be390c9238fc8828330a40568e29056e02ec0a090d9309e31da0a0c0ad185202ec112821105be05041d0839319ea332c867956f024615c20a0c01d1fad02ee16f813d02820f6a056cc91004a30a4056877f031e0adc1598abb036a06e465c8369058e166c6d08623199604f405d8cf307320d9476d41b980ea099c19a81b8831f33c40128209031e2aec025890b0c521904b97418f99e2009461484d919e65eac6d840ad992200946148cf5031e33c463b80ad1576136496881b999e65eac09e40ad99f633c40258629004a08246148cf30c820d943d989b9082a14d465c8ced19d636740b380ac831f30a415981b5056e2aec06e802500ea1e1467a8c91031e33cc320826719720b1c2cd8ccb017a04f20c7d7ab027a367417186a5232a204a0aac155099905ce67980250c821364104972f0d062aea032c98100ca01ec03c8a5e80cb2a1c03b8af680a7091c03285dc809f013c0298ef0823b415413e8ed6819b30640b9409b86c61faa043c5b90d7e4b12040c28504ed018e15991ac80c3230ca0d404f80a61f92021ca4914862f02020c7971ad6010467c8043245a013c6eb91e700c1013e0218041245a33e4027859f2fc201862488438809f010c0278041245a01842f585e525625db2030c0410086106455f88a1245a33e4c1197e12b9633a421c404f88321842020c041010e018402f8cf9011e0ff40278d6500c601c406686ef010224b489f9043013630ac5418347306613ba066c041010e017467c97e11b9a013c2dc8d6500c60084021982f3046279c3209699186a373c34d847d0ba210e469b8d87298a540a04dc18f0fd5013e020808700be33e4047804f00e6026c6b28063019a020469c892d0fd6456c8ae90f903721c9461740cd99f2026cbf08041010e013c12d8d6500c6608c066811d19f25f840318021024a4d64a02847d01c616f4667411d9aca3c348ad828921f1033606686c1037a070c08e409b809e010467c85832582351c01a80cc809f096c020804319f209b41b4836f305e3734027824905ba065c86785ff0ae6026a136ccef04b701040318cf900e2491c12d827904f650b41d782ef08de324c54d8c5b0c5209b2177d2c124221f144ca89cc84f733e4aae8c8f248e3594031804329da234c6b08cea84f3491c0208d6500c6010c67c80712aba09e4a7688d31ac233c41a38aba84f3324c1a38a9a84db037419b425ba48e35940218cf9004a55743ca8c9109fe5292020c041007a351a0c7c18f010e00f40208f0d1ffe0944821828704f253e483e41b9a08609443088ffe831f0184aea83c082d702846b6826c821709b4bb640c3841e0d7c01a9284812f0bbc4b44023812e2bf462080231816055c0858bfd06aa5512011cafd012e042c5fe8c41031e21943df855300462a2c1d085a50186004c1998b8e8217025c57e8c41021605ac009867927de0b1c609416b8216025c57e8c4100462a2c0c788650f7e5eac1638b8f11b6030a085c09715fa31040118a8b0216004cbd58b8f031e0e9491b80c2826b00d4957410b9816025c57e831d1881030e2af80b50371025e57e8c4118aa025c5c7813300462a2c10396190aaa030c0f4810b026a004c459886710ca1edc3df80a918165944609818b02d65c5209ac097171e31042aa961900462a2c57e82071a52096c2be91950625042e62a8097171e042c57e40c398aa025c5c7877f15fa0ecc06180130b46042e3538bfc81870d4462a8097171e31042aa961915fa04cc0118a8b040e22cc0b584b6812f008c5458afd040e310421296190efe489462685410afa219c43188690f6e213442d87a5018630ac04b8bfd026a19ac3e081e103ba302c9ba8333002619fc9b184c10e9a148204bc02315162bf410396191882083c3bf9225189a15042be88672526168c1b4800b002634d404b40c395fa) (ReplayFast.packedGroup 6 0x39540198fde80f301e402580bb0ef2050cbd58207188a01945fb8c1d0c320e840fd81170a0a0bfcb18874f055501e602580bb0ef25eac0a1807500f2031c02597ab017a321a063c1430ef21e0c14e81fa817b38a49b28225264101e66528ce51c5207ea029cbd702623292025c05317a6043c5b2804b00462b0403a80e5018e345403c8d1300a62f4c05e86730c6903960638d1500f2344c011805317a6012c5608cbf16ca0da41638cd1073a062c38091791a1247a415d837b104221ac14c40c780f22d940638cbf0246008a063c369029501e6011804b1582014c5e9820306de01e468a86951a722d940a58ce1197e1d0428283590a7e14aa03cc04b1582014c0578bd280a72d940638d130f0601e468a805319c2012c5608077053a078a063c0791a2a014c670804b15822d9403b80c703c501e60298ce100962b0405d8d130eee613c1a881fb16c9014e5b2805319fe012c56082070042008c03a92570f3e1e9440c88692a6e344c3c197ab01ca13acb1c80f70b0214fc03c984f11e62054a6f85eb0002198cbbb8da280f35eac650802106da030c03c865b197e334468a83971a1d03de3b9807d1a2903960258ac1040e01d492b87a510d254dc68997ab19421e8c3db8cdd2716055c072836d197d014e029812d1a2a012c560812f19425eac68980f72f36008c8bc8d08825f04b468a877300960ae40258ac12f36008c68480751c524e9a096c04b309211d468982b900962b04bcd942d004634241f08a12817b2d94689804b1582581c05e829919a2219c16387b7197e3fbc1ae832305760eaa08bc20b0dba26dc50240e58ee6039207bc04b05710396c278d1481c31dcc2ab894080a7009c011805300962b043bf80b9244a343c2a18b6523361ddc05d8d1280fb11d469c40538046014c650804b1582009c05c8d1518ee0e84bcb87f10f4e012c5608b6500ea03f2029c02300a65eac689877f0b362d9412c8cbe80a7345401397ab1a261dbc011804b158202e42ab919b16c9012e5b2804b00460384689960700a61ecc65f405396ca08240298cf900fa009c0258295004203943bf859b244a343c2a1918710c6210c9c28cff01d25ffc1218c7b045a3802072cb65041201f40138d1518ee155cb618af910ca334444782c70e663282070c0530f06604401180532f563284112878300fa038468a8c770742566c00e8fde81c332fc02997ab19421e0c025829508ea539c4b989df19a209bca14405380a60d445e9807d004e3d8468a8c770ac20e942b9910880a72f4c03e80270ab20384275821101ca012c07b8cd100a6098408b80e906922bb4a8b856d1c02039c488411780a60984025807d004e2f4c07084eb01ee33442ac8b65040233fc2be886310864e14a8b8d0e80a7012c03e802717a6038427580f719a215645b28201022e58ec65082c7197e014c67f85a1277d014e108829501d20d24029802318f608e4a8b856d2035045e025807d004e03dc6688211052a1ef43e1923b0fde4efc1f78cff1a2a03a41a4870b03ca31ec4d940f784c652c4b27818b07321d143ff40e18422012c14a80e12c0e58e42eb824f004632ec65f836f047228d40a68f3681c32f4c03e80270ab22d9410080e507fa012c07b8a330fd6045c684823b19fe18b4070857d10ce218c3db884308e24f041f08421280a32fc0ab9673030a04bc51a812d0bb60dbc091c2591a25045e5b28bd30402012c0ac81171a260dbc1b68023194228d465f818128225ac208bcb6517a601f4013855904021ddc1de81a91a2a19cc183409b8736098c9d18495052101f604d807d01a63d8203ec09b07c6026c3428bd300fa242c087cca1029a28d41e8407d80fa343c04d82110d0a2f4c2a38b651a26581cc3c88632476043c684811719fe33dc1a48297030e11740d741178046026c02596df277e4c9c6ab8cd104c208dc65f92cf219e048cb14410fb0f2219c44b97888137026c072c0d3049e034c0728b651a2614543f580c786ca008a04dcd15013632845b2820919f201f46878545021e344cb03918710c6216c08b80c702722b1c0a341179a1e34543b98bd30ade0e94a26936101624df2087c09b19f6328204dc77316ca0b7c1d0809b00fa343c37f8545004616947148d13058a008c67c804b018e382cace8cff0c5a15341b68117197e2684684409b96ca0394069810f17a6153468985150135043e5b283311c52008a072cb650a0a338203ec0e516ca012c01082112c72008c03e85650ac62f4c68a8dc910c620649d18cd1021e33fc1068ca11c520cc2087c1a3119633e40a4842901d25644197962d01e221dc0b4407d8422008c5b2820901ca58e44658d0902b2012c14a8cf900422e945208cd100fa33fc087842901d2494c09080f11a5901f602583ad16ca0384b6f87fd1b722f4c063807d03990396011859919fe03942b2856317a634540a0820d96ca012c4778cd1058e603c65f82bb02ae0d646ab82390455050668a8bd316ca32840a6814081cb00840728bd304b633fc0fb8d1500960a5421888ef19a106be5e98b651942053451a8f910a1a344c3bb9465035e34540f28cd083ef1c2493540e5841a382c06388e1285e232c0fb80e508d20fc46c288c707a610245d7425b87d610a49a740fb81ba03ea0a5c14b16ca0a540258ac1309e0b1c949802317a633440f4825b016a)) (q (ReplayFast.packedGroup 6 0x118423482310b090166c0585e3004201642cf817280b3602c2f1843301b6359404685b9093e4ac423083e90cda016419c405b96ba04cc5e6405986a20084046843f00b6016206dd80b081a02f404686ed0b7203dc34b83e70ce2174423084690146036a07bd80b01ee1bb4328865309da00842f181730e0e03ec48a851081f7359401d82b31ae503de37686510ca613b401085e302e61d74383860f011a55549e380e588ba5db206dc021018e228c48b40c7ad32608c15c942d017f361c21e40bd856e140c04686ed0b7202f4209869707ce5a64c11846908c21744bf780bf087a361c69e40bd856e2822046d80b081a008406d808d017a031c2b9856d0e6a1cdc29183b51246110416186331895031e06d80c70dda536469e802102e61a5a063c0db017a56a4c27801d0c0502f6206808d004216e47ae86632ffa2492046c0db017a1a5c06d85b90dda146404680c7082648b406887350e6e248c01081c1094619440b9860f056627e205ec40d01ca02f492084370b91039606d8697018e106420680d10b925554159846a817b036c34b85e300421bb42b380bc80ff40f403f40db81b619c42f180db00421bb405e40db87f2023420986ed0b721dfc1f39699114217442238d8701463a3206cce5b02ea3dba063c2b7011a103420986ed0b725a64c1186972fde228491782830562439490a8fe52ad62e3205ed4d902e502ee9e3875c811f081c07d408d8dda1064206808d011e02ec05e80c71c3e180c1fe85af079a20cc3ce88290fba1a8c16f866d1c4e01f47d180131c323fcc4b18240818f02ec37685b92846180c6a388cf0142011494482b12bc902f605d808f0826019205dc08d06a21064209921524aa0bec34b803b0167332459a408f811a106420983fd1ce6449487e808f2006485492a82fb164e1a5c18c813c811f095c17a408d80b2023485e868b242a0a2476f408d8dda008402d85b907fa10641a792c50d2e0bec90a841300ca312c2d782df061e01f479490011fae385c7df407da98601e61428d9280b7104c32186510ca6178c22085fb2aaa016c032cfe7050a439a02dc5af069e10641fe8e1f079a20b443d805b0e3239f202cc41908260ff437690d9224a00741a790031f0a574441987db00b21944329801d200643f418094c30c0608649144059803a400c2dc92c5245243f4180962680a73784724821506f100b61b4808c804f014c1b780270f0600b402c84eb11e63354712868f13fa087cbb6405980a60dbc016804b004e01e403287792f4221a43d2938b01fa02d402c8bc880cb01c4032850d0001016602580792f4221a43d28143004e014c1b7802d00b206d407e80b517125e6c5db97ad080d016635c862901ba60cc27597112a4e0cdc03a8a0e805b01e4013804b005a06d402c877915ba25ba016c05300f2012c3bc82df0286009c0ff878300b225144a38b89179e2b7403a81592f424e9c9c5886710c621a41ac8bc90f6e214c40c87a5175a18fc0bf810101fa0b1c49781df01b2036c0598bb30dfa00b4a6984cb02221d441bd82892c61016602980790286012c96880b500b2465c03a80651a52311202cc05300f2009c0a1804b0a7e016434a874080b34b445078ec109524b72029c0790286009c025805300b22e7c5e78add02b25e8443387b7171201d466e4059804e050c0ff807900a6012c0a680590262327427b97a110d21e9496e8dbc80b3012c3bc814300b20d441b68929035630f49c88c9c80b3050c7ad805909ee07bc7148c9c80b31de40a197a110ce219443487b70f7e1e9402c80b526e901660ef81e102fe01d407c8bf7036247341ca853f0a8e30444728c3e80a701e40a180270f06012c3bc8053173e2e2403a8e2903f62edc2868059036a05841a38bc880b303743148075066d014e15c805300f2012c3bc8027029a050c3c1802100fa01d4047835103f602ec7b28153073e1ae464380591156142a05dc131016a02ea047c14300f2009c0a6805300fa01d402587790042023c09880b5271a02ee8cb8c870a7e22ac935408f828601d402587791eb6045c7148359190e31e445585091a7101f60a6809507a22fda029c027029a01e40a1804b25a2014c1e88ca480f3009c53a8079158a4fdc025407980f21c2c3b4802714ea05344e483d1153d01e60138a75156201e4558802714ea1a541cc8d39011e01947274079829a272454f83951ec9009e03c8a8700f2012cbd58a9f044a1e0c1998027158a0e8430c85aa804f2aac54f847529ce61244b98027156101e610797ab0286012c10380790ef202f403a854d06660d449d380bb00fa14fc061865b018e11d43a040c7994a330c6868cd31a22162c1c994091a0220843d3925680fb01d412288d5232e219c0f080b10f6e05f409592f700fa3294063839319a502ee025814300f202f42a6835100ea1de410797ab0e3202ec12288d5232e219c0f080b10f6e4e4c0be84eb0256072c8a78dcb0332031c30c804b0286081c3c1985b0e9e18846cd895d060a122424340bb8e321534bd5853f0cb6127430c83a1044a02ea063c0750ef2091446a886724d2078406f87b7036a4d346528d0119ba18fc3438ec0817b012c0a182072f561e0c2a6833317ee02f4622861907424d3498b853f0cb630fa05ecbf7180e11d4a73984912e63044013c02707260af430d90988177) (q (ReplayFast.packedGroup 6 0x41409040ada9da0874699409b852e0d2407480f10242363403584c9126a06940148527018a07d40dc821d015a32045cf809b194902ee04b85ed0176009a065c0970dc61e0c010838b14321c4c0f88387054615da05dc053002a021c37c836d06de025c2f6801d01a634e41c881f5240e02ecc078a19032e15ba05dc6f90bda007469c80db01965f8405d860281b71be465785e1003a0f0c06d828d02ee133a06dc01d0df219d42f9869281a753b490380c78722009a04bc36f06da1be4043801500a61e0c01080d3003a031ca769207075e0e440138d6d012d031e0298015003a034c6a8836f0df2021c11480c70197178465782850d1a0392063c0d306de08a400e8d51004e0f2428d82b30be655aa05dc5f304e5021ea4780872f5623fc6a3408789f6020e0e18d4680a7014c041836f24e60ebc0e1804d2eda021c4ab408381065e4405d4083818e014c1ee836d0df21bbc93985ed0816351c04182b1235a032cbb196e50a91032e6a380830f06084408282b107fa1d041b7836d266a5b9c0ed8b8129da18ec914974514b613fc1e1408386de020c10780ca810711bc04140cb8cb62764bb18f15004e250c15a4083ada2020c06840c78b7647849398d46817f0a8c52340bb80a6034c1ee836f0dde49cc2dd8783075e26bc28d82292eda047c043c5f325dd014e93985bb049e00541ee841700024b9c0c7879506523d6c114808712fa014a043c0151c9639042a68e470e4e06b43a08ba680f70004ba185bd0a5a50b48d0800f002a054ca47824924e648541578ddd04e60b1c523877f1ba2376c03782551ce6393c73a8dff1bd253ac737406fa0563ad48228f37208253ac82340618c0655ac6a3405f883617da024c049019d005602f807b303e03dc02f804300b200040208cf92fc201ec2dc85f10ba617442fb841730465a64c0f8015018e118202fc07b00b2194c328806f01760adc021808700025f8402f83192836104432f80210bde0174306861108d237344e584f31a99017e02c86110042194c328865f010e17bc0378043000202ec02e860d12a1017615b97e108c2118c8fd805f00ba018205dc0bb00de032c9168059008601ec30880bf199e038c0f340bf80b202ec03780cb245a021c0218001082201eca0280bf01b604943f540db856e5f8435182b309cd02fe02c8611017d032e02c86110042194c328865f010e17bc30680bfaeda02ee02c804300020adc3b1406f80de021e15b804300b2335203dc04300b201ec043408f914a15d2043c087008601642584087817617942dc80872eee50b405f80590086120c047854d1c4a5db205fc6db0dce010c02c8453024d02ee02180591aa20002047c05913f9021e0218059000101be20b8043803a010c15880430dde0adcc11808f00b219d4ab58cd88087023c037802100861bbc1a880590b7219cc04380bf0bc605cc05d853f00c619d466c85132e8a032c00940bb8b3e02ec34d40cb8daa4b1c4d140bf8dde16e42f88d3d07622d5c3779823011e01643858692811f1bbc047869f29b2036a047c6ef0b7202fc350800b011e10fc02180db30460adc46040bf8dde198c34880be817b02f4534408f8dde023c065982301b5039670a82851cc502f62838acc811f194c03785e3004205cc07286ef01960c3c07683691ade194402c85b9064e0e340f481f303e2062416782b7301e0c6c00580bd00860d446cf80f709c60794205853f1bba02c40478143092e3e3414298631ec9023e48281ff09fe06d41d6897701ba023c3d1879f0f421f8c3c787bf02da06cc752825c81db0084966817280c70da403140db8042036a072c0ed0b3e165c065800b017a01bc01086ef0b72608c15980f70f760fe40728b6729120eec5a240e58b3e165c95880e481db032c01086ef01b716e407b8a3f05861a4445d85d30b9e361c4f140cb8dde326433180bf89560dc205ec6ef0c8101be37785b90bea34f437785b90bea0164037800b0b9e174467197bf0d2624042fb40438086021e37785b9186a248435091ed0b4e05ca037c6ef1681010e377804307f6010c37797bf0636002c02c820f06be381432740438636010c0e986ef00de010c18d800b108a261c0ca82b3021501be2dc982f1a6e1a6a021c06f06361bbc02c85b9008601042f8898d009216fc215952a8087178c15b806f00421bbc02c85b902e6194c328859f010e228c05d81d70eba52643cb89190382071c20d80bd248219dc02188c3054203d205ec3eb0b360d12043c5b90dde178c01094d702e501be18d86ef01b601bc05e80210dde03dc0608569278e4a7c2308605017d01be010831b061e1bbc02c85b908160f541ee8a1101da117c8bb80c12ec6276407b8691278e4da4b2a977d01960064037859d0f76021a07bc5b91a7a53640b985f081db0c6c37780db998a34f4a6c89e7004205ca05ec021063616e406d80bd08160f542e3845908b6074a06dc31b19f21044a1682b908224d7495091fb13c902f601085b90aba016418d830f00161bbc08a841b07d6263431985b90ca6197c0a8977d01d9023612095732959016605e808d0dda16e421980db3016103402c94a10462285407b84610ad2158c370939c81ef10cc06d980b011a02f401086ed0b720164a50840d0462285405086630c1a4ac42f785d1018d0166c05840d0866036c04680590d2e) (ReplayFast.packedGroup 6 0x746f48edf02ea523c7474007a4aa3a3a002c079000612bc0048edf02f205ec7478de9000a3a8c17e8073134a001a002c0091dbe05ec6f481791d1e14ec75a8edf000612bc6cb8f031dd20ffc17c800506223b4a004c0091bd205dc747803723523a8a01bcd411e2100260198d46800f086c8e540039dee020c786804d1d1e000c0bb83dd1bd1000e0438ea301063c340268e8f002a3c4c25980171dee000c36483dd303237a4201800680073c440268e8f002a3c4c00b80871d4626fc3ec87af156a020c78684b3027e04447698003034e00243eb887d0fa620f42178f0b1dee057438c87231e1e00dc782866f0a2e2c5c2134087a4e63bda026cef71a8e01348d0408380b23bdc0418d5d1d45020e77b84130a2a3bdc97382231e26005c74789bf156a1f5c1ee8de9102e1b2437c8edf02ea0d9a03fc34104ea07f2036c5572e0a0fda02fcddd011500ae0558f64803300ac03f8f3500da006402f91ad053e26d202fc01903ea0d0ca02836b0a52245c02f40198baa1fcc1c881f5010e0ec404b8343280a020c153974b02be0064291847706fd025e1d88391235a3cf4153801901064bcc51b40878baa194c328808306861aaa036c3b10bbe1fcc125806d13da0e440fa83bf075e1212015cd650055020e1c881f512660efc292848a80ff01fc041808704a6359473182851c99021e2f08285195d020e03f825300563594269407f80ca401425d8f2880f3005478940698c3623b2033c07900d2019c074928c80f7128c18a869e80f31934207807906a64b9c01d407980d2019c15c80f3251901a61078079006a06f42a6806903f901e6107841f004201e43c183b100d207f40e2819500f6325c6c2407ba61e50ac45084690d46333a03cc00d041e0e9cacd820f00420d3c0348d4903fa07140ca85150a2210241f988a108d23614066406989aa1442031c4ff1889015e30181351a8d014e39484a6802f014c032807900d201ec00b80630fa1005e01088270816015c02191c70baa4b9c37a95b506d6152ca168f3d145a005c153815a802f010c04880170b760134beb82db13d6119429c89c70aed01ee0348057010501e6029806525ce01a402183dd00ae48a46c9974500f201fc392807b00424b9c02695312f1e053c47c840b05e613c4652407ba61661240a6407980d2015c02180c680d30f74973800080a70194939806507ba014c03280690b760acc20b868880d3014c032806900f601e47fe8e19200600548028fd70e4a11bc2d685bb05620acc05d8d690be25a647ff85d1010e01bc4b5407b802a031a03cc015200611fc8028e19012e3f5a034c05300ca01a403c922880df0ec41d78a4705420da45e840698b760ac415980bb2589014e010806500de026c9398069016e01ec209974500a60314c1182b904e255ac33240c5a4e6018400a805324e611bc3058917018a031e0488d46818b4bcc249407b80d215e41d783b100f60d042e540b7816e003cbc740b7801a5efc1384069a4e65d0ca7c91ad002a16ec00c80690652105c592863130361aec10b409b80ca49cc30140979e5216b470f8ffd0cce553ca7581091ffe18bc75140879e520f2c7df407f93ae12e203dc33b075e0ec449c406f87ba0196892806500de0054014406f803a48548928ef7050241cc66495d51abd00aea528247224e12cc7b7402982a6575400e800d0c0216f490a948f23420924c11982f2eae17c400885d1005200ac15c80b7158e5c243ab85928057088415782dd03da61049e940298b7a00342f885d10b8a17dcaea801d00024684015800f0a5a5d5c9399823291e485430092ef04e209cc1188987219e3834014806f0ae60bea037d03d249e0a541fe800d3046374403d8ddb00de08fc3ef879b106201fc43080d88053393c73982891bd100363c18015010e00a41d981eb03da025c00682b30136054c65e975d2ebe09240cf82af05ee248a04dc029001a025c1278d510a9a021c00a83290f2a08a404d83c9053e5d0c0d0409b8052093c3c180971aa200341598015010e0ca43ca82291bae1cec38583c92b3e146a006c78300520ecc0f58087002a026c0cf981b0d761754918800d0032031419f8216818b00a446b409b8052025c6a8824f00a646b452240978052093c2f682b9012e24342f585ed0f0600a41d981ed0a9a093c00a80530042026c000895f1c4a01046ee85f8813700540438097049200a40a985ed1a72153412780531aca009c6dd8afb0c060a7cba140978bd6179400a80210136031404b9687293a18e46da894f0a1a1384a9c4097805200542f68d390bd617943c183b303d21534127808700a60084013898b192a15bc270853d012e11743c040c5805217b446b409b805200542f685eb0bca1e0c1d981e9049e021c02980210e260e3c04b8a012d0d025e2f680c714fa253a014c0150f0600841b6836f012e17b469c80bb19f2084400e82b10052026c47e87130cae03145c08c051ead0316108834901d218dcab58bed0ade02b61dc8e008137246c07489f0805302ec3c182110562014c04b86f90696007467c80151a720dbc1b6808729da032c0148ac307222fdc6408669194a0e6c4fa40298df233e420d85ed0dc600840148a0708e63b22014c01d29da1be467c841b1a7217942f686e30042026c1bb88e90be602b40df8a111196118418f802901aa)))) (q (q (ReplayFast.packedGroup 6 0x6a48cb419d84724b4405a8779085208dc64293570a7e044c0ce8118846f4b441cc8237268908e696880b50ef2326c06f8985046f1554652422b89fa043a114c537118e119a110c5530095087e2a985a91639075642f856930921c1400793b308c1071e0bd8e7282bb00340fa400980120102053c1c706b2079a051c0bb06b2025a00dc1c1016a0242004c00908d1003e107877f030a0054c248d3f2d6a10d42998e8d0036003c00f80a3014e22dc0ae893107d6166c4ac40e3843e075204cc04b1a020264071421f8212026464d421d81d21864088421b81fa02d4569416d9a4e4112002c00502d90466002811880530014014404d800a0132025c005009501060028040804700140114177800a05da10cc0050a61085e002854e832700140c94215800a2372108c005305d08360028dc084070014c114201800a581a0ffc0051a3507ee00292c483eb00142fb4111800a04420f7c005166507b60028b0883d700145ad41e7800a2dda06ac00501a902ae00280aa83c7001458c41e1800a2db20edc0051651075e0028ae281230014048408d800a02320eac005196107360028bca839700145b941c7800a331a0e2c00517b907060028bda837f00145bc4117800a045a0ddc0df27e106e6221914c836b0ba46ad4037806e069c06841b384a6379a0d8cecd0502413a0d7c91f1c9d06b64e0802c82fb05f415741ab9a9e47720d4cb1d021201d460041a58dbe4f720d0c00d0a29067e0688002832b034405c8002831f02d43bc811283171ddc0d4417989fe05e20c3c67305d505d62c78174830b1dfc9124181840212da0bcc20508ad05d62cf817482db2de41cd8b3282af12a49ba412f8eea191a08ccca500962e7c968810e822747340ef8984807b54dc4338897101e141c3bb835d02ae592c04983b730f500ce00a8d6b022600cc0028d47022e00f4083942d075e00343019823025e114c4d38118822735940c083dd00ca57540b68005008210fc1238113127a094408b8179208e0a7c5f14179800a05b41ee8065048e010421f8113127a57540c08251022e05e43668027065220920bcd043053e19d2089c3dd00ca091c0c095d52ea605b40028041087e40147948fff02f235d410d86cd021a044c93d85c11ffa1954a5d4181abaa1b3a0b6c2df248e1e52013c005004d040ea1e8102811f023c08a405f85421cc4461805e815b2f940564021a43649042cb858f23da20540b6802082fb2894513404d809a28e202bc04d00ad02f602680bc811f01344bb40218042023a0bdc04d045105de02684a0804f013401341758042170a0b9c04d0c2905b601081d482d70134b684161809a2dba0afc021085905760108a3082b701342874151809a1b820a7c04d0d95052e02681fe8293013448c4147809a3fd20a0c02109c904fe0108d2a827b0134bf3413b809a5ada09cc04d142d04d602689f6826301344e4412f809a46c2096c04d215d049e02694ce824b013495a412380421eea090c0210e79033e02680ce81a301340684117809a0ae208ac04d14bd04460268a64821f013454f410b809a2a5a084c04d154d04160268a988207013454a4101809a2a8207ec04d14a903ee0268a6a81ef013453f40f5809a2962078c04d152103b60268a8481d3013453440e5809a2a1a071c04d1589036e0268aaa81b3013442540d7809a2a7206ac04d1545034e0268a52819b013454d40cb809a29b2063c04d14c103160268a568177013453340b7809a2a3a059c04d159902ae0268a76814b0134528409b809a29e204bc04d155d02460268aca811b0134556408b809a29ca043c04d14c5020eacf86070d6d01fe8c0959a80fb0a7c2bc8369075e0ec415485d900fd01e603a805c80e7041c000405d9cce54da029c0d703c2532a026c00d05620adc00a982300520182024c15300c100fe00a874080770cec40f4039932e040a01bc5b702763562003c38104910016003803b000a0adc00a860300ae028414d8037078e0124048801708be31fc01c8c00806f0acc032804d000e005401d82b7000a015c14d86530ca2180c10c802100c22d540b585fb2f7e0ff401b81bb08965b6414291632452275201bcac900ca387c32183cd106620b43ed887b007e187c03e8036809b0014301800707ba1e5c1598b5500b900fe8019163245234c201dc0051a8e001415b8603007661c4289403b807e00ec19c9790807f1ad4003403980a6029201bd0050e4a3f5a018c31b0385001e6a38005803a0acc32c40039a8e007405980791d6a523c7478edf0b7a000c01b832b000a35946f480071e06174c222840d033e17d2002c0372c52000c0028edf291e3a3c75a804d1da60bfc2d980391e1a00c43668de90fee491c78582c905964a4201bc0031dbe523c7478eb505fe00fc6f48d971e063ba46b28f0d0d9a0ffc01b973e807f000c0028edf291e3a3c0268ed30b7a0954018803f1e1a3c2c0398f030ba610341fa4073897616cc2008b8b2959013617f925c807f3b7ca478e8f05fe000c2d9800512064aec36483fd0099001e12a8401011900160028d47007e3c340398edf0d9a05e40038f1280e7351c2de803f1e1a46a411e8e8f02ee37a201fc03f291e351a026c5b52c3900fe7478d471aca37a40ba801d1dbd002601f8588800b00240028d651e1900de3928f10801300246a18f108013) (q (ReplayFast.packedGroup 6 0x217cc27877f0d320c6c0f293c72b7e074cbc68123022e020c06080ef19bd008608880250ef2186c08a8551004203a4bd580bb0cf213f46df857b0e9e2194447872a804304443bc800d084a02ec27e86450af5007e33f86c909fa008400f803100a611fc247806700c201dc0f0969b2f4101de33f801f0062014c23f86c90042123c03382c080c30184063406785be0b9421283d880c31ab427e86d3113621ac42a8423099601840ec944301d1014e01884fd0eee014c033820b01965e842bf918f0a82072a033c01f018e044402980310d921444010812b09fa1ddc33f82df00ce50fc44d88550846021c030869f01d245cc15a86170aca0092033c36101a5014e43388970062007c01084fd0cfe1b2406b851102560b7cc27869f069900c600f802100ee19fc16f814b15be446c1b08094803f01dc27e867f0d92038c00f80a503ae5e844338863112e210c0298ad50d8a059ca2291dd07c21454ad096fd15b5007e071807900421b2407e801f288a477428a840900ca1294078401f8d920b7c010812b00f2038c07e801f00620b7c094823524f220e400180650bce0092018c4fd0cfe0b7c6ad812d084a43144338869112e221402980310da5007e03382d705aa1af4008801f28f613d40a040fd80f2509425190ce81c701e407180fd03ca36bca1240fd80f2038c23f80f1830a03f410580f1039607bc2a0874727e622ca07ec4fd0eee03d404381910a821c0c28f885b10c615ea078c4fd0cfe5e62071c07900ee13f433f82df014a075cbd08867112e014c56a80d5242e035c8f440d5802a433a03cc0770cfe0354065886510d2223c442807915ce1aa40eb407980f2038c33782df242e03540658867109a11fc364869f004204ac27e867f06be14fc2b284bd004a45848b185230371038e33f84fd01aa032c43388970d920b7c34f80211ab60b9436a40d786a21b5206ac67f01d203544328869111e2214354811081ab03a42a984fd036d01e636484fd0eee19fc033807906ae024c44d886b019603a42a9857a819713f410597a1057e06fa03cc0c503b62cb42a987f480cf511427a91dc8043008403380e900f219fc27e8777022215ec4328869111e221435440678cfe13f403c820b1166219c44b80530196076c010884d097e11fc16f86c90d3e2cfc0a680d523ba019ca2240d58196082c03c867f03c2062c1b08022819701e43fa867f09fa01e410588b310ce213425f847f112e014c431884305be1b240108b2d01962dc40c583611911032e8ee86c502ce511428a96fd0bf901e633f802109fa154c0749799037d008603b84fd0cfe00842a0806103ae5e640524061830a021cbcc81ca804313f43bb867f05be1b242bd8867109a130425f847f004100c63a8978103b500861e3807923da01848c78031004a0084498843b088e072491540219f025b640108450806310942b4883921ae00c47c14079967e45840a68e230ad260ac01240778cfe0b7c0d38137029a005459f4061829a01647c0405386ae024a024c6af06561b240b18b4a807f00fc06a800d104a078c011820b041a01e201fc00d104a040c01f80fd2a6e21a4442804900a603c4085817a80a70034412803f05ce03f2024c00d104a00fc07e953710d222144338853020259141f080492f0603c2024cdc5285a035a01fc10301960034412803f0416018424997a13066219c43488530f4a012410b8b0302122c54588863f104a1ab40bd81d500a6086c07f4049801a018424997a110ce214c412803f0c3613645f9807717ea2fe4b2283e1285a05d40244077801a018424997a110d21e949f6851101c50186081800d104a00fc30d81052f4221a4442810f00ee13645f980611b8a2fd2030c0612f362fc2030c0cb001a05dc1f581d502ea08c4030928f027a2cd2087d833104a2c0c0848b112f3605ea084c20b0829041600684c482070034262800d104a042407e82092a6e040c4348885023204c4a0283e11076043c08241318212032c006882501fa54dc43387b7041204040ac936b02fe10940984119801a209407e953710d222140d08511021f045c085d79b1b8a035a084c00d104a00fc297828901c6359472740e38162054c66c40cb807e032c071821902121de458e938d00ee0a246a88e4e81c7032c084820b0ef2042c122926518c2329458e84ff01c632b40878c9b2f3650b465483e10902131a087c10903524e2a071c0cb021200fcb5d80e30231042e0658ca5021200fcb5d811904161de424e8b1d043e13fc9328c6101c74d6c64d80e30d3a02c420e8198807f032c01f81090416042c0879833308a318464d8ab726b61272087c03f01962c7427f8ca4807f042c29f803e82174eec006882504565c6a066c00f26d1032e30c80cb019a4eec38c8ab6819b03f406580cd021e155c30c971a819718649fb819d21fa0e6c0e380cb0216083c1148155041203f20aad643308a3fe4b18886701ae03c43a88853285a03ccbcd83e111260554080422981fa043e27f810e833b1c640ce810501fa18643bc93b90db9071e30c90fd0c324eec00a8728833b186408c90fd033a20944e293bb0e4e5e620cec54d0516071a0ccc565033208a40e94119833a2e9c11b82390aa6046211ccba70ef2082c12283c524ca189c5ca935b173908de0ce8ba70c3225949dd419d816a4b440ce8cad0a8e) (ReplayFast.packedGroup 6 0x14c199850d0dca0e0c4ac40538056011cbb681170542083c02780670a21013e01580472eda045c150820f00b2333c2a6816318d21442023c02b007700fc107903b045e4c3c2c7859100be27947028f8f008e013a015c02b00a600fc08b9215003e00e410780110076015c15082a3014209cc08f860b0349015e90a86028057057420c83fd242a007c01c8aef034e0b7cbd580150406084412480651592567c1b48d0b0e2e0b74a4e810d024e288c21f802a80a70ec401d4011822e613c00886031a8e015c15082a3003e010c029407980b25e1203bc6190742287a037c005268a0082036c021000a0b445ae406981ce1232008c00b01ce55548d4919d007e2cd41768011054626c4037406780b231a41b8405f803e261a02cc05900be33246a3405f966a016600a9215022e00e400f82a7054a014e03283b1075e0112023c187008e0c1408e82891d0d011e0d89098805300540144045823e06b401f4037807e61cc3304025806e009201dd84f007215341168066807300e40e1803f242a0cb42a6984f0076046c34f82e0807755b401cc8ff006a1534acd81450eb6045c0de8035041e0114075808503fa0004288812102ce352c309401f8072001c47f8045041e00d42a6807f0392144408b811b2a62447c07580a10242224a003c0072426011c116858d058e007c0a3813b027a04d4126838f013a1d841578116803f001c116949504920b3407382c7242616442c7804700720d7cbd5959b0eae045c9e987cb11860594288400780a600ec003835f007201dc20c83fd15de01641b780270de200fc00f94ed087e1594926802a80b3014c288803880a700ec003835f032e01dc06a80390a1a014c01f83710d3e53b403482d3022e18f400f4053807201dc01d800706be083c5778117003e5e6c06480c10242224c02f819b01d5007e08b80d50072049c0a4801f0ad500ee01d803880573d3401582851ea237f401f94c3186201f4040401f875e0ec402940078072016403283b1075e045c0a3815100720a6c301803f014201b41518da5058e0efc003801e80ef00e4274803b80b2019201cc0390346065c01d9771013e541c00081e903e2053c09e80770072068c0cb803b2ee2027ca83800103d207c40a78079007d00ee01c81f3032e07a40f8814f028e027c09e80d500761d841c28117055e3cf41638129007d00ee01c81a3013e00ec08b81f3032e051ca83800102fa18fcae080d102d615bc230403b8072065c04f95070762000201cc039000200ec1078908807701cc01cc03b001a035403d8039061e1a7a01cc03b00da00e407380d52a2e02b203dc46d05420e2201dc0e7007200ec2c39571071100ee021800d00d200fc11983690072051c0a88117075e07f40b4803b2a2e0e3c3af8761055e462cb2a403b807205440a3800d00d200fc1b483af03fa05a41d881170492041c06a80b102e600ec17b8499017e09ac26f84dd08f62b0c1c888cd0ade0ee403d89dd013101ee047890504ca320c03a82851c3901a616f94ed06e20cf46b34039807201a203bc04329d901b61508116807301b408b82a10186230c107890900160b7c03680a1006a003401c8077087e032422f8121147e010c6b19745145501de036820f0186230c01a807700f3010c1244077824e0da40a4816909320ec448482f7061e137c2f4815c80db039c301406981ce00d401f801508dd019e34f80658f2a0ca401f4053aa2e1c540d1849905420efc5a1801f89ae07f2002c053037e00140eb80af0041001602981bf006e009400287832f5600fc00f86ff0396159432d959a803f012c02981bf07421dcc010820b00ca1a049f188ac800b014c0df8021041601940258037004a079c00f803f00ce001416381db2c0a0d6c01140678096079c33c802104163c1c37f8701039607bc2b2980f06be01ec885406580a608840df40538096014c2aa854103ae06140e54053806e0094010820b009600340f382011166007c4338865007e225c3df80530062075a029c021041602d499c81ef058e433c0ed867300ce008a01bc021087e00dc05c8053037e012c2a88065033d019e1ad809280cb012c010820b084a1dfc00681e704021ddc459801f10ce00fc44b859b1fda076a029c021006e082c05c83f70aae1874070886501ba037c41f81ed0e3a07aa01bc0210172045c010820b006e01941fb403780a600dc03380210c364fa45af80cd16b2150c9dd40678c3600849f4820b16721ea457a40658c364ee201bc61b00a60084105843f00ce00dc1f591b9083a003c036802100d20194122406990ca20fc22a80658aa22da201bc63f0042000c23c81492af25f7411380cf1ce60194023804520063e1401b867c80cf10fc0338003285a052432e40678042014c9de85570aa211e40078b6880a7008421f8194804304540888779004202940298087222e21a444288631032151c0c6800d017613f403380f50e060e64b77837d05021922033c111004202949fb80e90ef2014c043911710ca1efc2a3818d040a1fec01f800d017613f44338897219e0b1c33980c501260d6c0694061af36045a029c021014a044410281150aaa014c034802480a7014c2b181f680a70084052811127ee03a2010c00d004200fc05d801f022900860108031043a03a4bd580bb0222045427e85532e3500c610798490ad2))) (q (ReplayFast.packedGroup 6 0x1a4c017970c8003002c0008009001a0c84001800702ba00144b883af0036005c0184007800e002c0ae8005001a00244b883af0006070419082010061001e001800912e200cc00a800d000e2dec012984915c9001e0058009001a0c8400189710066004c00a83b106a2081c03a80070fce1e9c92b800f1a7e433c3a0806100520042007c00b02ba0014006800912e20ebc1d88bdf1a0a00c40168d1c8013002c1d8801502ba014c0208009001d007600f90cf017a3362007c04100a60004007815d000a007400f801719b1006e00d8ae6803b01040298001001e057400282030d26005e2838766801f05740028203001e02cc01090cf006a1a4a007c15d000a003c00f90cf003a3362007c15d000a016410882030d26005c00e8d3f11a2003cc2489e30056190200ecb7b09fe345a00bc00317a9002600280170e32008c0268215009618649b28009003a222439393e28047005c10086190012007439393ba802f008c00b8725004d00d627f808e806718641d080088063045c16f803480230b7c008402f85be06aa016c055022d00a616f8160800f001c12f4027800e403a011c0072019007600390128033001c7f04017800e3f6a004cfdf000f00240178001000e002411180590086005c003803f049200e400482230366146a00bc017035e094c1784017800e0c0c0da4007802e001c01f82250001001e00a81170012088c000800b061a011c00c805902ba0ff41b78369075e0ec400e821105420a8c1c080bf005a07f4134800700a1007600482231a1612d402d81f90791002e0ae801d0013005c019800b001100466a88d65007e0054208800d29da21cc4698a3e801700e401940018002004400585531712008c000815d00ca009cbd580130a0e0014b834027807e0004005855302ba019401180050c320e840148027002500a62839104801700040088065041205741fe8023001603ec107802900b2186408b8295006200fcbd580130a0e611457c904b01da13bc07b80f32286017c1638893083e0fac0354031804601dc072400b80020ab4011400180220194104800b1726083c0188029006e305c0cb801f00be074470d80012352018c66c4037822e00ec05b8023048a21a43d2886f10c60dcc01b93ed007900de1b983a9022e02dc01b9257007b01e461d4037805202dc03880f900020a4c3c783b1181e05c42cd8036807706240ee81df004602dc3bc898511aa00a40588071108a0004095835100c661ea018c01100162e4c107853f0076305c1d480310312073c01c81d08077007c9da4031801600445c9806504120574018803d0076004a01ec00b0a7e00445c9854d0cb631442a08c44807700fc05b850706c60a3c02e8c0f00e200a401b800080631124617853f041e008c05b97ab2b7e5e3400985072a6e00f44318869181e1e942cd875b02be30ec06f92570f1e05bc16840118016004400180b680234fdc011400b802200c4c27800b001a0dc44828037822e083c014803501ce00ea01ac03f0cea33641508bd1006a36b2005c77f001a00dcc27820f0016241408b80290cea336415182a1006a03540218044806f0044018c15b033d00460088031006e0044032836f06d22414009804904120dbc0098369007a013c6034049807a2dfa01bc00d02ba01940098507000a000403995d519b100460328209002200340f290cf0092004c01b853f0ac619cc283818b09f2015c1b880670a2a477460f406780260194283903b003e001466c401180ca019c2b4984910be113400687070e0a004c28393b306ea0042033c095029a0b647b2406580420194006802500b200a40338031309e15a4c24885f03ca0dc4aaa870703565d943494067805200340118b010c3224148ad4065959e000e0ae8005000601a4001801f001a080cacf860280a3014409f40618a36020c1e4405b8cea3a241e44003816a000a02bc0470fd50046008867480a70dbc01f404b84160824010402f808e000200ec0050001005e00685bb03f600741e38017120900761e3815d002e012c00e80430826102c1ee915b227e39c48ae8fff208640f42d6802f0b9a022410987d30fba577408b404b882e0572024c3fd03e9011e002815c8083002c01f401980320192015c43f0082064c735844b04a605b200dc4d903890016006851109d60ff4014850d00360014030814b022e00ac01181c1039a0c94055402b80562e1c5e684d9011500aeb2188690f4a218c421886710120a542618059308a00ac00980fb17124fb4ad09839050e3f8c18495d7007e60dc5bf402bac8621a43d284150376026a002c00500562b94bcd814b082a2b6a00dc50d005213ac00d8143004202d40028059008e1de42aa815702260e7c06f803f306e012408b979b00da016c1ad8b228093045cbcd8af480370814286802909d6014c00d804f0096590c433889700ae301c01e804880af012c26c825901b5013e3bb81330aaa22cc43388690f6e225c44280a9009e063c09c850103021b5c1448751025d013e01181830119006e009804f014e012c00d817880a70164c1b8317007d013e0098779009e33040928df92ca5013e3bc81330aaa4b0c43387b7031e028c1918096808f1554037402b95a2075cc198020805300a40158d46802300ac023976d022e0a8c150815d007e083c008804f0762126c40394ed295e) (q (ReplayFast.packedGroup 2 0x242001c00102ba001400a800d001225c400e800b00120034190800102ba0014101897100b21a4c01780d88003001c007800300160574002800d04060054004897100b20c8400090cf0d2600bc0ff400f802a00244b883a10cf60062001c009001625c4019800702ba00140068203002a01641908001219e) (ReplayFast.packedGroup 0 0x18001001a00244b88033001e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36385 : (runProg 6 (evenMask 217) (s36385,get4 s36385 0) p36385).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H3_R1.H1 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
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
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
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
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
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
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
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
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z736 := (m.upC 14 0 [10, 30] (by decide))
  have Z738 := (m.upC 14 0 [6, 30] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z746 := (m.upC 14 1 [15, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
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
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1031 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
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
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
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
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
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
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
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
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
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
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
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
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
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
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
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
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2647 := (m.sepC 51 (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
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
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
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
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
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
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2979 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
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
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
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
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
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
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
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
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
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
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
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
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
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
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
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
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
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
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3915 := (m.poolC true [22] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4161 := (m.poolC true [13, 41] [16] 0 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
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
  have Z4220 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4661 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6061 := (m.poolC false [5, 33] [30] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6324 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6405 := (m.poolC false [24, 29] [30] 0 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6441 := (m.poolC false [24, 53] [30] 0 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6508 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6537 := (m.poolC false [33, 36] [30] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [18, 20, 45] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [18, 39, 40] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [20, 39, 40] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [24, 29, 34] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [24, 34, 39] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  intro h22 h40 h48 h76 h84 h86 h88 h94 h96 h104 h106 h116 h118
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u32 := (R u96 Z1606 96)
  have u112 := (R u48 Z2454 48)
  have u49 := Z2507
  have u113 := Z2508
  have u52 := (R u116 Z2647 116)
  have u63 := Z3230
  have u127 := Z3231
  have u95 := (R u127 (R u96 (R u79 Z1589 79) 96) 127)
  have u47 := (R u63 (R u48 (R u15 Z2411 15) 48) 63)
  have good : Claims4 f s36385 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3553,(R (R Z7274 u40 40) u104 104),(R u1 Z3 1)⟩,⟨(R u15 Z759 15),Z4496,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1822,(R Z5234 u84 84),Z1822,Z1822⟩,⟨(R u49 Z2706 49),Z6742,(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨Z166,Z3827,(R Z7477 u118 118),Z166⟩,⟨(R u22 Z1086 22),(R Z4774 u84 84),(R u22 Z1086 22),(R u22 Z1086 22)⟩,⟨Z2084,(R Z5525 u106 106),Z2084,Z2084⟩,⟨Z2984,(R Z6879 u118 118),Z2984,Z2984⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),(R Z4068 u76 76),(R Z7722 u94 94),(R (R Z378 u24 24) u40 40)⟩,⟨Z1305,(R (R Z4936 u76 76) u84 84),Z1305,Z1305⟩,⟨Z2258,(R Z5822 u106 106),Z2258,Z2258⟩,⟨(R u63 Z3128 63),Z7000,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z588,(R Z4244 u84 84),Z588,Z588⟩,⟨Z1490,(R Z5061 u84 84),Z1490,Z1490⟩,⟨(R u48 (R (R Z2478 u40 40) u47 47) 48),Z6404,(R u48 (R (R Z2478 u40 40) u47 47) 48),(R u48 (R (R Z2478 u40 40) u47 47) 48)⟩,⟨(R u127 Z3295 127),(R (R Z7153 u40 40) u104 104),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3595,(R Z7332 u94 94),(R u65 Z29 65)⟩,⟨(R u113 (R u65 Z857 65) 113),Z4620,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1875,(R Z5272 u84 84),Z1875,Z1875⟩,⟨Z2806,Z6763,Z2806,Z2806⟩⟩,⟨⟨(R u65 Z226 65),Z3868,(R (R Z7598 u40 40) u104 104),(R u65 Z226 65)⟩,⟨(R u88 Z1158 88),Z4820,(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z2143,(R Z5569 u106 106),Z2143,Z2143⟩,⟨(R Z3015 u106 106),Z6909,(R Z3015 u106 106),(R Z3015 u106 106)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4114 u76 76),(R (R Z7749 u40 40) u104 104),(R u65 Z447 65)⟩,⟨(R Z1336 u94 94),(R Z4982 u76 76),(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨(R Z2319 u47 47),Z5872,(R Z2319 u47 47),(R Z2319 u47 47)⟩,⟨Z3188,Z7038,Z3188,Z3188⟩⟩,⟨⟨(R u79 Z659 79),Z4350,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u22 Z1518 22),Z5110,(R u22 Z1518 22),(R u22 Z1518 22)⟩,⟨(R u113 Z2535 113),(R (R (R Z6508 u40 40) u94 94) u104 104),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3393,(R Z7177 u94 94),Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3677,(R (R Z7377 u40 40) u104 104),(R u65 Z64 65)⟩,⟨Z941,Z4692,Z941,Z941⟩,⟨Z1929,(R (R Z5295 u84 84) u106 106),Z1929,Z1929⟩,⟨Z2855,(R Z6818 u94 94),Z2855,Z2855⟩⟩,⟨⟨Z282,(R Z3976 u76 76),(R Z7639 u94 94),Z282⟩,⟨Z1248,(R Z4886 u106 106),Z1248,Z1248⟩,⟨Z2162,(R Z5636 u106 106),Z2162,Z2162⟩,⟨(R u127 Z3061 127),(R (R Z6939 u40 40) u104 104),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z484,Z4156,(R (R (R Z7780 u40 40) u104 104) u118 118),Z484⟩,⟨Z1375,(R Z5018 u76 76),Z1375,Z1375⟩,⟨(R u48 Z2349 48),Z6040,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨(R (R Z3228 u94 94) u118 118),(R Z7071 u94 94),(R (R Z3228 u94 94) u118 118),(R (R Z3228 u94 94) u118 118)⟩⟩,⟨⟨Z706,Z4400,Z706,Z706⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5160,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2576 113),(R (R Z6632 u40 40) u104 104),(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨Z3454,Z7222,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3756,Z7430,(R u65 Z117 65)⟩,⟨Z1023,(R Z4745 u76 76),Z1023,Z1023⟩,⟨(R (R Z1971 u104 104) u118 118),Z5430,(R (R Z1971 u104 104) u118 118),(R (R Z1971 u104 104) u118 118)⟩,⟨(R u113 Z2943 113),Z6844,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u15 Z320 15),Z4020,Z7681,(R u15 Z320 15)⟩,⟨Z1289,(R Z4916 u76 76),Z1289,Z1289⟩,⟨Z2236,(R Z5771 u106 106),Z2236,Z2236⟩,⟨(R u116 Z3105 116),Z6977,(R u116 Z3105 116),(R u116 Z3105 116)⟩⟩,⟨⟨(R u79 Z551 79),(R Z4200 u84 84),(R (R Z7829 u40 40) u104 104),(R u79 Z551 79)⟩,⟨Z1409,(R (R Z5036 u76 76) u106 106),Z1409,Z1409⟩,⟨Z2368,Z6152,Z2368,Z2368⟩,⟨(R u127 Z3254 127),Z7117,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u15 Z735 15),Z4450,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1765,(R Z5208 u84 84),Z1765,Z1765⟩,⟨(R u116 Z2678 116),Z6719,(R u116 Z2678 116),(R u116 Z2678 116)⟩,⟨Z3508,(R Z7247 u94 94),Z3508,Z3508⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3566,(R Z7281 u118 118),(R u1 Z12 1)⟩,⟨(R u48 (R u15 Z765 15) 48),Z4508,(R u48 (R u15 Z765 15) 48),(R u48 (R u15 Z765 15) 48)⟩,⟨Z1846,(R Z5241 u84 84),Z1846,Z1846⟩,⟨(R u113 Z2743 113),Z6747,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R Z189 u76 76),Z3831,(R Z7488 u118 118),(R Z189 u76 76)⟩,⟨(R u22 Z1096 22),(R Z4778 u84 84),(R u22 Z1096 22),(R u22 Z1096 22)⟩,⟨Z2125,Z5545,Z2125,Z2125⟩,⟨Z2990,Z6889,Z2990,Z2990⟩⟩,⟨⟨(R u88 Z393 88),(R Z4076 u76 76),(R (R Z7728 u94 94) u118 118),(R u88 Z393 88)⟩,⟨Z1314,(R Z4963 u76 76),Z1314,Z1314⟩,⟨Z2262,(R Z5840 u106 106),Z2262,Z2262⟩,⟨(R u127 Z3153 127),(R Z7014 u118 118),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z618,(R Z4252 u84 84),Z618,Z618⟩,⟨(R (R Z1494 u94 94) u95 95),(R (R Z5066 u84 84) u106 106),(R (R Z1494 u94 94) u95 95),(R (R Z1494 u94 94) u95 95)⟩,⟨(R u49 Z2515 49),Z6420,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3318,Z7158,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3632,(R Z7343 u94 94),(R u65 Z34 65)⟩,⟨(R u22 Z877 22),Z4640,(R u22 Z877 22),(R u22 Z877 22)⟩,⟨Z1899,(R (R Z5278 u84 84) u106 106),Z1899,Z1899⟩,⟨(R u63 Z2815 63),Z6774,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u65 Z237 65),Z3876,(R (R (R Z7616 u40 40) u104 104) u118 118),(R u65 Z237 65)⟩,⟨Z1167,Z4828,Z1167,Z1167⟩,⟨Z2147,Z5576,Z2147,Z2147⟩,⟨(R u63 Z3019 63),Z6913,(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨Z455,(R Z4122 u84 84),Z7754,Z455⟩,⟨(R Z1340 u94 94),(R Z4988 u76 76),(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨Z2329,Z5968,Z2329,Z2329⟩,⟨Z3197,(R (R Z7046 u40 40) u104 104),Z3197,Z3197⟩⟩,⟨⟨Z688,Z4364,Z688,Z688⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5117,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2539 113),Z6536,(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨Z3399,Z7190,Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3697,Z7387,(R u65 Z68 65)⟩,⟨(R Z965 u84 84),Z4724,(R Z965 u84 84),(R Z965 u84 84)⟩,⟨Z1933,(R Z5301 u84 84),Z1933,Z1933⟩,⟨(R (R (R Z2882 u24 24) u40 40) u52 52),(R Z6827 u118 118),(R (R (R Z2882 u24 24) u40 40) u52 52),(R (R (R Z2882 u24 24) u40 40) u52 52)⟩⟩,⟨⟨Z291,(R Z3984 u84 84),Z7646,Z291⟩,⟨Z1264,Z4897,Z1264,Z1264⟩,⟨(R Z2211 u47 47),Z5652,(R Z2211 u47 47),(R Z2211 u47 47)⟩,⟨Z3071,(R Z6944 u118 118),Z3071,Z3071⟩⟩,⟨⟨(R Z506 u76 76),(R Z4164 u106 106),(R (R Z7799 u40 40) u104 104),(R Z506 u76 76)⟩,⟨(R Z1389 u95 95),(R (R Z5022 u76 76) u106 106),(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨Z2354,Z6068,Z2354,Z2354⟩,⟨(R u63 Z3234 63),Z7095,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z715,Z4412,Z715,Z715⟩,⟨Z1733,(R Z5165 u106 106),Z1733,Z1733⟩,⟨(R u49 Z2607 49),(R (R Z6652 u40 40) u104 104),(R u49 Z2607 49),(R u49 Z2607 49)⟩,⟨Z3460,(R (R Z7231 u40 40) u104 104),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3761,(R Z7439 u94 94),(R u65 Z128 65)⟩,⟨Z1063,(R Z4750 u76 76),Z1063,Z1063⟩,⟨(R (R Z1976 u104 104) u118 118),Z5467,(R (R Z1976 u104 104) u118 118),(R (R Z1976 u104 104) u118 118)⟩,⟨(R u113 Z2953 113),(R Z6854 u118 118),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u79 Z335 79),Z4038,(R Z7691 u94 94),(R u79 Z335 79)⟩,⟨Z1293,(R (R Z4922 u76 76) u84 84),Z1293,Z1293⟩,⟨Z2241,Z5787,Z2241,Z2241⟩,⟨Z3109,(R (R (R Z6985 u40 40) u94 94) u104 104),Z3109,Z3109⟩⟩,⟨⟨(R Z562 u76 76),(R Z4208 u84 84),Z7836,(R Z562 u76 76)⟩,⟨(R u96 Z1421 96),(R (R Z5041 u76 76) u106 106),(R u96 Z1421 96),(R u96 Z1421 96)⟩,⟨Z2394,Z6184,Z2394,Z2394⟩,⟨(R u127 Z3260 127),(R Z7124 u94 94),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u79 Z742 79),Z4464,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1789,(R Z5219 u84 84),Z1789,Z1789⟩,⟨(R u116 Z2685 116),(R (R Z6724 u40 40) u104 104),(R u116 Z2685 116),(R u116 Z2685 116)⟩,⟨Z3515,Z7251,Z3515,Z3515⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3577,(R Z7288 u118 118),(R u65 Z21 65)⟩,⟨(R u96 (R u79 Z792 79) 96),Z4586,(R u96 (R u79 Z792 79) 96),(R u96 (R u79 Z792 79) 96)⟩,⟨(R u116 Z1854 116),(R (R Z5251 u84 84) u106 106),(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨Z2756,Z6752,Z2756,Z2756⟩⟩,⟨⟨(R (R Z193 u76 76) u84 84),Z3848,(R Z7579 u94 94),(R (R Z193 u76 76) u84 84)⟩,⟨(R (R u22 Z1100 22) u24 24),Z4799,(R (R u22 Z1100 22) u24 24),(R (R u22 Z1100 22) u24 24)⟩,⟨(R Z2134 u106 106),(R Z5552 u106 106),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨Z2998,Z6895,Z2998,Z2998⟩⟩,⟨⟨(R u1 Z414 1),(R Z4088 u76 76),(R (R Z7734 u40 40) u104 104),(R u1 Z414 1)⟩,⟨Z1322,(R Z4971 u76 76),Z1322,Z1322⟩,⟨(R (R (R Z2291 u76 76) u106 106) u112 112),(R Z5846 u106 106),(R (R (R Z2291 u76 76) u106 106) u112 112),(R (R (R Z2291 u76 76) u106 106) u112 112)⟩,⟨(R u127 Z3164 127),(R (R (R Z7020 u40 40) u104 104) u118 118),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u15 Z634 15),Z4322,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R Z1499 u95 95),(R Z5071 u84 84),(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨(R u113 Z2527 113),(R Z6441 u118 118),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3335,Z7163,Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3639,(R (R Z7351 u94 94) u118 118),(R u1 Z39 1)⟩,⟨(R (R Z913 u84 84) u86 86),(R Z4656 u106 106),(R (R Z913 u84 84) u86 86),(R (R Z913 u84 84) u86 86)⟩,⟨Z1906,(R (R Z5285 u84 84) u106 106),Z1906,Z1906⟩,⟨(R u127 Z2837 127),Z6783,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨Z247,Z3880,(R Z7625 u118 118),Z247⟩,⟨(R u96 (R u88 Z1216 88) 96),(R Z4842 u106 106),(R u96 (R u88 Z1216 88) 96),(R u96 (R u88 Z1216 88) 96)⟩,⟨Z2151,Z5585,Z2151,Z2151⟩,⟨(R u63 Z3036 63),(R Z6921 u94 94),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨Z471,Z4134,Z7759,Z471⟩,⟨Z1356,(R (R Z4995 u76 76) u106 106),Z1356,Z1356⟩,⟨Z2340,Z5996,Z2340,Z2340⟩,⟨Z3201,Z7052,Z3201,Z3201⟩⟩,⟨⟨Z692,Z4372,Z692,Z692⟩,⟨(R u96 (R u88 Z1650 88) 96),Z5129,(R u96 (R u88 Z1650 88) 96),(R u96 (R u88 Z1650 88) 96)⟩,⟨(R u49 Z2548 49),Z6552,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3420,Z7196,Z3420,Z3420⟩⟩⟩,⟨⟨⟨Z87,Z3718,Z7413,Z87⟩,⟨Z972,(R Z4733 u76 76),Z972,Z972⟩,⟨Z1943,(R Z5306 u84 84),Z1943,Z1943⟩,⟨(R u116 (R u88 Z2892 88) 116),(R Z6834 u94 94),(R u116 (R u88 Z2892 88) 116),(R u116 (R u88 Z2892 88) 116)⟩⟩,⟨⟨(R Z297 u86 86),Z3996,(R (R Z7653 u40 40) u104 104),(R Z297 u86 86)⟩,⟨Z1271,(R Z4906 u76 76),Z1271,Z1271⟩,⟨Z2218,(R Z5690 u106 106),Z2218,Z2218⟩,⟨(R Z3093 u52 52),Z6962,(R Z3093 u52 52),(R Z3093 u52 52)⟩⟩,⟨⟨(R Z510 u106 106),Z4180,(R (R Z7818 u40 40) u104 104),(R Z510 u106 106)⟩,⟨Z1394,(R Z5027 u76 76),Z1394,Z1394⟩,⟨(R u48 Z2359 48),Z6104,(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨(R u63 Z3241 63),Z7101,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R Z721 u94 94),Z4420,(R Z721 u94 94),(R Z721 u94 94)⟩,⟨Z1737,(R Z5173 u106 106),Z1737,Z1737⟩,⟨(R u116 (R u113 Z2622 113) 116),(R Z6684 u118 118),(R u116 (R u113 Z2622 113) 116),(R u116 (R u113 Z2622 113) 116)⟩,⟨Z3467,(R Z7236 u118 118),Z3467,Z3467⟩⟩⟩,⟨⟨⟨Z141,Z3765,Z7444,Z141⟩,⟨(R Z1072 u86 86),Z4759,(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R (R Z2002 u40 40) u47 47),(R Z5491 u106 106),(R (R Z2002 u40 40) u47 47),(R (R Z2002 u40 40) u47 47)⟩,⟨Z2961,(R (R Z6864 u40 40) u104 104),Z2961,Z2961⟩⟩,⟨⟨(R u79 Z344 79),Z4048,(R Z7696 u94 94),(R u79 Z344 79)⟩,⟨Z1297,(R (R Z4927 u76 76) u84 84),Z1297,Z1297⟩,⟨Z2246,(R Z5799 u106 106),Z2246,Z2246⟩,⟨Z3113,(R Z6991 u94 94),Z3113,Z3113⟩⟩,⟨⟨Z574,(R Z4222 u84 84),Z7845,Z574⟩,⟨(R (R Z1444 u76 76) u84 84),(R Z5046 u76 76),(R (R Z1444 u76 76) u84 84),(R (R Z1444 u76 76) u84 84)⟩,⟨(R Z2398 u112 112),Z6200,(R Z2398 u112 112),(R Z2398 u112 112)⟩,⟨(R u63 Z3266 63),Z7131,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u79 Z747 79),Z4476,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1799,(R Z5225 u84 84),Z1799,Z1799⟩,⟨(R u116 (R Z2695 u84 84) 116),Z6730,(R u116 (R Z2695 u84 84) 116),(R u116 (R Z2695 u84 84) 116)⟩,⟨Z3533,Z7256,Z3533,Z3533⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3589,Z7302,(R u65 Z25 65)⟩,⟨(R u49 (R u1 Z831 1) 49),Z4604,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u116 Z1864 116),(R Z5268 u84 84),(R u116 Z1864 116),(R u116 Z1864 116)⟩,⟨(R u22 Z2768 22),(R (R Z6757 u40 40) u104 104),(R u22 Z2768 22),(R u22 Z2768 22)⟩⟩,⟨⟨(R u1 Z207 1),Z3861,(R (R Z7586 u94 94) u118 118),(R u1 Z207 1)⟩,⟨(R Z1151 u24 24),Z4816,(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨Z2139,Z5564,Z2139,Z2139⟩,⟨Z3009,Z6902,Z3009,Z3009⟩⟩,⟨⟨(R u65 Z437 65),(R Z4098 u76 76),(R (R Z7741 u40 40) u104 104),(R u65 Z437 65)⟩,⟨Z1329,(R Z4976 u76 76),Z1329,Z1329⟩,⟨Z2300,Z5856,Z2300,Z2300⟩,⟨Z3177,(R Z7029 u118 118),Z3177,Z3177⟩⟩,⟨⟨(R u79 Z648 79),Z4340,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u22 Z1508 22),(R Z5095 u106 106),(R u22 Z1508 22),(R u22 Z1508 22)⟩,⟨(R u113 Z2531 113),Z6476,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3355,Z7169,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3654,Z7357,(R u1 Z44 1)⟩,⟨Z922,(R Z4672 u106 106),Z922,Z922⟩,⟨Z1920,(R Z5290 u84 84),Z1920,Z1920⟩,⟨(R u127 Z2847 127),(R Z6807 u94 94),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u22 Z263 22),Z3885,(R Z7632 u118 118),(R u22 Z263 22)⟩,⟨(R u88 (R (R Z1231 u84 84) u86 86) 88),Z4866,(R u88 (R (R Z1231 u84 84) u86 86) 88),(R u88 (R (R Z1231 u84 84) u86 86) 88)⟩,⟨Z2155,(R Z5618 u106 106),Z2155,Z2155⟩,⟨(R u127 Z3050 127),(R Z6930 u118 118),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z480,Z4142,Z7765,Z480⟩,⟨Z1366,(R Z5013 u76 76),Z1366,Z1366⟩,⟨Z2344,Z6012,Z2344,Z2344⟩,⟨(R Z3224 u118 118),Z7062,(R Z3224 u118 118),(R Z3224 u118 118)⟩⟩,⟨⟨Z696,Z4392,Z696,Z696⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5155,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u116 (R u113 Z2569 113) 116),Z6584,(R u116 (R u113 Z2569 113) 116),(R u116 (R u113 Z2569 113) 116)⟩,⟨Z3436,Z7201,Z3436,Z3436⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3729,(R Z7423 u94 94),(R u1 Z101 1)⟩,⟨(R Z991 u24 24),(R Z4739 u76 76),(R Z991 u24 24),(R Z991 u24 24)⟩,⟨Z1955,Z5421,Z1955,Z1955⟩,⟨(R u49 Z2920 49),Z6840,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u15 Z302 15),Z4004,(R (R (R Z7671 u40 40) u104 104) u118 118),(R u15 Z302 15)⟩,⟨Z1285,(R Z4912 u76 76),Z1285,Z1285⟩,⟨Z2229,Z5758,Z2229,Z2229⟩,⟨(R Z3097 u52 52),Z6970,(R Z3097 u52 52),(R Z3097 u52 52)⟩⟩,⟨⟨(R u15 Z519 15),Z4188,(R (R Z7823 u40 40) u104 104),(R u15 Z519 15)⟩,⟨Z1402,(R Z5031 u76 76),Z1402,Z1402⟩,⟨(R u48 Z2363 48),Z6132,(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨(R u127 Z3249 127),Z7108,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u15 Z727 15),Z4436,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R Z1760 u106 106),Z5186,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u113 Z2633 113),Z6714,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3495,(R Z7242 u94 94),Z3495,Z3495⟩⟩⟩,⟨⟨⟨Z160,Z3810,(R Z7466 u118 118),Z160⟩,⟨(R u22 Z1082 22),Z4766,(R u22 Z1082 22),(R u22 Z1082 22)⟩,⟨(R Z2027 u104 104),(R Z5514 u106 106),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨Z2977,(R Z6872 u118 118),Z2977,Z2977⟩⟩,⟨⟨Z354,(R (R Z4056 u76 76) u84 84),(R (R (R Z7713 u40 40) u94 94) u104 104),Z354⟩,⟨Z1301,(R (R Z4931 u76 76) u84 84),Z1301,Z1301⟩,⟨Z2252,Z5810,Z2252,Z2252⟩,⟨(R u116 Z3117 116),Z6995,(R u116 Z3117 116),(R u116 Z3117 116)⟩⟩,⟨⟨Z581,(R Z4232 u84 84),Z581,Z581⟩,⟨Z1456,(R Z5055 u76 76),Z1456,Z1456⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6232,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u63 (R u48 Z3272 48) 63),Z7136,(R u63 (R u48 Z3272 48) 63),(R u63 (R u48 Z3272 48) 63)⟩⟩,⟨⟨(R u79 Z753 79),(R Z4486 u106 106),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1815,(R Z5229 u84 84),Z1815,Z1815⟩,⟨(R u116 (R Z2699 u84 84) 116),Z6736,(R u116 (R Z2699 u84 84) 116),(R u116 (R Z2699 u84 84) 116)⟩,⟨Z3539,Z7268,Z3539,Z3539⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3559,(R (R (R Z7276 u40 40) u104 104) u118 118),(R u1 Z5 1)⟩,⟨(R u15 Z760 15),Z4502,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1827,(R Z5237 u84 84),Z1827,Z1827⟩,⟨(R u49 Z2707 49),Z6743,(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨Z167,Z3828,(R Z7481 u118 118),Z167⟩,⟨(R u22 Z1093 22),(R Z4775 u84 84),(R u22 Z1093 22),(R u22 Z1093 22)⟩,⟨Z2107,Z5530,Z2107,Z2107⟩,⟨Z2987,Z6880,Z2987,Z2987⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),(R Z4070 u76 76),(R Z7723 u94 94),(R (R Z379 u24 24) u40 40)⟩,⟨Z1306,(R Z4952 u76 76),Z1306,Z1306⟩,⟨(R u48 Z2259 48),Z5831,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨(R u63 Z3140 63),(R (R Z7002 u40 40) u104 104),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z589,(R Z4246 u84 84),Z589,Z589⟩,⟨Z1491,(R Z5063 u84 84),Z1491,Z1491⟩,⟨(R u48 (R (R Z2479 u40 40) u47 47) 48),(R Z6405 u94 94),(R u48 (R (R Z2479 u40 40) u47 47) 48),(R u48 (R (R Z2479 u40 40) u47 47) 48)⟩,⟨(R u127 (R u96 Z3297 96) 127),(R (R Z7154 u40 40) u104 104),(R u127 (R u96 Z3297 96) 127),(R u127 (R u96 Z3297 96) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3604,(R (R Z7336 u40 40) u104 104),(R u65 Z30 65)⟩,⟨Z864,(R Z4624 u106 106),Z864,Z864⟩,⟨Z1885,(R Z5274 u84 84),Z1885,Z1885⟩,⟨(R u63 Z2808 63),Z6764,(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨(R u65 Z227 65),Z3873,(R Z7603 u118 118),(R u65 Z227 65)⟩,⟨(R u88 Z1159 88),Z4823,(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨Z2144,(R Z5570 u106 106),Z2144,Z2144⟩,⟨(R Z3016 u106 106),(R (R Z6910 u40 40) u104 104),(R Z3016 u106 106),(R Z3016 u106 106)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4116 u76 76),(R (R Z7750 u40 40) u104 104),(R u65 Z449 65)⟩,⟨(R Z1337 u94 94),(R Z4983 u76 76),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨Z2326,Z5956,Z2326,Z2326⟩,⟨Z3194,Z7041,Z3194,Z3194⟩⟩,⟨⟨(R u79 Z660 79),Z4352,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1519,Z5112,Z1519,Z1519⟩,⟨(R u113 Z2536 113),(R Z6512 u94 94),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3394,(R (R Z7181 u40 40) u104 104),Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3680,(R (R Z7378 u40 40) u104 104),(R u65 Z65 65)⟩,⟨Z961,Z4700,Z961,Z961⟩,⟨Z1930,(R (R Z5296 u84 84) u106 106),Z1930,Z1930⟩,⟨Z2859,(R (R Z6822 u40 40) u104 104),Z2859,Z2859⟩⟩,⟨⟨Z284,Z3978,(R (R Z7641 u94 94) u118 118),Z284⟩,⟨Z1259,(R Z4887 u106 106),Z1259,Z1259⟩,⟨Z2189,(R Z5637 u106 106),Z2189,Z2189⟩,⟨(R u127 Z3062 127),Z6940,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z485,Z4160,(R Z7789 u118 118),Z485⟩,⟨Z1376,(R Z5019 u76 76),Z1376,Z1376⟩,⟨(R u48 Z2350 48),Z6056,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨(R (R Z3229 u94 94) u118 118),(R (R Z7075 u40 40) u104 104),(R (R Z3229 u94 94) u118 118),(R (R Z3229 u94 94) u118 118)⟩⟩,⟨⟨Z708,Z4402,Z708,Z708⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5162,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2577 113),(R (R Z6636 u40 40) u104 104),(R u113 Z2577 113),(R u113 Z2577 113)⟩,⟨Z3455,Z7226,Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3758,(R Z7432 u118 118),(R u65 Z118 65)⟩,⟨(R u22 Z1025 22),(R Z4746 u76 76),(R u22 Z1025 22),(R u22 Z1025 22)⟩,⟨(R (R Z1973 u104 104) u118 118),(R Z5436 u106 106),(R (R Z1973 u104 104) u118 118),(R (R Z1973 u104 104) u118 118)⟩,⟨(R u113 Z2946 113),(R Z6846 u118 118),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u79 Z328 79),(R Z4024 u106 106),(R Z7683 u118 118),(R u79 Z328 79)⟩,⟨Z1290,(R Z4918 u76 76),Z1290,Z1290⟩,⟨Z2237,(R Z5772 u106 106),Z2237,Z2237⟩,⟨(R u116 Z3106 116),Z6978,(R u116 Z3106 116),(R u116 Z3106 116)⟩⟩,⟨⟨(R u79 Z555 79),(R Z4202 u84 84),(R (R (R Z7832 u40 40) u104 104) u118 118),(R u79 Z555 79)⟩,⟨Z1410,(R (R Z5037 u76 76) u106 106),Z1410,Z1410⟩,⟨Z2382,(R Z6164 u118 118),Z2382,Z2382⟩,⟨(R u127 Z3255 127),(R Z7118 u94 94),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u15 Z736 15),Z4452,(R u15 Z736 15),(R u15 Z736 15)⟩,⟨Z1782,(R Z5212 u84 84),Z1782,Z1782⟩,⟨(R u116 Z2679 116),(R Z6720 u94 94),(R u116 Z2679 116),(R u116 Z2679 116)⟩,⟨Z3510,Z7248,Z3510,Z3510⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3572,Z7282,(R u1 Z18 1)⟩,⟨(R u48 (R u15 Z767 15) 48),Z4510,(R u48 (R u15 Z767 15) 48),(R u48 (R u15 Z767 15) 48)⟩,⟨(R u116 Z1847 116),(R Z5244 u84 84),(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R u113 Z2744 113),Z6748,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R Z190 u84 84),Z3832,(R Z7567 u94 94),(R Z190 u84 84)⟩,⟨(R (R u22 Z1097 22) u24 24),(R Z4781 u84 84),(R (R u22 Z1097 22) u24 24),(R (R u22 Z1097 22) u24 24)⟩,⟨(R Z2130 u106 106),Z5548,(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨Z2991,(R Z6890 u94 94),Z2991,Z2991⟩⟩,⟨⟨(R Z401 u104 104),(R Z4082 u76 76),(R Z7729 u94 94),(R Z401 u104 104)⟩,⟨Z1316,(R Z4966 u76 76),Z1316,Z1316⟩,⟨Z2266,(R Z5841 u106 106),Z2266,Z2266⟩,⟨(R u127 Z3154 127),(R (R Z7016 u40 40) u104 104),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u15 Z621 15),Z4314,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R (R Z1495 u94 94) u95 95),(R Z5067 u84 84),(R (R Z1495 u94 94) u95 95),(R (R Z1495 u94 94) u95 95)⟩,⟨(R u49 Z2524 49),(R (R Z6424 u40 40) u104 104),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3319,Z7159,Z3319,Z3319⟩⟩⟩,⟨⟨⟨Z35,Z3633,(R (R (R Z7346 u40 40) u94 94) u104 104),Z35⟩,⟨Z888,Z4644,Z888,Z888⟩,⟨Z1900,(R Z5282 u84 84),Z1900,Z1900⟩,⟨(R u63 Z2823 63),(R Z6777 u118 118),(R u63 Z2823 63),(R u63 Z2823 63)⟩⟩,⟨⟨(R u65 Z238 65),Z3877,(R (R Z7617 u40 40) u104 104),(R u65 Z238 65)⟩,⟨Z1168,(R Z4831 u106 106),Z1168,Z1168⟩,⟨Z2148,Z5579,Z2148,Z2148⟩,⟨(R u63 Z3023 63),(R Z6915 u118 118),(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨Z459,(R Z4124 u84 84),Z7755,Z459⟩,⟨Z1341,(R Z4989 u76 76),Z1341,Z1341⟩,⟨Z2330,Z5980,Z2330,Z2330⟩,⟨Z3198,Z7047,Z3198,Z3198⟩⟩,⟨⟨Z689,Z4366,Z689,Z689⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5118,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2540 113),Z6537,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3412,(R Z7191 u94 94),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3704,(R Z7390 u118 118),(R u65 Z69 65)⟩,⟨(R Z966 u84 84),Z4726,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1934,(R Z5302 u84 84),Z1934,Z1934⟩,⟨(R (R Z2883 u24 24) u40 40),Z6828,(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩⟩,⟨⟨(R Z294 u86 86),Z3990,Z7647,(R Z294 u86 86)⟩,⟨Z1265,Z4901,Z1265,Z1265⟩,⟨(R Z2212 u47 47),(R Z5673 u106 106),(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨Z3081,Z6945,Z3081,Z3081⟩⟩,⟨⟨(R (R Z507 u76 76) u106 106),Z4168,(R (R (R Z7801 u40 40) u104 104) u118 118),(R (R Z507 u76 76) u106 106)⟩,⟨(R Z1390 u95 95),(R Z5023 u76 76),(R Z1390 u95 95),(R Z1390 u95 95)⟩,⟨Z2355,(R (R Z6076 u40 40) u104 104),Z2355,Z2355⟩,⟨(R u63 Z3236 63),(R Z7096 u94 94),(R u63 Z3236 63),(R u63 Z3236 63)⟩⟩,⟨⟨(R Z718 u94 94),Z4414,(R Z718 u94 94),(R Z718 u94 94)⟩,⟨Z1734,Z5169,Z1734,Z1734⟩,⟨(R u49 Z2608 49),Z6656,(R u49 Z2608 49),(R u49 Z2608 49)⟩,⟨Z3463,Z7232,Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3762,(R Z7440 u94 94),(R u65 Z129 65)⟩,⟨Z1064,(R Z4751 u84 84),Z1064,Z1064⟩,⟨Z1977,(R Z5474 u106 106),Z1977,Z1977⟩,⟨(R u113 Z2955 113),(R (R Z6856 u40 40) u104 104),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u79 Z340 79),Z4040,(R Z7692 u94 94),(R u79 Z340 79)⟩,⟨Z1294,(R (R Z4923 u76 76) u84 84),Z1294,Z1294⟩,⟨Z2242,(R Z5789 u106 106),Z2242,Z2242⟩,⟨Z3110,(R Z6987 u94 94),Z3110,Z3110⟩⟩,⟨⟨Z567,(R Z4214 u84 84),(R Z7838 u118 118),Z567⟩,⟨Z1424,(R Z5042 u76 76),Z1424,Z1424⟩,⟨(R (R Z2395 u106 106) u112 112),Z6188,(R (R Z2395 u106 106) u112 112),(R (R Z2395 u106 106) u112 112)⟩,⟨(R u127 (R Z3263 u95 95) 127),(R (R Z7126 u94 94) u118 118),(R u127 (R Z3263 u95 95) 127),(R u127 (R Z3263 u95 95) 127)⟩⟩,⟨⟨(R u79 Z743 79),Z4466,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1796,(R Z5220 u84 84),Z1796,Z1796⟩,⟨(R u116 Z2687 116),Z6726,(R u116 Z2687 116),(R u116 Z2687 116)⟩,⟨Z3527,Z7252,Z3527,Z3527⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3578,(R Z7292 u118 118),(R u65 Z22 65)⟩,⟨(R u49 (R u1 Z821 1) 49),Z4592,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u116 Z1858 116),(R Z5255 u84 84),(R u116 Z1858 116),(R u116 Z1858 116)⟩,⟨(R u22 Z2757 22),(R Z6753 u94 94),(R u22 Z2757 22),(R u22 Z2757 22)⟩⟩,⟨⟨Z194,Z3854,(R (R (R Z7581 u40 40) u94 94) u104 104),Z194⟩,⟨(R (R u22 Z1102 22) u24 24),(R Z4806 u106 106),(R (R u22 Z1102 22) u24 24),(R (R u22 Z1102 22) u24 24)⟩,⟨Z2135,Z5556,Z2135,Z2135⟩,⟨Z3002,Z6896,Z3002,Z3002⟩⟩,⟨⟨(R u1 Z415 1),(R Z4092 u76 76),Z7735,(R u1 Z415 1)⟩,⟨Z1323,(R (R Z4972 u76 76) u106 106),Z1323,Z1323⟩,⟨(R (R Z2292 u76 76) u106 106),(R Z5850 u106 106),(R (R Z2292 u76 76) u106 106),(R (R Z2292 u76 76) u106 106)⟩,⟨(R u127 Z3165 127),(R (R Z7021 u40 40) u104 104),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u79 Z645 79),Z4332,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u22 Z1505 22),(R Z5072 u84 84),(R u22 Z1505 22),(R u22 Z1505 22)⟩,⟨(R u113 Z2528 113),Z6448,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3341,(R Z7165 u118 118),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3641,(R Z7352 u94 94),(R u1 Z40 1)⟩,⟨(R Z914 u84 84),(R Z4661 u106 106),(R Z914 u84 84),(R Z914 u84 84)⟩,⟨Z1911,(R Z5286 u84 84),Z1911,Z1911⟩,⟨(R u127 Z2840 127),(R (R Z6786 u40 40) u104 104),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u22 Z259 22),Z3881,Z7626,(R u22 Z259 22)⟩,⟨(R u96 (R u88 Z1217 88) 96),Z4859,(R u96 (R u88 Z1217 88) 96),(R u96 (R u88 Z1217 88) 96)⟩,⟨Z2152,Z5586,Z2152,Z2152⟩,⟨(R u63 Z3037 63),Z6922,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z472,Z4136,(R Z7761 u118 118),Z472⟩,⟨Z1362,(R Z4999 u76 76),Z1362,Z1362⟩,⟨Z2341,Z6000,Z2341,Z2341⟩,⟨Z3203,(R Z7057 u94 94),Z3203,Z3203⟩⟩,⟨⟨Z693,Z4374,Z693,Z693⟩,⟨(R u96 (R (R Z1655 u94 94) u95 95) 96),(R Z5131 u106 106),(R u96 (R (R Z1655 u94 94) u95 95) 96),(R u96 (R (R Z1655 u94 94) u95 95) 96)⟩,⟨(R u49 Z2549 49),(R Z6564 u118 118),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3432,Z7197,Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3719,Z7417,(R u1 Z89 1)⟩,⟨Z973,(R (R Z4734 u76 76) u84 84),Z973,Z973⟩,⟨Z1944,(R Z5310 u84 84),Z1944,Z1944⟩,⟨(R u116 (R u88 Z2903 88) 116),(R Z6835 u94 94),(R u116 (R u88 Z2903 88) 116),(R u116 (R u88 Z2903 88) 116)⟩⟩,⟨⟨(R Z298 u86 86),Z3998,(R (R Z7667 u40 40) u104 104),(R Z298 u86 86)⟩,⟨Z1273,(R Z4907 u76 76),Z1273,Z1273⟩,⟨Z2219,(R Z5692 u106 106),Z2219,Z2219⟩,⟨Z3094,(R (R Z6964 u40 40) u104 104),Z3094,Z3094⟩⟩,⟨⟨(R (R Z511 u76 76) u106 106),Z4182,(R (R Z7819 u40 40) u104 104),(R (R Z511 u76 76) u106 106)⟩,⟨Z1396,(R Z5028 u76 76),Z1396,Z1396⟩,⟨(R u48 Z2360 48),Z6120,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨(R u63 Z3245 63),Z7102,(R u63 Z3245 63),(R u63 Z3245 63)⟩⟩,⟨⟨(R Z722 u94 94),Z4422,(R Z722 u94 94),(R Z722 u94 94)⟩,⟨Z1750,(R Z5175 u106 106),Z1750,Z1750⟩,⟨(R u116 (R u113 Z2623 113) 116),Z6688,(R u116 (R u113 Z2623 113) 116),(R u116 (R u113 Z2623 113) 116)⟩,⟨Z3488,Z7237,Z3488,Z3488⟩⟩⟩,⟨⟨⟨Z150,Z3771,(R (R Z7446 u40 40) u104 104),Z150⟩,⟨(R Z1074 u86 86),Z4760,(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z2015,(R Z5492 u106 106),Z2015,Z2015⟩,⟨Z2965,(R (R (R Z6867 u40 40) u104 104) u118 118),Z2965,Z2965⟩⟩,⟨⟨(R u79 Z346 79),(R Z4050 u76 76),(R (R (R Z7698 u40 40) u94 94) u104 104),(R u79 Z346 79)⟩,⟨Z1298,(R (R Z4928 u76 76) u84 84),Z1298,Z1298⟩,⟨(R u48 Z2247 48),(R Z5800 u106 106),(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨(R u116 Z3114 116),Z6992,(R u116 Z3114 116),(R u116 Z3114 116)⟩⟩,⟨⟨Z576,(R Z4224 u84 84),(R Z7848 u118 118),Z576⟩,⟨Z1447,(R Z5048 u76 76),Z1447,Z1447⟩,⟨(R (R Z2400 u106 106) u112 112),(R (R Z6208 u40 40) u104 104),(R (R Z2400 u106 106) u112 112),(R (R Z2400 u106 106) u112 112)⟩,⟨(R u63 (R u48 Z3267 48) 63),Z7132,(R u63 (R u48 Z3267 48) 63),(R u63 (R u48 Z3267 48) 63)⟩⟩,⟨⟨(R u79 Z748 79),Z4478,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1800,(R Z5226 u84 84),Z1800,Z1800⟩,⟨(R u116 (R Z2696 u84 84) 116),Z6731,(R u116 (R Z2696 u84 84) 116),(R u116 (R Z2696 u84 84) 116)⟩,⟨Z3534,(R (R Z7258 u40 40) u104 104),Z3534,Z3534⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3591,Z7303,(R u65 Z26 65)⟩,⟨(R u113 (R u65 Z847 65) 113),Z4612,(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨(R Z1866 u104 104),(R Z5269 u84 84),(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨(R u22 Z2769 22),Z6759,(R u22 Z2769 22),(R u22 Z2769 22)⟩⟩,⟨⟨(R u1 Z212 1),Z3863,(R Z7587 u94 94),(R u1 Z212 1)⟩,⟨(R Z1153 u24 24),Z4817,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2140,Z5565,Z2140,Z2140⟩,⟨(R Z3012 u106 106),Z6905,(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4100 u76 76),Z7744,(R u65 Z440 65)⟩,⟨Z1330,(R Z4977 u76 76),Z1330,Z1330⟩,⟨Z2312,Z5860,Z2312,Z2312⟩,⟨Z3182,Z7030,Z3182,Z3182⟩⟩,⟨⟨(R u79 Z656 79),(R Z4342 u106 106),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u22 Z1509 22),Z5106,(R u22 Z1509 22),(R u22 Z1509 22)⟩,⟨(R u113 Z2532 113),(R Z6488 u118 118),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3357,(R Z7172 u118 118),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3656,Z7361,(R u1 Z45 1)⟩,⟨Z925,Z4676,Z925,Z925⟩,⟨Z1922,(R Z5291 u84 84),Z1922,Z1922⟩,⟨(R u127 Z2849 127),Z6813,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u22 Z267 22),Z3886,(R Z7633 u94 94),(R u22 Z267 22)⟩,⟨Z1235,(R Z4869 u106 106),Z1235,Z1235⟩,⟨Z2156,Z5623,Z2156,Z2156⟩,⟨(R u127 Z3051 127),Z6933,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z481,Z4144,(R Z7768 u118 118),Z481⟩,⟨Z1369,(R (R Z5014 u76 76) u106 106),Z1369,Z1369⟩,⟨Z2345,(R Z6024 u118 118),Z2345,Z2345⟩,⟨(R (R Z3225 u94 94) u118 118),Z7063,(R (R Z3225 u94 94) u118 118),(R (R Z3225 u94 94) u118 118)⟩⟩,⟨⟨Z697,(R Z4394 u106 106),Z697,Z697⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5157,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u116 (R u113 Z2570 113) 116),(R Z6596 u118 118),(R u116 (R u113 Z2570 113) 116),(R u116 (R u113 Z2570 113) 116)⟩,⟨Z3437,Z7215,Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3733,Z7424,(R u1 Z104 1)⟩,⟨(R (R Z992 u24 24) u52 52),(R Z4741 u76 76),(R (R Z992 u24 24) u52 52),(R (R Z992 u24 24) u52 52)⟩,⟨Z1957,Z5422,Z1957,Z1957⟩,⟨(R u49 Z2921 49),(R (R Z6841 u40 40) u104 104),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u15 Z305 15),Z4010,(R (R Z7672 u40 40) u104 104),(R u15 Z305 15)⟩,⟨Z1286,(R Z4913 u76 76),Z1286,Z1286⟩,⟨Z2230,Z5759,Z2230,Z2230⟩,⟨(R u116 Z3099 116),(R Z6971 u94 94),(R u116 Z3099 116),(R u116 Z3099 116)⟩⟩,⟨⟨(R u15 Z525 15),(R Z4194 u84 84),(R (R (R Z7825 u40 40) u104 104) u118 118),(R u15 Z525 15)⟩,⟨Z1403,(R Z5033 u76 76),Z1403,Z1403⟩,⟨(R u48 Z2364 48),Z6140,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨(R u127 Z3250 127),(R (R Z7111 u40 40) u104 104),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u15 Z728 15),Z4440,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1761,Z5190,Z1761,Z1761⟩,⟨(R u113 Z2634 113),Z6715,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3496,(R Z7243 u94 94),Z3496,Z3496⟩⟩⟩,⟨⟨⟨Z161,Z3813,(R (R Z7468 u40 40) u104 104),Z161⟩,⟨(R u22 Z1083 22),(R Z4770 u84 84),(R u22 Z1083 22),(R u22 Z1083 22)⟩,⟨(R Z2028 u104 104),Z5515,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨Z2978,Z6873,Z2978,Z2978⟩⟩,⟨⟨(R Z374 u24 24),(R Z4062 u76 76),(R (R (R Z7714 u40 40) u94 94) u104 104),(R Z374 u24 24)⟩,⟨Z1302,(R (R Z4932 u76 76) u84 84),Z1302,Z1302⟩,⟨(R u48 Z2253 48),Z5816,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3120,Z6996,Z3120,Z3120⟩⟩,⟨⟨Z585,(R Z4234 u84 84),Z585,Z585⟩,⟨Z1470,(R Z5056 u76 76),Z1470,Z1470⟩,⟨(R u48 (R (R Z2475 u40 40) u47 47) 48),Z6256,(R u48 (R (R Z2475 u40 40) u47 47) 48),(R u48 (R (R Z2475 u40 40) u47 47) 48)⟩,⟨(R u127 Z3291 127),(R (R Z7145 u40 40) u104 104),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u79 Z755 79),(R Z4488 u106 106),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1817,(R Z5230 u84 84),Z1817,Z1817⟩,⟨Z2700,(R Z6737 u94 94),Z2700,Z2700⟩,⟨Z3540,(R Z7270 u118 118),Z3540,Z3540⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3560,(R (R Z7277 u40 40) u104 104),(R u1 Z6 1)⟩,⟨(R u48 (R u15 Z762 15) 48),Z4504,(R u48 (R u15 Z762 15) 48),(R u48 (R u15 Z762 15) 48)⟩,⟨Z1833,(R Z5238 u84 84),Z1833,Z1833⟩,⟨(R u113 Z2738 113),Z6744,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨Z174,Z3829,(R Z7484 u118 118),Z174⟩,⟨(R u22 Z1094 22),(R Z4776 u84 84),(R u22 Z1094 22),(R u22 Z1094 22)⟩,⟨Z2108,Z5531,Z2108,Z2108⟩,⟨Z2988,(R Z6883 u118 118),Z2988,Z2988⟩⟩,⟨⟨(R u88 Z382 88),(R Z4072 u76 76),(R (R Z7725 u94 94) u118 118),(R u88 Z382 88)⟩,⟨Z1307,(R Z4957 u76 76),Z1307,Z1307⟩,⟨(R u48 Z2260 48),Z5837,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨(R u127 Z3151 127),(R (R Z7009 u40 40) u104 104),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z590,(R Z4248 u84 84),Z590,Z590⟩,⟨Z1492,(R Z5064 u84 84),Z1492,Z1492⟩,⟨(R u49 Z2509 49),(R Z6408 u94 94),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 (R u96 Z3299 96) 127),(R (R (R Z7156 u40 40) u104 104) u118 118),(R u127 (R u96 Z3299 96) 127),(R u127 (R u96 Z3299 96) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3613,Z7338,(R u65 Z31 65)⟩,⟨(R u22 Z875 22),Z4628,(R u22 Z875 22),(R u22 Z875 22)⟩,⟨Z1886,(R Z5275 u84 84),Z1886,Z1886⟩,⟨(R u63 Z2811 63),(R Z6768 u94 94),(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨(R u65 Z232 65),Z3874,(R (R Z7612 u40 40) u104 104),(R u65 Z232 65)⟩,⟨(R u88 Z1161 88),Z4824,(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z2145,(R Z5571 u106 106),Z2145,Z2145⟩,⟨(R Z3017 u106 106),Z6911,(R Z3017 u106 106),(R Z3017 u106 106)⟩⟩,⟨⟨(R u65 Z450 65),(R Z4118 u76 76),(R (R (R Z7752 u40 40) u104 104) u118 118),(R u65 Z450 65)⟩,⟨Z1338,(R (R Z4984 u76 76) u106 106),Z1338,Z1338⟩,⟨Z2327,Z5960,Z2327,Z2327⟩,⟨Z3195,(R Z7042 u94 94),Z3195,Z3195⟩⟩,⟨⟨Z669,Z4360,Z669,Z669⟩,⟨(R u22 Z1520 22),Z5113,(R u22 Z1520 22),(R u22 Z1520 22)⟩,⟨(R u113 Z2537 113),(R Z6516 u94 94),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3395,Z7183,Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3682,(R (R (R Z7381 u40 40) u104 104) u118 118),(R u65 Z66 65)⟩,⟨Z962,Z4704,Z962,Z962⟩,⟨Z1931,(R (R Z5297 u84 84) u106 106),Z1931,Z1931⟩,⟨(R (R Z2880 u40 40) u52 52),Z6824,(R (R Z2880 u40 40) u52 52),(R (R Z2880 u40 40) u52 52)⟩⟩,⟨⟨Z286,Z3980,(R Z7642 u94 94),Z286⟩,⟨Z1260,(R Z4888 u106 106),Z1260,Z1260⟩,⟨Z2191,Z5640,Z2191,Z2191⟩,⟨(R u127 Z3063 127),Z6941,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z491,(R Z4161 u106 106),(R (R Z7797 u40 40) u104 104),Z491⟩,⟨Z1381,(R Z5020 u76 76),Z1381,Z1381⟩,⟨(R u48 Z2351 48),Z6061,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨(R u63 Z3232 63),Z7077,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z710,Z4404,Z710,Z710⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5163,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2594,(R (R Z6640 u40 40) u104 104),Z2594,Z2594⟩,⟨Z3456,(R Z7227 u94 94),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3759,(R Z7434 u94 94),(R u65 Z126 65)⟩,⟨(R u22 Z1031 22),(R Z4748 u76 76),(R u22 Z1031 22),(R u22 Z1031 22)⟩,⟨(R (R Z1974 u104 104) u118 118),(R Z5447 u106 106),(R (R Z1974 u104 104) u118 118),(R (R Z1974 u104 104) u118 118)⟩,⟨(R u113 Z2947 113),Z6847,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u79 Z331 79),Z4028,(R Z7689 u94 94),(R u79 Z331 79)⟩,⟨Z1291,(R Z4919 u76 76),Z1291,Z1291⟩,⟨Z2238,(R Z5773 u106 106),Z2238,Z2238⟩,⟨Z3107,(R Z6980 u118 118),Z3107,Z3107⟩⟩,⟨⟨(R u79 Z556 79),(R Z4204 u84 84),Z7833,(R u79 Z556 79)⟩,⟨Z1414,(R (R Z5039 u76 76) u106 106),Z1414,Z1414⟩,⟨Z2383,Z6168,Z2383,Z2383⟩,⟨(R u127 Z3257 127),(R (R (R Z7121 u40 40) u94 94) u104 104),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u15 Z738 15),Z4458,(R u15 Z738 15),(R u15 Z738 15)⟩,⟨Z1787,(R Z5214 u84 84),Z1787,Z1787⟩,⟨(R u116 Z2681 116),Z6721,(R u116 Z2681 116),(R u116 Z2681 116)⟩,⟨Z3512,Z7249,Z3512,Z3512⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3574,(R Z7285 u118 118),(R u65 Z19 65)⟩,⟨(R u79 Z786 79),Z4512,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u116 Z1852 116),(R Z5245 u84 84),(R u116 Z1852 116),(R u116 Z1852 116)⟩,⟨(R u113 Z2745 113),Z6749,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),Z3842,Z7577,(R (R Z191 u76 76) u84 84)⟩,⟨(R (R u22 Z1098 22) u24 24),(R Z4782 u84 84),(R (R u22 Z1098 22) u24 24),(R (R u22 Z1098 22) u24 24)⟩,⟨(R Z2131 u106 106),Z5550,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨Z2992,Z6891,Z2992,Z2992⟩⟩,⟨⟨Z406,(R Z4084 u76 76),(R (R Z7732 u94 94) u118 118),Z406⟩,⟨Z1317,(R Z4969 u76 76),Z1317,Z1317⟩,⟨Z2276,(R Z5842 u106 106),Z2276,Z2276⟩,⟨(R u127 Z3162 127),(R (R Z7017 u40 40) u104 104),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u15 Z622 15),Z4318,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R (R Z1496 u94 94) u95 95),(R Z5068 u84 84),(R (R Z1496 u94 94) u95 95),(R (R Z1496 u94 94) u95 95)⟩,⟨(R u113 Z2525 113),Z6428,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3324,(R Z7161 u118 118),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3635,(R Z7348 u94 94),(R u1 Z37 1)⟩,⟨(R (R Z911 u84 84) u86 86),Z4648,(R (R Z911 u84 84) u86 86),(R (R Z911 u84 84) u86 86)⟩,⟨Z1901,(R Z5283 u84 84),Z1901,Z1901⟩,⟨(R u63 Z2826 63),Z6781,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u65 Z239 65),Z3878,(R Z7621 u118 118),(R u65 Z239 65)⟩,⟨Z1171,Z4835,Z1171,Z1171⟩,⟨Z2149,Z5580,Z2149,Z2149⟩,⟨(R u63 Z3024 63),Z6916,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z460,Z4130,(R Z7757 u118 118),Z460⟩,⟨Z1343,(R Z4990 u76 76),Z1343,Z1343⟩,⟨Z2338,Z5984,Z2338,Z2338⟩,⟨Z3199,Z7048,Z3199,Z3199⟩⟩,⟨⟨Z690,Z4368,Z690,Z690⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5120 u106 106),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2546 49),(R (R Z6544 u40 40) u104 104),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3417,Z7192,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3710,Z7391,(R u65 Z70 65)⟩,⟨(R Z967 u84 84),Z4728,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1941,(R Z5304 u84 84),Z1941,Z1941⟩,⟨(R (R (R Z2884 u24 24) u40 40) u52 52),(R Z6829 u94 94),(R (R (R Z2884 u24 24) u40 40) u52 52),(R (R (R Z2884 u24 24) u40 40) u52 52)⟩⟩,⟨⟨Z295,Z3992,(R Z7650 u118 118),Z295⟩,⟨Z1267,Z4903,Z1267,Z1267⟩,⟨(R Z2214 u47 47),Z5677,(R Z2214 u47 47),(R Z2214 u47 47)⟩,⟨Z3087,(R Z6960 u94 94),Z3087,Z3087⟩⟩,⟨⟨(R (R Z508 u76 76) u106 106),Z4172,(R (R Z7802 u40 40) u104 104),(R (R Z508 u76 76) u106 106)⟩,⟨(R Z1392 u95 95),(R Z5024 u76 76),(R Z1392 u95 95),(R Z1392 u95 95)⟩,⟨Z2356,Z6084,Z2356,Z2356⟩,⟨(R u63 Z3237 63),Z7097,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z719,Z4416,Z719,Z719⟩,⟨Z1735,Z5170,Z1735,Z1735⟩,⟨(R u49 Z2610 49),(R Z6668 u118 118),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3464,Z7233,Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3763,(R (R Z7442 u94 94) u118 118),(R u65 Z130 65)⟩,⟨(R Z1070 u86 86),Z4754,(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z1989,(R Z5481 u106 106),Z1989,Z1989⟩,⟨(R u113 Z2956 113),(R Z6861 u118 118),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u79 Z341 79),Z4044,(R Z7693 u94 94),(R u79 Z341 79)⟩,⟨Z1295,(R (R Z4924 u76 76) u84 84),Z1295,Z1295⟩,⟨(R u48 Z2243 48),(R Z5796 u106 106),(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨(R u116 Z3111 116),(R Z6988 u94 94),(R u116 Z3111 116),(R u116 Z3111 116)⟩⟩,⟨⟨Z569,(R Z4216 u84 84),Z7839,Z569⟩,⟨(R u96 Z1427 96),(R Z5044 u76 76),(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨(R (R Z2396 u106 106) u112 112),(R Z6192 u94 94),(R (R Z2396 u106 106) u112 112),(R (R Z2396 u106 106) u112 112)⟩,⟨Z3264,(R Z7127 u94 94),Z3264,Z3264⟩⟩,⟨⟨(R u79 Z744 79),Z4468,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1797,(R Z5222 u84 84),Z1797,Z1797⟩,⟨(R u116 Z2690 116),Z6727,(R u116 Z2690 116),(R u116 Z2690 116)⟩,⟨Z3528,Z7253,Z3528,Z3528⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3579,Z7295,(R u65 Z23 65)⟩,⟨(R u49 (R u1 Z827 1) 49),(R Z4596 u106 106),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1859,(R Z5256 u84 84),Z1859,Z1859⟩,⟨Z2761,Z6754,Z2761,Z2761⟩⟩,⟨⟨(R u1 Z200 1),Z3858,(R Z7583 u94 94),(R u1 Z200 1)⟩,⟨Z1129,Z4813,Z1129,Z1129⟩,⟨Z2137,Z5557,Z2137,Z2137⟩,⟨Z3004,Z6900,Z3004,Z3004⟩⟩,⟨⟨(R u1 Z426 1),(R (R Z4094 u76 76) u106 106),Z7737,(R u1 Z426 1)⟩,⟨Z1324,(R Z4973 u76 76),Z1324,Z1324⟩,⟨(R (R (R Z2294 u76 76) u106 106) u112 112),(R Z5851 u106 106),(R (R (R Z2294 u76 76) u106 106) u112 112),(R (R (R Z2294 u76 76) u106 106) u112 112)⟩,⟨(R u127 Z3166 127),Z7026,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u79 Z646 79),Z4336,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1506,Z5088,Z1506,Z1506⟩,⟨(R u113 Z2529 113),(R Z6452 u94 94),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3351,Z7166,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3642,(R (R Z7355 u40 40) u104 104),(R u1 Z42 1)⟩,⟨(R Z915 u86 86),(R Z4664 u106 106),(R Z915 u86 86),(R Z915 u86 86)⟩,⟨Z1918,(R Z5287 u84 84),Z1918,Z1918⟩,⟨(R u127 Z2841 127),Z6788,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u22 Z261 22),Z3883,(R Z7628 u118 118),(R u22 Z261 22)⟩,⟨(R u88 Z1218 88),(R Z4861 u106 106),(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨Z2153,Z5596,Z2153,Z2153⟩,⟨(R u127 Z3045 127),(R (R Z6925 u40 40) u104 104),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z475,Z4138,Z7762,Z475⟩,⟨Z1363,(R Z5000 u76 76),Z1363,Z1363⟩,⟨Z2342,(R (R Z6004 u40 40) u104 104),Z2342,Z2342⟩,⟨Z3209,Z7058,Z3209,Z3209⟩⟩,⟨⟨Z694,Z4384,Z694,Z694⟩,⟨Z1659,Z5148,Z1659,Z1659⟩,⟨(R u49 Z2550 49),Z6568,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3433,Z7198,Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3722,(R Z7421 u118 118),(R u1 Z91 1)⟩,⟨Z978,(R Z4737 u76 76),Z978,Z978⟩,⟨(R Z1948 u40 40),(R Z5311 u84 84),(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨Z2912,(R (R Z6837 u94 94) u118 118),Z2912,Z2912⟩⟩,⟨⟨(R Z299 u86 86),Z4000,(R (R Z7668 u40 40) u104 104),(R Z299 u86 86)⟩,⟨Z1282,(R Z4908 u76 76),Z1282,Z1282⟩,⟨Z2224,Z5701,Z2224,Z2224⟩,⟨(R Z3095 u52 52),Z6965,(R Z3095 u52 52),(R Z3095 u52 52)⟩⟩,⟨⟨Z512,Z4184,(R (R (R Z7821 u40 40) u104 104) u118 118),Z512⟩,⟨Z1397,(R (R Z5029 u76 76) u106 106),Z1397,Z1397⟩,⟨(R u48 Z2361 48),Z6124,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨(R u63 (R Z3247 u47 47) 63),Z7106,(R u63 (R Z3247 u47 47) 63),(R u63 (R Z3247 u47 47) 63)⟩⟩,⟨⟨(R Z723 u94 94),Z4424,(R Z723 u94 94),(R Z723 u94 94)⟩,⟨Z1751,(R Z5176 u106 106),Z1751,Z1751⟩,⟨(R u116 (R u113 Z2624 113) 116),(R Z6712 u118 118),(R u116 (R u113 Z2624 113) 116),(R u116 (R u113 Z2624 113) 116)⟩,⟨Z3489,(R Z7240 u94 94),Z3489,Z3489⟩⟩⟩,⟨⟨⟨Z158,Z3773,(R Z7451 u118 118),Z158⟩,⟨Z1075,(R Z4761 u106 106),Z1075,Z1075⟩,⟨(R Z2024 u104 104),(R Z5493 u106 106),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨Z2968,(R (R Z6868 u40 40) u104 104),Z2968,Z2968⟩⟩,⟨⟨Z349,(R Z4052 u76 76),(R (R (R Z7705 u40 40) u94 94) u104 104),Z349⟩,⟨Z1299,(R (R Z4929 u76 76) u84 84),Z1299,Z1299⟩,⟨(R u48 Z2248 48),(R Z5801 u106 106),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨(R u116 Z3115 116),Z6993,(R u116 Z3115 116),(R u116 Z3115 116)⟩⟩,⟨⟨Z579,(R (R Z4226 u84 84) u106 106),(R Z7851 u118 118),Z579⟩,⟨Z1452,(R Z5050 u76 76),Z1452,Z1452⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6212,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u63 Z3269 63),Z7133,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u79 Z750 79),Z4480,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1812,(R Z5227 u84 84),Z1812,Z1812⟩,⟨(R u116 (R Z2697 u84 84) 116),Z6733,(R u116 (R Z2697 u84 84) 116),(R u116 (R Z2697 u84 84) 116)⟩,⟨Z3536,Z7260,Z3536,Z3536⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3593,(R Z7305 u118 118),(R u65 Z27 65)⟩,⟨(R u113 (R u65 Z853 65) 113),Z4615,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1871,(R (R Z5270 u84 84) u106 106),Z1871,Z1871⟩,⟨(R u22 Z2773 22),Z6760,(R u22 Z2773 22),(R u22 Z2773 22)⟩⟩,⟨⟨(R u65 Z221 65),Z3864,(R (R Z7590 u40 40) u104 104),(R u65 Z221 65)⟩,⟨(R Z1154 u24 24),Z4818,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2141,(R Z5566 u106 106),Z2141,Z2141⟩,⟨Z3013,(R Z6906 u94 94),Z3013,Z3013⟩⟩,⟨⟨(R u65 Z441 65),(R Z4104 u76 76),(R Z7746 u118 118),(R u65 Z441 65)⟩,⟨Z1334,(R Z4978 u76 76),Z1334,Z1334⟩,⟨Z2313,Z5862,Z2313,Z2313⟩,⟨Z3183,(R Z7032 u118 118),Z3183,Z3183⟩⟩,⟨⟨(R u79 Z657 79),(R Z4344 u106 106),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1510,Z5107,Z1510,Z1510⟩,⟨(R u113 Z2533 113),Z6492,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3359,Z7173,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3661,(R (R Z7363 u40 40) u104 104),(R u65 Z62 65)⟩,⟨Z926,Z4684,Z926,Z926⟩,⟨Z1923,(R (R Z5292 u84 84) u106 106),Z1923,Z1923⟩,⟨(R u127 Z2850 127),(R Z6816 u118 118),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨Z275,Z3915,(R (R (R Z7636 u40 40) u94 94) u104 104),Z275⟩,⟨Z1236,(R Z4883 u106 106),Z1236,Z1236⟩,⟨Z2157,(R Z5632 u106 106),Z2157,Z2157⟩,⟨(R u127 Z3056 127),Z6934,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z482,Z4152,(R (R Z7776 u40 40) u104 104),Z482⟩,⟨Z1370,(R Z5015 u76 76),Z1370,Z1370⟩,⟨Z2347,Z6028,Z2347,Z2347⟩,⟨(R Z3226 u94 94),Z7067,(R Z3226 u94 94),(R Z3226 u94 94)⟩⟩,⟨⟨Z702,(R Z4396 u106 106),Z702,Z702⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5158 u106 106),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u116 (R u113 Z2571 113) 116),(R (R Z6604 u40 40) u104 104),(R u116 (R u113 Z2571 113) 116),(R u116 (R u113 Z2571 113) 116)⟩,⟨Z3451,(R Z7216 u94 94),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3735,(R (R Z7427 u40 40) u104 104),(R u65 Z115 65)⟩,⟨(R (R Z995 u24 24) u52 52),(R Z4742 u76 76),(R (R Z995 u24 24) u52 52),(R (R Z995 u24 24) u52 52)⟩,⟨Z1959,(R Z5424 u106 106),Z1959,Z1959⟩,⟨(R u49 Z2932 49),Z6842,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u15 Z308 15),Z4012,Z7677,(R u15 Z308 15)⟩,⟨Z1287,(R (R Z4914 u76 76) u106 106),Z1287,Z1287⟩,⟨Z2231,Z5760,Z2231,Z2231⟩,⟨Z3100,Z6972,Z3100,Z3100⟩⟩,⟨⟨(R u15 Z531 15),(R Z4196 u84 84),(R (R Z7826 u40 40) u104 104),(R u15 Z531 15)⟩,⟨Z1404,(R Z5034 u76 76),Z1404,Z1404⟩,⟨Z2365,(R (R Z6144 u40 40) u104 104),Z2365,Z2365⟩,⟨(R u127 Z3251 127),Z7112,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u15 Z731 15),(R Z4444 u106 106),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R Z1762 u106 106),Z5191,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u113 Z2635 113),Z6716,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3498,(R Z7244 u94 94),Z3498,Z3498⟩⟩⟩,⟨⟨⟨Z164,Z3823,(R (R (R Z7472 u40 40) u104 104) u118 118),Z164⟩,⟨(R u22 Z1084 22),(R Z4771 u84 84),(R u22 Z1084 22),(R u22 Z1084 22)⟩,⟨Z2029,Z5519,Z2029,Z2029⟩,⟨Z2979,(R Z6876 u118 118),Z2979,Z2979⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),(R Z4064 u76 76),(R (R (R (R Z7716 u40 40) u94 94) u104 104) u118 118),(R (R Z376 u24 24) u40 40)⟩,⟨Z1303,(R (R Z4934 u76 76) u84 84),Z1303,Z1303⟩,⟨(R u48 Z2254 48),(R Z5817 u106 106),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3124,Z6997,Z3124,Z3124⟩⟩,⟨⟨Z586,(R Z4236 u84 84),Z586,Z586⟩,⟨Z1471,(R Z5059 u84 84),Z1471,Z1471⟩,⟨(R u48 (R (R Z2476 u40 40) u47 47) 48),(R (R Z6268 u40 40) u104 104),(R u48 (R (R Z2476 u40 40) u47 47) 48),(R u48 (R (R Z2476 u40 40) u47 47) 48)⟩,⟨(R u127 Z3292 127),Z7147,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R (R u79 Z757 79) u95 95),Z4490,(R (R u79 Z757 79) u95 95),(R (R u79 Z757 79) u95 95)⟩,⟨Z1818,(R Z5232 u84 84),Z1818,Z1818⟩,⟨(R u49 Z2701 49),Z6738,(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3542,(R (R Z7272 u40 40) u104 104),Z3542,Z3542⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3561,Z7278,(R u1 Z9 1)⟩,⟨(R u15 Z763 15),Z4506,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R (R Z1843 u40 40) u52 52),(R (R Z5240 u84 84) u106 106),(R (R Z1843 u40 40) u52 52),(R (R Z1843 u40 40) u52 52)⟩,⟨(R u113 Z2739 113),(R Z6746 u118 118),(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R (R Z188 u76 76) u84 84),Z3830,Z7485,(R (R Z188 u76 76) u84 84)⟩,⟨(R u22 Z1095 22),(R (R Z4777 u84 84) u106 106),(R u22 Z1095 22),(R u22 Z1095 22)⟩,⟨Z2121,(R Z5544 u106 106),Z2121,Z2121⟩,⟨Z2989,Z6888,Z2989,Z2989⟩⟩,⟨⟨(R u88 Z391 88),(R Z4074 u76 76),(R Z7726 u94 94),(R u88 Z391 88)⟩,⟨Z1308,(R (R Z4959 u76 76) u106 106),Z1308,Z1308⟩,⟨(R u48 Z2261 48),(R Z5838 u106 106),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨(R u127 Z3152 127),Z7012,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z591,(R Z4250 u84 84),Z591,Z591⟩,⟨Z1493,(R Z5065 u84 84),Z1493,Z1493⟩,⟨(R u49 Z2511 49),Z6412,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3317,(R (R Z7157 u40 40) u104 104),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3620,(R Z7341 u118 118),(R u65 Z32 65)⟩,⟨(R u22 Z876 22),Z4632,(R u22 Z876 22),(R u22 Z876 22)⟩,⟨Z1896,(R Z5276 u84 84),Z1896,Z1896⟩,⟨(R u63 Z2814 63),(R (R Z6772 u40 40) u104 104),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u65 Z233 65),Z3875,(R (R Z7613 u40 40) u104 104),(R u65 Z233 65)⟩,⟨(R u88 Z1162 88),Z4825,(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z2146,Z5574,Z2146,Z2146⟩,⟨Z3018,Z6912,Z3018,Z3018⟩⟩,⟨⟨(R u65 Z452 65),(R Z4120 u76 76),(R (R Z7753 u40 40) u104 104),(R u65 Z452 65)⟩,⟨(R Z1339 u94 94),(R Z4985 u76 76),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2328,Z5964,Z2328,Z2328⟩,⟨Z3196,Z7043,Z3196,Z3196⟩⟩,⟨⟨Z671,Z4362,Z671,Z671⟩,⟨(R Z1523 u32 32),Z5114,(R Z1523 u32 32),(R Z1523 u32 32)⟩,⟨(R u113 Z2538 113),(R Z6532 u94 94),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3397,(R Z7186 u118 118),Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3684,(R (R Z7382 u40 40) u104 104),(R u65 Z67 65)⟩,⟨(R Z964 u84 84),Z4708,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1932,(R Z5300 u84 84),Z1932,Z1932⟩,⟨(R (R Z2881 u24 24) u52 52),Z6825,(R (R Z2881 u24 24) u52 52),(R (R Z2881 u24 24) u52 52)⟩⟩,⟨⟨Z288,(R Z3982 u84 84),(R (R Z7645 u40 40) u104 104),Z288⟩,⟨Z1262,Z4892,Z1262,Z1262⟩,⟨(R Z2210 u47 47),Z5650,(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨Z3068,Z6942,Z3068,Z3068⟩⟩,⟨⟨Z502,(R Z4163 u106 106),(R (R Z7798 u40 40) u104 104),Z502⟩,⟨(R Z1388 u95 95),(R Z5021 u76 76),(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨(R u48 Z2352 48),Z6064,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨(R u63 Z3233 63),(R Z7080 u118 118),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z712,Z4410,Z712,Z712⟩,⟨Z1712,Z5164,Z1712,Z1712⟩,⟨(R u49 Z2606 49),(R (R (R Z6648 u40 40) u104 104) u118 118),(R u49 Z2606 49),(R u49 Z2606 49)⟩,⟨Z3458,Z7228,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3760,(R (R (R Z7437 u40 40) u94 94) u104 104),(R u65 Z127 65)⟩,⟨(R u22 Z1032 22),(R Z4749 u76 76),(R u22 Z1032 22),(R u22 Z1032 22)⟩,⟨(R Z1975 u118 118),(R Z5466 u106 106),(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R u113 Z2952 113),(R (R Z6849 u40 40) u104 104),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u79 Z334 79),Z4032,(R (R (R Z7690 u40 40) u94 94) u104 104),(R u79 Z334 79)⟩,⟨Z1292,(R Z4920 u76 76),Z1292,Z1292⟩,⟨Z2240,Z5777,Z2240,Z2240⟩,⟨(R u116 Z3108 116),(R Z6982 u94 94),(R u116 Z3108 116),(R u116 Z3108 116)⟩⟩,⟨⟨(R u79 Z557 79),(R Z4206 u84 84),(R Z7835 u118 118),(R u79 Z557 79)⟩,⟨(R Z1420 u32 32),(R (R Z5040 u76 76) u106 106),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨Z2384,Z6172,Z2384,Z2384⟩,⟨(R u127 Z3258 127),(R Z7123 u94 94),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R (R u15 Z741 15) u47 47),Z4460,(R (R u15 Z741 15) u47 47),(R (R u15 Z741 15) u47 47)⟩,⟨Z1788,(R (R Z5215 u84 84) u106 106),Z1788,Z1788⟩,⟨(R u116 Z2684 116),Z6723,(R u116 Z2684 116),(R u116 Z2684 116)⟩,⟨Z3514,(R (R Z7250 u40 40) u104 104),Z3514,Z3514⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3575,Z7286,(R u65 Z20 65)⟩,⟨(R u96 (R u79 Z787 79) 96),Z4556,(R u96 (R u79 Z787 79) 96),(R u96 (R u79 Z787 79) 96)⟩,⟨Z1853,(R Z5246 u84 84),Z1853,Z1853⟩,⟨(R Z2750 u118 118),Z6751,(R Z2750 u118 118),(R Z2750 u118 118)⟩⟩,⟨⟨(R (R Z192 u76 76) u84 84),Z3847,(R Z7578 u94 94),(R (R Z192 u76 76) u84 84)⟩,⟨(R (R u22 Z1099 22) u24 24),(R Z4783 u84 84),(R (R u22 Z1099 22) u24 24),(R (R u22 Z1099 22) u24 24)⟩,⟨(R Z2133 u106 106),Z5551,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨Z2995,(R (R Z6894 u40 40) u104 104),Z2995,Z2995⟩⟩,⟨⟨(R u1 Z411 1),(R Z4086 u76 76),Z7733,(R u1 Z411 1)⟩,⟨Z1318,(R Z4970 u76 76),Z1318,Z1318⟩,⟨(R (R (R Z2290 u76 76) u106 106) u112 112),(R Z5844 u106 106),(R (R (R Z2290 u76 76) u106 106) u112 112),(R (R (R Z2290 u76 76) u106 106) u112 112)⟩,⟨(R u127 Z3163 127),(R (R Z7018 u40 40) u104 104),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u15 Z631 15),Z4320,(R u15 Z631 15),(R u15 Z631 15)⟩,⟨(R (R Z1497 u94 94) u95 95),(R Z5070 u84 84),(R (R Z1497 u94 94) u95 95),(R (R Z1497 u94 94) u95 95)⟩,⟨(R u113 Z2526 113),Z6432,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3325,Z7162,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3637,(R Z7349 u94 94),(R u1 Z38 1)⟩,⟨(R (R Z912 u84 84) u86 86),(R Z4652 u106 106),(R (R Z912 u84 84) u86 86),(R (R Z912 u84 84) u86 86)⟩,⟨Z1905,(R Z5284 u84 84),Z1905,Z1905⟩,⟨(R u127 Z2834 127),(R Z6782 u94 94),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨Z244,Z3879,Z7622,Z244⟩,⟨(R Z1181 u95 95),Z4836,(R Z1181 u95 95),(R Z1181 u95 95)⟩,⟨Z2150,Z5584,Z2150,Z2150⟩,⟨(R u63 Z3025 63),Z6917,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z470,Z4132,Z7758,Z470⟩,⟨Z1355,(R Z4993 u76 76),Z1355,Z1355⟩,⟨Z2339,Z5992,Z2339,Z2339⟩,⟨Z3200,(R Z7051 u118 118),Z3200,Z3200⟩⟩,⟨⟨Z691,Z4370,Z691,Z691⟩,⟨(R u96 (R u88 Z1649 88) 96),Z5125,(R u96 (R u88 Z1649 88) 96),(R u96 (R u88 Z1649 88) 96)⟩,⟨(R u49 Z2547 49),Z6548,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3418,(R (R Z7195 u40 40) u104 104),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3716,(R Z7412 u94 94),(R u65 Z71 65)⟩,⟨Z969,Z4732,Z969,Z969⟩,⟨Z1942,(R Z5305 u84 84),Z1942,Z1942⟩,⟨(R (R (R Z2885 u24 24) u40 40) u52 52),(R (R (R Z6832 u40 40) u94 94) u104 104),(R (R (R Z2885 u24 24) u40 40) u52 52),(R (R (R Z2885 u24 24) u40 40) u52 52)⟩⟩,⟨⟨(R Z296 u86 86),Z3994,Z7651,(R Z296 u86 86)⟩,⟨Z1268,(R (R Z4904 u76 76) u84 84),Z1268,Z1268⟩,⟨Z2217,(R Z5688 u106 106),Z2217,Z2217⟩,⟨(R Z3092 u52 52),Z6961,(R Z3092 u52 52),(R Z3092 u52 52)⟩⟩,⟨⟨(R (R Z509 u76 76) u106 106),Z4178,(R Z7813 u118 118),(R (R Z509 u76 76) u106 106)⟩,⟨(R Z1393 u95 95),(R Z5026 u76 76),(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨Z2358,(R Z6096 u118 118),Z2358,Z2358⟩,⟨(R u63 Z3238 63),(R (R Z7100 u40 40) u104 104),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R Z720 u94 94),Z4418,(R Z720 u94 94),(R Z720 u94 94)⟩,⟨Z1736,(R Z5172 u106 106),Z1736,Z1736⟩,⟨(R u116 (R u113 Z2621 113) 116),Z6672,(R u116 (R u113 Z2621 113) 116),(R u116 (R u113 Z2621 113) 116)⟩,⟨Z3465,Z7234,Z3465,Z3465⟩⟩⟩,⟨⟨⟨Z139,Z3764,(R Z7443 u94 94),Z139⟩,⟨(R Z1071 u86 86),Z4758,(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨(R (R Z2001 u40 40) u47 47),(R Z5488 u106 106),(R (R Z2001 u40 40) u47 47),(R (R Z2001 u40 40) u47 47)⟩,⟨(R u113 Z2958 113),(R (R Z6863 u40 40) u104 104),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u79 Z343 79),Z4046,(R (R Z7695 u94 94) u118 118),(R u79 Z343 79)⟩,⟨Z1296,(R (R Z4925 u76 76) u84 84),Z1296,Z1296⟩,⟨Z2245,(R Z5797 u106 106),Z2245,Z2245⟩,⟨(R u116 Z3112 116),(R (R Z6990 u94 94) u118 118),(R u116 Z3112 116),(R u116 Z3112 116)⟩⟩,⟨⟨Z573,(R Z4220 u84 84),(R Z7844 u118 118),Z573⟩,⟨(R u96 Z1433 96),(R Z5045 u76 76),(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨(R (R Z2397 u106 106) u112 112),Z6196,(R (R Z2397 u106 106) u112 112),(R (R Z2397 u106 106) u112 112)⟩,⟨(R u63 Z3265 63),(R (R Z7130 u40 40) u104 104),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u79 Z746 79),Z4474,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1798,(R Z5223 u84 84),Z1798,Z1798⟩,⟨(R u116 Z2694 116),(R Z6729 u118 118),(R u116 Z2694 116),(R u116 Z2694 116)⟩,⟨Z3531,(R Z7255 u118 118),Z3531,Z3531⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3585,(R Z7296 u94 94),(R u65 Z24 65)⟩,⟨(R u49 (R u1 Z830 1) 49),Z4600,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u116 Z1860 116),(R Z5257 u84 84),(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨Z2767,Z6755,Z2767,Z2767⟩⟩,⟨⟨(R u1 Z206 1),Z3860,(R Z7584 u94 94),(R u1 Z206 1)⟩,⟨(R Z1150 u24 24),Z4814,(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨Z2138,Z5558,Z2138,Z2138⟩,⟨Z3006,Z6901,Z3006,Z3006⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4096 u76 76) u106 106),(R Z7739 u118 118),(R u65 Z434 65)⟩,⟨Z1328,(R Z4974 u76 76),Z1328,Z1328⟩,⟨Z2295,(R Z5852 u106 106),Z2295,Z2295⟩,⟨Z3175,Z7027,Z3175,Z3175⟩⟩,⟨⟨(R u79 Z647 79),Z4338,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1507,Z5093,Z1507,Z1507⟩,⟨(R u113 Z2530 113),Z6472,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3352,(R Z7168 u118 118),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3649,Z7356,(R u1 Z43 1)⟩,⟨Z917,(R Z4668 u106 106),Z917,Z917⟩,⟨Z1919,(R Z5289 u84 84),Z1919,Z1919⟩,⟨(R u127 Z2846 127),(R Z6791 u118 118),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨Z262,Z3884,Z7629,Z262⟩,⟨(R u96 (R u88 Z1228 88) 96),Z4862,(R u96 (R u88 Z1228 88) 96),(R u96 (R u88 Z1228 88) 96)⟩,⟨Z2154,Z5611,Z2154,Z2154⟩,⟨(R u127 Z3049 127),Z6927,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z478,Z4140,(R Z7764 u118 118),Z478⟩,⟨Z1364,(R Z5012 u76 76),Z1364,Z1364⟩,⟨Z2343,Z6008,Z2343,Z2343⟩,⟨Z3215,(R (R Z7061 u40 40) u104 104),Z3215,Z3215⟩⟩,⟨⟨Z695,Z4390,Z695,Z695⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5150 u106 106),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2551 49),(R (R Z6576 u40 40) u104 104),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3434,(R Z7200 u118 118),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3726,Z7422,(R u1 Z92 1)⟩,⟨Z984,(R Z4738 u76 76),Z984,Z984⟩,⟨(R Z1950 u40 40),(R Z5312 u84 84),(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨(R u49 Z2917 49),(R Z6838 u94 94),(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨Z300,Z4002,(R (R Z7669 u40 40) u104 104),Z300⟩,⟨Z1283,(R Z4911 u76 76),Z1283,Z1283⟩,⟨Z2225,(R Z5754 u106 106),Z2225,Z2225⟩,⟨(R Z3096 u52 52),(R Z6969 u118 118),(R Z3096 u52 52),(R Z3096 u52 52)⟩⟩,⟨⟨(R u15 Z518 15),Z4186,(R (R Z7822 u40 40) u104 104),(R u15 Z518 15)⟩,⟨Z1398,(R Z5030 u76 76),Z1398,Z1398⟩,⟨(R u48 Z2362 48),(R Z6128 u94 94),(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨(R u127 Z3248 127),(R Z7107 u94 94),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u15 Z726 15),Z4432,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R Z1759 u106 106),(R Z5177 u106 106),(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R u113 Z2632 113),Z6713,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3493,(R (R (R Z7241 u40 40) u94 94) u104 104),Z3493,Z3493⟩⟩⟩,⟨⟨⟨Z159,Z3774,(R (R Z7454 u40 40) u104 104),Z159⟩,⟨(R u22 Z1081 22),Z4765,(R u22 Z1081 22),(R u22 Z1081 22)⟩,⟨(R Z2025 u104 104),Z5511,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨Z2971,Z6870,Z2971,Z2971⟩⟩,⟨⟨Z353,(R (R Z4054 u76 76) u84 84),(R Z7708 u94 94),Z353⟩,⟨Z1300,(R (R (R Z4930 u76 76) u84 84) u106 106),Z1300,Z1300⟩,⟨(R u48 Z2249 48),Z5805,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3116,(R (R Z6994 u40 40) u104 104),Z3116,Z3116⟩⟩,⟨⟨Z580,(R (R Z4228 u84 84) u106 106),Z580,Z580⟩,⟨Z1454,(R Z5054 u76 76),Z1454,Z1454⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6216,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u63 (R u48 Z3270 48) 63),(R Z7135 u118 118),(R u63 (R u48 Z3270 48) 63),(R u63 (R u48 Z3270 48) 63)⟩⟩,⟨⟨(R u79 Z751 79),Z4484,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1814,(R (R Z5228 u84 84) u106 106),Z1814,Z1814⟩,⟨(R u116 (R Z2698 u84 84) 116),Z6735,(R u116 (R Z2698 u84 84) 116),(R u116 (R Z2698 u84 84) 116)⟩,⟨Z3538,(R (R Z7265 u40 40) u104 104),Z3538,Z3538⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3594,(R Z7321 u94 94),(R u65 Z28 65)⟩,⟨(R u113 (R u65 Z856 65) 113),Z4616,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1873,(R Z5271 u84 84),Z1873,Z1873⟩,⟨Z2774,(R Z6762 u118 118),Z2774,Z2774⟩⟩,⟨⟨(R u65 Z225 65),Z3866,(R Z7595 u118 118),(R u65 Z225 65)⟩,⟨(R u88 Z1156 88),(R Z4819 u106 106),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨Z2142,(R Z5567 u106 106),Z2142,Z2142⟩,⟨(R Z3014 u106 106),Z6907,(R Z3014 u106 106),(R Z3014 u106 106)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4112 u76 76),(R (R Z7748 u40 40) u104 104),(R u65 Z446 65)⟩,⟨(R Z1335 u94 94),(R Z4981 u76 76),(R Z1335 u94 94),(R Z1335 u94 94)⟩,⟨(R Z2318 u47 47),Z5868,(R Z2318 u47 47),(R Z2318 u47 47)⟩,⟨Z3184,(R Z7036 u118 118),Z3184,Z3184⟩⟩,⟨⟨(R u79 Z658 79),Z4348,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u22 Z1517 22),(R Z5108 u106 106),(R u22 Z1517 22),(R u22 Z1517 22)⟩,⟨(R u113 Z2534 113),(R Z6496 u94 94),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3392,Z7176,Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3672,(R (R Z7370 u40 40) u104 104),(R u65 Z63 65)⟩,⟨Z940,Z4686,Z940,Z940⟩,⟨Z1924,(R (R Z5293 u84 84) u106 106),Z1924,Z1924⟩,⟨(R u127 Z2852 127),Z6817,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨Z277,(R Z3974 u76 76),(R Z7638 u94 94),Z277⟩,⟨Z1247,(R Z4884 u106 106),Z1247,Z1247⟩,⟨Z2159,(R Z5635 u106 106),Z2159,Z2159⟩,⟨(R u127 Z3057 127),Z6936,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z483,Z4154,(R (R Z7777 u40 40) u104 104),Z483⟩,⟨Z1371,(R Z5016 u76 76),Z1371,Z1371⟩,⟨Z2348,Z6036,Z2348,Z2348⟩,⟨(R (R Z3227 u94 94) u118 118),Z7070,(R (R Z3227 u94 94) u118 118),(R (R Z3227 u94 94) u118 118)⟩⟩,⟨⟨Z704,Z4398,Z704,Z704⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5159,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2575 113),Z6608,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3452,(R (R Z7220 u40 40) u104 104),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3738,Z7429,(R u65 Z116 65)⟩,⟨(R (R Z996 u24 24) u52 52),(R (R Z4744 u76 76) u106 106),(R (R Z996 u24 24) u52 52),(R (R Z996 u24 24) u52 52)⟩,⟨Z1968,Z5429,Z1968,Z1968⟩,⟨(R u113 Z2940 113),Z6843,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u15 Z309 15),Z4016,(R Z7680 u118 118),(R u15 Z309 15)⟩,⟨Z1288,(R Z4915 u76 76),Z1288,Z1288⟩,⟨Z2235,(R Z5768 u106 106),Z2235,Z2235⟩,⟨Z3101,(R (R Z6975 u40 40) u104 104),Z3101,Z3101⟩⟩,⟨⟨(R u79 Z550 79),(R Z4198 u84 84),(R (R (R Z7828 u40 40) u104 104) u118 118),(R u79 Z550 79)⟩,⟨Z1408,(R Z5035 u76 76),Z1408,Z1408⟩,⟨Z2367,Z6148,Z2367,Z2367⟩,⟨(R u127 Z3253 127),(R Z7116 u118 118),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u15 Z732 15),Z4448,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R Z1763 u106 106),Z5192,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u113 Z2636 113),Z6718,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3505,(R (R Z7246 u94 94) u118 118),Z3505,Z3505⟩⟩⟩,⟨⟨⟨Z165,Z3826,(R (R Z7473 u40 40) u104 104),Z165⟩,⟨(R u22 Z1085 22),(R Z4772 u84 84),(R u22 Z1085 22),(R u22 Z1085 22)⟩,⟨Z2083,Z5522,Z2083,Z2083⟩,⟨Z2981,Z6877,Z2981,Z2981⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),(R Z4066 u76 76),(R (R (R Z7717 u40 40) u94 94) u104 104),(R (R Z377 u24 24) u40 40)⟩,⟨Z1304,(R (R Z4935 u76 76) u84 84),Z1304,Z1304⟩,⟨(R u48 Z2255 48),(R Z5820 u106 106),(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨(R u63 Z3127 63),(R Z6999 u118 118),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z587,(R Z4242 u84 84),Z587,Z587⟩,⟨Z1473,(R Z5060 u84 84),Z1473,Z1473⟩,⟨(R u48 (R Z2477 u47 47) 48),(R (R Z6324 u40 40) u104 104),(R u48 (R Z2477 u47 47) 48),(R u48 (R Z2477 u47 47) 48)⟩,⟨(R u127 (R u96 Z3294 96) 127),(R (R Z7152 u40 40) u104 104),(R u127 (R u96 Z3294 96) 127),(R u127 (R u96 Z3294 96) 127)⟩⟩,⟨⟨Z758,Z4492,Z758,Z758⟩,⟨Z1820,(R Z5233 u84 84),Z1820,Z1820⟩,⟨(R u49 Z2705 49),(R (R Z6741 u40 40) u104 104),(R u49 Z2705 49),(R u49 Z2705 49)⟩,⟨Z3543,(R (R Z7273 u40 40) u104 104),Z3543,Z3543⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36385 ok36385)
