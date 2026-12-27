import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H4_R1_H1_R1_H1_R1_H4_R1_H3_R1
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
private def s39958 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3391789) (lf 6789167508031340363788) (lf 90117)) (node (lf 778273) (lf 927851487487967304) (lf 9002893916859104002108) (lf 778273)) (node (lf 1564735) (lf 864786790262145070) (lf 1564735) (lf 1564735)) (node (lf 16040911047) (lf 860290892316508172) (lf 16040911047) (lf 16040911047))) (node (node (lf 40133852274697) (lf 3424597) (lf 7748380189865518874644) (lf 40133852274697)) (node (lf 1515657) (lf 8855121781696298680336) (lf 1515657) (lf 1515657)) (node (lf 15638012103) (lf 105558753935412) (lf 15638012103) (lf 15638012103)) (node (lf 16040714415) (lf 945860936248999974) (lf 16040714415) (lf 16040714415))) (node (node (lf 9346855575561) (lf 131952334995523) (lf 6789203550022498926628) (lf 9346855575561)) (node (lf 102816619585683) (lf 8855419019271705673744) (lf 102816619585683) (lf 102816619585683)) (node (lf 63227757764691) (lf 1135009369000935482) (lf 63227757764691) (lf 63227757764691)) (node (lf 2039929) (lf 1044943978019749958) (lf 2039929) (lf 2039929))) (node (node (lf 14429642899) (lf 900827139535339566) (lf 7453313361573549899818) (lf 14429642899)) (node (lf 11511308769138242387992) (lf 9298239960631389061144) (lf 11511308769138242387992) (lf 11511308769138242387992)) (node (lf 68725718605901) (lf 1117010363385823308) (lf 68725718605901) (lf 68725718605901)) (node (lf 2023663) (lf 6936777487219280986120) (lf 2023663) (lf 2023663)))) (node (node (node (lf 1597579) (lf 3473719) (lf 7231952416195958210572) (lf 1597579)) (node (lf 2214830097) (lf 5637767203) (lf 8560181070686570725444) (lf 2214830097)) (node (lf 106115624304824) (lf 8855274920576303972398) (lf 106115624304824) (lf 106115624304824)) (node (lf 16175145191) (lf 738671709124853780) (lf 16175145191) (lf 16175145191))) (node (node (lf 2885804043) (lf 3342685) (lf 6936804515414115024916) (lf 2885804043)) (node (lf 4093992997) (lf 783705505637187600) (lf 4093992997) (lf 4093992997)) (node (lf 58829979623499) (lf 131948912148532) (lf 58829979623499) (lf 58829979623499)) (node (lf 16577896691) (lf 1044940128319766570) (lf 16577896691) (lf 16577896691))) (node (node (lf 1543675923) (lf 927848735286345744) (lf 7305757420083579682852) (lf 1543675923)) (node (lf 64324987412517) (lf 7084333434206809341976) (lf 64324987412517) (lf 64324987412517)) (node (lf 64327672045651) (lf 927847081992372288) (lf 64327672045651) (lf 64327672045651)) (node (lf 16712016057) (lf 134148203995228) (lf 16712016057) (lf 16712016057))) (node (node (lf 10330428900450345582600) (lf 107214866432052) (lf 8560136024794692288562) (lf 10330428900450345582600)) (node (lf 67623924883483) (lf 1116978477548339228) (lf 67623924883483) (lf 67623924883483)) (node (lf 843877) (lf 1080983764853276756) (lf 843877) (lf 843877)) (node (lf 3293443) (lf 7453331357280361742344) (lf 3293443) (lf 3293443)))) (node (node (node (lf 10000343173) (lf 3547567) (lf 882782498953134092) (lf 10000343173)) (node (lf 6778429477) (lf 1080977171206242382) (lf 1098987168514932806) (lf 6778429477)) (node (lf 125907571875973) (lf 927837185985052718) (lf 125907571875973) (lf 125907571875973)) (node (lf 16040943819) (lf 81370236551188) (lf 16040943819) (lf 16040943819))) (node (node (lf 1946296333) (lf 3375473) (lf 7748515297854340235284) (lf 1946296333)) (node (lf 11142328850567594819598) (lf 9297978747454954586128) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 51132458688525) (lf 7379562420672666271798) (lf 51132458688525) (lf 51132458688525)) (node (lf 66528306045013) (lf 101161445851192) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 1220629) (lf 107212584878104) (lf 7748542328248197529636) (lf 1220629)) (node (lf 31339772796951) (lf 7084369463003828371480) (lf 31339772796951) (lf 31339772796951)) (node (lf 16577650899) (lf 981894675969966152) (lf 16577650899) (lf 16577650899)) (node (lf 16846250203) (lf 6051198663690790535176) (lf 16846250203) (lf 16846250203))) (node (node (lf 10537361555) (lf 837769590745808950) (lf 1098976173398655026) (lf 10537361555)) (node (lf 9224227823600260169882) (lf 864776895462899740) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1925315) (lf 860277697908342792) (lf 1925315) (lf 1925315)) (node (lf 3277077) (lf 6124985642184786214924) (lf 3277077) (lf 3277077)))) (node (node (node (lf 9597689991) (lf 3260747) (lf 1098955282677727244) (lf 9597689991)) (node (lf 8486322024707295297670) (lf 1117012567442522202) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 118211393151111) (lf 864791188308672564) (lf 118211393151111) (lf 118211393151111)) (node (lf 1957999) (lf 909817291058266148) (lf 1957999) (lf 1957999))) (node (node (lf 5301739535) (lf 3539321) (lf 9003056024455457079316) (lf 5301739535)) (node (lf 1581201) (lf 9150485859658302554128) (lf 1581201) (lf 1581201)) (node (lf 13893197967) (lf 9298276005921082507318) (lf 13893197967) (lf 13893197967)) (node (lf 2023543) (lf 891820484734795844) (lf 2023543) (lf 2023543))) (node (node (lf 702645114753925252) (lf 927831143905607708) (lf 6936804525309719674918) (lf 702645114753925252)) (node (lf 9076653869361651826838) (lf 900803493458673688) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 51133398278219) (lf 9298140907827865796680) (lf 51133398278219) (lf 51133398278219)) (node (lf 16980590780) (lf 7305649318299359805448) (lf 16980590780) (lf 16980590780))) (node (node (lf 85835946946058649289785356) (lf 927848738104918074) (lf 891813887463702584) (lf 85835946946058649289785356)) (node (lf 8389140541) (lf 981870486714155036) (lf 8389140541) (lf 8389140541)) (node (lf 16443580645) (lf 945830694914506760) (lf 16443580645) (lf 16443580645)) (node (lf 3408159) (lf 6936714439023520940044) (lf 3408159) (lf 3408159))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3457327) (lf 7453250294686092181516) (lf 77978150488493595035746308)) (node (lf 188431) (lf 981894683016511560) (lf 9002902924058358759484) (lf 188431)) (node (lf 516143) (lf 1080959575597154350) (lf 516143) (lf 516143)) (node (lf 15503777959) (lf 891789698409218060) (lf 15503777959) (lf 15503777959))) (node (node (lf 9740205143287027277828) (lf 3473751) (lf 6936741465019331723284) (lf 9740205143287027277828)) (node (lf 1400875) (lf 6715317483540607893520) (lf 1400875) (lf 1400875)) (node (lf 1646789) (lf 1116998268757737524) (lf 1646789) (lf 1646789)) (node (lf 8657969257) (lf 1044940128051331110) (lf 8657969257) (lf 8657969257))) (node (node (lf 1224996691971784716) (lf 783715955024183312) (lf 7453286336677250744356) (lf 1224996691971784716)) (node (lf 1089973376620322978) (lf 9298275985030361579536) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 63227757748243) (lf 900825484228100160) (lf 63227757748243) (lf 63227757748243)) (node (lf 113643749955258445950943288) (lf 111057050501194) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 7896026202252887867526) (lf 95668451049518) (lf 7231970447087142141994) (lf 7896026202252887867526)) (node (lf 12416639129) (lf 7379481341585722294300) (lf 12416639129) (lf 12416639129)) (node (lf 51132995575837) (lf 1117024657037197388) (lf 51132995575837) (lf 51132995575837)) (node (lf 8658067577) (lf 8560090965708674318344) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 1089541) (lf 3391803) (lf 828739303424589836) (lf 1089541)) (node (lf 4362346513) (lf 117660831105100) (lf 9002920942854914785348) (lf 4362346513)) (node (lf 680003) (lf 7600923345159537033262) (lf 680003) (lf 680003)) (node (lf 16175145189) (lf 801722103908155412) (lf 16175145189) (lf 16175145189))) (node (node (lf 10403029131) (lf 3195235) (lf 828743701471100948) (lf 10403029131)) (node (lf 352269) (lf 819734300642934800) (lf 352269) (lf 352269)) (node (lf 99740291233316286277107722) (lf 1080977167783411764) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 16577880275) (lf 882810542271004722) (lf 16577880275) (lf 16577880275))) (node (node (lf 3422773267) (lf 981891930814890000) (lf 9002857874867945439268) (lf 3422773267)) (node (lf 64325524332597) (lf 783709903683698712) (lf 64325524332597) (lf 64325524332597)) (node (lf 64327135158293) (lf 981890277923520576) (lf 64327135158293) (lf 64327135158293)) (node (lf 8389615723) (lf 6051162634893771505672) (lf 8389615723) (lf 8389615723))) (node (node (lf 10268893321) (lf 10939367476) (lf 8560172053591711318066) (lf 10268893321)) (node (lf 103916399648923) (lf 7379517370382741323804) (lf 103916399648923) (lf 103916399648923)) (node (lf 942187) (lf 9150666042126304673878) (lf 942187) (lf 942187)) (node (lf 3178761) (lf 9002857859474782650376) (lf 3178761) (lf 3178761)))) (node (node (node (lf 11074117765) (lf 3260741) (lf 7748524300655548481548) (lf 11074117765)) (node (lf 30239724199943) (lf 117660831105108) (lf 1098989367538188362) (lf 30239724199943)) (node (lf 1026930679425286276) (lf 1116988373153185838) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 15772246187) (lf 860278799299035172) (lf 15772246187) (lf 15772246187))) (node (node (lf 86321394720907) (lf 3506545) (lf 7748524305053594992660) (lf 86321394720907)) (node (lf 11745419407) (lf 7379562399781945344016) (lf 11745419407) (lf 11745419407)) (node (lf 5167947789) (lf 9150449851752004452406) (lf 5167947789) (lf 5167947789)) (node (lf 112434676557187077582258228) (lf 1098979471933562936) (lf 112434676557187077582258228) (lf 112434676557187077582258228))) (node (node (lf 46730922074117) (lf 963877532842246168) (lf 945846087875969060) (lf 46730922074117)) (node (lf 93696104730989123407757334) (lf 8855256894083166552088) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 16577650839) (lf 927851480038883400) (lf 16577650839) (lf 16577650839)) (node (lf 2072701) (lf 7231790284410349322248) (lf 2072701) (lf 2072701))) (node (node (lf 12550627475) (lf 100066497495094) (lf 7453331383668640809016) (lf 12550627475)) (node (lf 35738222026781) (lf 9150449837458353291292) (lf 35738222026781) (lf 35738222026781)) (node (lf 8929278100447367282850) (lf 860280996443275272) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3408153) (lf 6936642381429482881036) (lf 3408153) (lf 3408153)))) (node (node (node (lf 11208351879) (lf 3359055) (lf 6789140490831622602772) (lf 11208351879)) (node (lf 1515687) (lf 1135039058432458864) (lf 1515687) (lf 1515687)) (node (lf 8486430125394151096454) (lf 1080963973643681844) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7584210991) (lf 90166329573412) (lf 7584210991) (lf 7584210991))) (node (node (lf 5301723143) (lf 3391869) (lf 7305658340891777351716) (lf 5301723143)) (node (lf 1466419) (lf 963849490866470928) (lf 1466419) (lf 1466419)) (node (lf 131405532717255) (lf 864793388674187322) (lf 131405532717255) (lf 131405532717255)) (node (lf 8121147447) (lf 945863680263340100) (lf 8121147447) (lf 8121147447))) (node (node (lf 85771907383428) (lf 981874339434151964) (lf 9002857875967457067046) (lf 85771907383428)) (node (lf 31339772813337) (lf 9150485864056349065240) (lf 31339772813337) (lf 31339772813337)) (node (lf 138003407855819) (lf 113255335444556) (lf 138003407855819) (lf 138003407855819)) (node (lf 1056879) (lf 8560027915313891016712) (lf 1056879) (lf 1056879))) (node (node (lf 86322065875085) (lf 105558217064483) (lf 909828285973217336) (lf 86322065875085)) (node (lf 68723570810909) (lf 927827290783072284) (lf 68723570810909) (lf 68723570810909)) (node (lf 16443547813) (lf 1098983321566609416) (lf 16443547813) (lf 16443547813)) (node (lf 3522847) (lf 7748371178268217606156) (lf 3522847) (lf 3522847))))) (node (node (node (node (lf 1335429) (lf 3277107) (lf 6789203536828359393292) (lf 1335429)) (node (lf 1269911) (lf 1080973874818842696) (lf 8560235109484052758588) (lf 1269911)) (node (lf 1564847) (lf 7379517380278345973806) (lf 1564847) (lf 1564847)) (node (lf 66528037642341) (lf 945832893937762316) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 10268778629) (lf 3440987) (lf 6936777493816350752788) (lf 10268778629)) (node (lf 58827831894059) (lf 7600761199080276983824) (lf 58827831894059) (lf 58827831894059)) (node (lf 13490495625) (lf 109956800512052) (lf 13490495625) (lf 13490495625)) (node (lf 1974511) (lf 860288695306485802) (lf 1974511) (lf 1974511))) (node (node (lf 9731956877) (lf 878301992559493136) (lf 6936804524210208047140) (lf 9731956877)) (node (lf 33538930286643) (lf 7379400274593406222360) (lf 33538930286643) (lf 33538930286643)) (node (lf 102158438020455122562727954) (lf 9298059838636526469184) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 13872528070710125199416) (lf 115455097012306) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 31337759301641) (lf 1080959579020197934) (lf 8560181056392919564330) (lf 31337759301641)) (node (lf 16711688377) (lf 9297942725255005323292) (lf 16711688377) (lf 16711688377)) (node (lf 12839352759550854397980) (lf 1135020364117213262) (lf 12839352759550854397980) (lf 12839352759550854397980)) (node (lf 8658034753) (lf 7305739390291907379208) (lf 8658034753) (lf 8658034753)))) (node (node (node (lf 4630585349) (lf 3522875) (lf 7453331359479384997900) (lf 4630585349)) (node (lf 352291) (lf 131954482479180) (lf 1044942872669552708) (lf 352291)) (node (lf 1728707) (lf 900815588086579246) (lf 1728707) (lf 1728707)) (node (lf 16175145161) (lf 882810540257738772) (lf 16175145161) (lf 16175145161))) (node (node (lf 13624270987) (lf 3178857) (lf 7305757411287486660628) (lf 13624270987)) (node (lf 499725) (lf 79169937899536) (lf 499725) (lf 499725)) (node (lf 981897982089117834) (lf 131948912214068) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 16309182643) (lf 1044940128856637490) (lf 16309182643) (lf 16309182643))) (node (node (lf 12013707411) (lf 1134996725959720976) (lf 882795693092667428) (lf 12013707411)) (node (lf 33538661720085) (lf 837753097467363352) (lf 33538661720085) (lf 33538661720085)) (node (lf 64327135043605) (lf 8855401031261475225664) (lf 64327135043605) (lf 64327135043605)) (node (lf 8255332411) (lf 6936606350433440595976) (lf 8255332411) (lf 8255332411))) (node (node (lf 12416393365) (lf 10939433012) (lf 8560181060790966075442) (lf 12416393365)) (node (lf 138001394393243) (lf 9150404801462079504412) (lf 138001394393243) (lf 138001394393243)) (node (lf 1990885) (lf 105014367084580) (lf 1990885) (lf 1990885)) (node (lf 3375377) (lf 891787499184635912) (lf 3375377) (lf 3375377)))) (node (node (node (lf 13221798021) (lf 3211591) (lf 7748542315054057996300) (lf 13221798021)) (node (lf 10847144912192639614982) (lf 138549404860500) (lf 1099005860212703324) (lf 10847144912192639614982)) (node (lf 56630687899719) (lf 1080959575597416494) (lf 56630687899719) (lf 56630687899719)) (node (lf 1024107) (lf 860285396368900132) (lf 1024107) (lf 1024107))) (node (node (lf 79174300680324) (lf 3309941) (lf 7748542319452104507412) (lf 79174300680324)) (node (lf 131403384971431) (lf 8043645186436697161744) (lf 131403384971431) (lf 131403384971431)) (node (lf 61028197556295) (lf 9150485880549023481910) (lf 61028197556295) (lf 61028197556295)) (node (lf 139104933028083) (lf 909832140706365500) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 83417800140907063963435012) (lf 783715955829489692) (lf 1098968476817260580) (lf 83417800140907063963435012)) (node (lf 135802102669463) (lf 837753099212242968) (lf 135802102669463) (lf 135802102669463)) (node (lf 1761433) (lf 963880277192114248) (lf 1761433) (lf 1761433)) (node (lf 8389566557) (lf 8559955857719852957704) (lf 8389566557) (lf 8389566557))) (node (node (lf 14698373275) (lf 963877534855512118) (lf 9002857885863061717048) (lf 14698373275)) (node (lf 68723570860085) (lf 900805693018800156) (lf 68723570860085) (lf 68723570860085)) (node (lf 7047258181) (lf 828737104602660872) (lf 7047258181) (lf 7047258181)) (node (lf 3522841) (lf 7748299120674179547148) (lf 3522841) (lf 3522841)))) (node (node (node (lf 13356032135) (lf 3490127) (lf 7453223277486374420500) (lf 13356032135)) (node (lf 15637880999) (lf 6420151563962208682000) (lf 15637880999) (lf 15637880999)) (node (lf 57729259987013) (lf 900822184887795764) (lf 57729259987013) (lf 57729259987013)) (node (lf 16175194347) (lf 1098968476817285156) (lf 16175194347) (lf 16175194347))) (node (node (lf 13892722831) (lf 3539325) (lf 6789167521225479897124) (lf 13892722831)) (node (lf 32439150206995) (lf 1134986279256686608) (lf 32439150206995) (lf 32439150206995)) (node (lf 1974479) (lf 8855337977568157040698) (lf 1974479) (lf 1974479)) (node (lf 16712130791) (lf 1044942872669577284) (lf 16712130791) (lf 16712130791))) (node (node (lf 5838675991) (lf 1116999920441557020) (lf 6789203553321033809962) (lf 5838675991)) (node (lf 66524279136281) (lf 963853888912982040) (lf 66524279136281) (lf 66524279136281)) (node (lf 137453652033738) (lf 1117005965339246668) (lf 137453652033738) (lf 137453652033738)) (node (lf 1007711) (lf 6936723444023752441864) (lf 1007711) (lf 1007711))) (node (node (lf 846763051944411276) (lf 927847087293972544) (lf 1044936275599786040) (lf 846763051944411276)) (node (lf 139100906021021) (lf 1134992876326518812) (lf 139100906021021) (lf 139100906021021)) (node (lf 7449944167) (lf 860277698176778252) (lf 7449944167) (lf 7449944167)) (node (lf 3260709) (lf 6272640659568023879692) (lf 3260709) (lf 3260709))))) (node (node (node (node (lf 1335431) (lf 3424565) (lf 801717705660317708) (lf 1335431)) (node (lf 1564823) (lf 1135017070347386952) (lf 9003056046445689634876) (lf 1564823)) (node (lf 96718788228421268288241696) (lf 9297978763947629002798) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 13282196222757368004680) (lf 1044912086343999500) (lf 13282196222757368004680) (lf 13282196222757368004680))) (node (node (lf 7379382255801213173892) (lf 3195229) (lf 7748434233061047418900) (lf 7379382255801213173892)) (node (lf 1053944579064422562) (lf 9297861653864642740240) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 15638012041) (lf 113254932774964) (lf 15638012041) (lf 15638012041)) (node (lf 7852679219) (lf 891817740988891178) (lf 7852679219) (lf 7852679219))) (node (node (lf 9731940489) (lf 900827137522073616) (lf 828752497564123172) (lf 9731940489)) (node (lf 33538661834789) (lf 9297861658262689251352) (lf 33538661834789) (lf 33538661834789)) (node (lf 1089988771729391762) (lf 981890277923455040) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 16712130793) (lf 1098993765584724050) (lf 16712130793) (lf 16712130793))) (node (node (lf 10330320810210796666888) (lf 1135014320159031342) (lf 9002839868166017318962) (lf 10330320810210796666888)) (node (lf 1531963) (lf 900805692213329948) (lf 1531963) (lf 1531963)) (node (lf 12839492372788570325020) (lf 9298140911126400680014) (lf 12839492372788570325020) (lf 12839492372788570325020)) (node (lf 3195139) (lf 8560117987306438590472) (lf 3195139) (lf 3195139)))) (node (node (node (lf 2483200005) (lf 3440961) (lf 9002857861673805905932) (lf 2483200005)) (node (lf 1400995) (lf 138551552344140) (lf 945864779573641286) (lf 1400995)) (node (lf 97926090784102505085681668) (lf 8043681231726390607918) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 909419) (lf 909808494965243924) (lf 909419) (lf 909419))) (node (node (lf 7453250302387237781643) (lf 3244397) (lf 8560136008302017871892) (lf 7453250302387237781643)) (node (lf 61026049777679) (lf 1134986279256490000) (lf 61026049777679) (lf 61026049777679)) (node (lf 51132458688581) (lf 1117024657037197364) (lf 51132458688581) (lf 51132458688581)) (node (lf 66528306159701) (lf 882806688410271800) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 12013756563) (lf 107212584681496) (lf 7748524313849688014884) (lf 12013756563)) (node (lf 93091568025198314593337364) (lf 83568521281560) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 12618104422856248672278) (lf 9298276011418640646208) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 16980599003) (lf 7748263089678137262088) (lf 16980599003) (lf 16980599003))) (node (node (lf 3959660571) (lf 131952334995508) (lf 945853784457363506) (lf 3959660571)) (node (lf 7010609527555859234970) (lf 837755298235498524) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1990887) (lf 860264503768612872) (lf 1990887) (lf 1990887)) (node (lf 3490065) (lf 1044909887320719368) (lf 3490065) (lf 3490065)))) (node (node (node (lf 2617319431) (lf 3424585) (lf 945832893736435724) (lf 2617319431)) (node (lf 12282290311) (lf 1117010368419266646) (lf 12282290311) (lf 12282290311)) (node (lf 98531217785703672605851654) (lf 9298140893534214635566) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 925773) (lf 882795693293994020) (lf 925773) (lf 925773))) (node (node (lf 1171471) (lf 3424633) (lf 8560235087493820203028) (lf 1171471)) (node (lf 1433745) (lf 7600959357463881646096) (lf 1433745) (lf 1433745)) (node (lf 12322920488879339945998) (lf 963870381587398710) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 138555110105330) (lf 1044940129527726140) (lf 138555110105330) (lf 138555110105330))) (node (node (lf 83418980840616371454885892) (lf 837759151358033948) (lf 7231889380094826070054) (lf 83418980840616371454885892)) (node (lf 135801968320663) (lf 864774696976515096) (lf 135801968320663) (lf 135801968320663)) (node (lf 2039961) (lf 1135017065582329928) (lf 2039961) (lf 2039961)) (node (lf 139105067245757) (lf 6567779555349635563528) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 33537050976269) (lf 864793393975787578) (lf 882806688208945208) (lf 33537050976269)) (node (lf 4362575925) (lf 9298059818845317169180) (lf 4362575925) (lf 4362575925)) (node (lf 827429) (lf 882780300131205128) (lf 827429) (lf 827429)) (node (lf 3473693) (lf 6125057699778824273932) (lf 3473693) (lf 3473693)))) (node (node (node (lf 40133315338247) (lf 3227987) (lf 9002749779680795328532) (lf 40133315338247)) (node (lf 1908901) (lf 7379382255796850196496) (lf 1908901) (lf 1908901)) (node (lf 1477220814650114056) (lf 1135009369000722484) (lf 1477220814650114056) (lf 1477220814650114056)) (node (lf 16040943823) (lf 860290894061338662) (lf 16040943823) (lf 16040943823))) (node (node (lf 13892706439) (lf 3441023) (lf 7748398213060121411620) (lf 13892706439)) (node (lf 92484965266054652776169490) (lf 1116971880478834704) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 1974417) (lf 963872580610654266) (lf 1974417) (lf 1974417)) (node (lf 16577781975) (lf 945864778902454335) (lf 16577781975) (lf 16577781975))) (node (node (lf 10268893319) (lf 819750800632234030) (lf 801734198334734378) (lf 10268893319)) (node (lf 66524816023577) (lf 1134990677303197720) (lf 66524816023577) (lf 66524816023577)) (node (lf 1126020317460381850) (lf 136347495596108) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 115457138689183988937637950) (lf 7231889363602151653384) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 103364630315148) (lf 109956263641123) (lf 7453367414664683094076) (lf 103364630315148)) (node (lf 1135012671898730652) (lf 9298239962830412316700) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 16040927463) (lf 860280996711710732) (lf 16040927463) (lf 16040927463)) (node (lf 3211559) (lf 7231871351402665394188) (lf 3211559) (lf 3211559)))))) (node (node (node (node (node (lf 155653) (lf 3359023) (lf 6936741460621285212172) (lf 155653)) (node (lf 221207) (lf 109956800512035) (lf 7748524327043827548220) (lf 221207)) (node (lf 532543) (lf 900815587817979950) (lf 532543) (lf 532543)) (node (lf 16040911015) (lf 882810539720867852) (lf 16040911015) (lf 16040911015))) (node (node (lf 9739988966106397196292) (lf 3359063) (lf 9002758786880050085908) (lf 9739988966106397196292)) (node (lf 1908921) (lf 9150269686876188377104) (lf 1908921) (lf 1908921)) (node (lf 13490512009) (lf 963875879145439284) (lf 13490512009) (lf 13490512009)) (node (lf 8855513644349823500462) (lf 945847187588923430) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 18143082815497) (lf 878285499884830736) (lf 6936777502612443775012) (lf 18143082815497)) (node (lf 133603213631667) (lf 9298140877041540218896) (lf 133603213631667) (lf 133603213631667)) (node (lf 47834460741651) (lf 9298239979323086733370) (lf 47834460741651) (lf 47834460741651)) (node (lf 66528440393833) (lf 1044943972181205062) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 12282159239) (lf 95668450983982) (lf 828755796099006506) (lf 12282159239)) (node (lf 12953526455) (lf 9298275989428408090648) (lf 12953526455) (lf 12953526455)) (node (lf 51133398229021) (lf 1135024762163740748) (lf 51133398229021) (lf 51133398229021)) (node (lf 2023615) (lf 7231925392399170682888) (lf 2023615) (lf 2023615)))) (node (node (node (lf 1335443) (lf 3178809) (lf 7305739392490930634764) (lf 1335443)) (node (lf 4362346525) (lf 10939433036) (lf 9002902928456405270596) (lf 4362346525)) (node (lf 565315) (lf 9297996778346138517550) (lf 565315) (lf 565315)) (node (lf 136904835915977) (lf 860278798225293332) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 5033287691) (lf 3318163) (lf 7231952420594004721684) (lf 5033287691)) (node (lf 2885984269) (lf 7895990169053459496976) (lf 2885984269) (lf 2885984269)) (node (lf 99740291233317385855918146) (lf 136347495530548) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 16846332147) (lf 1098983323848310826) (lf 16846332147) (lf 16846332147))) (node (node (lf 1812111379) (lf 107212048072720) (lf 7748479277853414228004) (lf 1812111379)) (node (lf 64324987412501) (lf 7379481339386699038744) (lf 64324987412501) (lf 64324987412501)) (node (lf 51132995624981) (lf 8043708263219759530048) (lf 51132995624981) (lf 51132995624981)) (node (lf 1121531563521933496) (lf 1099005865245966440) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 84122774184073) (lf 105564055535668) (lf 9002857882564526833714) (lf 84122774184073)) (node (lf 94905178124558541550665754) (lf 1134992876326256668) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 942181) (lf 1135026961187029076) (lf 942181) (lf 942181)) (node (lf 3318163) (lf 7748479262460251439112) (lf 3318163) (lf 3318163)))) (node (node (node (lf 11074084997) (lf 3178821) (lf 8560172032700990390284) (lf 11074084997)) (node (lf 10773348927598900822020) (lf 1080977173353726030) (lf 9003056051943247773766) (lf 10773348927598900822020)) (node (lf 125357748953282) (lf 95663149383726) (lf 125357748953282) (lf 125357748953282)) (node (lf 16040943787) (lf 1044940126843371540) (lf 16040943787) (lf 16040943787))) (node (node (lf 42333143965709) (lf 3441009) (lf 882786896999645204) (lf 42333143965709)) (node (lf 11745452199) (lf 837748700628860944) (lf 11745452199) (lf 11745452199)) (node (lf 5167996941) (lf 864791189114060854) (lf 5167996941) (lf 5167996941)) (node (lf 66528305913909) (lf 1044940129259290680) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 29138736029715) (lf 927848735823216664) (lf 909817290856939556) (lf 29138736029715)) (node (lf 65424767508531) (lf 7379517368183718068248) (lf 65424767508531) (lf 65424767508531)) (node (lf 14430134423) (lf 1080973869248512072) (lf 14430134423) (lf 14430134423)) (node (lf 16846250171) (lf 6567707497755597504520) (lf 16846250171) (lf 16846250171))) (node (node (lf 10537361547) (lf 878304194132918326) (lf 9003056040948131495986) (lf 10537361547)) (node (lf 1548349) (lf 7600923335263932383260) (lf 1548349) (lf 1548349)) (node (lf 1925283) (lf 738665112055087112) (lf 1925283) (lf 1925283)) (node (lf 3293461) (lf 6272559594774731063308) (lf 3293461) (lf 3293461)))) (node (node (node (lf 10134560903) (lf 3293515) (lf 9003056020057410568204) (lf 10134560903)) (node (lf 1368229) (lf 1135026963804553306) (lf 1368229) (lf 1368229)) (node (lf 127007486173319) (lf 900819985864507444) (lf 127007486173319) (lf 127007486173319)) (node (lf 7584211051) (lf 945860936114782244) (lf 7584211051) (lf 7584211051))) (node (node (lf 3154239499) (lf 3187075) (lf 6272640672762163413028) (lf 3154239499)) (node (lf 1974465) (lf 9298059812248247402512) (lf 1974465) (lf 1974465)) (node (lf 16040714439) (lf 7379562422871689527354) (lf 16040714439) (lf 16040714439)) (node (lf 8121147507) (lf 909834889686761540) (lf 8121147507) (lf 8121147507))) (node (node (lf 702645114753925252) (lf 927848736091652124) (lf 9002839861568947552294) (lf 702645114753925252)) (node (lf 9076653868811560468630) (lf 7600959361861928157208) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 67626206978123) (lf 9150666034429723279432) (lf 67626206978123) (lf 67626206978123)) (node (lf 16980541628) (lf 7453223270889304653832) (lf 16980541628) (lf 16980541628))) (node (node (lf 85837127537679366701088780) (lf 963877535123947578) (lf 8560181064089500958776) (lf 85837127537679366701088780)) (node (lf 68723839311901) (lf 1080949679992700956) (lf 68723839311901) (lf 68723839311901)) (node (lf 15638241477) (lf 74773166784520) (lf 15638241477) (lf 15638241477)) (node (lf 3440927) (lf 7231862344203410636812) (lf 3440927) (lf 3440927))))) (node (node (node (node (lf 1106053) (lf 3506479) (lf 765688908641288204) (lf 1106053)) (node (lf 778263) (lf 1080973869248479267) (lf 909830484996472892) (lf 778263)) (node (lf 1581247) (lf 1116988373152989230) (lf 1581247) (lf 1581247)) (node (lf 9076870068535266164902) (lf 909832137485139980) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 84122371432583) (lf 3490135) (lf 765693306687799316) (lf 84122371432583)) (node (lf 3959808043) (lf 7084252365015470014480) (lf 3959808043) (lf 3959808043)) (node (lf 15638012101) (lf 1135012667535654964) (lf 15638012101) (lf 15638012101)) (node (lf 1657395039200723048) (lf 1044926379995160614) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 1224996691971784712) (lf 878297594512916496) (lf 801730899799851044) (lf 1224996691971784712)) (node (lf 1089971177395601554) (lf 702645108243398680) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 102158438020456222141603906) (lf 8043681241621995257920) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 13872528070710259515448) (lf 1044946177043005514) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 1253401) (lf 107214061338670) (lf 8560136020396645777450) (lf 1253401)) (node (lf 16711622839) (lf 783712102170083356) (lf 16711622839) (lf 16711622839)) (node (lf 68725718556701) (lf 1135043453861691468) (lf 68725718556701) (lf 68725718556701)) (node (lf 8658067569) (lf 9002812823478508863496) (lf 8658067569) (lf 8658067569)))) (node (node (node (lf 872488965) (lf 3440955) (lf 8560117989505461846028) (lf 872488965)) (node (lf 1335331) (lf 119857706909772) (lf 945863680062013508) (lf 1335331)) (node (lf 1614019) (lf 864786791604420654) (lf 1614019) (lf 1614019)) (node (lf 136904835899593) (lf 860288693830090772) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 11476770955) (lf 3260771) (lf 8560117993903508357140) (lf 11476770955)) (node (lf 4093943821) (lf 837748699420852240) (lf 4093943821) (lf 4093943821)) (node (lf 99740291233317385788735498) (lf 1117005965339246644) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16577880243) (lf 882803389875388466) (lf 16577880243) (lf 16577880243))) (node (node (lf 5570453523) (lf 1080953530431176720) (lf 7305793448880598712356) (lf 5570453523)) (node (lf 31339638464533) (lf 9150368770466037219352) (lf 31339638464533) (lf 31339638464533)) (node (lf 64327672045637) (lf 1080969471202066496) (lf 64327672045637) (lf 64327672045637)) (node (lf 8389615707) (lf 6124949611188743929864) (lf 8389615707) (lf 8389615707))) (node (node (lf 12416393367) (lf 13086851124) (lf 9002893911361545863218) (lf 12416393367)) (node (lf 138001394393267) (lf 819740899189112860) (lf 138001394393267) (lf 138001394393267)) (node (lf 106994141370981130044981282) (lf 9150666044325327929434) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3211529) (lf 7748515291257270468616) (lf 3211529) (lf 3211529)))) (node (node (node (lf 13221601413) (lf 3293509) (lf 891789698207891468) (lf 13221601413)) (node (lf 56628540203047) (lf 131952334995540) (lf 1044950569250947154) (lf 56628540203047)) (node (lf 125357547602052) (lf 1135002771931103278) (lf 125357547602052) (lf 125357547602052)) (node (lf 1126030764498567338) (lf 747687704472633380) (lf 1126030764498567338) (lf 1126030764498567338))) (node (node (lf 86321394720901) (lf 3539313) (lf 891794096254402580) (lf 86321394720901)) (node (lf 16040452263) (lf 864770298393133072) (lf 16040452263) (lf 16040452263)) (node (lf 6241755149) (lf 9298023804341949300790) (lf 6241755149) (lf 6241755149)) (node (lf 112434528969722038816768052) (lf 882810542942093372) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 46732801155093) (lf 981891931351760920) (lf 8560235096289913225252) (lf 46732801155093)) (node (lf 101717107957927) (lf 9150404799263056248856) (lf 101717107957927) (lf 101717107957927)) (node (lf 1108003719927611542) (lf 7896134315027861192776) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 8389615733) (lf 7305577260705321746440) (lf 8389615733) (lf 8389615733))) (node (node (lf 14698111123) (lf 107214598144054) (lf 7748479288848530505784) (lf 14698111123)) (node (lf 68723839311931) (lf 9298023790048298139676) (lf 68723839311931) (lf 68723839311931)) (node (lf 1876069) (lf 801715506838388744) (lf 1876069) (lf 1876069)) (node (lf 3424537) (lf 7231790286609372577804) (lf 3424537) (lf 3424537)))) (node (node (node (lf 13355835527) (lf 3408207) (lf 6936714443421567451156) (lf 13355835527)) (node (lf 1368201) (lf 1135039060579942512) (lf 1368201) (lf 1368201)) (node (lf 8486466154191170060422) (lf 1116992771199516724) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7449960527) (lf 1044940127917113380) (lf 7449960527) (lf 7449960527))) (node (node (lf 5301985295) (lf 3416479) (lf 8560036937906308562980) (lf 5301985295)) (node (lf 32439284441139) (lf 981863889644388368) (lf 32439284441139) (lf 32439284441139)) (node (lf 1071970524325265550) (lf 9298023806540972556346) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 7986896983) (lf 107764958068804) (lf 7986896983) (lf 7986896983))) (node (node (lf 85772108734596) (lf 981891931620196380) (lf 7748515307749944885286) (lf 85772108734596)) (node (lf 66524279136309) (lf 9298059816646293913624) (lf 66524279136309) (lf 66524279136309)) (node (lf 120410684874907) (lf 963883575726948428) (lf 120410684874907) (lf 120410684874907)) (node (lf 1056863) (lf 9002749773083725561864) (lf 1056863) (lf 1056863))) (node (node (lf 103914386186389) (lf 105564055633984) (lf 945857082992246840) (lf 103914386186389)) (node (lf 8389107741) (lf 981870486714220572) (lf 8389107741) (lf 8389107741)) (node (lf 15369543845) (lf 1098953083654496264) (lf 15369543845) (lf 15369543845)) (node (lf 3178789) (lf 738667310877016076) (lf 3178789) (lf 3178789))))) (node (node (node (node (lf 1597573) (lf 3309875) (lf 6936777489418304241676) (lf 1597573)) (node (lf 1269903) (lf 1117002671837872200) (lf 9002956967253887303740) (lf 1269903)) (node (lf 1581121) (lf 819750794793762862) (lf 1581121) (lf 1581121)) (node (lf 66528037642313) (lf 105012756447244) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 10268844169) (lf 3490139) (lf 7231925398996240449556) (lf 10268844169)) (node (lf 102816082649227) (lf 702640712344371216) (lf 102816082649227) (lf 102816082649227)) (node (lf 1908937) (lf 981894675969933364) (lf 1908937) (lf 1908937)) (node (lf 1974505) (lf 860290894329774122) (lf 1974505) (lf 1974505))) (node (node (lf 9731956877) (lf 837759150552727568) (lf 7231952429390097743908) (lf 9731956877)) (node (lf 31339638579237) (lf 702645109854011416) (lf 31339638579237) (lf 31339638579237)) (node (lf 102158438020456222074355730) (lf 927847081589702720) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 136905775554793) (lf 1044950575089516626) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 31338296188949) (lf 1080971124630487086) (lf 1098971775352143914) (lf 31338296188949)) (node (lf 136902151184537) (lf 819740897712701468) (lf 136902151184537) (lf 136902151184537)) (node (lf 12839492372788973043740) (lf 8043744299713359953998) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 8657969217) (lf 7453313342881852227592) (lf 8657969217) (lf 8657969217)))) (node (node (node (lf 1409392645) (lf 3350935) (lf 7748479264659274694668) (lf 1409392645)) (node (lf 417827) (lf 136350381572172) (lf 1098986069003305028) (lf 417827)) (node (lf 1613893) (lf 7600959373956556062766) (lf 1613893) (lf 1613893)) (node (lf 16712016073) (lf 882786897200971796) (lf 16712016073) (lf 16712016073))) (node (node (lf 11476885643) (lf 3211625) (lf 7453331363877431509012) (lf 11476885643)) (node (lf 1351112876378849292) (lf 927820693310439440) (lf 1351112876378849292) (lf 1351112876378849292)) (node (lf 1053955576127045770) (lf 138546787287092) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 9224480056519836713138) (lf 1098983324385181746) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 14161191059) (lf 1135014318145765392) (lf 8560172045895129923620) (lf 14161191059)) (node (lf 64325524299813) (lf 864774695634239512) (lf 64325524299813) (lf 64325524299813)) (node (lf 12544308438262509879364) (lf 8855419045659984740416) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 8255135803) (lf 7231754255613330292744) (lf 8255135803) (lf 8255135803))) (node (node (lf 12416393353) (lf 13086916660) (lf 9002902918560800620594) (lf 12416393353)) (node (lf 102816351084699) (lf 7084387479601361141788) (lf 102816351084699) (lf 102816351084699)) (node (lf 1876163) (lf 105014501302310) (lf 1876163) (lf 1876163)) (node (lf 3408145) (lf 9002902895471056437256) (lf 3408145) (lf 3408145)))) (node (node (node (lf 7231862348606289805445) (lf 3227975) (lf 909804096717406220) (lf 7231862348606289805445)) (node (lf 12282355879) (lf 138551552344148) (lf 12282355879) (lf 12282355879)) (node (lf 47833655336967) (lf 1116988373153251374) (lf 47833655336967) (lf 47833655336967)) (node (lf 925797) (lf 860288694903832612) (lf 925797) (lf 925797))) (node (node (lf 85771571798154) (lf 3342709) (lf 909808494763917332) (lf 85771571798154)) (node (lf 131403384971407) (lf 8855301925681393827856) (lf 131403384971407) (lf 131403384971407)) (node (lf 43435743043599) (lf 9298059833138968330294) (lf 43435743043599) (lf 43435743043599)) (node (lf 139104933028069) (lf 945859282216828988) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 83418980732527781374738436) (lf 89620667072540) (lf 9003056033251550101540) (lf 83418980732527781374738436)) (node (lf 100617327796375) (lf 7379562404179991855128) (lf 100617327796375) (lf 100617327796375)) (node (lf 16711868617) (lf 981894675970031688) (lf 16711868617) (lf 16711868617)) (node (lf 8389566525) (lf 9002677715489687502856) (lf 8389566525) (lf 8389566525))) (node (node (lf 8043618171440365453450) (lf 981891933365026870) (lf 7305793459875714990136) (lf 8043618171440365453450)) (node (lf 4094124061) (lf 8043681221830785957916) (lf 4094124061) (lf 4094124061)) (node (lf 7047258149) (lf 860290892048072712) (lf 7047258149) (lf 7047258149)) (node (lf 3375389) (lf 666609716838957068) (lf 3375389) (lf 3375389)))) (node (node (node (lf 7305658333200028598407) (lf 3539279) (lf 7748371182666264117268) (lf 7305658333200028598407)) (node (lf 15637733513) (lf 684626311687372816) (lf 15637733513) (lf 15637733513)) (node (lf 40136939708425) (lf 102259682132020) (lf 40136939708425) (lf 40136939708425)) (node (lf 16175194343) (lf 860280998456541222) (lf 16175194343) (lf 16175194343))) (node (node (lf 11745222795) (lf 3359103) (lf 6936741473815424745508) (lf 11745222795)) (node (lf 32439284424723) (lf 927820693713305616) (lf 32439284424723) (lf 32439284424723)) (node (lf 1695889) (lf 9150485882748046737466) (lf 1695889) (lf 1695889)) (node (lf 16712130775) (lf 1098986074036666436) (lf 16712130775) (lf 16712130775))) (node (node (lf 3691175955) (lf 1135014318951071772) (lf 6936777505910978658346) (lf 3691175955)) (node (lf 35737953542169) (lf 981868287690899480) (lf 35737953542169) (lf 35737953542169)) (node (lf 120410617757850) (lf 117653516222540) (lf 120410617757850) (lf 120410617757850)) (node (lf 974959) (lf 6567806576947399835656) (lf 974959) (lf 974959))) (node (node (lf 86321998758028) (lf 981890282822516800) (lf 1098979471933538360) (lf 86321998758028)) (node (lf 139101174472861) (lf 8043744272225569259548) (lf 139101174472861) (lf 139101174472861)) (node (lf 7047274567) (lf 738667311078342668) (lf 7047274567) (lf 7047274567)) (node (lf 3309861) (lf 6567788564747913576460) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 1597575) (lf 3359031) (lf 8560090967907697573900) (lf 1597575)) (node (lf 1564815) (lf 113254932774947) (lf 7453376426261984362564) (lf 1564815)) (node (lf 11806492703664705601568) (lf 7084387489496965791790) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 13282196226605860044872) (lf 1098983321835044876) (lf 13282196226605860044872) (lf 13282196226605860044872))) (node (node (lf 1138699) (lf 3244381) (lf 801722103706828820) (lf 1138699)) (node (lf 1053937981793255562) (lf 7084333429808762830864) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 1663051) (lf 5637767220) (lf 1663051) (lf 1663051)) (node (lf 7986896947) (lf 945860936517435434) (lf 7986896947) (lf 7986896947))) (node (node (lf 1187981) (lf 89619861962768) (lf 8560118002699601379364) (lf 1187981)) (node (lf 33538661834773) (lf 783709901536215064) (lf 33538661834773) (lf 33538661834773)) (node (lf 1089990970752647314) (lf 1080969471202000960) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 16712130745) (lf 127556167467100) (lf 16712130745) (lf 16712130745))) (node (node (lf 10330428900450345598996) (lf 100066497314868) (lf 7231970451485188653106) (lf 10330428900450345598996)) (node (lf 33539064487979) (lf 85767007666204) (lf 33539064487979) (lf 33539064487979)) (node (lf 778331) (lf 9150666037728258162766) (lf 778331) (lf 778331)) (node (lf 3219847) (lf 9002839845076273135624) (lf 3219847) (lf 3219847)))) (node (node (node (lf 4630683653) (lf 3473729) (lf 7305793435686459179020) (lf 4630683653)) (node (lf 1466531) (lf 113262784577614) (lf 8560235114981610897478) (lf 1466531)) (node (lf 97926681079912863791333380) (lf 8855337970971087274030) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 876619) (lf 945860935041040404) (lf 876619) (lf 876619))) (node (node (lf 1155085) (lf 3309933) (lf 9002857866071852417044) (lf 1155085)) (node (lf 11142112669538808283150) (lf 819734302119346192) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 5167996997) (lf 1135039055815114804) (lf 5167996997) (lf 5167996997)) (node (lf 66528306159669) (lf 891813887665029176) (lf 66528306159669) (lf 66528306159669))) (node (node (lf 14161240211) (lf 878301993096364056) (lf 891802892347424804) (lf 14161240211)) (node (lf 93091568025198314593222676) (lf 1080947480969248792) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 12618104422856248573974) (lf 927851479636213832) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 16980598971) (lf 630578720796672008) (lf 16980598971) (lf 16980598971))) (node (node (lf 6107144219) (lf 131954482479156) (lf 8560235103986494619698) (lf 6107144219)) (node (lf 9224227824150620029098) (lf 8855274910680699322396) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1892547) (lf 630578720997998600) (lf 1892547) (lf 1892547)) (node (lf 3522833) (lf 1098953083654471688) (lf 3522833) (lf 3522833)))) (node (node (node (lf 4764803079) (lf 3162443) (lf 8560235083095773691916) (lf 4764803079)) (node (lf 15503646887) (lf 1135024766928781398) (lf 15503646887) (lf 15503646887)) (node (lf 98531217821732469624815622) (lf 9298239972726016966702) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1024101) (lf 891817740586237988) (lf 1024101) (lf 1024101))) (node (node (lf 1140973579) (lf 3449251) (lf 9002956945263654748180) (lf 1140973579)) (node (lf 1974447) (lf 900799095949033488) (lf 1974447) (lf 1974447)) (node (lf 12322920488879339913230) (lf 1116992771199696950) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 136355885498596) (lf 1098983325056270396) (lf 136355885498596) (lf 136355885498596))) (node (node (lf 83418980840616371656237060) (lf 900827138327379996) (lf 7305676356389798494246) (lf 83418980840616371656237060)) (node (lf 7010591510958326464662) (lf 8855301930079440338968) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 16711753881) (lf 8855401035659521736776) (lf 16711753881) (lf 16711753881)) (node (lf 16980590836) (lf 6789140484234552836104) (lf 16980590836) (lf 16980590836))) (node (node (lf 51129237020685) (lf 900827140340645946) (lf 8560172056890246201400) (lf 51129237020685)) (node (lf 35738221977629) (lf 927827290380402716) (lf 35738221977629) (lf 35738221977629)) (node (lf 7852564549) (lf 891787499385962504) (lf 7852564549) (lf 7852564549)) (node (lf 3490077) (lf 6272631652368769122316) (lf 3490077) (lf 3490077)))) (node (node (node (lf 40133852209159) (lf 3277139) (lf 6789149498030877360148) (lf 40133852209159)) (node (lf 12416491657) (lf 684626313297985552) (lf 12416491657) (lf 12416491657)) (node (lf 13490512069) (lf 900825483422728244) (lf 13490512069) (lf 13490512069)) (node (lf 16040943791) (lf 882810541465698342) (lf 16040943791) (lf 16040943791))) (node (node (lf 13892968591) (lf 3473791) (lf 765702102780821540) (lf 13892968591)) (node (lf 92487031319406406334308386) (lf 1134986279256752144) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 131955221397648) (lf 1116994970222952506) (lf 131955221397648) (lf 131955221397648)) (node (lf 16577781943) (lf 945864786217418822) (lf 16577781943) (lf 16577781943))) (node (node (lf 12282175639) (lf 878301994572759086) (lf 9002812842170206535722) (lf 12282175639)) (node (lf 11511056563710617616408) (lf 1080947480969510936) (lf 11511056563710617616408) (lf 11511056563710617616408)) (node (lf 51133398294605) (lf 138546787287116) (lf 51133398294605) (lf 51133398294605)) (node (lf 2056439) (lf 7305676339897124077576) (lf 2056439) (lf 2056439))) (node (node (lf 270363) (lf 109962102145096) (lf 7748515319844572790844) (lf 270363)) (node (lf 1135012671898730652) (lf 9298275991627431346204) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 16577798375) (lf 765688908842614796) (lf 16577798375) (lf 16577798375)) (node (lf 3260711) (lf 7305658327697637818380) (lf 3260711) (lf 3260711)))))) (node (node (node (node (node (lf 155655) (lf 3408175) (lf 7231889365801174908940) (lf 155655)) (node (lf 221199) (lf 109962102210632) (lf 891816086486958140) (lf 221199)) (node (lf 516155) (lf 95662612316206) (lf 516155) (lf 516155)) (node (lf 16577781959) (lf 882782499154460684) (lf 16577781959) (lf 16577781959))) (node (node (lf 9740205138888510980100) (lf 3408215) (lf 6567806583544469602324) (lf 9740205138888510980100)) (node (lf 1908873) (lf 9297843639466133225488) (lf 1908873) (lf 1908873)) (node (lf 15638012103) (lf 981890277923356724) (lf 15638012103) (lf 15638012103)) (node (lf 1974385) (lf 105014501277734) (lf 1974385) (lf 1974385))) (node (node (lf 10035172900632860393480) (lf 734172510832263184) (lf 7231925407792333471780) (lf 10035172900632860393480)) (node (lf 133602945163411) (lf 9150666003643397701648) (lf 133602945163411) (lf 133602945163411)) (node (lf 63228026216531) (lf 900825483691229248) (lf 63228026216531) (lf 63228026216531)) (node (lf 66528306077753) (lf 1098987168514957382) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 14429642887) (lf 107214061273134) (lf 8560118005998136262698) (lf 14429642887)) (node (lf 106115288719513) (lf 6715398554930970476572) (lf 106115288719513) (lf 106115288719513)) (node (lf 68725718605853) (lf 1117012562409111628) (lf 68725718605853) (lf 68725718605853)) (node (lf 1958079) (lf 7305712368694143107080) (lf 1958079) (lf 1958079)))) (node (node (node (lf 1597587) (lf 3211577) (lf 7453313345080875483148) (lf 1597587)) (node (lf 2214797329) (lf 13086916684) (lf 909834883042984004) (lf 2214797329)) (node (lf 581699) (lf 7379562416274619760686) (lf 581699) (lf 581699)) (node (lf 16712016103) (lf 747678908379611156) (lf 16712016103) (lf 16712016103))) (node (node (lf 5033517067) (lf 3514795) (lf 7305739396888977145876) (lf 5033517067)) (node (lf 352293) (lf 8855220860888101011472) (lf 352293) (lf 352293)) (node (lf 99739700883462732043010058) (lf 138546787221556) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 16443662547) (lf 1098971775352168490) (lf 16443662547) (lf 16443662547))) (node (node (lf 3422724115) (lf 963877532305375248) (lf 846766896073637924) (lf 3422724115)) (node (lf 33538930286629) (lf 783709903146827800) (lf 33538930286629) (lf 33538930286629)) (node (lf 64327135158341) (lf 9298086860234290741312) (lf 64327135158341) (lf 64327135158341)) (node (lf 2056315) (lf 1099005860212703327) (lf 2056315) (lf 2056315))) (node (node (lf 101715094462613) (lf 105557613084724) (lf 7305793456577180106802) (lf 101715094462613)) (node (lf 94905178124558541550600218) (lf 6863008536317934354460) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 876647) (lf 1117024657037197396) (lf 876647) (lf 876647)) (node (lf 3326211) (lf 846751502910849032) (lf 3326211) (lf 3326211)))) (node (node (node (lf 13221568645) (lf 3195205) (lf 9002893890470824935436) (lf 13221568645)) (node (lf 125355399856260) (lf 1117005970372755534) (lf 945866978596896842) (lf 125355399856260)) (node (lf 109964384813188) (lf 963865983540887598) (lf 109964384813188) (lf 109964384813188)) (node (lf 16846250187) (lf 1044916484390510612) (lf 16846250187) (lf 16846250187))) (node (node (lf 5167521805) (lf 3457393) (lf 8560172037099036901396) (lf 5167521805)) (node (lf 11745452175) (lf 837748701165731856) (lf 11745452175) (lf 11745452175)) (node (lf 6241755205) (lf 864791189650931766) (lf 6241755205) (lf 6241755205)) (node (lf 68727329169461) (lf 1044936275599810616) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 29139004497941) (lf 107212584943640) (lf 8560199067492894195748) (lf 29139004497941)) (node (lf 30239992635415) (lf 819738700165857304) (lf 30239992635415) (lf 30239992635415)) (node (lf 16577650887) (lf 1117002666804346952) (lf 16577650887) (lf 16577650887)) (node (lf 16846119099) (lf 6789068426640514777096) (lf 16846119099) (lf 16846119099))) (node (node (lf 12550643867) (lf 878307492667850806) (lf 7231970454783723536440) (lf 12550643867)) (node (lf 35738222026805) (lf 864776895999770652) (lf 35738222026805) (lf 35738222026805)) (node (lf 1990851) (lf 860278797419986952) (lf 1990851) (lf 1990851)) (node (lf 3326229) (lf 6567707499954620760076) (lf 3326229) (lf 3326229)))) (node (node (node (lf 11208302727) (lf 3342667) (lf 6272631656766815633428) (lf 11208302727)) (node (lf 11208532105) (lf 1135026965952036954) (lf 11208532105) (lf 11208532105)) (node (lf 8486466157489772093634) (lf 100060658843700) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 7584211047) (lf 945846088077295652) (lf 7584211047) (lf 7584211047))) (node (node (lf 5301723147) (lf 3219847) (lf 6936723459416915230756) (lf 5301723147)) (node (lf 1974417) (lf 927820693310636048) (lf 1974417) (lf 1974417)) (node (lf 13893165199) (lf 864793388137316410) (lf 13893165199) (lf 13893165199)) (node (lf 8121147495) (lf 909834883244310596) (lf 8121147495) (lf 8121147495))) (node (node (lf 85772108734610) (lf 107212853379100) (lf 7231970444888118886438) (lf 85772108734610)) (node (lf 1515577) (lf 900803493995544600) (lf 1515577) (lf 1515577)) (node (lf 104576584825608357357961242) (lf 9298239987019668127816) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 1056891) (lf 7748371176069194350600) (lf 1056891) (lf 1056891))) (node (node (lf 85837127663781805736280084) (lf 1080966176089964602) (lf 9002902921859335503928) (lf 85837127663781805736280084)) (node (lf 4094074909) (lf 1116978477548535836) (lf 4094074909) (lf 4094074909)) (node (lf 15638241445) (lf 1044940126038065160) (lf 15638241445) (lf 15638241445)) (node (lf 3473695) (lf 7305649320498383061004) (lf 3473695) (lf 3473695))))) (node (node (node (node (lf 1138821) (lf 3522863) (lf 8560054939110678544396) (lf 1138821)) (node (lf 778255) (lf 1080973872671359048) (lf 8560199080687033729084) (lf 778255)) (node (lf 1564859) (lf 6863008546213539004462) (lf 1564859) (lf 1564859)) (node (lf 1908841) (lf 909804096918732812) (lf 1908841) (lf 1908841))) (node (node (lf 10268778631) (lf 3359067) (lf 9002776801278559600660) (lf 10268778631)) (node (lf 3154468875) (lf 7379400270195359711248) (lf 3154468875) (lf 3154468875)) (node (lf 13490495625) (lf 109956263641140) (lf 13490495625) (lf 13490495625)) (node (lf 16175194345) (lf 1098983323579875366) (lf 16175194345) (lf 16175194345))) (node (node (lf 1224996691971768328) (lf 89619861766160) (lf 8560090981101837107236) (lf 1224996691971768328)) (node (lf 1089973376418857106) (lf 6715317487938654404632) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 102157552558725185994768402) (lf 8855337980866691924032) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 13872496543863466164280) (lf 1044946171204460618) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 13745439023113) (lf 963865988708352046) (lf 7305793452179133595690) (lf 13745439023113)) (node (lf 136901614297241) (lf 783712102706954268) (lf 136901614297241) (lf 136901614297241)) (node (lf 68725718491165) (lf 963883575726997582) (lf 68725718491165) (lf 68725718491165)) (node (lf 8658067521) (lf 6936804508817045258248) (lf 8658067521) (lf 8658067521)))) (node (node (node (lf 1409359877) (lf 3473723) (lf 9002839847275296391180) (lf 1409359877)) (node (lf 303139) (lf 119859854393420) (lf 8560235113882099269700) (lf 303139)) (node (lf 1630403) (lf 8043645202929371578414) (lf 1630403) (lf 1630403)) (node (lf 16712016101) (lf 828743701672427540) (lf 16712016101) (lf 16712016101))) (node (node (lf 13624254603) (lf 3309923) (lf 9002839851673342902292) (lf 13624254603)) (node (lf 499749) (lf 864770297587728400) (lf 499749) (lf 499749)) (node (lf 129207314800843) (lf 117653516222516) (lf 129207314800843) (lf 129207314800843)) (node (lf 16846315731) (lf 891810589130145842) (lf 16846315731) (lf 16846315731))) (node (node (lf 10134659219) (lf 1080971122617221136) (lf 7453367401470543560740) (lf 10134659219)) (node (lf 64325255864357) (lf 9297942723055982067736) (lf 64325255864357) (lf 64325255864357)) (node (lf 51132995510293) (lf 1116998268757901376) (lf 51132995510293) (lf 51132995510293)) (node (lf 8389615675) (lf 6272523563778688778248) (lf 8389615675) (lf 8389615675))) (node (node (lf 101715094446217) (lf 113262784528436) (lf 7748524321546269409330) (lf 101715094446217)) (node (lf 103916399583387) (lf 819740899725983772) (lf 103916399583387) (lf 103916399583387)) (node (lf 1892581) (lf 9298276037806919712880) (lf 1892581) (lf 1892581)) (node (lf 3293449) (lf 882780299929878536) (lf 3293449) (lf 3293449)))) (node (node (node (lf 11074183301) (lf 3342661) (lf 8560181039900245147660) (lf 11074183301)) (node (lf 10846928735012479320070) (lf 131954482479188) (lf 1098993765584699474) (lf 10846928735012479320070)) (node (lf 1630279) (lf 927837186387722286) (lf 1630279) (lf 1630279)) (node (lf 7584178253) (lf 860280998322323492) (lf 7584178253) (lf 7584178253))) (node (node (lf 702640716170477700) (lf 3178869) (lf 8560181044298291658772) (lf 702640716170477700)) (node (lf 16040452239) (lf 7600923328666862616592) (lf 16040452239) (lf 16040452239)) (node (lf 12249052438445024641036) (lf 900819986133090358) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 112434676543674628493180980) (lf 882808887433527356) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 29139004465157) (lf 1080971123154092056) (lf 9002956954059747770404) (lf 29139004465157)) (node (lf 101717107957911) (lf 9297978751853001097240) (lf 101717107957911) (lf 101717107957911)) (node (lf 1761481) (lf 9150512912042392404040) (lf 1761481) (lf 1761481)) (node (lf 8389615677) (lf 7748299118475156291592) (lf 8389615677) (lf 8389615677))) (node (node (lf 12550627467) (lf 927848737836482614) (lf 846777891189915704) (lf 12550627467)) (node (lf 4094124085) (lf 900805692481929244) (lf 4094124085) (lf 4094124085)) (node (lf 860261) (lf 828737102455177224) (lf 860261) (lf 860261)) (node (lf 3473689) (lf 7305577262904345001996) (lf 3473689) (lf 3473689)))) (node (node (node (lf 11208417415) (lf 3440975) (lf 7231862348601457147924) (lf 11208417415)) (node (lf 1908903) (lf 1135043458626453624) (lf 1908903) (lf 1908903)) (node (lf 8486466157489704943750) (lf 1135007169977434164) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7449731119) (lf 1044925280483532836) (lf 7449731119) (lf 7449731119))) (node (node (lf 9731956875) (lf 3441021) (lf 9002758795676143108132) (lf 9731956875)) (node (lf 30240126951443) (lf 1080943082922934288) (lf 30240126951443) (lf 30240126951443)) (node (lf 1695945) (lf 900822185156345914) (lf 1695945) (lf 1695945)) (node (lf 7986667575) (lf 107758515617860) (lf 7986667575) (lf 7986667575))) (node (node (lf 1237015) (lf 1080953531236483100) (lf 9002893904764476096550) (lf 1237015)) (node (lf 35737953558553) (lf 927825091357147160) (lf 35737953558553) (lf 35737953558553)) (node (lf 138003407855771) (lf 981897974504865868) (lf 138003407855771) (lf 138003407855771)) (node (lf 1007735) (lf 6272640657369000624136) (lf 1007735) (lf 1007735))) (node (node (lf 103914386186381) (lf 105558217089088) (lf 8560235107285029503032) (lf 103914386186381)) (node (lf 106115557187741) (lf 1080949679992766492) (lf 106115557187741) (lf 106115557187741)) (node (lf 1099005867796758692) (lf 860268902083624972) (lf 1099005867796758692) (lf 1099005867796758692)) (node (lf 3195173) (lf 8560027917512914272268) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 1138823) (lf 3326259) (lf 7231925394598193938444) (lf 1138823)) (node (lf 1564827) (lf 1135017065582231587) (lf 1044938474623041596) (lf 1564827)) (node (lf 11806208975238779568160) (lf 8855256906177794457646) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 13282196226605860044900) (lf 76972190040076) (lf 13282196226605860044900) (lf 13282196226605860044900))) (node (node (lf 13490069641) (lf 3539291) (lf 7305712375291212873748) (lf 13490069641)) (node (lf 129205167055019) (lf 8855139796094808195088) (lf 129205167055019) (lf 129205167055019)) (node (lf 1646729) (lf 1080973869248479284) (lf 1646729) (lf 1646729)) (node (lf 1990771) (lf 882810541734133802) (lf 1990771) (lf 1990771))) (node (node (lf 1187983) (lf 878304191582781456) (lf 7305739405685070168100) (lf 1187983)) (node (lf 31339638579221) (lf 8855139800492854706200) (lf 31339638579221) (lf 31339638579221)) (node (lf 1089990970954113218) (lf 105558754033728) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 16712130805) (lf 1044950569250971730) (lf 16712130805) (lf 16712130805))) (node (node (lf 31337759285257) (lf 1116988376039227438) (lf 6936804531906789441586) (lf 31337759285257)) (node (lf 16711622809) (lf 837755296490618908) (lf 16711622809) (lf 16711622809)) (node (lf 12839492372788972978204) (lf 8855401038958056620110) (lf 12839492372788972978204) (lf 12839492372788972978204)) (node (lf 3162371) (lf 7748461248061741924360) (lf 3162371) (lf 3162371)))) (node (node (node (lf 2483134469) (lf 3375425) (lf 846753701934104588) (lf 2483134469)) (node (lf 1351843) (lf 136352529055820) (lf 9003056050843736145988) (lf 1351843)) (node (lf 46734412161093) (lf 900815588623450158) (lf 46734412161093) (lf 46734412161093)) (node (lf 9150666052579048063176) (lf 891817739512496148) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 13624369291) (lf 3309929) (lf 7748479269057321205780) (lf 13624369291)) (node (lf 1433647) (lf 79170474770448) (lf 1433647) (lf 1433647)) (node (lf 1053962173196812426) (lf 1080981565829988404) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 2007157) (lf 860290895269298232) (lf 2007157) (lf 2007157))) (node (node (lf 12013723795) (lf 878287699444989976) (lf 9002893903664964468772) (lf 12013723795)) (node (lf 64325524299797) (lf 900803493190074392) (lf 64325524299797) (lf 64325524299797)) (node (lf 1761367) (lf 9150666030031676768320) (lf 1761367) (lf 1761367)) (node (lf 16980599027) (lf 7305541231908302716936) (lf 16980599027) (lf 16980599027))) (node (node (lf 828746454143238280) (lf 117660831105076) (lf 7748542335944778924082) (lf 828746454143238280)) (node (lf 138001260109995) (lf 7379535384781250838556) (lf 138001260109995) (lf 138001260109995)) (node (lf 1876131) (lf 107764958093380) (lf 1876131) (lf 1876131)) (node (lf 3440913) (lf 945830694713180168) (lf 3440913) (lf 3440913)))) (node (node (node (lf 1105927) (lf 3293511) (lf 8560199054298754662412) (lf 1105927)) (node (lf 11745419399) (lf 981902379597906006) (lf 11745419399) (lf 11745419399)) (node (lf 98531217821735768226848834) (lf 1135002771931168814) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 8389533773) (lf 860290893927120932) (lf 8389533773) (lf 8389533773))) (node (node (lf 85771370446980) (lf 3252619) (lf 9002920916466635718676) (lf 85771370446980)) (node (lf 8781505959233624260750) (lf 9298023783451228373008) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 12322920488879339946054) (lf 927841584031563830) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 1135043461982863588) (lf 105015977672764) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 83418980840616371656237074) (lf 107212853116956) (lf 6789167522324991524902) (lf 83418980840616371656237074)) (node (lf 135801968418983) (lf 864774696439644184) (lf 135801968418983) (lf 135801968418983)) (node (lf 2040009) (lf 1080973869248577608) (lf 2040009) (lf 2040009)) (node (lf 8389369917) (lf 6125057697579801018376) (lf 8389369917) (lf 8389369917))) (node (node (lf 1286173) (lf 1080971125167358006) (lf 7453367412465659838520) (lf 1286173)) (node (lf 8389107771) (lf 8855337961075482624028) (lf 8389107771) (lf 8389107771)) (node (lf 958565) (lf 846751503112175624) (lf 958565) (lf 958565)) (node (lf 3391773) (lf 8559955859918876213260) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1122313) (lf 3162451) (lf 738671708923527188) (lf 1122313)) (node (lf 1515685) (lf 6715299469142098378768) (lf 1515685) (lf 1515685)) (node (lf 57729259986953) (lf 102260219002932) (lf 57729259986953) (lf 57729259986953)) (node (lf 16175194319) (lf 860285396503117862) (lf 16175194319) (lf 16175194319))) (node (node (lf 13892706443) (lf 3383707) (lf 7231889378995314442276) (lf 13892706443)) (node (lf 63225878470707) (lf 9298086833846011674640) (lf 63225878470707) (lf 63225878470707)) (node (lf 1974473) (lf 9298059835337991585850) (lf 1974473) (lf 1974473)) (node (lf 16712130743) (lf 1098986069003329604) (lf 16712130743) (lf 16712130743))) (node (node (lf 5838921751) (lf 95668450787374) (lf 7231925411090868355114) (lf 5838921751)) (node (lf 66524816023605) (lf 1080947480969445400) (lf 66524816023605) (lf 66524816023605)) (node (lf 137453652033690) (lf 119852807913548) (lf 137453652033690) (lf 137453652033690)) (node (lf 974943) (lf 6789167505832317108232) (lf 974943) (lf 974943))) (node (node (lf 103364630364308) (lf 1080971125838446656) (lf 9003056044246666379320) (lf 103364630364308)) (node (lf 105565801365660) (lf 9298140883638609985564) (lf 105565801365660) (lf 105565801365660)) (node (lf 7047274535) (lf 860278797688422412) (lf 7047274535) (lf 7047274535)) (node (lf 3326245) (lf 6789149493632830849036) (lf 3326245) (lf 3326245))))) (node (node (node (node (lf 1204363) (lf 3408183) (lf 9002812825677532119052) (lf 1204363)) (node (lf 104463940632718) (lf 113260637044812) (lf 7748524331441874059332) (lf 104463940632718)) (node (lf 11806492703664705568800) (lf 837765193303277614) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 13282196226605860028488) (lf 1098955282677751820) (lf 13282196226605860028488) (lf 13282196226605860028488))) (node (node (lf 2885787659) (lf 3277149) (lf 8560090972305744085012) (lf 2885787659)) (node (lf 1053944578863022218) (lf 7379481334988652527632) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 50033081294923) (lf 117653516156980) (lf 50033081294923) (lf 50033081294923)) (node (lf 8255332403) (lf 945849386612178986) (lf 8255332403) (lf 8255332403))) (node (node (lf 1187977) (lf 107212048007184) (lf 9002839860469435924516) (lf 1187977)) (node (lf 64325524299827) (lf 6715398552731947221016) (lf 64325524299827) (lf 64325524299827)) (node (lf 8929206034056095482002) (lf 1116998268757835840) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16712114409) (lf 127550328922204) (lf 16712114409) (lf 16712114409))) (node (node (lf 10330428896601853558792) (lf 107214597963828) (lf 7305757427780161077298) (lf 10330428896601853558792)) (node (lf 33539064422427) (lf 85767544537116) (lf 33539064422427) (lf 33539064422427)) (node (lf 778327) (lf 9298276019115222040654) (lf 778327) (lf 778327)) (node (lf 3227907) (lf 7231970428395444469768) (lf 3227907) (lf 3227907)))) (node (node (node (lf 4630814725) (lf 3506497) (lf 7453367388276404027404) (lf 4630814725)) (node (lf 1351717) (lf 963883583041880142) (lf 9002956972751445442630) (lf 1351717)) (node (lf 97926681115941660810297348) (lf 9150485876150976970798) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 876587) (lf 945837291984273428) (lf 876587) (lf 876587))) (node (node (lf 1140957195) (lf 3211631) (lf 7305793440084505690132) (lf 1140957195)) (node (lf 11142328850567594852390) (lf 819734302656217104) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 42336231399437) (lf 1135043453861691444) (lf 42336231399437) (lf 42336231399437)) (node (lf 68727597867093) (lf 909828286174543928) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 14161436819) (lf 878307490654584856) (lf 8560181053094384680996) (lf 14161436819)) (node (lf 1499191) (lf 1116976278525083672) (lf 1499191) (lf 1499191)) (node (lf 103367511432038389123694614) (lf 109956800544840) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 16846315739) (lf 8559919828922833928200) (lf 16846315739) (lf 16846315739))) (node (node (lf 3959644179) (lf 138549404860468) (lf 9002956961756329164850) (lf 3959644179)) (node (lf 9224227824150620029082) (lf 9297996768450533867548) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1892515) (lf 860268901815189512) (lf 1892515) (lf 1892515)) (node (lf 3178773) (lf 9003056017858387312648) (lf 3178773) (lf 3178773)))) (node (node (node (lf 2617434119) (lf 3195211) (lf 9002956940865608237068) (lf 2617434119)) (node (lf 15503515783) (lf 1080983768276009050) (lf 15503515783) (lf 15503515783)) (node (lf 98531217821735768159698950) (lf 9298276001523035996206) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1024077) (lf 891802892548751396) (lf 1024077) (lf 1024077))) (node (node (lf 1140973575) (lf 3473785) (lf 1044916484390486036) (lf 1140973575)) (node (lf 16174817455) (lf 8043681215233716191248) (lf 16174817455) (lf 16174817455)) (node (lf 13893198023) (lf 1116992771199762486) (lf 13893198023) (lf 13893198023)) (node (lf 138554908754148) (lf 1098981670956818492) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 86321931657363) (lf 89620667269148) (lf 6936777503711955402790) (lf 86321931657363)) (node (lf 9076653869361651925158) (lf 9150449835259330035736) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 136353804779672) (lf 9298122893429356281928) (lf 136353804779672) (lf 136353804779672)) (node (lf 139105000128700) (lf 6936714436824497684488) (lf 139105000128700) (lf 139105000128700))) (node (node (lf 51131384569877) (lf 102265520750650) (lf 9002893914660080746552) (lf 51131384569877)) (node (lf 68723839311925) (lf 85767544733724) (lf 68723839311925) (lf 68723839311925)) (node (lf 7852564517) (lf 909832137216704520) (lf 7852564517) (lf 7852564517)) (node (lf 3522845) (lf 6567779557548658819084) (lf 3522845) (lf 3522845)))) (node (node (node (lf 13745036271621) (lf 3293523) (lf 6936723450620822208532) (lf 13745036271621)) (node (lf 15637880997) (lf 7600743184681767469072) (lf 15637880997) (lf 15637880997)) (node (lf 13490512069) (lf 105558217064500) (lf 13490512069) (lf 13490512069)) (node (lf 16040911055) (lf 882796792805621798) (lf 16040911055) (lf 16040911055))) (node (node (lf 7600842263877932630150) (lf 3506559) (lf 8560054952304818077732) (lf 7600842263877932630150)) (node (lf 92487031301390908245950482) (lf 8043744265628499492880) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 1728595) (lf 1135009369000869946) (lf 1728595) (lf 1728595)) (node (lf 16577650871) (lf 945864779774967878) (lf 16577650871) (lf 16577650871))) (node (node (lf 14429659287) (lf 837765199141748782) (lf 6936804527508742930474) (lf 14429659287)) (node (lf 11511308769138242404404) (lf 1116976278525345816) (lf 11511308769138242404404) (lf 11511308769138242404404)) (node (lf 68725718605909) (lf 981902372551442508) (lf 68725718605909) (lf 68725718605909)) (node (lf 2056431) (lf 8560054936911655288840) (lf 2056431) (lf 2056431))) (node (node (lf 270359) (lf 109956263641155) (lf 882808887232200764) (lf 270359)) (node (lf 138551150198940) (lf 819750793317351470) (lf 138551150198940) (lf 138551150198940)) (node (lf 15638257863) (lf 860285394758287372) (lf 15638257863) (lf 15638257863)) (node (lf 3309863) (lf 9002758782482003574796) (lf 3309863) (lf 3309863)))))) (node (node (node (node (node (lf 155659) (lf 3440943) (lf 7305676342096147333132) (lf 155659)) (node (lf 778267) (lf 963880284506996808) (lf 8560181066288524214332) (lf 778267)) (node (lf 516151) (lf 95663149187118) (lf 516151) (lf 516151)) (node (lf 16577781927) (lf 891817738975625228) (lf 16577781927) (lf 16577781927))) (node (node (lf 9740205143286557491204) (lf 3424599) (lf 6789167512429386874900) (lf 9740205143286557491204)) (node (lf 1044936279761125512) (lf 702640710196887568) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 13490512009) (lf 1080969471201902644) (lf 13490512009) (lf 13490512009)) (node (lf 7584211049) (lf 91265841201190) (lf 7584211049) (lf 7584211049))) (node (node (lf 1224988445433233416) (lf 878287698908119056) (lf 7305712384087305895972) (lf 1224988445433233416)) (node (lf 837769598262853778) (lf 9298239956233342550032) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 50033618214931) (lf 7600959383852160712768) (lf 50033618214931) (lf 50033618214931)) (node (lf 13872528070710259515496) (lf 945866978798223434) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 14429905047) (lf 927848737299611694) (lf 9002839863767970807850) (lf 14429905047)) (node (lf 136902151184567) (lf 7084333436405832597532) (lf 136902151184567) (lf 136902151184567)) (node (lf 68725718556749) (lf 1135026961187029068) (lf 68725718556749) (lf 68725718556749)) (node (lf 137455464202430) (lf 801715506637062152) (lf 137455464202430) (lf 137455464202430)))) (node (node (node (lf 7158066364012550996100) (lf 3359035) (lf 7748461250260765179916) (lf 7158066364012550996100)) (node (lf 4362346521) (lf 117658683621452) (lf 8560199085085080240196) (lf 4362346521)) (node (lf 614467) (lf 864786791067549742) (lf 614467) (lf 614467)) (node (lf 136905372803301) (lf 860280997248581652) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 9597722763) (lf 3162467) (lf 7748461254658811691028) (lf 9597722763)) (node (lf 499755) (lf 9297942718657935556624) (lf 499755) (lf 499755)) (node (lf 99740291179273090748661770) (lf 113255335444532) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16443662515) (lf 860290894866645042) (lf 16443662515) (lf 16443662515))) (node (node (lf 5570207763) (lf 981874338628845584) (lf 8560136017098110894116) (lf 5570207763)) (node (lf 33538930286613) (lf 7600842268271616311320) (lf 33538930286613) (lf 33538930286613)) (node (lf 46734814781461) (lf 963875879145603136) (lf 46734814781461) (lf 46734814781461)) (node (lf 8389615731) (lf 5460866824533992112136) (lf 8389615731) (lf 8389615731))) (node (node (lf 10268893333) (lf 109964249595956) (lf 882803389674061874) (lf 10268893333)) (node (lf 103916399648939) (lf 7084369465202851627036) (lf 103916399648939) (lf 103916399648939)) (node (lf 942183) (lf 1135039055815114836) (lf 942183) (lf 942183)) (node (lf 3350935) (lf 8560136001704948105224) (lf 3350935) (lf 3350935)))) (node (node (node (lf 10000375941) (lf 3227973) (lf 7453376395475658784780) (lf 10000375941)) (node (lf 1368103) (lf 1135020368882270286) (lf 1044946171204436042) (lf 1368103)) (node (lf 1026930679425286276) (lf 1080959575597350958) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 16846250155) (lf 1098983322371915796) (lf 16846250155) (lf 16846250155))) (node (node (lf 5167620109) (lf 3482023) (lf 9002893894868871446548) (lf 5167620109)) (node (lf 16040452267) (lf 9297996761853464100880) (lf 16040452267) (lf 16040452267)) (node (lf 51132458639373) (lf 8855301946572114755638) (lf 51132458639373) (lf 51132458639373)) (node (lf 112434676557187077582389300) (lf 1098983324787834936) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 46731190542357) (lf 963859940656201752) (lf 9002920925262728740900) (lf 46731190542357)) (node (lf 93696104730989123407855638) (lf 819738700702728216) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 14430036119) (lf 1135017065582264392) (lf 14430036119) (lf 14430036119)) (node (lf 9298289549712696230074) (lf 6936642379230459625480) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 14698127515) (lf 900827140072210486) (lf 7305757431078695960632) (lf 14698127515)) (node (lf 4362575931) (lf 8855301932278463594524) (lf 4362575931) (lf 4362575931)) (node (lf 1990819) (lf 747672311309844488) (lf 1990819) (lf 1990819)) (node (lf 3375385) (lf 6789068428839538032652) (lf 3375385) (lf 3375385)))) (node (node (node (lf 13355786375) (lf 3375437) (lf 6567779561946705330196) (lf 13355786375)) (node (lf 15637733541) (lf 1117024662070427760) (lf 15637733541) (lf 15637733541)) (node (lf 7896134315035445444742) (lf 100061195714612) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 7584211023) (lf 105014367060004) (lf 7584211023) (lf 7584211023))) (node (node (lf 3154239495) (lf 3375485) (lf 7231871364596804927524) (lf 3154239495)) (node (lf 131954281660560) (lf 79170474967056) (lf 131954281660560) (lf 131954281660560)) (node (lf 16040714383) (lf 7600923351756606799930) (lf 16040714383) (lf 16040714383)) (node (lf 8121147479) (lf 945863686705791044) (lf 8121147479) (lf 8121147479))) (node (node (lf 83572884127876) (lf 963877533110681628) (lf 8560136018197622521894) (lf 83572884127876)) (node (lf 35737953558581) (lf 8855337958876459368472) (lf 35737953558581) (lf 35737953558581)) (node (lf 104576584825608357357895706) (lf 9298276015816687157320) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 1056887) (lf 738665111853760520) (lf 1056887) (lf 1056887))) (node (node (lf 85837127663781805736280076) (lf 1080971125435793466) (lf 7748542339243313807416) (lf 85837127663781805736280076)) (node (lf 8389107765) (lf 1134992876326453276) (lf 8389107765) (lf 8389107765)) (node (lf 16443547845) (lf 1044909887320743944) (lf 16443547845) (lf 16443547845)) (node (lf 3490079) (lf 7453223273088327909388) (lf 3490079) (lf 3490079))))) (node (node (node (node (lf 1204357) (lf 3162419) (lf 9002776796880513089548) (lf 1204357)) (node (lf 86441664369572614215221262) (lf 1080973869248479299) (lf 945859282015502396) (lf 86441664369572614215221262)) (node (lf 1564855) (lf 7084369475098456277038) (lf 1564855) (lf 1564855)) (node (lf 66528037642343) (lf 945860934504169484) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 84122371432581) (lf 3391835) (lf 6789203541226405904404) (lf 84122371432581)) (node (lf 32438747488267) (lf 702640711807500304) (lf 32438747488267) (lf 32438747488267)) (node (lf 15638012101) (lf 927851479636181044) (lf 15638012101) (lf 15638012101)) (node (lf 16175194345) (lf 860285396771553322) (lf 16175194345) (lf 16175194345))) (node (node (lf 79724190736521) (lf 107212047810576) (lf 9002812838871671652388) (lf 79724190736521)) (node (lf 8929061901273685835922) (lf 7084252369413516525592) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 102158438002440724053245970) (lf 9150485886046581620800) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 13872528070710259417144) (lf 1098989367538212938) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 31337759301653) (lf 981880387217866798) (lf 8560172049193664806954) (lf 31337759301653)) (node (lf 12953526425) (lf 8855220867485170778140) (lf 12953526425) (lf 12953526425)) (node (lf 12839492372788973043788) (lf 981897974504915022) (lf 12839492372788973043788) (lf 12839492372788973043788)) (node (lf 8658034801) (lf 7231952413996934955016) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 2483101701) (lf 3506491) (lf 7231970430594467725324) (lf 2483101701)) (node (lf 319523) (lf 131952334995532) (lf 9002956971651933814852) (lf 319523)) (node (lf 1663171) (lf 9298023799943902789678) (lf 1663171) (lf 1663171)) (node (lf 16712081641) (lf 860290892853379092) (lf 16712081641) (lf 16712081641))) (node (node (lf 11476787339) (lf 3342691) (lf 7231970434992514236436) (lf 11476787339)) (node (lf 303117) (lf 900799095143563280) (lf 303117) (lf 303117)) (node (lf 1053962173398212802) (lf 119852807913524) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 16846315699) (lf 97862910967858) (lf 16846315699) (lf 16846315699))) (node (node (lf 10403094675) (lf 1116999919636250640) (lf 7748515306650433257508) (lf 10403094675)) (node (lf 64325255864341) (lf 819738698689445912) (lf 64325255864341) (lf 64325255864341)) (node (lf 64327672045589) (lf 1135012667535818816) (lf 64327672045589) (lf 64327672045589)) (node (lf 8255332443) (lf 6789032397843495747592) (lf 8255332443) (lf 8255332443))) (node (node (lf 10268876937) (lf 5637570595) (lf 891810588928819250) (lf 10268876937)) (node (lf 138001394393259) (lf 8855256896282189807644) (lf 138001394393259) (lf 138001394393259)) (node (lf 1925349) (lf 105012756471820) (lf 1925349) (lf 1925349)) (node (lf 3326217) (lf 9002893888271801679880) (lf 3326217) (lf 3326217)))) (node (node (node (lf 13221666949) (lf 3162439) (lf 9002902897670079692812) (lf 13221666949)) (node (lf 10847144907794593103878) (lf 136352529055828) (lf 9003056058540317540434) (lf 10847144907794593103878)) (node (lf 47834058006599) (lf 963865983540953134) (lf 47834058006599) (lf 47834058006599)) (node (lf 925803) (lf 765702102982148132) (lf 925803) (lf 925803))) (node (node (lf 702640716170477700) (lf 3277173) (lf 9002902902068126203924) (lf 702640716170477700)) (node (lf 96218744414351) (lf 864770298930003984) (lf 96218744414351) (lf 96218744414351)) (node (lf 1695823) (lf 8855337975369133785142) (lf 1695823) (lf 1695823)) (node (lf 112434676557187076642734132) (lf 891817742196850748) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 46732801187861) (lf 1135014318682636312) (lf 1044925280483508260) (lf 46732801187861)) (node (lf 135802102669491) (lf 837753098675372056) (lf 135802102669491) (lf 135802102669491)) (node (lf 2040023) (lf 9298086864632337252424) (lf 2040023) (lf 2040023)) (node (lf 8658067573) (lf 666607517815701512) (lf 8658067573) (lf 8658067573))) (node (node (lf 14698111115) (lf 107214598209590) (lf 8560136028093227171896) (lf 14698111115)) (node (lf 33539064504349) (lf 7600959364060951412764) (lf 33539064504349) (lf 33539064504349)) (node (lf 7852597349) (lf 860288693024784392) (lf 7852597349) (lf 7852597349)) (node (lf 3490073) (lf 7453151215494289850380) (lf 3490073) (lf 3490073)))) (node (node (node (lf 13355901063) (lf 3457359) (lf 7305649324896429572116) (lf 13355901063)) (node (lf 12416508041) (lf 5756068777307456864272) (lf 12416508041) (lf 12416508041)) (node (lf 1646665) (lf 864793387331960884) (lf 1646665) (lf 1646665)) (node (lf 110620845065368920025317422) (lf 1098983323445657636) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 9731956871) (lf 3506557) (lf 6567806592340562624548) (lf 9731956871)) (node (lf 63225610018867) (lf 1116971880478769168) (lf 63225610018867) (lf 63225610018867)) (node (lf 16174932169) (lf 900822185693216826) (lf 16174932169) (lf 16174932169)) (node (lf 16712130803) (lf 1044942878508122180) (lf 16712130803) (lf 16712130803))) (node (node (lf 3691192343) (lf 1080971123422527516) (lf 9002956955159259398182) (lf 3691192343)) (node (lf 66524816023607) (lf 83568521478168) (lf 66524816023607) (lf 66524816023607)) (node (lf 138003407790235) (lf 1080977167783411788) (lf 138003407790235) (lf 138003407790235)) (node (lf 1007727) (lf 6789149491433807593480) (lf 1007727) (lf 1007727))) (node (node (lf 103914386137229) (lf 107215269232704) (lf 9002956965054864048184) (lf 103914386137229)) (node (lf 139101174472891) (lf 1116978477548601372) (lf 139101174472891) (lf 139101174472891)) (node (lf 1892455) (lf 666609717040283660) (lf 1892455) (lf 1892455)) (node (lf 3227941) (lf 9002749775282748817420) (lf 3227941) (lf 3227941))))) (node (node (node (node (lf 1204359) (lf 3391797) (lf 7748434228663000907788) (lf 1204359)) (node (lf 1237135) (lf 1135017065582231619) (lf 1098981670956793916) (lf 1237135)) (node (lf 11806492703664705601592) (lf 9150404811357684154414) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 13282160193960349040712) (lf 1044940126306500620) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 13490135177) (lf 3178845) (lf 7453286327881157722132) (lf 13490135177)) (node (lf 837765199679471754) (lf 9150287701274697891856) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 15638012041) (lf 1135017065582231604) (lf 15638012041) (lf 15638012041)) (node (lf 7852679251) (lf 882798991828877354) (lf 7852679251) (lf 7852679251))) (node (node (lf 9731940489) (lf 864780748316999696) (lf 7748461263454904713252) (lf 9731940489)) (node (lf 64325255864371) (lf 9150287705672744402968) (lf 64325255864371) (lf 64325255864371)) (node (lf 981902380672499858) (lf 963875879145537600) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 136905775554745) (lf 1098993770618060882) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 31338296188937) (lf 1135002774548742190) (lf 8560118010396182773810) (lf 31338296188937)) (node (lf 1116998273120780440) (lf 864776894657495068) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 105181121517887267174711324) (lf 8855419053356566134862) (lf 105181121517887267174711324) (lf 105181121517887267174711324)) (node (lf 3187075) (lf 828737104401334280) (lf 3187075) (lf 3187075)))) (node (node (node (lf 4630618117) (lf 3408193) (lf 8560136003903971360780) (lf 4630618117)) (node (lf 1368227) (lf 138549404860492) (lf 7748542346939895201862) (lf 1368227)) (node (lf 97926681115943860034904130) (lf 7896107279136445759534) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 1925227) (lf 891794096455729172) (lf 1925227) (lf 1925227))) (node (node (lf 13624500363) (lf 3342697) (lf 846758099980615700) (lf 13624500363)) (node (lf 25841409253391) (lf 1116971880478572560) (lf 25841409253391) (lf 25841409253391)) (node (lf 8634058124478159274122) (lf 1117012562409111604) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 68727597867123) (lf 882810542673657912) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 14161207443) (lf 783715955561054232) (lf 7453376408669798318116) (lf 14161207443)) (node (lf 64324987297813) (lf 83567984410648) (lf 64324987297813) (lf 64324987297813)) (node (lf 12617996332616565440534) (lf 9298239982621621616704) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 16980599019) (lf 7453115184498247565320) (lf 16980599019) (lf 16980599019))) (node (node (lf 1269787) (lf 119859854393396) (lf 9002920932959310135346) (lf 1269787)) (node (lf 138001260044443) (lf 837755297698627612) (lf 138001260044443) (lf 138001260044443)) (node (lf 1925351) (lf 127556167467103) (lf 1925351) (lf 1925351)) (node (lf 3457297) (lf 9002956938666584981512) (lf 3457297) (lf 3457297)))) (node (node (node (lf 1006706695) (lf 3342663) (lf 9002920912068589207564) (lf 1006706695)) (node (lf 15503581351) (lf 1080981571400237142) (lf 15503581351) (lf 15503581351)) (node (lf 98530627489893313900199942) (lf 8855401021365870575662) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1024113) (lf 882810541331480612) (lf 1024113) (lf 1024113))) (node (node (lf 85771571798148) (lf 3375481) (lf 945837291782946836) (lf 85771571798148)) (node (lf 1581231) (lf 900799095412162576) (lf 1581231) (lf 1581231)) (node (lf 12322848423038629232654) (lf 100061195894838) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 1135043461982863588) (lf 103360469106748) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 83418980840614172431630340) (lf 878301993364799516) (lf 6936741474914936373286) (lf 83418980840614172431630340)) (node (lf 135801968418967) (lf 7600923333064909127704) (lf 135801968418967) (lf 135801968418967)) (node (lf 1646745) (lf 1117002666804412488) (lf 1646745) (lf 1646745)) (node (lf 114852675792889672658288700) (lf 6272631650169745866760) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 15944730714125) (lf 1135014320695902262) (lf 7748515317645549535288) (lf 15944730714125)) (node (lf 68723570860061) (lf 9150485866255372320796) (lf 68723570860061) (lf 68723570860061)) (node (lf 827461) (lf 882810539452432392) (lf 827461) (lf 827461)) (node (lf 3440925) (lf 9002677717688710758412) (lf 3440925) (lf 3440925)))) (node (node (node (lf 13745036271623) (lf 3195219) (lf 8560027921910960783380) (lf 13745036271623)) (node (lf 1351817) (lf 7084234350616960499728) (lf 1351817) (lf 1351817)) (node (lf 57729259970569) (lf 1116994970222805044) (lf 57729259970569) (lf 57729259970569)) (node (lf 16175194287) (lf 860288695038050342) (lf 16175194287) (lf 16175194287))) (node (node (lf 11745222791) (lf 3408255) (lf 7305676355290286866468) (lf 11745222791)) (node (lf 63225878437907) (lf 1080943082922999824) (lf 63225878437907) (lf 63225878437907)) (node (lf 1646737) (lf 102260219150394) (lf 1646737) (lf 1646737)) (node (lf 16577880247) (lf 909835989198389318) (lf 16577880247) (lf 16577880247))) (node (node (lf 10268893331) (lf 107214061076526) (lf 7305712387385840779306) (lf 10268893331)) (node (lf 66524279119897) (lf 1116976278525280280) (lf 66524279119897) (lf 66524279119897)) (node (lf 137453651968154) (lf 131948912214092) (lf 137453651968154) (lf 137453651968154)) (node (lf 909407) (lf 6936741458422261956616) (lf 909407) (lf 909407))) (node (node (lf 103364630364300) (lf 1135012670153392192) (lf 7305793462074738245692) (lf 103364630364300)) (node (lf 138551351550138) (lf 9150666010240467468316) (lf 138551351550138) (lf 138551351550138)) (node (lf 6912794663) (lf 747674510333100044) (lf 6912794663) (lf 6912794663)) (node (lf 3162407) (lf 6936723446222775697420) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 1335435) (lf 3424567) (lf 6936804511016068513804) (lf 1335435)) (node (lf 2214830105) (lf 113262784528460) (lf 891820484533469252) (lf 2214830105)) (node (lf 12953559225) (lf 837765193840148526) (lf 12953559225) (lf 12953559225)) (node (lf 136905372803303) (lf 860277698713649172) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 5033271307) (lf 3293533) (lf 9002812830075578630164) (lf 5033271307)) (node (lf 8633913991695749628042) (lf 783705505100316688) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 58829174317131) (lf 119852807847988) (lf 58829174317131) (lf 58829174317131)) (node (lf 7718199347) (lf 105014769713194) (lf 7718199347) (lf 7718199347))) (node (node (lf 1204243) (lf 927831143100301328) (lf 7231970443788607258660) (lf 1204243)) (node (lf 29140480991253) (lf 6862972505321892069400) (lf 29140480991253) (lf 29140480991253)) (node (lf 51132995625029) (lf 1135012667535753280) (lf 51132995625029) (lf 51132995625029)) (node (lf 16712114361) (lf 134148203970623) (lf 16712114361) (lf 16712114361))) (node (node (lf 10330428900450345598984) (lf 102265520603188) (lf 846774592655032370) (lf 10330428900450345598984)) (node (lf 32439015923739) (lf 1080949679992504348) (lf 32439015923739) (lf 32439015923739)) (node (lf 778319) (lf 1080981565829988436) (lf 778319) (lf 778319)) (node (lf 3285391) (lf 7305757404690416893960) (lf 3285391) (lf 3285391)))) (node (node (node (lf 9463472261) (lf 3522881) (lf 7748515293456293724172) (lf 9463472261)) (node (lf 3557072901) (lf 981897981551394894) (lf 1044943972181180486) (lf 3557072901)) (node (lf 97926681115943859833552900) (lf 9298059828740921819182) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7181262891) (lf 105013293318164) (lf 7181262891) (lf 7181262891))) (node (node (lf 42333143932939) (lf 3285391) (lf 7453367392674450538516) (lf 42333143932939)) (node (lf 11142328850567594852366) (lf 9150404794865009737744) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 6241755211) (lf 9150422830154240180278) (lf 6241755211) (lf 6241755211)) (node (lf 68727597867061) (lf 945860937456959544) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 7748434236364146507923) (lf 89620398833688) (lf 9002902910864219226148) (lf 7748434236364146507923)) (node (lf 31339772796967) (lf 1134990677303001112) (lf 31339772796967) (lf 31339772796967)) (node (lf 14430134471) (lf 963880277192048712) (lf 14430134471) (lf 14430134471)) (node (lf 16846315707) (lf 9002641686692668473352) (lf 16846315707) (lf 16846315707))) (node (node (lf 6107389979) (lf 138551552344116) (lf 1044932977064902706) (lf 6107389979)) (node (lf 9224227824150619963546) (lf 7379562406379015110684) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1990891) (lf 666607518017028104) (lf 1990891) (lf 1990891)) (node (lf 3195157) (lf 6051198665889813790732) (lf 3195157) (lf 3195157)))) (node (node (node (lf 4765048839) (lf 3244363) (lf 1044912086343974924) (lf 4765048839)) (node (lf 127005875364007) (lf 1080983770423492698) (lf 127005875364007) (lf 127005875364007)) (node (lf 127008023109831) (lf 837769590141796404) (lf 127008023109831) (lf 127008023109831)) (node (lf 13429788193594113032268) (lf 909832139095752740) (lf 13429788193594113032268) (lf 13429788193594113032268))) (node (node (lf 3154255887) (lf 3506553) (lf 1098959680724238356) (lf 3154255887)) (node (lf 16174669969) (lf 8855337954478412857360) (lf 16174669969) (lf 16174669969)) (node (lf 16040714443) (lf 9150666024534118629430) (lf 16040714443) (lf 16040714443)) (node (lf 138555110105316) (lf 891820491177246788) (lf 138555110105316) (lf 138555110105316))) (node (node (lf 86321931657349) (lf 107212853313564) (lf 9002812839971183280166) (lf 86321931657349)) (node (lf 9076653869361651925142) (lf 9298023787849274884120) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1794139) (lf 8855419050058031251528) (lf 1794139) (lf 1794139)) (node (lf 139105000128700) (lf 7231862342004387381256) (lf 139105000128700) (lf 139105000128700))) (node (node (lf 51131384569869) (lf 107214866579514) (lf 7748524324844804292664) (lf 51131384569869)) (node (lf 4362575901) (lf 963856087936237596) (lf 4362575901) (lf 4362575901)) (node (lf 6778560549) (lf 945860934235734024) (lf 6778560549) (lf 6778560549)) (node (lf 3359007) (lf 6789140486433576091660) (lf 3359007) (lf 3359007)))) (node (node (node (lf 40133315338245) (lf 3342675) (lf 7231871355800711905300) (lf 40133315338245)) (node (lf 15637717129) (lf 684626313834856464) (lf 15637717129) (lf 15637717129)) (node (lf 1646791) (lf 927847081589604404) (lf 1646791) (lf 1646791)) (node (lf 16040911023) (lf 891817740720455718) (lf 16040911023) (lf 16040911023))) (node (node (lf 1187857) (lf 3539327) (lf 9002776810074652622884) (lf 1187857)) (node (lf 92487031319405306755432466) (lf 8855401004873196158992) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 50033618231379) (lf 1080966172667183162) (lf 50033618231379) (lf 50033618231379)) (node (lf 9150697582724241866934) (lf 108858027245638) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 12282159251) (lf 878304193596047406) (lf 7231952432688632627242) (lf 12282159251)) (node (lf 11511308765289750364184) (lf 9150666008041444212760) (lf 11511308765289750364184) (lf 11511308765289750364184)) (node (lf 51133398294557) (lf 1080981565829988428) (lf 51133398294557) (lf 51133398294557)) (node (lf 2056383) (lf 6789203534629336137736) (lf 2056383) (lf 2056383))) (node (node (lf 270351) (lf 109964249628744) (lf 8560172059089269456956) (lf 270351)) (node (lf 138551351550108) (lf 837765192095268910) (lf 138551351550108) (lf 138551351550108)) (node (lf 15638257831) (lf 860288693293219852) (lf 15638257831) (lf 15638257831)) (node (lf 3326247) (lf 6567806579146423091212) (lf 3326247) (lf 3326247)))))))
set_option maxRecDepth 524288 in
private def p39958 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xd6a1afc40f06bd0c3e11d830e861308ec184430d84760c3214fc239053d11b6216846c88d310b42344465885a1192233c42d08cd12ce21784b2896b10bc25a451b8862146a934c42f24d14d0611c9340a5e708ec97952c5881e4b129cdc04b25114e660279286a72f178436b47cb91b61f2a9cacff5055245523f0c7e1041d4e4e0f5821ca72300ec21e538f8b721b5a445c8a51115207e46d881ea71b01a410e538b838a07c29c4c6cb087a212c468516d824a45ba83fd07f22d94e1e16280af05354e163e188d0a707181c2ff8722a70308ec39d8735061d45ae07b80f3004d10f6211843ca1031ce43af45198862146283fd07f210214c48b5507f8a52149483f537f84460f240dc81e4a6fb14a4915537b8a6214a491647dd90821f729bcc1e50562078a9bbc1bf0e6613fc2b253758e760eea9b9c0c12606078a9a9d353225e41b429191308893011422453718ce619c42e4536f881e05ec1ad48d991b623629b6c0e1188134ce6958d3109fe34ca9b5d36b26da07740ef8f26a6db3d3c0ec8f3aa6d73d1c79881db1f49415e25d84c920ad4da686f92330a4e49329b3c77b0eb545be211803b02ae4ca421e45198d6214628b6d08322de149c8b64519827a14629b2c04725590ef620683bca6c708440da5361836a4d7e10881f4a6bb04cc28d535b8c0e180c3c342fd84660bf29acc431026614629abc527241d4d5639d83bca6a74d4c839851f20e94d4e296852722914d462188518a69f17cc02d8619269b021c9a5c8b50f5b228c3d65297885a12142fe846890074a5c401534981be0b029a3c5ab04a21e9c45743bf881a0efa9a2c40d0e760efa9a1c1c503ed4d0632480b705394cfe3c486bf0ead091611a85e904894cf62e88618a67719fc33d85c88873108c21c505395ae03045e64c6b98d6414c25d9040a67311dc2e8843ca0a712fc635d053098a40f259ecb41167a4ce4630837918d54ce61b6837119112cf65a08b3d165e0dbc5995337809a058299ac40d0d461a9c1e05333806e4cc2995c23526554cc62eb843e9097228c425532f8bd21b5a3e1c8a30f854cb63478786a65701241225329909a1f1641987c4a64f3ed47dd85251f594c962db85b90e8d4c8e2d785b10e8d4c860a781e484bf1dfc3be877b04be0d8c10b82d48843102c210531f8b3a21a443788f5118e1ec4444810903fa14ea98ec6690812037c15f531b8f1a106298cd3090f0d203e471880ea62f17642ea9134a62b04f428e4347880e0d1a989c7ab10894c46018843a860b009c93b830506bd4c3e05684b0a61b071c0e184b0a61723d440147d591d61f52984c7370e6a172206bc6410d05034e069800d01ad4c1e05684b2a60b191425984af003e1cf42e45303840a0422980c7390ec14bfe0dd8566a5fb02b425a52fb8e6606fc1d152f9881a1d0c97bc6710f0d4bd620687450f0d111e0278446a5e71ac409e830aa5e31a842e486f10db54bbe1918531024a0562976c5d304854bae2fb805f08b54ba604292e78fda1eae47287aaa5cb00fc971c119019d4b8609892df808e07bc0b452dd8236034296dc73b0f0d4b6644188f50f8d4b5e3cb8842a5ab16cc2d6848308d14b4e3a8852f0d994b2e01f92caa5a307a410e52cf875a0872966c8471173235445c52cb822e0342964c5b50b5e0a6a963c7530d991e7e3cf88cf0d994b1637e818706bd4afe05492be90b7216c4718842a587046c27d52c18042003422452bf802a0034053811901324af60d1821ca577176c01d8531087d4ae6294812702b14ade2148697024e14423e0c7f1117e1f02389c7130f0d4ad60258446a56705c4373819f25631c3c957c7cf114a237a0b5c7390ae905960b5800f02c94ab605580cca557124c31a92a98e321e1a953c42f0c9202dc25952a581560b0c14d52a3825e04b410e52938c321fde94987f6a5431a04275529f854e43ea936c23b24d94a7688f82a721e91ffe8e282a722fd1e9e3d387fea5371ff442ac8a310a911162158444a5331de434588f3252f23d4460484f91c6216a3cbc797109d4a56427929391c622c2222c48908894a460be821c90f71e7c43d48b38be611623cdc79b116520463cf881090a31e6c428528f88561112946c5eb24fd4a2e2158448889710ac22547f991ca1fe2944c5e30856122c22352878856179c2254863826205a23d1c7a310c54a16215847f089149e693c8fe30bc63fb2941c8e30fed4a063fb88e3104549fe11a8244a4fb17d430c527b826605a293cc5e50bd6410a3dbc8c70f6d06060c08185004d49de0c1817f004d49d60bc8177004d49ce39c8cc9838e15d25aec0df0215106e201841a969704c418546df8182041236cc6df0b621b625a0cb4b16ba0ddc1b58b4096bb2d2c664836916b92d2e1ba836706e62d2a938c237059e0a5a937c3cd19d149b609886a7061549ae10881f6a4d3070c0e384b4a4cf130c26491d4a4cb13248fc5263842607da92ec52b0a3e47ba81ac4c9098a40d292dc2370b720c0c1305259a4b6497492c5261a0263f841909038a4bb497489483132345496e92d832906220c94887525f89fe28a292ec317065a440a92cd25924b7496c18e83332201496e88e83192331496688891950642474292bc06900da087292ac04702d1494e9299255005600bc7df5255a4a63d0401a8f26a4a700b401980391e51) (ReplayFast.packedGroup 6 0x51c0f153e1870a108265ec41b03ce32e63ed883c995703840844ca38bd21b6a644d3f308792ade55b84f9197131de0e081c3004d2e860b7819e956f2adc5d08cb909e2328c6558c77045250a263bc0e127c2031408487b110d20b8c6449423197a1d84a05873b0ed231dc1e39404a873071c0fb5437838e49cc84081f5286b1a949ac543386a60c2aa18c7b70fc921ae447886aa85f0e3c210542da7ea042aa15c1c5268950a61718c88a84f179c36d54258ef61d82a11c78d07c25012a10c86909b1507e24e941d8cda1362a0dc6ab0f0d506633682bea82f013493f4cb78c32302e3cd87ec97432adc5d08ca3197213c46558c0b0442030c07081090f6e20ec3d8886927c219b426c849d196e0b8c64493c1260232f2a0ac73b0ec1504e0dc83c903cd4f061f193c0a8234d3c084540f81be0422a06c78105a9501e0dc872d07494ffe2f3928aa7c332e41728ab727fe32241148cb927c213c46518cab01c2501c3b4878d197a031408487b110d2502e26c849b093a32dca04c739277d501e1e193ff191232e465184f119560384a02c229018a4f4aa01c15f02ba009a605c2db1815500614583a4a7ff0b8c65c53fd910e14ea65ccca30cb232e29fbc08102154f869fe8cb905ca2adc16d8c0b01be2e841718c8904464f841fa80c107864f5c08487690f6221a465193f709e232aa9fbc73b27ed4ff632c8ca2a7f703049f853f980964a3a9fbc4d9093612749e88cb6a7eb1f2c3da53f38fea21329f8c0df0516042498e93efa6161ec29f6c21703694fae39993e9893a159a9f3c4190f9e067a9f2d27706c14f8e07584daa7c332f41ff82e30cae32e297bd2f702114f7e3a28578a7bb051c0cd53ad8cce4eb29edc0e109b611d434553d98b620c2a9ebc0df27a54f5602380cea7a7106c9d78108a7a307442bb47e18faa1f829e7c7dd11e14f360df873307494f2e0f387d902114f260bd8360a78f4c0c0f353c5a75e106a9e1c171033d4f063c6841aa77f071c2bb53bd8c1211aa9ddd30b057d4ee60e887450aed4ede0a381e4a76b1f4444a53b384464ec63c9841aa75f1ee441e53ad81c213629d5c8c50d154ea639c8576a74f199c22784daa74b1e5442153a38faa1f229d0c14103e51f3e3e7883ca71306ec395937789fe15929b9d2f702154d3e43487b0a69319b41605339821a1f663db87d8a66721ec4245331801e4d4298dc84b0fcd4c46030806304394c163d087e6a5ff083c45752f78f76232a977c5db27114bb6070810aa5a704f4358830ca54b002c00b816891ff08849b94305881e0c1247ec475269d23ee2ea92d28dbf088436f48f98b364dda47bc4c9266523d6018933891d71cdc97b48e988124d22472c4032635238e211933091b7108c98848d58b364bfa459c4251165231e11692ec914b10bc98248a380764bba449c23925490be611982f8883b100c20e42bf88120afa255c427095521061148b5c88ab109422a445b884a116a1a4c407069109461178250849f08bc127424d845e0932160c40905810aee20482ba894f109c25342bd88120af2121c22d04850bfe11982fe85f708cc17d44198806106220bc403082d105620184148877108c21d4437884610da21fc423087d143e214850e88af109422b4459884a116222ec42508b9142e214850a8a2710a4289450d885214322b3c59b0acd13662cf84d88fc721043f1483f908220fa418c84110612036420880c8fa321043e847bb90821eea107c8a5041d1f6e45287da90e322944384833914a224a3dcc8a50f711f3e45287ce801320cc00447f590661fd23d7c8330f5d205641988148f43228c3d0489f9146227a43ec8a310f9231646388c490df231c4374809918e2022440c8db1101206646d8818910f236c443485991b62162467c8eb11d1223e475888e905323ac414481791d6205a400c8eb100122ae47a88aa8f4b23d43d2488d91ea2232441c8f5110521a647a8868904f23d4413481b91ea206a45fc8bf119d227645f889c9137235444d485f91aa217a337c8e50cdd20964728824914f238c453479591c61e5243ac8e310e91de647d877891e723fc3bc48bd91ee1de2457c8fd0ef122b647c8778915723cc3bc466f917a19ba2d5c8ab0b5522a645485aa914f229c2d547e9915e16aa3f3c8ad0b55083e3f3820e8fcb1f9410747e38fd2083a3efc7e3041d1e963ef820e80131e9400447a18f4200223cec79d00111e663cc80088f2b1e5400443a3880a0e8a1d2c405074915962cd85648a73167429c453d8b3a14f229bc59d0a6d14ee2ce853a89af167c26b44d58b3e135226dc59f09b5129621384a48953109c25444a3884e128a288c4290a214e1e11c9386a6eb10349ba4449885611229aac40d26a94d76218935ca61b10bc986530f885e4c3a98ac6b126294bf621792fca577108c95d52d580ce4b5297dc40525f54c1e2179306a5d7109497544478856111a95ac42b25694e7e025844aa73b013c22242d588220b5214bc239052d0a6e11c829a853308e414c44438856110a25bc42f096d12c621784b0895f10bc2574b4b84762d2a1aec40f06b90d86207836086c7103c1b14515886214521e0c40d07810eee20683ba877310341dc4261846e098214ec239053949c60579270860f08ec183430b84760c2a28ec4310a39145e218851688d710b4235435b881e)) (q (ReplayFast.packedGroup 6 0x1034207840b087a10ec63d8c6318e20bcc73f8e8d0a563a1273fc365081e102c35a871f156e0e5c3c886e9031606cc0d8870b1b8a388c46f808902a214b43ed82290186504a6face7b081e102c2378e7f072e062c04b8dc5010e016c6fa4e7f9d121c04a648df588fe39fa600c0e31bea30042378e890ba6038c207840b005e231c3f987ed0f5a1e6ca7b8701072e062ca7c54f788de18642f994f6a9f3021c02d94f788f639faa7ac1f307e953ce5cb8b9507962e8aa78c40d08160fdaa77c0ab052d53b63098ab6a9c7055c3e088c6a9c31c041cb4c0181c630046fac2811b893006071840b081e30041cb8e890ba6539473a802f118e1fc445f84430e02179c74686990d8e1d447424c019d12038c0c583950366371401788c70fe61f0c6008e8d0bce1b6c94586a5009e012c7408e231bea049c0a881db1d0930060c581b11c46538c0ab852f1d0918ce23a85f30893016c22d40e3847a39dc0718c011cf618cc55b94e11d120a1c38280971d1a179c22454e1891e5382a75c03902ae53a63e082428c6753a431994e18bc60864a7054e98f061c8c1cf8286a99311c42f9933c98033004711803d0bbe090c3f987c301c6062ca7181570a5a3a12a44c41108160b9a600c03d0bbe090c3f5880f01c639dca728e75047a102ca448c011d1a1c742f08ab70db61a543528e8102560bf41b78c810a3e3a12600c23d01c6539473a85df007a090c3f587f3109606bc6e29489101e062c73b8c0108de11cc73f86930ab217f455b86350b621a642058db31d0204ac29282fd06de32026d9c53f26b1300601e85df087a5324292805500b63a0473f89a58a7e12140c7c5fd08d5038e73b840f08162cf4071871d031d1cc602083438266059a0c7c40f081639dc59e80e3134a1c04a728e75047a3a2414385d3118e1fac3f987ed101e1f0c3cd8343031e388a1cfc5e703271244224418fa9c601d4207840b167a1c046d9840d0802104408e818f16662cbc5988b1b14e605441a080df0452042c0dc9430831f1034200840f0822063c0c9839f06da317c5fe82fd1552169c398869b01be042c30a87b10cd21e4c455439f881a1004208840b180231bc55680df02161ec498587a5073e0aeaa6ccc63166a0db463d43438082059c00b83431cf65364a6fc11d013153662378487267a17cc73f434380820d0a4d2c029005e00f46e28e7b0687179c248928a81c7103c2058e77167a1e0c39180e3005200f49448e7a81c739dc746840f08162cf43c1872329b253a471186330c5e539473a86990bba1c0412187eb0fe222fc36586c701c6537c0208e7b02ce14940998e8081c71d2473b94e51cea08b46d9840d081e102c6e280e318be31841e583f71cf1038e20684010822102c1a1836d180226946378c7b190e0bcc396807b0cd21e2c3bc87951012038c16054d9881e102c59e862f29ca39d434c85dd0e0236cc206840108222ccc5978b3116362cec1a186690f260a146e2802f04861fc445f86c70e5a0f2ca6c8779106a202420d81ff058153a6207840b167a18b431994e51cea1a642ee87010072090c3f888bf0d9614c42218e7aa9cb1034207840b06120c1c97994690d4e047c7408e231d1a14a419b80390bba090c3f987f10f8622fc0ab94e503161c041cb8b3d1ced539e45f87f0a9cb103420783090d2a1a9c3658e8ca9c71034207811f024a0c1c73a54e1a516537c02781b4a9bf178c22454dd8d4a4d72a6dc3dd11c95366202872d1155535ea6b8c7b079631c2a6bc3d107ba338aa6ac79327a708a49e954d389fe12742bd9244a8371abca0d54d1818608840f354cf8bce4ad2a66c6e70e0d532e3ca87bd02ad5076075941ca99300bc2ee832d25cf021c9738242a98f07443a28574811f03b407780268117070c0e0808f0116009aa62d3af0839530e0dc872d0745530637d8362a97f1bb40ba8348a80f0fac1459406a97b05c43738538a977207c41554b98bbe10f2a5bc37102de1ba41a454b5830e152aa59c6e70e1552c663584c30992489209bc13b026e0872a57c48d287d52b60208162a95705bc0b88cd8a953089c1ee878d06e61062a53c2030331529620681c50439528e0e283bea943155c945543381022e8292dd25b2865527e12982d4a8c705d4a31549d878e526e14593cca93318d41435497a8d24962a4ac04f02cd524e1d29491883620a441b5447a88e10eaa15c3f12855523e3b4841aa91b07149aa548b8d4e1b6aa44c1b1035e0a1aa43d30b106a1072a42c1bb0afe4c82a41c73328c94f1e11087b90fb64f1aa40d431021151fe01f80cca8fb08840a28081285a068299cd33903c151cea3981cb060d51ee02c8250a8f302040cf5473a5e651cc18454778c8e0a72a3ac145043e0792a39c6af0ae951c60208098a8df05fc1ad546d85d64beaa35c2eb074551a60988306a8cf10c42178572a8cb0a2c98e94530749518e3768346a8c3073c2bb545f802e0582a2ec6c5029e437a9d1d3a303c14ff69fe886ca8b71f8c439545983960872a2bd34f021551569e781e6a8a720a44025451848e23a2a27c7cb0fbd51360d88164a89701642fa9304a8931e6c45454478c3251163cd8844a8871dfc3b0544180824c44013543f808a4a3aa1ec7cb10721072a1dc1af02c950a62d785bf0db54f4614d82970c924f42a08d41109b1502e2f086da83c7) (q (ReplayFast.packedGroup 6 0x557446387eb0fe61fc43e1884b117e3a8c29892bb11ea10f423784711c1612846ef8efb007e04640338099031606cc0ab8ebf023e1c1418786950d95128643a81270d2e4ae40ab88a70a1e144436586cd043e05c4250872b0b06235438293b5033d382e43a80e3045e383c6dc8e07024e1a5c03388a70a1e144429a84a108ce13747054ea3807a231c3f9884b0f86108c742840d081e3a8c7078e1b024e149c35388f5087a055c1878db908de062c971c00f002e537a751c03d118e1fcc42587c32ab237d42118e85081a103c74d8ea3024e149c353815911ea0c3c0ea8dc9001e00749715559807a231c742840d081e556473d8f16aab31fcc3e180e30bea103420781270a4e05640ea9559061e5586007801d2abf046c06755598d2a5562aaec40d081e104419b8307061200742df86a7053e0a9475155598846038c1179558aab70ba4206840f2ab651a434e83371c61556e7428ee70852038c2fa822f081a103c208830728d20c2400e8e310d2a16fc01c829f118e3a54aacd5150fd5555e34284110816045c173555582365222aa9c7f5118d554623a94e0aa9f02149a58616aa9b5534018802b1c0555366eb80371b71552e6fc95251c1555262f98616aa8f0194a8455458d4a4d42aa1c32d066e38aa34dc24327e610ea071c0e304da1a6aaa0ccc106e2343aa9fc71d0c6954f6093840d081e3a1418786a71e2d54ee09281271ca23a147315539a62610f204ec09d013e3a54a928ee2aa6f0cb41215535806210f498980848d37038c131869aaa6721543f355318062213442287af0f36021c1b8933caa5f1034207841129ff0a64a7f8296aa3b1eb4a70469baa3a1a6ca96d52d0ba6174472b552d9dde177c735469baa3a1a6c071552b903e1f7aa94c477267921be4378888aa4710342078131061d548608c9509808206bca83c4950131540e0b894b3255f4abc0cd516d8a6245b26eec03d1bba090aa70c05b010d3c2e3828ab685e7062c1794f01807206549734ef78b7e1b5a767c18b29c13a66005801702cd302e60586149bbb1fb43cd94c899133224121469b8d36377272fc05b032a021a6eec40d082237747288e5f0b6e0a94a834e5f881a103c2088261002a0a94a844ddd881a103c2088309060e16e400b82608d3b10342078ef31cf63aa234dc69b1dde39ac1358de52a063c04239803d0d3a3c2c25d88db109a1fd4134824306263b0a34ed525054a3a8234dc69b0d3a397c74c826b1bb93a66a92826b054a372272fc49b0efe10343c2840f0822397c2db864b04c2005414b4e5f881a1044152829904d6372234ec69b04d6370234dd503081a102c34d8edf1cb600f423b869d1dee12ec21d884d0fea231c18f8319055e38d47678b311c0d1a76a819525054a3a6234dc4012a46395c6d8869d0d36397a34ec0310be611d402d8425046612ec31d843b108621344228797114e1ebca90469b806236c42f9847500b6109411984012a4a393431e952b116a1f9c30b86190d3e1a7434d878f0d0e22bc44595290876210c42687970f5e116ca5e8086aa5711d442588db2a5313147335411806211d43f9884b11b6132425d9410aa4717cc23a805b084a08cc3bf8215005e548ca9482a50fd63a543cb952508b63b8c29a863b114e1a5434f8ee70aee1452a94c40d0816231c18f83191c623b2c1fa82af03de380aa91d52908ea548c46d5529805e17cc23a805b0822102c42688450f5e1e6c042861701fe1a1417355278cb2185aa91c02f081a102ca9184c909765044463831f06320a947138e93166237e2a08c5f308ea016c3f587f30fda1e5c3d6879b1166021c0428617044a03843439410aa4b10342088649016e0a7aa91c4c90976548c05580b71c15548e2068411052d54863cd88b308b61a7c34e869b010e185c30c8667297a1e3c44588aeaa3b1224a8e551f805e0c84463551d81c653c4208840f0b5a0984a8dc00b251d539ea7388faaa33512430c55179816185aa8ac63d114d544e3e18158aa232ddca85d50b19b5543e3ca87eb048554362db84b2aa170db41b88d1c996f174c65b88c6aa130a5c747550785323a3aa71c125063e538aa82c87d0fe5540e20784110c1201c4130550180720cac0ca94e2a9ff16dc00a8260a9fb0264a7dc015019d53e608d82e6a9ef1fd412154f589ba4a9a22ac5f308a953c62448442a9cb14fca09c06708d54e7e052863f09514a262f3939e9d1b123c744c5e308853a16206840f1cf304f4358830e9cef013c9444e759a6a0dc46634e498822102c711c69305cd37d6206841129dd37160ab93850d952cc60f783f481c737d47118e851cf239d40718e4904321034205827704ea37140da8e77032a2ccc1e38b309d0b37d40718e49081a085420594f129ea1dfc740d32b0bd21d6a73ac40d081e0cd418d8e8d1cea39ee35383089ce7103410a840b29e937d66fa840f081a51a473a80e31c9201343bf8411081649fc2d782991ce639ec73fc75b07ed39ee746877f081a39e43ae831d0ea60e6c63c4df581c63924600c04d0489038ea728e7501c60c7c71183131cee0c847468731881e102c0d882f38e3e0e5a071c0e30506038ca728e75081e102c74485d3180239ec01e88c70fe61fc43f687c30f5a212c45f879b1bea0bcc23b8dc503660e5c380871f1d1a1a6436585310a4a388c3988e8085e7) (ReplayFast.packedGroup 6 0x203c17e85a70d2a1a7c1288ee700b2017c6eb8edf007e045c29f8e3b26a137b62ee869904860bf440787ea85eb054c17a80a31d52038c19f8eb7024a054c18f8ded1de614bc7754ded80721034207840b0e3e0fd41cb81d503160a0c0a8952d29d10bd60518ea9063e380c17a80a31d520c7c2088c0685eb37d474a840d051631d204dc1530146389c6f68e2f014637f47688df9024a0c7c2ef803d08461034207841118ce31d460382f504861fac3fa809a9da3049418f8e2f0493038c206840f0822319c63a8249180d38be2968e129c4f38bc1528e269d7f1784352871d0db532f61118cbc9d1f046c0694e279bea389c2968e9e9c5f37d42ef803d08460a947478e27063e049471794e30486062c3f987c31096056421e88f503aa11bc2508dc89c5f37d47478ea11c5e3a446fa82831d4138be092831f0bbe00f412187f30f860a140ab81951b91092614785df007a108c11782492a1d36dea748158852304ac34f85108497054c0518db71d4e3b2c7178423007a177c18f82430fd61fcc425829111c612ec768952504963a4a148ce2f0a5a3b52125c0e3045e1034207841118ce31d460382f50521026e071822f081a104412582490fd21e5431b809b053d36de15681529b630cfc77b4c5f8e3e1b6a5ffc71f0db10ade41f88e082a7028c7288e571be236dc7298153056e387c7898e550636049472b842301c610342078411081637d4726839b17fe317c1258283050254b47358dc108ee23d48b7884503161e6c1cb8aab8e02186215bc0a31cae36dc0a98e551ca6394415b831d1d7d0ade0518e571b6e394c72882b70d323afa15bc1531caa028c7288e571be236dc7298df51c9a0e6c141952d0846038c208840d17fe103c62f834504960adc2058c6f1be236c4117840102362aac31e8229290204a417f88150fd14ace3c8870b11c220fc20e4e2b8f2210720a9c0a31ca2395c6db8e531be2103420583f707ea07bc0a98e1e85e7158465741538efe1d6c01d81251c561034207840b07ea4acc0ea884d0f8a0bcc0a952b39cce3c5e26288e29c5738ac29385251c3e3afe3988e6e9b6f37c475f8db69e2714b47334ebf9ca23afc72a831101c60cfc206840f08163bde62f83c718c13afe75f8e2b9cc6399c2968e1f008e38aa75fc51f1ccd3a162d78ef69c5707bc93d4db79ca237c46db8e1f1c561034205831116623952715c0e3067e103c6334db79ca2038c19f840f062a319a34ec7a71099128608c93b48147028c2508db70d3a37c26f4c4dd09f51a76742840d081e102c18394690612003c08f801d0d4e1a741fb8ddf8efe1d6a34ece6f1cc6395c70f852700761a5472a83350d3a1d2436688d101aa1f0c0ea92b89b6f10342078307061236d600785b124fd36be46686c68d3b14c401d840d08160cd43a98efb18f2322c46883c92a25128605184a10b9e176c77782791cad1286051840d081e555c2e88e7b1cde09e479140a385d2028c2ef85dd0d39028e2508ea31b6a37a46db92b31b6a3a8c2508de91b6e37b47428e0f0a4e049c6d7803d066e1a5c12180a30fe61fc43e188bf2ab536de7428e2b1bbe3c4c75f83370a4e049c6db803d0486028c3f987c31096055c0ac843d031606540ea846f276a379275fce491e4538ee00e80d09bbf3a146ef85270a62392478b4ddf807a3a141418e3b066e090c3f987c3109610f423780d303aa4ae40ad8ebf031606546ef803f013254f600a80d09c7700f4a9e8e3b04861fcc3e1815929fb075406953b5807e53f2963c00f1d8f00740674e3b881a103c19583090d4e3b1a715ce431c760a0c7154e3f803a003c0684e3b9d0a10342078e7b06ca38ec01e8e472a86149412187f3109610fc2628e3e9bd33a8c6f4811b1bd937a607192c701fe36d401e84a11d0a0cac12187f30fe21f0c3d688bf01064ed4aae8de90a4e045c6ef4de981c600f407f832b04861fcc3d680830f8637a2a9ec11f2a7937a6195803d022e3a14206840f1bbe37a409386a702b20c3c0ea9560aabb3a1429881171bbe049c34b955b82ae1b2c207840b2ab30dc41bc8cc4a76b038c01e80ff0656090c3f987ad0106385c1428db8a58f36d401e8ea309423a1408d8daf1c1e37b405192b39c92386a051c33701453926206840f1cf536d675184a11d0a0ba47778db51dce38c401c92c71c92555c9da80a384861a5c29481270852038c11784010fd61fcc3f888750f8622fc28785112572055c36586cd0dce05c439585850376087c3c4870f2566237c02c8833041e1e540518566a76b03fc01c8e03276a038aaabc2e90d394ed612187f30f5a020c08b8dd6810701640ca8082a58f0cdc34e4efb8a521a5c9634ea3881a103ca34429184960a444534e35a9ee234a705c0e3048e0a1a6dec6930c691286206840f28d2128246ac5250d951286aad8e85081a103c2508e3b1bda23542928e0a91ab00f421180e30bea103c20588d51b7a016423b88f51086213442292830f5e1fd43cd8251010e231c99e836b03161c041cb8e2a91ab103420788d51c1739ec72348d59d0a38ec01e80e30bea103420786971c16550c183801711aa10f4422879b2aae185a46ac03f08de046446a4e0b807e00f446387f30fe2212c45f843d0d9611bc23887051c6a38ac08c806711ab06cc04c44a1aab600f421180e30bea3a14117840d081e)))) (q (q (ReplayFast.packedGroup 6 0x516ea2d84d885231584148556782620c32021c5e9008649faab2c8d91159558e02f85f708b11e7e3cf8848aabb12f421f555b883e0ffaaabc5b9061552d6a5a884caaa704c4074c6a70619039607280e90f29547e2f4932aa77b0e9c1fb53ab874e0fd29c2cc010eb54d1e0988166a62b4e1436653058d4e1b7289dc0eb283144de884841ca2171e4c20b5109a75620ea876c131266d41c60998516a08f10c498a4f67866e090a7b1c06708cd3d6637381710f220de420e88390f96221c46c819f0a7611d43874f3780e24ef2789c38906c13beea2286169dd704dc9a84a2180be093a501c82907452336466832106463d02466cf43066e3d6243ec5fd08d1204e18687c58b7e0a723dfc87d10251ef620f83f68f4f1ce42b847038ac235d2220c64909690116025804500a2013c21985e70882178c03d80bf817e1c0c294852320c11c0e05f85230a520abc8a844518356087205fc451017d1936157907888a7071c2bc4451855e41e42909074831b0b0c14d40bf9fae14847e9407b8b5e172c2d6800f001a002c214845100f602fc0c68fbf1fae08b434b84530fd61e5c43a864d1f9e18ec45385f31f9a11ac29a850b0ac23f4a326c4b50966157c267850b069214d42358fcc8b5717d402c824e88a716c4156951f1f923f141528fc303af0e9c186418d8b5a0abc83c8697031a41bc234846b1da2133c29a907102ae218443d850b0ac241d20c6c4751a7a132c83a4157813e18ec77540bf9e820abc793407b8b6216bc2e585ad0052003c006800b024e43b434b807b017e3ca43268f5d02ae21d4466818d06463d6418683a705523d5a0c6c69711f63d9a0abc4290a1e144429a855f08d612d47b08f630be6027c31d84c31a7a28842299304817f1a5c09382af017e14442af84b51e6e158479d40bf866e554c43f407b8d2e049c2d885af0b9616b4823807b1e261a5c09385af0b9616b4214818d04660c8c0ab87c310fa4ae40ed87c508ea016c69e80bf0f4106362d785ad031a21dc43c885110be075c2619109096613742679107069317cc23a805b08b1075e2d68d3d08ea441c2348ed1099e442404f863b094d063628785110a6a157c23584b5220e555c884415791a21a5c365870102ae1ef443a87be82af234434b86cb0e061c1438086cd0e9623ec326812708524ae40ab81d7031606342d5887b2216204c11982fd06920bfa2d5c50f0a6a15721a4c3990ffa0d242fa8059049e16ac15a863d053e43ea1a4c349103a20a415483a48c9b0cd477d81d911a21f0c95c407b8b5a172c9a38697024e16c4214807b066a0cbc185830d0f4e21fc45b850f0a6a11ac89b85f308ea185c5018d3d0c9a1fa289bd121074e26be15490f68f4f0cf43d394e3135e0d2c88882a9074e43c24d7c2a921ca0e9c87147c58a1e14d4235913a80f7049c21487c511a2234c3e1807a8f8b16b42e593470d2e049c2d784290d961c043df887f0f8a01ee95c8157226e01ec64d89af017e002289bc0c71a791efe34b81270a1e144429a855f08d612d42ae818b02ae1efc3d588fb226e11d489d51379a7a53842619136aaaf130ca87c4751a794d1e34b81271e270cdc78950478d2e049c2149047268e543c789c2430fd61fcc3f888750f8622fc789550f88521a5c9a3950f0d2e049c43f850f0a6a11ac7f284751921543e2148697268e049c3e287a702ae06547ef950f0615550e39d875caa1f0cf41a58fd929c717d4a3d5347866e0cd4197830b061a3f847ef833d06960e9c7ec8fdb045e17d402c863d268d411e8238323066e3f72823c697024e324423a94e30a1e144429a855f08d612d482385612095538e43f88750fea233446386cd0ea23faa876c1270b62172c2d68029001e002c8768fef1e7e543c80e869f063e538c121818b0fd61fb443a879b0a1e14d4235855d209e1c04a89c5f308ea1862a87c1271fde543c12187f30f86055c64884750102413c55a84f308d1543e198830d20720e9c807c2a5201d53de3fc8798a1db43b48a3c2af1ed543b62d885ad0052003c00582af21da132c8a850ed824e10a469e8a2108ea44fc234846b09ba133c29a9147013e18ec253886510c21f14004887b00b201ec28790ed02ae1a7c887830b061a0d2c88e832722520e9c93cc2a921fd3bae26184a688a33bac2289145a2a60abc83144518052003c006800b0d2e049c2d885af0b9616b42289279228a14442af84b520aa158482f5145866e53dc43f4f1382ae1b2c287818b1e251146157845106460cd48869127061a0e9c77bc2a921f911461578f690d2e049c228850f10ea233447d914e88a30abc34b8127085214d4235913d00b6543c69e8a2108a23bdc288855f096a451404f863b26093bde43f88750f8a23340ab86cb03163bdaa87c4cb229d53a643f94b58f8a055a789c5351def1c042ae4eeba0ee0abc7ea4edf899210ea76ac6fd29693b462d785ad09ba11a471dc0150965389e1f893429c1f00d40178f32849337f412483131c4d0bce999843e8493384c2ef803d01c60bccaa582491c1e1a943988db31bfe381c19f85f700be090c12887f90fd9092628f812b04910bce709877f042a126c2bb94dd1c1e147c1794e278e6237fa17ac5df007a090a125c2b70e15026e0a980a30496026c7548e031c6200e418f812505ea389c3f58e2f8bb2090a713c0e32506) (q (ReplayFast.packedGroup 6 0x52a435f824aad03162cb4056ab83720f3c99056a984220f02b53c23704760d72b52c6432af958eeb1d819aad47223c45e56a18bf218d2ad0c67d2b415a7e3c486bd0e155a76009802101a95a6e1b99575844e55d2b4cc14b0d864abab4bc2530716590aabac14507b655d2b4ac04702c55a4e89e847322651c4635286da8e1b1c443b3870cad23002c130568f838e07cab46c6bd0ead5a2e07e821cad1302bc14d5687a6a215e2b42cd671ab21b0c64b56839b161b0c652486ba7d621aca0f53fd81d605d49fe56818eae4f3c0f2567f82e24f9ab3ec6c5156d4ff622786ed27f94abe957870aacf70e9c14c5679803a005c07e5677830e0d8ab3ad57b220e11d446655b582ea14e2ad9d5b52b662e7aadac145028e32c2ad9c14b17d955eead995b52cea454a7b5c05b0c6655ec04248cd919a3daab3ac323066e4432b39c3ef061959c6b058a20acdf062c0a28beea7fb4ff426d566d8af61274912566b89fe14e29f4c1bb27d159a61bc836d19bd599e21a8589208156e600e81c32b7159960b795c8acc71eac3cc56618aee15c40e59350a74705149d1565f8f9e56aab2ec6e70a7556d6ad99076a20f56d488353a3843e4e8c0cd565b8412136ab2cc3e5178d595e23b84752255595601e843eaca7016cafc9548aca34a8c0c4564f8caa3232b26c6e906e21c3aa27d44f0335499e09c821ca04b499c81084bb2049592e3aa875323e559262fb845cac8f12ec471564591624a0c5105643830e0d82b20c017013158fe2399190ac7b0fc43b04a218bee2882b0ec1392c3958463909610919b08f44668f53063e3e2a0d0d6210aed06760d081fd033958ee10181e4ac73207cae44abf96c234141bc8d4495073434667836d16cd29d65418abf14e60dac53a4abf86e20ddc5544a83957e2adc1b48a82ac6f58dc55b8c6906e22ceab1bd63706ee0dac5a4563799be0da45bf563596b60ddc69a53e7844e4f9ab19c32320c9441e89f906f0646441ab07c0a92c1d58c66bb962f8cae35eab16c6571a3d58ae32b86591a8d4c4e0e883c081134c4c04452b18dd24ac4a19562980b257c2b13c5f50b5658963fb86169ed723347b556238aaa155c1cb557388320adc3874fbd8d7e55ca7d9cfb31f7a11c47d7562183a2071c1fe561f80de151c235561d87520c32b0dc7cb103e2364ae4819b06461c2ab0cd0c52b6e4382b0bc14b159d58563c486bf0e15584e374816f25fd584638f85eca9f7002ca7d5115a22644547ad560f83da0332b06c4bb11b53b1e0238ec6ac171ff442a92eaac13130c26c56078aa21192af3c00d2bcd58167b58473227d54d602d9534a22b11cc88a5603805a3d7ab00c3ad053957fe227853aabfb066c10181e0abf74a8c0b055f9a6960212763c1ef1d8e0582afbc1370a3957d61298f12abe71ba4387512dabe644c425f912cabe712ec2629142abe300c404295efa626236aaf6c1c5077957ae46c88c285a30b443415031a06212ec8174fe79fce44b42618fe29fcf132425d8fe6abd302ac06855e7802a0262af2c3bf2946073406a55e380b216acac28084abc3137c98355df80ce11a217fc699024a0bfa77dcefb0875577634e843aabb70494acc55d981660a6a182c5c50609092605182488b2f147c2cb4ded864237b2a08c5d7282137762e88ddca4b701b492d5433844a50ca9ebc22927ad51762c5945cab6304e4ad8559180725642aaec0372ab9565e2e89596a5b7103496d541f81d6507a9f5c1bf27d5575e114940ea71315fc9c455d38bbe574aaddc1832b7557561ef93b29e2705ec7894e0f807a383aa61c3d729854f0611193c091ef108c47b48f5884623d2ae9c03d087557461fb83ff038a0f02ab5c5d12ad5573e9518168ab9b01040d78166ab9717e42fd8786ab931ba41a355c786560cbc7b555c58b7616cc31a55c380de119aae0c21103e556fe3008468ab7b01ac10e55bb84b20d82adcc16703e556de295853121b936de0928db6ab6b56d4190831f219d56d684a8337236556cead991c3066e4272ad9c321063e4382124c2491c0556c610a95afa8360c32ad6c0f1043956ae113819a929308dc21686092611251e4a389490b9156a61118229044e29ba2cbc4b90ac20a442cb95a7913621e2905d5a7098a12ec90555a7a3fa12fc8fc4bef962e052c5f755a5ab4a569c640814516b1569e0a78147166556965878b9702962f12ad1c4ff0afe435a19cc2eb06714f6e33380e1107a20ec3dc8871118a4f6c08555a18cf21722acfc0e10cce136aacec0ab0539566e3be875aab331a6417e559788e24e42acac12729d51b5e35386d69b6f00e46db55939106235aac8c32b0485563e1d383fc98bf17a462f4e5f805a397aa80c05125193c062e9832b2a0200147805517aa2e090aac6c1ef27a93d9e01c8f66ab1707bc0b254b7802e0c2a8b7c03b087a210c407812505fa52dc8b75589908e561e45c865eab0b4a0c3d45583826256060238166991300f4644557f80b218643fb824eaafb02ac14d557b8f5e215a381c51f09721c0a973c02f00b24b9aa24d4490c2d545611885cd2a294f6609893d9282d55e618583c0aaef0dccabac19b0f9e1062a22d445267955ce3618da6aae31a5c365556f803a0582ab6c2e704d20b52ab5c47711b506b60d68164aa6311dca9855698bea185aa18d43102154a162f580512509) (ReplayFast.packedGroup 6 0x19a4b96579787a20f7467457958452106aaf5c6130cd257aca6657939a220f1467a57918cd20b04401972d8f1e5cb2bc7c66d283a18a4160578d8afa13fc926577f8cce1e3c309868b11862324443977eaf17531408447078c261c1a3e0c17b0369054601c82430f820542bc4d0c9247214b490e5787850a0a0c0da5785a462148c9165499846e5262bc1d417050d52662de85b5046a5262bc0c5e10c6a16e4a05577f90e2596abbec6a50a295dee2dc8634a4df49bc1ec83c718e949be9378c80aef3184c387575faebe48d2b57c5bd2d5d5ddebbb8c7b07c2325abbbc3d907ce34429e2d3c502195dd607094d48e0f1c1c3455773854e449aaf5d5eb0d155dc6027928e9407191425741fb83fa07ec5014203907220d440f882704060d1a313c26b0369187e313861f2611524e1e3828b0f2619a4bb882bf03fe0814a495771900a4c2c4148835074a07ec9d85595a2765074314c8711015188631086292611056e2ef85272b2905560ad800302a95dbe296852720b154fe2fc953e87970f2c5fc4707abd61c1a041c02d0105496e09a925a85a3190c168570f844a5c3ab4bc6f52d2d59961b89664a7c719b49f1576d805e231ab21c6fd2c85578632095e0a91b0fc4a46545b8b3e516abb5d02b204611c481055bf89c656fabb4c2af21e15d9ebb382af055243d2bb3d005054a3f8a879ca5714be13fc5265003a0063f6e15882a7055a3f6a801d0f31fc20a9480150f3855e43cabb2c43f0b1e226e44d88468d37177c01e869aaec714a481f57619a2a0f7c5ee575fa49e149c870575d8022112a168c60305a1460631d863d23015d6e87882a91fbd13a62e9847500b613a2879c2a9056243caba2d74505520abc7ab57598c02138c34157579e5e11dc81057558a5610faba9cf3508e23cf2921c47708e6490a7acc2271eb13ede295851f1f6d5d468a490750a524542ba7d27503695d362ed9152ae97016402d90e8ae93428c8568525214d47beba485310a4e47baba4d1dd0a52475aba3d7471e923d342928f52ae8f5d1c29885271f6d5d1e7d785291f551b3634b86ccae8b3cb41528f28ae17016427452e980b21764274c02f25d2090a06bc4e901ad022646d803101114bbe01d853125dd1ac6358970aae8700e47a453178bae4c5aba0cf75054a3d6a889d17f054a444a5dacbb5177e0f4c671573f904e5272b9ec79322124ecab9dc493050d2ed61ef83c717695ce60a38b72adf70abc88d52af86e24aba58bd6fb162d20b6a4e828b105a202489d5737a06e0abc89342b78f220adc20e573587a63392b99c7852e6304dc28b56fb86f25beab97c28b22755cb6309868aae57435c29290c2ae53177cb1457278f26107249dc36f06f22d1242cc93b06f22162b92c3df08295c8e239904cae4308dc11a828683c7087c0f14cb78bea32da58bcbb106da2c5a5c1cb8306da3382b8fc4e701f95c761088217017249d2b75c64109be12ba501ca032b9152c63c28643053e5bac057821c98d75724101c20307451c3663584cb29610ade15b870cae372b541f48aacae33017c12853b78b164edab8bc6e725fd280e501881cae2b0f3c1e88bcaae27471425d91c89043202441053cf87d24f3a6d1c58d0b0616246d15711ad525b6436d54b3856e52cab87c227043e2a2ab86cc8b06d6332ab77d0a1232a0c7c888538d8f0a5bbc9c68260adff5bfc5a9570b827a146ab84cf9b08e64772b24c05f2c915c1e01f8098ae0b5c141ee83e3150d5c1654c83db157157f610f81452bf95c0e11197029973080c65c570387b655cab80c011003e033ab7fc37718f55bf62389548adf72c3c1b78b0c927721641b7893aadf3061c2ae56eb81665baab7bc5bd0b861a0ab7ac79108315bce0998162ade31b6c3ad566f8d4e0c2a5f7d66f17dd55ce3c8957281df03bc039566996920dbc5ad4e75acd239d2b77c06d2dad5bb66868d6306f22d9ab75c643053d5ba600e830cac6b58d464356e78c021192b6cc5ad2db15b9600c80150016096493b8072acdf59bc0a78b7cadc70de46a64305ab760c125dec3c507b60f745de557582e255d2b70c37906ea2cd2b6fc37519a15b763c887931ac55b6e3c2877d2b965a84b6cc5af0d055ab62eb95f09973088c1ed96ad19720782b6bc7850efa5afab6ac64109655b4e919925108e24902b68d23f08e648c2997c6a7265d5b3e05480a704395b3602580ccad971e14b5a9689259d5b26005800d01f90ea609c83a9060d5b1e0358468acb71b9c227965b0a755b16321829aad870baca3156c181660872b5fd35b04c15af60f480d4ad77002c00a80d4ad73011cab780d4ad6f005423453cf8e5616140dd93ce97fb0dc45fe56b58c860a62b1dc3df028e1624b1d56b3911620f2b58c3df028e15fcb1d561b82e21b9c9eec3772d312eb60a2814b17594ab632b86591949271610f93dc927b0124956486d82de1ba4b0d4859927a0dc44e2453787b6521223cc081089e05c49f1886d0f962164443819908f2149c29b56af803211a2b56c22307b61062b54c5b90b7e1a0a99fc2270f22536c2c383dd049620dc3b688cf267d5a8e2cf93eb0e665a8ab1dc21f2c761062472c147044e0f8c2c588e52c7720e441e87cb0fb658ea9e7c1e5279e4cfa957c16f0dd24abaaecc373156d0eee1dd95d9077958e6b1c87dea9535aa41b1424b86f2))) (q (ReplayFast.packedGroup 6 0x41c0ff810c8e1f1e3c41c883b11b22314bd5870e8fc7101c0b787e2a8af08a407094572b3d59463b683a2aa4b16b42dc86dca9ef0aa48c34c6b87a231aaa1ec2e32879532e0e3940903ea5fdc0fb543d96f619645b753fd852e4fee05796c0a3df08849fd4ef39f8e149c8104eefa3de5d22773d7c72cfa5a0a771c6b11da93b2e4f789eb004d25064a0893f004d3ade13596429d533aa4aec8b769d530dd41bc8b369d2b13fca5e4e7f833a39e6113943c9caf1c8c2ae4e3182565f4a701cb5519860da463e46258c4a18b42e44249849237c26ebd651043916f62de85b50c6933f61588fde997f0f841e38cfc983708f488291ab063e431a607c5d12e9930362db84ae9663196432e8da6963f196432e8dac938316dc2d786348d8f08e4bcf417f881e05fc93382f98dea0d7a17bcc7703e1093ea7b824e813b027417b82f901350bde206840b05ee0be47658b311c050be604e82af1cad0bde04e82ad1cad02760718c0d1d5209e413b82751dde375c75b85f500b20cfc12887fb10220bdc04e82f905f6049434c8e3118023bca04ec09d04ea3adc6068ea9062e547c77942f7813a038c13c8eef0bea303475482751d6e0cfc13b8dd700b209443fd881105ee547c77983172b31027607182791dde17d46068ea904ea3adc19f82771bae016412887fd163e08bc701954d013a270417b87a1084e3b8c14595251d290bde07182791dde17d46068ea904ea3adc19f82771bae0164128928311621fec45f82f105ee04947188c011de61c142e786c70cae18524e0ce03013a09dcaa680e304f23bbc2fa8c0d1d5209d475b833f1bae016412887fd045e1034207878313821e840928e3118023bcc3918705197d303660682751d6d2c7e13a80e30efe1034207841108163adc58f8c0d1d520cfc60783c71d9609dc60d8c011cfd306e6eb8eb70432103c2088e31036a065458e4c0d81c610342078e79014639247518ee7013a3bcc7188429024e14a4019832f181a09dc6eb4c0d845e01640ca94ca963f3adc0718219081a103c208840b181a306c19f836d1d522c7c751827703690936941824c9c6b19b49fe42fd8bea0cfc30c88b12506203c128800505f917ae02885ea8d9b177471a86ccac2b02ac0f7811b27a9144609385290d2e14428ded1bd213e149484c51bd8a62149c8de4c6b86d60bac374872d18d6235cb0a41fb86d60bac0fd4c6b9036209c6355817838e07d2ac1c08103314d56a4681c52686560c0fa488f81be5202442c3ef26a915962b2888f11096056208867f0f0d073e2fe84648397073c0e55455a8aa1d5ac09c47d2d4160461c38420895b602c2e484ad0aed603e2ce8bdeb01b0b8454756a18bce110a0e5c1cb004d4ac61b892b0a7bf07449ef468f8d1e5a82c05c73d0e821722c04c59f0b36363ac03c0110046058aab7c00d2add601617280d2b007012406640018b3e166c0005801aafa0ad4b3857f1806e5f7c42d843aa9cb3844bf88e091b7616e431fc48729c902962cf859b014a18fc25557d9afc65f64bf257ff855a3b32bfec4872ff701040d78098aff309dc6ec44a5894a153469e57f7815a011c06857f5815a0342bf9c3372ed912962ce8d728003214c3cb885f10861294000843aafbf167c2cd97de8d771aec45357f19c2237bc6d98e08afdf14acbf2c59b2fc95fb62cd859d0d2e142abf5c45d0bee09b473e55a78b36167434b85212fd6569c28557eb8b361d44290858eafd302ac01357e7802e4d42999c59b0b3a149434b933311c55f963a8858ea6674ccc28557e38b3e166c31d84a288ab167c2ce8454afc309e47384ec98506564476457df813e129221cc03b0a4e10e4beed3332fb7166c2ce81270a195f664278896afaf04cc01357d580b6115abe9c69f05f912a631d84a8af1f00ac042563988f63b42a98c79711621964aa4547b8bea01644219531250651ea091c0eb2f1d04860918121024a58e2be8c6d10da65682be7c40f0dea1e1a220c0b708815f3603897cead271bcc391563f8022007c068518fa4ae0982882d105066e0c84849518d88ee58fa7bcd18d231e11d47bc50199fd60c8480c5657af9a595cb4957cf8c1211a2be6cf691ebe11c47b05477875e51da882d06d06464412b42d41b0611355eb42967d19221afc6ab567d8d7a59f2354c6ad0d521e1abe5c521225d5f262929148af8f35ec64d86bf1af15f1635186a10f0d52ce114879129661072be1c22107d603040f357c18bd21b72bdfc73b07815ef611497bb87c2106abdcc229078e106a9a4c0eb26915ede3b9870ea5b3051c0cd92d90a715ed63ea883708295ece37886ef0b915ec620e820910721f2c3e757af84520db4a1e9432a98b08a4a6257ad8dce1c3a1c6c38d27915316a62810a85db0bb41a3565d82e21b9c3c8841d10721f2c44388d92b5652f4294870aa8f305c4b2e47cf844a51e2315c7cf2e4d188e311862aa6074c0c0f0462b8c564c22bd5c7730d155ea67df83231fb958ceb1990eeaf4f07cc05d809a8bc7178c94557a588ca5b9cbd1c6050f0d5e4eae58634ade316bc2df96f0ae13535cbc951e5ae1247922f5c5eb25155e869398739286a1d6a927c51f0a56493abafc15f02ba10448b5821d0386500ab78c7372de14deebaf937b2c315e7e11b82d4af3b4d0416a462784d2189aa06d40d06c55e6e0358466af33) (q (ReplayFast.packedGroup 6 0x299a536c42f0862534a533ca3514ce19545365221949e17142d98a132b8a60fc36a8a6d244a298490289710b1600942158013085a10c4b69978902c606bc993983308ee11cc91052259426293cc1b9225148960fec228a61306e2914c228a611426293c912ca351f7310ac217857b093a10d49124fb19f5a3ec42388fb8b06f57145098a4f003610ac009843109e628d42bd8435306e02642a8983f14b162364e380811221622e93f828681e310b421780f092ff1014204897eb1134b74386588793b6020448a58858f1e57aac39c42d08621b9cc395883a0ca4214190908ca3270fb4c335179a2f20c848c95881883e42eac3fc4f1137561f620f9002b0f7024c0da5879848e4d2252ac59d0b362952b4ec42b085e5a743865877885a10c44e68ed5147961262168431309161d623a84772439615e216843102e205bcc2b58738dd2615ac38c0e127a503c607884eab0df1e34a624a3b81b228eac36c44f27c5617607080df30b932f63348a4291ab44748c382a32059234e201840913ea25da179c0c119790a4601e85df09720bcc14848158bb61a64718881511a62352c35c6f506b961a69419718931727d44c55867838a0ee2c32ca29089e287a289c59d0b36144ac31d47b2ad561860f780ccac1b175cb06585f8cd2199cc2ec9853082287aaf7d5ef010d5c662fb9718b0b71c8c3bd875cb0b30314083585793ae3b5452d585585c627bac15c2e113df27bc08d982b13dd614e317872289a7134ca27532187ca4c824f7c42b085e1c344f75851af565e7ac27c42f0862276c9ef8a08b09b195c4df584b9daa272ac24c9111daa249291fd847019948ee462972ca44310ac2168431247e488428f923ab08f0fcc21049f585ae27d280cd01920c1611621784310f4d241e4b2890712b527d616d89f4b087484490a851f23fd27d64f7865913e96106340842d085e03ec2755789885610c4865922b0a52430a865c42d086259b423892390a4e432ab36d24b0a4e43728f8d1f108ee3e5a94fc42d085e19d42754935855a4a7a483c93508de006c2158013120e0264b364963b05a009400d842b002613e4901890709ea256c4b189670aa2026449a81632cdb02047a6921b1f5a149c7a7521b8a46147c7a4496389ea256c27c80210856004c216842f09e2257c0678963086a113c81d921f0982486a7a6c42b08623d347da852d1f55480e27c8021002603449014a3f885610c4bc48435307a59b451f8a3d0af660fe27f922aacdb10d4215842f089e59b452a583d885610b4218921f243a148c85e5789885610b42188a2d143e28a427f844f2f1160ee38e940ab07315440b35205838e519a901c4f509e213e400d842b085e49ac0fc943926865424901870d240960de21a9832b06b161c2bd8a64b06710ac2169831a4623eb4c17c475243d48165168a3913fe277c2be83d5085610b48fe920508e63e92901c42b085a10bc218870d284a28b450f89ff0a9628a427f844f24060ac4824582db05a10ac217870d144960b608d982b8042004c0684a3b885a10bc06f80e114752926216843102de05c452452a181f64a82524c9cf1daa292251dca3b2542262ac14c0e925a604e40b546ad8d5a1452c13d3f92ee207caac9c6e706f252f4ac9870a863b0c74199979e863b609c83c831d20cd609e18d8335221d15a63c3856923696096b1083b12649608e0bd838506c2606e30286fd28255a2e1c2936ea20b0e14b2144a7899e129a60dd1051835340eb67968a977756cc58a814f16750f2e1e58bbb07c6340a1e5c3c907952d265a4981b06da0da464358218d4a146ac0fc5d90bae1734899581d8da21b4c2e4581b96760d9c5ad4c1786d2305a079c41101e602d410e4b4998d22d241b98cc6afd308e4033842d007e5fa2c0cc1ef2d295f5e83b831b22195f4e01d843a81db03c407684b2acef17442fa8efa96b350f45ac4c898bbe3222022d28f008a110a437c6e702e2199c07084d910de14e217ec699062e0bf2b1cc6fd2ced511623b94452ad5306e60d9134a9ef53dc81643d187a20baca3694bb28c554c63048269258a0982a6fc015001a537a9a5d34b0c3153c61a4929b0b55469e26e97cc80f701ec26484cb234d46fe05b8649053546d6354851aa35f02c427084b0a35b16bc6de509b8b7216c431a4f878bc236f203dc4cb00f61224bb8909a888b3b4426e928b00160034a868468817f1374234407b80f6003c222407bafae3e1c03a95010282130c26484cb017602fc74691af0912110cb50928f00f646b48da51bb8bce1b7205fd7d71f0e132c8d78f870282130c05d8e8d017e53c48d6c5af091258e4947800d008a12cc8dd91ad099e11d4be940bfaa0246d424496a1017d46be9a8853f235e3a348df51afaa6211d48d755318b9a4d4429a91af2a6218caa8ed51d0fe55f5e2d894f0afa717348d6953106915f1e3cb83489f0f132c244943f1f0d5eae1908333066e4242bcfd79f063e0cc48d1579fa1760c6484f438d8dea0e329e2c22907be03049e257798dce5de2a95c16f2a565992ba6c3c92765079e0dc83d703cd5c562d785bf0db953ce05692dc977b53cc5de9715176531e663c83c719155d26a0d830ead571624b5556c1818e32f2b41c1870dfa094c1b14dc58d2e049c6e2559fa546059c0b49393834e4e4a0ffce7516fd043602097d6820f) (ReplayFast.packedGroup 6 0xf0c9db47298b8a0d9426985b30dba00940c5801302c627d400d842b0b7610c4185826120fe1ca41b4833f12aa46f40a390928e531714012830b06ca134c2d986dd0316004c0b189d712ae26743628147213e0c4c93f907889a7134c4f7457d8d86158e1ba94b28a970e14269c3ef0841134601895ee85bf0fbc17340f1a456009400d80210026158c2a889410ac603c42a684d281e310b421885631daa134491582df125e16cc4ef8a25145a272c39d87290b36101c374816f06e2257c10f81470afe06ec0cd944f0f8e1f2440d87d5068e079417483c3077a08442a5878101e2287c075898513ea1e44b5844d3a45627fc2b185510036004c04c84d309a248ac16f80250b6610ac4ef8a25123a1ca404081630afa486c0a38f4e8afb00940098163120d134e2b18551085a10c476a84d124560b7c4978025003616cc010801313be289451689cb1282101c0b783710e52257c269857f0afa56d4b2d47298e760fc4478948c89a728b42cd801b002648ac012802112822894216842f0862257c0b181bb043e051c86884d32191158e915892f085610c42b18729144a287c514984109e213b44c28a312b8a27fc3c786132bd648b4295924a8ac7158c394d22b144a497c516456389a248ac16f80210026158c4ef89ff09ee15f44af80d11c4d15f69158a25145a15fc0ea80250036008400984310aae25040b1814721ad158e9158563089e28a22b1c4cf09a2611452a922b125e10b42178431246e3be491c8a25145a15fc2b19565240513469158a3909a260b42be8a2c89a31ca4268872b145913462e285b30daa60b449786bd1e3e253c51a874d09a21e242cf842d08621d5c47388ab0dce1ba442c8ed52456272a42cd22b14511d3621692408e531d34c16892f0d7a0f0c39489ef08420e3cc1685c50b661b54012842b002610c452347298e5260b449786bd0b8a16cc36a841312c6154442c839723e5258e1f18403078660b449786bd14a6155cc1685c50b661b5416f842b085a10c44b1924d2b8a5b4c50c4a53946a133cc16922b125e157427a84f71d2a28b2394c431078660b449786bd0b8a16cc36a80250856004c39489ef27c2291e0b393688e5348ac1ee89aa8e4f1ca439388a8945b48ac16f842f0862277c9ef8a2c946b28d4237982d0b8a16cc36a922b05be24bc215842d085e10c44ef8a39143e4f7c35e84f1145a57142be96d2946b48ac50f84ed13fd262e20184091315286650384ff309d261e21784312489253e217924891f31ba41b7870a91e3522c3af48af885a10c44f18ed5138522468fe8525241d20ce0dd858307be5b0216fc2df0cba20ca435d0572452130c8224833925e0b7c2e285b310661b542168431112248145128a2d0d7a21ac76a978d14512246478895e90d724bc16f89cb18d626aa418ca35197a261a229c9bb0cce26b216fc833147220cc216843105be3b5452d88f112e624bc52984531062299447c84ff1122221ca5e8a61129d20c641988f1240a25ca229d20530690b7e478883312e6294c9028a39306a20cc4788973240a2994497840514a6114c4eb8831148e28e416f83c330e621ac4b18a6a90d710143c78a589063166cc39984109e226645358fb90f1e23cc45787d11116291452d8551129e13b4279985706e228643e7893285bf20cc4788973240a20cc4eb88f112e6294c4978a6505be15ec51c42df94ca0b7c3c7879114d627d42788999147221ac52342df85be26644188fb98cda19a452384f114d520c60df859b08a661cc20288f31062500216fd873080a61044fa8a4706de3ee441a8419045224cc16f8a6b14b228e27dcc88d27d628e2229c42f08621c94399845314c929b61e4841a94c3294c53285510aae3ee450c48f1906623c439694d3147123c641988f114c216342c48a5294c328e42c58a2491e320cc49794d3147228943c483d70d7a1d5c47388f1104e20fc9e089f5280e2612419d8451065293eb318086906710144978a4f0b361ccc9158a612aca4ac4399859b080a24bc512857f2d3a13d45188a6d106623e42a68a28ad3b28942bf842d086227fcb2d8551145213fc2279238acb727fc48e8a2503aa009400d8021002602644a08163028e02047a75565804a006c0108013085a10c427c84f7146227fc3c7985f14da184c44588712cb628a476a85511396250437495652c994ac653084cf2456293c399840524054a663c786132561480e4978025003600840098a25123a257cc2e8e9509ea480c4ff83f3135627bc1ba86c30f225314a598081145215444a04e958b36009400d8021002628c427d8a6d0aae153444589411d2a28a2530d22b149e1ccc2cd8405125e10b42188a1f308213c42768985146227fc334878f0c26298494c55b589e6287aa69c1d52d3948ae010842b002610bcc445225844e5c9a7dcc92f085610c421a8fb9245613fc51e84f121e657143099230a443152437f4a6d8f1e10b4218985f115e298637386e9309628a252cc6672d45293e5278a5f0cb228b2527c0210856004c21784f901a21c345164a4589fe56d251ac6670cda264a509d04120b214948304971a52a544a497ca3514b213e452c84f1148a293c27a8a13125e48147dc8a60925f293c52c84f5142624bc010842b002625c40678a678186599a52cca4f244213b45228a350a9a29645368a61308a))))) (q (q (q (ReplayFast.packedGroup 6 0xdf4012842b002613dc2798a11149a290c394844f21e6058c8e943cb94ae05c4113837d085a10bc2188075012a067c50887c7110613cc521844f2bfe477c3b390f327ce4f7c902984507952056229894d085a10c476a837d01e2009421580130aaa28445268729010243cc7c78163a40a149c28f816321511f867c884711f311f261be842d09a711cc23b91e2893312644fa80210b820a6c07889ef08a60df417084d330d60b8c131894d125a5d0404085551421134e4f782e113ea114c21684311daa10bc171894d14ae264c496859d02e2102411287e127be134c3a68a5f14d625bc2c281bb0f911f862e28814893303c44f784530dea1714012801b00260b8404c84990e461f84186826b30d51f862e285b309a61b72394c37d085610b421891df23ae11cc7ca45798dda29121bec0f106fa009400d802100261564915894088a71564078437d86fa13cc07884f70a9e114c1b285c5004a0c342bc986b048e60ac1b989b5134e26b4129897701d613e44dd93a70c524d222bcc37d05c21ca44f7437d86fa11e62aa80f086fb114c1b280f100421704217843106fa27d41b684790322623412982db0eae61ac108821705d20a7416a877d0af2621c4fa82270fc224b43c983c71252524497d47e193ea089c20198410102280450888e70b3e03843c9820f107a5ee223cc9f5044e100cc20842d08621f8444a984911a622bcc3b8ed508f1234e4fa984113c628f416d8a570f264f6cbdc48958fc227d4c208895122a278416d844f28ae279a44ac9f5044e100cc208895139a244423cc0e108f2042a44ac0f10b8a009412988948fc327d41138403308210b421889db138e24645008ed50b3e038450388e7120d0df6229842d086225fc3f08ed511a60df44ed89191302281c473822501be1674483c17128610df63f0836501e20df4136986b0b8a114c40ac02506190e7618b881486fb03c43f0845306ca1714012837d061a0be21bec01b0026062c04c890711a61f84229897f02da10b421584311daa103c19e845306ca03c42e28025061a61ac12382632cae0df44f7822706e6243c4d089b501be21042ce87b10f6e4c2c3d2883b05760b041ce948e86fb03c41b287010856004c21684130842607c4a7837d1e863d447a48f4b062637721bec32b2b220df4412c8250fd9253e10b959e920f234c07887e10dea103c229801b0026062c04c83650b8a0094215842d061a25dc1af986b06e6085c136826313de595c19583130842567c7a148d391a6242c040898091a7234c00d80130316026448380810042114c2e0829f122a0a2c1368933885610b48c68f78925f11dc8c8490791a6091c0c88197085a10c43f08ed508a625fc4ed8919140e037c2ce88e7041e202c14582ba91cf06fc0dc8a09240a256a469c0f10fc2114c1b285c5004a2256186986a8fc3008422985c1053e006c009818b01320d942e28025085616ec216830f04c21ca44f787e111a6245448c890b05162254473833f22b211cc8ad48e7885610b48bb847322e9234e1b284530e5227bc3f0836912ee0d94229872913de1f841b4801b0b76098401285c5061e004c0c5809911a602044d348d38042170414f88950516268244acf73067e3db23f0c01b0042170414f8013031602644e1988d122225ec3f08957019a0a2c0608f2c8fc3611c4eb82e30cae2752394c36d06e6267223cc22701e21ec42a789d10b3a05c43d281bf0372274c902895688a71ca41b68373133a1ca41b98453121e13cc48782d9135a10b42188ed5136a10bc9ef890f08f203c42e085bb0e765f3c27c868288f326dc4d589b3093a60d427f898688a71f84394837303160d9444a8479099e03fc078842d08623b5400d8013136a0b6c4dd84530f26234c464868b0c1a239c478c5550131239e12985b30026622a469c0f110e24e9c455c555134d11e644a872906e610b42188ed5044e03c44bb89b50cda15544d3847913651f960db82110fca1d5c4048247058122563f0872906e60d9444a8431085e4f7c2168ed514aa089c2018977136a26b40b888d3036e1e943d888aa91a7241c07888e7042e1d5c12388f111a620f2483c79330fd23c6bca88f111a6202a478c3c305760a249a283e1137d239e216842f253e13ac4dd86610efa1e4c469880b107a0afcbca828907860efa469c7b91157210404084ed134d2256c2089ac8fc31ca41b987e13082225407089ac912b1ca41b987e105b2243a3f0c7e112ee243c07584f313591f8606f89768fbb242c07589208e530d944f7872908411d5e37a83608e530d944f7874d0e522594218842f27be10b44fa89ef06ca134c3a687290eae3b5452a85b3002649fc010818b004a05841e1821f0fba051417080cd112a06ec3f09857133224cc20480df01821e943e981e0912b00842e0829b1252030442ccfbf054a3f0a3f0c21f03761614a3a87d31492262c4918a3b0f491f7610f8431085e4f7c2168ed514aa27bc26989f5137e26dc4bb88d3136a16140dd81710f920b8448747c981be1f84be14757939e0da4171984d13751d361f684208e5300940c5801302c60d9426989ef086210bc9ef85c50b6610b436e87291daa1d340a5875712e625ac4b386c509fe436a3abc0250026058c2e285b30dba10c4a2e8a652b46296a3a6c9bf12aa26dc4da821f03764e2444a87dd0842) (q (ReplayFast.packedGroup 6 0x8d411c897505d631ac8ca910322e6265c1c382a3131e404c170801f0022532c06647678cf625e41c989370ece0da44ba476785c208d417183910cf625e42e2897d047625d417587c9220119ee1c18393126e08ec11b9639131a05c439485c512fa008c11a8239002261ac4ca867b132e611c4a8816112ea06e40a2837720d24e8c1519086872708ec11b83932d1625e21c9c9750ece0e4c2e2897d05d608ec11a801f0472004417182e113221f2487786570552265c91f8fdc8f9326443e4832b0fad1f76151901c8faf08ec00f8239054a195c1579085132e3ffcc2393d48f9308ec11c82a522e11d9e2e2897d047608d411c8995071e25d4175836b22e20a948804347868e1ca62e2897d079a25d21a3c347132e19ee171865713210d1e4ba834712a21ad41f998472102263c1c3c5c512fa0e441c78383132a24dc4bc82eb28da52ecb32434792ea0e1c49b8347132a0754011823500220ddc0a28161071a19ec20f906a8cf708ec20f97aa871b08ec11a908f064241a21c3c347132a07542e2897d047608d400f8237047200444ba838f26de25e41b582eb220245c4151901105c203321a3c23b046a25d41a38337064605141979101072624da1a3c97503aa17144be823b004608d411b801102d20d1c1c9838d12f20bac833832d211d0d1e4c489750b8a25f449b8347043e5aac4c143478fa6209c3eb881f12ea17144be81b903aa008c008893702c219ec1b2838712f205bc1759651068d19ee11d823730d625e44ba836905d6051484745c5847608e48c989510b8e16d44ba85c526ea0ee44cb821307d2108433d87290dba08ec11a979f22511ca62058011071e57ea33dc95112ea0fa411d8023046a004435f8995072624dc0b081452f5641aa2e2c975047608e48c98951004600441f785c5126e05840a2899712ea171c11d82350b6a08e44c486dd0d8a620c317c2a520f117161f7899712ea08ec11c919312a2171c01185b50022262436e8169029e1b1420f823b213e08dc841936f12f20cfc856416383a2058a2e0c67b05a9136e1c986d8893f1e44a6242fb889e21a444184db0ee657fa0dec6812da9065e1f9876083231a6423985f70bb600c42118059045e0c5c19f97190ffa1fec3fc88550f5a212c40888a92ac65384042843b2b320bec335849f01c2065c0c881bd28b516ee29f8f368b670ef41dc85a58c8e55f21dfc1c523260efc357830b0706108227ccb3b0cae2cfa24cc7150f0d11e605693d488a71694ac444319e6e606c9e4442f8a5a149c8f5442d8bea174c30c442b8de2182a1bec3dd17cd058e11d82390e8a0f02078d5a9082900963c99136804300847ce847523fd008623984711f4d006e113862b2b55004e0788555004a006c00989a68037009407885591271004e010801b0026062c04c802102c61ca4215837d004a10b40408f8f1f2e147c4d9442d804a243a0b1c02502c603c41ca8391071627bc4878939133a1e4cbd788aa804300941be80f10042170417089ef05b20a6c217872105020e541c58275086224e44ce8839044e05bc3e5819f115610ac2169657054a24ca217c2d902c60b844f787930d0a10bc306845309e620c4884843182c600941be9727044e24e2217c4790b66004c93f811d0042170416c829b06fa5d0408d837d085610bcbb390250f9227fa06ac5db0879009622980f10aaa03c42a7837d004a006c009816701aa02642dd8431093213e44918a4901021f3c51d8225285910c62d9801324fe00842e0842f08624f7ca339205308a0a74b1080cd200503562798013004a03c40b3854f02c616ec06a8a3f0cb2289206ac5b30b82004c93f8021085e10c49ef9205308a0ff414e80d5200516ee0b1865913fd13e6215814b09f216ec040892509fe24a22ddd21b1e9d13e6215842d08623d3486484732181126607885c50b66170421585bb085a10c44a28947129613fc3948f4d0e421c7cc3a937a879711d48e941638c5e1d9c0b180810fca062c078802500260f2c2a784f1124a24840b389230fba24721e5c2e50fc9058e27c862f0316058c1e5899d09320f0c1f083c707be26fc4d0935512a913e6c2a87e4879720543f285b3002649fc317818b0b8a058c012830b06fa03c4010842b112a13e40b383cb139e24447a680d113961c7c0628ef2912b0f6424cc62f044e12643e5883906fa105240ac7e50c5e062c23c801b002613e404c47e582c62754317876706fa1f944968225010250cc3e687b716ba264cc2092ed14851f96317818b0ece03c401280130a9e13cc52b8167149a290c51887dd889e10d4c1e462f81e215642d9801324fe03c44a6862f12721d9c2e28163004a0c2c1be85b30b8210ac2dd8013085a10c42a784f1128e250c0b38945089e441c38f91d323be147c8654767802611e45088021085610bc27c80d10e1a27fa24cc37d17410f2e012842b002610c40b39747119a26ca0b1c0f107161264229816305ca03c400d8013079623c407884031206089c16d842d08623b5449281710b3a13c43ee890b124219b43f2892308f2246439484ff28ce24a21e5c3cb085a10c476a847906fa009400d80210856004c216842f09e20344812894113fe61940408f908797006c009950682c7126422980f1085a10c476a801b002625340b183cb11e1058e40a892d085a10c476a8a5708a6) (ReplayFast.packedGroup 6 0x662da85c700321b6a147c495050d058e20f82e68033006411a82370022155438f85590e3a0264143414d847608d43eb9079213e0c4c20f90ac80bb08849e7402380460174b1f844b0cae28da011c339029a01740b182b50d0a5bdc3eb83c30b8e008c147840b07e60fbc4b08959102a0a2c4b495950e72126c3c385710a824d42147c339051e01720a6c16300ba1f5c19c8905123e195c49883f307e20534489828b29265654392873309364efc493428f8d0a1f920b1c339056a017434296f7003e006407e8163051e247c48981b906721f5c1e18657051624c4aca913b093620149858829106a0e94ba687250e66245c493840b0ae21e1c3ad854111290a3e02e816304420ce406f80c102121ec4985931d0cb20ce414589dc84571864767808682c70174115828f04420ce40b186850fae0f0c060940f0f661f5416f8a63137a521452842df8fae0ce415a82de851f1a143eb8339056a0b7c498422b8cae01720f3d3ef281d05363eb83c3067227c44fb83f113b20a2caca913b09362014a048829293627ca02ec3930f92290448d8a69125625b448089b90fb2279402e80c3145d01760dc82210b3e0ce406f87d707861024115810929021ec43d9930b104e21a43ea913b2692530ca0e81e703c20a3c02e82f10b0a16340a6879d10be4e7a3ecc2210672058c52e81bb0b0a0304be187d9281d246e3e4892b072625b41108a410fae0ce415a80c1281e1ec4985913b05160b7c4f247c9872600442da84f52516006400f80cd0fae0f0c19c823b004608d411c82e30d265d9c4e58a1d1236257476589fb01d6030411089bf2bae1e443d887b714664c2c434883b0f9244ec9a493e3082a27241528471067e44324e5c5c3003e12cc3864393803e170c259963f0726272c38682e3145d272e2da975c872758fc2e1801f09660ce415a85b500220b9c1c984f525161c343eb83c30672008c00c801f00223b2c50e891b146e1b1c3c6883527ae4c2c416c2a922750e4e2e1801f09661f5c19c8023003200441f8940907263b2c50e89dd105a28aa1c9c0110b6a13d41c949c7842a5e9a4e1c06f2b790ef60e88745298e14641de49bf81824f4a4ddc97903e526de0708229018a501424e89b582121da4a1087b0936712d43228760935b4d8c0f849ab8a4a47aa4d3d1cd2396147c8e249a1a2520c8c881499d87e650da07cc0f9004d2666104819e932f03240658946932b611c1734993aa6611624c8c073004d263e1d883f8931b2034470498b81525af24c4c7810e45261e0a5837302e2597c20a4985844a02049b9972c8c3b582cb8c461b8c3a168430d49838c025e8a4c0d29b144125fe13682d492fb13fcac9401380266072086c013021918960098624895b004c256497b8026602a0e5c01303950bde00982f692f3004c63b462180261882311c0130c45187e009861e92ef004cbd9497580265d7a4b9c01327c925be00997d092d7004cba7496780265c724b2c0132dc9258e00995a08117004c045408f8026023a4afc0132805256e009933a92af004ca20495580264dc24a8c0132631253e00992f0929b004c984494b802649da4a3c01324e906060098180804f004c01345c9802617224a2c6132999250ebd48fee9283008c008816692730a941578ff0926f3f6415490e2926708d411c975a925b08543c3492984521072148c51f05210c761e1831c924b038cbe2492380e254c2490c78f2ef1247625e97f085db174ca9b417382e60bb248cc5e12a7d23c63c888f091cf0b1c47343058b8e0c1248ac5df181d24461c287c0921f174cac8490b815651da222c47b0889242600982b5067245aa483c4072c2521b61b5886c9207104c58b48f186f255d2473c6432d95234e1ba9702860b1bdc182424b8f1a092a457c377267d22ae23a8f6a912b1a9477548838c064e32418c371286514de1118536903b175c32f481786720a2c4cf4815837e520a03dc07b2029204619c87e5856a0b9a3ebc2350472400c08d963e8f9308ec11b838b30d51d9e1c884208e535efc1fa46c78f1a5ef233dc0bb27a50f061149726870f58e42ae433986720f041c3444b8b86112a1e0c2d90782170cb1f844b803e12cc2da801108961c322e2c0e128450e1e19c82d906720e1c16d83c109f50e1e48d8339070e5c042e282db145d17164ae8339078228740708235047203047ed94d505ae27aa1c3c3c1070e13d451743c181f61a043634387923608ec0118019003e170c11b8239002212cc50e859f0cce03841c39639144e1714363940d0efa05b4108817b277e0f044a08555145627741128a33080a1ccc0df878f2e2d171611d82372c72289c0118019003e08e40088213042e0d8c370877b0dea155c9df83c11466250451589dd0f1e05c411284050e6606fc97f43879392246c0118019003e00442a685550aae288c5138a3312821bb40ba878f06e20894b4c89a88673171419c838729f1171619c838705ce260c2e185b5003e004427984f709660e4e945870c870f260c1728909018a0e1c11a85b5003e170c11c801109ea13c494584b32ece3f9c25d82a520110e1e172963e868f171c2da85590db50ce64ba83870cf625e41c989370ece26541b88729068e17144be82eb18d659944cb881d07e6205c4a8814506710e1e33d8979072624dc3b3899506e21ca42e2897d0476))) (q (ReplayFast.packedGroup 6 0x43ee1a88786a1e707b4b678d0321df002c06850d1875e0a62866c6a926a1432e14b8299001a16bc93f4bbbab662eec5bd50c1938611aa85ec01d01f9423ebe286db0b5a1bfa842c5ad282d4206840927f0016003caab8468a10316b42d894b708d141fe0058015259249fa82bd7cd06c5413e39c8a030e19411e9ad918ea07724cc3865023acc21452804cef90f0d401e3bd83ab06bd401688e9101064641a27edcfdb2ea611dcb914fff9386119a455c53511553fae0bc80729f733ee47f14fdba076410c23a8f329f9f14b44ae4fc392ba14c49b443938b060e4a554cc9716d60da46694a73955a29cc1b68aa89f733f942388fec94b3296469c4f7d88ee11d490e92230a42487a7bdd585010d2be602495e8957b2bec55a8af9157a31ac56245498aba152410e4f7980262622178c70505e13dce827904508e63cfa7b6c5b71ce93dae7ea8f2708ee3f2a7b3c5270a6241727a8c6a91dd53d367e58fd70a4a3f424edc9db1e993d3e7e584bb1f9d3d361b88cc29e973d2c296852f23b93d2e8ec853123e53d0e29590a89e3f260c2344efb9df643147a8847321993bee77d847708e23d2a77dcf4908ea42f277cc6fb0dee1722779c94704393b6e0e585769d9716fc1874ea79c7e03440c496ce9d2b19143c34e758b7e1bfa6fdcc972c9e32526eec7170f0d371600e8188997b052c0ce4c89a54607ac5214c778a920622607c451072e2ff638d8786974311dc8024b5d8a8a1e1a59fccc106d6343a51dd037147640ba591c6210ec12c6e7c691c508e6471a58bcf2f204211cc8114a8b815e03f2537c4dd261929ae04e8dd308ee3b620acd31502b129a601885d12ca524be7bc8a69125e3dea534c47108e63df2532c0c7018a2a32531c0c1177d29060d3821c8043008452091f694c35d5c81542fd8e0a173c17e4a5f8c16253252ec0ab0b660a5a52dc6f50e452966665837116bd2936b828a4c94af14ac90c4561a3f247f4857856123f5295610981f494a71dec3914a3794a628dc5df4a5387c20f7c5ec46078a92181c1ac81890ab61bfa528c4cf254d2936b8d8a8a949311d4b294a47865653aa522c04b2bd1290e0c4821c9483481c23b8f9e947f14c419b8c88947b474419b90a0947711dc7984a39af8a172251bc3eb1a2128d62a384669467174477d4a31a24e11dc7ae4a2f866e40e2516c0590bea553a515c1a9043928a61979128944f3094591837918792896b6780d0944725e410e4a1f8262009a088c11104391cae0dd872b28a9287650e8a1f14e6053c5374a1f828e052c5434a1d94fe2ad40a28a92943317642e68fec942307140f94a098426085c09f4a07929a1d6a500cab717fa2c6a4ffc36f156d27ee0e5857493ef08540f941ff9cea59a40ff49f58bba3d9a4f9d41b061527c62b789f0935f26bc15282af200d27c632284b68adb15b449649ef92f615da4f5c3b7053d279e96993b9208d27960e6802693c71e1c3ad840d07f126be4d78fe493c343ec1548fea93bf07340e4802693ab011c0d196cf13aa033c0f4931093bb02d425a49db86da0de466d49d9881e05ec10e49a1b0a2268483549d7874e4b4a4eac0112d9e011c4af80ce93a71e1c4e195be93a3162c49549cf8bbe59524e6c90905a9272e16191be939311fc2dd49bd88ee32224dcc0492519268e02d8475134526a62e7927c934706540168086933f1c7c2d686da9337176c9c849718646576a451c53111464ca406a496d803a059a4b4d2d12b9d258676d83211d4d25764ae896121b614ac86049618a3e1484863495dae56437a4acd62b12a7350c32e8d64926712cc25886450ae924c63fa95908d4708744bc95fa8d431b5449886a10d464cb2498d77b0da924ae3c4968c8a6f088c1ed97b50a6d249e1c79846923f1aa4afb491b938611a2375d1bf2771075e35381d68a0b14143758538922f17dc45348d58bb62352489c6972a2924362dc86da920b007414e49018016517a46ac32322d9219e23f860a902f174401d843e90234aec01d94b488330bd42ef93f32ca9080e376836705d6080c20c48059d5234745aa837718f91f96a14875a8ac315842918d748acf002ca9e450f881a1cec4c144cda51e110c00585ad08d10e4e0dd849d099a219c434888d09b21dbc2b3434181c25062178c9710c65008e19781951b89007e09385270a1d00662ed852b098a1d443cf88e28023006448682f10032008c19c84090fae08ec00f82370472004406f89bd0fca268c1f783f3102e267c4a980cd0372088406083931ffe37ec20f820f200205b41a0835b13351f963f2879309e226e23f2c33901be1f5c1e1940513511e7614580df101620f415f87692f710e4e19c828b0fae0f0c405882f071b0afc3b7940085e3008c27886571372006601184f1003105367ef902d0642404200cc79d00321f5c11d82351022107c1789199223a1f9418f839302990bc63ce823b046a0bc41c9838d06460cdc88047e5846a08e446a42f18f3a0bc449947d9866e423a3ced63f047608d411c879d065a0c5c7ee87c9855243ba3cec0190f3a0aa400c823b203a006411a8315062641e41c98fee8f3b08ec11a823922f60c4c87f444b8f36538c19e822a87271f5c00f801130c10bc600c82f10fae08ec00f801105460c8419b901130c20e32178c23b046a08e48b890f10642461a16fc74d05cd) (q (ReplayFast.packedGroup 6 0x550634092a101f65e72a2dc66728b515b62b6821caa7f590c23295c30c0a0d82a9ec5d128f6236aa9ac6812a6943be235801521dd54d607d82d4a1df0b94877846aaa671e1c4c186feaa633be41ae5279a4f23fba878c2a7055a43c2a95c03100763d12967d08705523f1a924d249259d545eb4a956f025e04b408893d4a4e358b468d525fa1a253fcb5a92710f0e0d648b945e3809e178a67ec11b2bd11b3ea83925f19f91b2636785a30d915456c2386d8aa230b1cb62550d8d4e587251eca3d2221542e7e7830caa0f407c1579110a9f30c7c8cd54d790121f3287fd88321fe0c7c19b917aa9a7410c1579132a97352e42355487a9ae5c2464b51fba3fa42bc652c52323f5297e3c89487227526862e985f52a2d0fa6acd8a5e8397072c9d343af875e0fda1f1c14f02962c4a1bec37d18fa2e6c1f18ca4863b0c744d0437d86fa347c1f48bc086fb0f6c1be54c3a882449aa5dd4bb208207747e554bb83be076486154b9a64a260aa5bc21103e152d63eb81ef300d526e0f6821c9de71e047795267861a5aa4ad74fcf826a499a3aac75522a13f0e951816692bb3f0c4ae852f1f9d52466b98c431ad238d466b51978f061c8a87fd63321fd446e855911b063e465a7a7cf4f0986132485f53cf9d2a12ba2b6c56d279d523eb3786a7261304e409a93090611517674a84b4a89f5864a2e944e96cb2d94648814517a15236b5497c49d2b190474a5455adaa5152a41c78f044a586aa3ac3792bb1519e1f583df1915377632386431bb9517e2648dfe806b00f401a545dac3256dc2969250a8af1374a8695dea013103c8045455914a1e1a989c037262500d601a80391f95513e91a852f246150de3c89436a88351041988319213951068d0831f217129a62388a688c0f01b430349bf87be26fa011c529004550de1bc967e92fb1e444be42f78fae0bdaa19c2272cb94b6610f92d89eef11d47bb4b9587b22e5265ec3771979228e01d88a291f31e4447c497f8d0225fa4a2c78f12894ede35793b6a86300f4a5c542d874e16c42d796e905394d6e123935a849f08bc1275423880e54aaa10c2272aed4d561f893548243101c09052d982e24b621dfc3ed077d0bce1ef82f2a8330cc419990aca81b25e4a3f537d85ca00449be54078d1a24b2917c35f2d4e252a7e7c5231f9e48ba4b9d6a712e5500e1bb8d2ca8030dd41b98b7ca7e70dcc5b44b3f967e0d9cb6f524186ea0dac66151e1a3b247842398f969f7748cc92084731f752d361bc836f1699332e5af8ccb06d2322a5a1d4d906ce0dcc5a151e9897647a2709c4c50992384a9f5c7d7011d4f9e00e81cd2af14f962648f8ea7c332346a28ced1a8e31ac66651439286132c2619142a6fb2554325536981660a7a7e1d3691f864df44ae53db9986309c68b8d051c6a344a9e7c13723694f06b2b8efb066200829dbc3ab06114e9e05a84b0a74703240658026a73f0ffca5283f6a7235f14a05538f8efa1d820cfc171033e0bec3e3538d8f22105a9c4c9d92c3a4dba394c72907fd4e0ea63851922b14d6e071935aa5f316dc2df86ff25f14dee0f68110a6eb260c8605373a61a1c329b8d6f90439261e1138986a67f072c2b940b9842202e44a5533b99a22e5c1f08ba29d6b0f4c5cb43c7878e0f7c5db4e919d6a3a441508e52972b0f1c1ef8b948493092404d53298e8a5a1a4eec1cb13b9302e60588c6a6330c2cae84a43a622290a98ad7c50da94c4e01d8fbe8df31be43055309881a087287ed0fd055a43f4152918aa2af17d4b1294e2a1c7438c15282ad22ad4bfe2e98a2ca2fb45f41529110a5e300f4b3b500d854a0abc8064f778ba64bc27abcf771eae0a9c7ae4f77854a0ab47bb50fdaee643f2978c02f2ca54b3e80082a7203d4b262d6938e804700b401152b186a20622871d0e3054e439232fc7490cbd4a7eb21855ca4fb191c14c5277a0420aa48bf4e4d85520abc72652758c8e1e1a932cf2f055e3d6a92fc2ad055e407a818d0d12f9d3cb679690309def3bdc7f64a35938628d410e524d94a65a4cbd24f2d898649925d0c2b1054e49345d08f2ca49b0ac4153900ca4930ac4154917ca47f3f6c91bc2a9125d48ae1548f74a453407c26491c4a2133f6c1588020a1f743ec20790d1075a442287dc40f05324ff432390faa43f487c1549768a43f3f7c1529000a43b0a6414b85af2581486e0be86fea41f43448f1840d1306478c1d6891aa407595c1578fda977b480c5de45fb8bf61bfa902ccbf19ca0f5468f520387be0fac1e98ceaa3ef01cc4bc51e385320a5c2db96b68fef1fdcb8c4b6396c62da45a1836f16a533461ec83e507ce2f2a5b1d54106da0de466849dbadc62d8a49dd51113b624ec5aa49db93b6542a8e9c0b32c01471e0ca8531237b14bc7d65193832a3eec2968fae982f0e9c18485bf2b392cae77c8362963b4d8c3e0898a902314c44084a0194022c741bb8c16963b2c74595464b8c9617228c8c219036932d6b0e821c981330246348ca91c6a32d28c6c5e10eb25e4a8bbc5e5282d45d68838c1b119a54d48add107183611cc466498b8bfe463a3a1c04713151cfe39f87430c493bce3bd915a8117043c01f808b01923bca8b9d2cf27f945b651595e6a2d74e0c39186f504c12c761b58b1ca1a3191c868515b8c963be28acc745262544de80397ce9b8b00546e25109843a) (ReplayFast.packedGroup 6 0xb6c05689288b8b342469e8adb1ab217146a44d2dae1a34e2452c8a51e992aeeaec8cc506d634b2452cf672ec64112433c90914810df6171837d0d260f2c43388a50f81219e27883cb0aa21a4c171933510ce11bcc02934d20fe0b9416d8abb23b54d362a8846f1fb61194ae185ad2f0606d2452c8a5050d4cd6349837d05c6219c23783cb09a60a1c452962a90cf1a4c14383cb10ce0df417188a50f813fd66828d4506ea3232651cca3050d219e43382e3167e3fd21e3c3c72e6a2f02433c3cb05c60df4349828710ce22949b1919107ea1cec3ad82450bd21b6c00697c52a224cd2433c693050e0df41728011284a1d8c3b085e90efa219c4a64ff5b00a1a4c1e5818b05ca1a147fa84f514c93fd681590211e5e3fd42e88031174301642fa934c914b300496647ff856a589a1bec693114a0f2c2a884f1300a0b941be87ff018a031c32e8a988fff11bc7ed8e3b0e190df61e58693114a154427882e30ffe0b945d082db07fe476c2378abb2a7e0df40104abba7b60dbc55d80c117552e861e58693300a22942a884f105c611bc7ed846508ce16dc00a82db07fe0a6c5d048a58d2660143ff84f505ca29941718a37114a0ffc81a902ea3b7476c57755bd855e595a452c3ff11491ffec02869307960b9434282e305b6568cade855109ea299427884d308ca119c2db801507fe0a6c3ff55bd94c256f2b15c55109e2570c0da52cda59a1d8ab12c2e3167d586610e90cd016224cab00d60103ed584e5708aaf06ea2b22aeccab719020dbc63355c589ca246aac3c9c3043a246c07a8026aa7b02bc01353d5999a34141b78d449df33be49e44c639a0a34f456b8d451a7e15f46464b3f967e2adc631836f18f5495696392548fdf561c3f751f1ad1245ca8c0c1a722ab5b3c9ea5053826256ba532ca6520a5008e38285cf00452d8e5be8b5906ea2ce2452d02f1fee40dca9e8f3087971a4c172801123020f2c237828709e21a445b188a4a0ff1c349538e3b247d2d8e207986b0dea54fca0d87230c1617a44a897c0914b1a4c1e5918122aa0a1c2a7869109e20b6c171846f05ca22947ed923f0562008486890cb20fe10341d6878709324d9c1ff81f3009a059c85e8c88914b153c8b08465001616b493f43cba30245541e5869305c60a1c27884f50d22153c5b1870d1c7610ac5a186f52f9e1c8c2f488a4a30345541e5869305c6460423784f123e22cf4a9f93a19fb6132c2649830a6331034a6393ce9c77119423385b71c7547c6237929f1275476e0608be4a3030b8c1e584f51a1d455634982e505c60a1c0248af901a638fc06880a922aa4caca8f81670b621c8c52981f50dea4d9c98c51618a9e119a8aac2e322aa11bc1e5929f167945561e5869309ea0b8c1438d0f1686547c52d4b6396c234141b98c8c903b1574b218b6287970f2c349881d08de134c278854f08ce119400585ad3115207640e95a30d260b941438049105b0344056917c903b1a4c1e582e50d0a207417195bd05b613c427a8d3b20a62b5c5b08d051862167c07082250806153c69f8171105a201c40587cb041e066c0db93a0903b1a4c1e582e50d0a02ec27a8ad716c208942788d3b01c204243db883b05c60a1c6828af90d8e10546a383c322aa3004c2d47e1aa3e0a1a1e5c6930d0a0a1c16d961308de13c41e58a612b460ac48b084d3241e5762269d5c509a61f821e5c2e50d0a034c0248af901a202a405380ad230245f41e587ff03de547c40e43cb88de02748ed8f8f146a0f2a40ed1f12a5620747cd847723e9584e34982db05c6584c27a84f12b460b9434295bd1a0a30c456b8d451a761e44114841d01be19b441a930b05520afab09c69305b60a1c17182e50176012406880ad09ea24a68be82e51a0a30c456b8d450f2224a240ec52b0ea22072591c2e500222c8ab05ccdd06da34b22b4c5410ad1580693191f6a9b3005c07e8fce998324bc1529656968753645a18b5306d23302affc67325b53bbe9a88eee9ef31d6424c467385ca004433886731ef13a9e06880151d4d298e5318ac8abef4c7c9f14747876a1d1aab2c6f12ac957ae153892ea4530b94342922922c1576e1588a60a2ab0a9c8aa5161a39e47147c6847722c14fce74a92fc9f5b13247d64d0f9a1e5b849f98ab6903b207447149819302558a7a1cf4b21463d0c85652759bea49d4ace53e5a7ca3cba5e4cae106f229e2481c903174e2c3c1b88bc897432e8451d4d0fadfe343aaded5bd205557168ed83cb1f1d1ffe3ff95c5054e3e3423b91ceabb3298493b95d1855257168c284771ee94ebe3498286925324a49d795d68173085c05c55bd9e5e40840188ff50bea40ac5199020ab47568c26484c520514b363ad873b07e947a60fc91d598021d8a8bfd035205e132c8fe517da3aa13148f45155a30a45fc8aa952b2ced45868e78f8d238a4584018967688a710ec2298a32903b4b3440e50f1a1e245f2adbcb6d27c62c92914d7132fea48a2039c21300e54d369a68616a3ab476425f91d4ab6b5b3c06755a3a3b2132c81055a19f360cdc7a255938d521452412c00b08d50e061c0882504855626ac480c7018a2a4aac4cbdd01822b9a3a3c6470e8d5616b7d902aaa7f5f34a9f55799f9e0c2aabbc7592aeb423c3c35179854645e24cbc1ef0fae265aab2c77b0dde4df2aabd0d10f0d43e687c82a91fd1)))) (q (q (ReplayFast.packedGroup 6 0x27328cfd125233e0c4c8e65497a92e597492c840d28355a36b46895f03b65a42b4cd68d216d5a4618f9012ad1b449418f919e99f30f5c67c568b81721d5a09fc979027d5a1e19a956724b12c761398b1ca92f525c19a54578906515aa19c379286519f61f6934288bf19f422f53cb8f1a5eea4bfc0fb12fd0b4e32182d293e302d44f84a1f8476287a506c01105ca2832525c01105ca292a9b9c2212795264e2128992a49b465c92651c783da4dca58ed1911639464e8e391928e5716143954969808e25a2350c5e10d41080e1e28202936702b44d9567f8816573ab34c6630cca229ab31c0e12901597ea88837ca4c7498c7e181f893df27bc2d89358acbb0cd45a59258a0c33f4c830852920b1596e1738bb384ae0b525cac3e5172a0f345d95655892a5ceab29c25313995946134964faa6a0b9ab20d5110f0d33ae1ec83cd07ce33aab1fc1312c7d477692e91dcac7f2d2c3578306ac6702e41af562ba5420b9a1bec37d0f0d589607d82e6a68b1ac428a851b2c720b2409b413986160c2409c9344ac0f094c1734eb5972a3ad463755eb84d258e2543c0c5150d0b4e1699688abb30b3417355ad808e38fc0b3541987121f02993d567169605eca524a3d84a6590a514d7c710850cd619a9327147a28a48354a3d86520c9c83c4335947a506488e833520d14546194832522a244d42638feea64f0cac192832d21753d9e7b39326ab0f5a44143542b809a573a9f3cfcf060d36ae6d584ff1b510ea69db83a9208d4ebeb0e81f29b0f15fc6c349efa0e2071c4f75357870e0e5a9a6c1eb2621488e29792229f5f003cb2049159f5e245489a85cf22654cd64ae856d8a8615042b65329869e0eac3c35309a15e0cdc900529b881a0c1a4c7c067090656fa1fcc3f9081a263a7ffd5ad1ffd49be4e19130a41313ccb034f858a5610625e9c4711f09263e10e898f0f0d2f46900920908e63ea2035c0af00d603f22bdc57b179a34f42bf8d408af715ec6a9858317a115ee2bd858917a542f695295cf217a05a2928c33d072d493e018803b1e81490e0998568a45b523436d51fda6ae47f2914cc8119d20f3c5e249efa6b241c42dc89eea44714ac85751f7842607c28fac40b081a2ef207cc0f501f147c67e79748a08341047e58523207d117e22f86f892c3258472a496d801a25b2357c6af294547a6184831ca3b72e7464d8583195d1ab639c86aca0ff4dac83f94bb08ee43740ecc1d920bd3ede38792249f5f24542ee85d324693bbe7d78eef1f6d458e183968506123f3c27396a8a26315548b04f6b83ba077c7b550ef8d524d6283fcfa523fa11dc90a5077ad6651e27d9d24f1f653edebe591349f6748b4290923497eb161c2c4857b17e9295e52b91fe9f5f4544be491309f57494491885252495224644892169ecf3edc7d585211f5d3406bcb8d2f078a34027a6c1c70ae53bbe295851f2299223e204888e9d3f030c0834e9ba0ee0cd48a94d39a5365c624d6d3090615257e892906b03b63f824a3c645260d24a64af81b4920b13142658f32905b300414347e1865e0f2e7d99243244611d491a437d8c8e0ed4482974882fb05f42ac83ca82fb0df40be984707961a4c1728011105a05740af87e1050e0b6ca0b8c010b5a24a43ad81eb0efe1ce486881a7148246bc386855109ea318cac3923e92531a4c1be817d105a1f848f482868fc307bc3f08762905b0df41e5936303e60f2c1be81b502ee46449b193ed25221f040be98470d260b94008882d050e0124995951f128e16c405694090a3a3d32416c2e500220f2c1be81b502ee46449b193ed25221f040be9847275e0124995951f15f2251c2d8942b015a3bbc41683c30eb645f43928d1519ee335c6b98d7915ce326c1148791040520b61be817d308e1a4c937922882fb0f2c1be8929105a11bc34982e3135a07ac0f783f7081a0a1c16d94170b5a16c40be90c10d2234e49b783a7247d34e637f9557247d05f649489ad0d260f2c1be815d02be0b8c0f58287282e16bc2d682db07ee10340f7882d08de0b94008817d2b0e47c491f49ad87960df4494815f105a11bc34982e5002226b414394170b5a069c69c84f103ee498c23291f69a7315441e549ad935a0b8c1be83cb1252057c0ae882d0d260b940f4828705b64cac2d685af0b6255f40d38d39081e289269cc1a708de0b940088abb1a72561c6d9809d14d60a9c74f851f1d3526b617183cb06fa24a4416846f0d26134c0d389ad03d60fdc20694a5138613942a88466935b1a4c41689ad14c20f2c494837d02be0ac491449ad8d2620b426983cb08de0a1c99585ad0aa243ba494c82d07960df434982e500224d8c9f69191036a1f049488177125226b40f982e307ee0a1c0248af92656547c4a385b1015a4f9c994877d123e3d364ae8abb957657641ba836719b926b61e5837d08de06d434982e5135a0a1c57c932b0b5a587c69cd5eb004124a61e5882d08de1a4c0da919126c64fb494884d309e2570a416c37d07960b9449486d9105a13d46ab8d3905c63fd4b0980c520c213148224d3982be057417281e925be034421080a713b22cfa416c37d079624a40af869303160b9469c882d2b4534e636c8ee723ba47d48b18f9b0b9a00c402c95ee92530f2c3e0892909ea5892494c2e500220f2c1be81b526c607cc05d869309ea0b8c1438049128e) (q (ReplayFast.packedGroup 6 0x29040e181cd10593036044834702be069c0d8896709ee0b64b90811505c2300452094a5050e25e49fe82590ab24e224b3c347034e06c4044815d02be13dc16c9721011e5294acf93fd09e6259cbe69209210a0a1a4b3c089031603fcb90960104c6259a604c5ad13590d1e1a3899701110d1e1ca8089068e265e9b181f2868f02240fc941905b206ac27b8089022a09d4a52821d22e64f9c1a38089038e070407f8443008a5a842d685b10a3648244cb8c0905ca59d487f96e32df5265e91c8fb52496452486b91b9063e13a21a3c115283202240d594a5071e4e7c10e827504d20b6404481c7022a4f9c27b82e501fe15442799731068e5e943ac904f18190d1e2a88073068e607c6564969932e25a496f93ea80f721ac7a7853100f5260e4c1846aa72f1194b73860513d54ade2dc961d298126c68ba89b0873b0cfc1ce525b89be15ba916c4eb0adf02d42b7892c93d702cc496864713d5467604f84a8a337466c7c08473233932b64ae9175192232b46338c071c6a329a044c0930111464677192c4a30712249fc5119a91a317a044c11b011140d649683b724e9384e66b8d7906de3452652d4e9256d328e09b96f694d714b46524925a396474429291c4888f0a1c0e6c23700e2009a0e4d183054a4462077c5e7088d02260e482e5022a022407784930aa213cc2ac92a72136073474491910e1a3bac81a940b12b90b461578e62839b0b944e082d905320a6c20680b3148103be04484f3254e15642ab81c90aa204540e6939d0e1a03bc60081a705ca0b6414382472a5e0b444928a4127fa45cc05983b705361d842d786d481df0b9481a82e505c20b646518263259a01341ff80ef081a4814535895881df069c52093fd13ca0edcbd280ee9947069c143952f05a25f3452090ef27fa45cc7d58f6707661d8c7be92591bf5073617081cc981b257481a41cd839246442ac84f30112045417282d9039a523465181b502f246443e089ad2d7e53fc39d92c8839b0b942798e13254e15642ab8551039a17ac3868c0d206907360da87c1050e53fcb74925b0399384e8c893630f824a9c2ac85570aa2434482382870bd61c3481a8e13181940d669e8d691aee35ccbbf8d789df3476421790a89c2717a49164c0d836a46444ae81772ded27960d38239254629044f293fc8b7b0ac47ae408983920b942a884f30aae156404481cf0b7a270484d8e8905c209e41368c0d0bc24e5c77c96d3243e5d9c80193d51c264632606c55705ca4b341fdd6d312b102261fd81c9022a0b8416c82e50ab213cc0448c010bd24644916408985ca155c2ac9499050e022436c4a49816a12ca4d6c24701c61f049b1918e8113154412380e3112a155cb50981f09e6062c07f96ff135a2904ba297672006022438683f527064e9a4d6c24701c61f049b189ad231e05ac60649ada06a06d21fdc2e50aae15640e482d905c213cc2a8811503160fecbb88a492e024b3417289acae03155c8429208949303fc1438f3712cf48fc52443fb8aa206d48c881772b865bdc1fd85eb12ce26b691f895892cf1d6c3b1873513590fee0da817923224d8c3e09499050e5afc8c7877b0b5a110c0298967279e4c640b583fb20052926524974500625d9a524c9152e8a5d9c77b89af14921964044456f8ade12d2b7fd7452ece11dc77b56fb9a7a19646aa56f79dd65aa486656e59aaa195c6ac490d8b5a24329f0c96f1ef126b63e09363135a1ca29b4c7392cc140d6029896698135d1477b89af09d243e23e2c0b307661f14a8541c9839209d40d881ab2f0e0b6408a96e5072a0e3c1c484f70aa213cc0d882e518121b6499d81cd2af2103404e8a6b206a4f82604d4430ec2114439b873b26d2400a0e6c763063a4cec80192a70e1a302464641398d4e04e20e4c38f07ea04542068451039207341ff873b04ea06c40d582d92dca014c134855709e61544bd280ef004e0d1c3ad56e5871e1224b7296e988864a3c2d7800d0536400aabccfcf2af15b961ff83f50e761224b50875aadc70a9487c852124f15b86a4d8ddf273d4e2690f96d3167d1aae1c2936f27921aac9c48420a46b175c2e685d524695b7e1d993e6a677334499d54f9a9f2447a66fc3d907ca2efa634c36706ea337a4ffc9ff18d154e60189538aaf355e4b5489f28aef137c2bb56d3ae8a5d9c23989ae9e170cbc78542a3acae24bc1518fdaa987134cb2b832d07955106a2097d7298528a6bb38ef72e8a26bc51488f4ad973cdc16a95352dcd1e7e2ed879e9d6b3ad482184c520bd3ad626584c924612e565ca8eb4acf73bdcba28475135d4d0679b82869d970e9c765967aa2f317342ea91528e83531c9a0829d0e8215c280cd01922f22782387c6130e1d30261728ab72e6e184c604500d85623fb277bd00d1ded23e647c8cd8ad83070c9348f6d28b901ee191807aa3130a948c4488f844a223aa33c18921e5434e26284bb21a5250e4a18fc113ea3ff299dd46726755af6a818632a3d30fdc8f4413f8022009c09f80cca5374d244748ae493e74a6c4f956b7808e2892b59c9330ae55ac60f58160ad4f029c07e4bfb81822feab51c3e512bd5a7637d981480e7014cae081f300e626ea97ac34f25e956a6ad48b0ead23148c8eb565d92da12ca009c01312ee6052b19d35b04c13ece37a9632859f0b3c5454fab9f663eaa504c2d51412) (ReplayFast.packedGroup 6 0x13ea775c17d2c9e13ea6efc15d035e057c2498eeb02fa2704bc08ddf12e91f960f783f1308e1f929cfc3b1273a4e7c0f7870d03d607bc1f898470fca02242ab815f035e15440ae82871e6e3bacb3d8c628fcb25b4402921f28ee1f9414e539fb08e0ec43b0938f28861cec39b9053273e1544962896d167a0a74878539fa73e02240d389752d6e400a9cfc96d0aba0a7427b95ad20054756b2a855c93df54fc76a43b1846a01341d889ef026660e21d8c04d273a47541f981ef270a1c343bf959f076213c44d5c4f32c490ec69c2877f009a567c1f88c012b36414ca0b85af22ee07bc1f983c3273a050413a821726ce1c8c1af9393022a4e1c27d85570a9a201493b94f7076249744d543b1993634546bb8b6f29560ec29c9c2771dc50b4ea3b82d30f0d4e261738391308d4dde006959ea6971c7ca455341a61e4e9c0f953399c7e07ca989c38f05cd4c26a099340a58308840609338a56f047403d475f8efe1d7a948d54105cd48261419208a51717843c386212629244e97994c728e510a62148912a4d747248e591cd0e0647124c9c76328ee1d6a308c2252e4e20e446c88870f265eb43078611286e51e403b899282f352940bc526383764dda925c68105cd48e638783c0a41309b40be41598d3204940ac43a187424c728dcc1710f9d45d611386e706f24aca883d5770db143ee06f866913093ede1bc8fb6a1af0894040879106f25ec4a6242fb81c24bb417d87b0877720f43dc88712c1204221dbd3fd076e27ac32183baa10b51dcb20504b806a4c4a7ffc36d06e631927dac18f26811206c4090ac817f17f424080be9efb147c4e745e58bca4caa7b3c52d098a10624f2c787069e5a1213fc26704fe05f24bac1a702be057411c8f67002a02bc4ba89e49ecf0a7414d890929493bae04480112a5e495ca9e8a409dc7098c0be4e3595c203045eb46a18e3a124c35042ff86460bfa037c54700dd32d603080fc8df314fc37c4cad9ece3df47d541cda4e219740e649b19e76417c23a904a8e8f3ea49008477243101ee141807b136232b408d82d9196a153c27b84f301123a642338701011203fc5989263005201343a34cb98762350a65ac07b13620e2c65680890a9e3a6408a8c88995b01ec0448164936309d403d811b0112059416c896d13620b8408a839720062334651c29b052e191caf649b189ee13cc04482d905c209a408a839713620e1a60dc64705352cc6935934327f92c7e7798362945f3f245178fe080f70a0c03d49f798ca326464e8e35180916062c08da317d5259e65c9420922b4c2488f446d88d2153423647aba1a2239c3c340d78c02035a037c06f03111bee5989630839b196469b407b839a01ec08d82d904ea13dc27986fb0a9e119c4e1939720051bee27984f7039a01ec08d811504d20b8413a808920060e5c3d589430df611923d5c39712862334ae1836287631e4ca1041cd80f6046c16c811505c209d407f84f709e65abc0e6854f241e119c23295c31ffe5e9477b800b002a005c2d6939f07621ce42e681d325161eaa0e6c4f309ee01ec16c811504d20b8404481cd072d1eaeba280532dfe471cbb3897900aa57c20e6c9b12c721194ae192b71ffd01ee08d82d9022a09a413a807b0f560e2c0e64347a96e4ff4a5b94a4839b0b942799579063a13dc279854f01fe0d1c48a81cc8f5701ec08d82d904d20b8413a87aa919b0d344664943ac72061c466c7c504391eae80191bf09ee02241cb82e50ec61eac90e83e927723b8cb1c47aba406256203dc27505b209a44b3833d0236494c08a80ff09e626c458f9107119a55ecb3a805b010a17343d487ab25061fb4a718943055243fc8df89f722ea306c03d95f093ef13cc27b811505ca27da58fc4f309ee0b944b5967b13ee480a4b5c2e512d527de87d96c52db24b024d8c2e5069a3f3c93383031969259e13a811b05b2045413482e112cd25a63ad83fe8e8f59ec4d78ef70e8e5d124b3c089072e1c0492982e501fe13dc279957912ce25a4901896b991a196464a496981fe494c04483970e020b94279957912ce13dc1a3c54f08864a3c02285cb0b5e16c40068eeb053643e4b3d97452e160d1a4b3d107119a55ecb3a87478be6016c04285cd26951bae37591588b8f2c7c6c586571b110fa6044855c868f26bc77b974509d224da0e6c2e501fe55e46518cac82f3542c1b1410f8a863baa076d41b0e8e1e1a065c75b26ce0fa2064c5f504a1024e74a80ec811757e430c40898236024c044808b042a07da049c08b0efe032410d821908164e7c9c2809301c6091c17281b1050e59544cb808b0efe086c10c840b0eb64e7a064c0890116085406481f101760864c3d82752306026a064c08b0112032404589f70111032605d80cb0192022c10c821b08165b8404440c9848a4a1c04d408b8112259c06583471f6a02244b380c90196043c3eb808b12d5043e4b3808903da05e40878a2a82f302244b381ed1f6a07344b48e890192032c17280ff27da06d44b5929102f208d411d85c72932063c775871d12ba4c5c4d84fb585060732606ccb11966195464d49978e3a5e024b3c1cd12ce022413c82d924d64d0c9fe900292cf022408a939312cd25a624981cc92cf073404980890506265a0e6c09303990d1e0ae8968839b046c27b83472ee202241a3815f02ba303408a89670362))) (q (ReplayFast.packedGroup 6 0x26562aa9623167a45f247cc22902124f4c3db879110762adc195841489ff04b4356875b112a5514109933880e705e415184f7002215542a68557025a49cc9a093550b3201cc30883c307e610ac402850509fe08a420a88f9106a25744138d751aee33dc6b493cd05525dd247cc3c30d6a17a4a8f86db2b821a9c58f867a89ff13fc68d467b8452105441c883511b2209c33d94b311f119ee67d8d85156e51b466d46118ec61d8448685e9129901ce151855509ee00442cc855726aa04b4039842b2b3a07e2215c12d085516662db85af2852281a215d59d16b901ce0bc82d724e60a8c2aa854d0926155c24a84f7025a10ac1e180730a0b2ac45738ae914f6261c565407380e636246bf8d1b194215f46bb407380e613fe68e8b551a2a345ca418c7c80e70f0c402847f08de1e4c8858839110e13fc327807305965952039c3c3100a1044008839704a6576403980bb29365dd40b68a1b1ae235b46b58b6d0a0a184227fc3c3002211fc27f8397293e094c06c867b00e513fe20885992caa487ca4f8255293638fc0c4442b8aaa155c16b8805025a07d49c78213293e588c8784197a1a6430c25f90be82f305e415184f704d226520bcc2a309ee05e43bd819705cd05e615184f7132a0a8c2ab93550a9a13dc096904708160fcc4ce819703f24d7c0fa8763271e10acac987250e6a02ec0db8213223205e427f91e1a4163ece156912c89ff35f427f8fb3188a30745928c4102e21014112966289ff2ac45738ae914f62b0c57584ff02960f3485a4fb3a3c22d3c5ba8fb3166d4786a55888e9afb16742cd8d7ca08f13dc17342a3854613ea7d9c3cd28c93a069a98733193f11dc87e4733855a47ea169c25505cd0a8e09682a3023607e2151c2d304d213ec044873305a60fcc1f8812d193e1d6438f8397081e463408d840f03e6570410981c101d258e408e82d904ea5e948b982a2993f13ec169875b0efe4ada504c9f127e607ca399c4fb02360fcc1f8812d03e6071c8e3873285a70fcc1f8812d05a64b0c0f981c7238e13ec399cced1a0a350c6a0873329260b6461848a185ce1666164828685a70fc4096874903aa327c7d981f3195e3a04169860109a647842f2918d138244549b3875b1e864794ace873927e645f42cc88a10fea27d448dc2a5210d180601f811926225c1c0d48a2485a75f34a9f891b146a270c2d685b90c0218142fe82170226029c16984671a064cac18482870a7e00fc5044e81825a3ecc0f98caf07e6046c7404b17a22a0abc58b4fb383da08541098211193e13ec08e82d922e6487c93b82792ba2298264fcc9f09f53a060088e811bbf1d6c6ef939e9d0300447bc86d30da228ca657c12d0efe3a044e34c9f81120fcc1f8812d195e3ecc10881c70382471c402854f0a2e2574074871506be327c7014fb3825a3eca657c12d07e6022465791c71f67046c0f94caf96de326c1b98d1496bb474c0f94a3392b60b9a501c2e5208e340c0d5817c92a30b9c4a0d2a12a6a1a045ae8f3691372ad46038caf1962205463a47e5821e0872096c12d273a1f9404484f312da12c425987392f4216bc2df875b0a9e1b6a3f2c12d085607ac44d87e507e61a4426f86412bb212bc10e92730a865e823f2c12d0fca49cc92197a091371dfc07194890eb6091c27a873102fa57340d78fae8fcb07ac09687e526ce3de4a1484af09da138452085488fcb1e1c50184e126ee5172215d4cb28861d84a1293f30e6e49a40fb43b1a9ba4d7439a875a870f226c21f412d825a06c43f284f707620e1c1f981eb072e103c08a9370870f4e3c08d84f70362389c17081f7072e56c4134838687631f9427984f70a9e04b40d88e9908ce25041d8939d0e421c7cb08959b140e09a421547e5825a06c44a887e50422085c519854f1d320e2c6eb4a338fca084409681b11f660fcc51983969f6756b40fb4a338fca060ca84812d0706061c1a88fb3042e4e741d88951036207bc386896d0aba11bc249847f210a55b4519959a99732d8465c8d049f671f9409681b109ea5be4775c2e3072d1f9609681b112da1f94775871f28520a74aa98e992a1256b49ce83b10e1a3ecc2ae900307e657ac1cb4fb388fe124c23781b12b5a4e74519d81f0d6a0d940a08ef72ece5d144d7956b0062016c2f98843146657bcaf894450f2e1e3c11296bc9dd704b40d88e992a1225b4ad687e5273a0ec44a880110eb61df439b9053053a1d8c38683f303d6087477584ed0926588c07e85ed163f094c58f4eeb85065d9cba28031262e00442f68a070bde3bdcb7f956b15ae2d84426884504d201dc3d7879b163e08aa4a8c77f0e621d6a3f2c40d2d6e389a3a1c11b2b5904b61d887e50ab225044b693551dd64e7c38a86d312a23ecca2190030e865604ad6812d0221254614e82970b6e190c20889509f671f94775939f0eb24e740f7870d0da21b4c2ac93552aa63a644a085550a9e611c1d894091f6613c4339937d08ce4d6c2154fb3a43e327c6828e032dfe01047d94c9fa74e327c59b8c7319423ffc399949330d6094c60253a786e60d9c5a78b7516e62d14399949330d6094c592539f94a61d6a775c7e50ab2250438e875b1bbf1cdc39a86248fcb4e7c3f28763271e510c9c847e5a73e124cc2383b1273a07bc0f5870d0fca02240af81af02ba00446ef8eeb048e038cacf80f92412) (q (ReplayFast.packedGroup 6 0x13c43bf93670e7228242a7855909ea0e2c13a81790ace519a0bcc75b0d5a1d8c0bc90ff203213fcb7194911a7905e639c83c302f107ee039867b0eb61d8c1f98825050204b417289350e6a1c0c4be856324fa13c43bf93670e722824acd801109ea188413a826906c615440d58f13236a43cc3ad87390e4a1d8c1e181fb02f3264c0bc904f099a59ea0fdd0ff203213fcb718d7919ae33dc68a8d730f2207ec1014363904a19ec3ad807305ca09a43b183f3025a24d439a870326ce13d41cb873306c52096096807305ca24d433d87630eb61cd4381856324fa4d9c1f9898b2b820d7c4ca8277104a01cc27a943f13652656096807305ca24d433d87630eb61cd438193671316158c93e84f10efe1ce450483f309ea1a4c4dd95c106be06d459e899d132a1c347a18d3c93771334be6817c933b134c4cac5eb243d262e096807305ca19ec3b1875b12fa13c43bf93670e7228241f9959b0ac613d42b381ed0c02340c10b8a3527f205f48da895d0e66262c494cabb22fa134c69e4733830e05ec2ae467b8ac624d403984f509e20b9409696a10cf61cccc23899d0e6601cc1728011025a07e49af94430ace5b3c4ca92cb12511cce4dd867b00e613d4b508563126a13c4172812d0e6626763ac89f703e632bc4ce49f7838e471c67d8d851ae234745778c4905165274a298340933b01cc27a96a10ac613c4172812d03e618042b38d03132a05ec50147338ac624d403982e50022166414c890d13760d9427a96a10d6a13c409681f926be510c9c786110ace28944ca939108d200fc2a8899d0e6526ee1718072932727dc646467b80e613d4b50812d132626cca0c867a936701cc172801109ea04b4048808d12f226ec65786008cf7264c2a8807305c613d4b5086b50ac624d427882e5025a26cc33d81f916464d842b394ef2a3e0d9423387328cf701cc17184f10ac6264c2a884f527b60b94096897d2a8a49cc35a89350786318c4fb9241271a19ec41a8ac315d65cfc54f49b380e613c409682e512fa1544aa29273268213d4b5085630e1a159c657899d0eb207b4501499d80e613d4b5084f1025a0b944be85512a8a49cc9a0870d195e00443b0938f24161cdc18c8fb29327264c4cac07305ca159c27a97070aba04b44be96a10ac60044278890d0b3211a4983940930423b54775826102f9264e03984f50aba0b8c09682e512fa5a842b1893509e207e40f995c1042a071c8e393fd01d260844c983970dfa415c76a4993900a4e4c90f473399821cca4bec011001e005c71f89ba8e071c0c71f830c926b1cecb1e4703a75e07e22b1c2db00e505e66478c7b155e26dc6494073825a01cc27984ed02f207e40f995c107e6084c10a81c3038e158c2f596a12b364d9c3ad945d28ee13ac38182e72a6a59443138253104b2cf490f47038a9e110c94785ad1049158e096817903e607040e381c3042a084c0db81f90786389c03984f3002213b4381854f27c2145c9b3899328ba1c3415185628e0704b40bc81f3038e070c03984f300221c0c386859909691c0e096817903e608540fc83f31c4e01cc279801109da1c0c2a88599085649a44a88935042a084cacd933492a32dbc69e8d7915ce435c68a49358eb2254247ccacb184e347468d90fb16a91cce6828ad71a7e52cc6a24703825a05e40f9821303f20fcc713807309e600442768599085649a415182e68ac71d6c4ae87251aee33dc621946515cd0c6648685e914710a8eb6592a082f301cc0bc8caf05464e3c039812d302e26cc0fa821309d613cc9af8a250092509481a81c509da0c64a9a96cb0a9e1544ad882d704d25a0c59e90f0863301cc2798e3f025a0a8cc0b87610e6a146c9c789b303ea4d7c51280492d9e4b2ca12903502f204b40fa81c5271e605c03984ed09e656c4173984727120a0c1c78319287a47846bb8d3d188635e487d8ae686330c6490585610e665a64535851f21690c6649a93530ac6065c3998319212e424c38190988e6732347408f568ac714b439942a380e613cc1f9924b05461d643c3856300e613b40f684f300224f84300812d220e50642ae456380e613b40f682a30eb2158c279801127c24634300951f07e615442a08ed50a920e5c45045638a8a4dd2151c07302f213b427987632b364d9c3ad83f107e632bc93a873927e658ac272949b2cb6587a0bcc4ed27f101ce0398489258601cc0bc83f105461d6c39b842b0efe4d9cacd950107e6122409681f32b8256c427d84cd0112047403d835f243e2d0c744967a89ff43fc1529142854701cc12fc4892d4105e6244812d03f2533c3b14073825a0a8c27b854d02f2104427f927300e64d0412f920b09ee00442aa86111f65097e151812d09ee15340bc841109fe49cc9a080730e1a00442aa84930aae0fc41f98e3f0b3210ac4ca85632b361d6cad7873504be17242f680492ca5158e1f9812d054613dc2a68179082213fc939934100e6065c2ab8563133a23e40708c7f1a42052c5ab4563854613dc2a6855502f2104427f80730d6a25f447c80e10cb2366c65485631b2925f615184f70a9a15540bc841109fe49cc03986b50aae286c32c8af716022c144be8afe94371964540499d955a585c53b48f9854613dc2a6855502f20fcc096841109fe49cc9a080730e1a547c89683c30176065c2ab88f90cb234ac643814b16b5) (ReplayFast.packedGroup 6 0x2d76237828521c215447b190cf08e252848634b57a15a00f42ef843b10864a0c11e869b2e320abc152833506260cf47eb908d182e01525a4c03f2fe92c7e02492dc96030a8457fd50120f10a861508481855e3f5a150caff2106046c2e9802f00b217d415282ad211a291486384772ad6618c421884d108a42b424082a095ff0abc7eb811b054a42345228afba18e29ce26290de938f01cc747497584da420a4b0c53f20b124f65778a7b15963d645744925991a0dcc5b048eb836205940398bfe821f1a9408748679e6e54d4bcd96ca8c63060c1ad45978b2e47748f945978b2e47ac29291d88b2f497429091d681ef505c2d780f702ce165c9c392a28b2f03dc49e94170b5e56040b3897481ef49540f780f7096f09d421040f784ea09dc92a81e92a02059c023826302fa0b9c07b88eb10cd03de600950122ee505c2d8925504ee098c0be82e70c6254d40f7876303d207542d78167008e0d0c4928017138603dc4e689650efa26245a583b919922cf41ea84b715fe165a492c04706863004a80925504ee098c0be863103de1d8c00881670176009c50f8fc328de619c06c83d5124a2d2432b8ccb29aa29cc1b98a84924b1d8c57f89251b4e2beca6a8d2e8b2f47348e591c5232a165c8e4463183d2059c02380a714823f0a2f1c10927ea066a225c843109a2114150d2830f5e112a147c49309f5064e6338c8106da2ce20b3d55501c6091c0b3863105060a142f1817c82cf0b940b382a1138e038c123819304ee26e40be419381c6091c05d8287051e548c05185b103250a3e0d7828e854337d4172868502ce1dfc05d82751d460a040d88ec70eba2584580939d013a054c17a8b1f05423a8258fc5cd01c617d43f6879b0c2e11dc7ab4b019caa0a947494961881a102c675896082cf300408d81671cee1cc614292092911059e207926d02ce2c04398839528861b62398d55505ca56b2147cdf5081e102c5808b3d1d21059e0718247051e038c12380470e620a1c0d781171f5e059a580cdf5042a102c0f7872895ff592c8e8875123992b0e94994e294bb2adc636836f191528e66bd8d7519ee335c1e88d7287ab33ac63c83d507c231ba1dcc1c52c7e0ee250dc17d141354041434a039dee27de4d784712ecd271e3c19853291126ce108821522e504be09796b093470abc1568ff6933b563c19a499b9b8a4fea4cac71b0ab9264e2f295169317007400682931399253e4868468924714c44cd486f89925ab2412c9231e6d204629f818e8fbb0cbc408473d809e4d1a2eec5dd005e54da27fd5132a920d24319886f29c1133623f97cc85570b9c20f82868457177c268814b0d3502fe2fe81331b6614fc28b85b10e7a073c27192aa80ab13fc88780550236262a02ac4ff221e262c115800b007e3e2c02a82ab236d015627f910f129e46ac01e85d900aa1fcc42580bf104a10ea05fc47708e6470c05f91b2855701543f9884b129e46ac27f910f0456011c84f803d2c8e14b48e0422b89fe443caf487dc82a311ec9fc405589fe443c4c58055238613fc887811b273646ac2ef84cd23460a948bd80ab2b1a427cac882832331015627f910f129e46ac17a8055203a05441558f8b099a08ac8d144cd89fe0ab4887422b904a08aa155c11b050200fc27f910f1d66466492c890f2c1e427c763958d014e4af20a8c11b09fe443c237847108ee46cc7c580672e0e13340d9815080ab253c8d584ff221e0154238847723663e2c0338281099a0546487919880ab253c8d584ff221e0aac8d191c1098e264c17a803d02a2457c2fa85d30876210c42292830f364cf41158f8b05024664487836b213e094402a9508845713fc887803d0ba610ec422879b109a1ebc421928302a2457c2fa805930c6538c8cc833d083e08aa4c9c15122be13fc88780ff023a3e2c23b9728929f13fc887894f13170abc80e494f89fe443c08d8a450fbb0a948bd4563808206bcb79415182a209b48e141518ac60b0c8bd84ff221e1f742b182d904d246641358f8b058645ec27f910f02a2427c15087332345054627f910f032a0caca7e8150926b11fc8d345638ac6407427f82af221d158e74784ff0ac624d41349258926b075427f910f0ac6468c49a81e914ba0a848bd493584d63e2c13691c3213e05440ca82692331054627f910f0072174cbb681510fe600143d6808708de11dc9fc91aa91d702240ae92c68ac7158c399c1ef1d1d158e134919904d63e2c13691c309fe443c84f890f0fe61eb44d185632365179604491808ac71824038892308fe11aa27fc4ff2a0246ac399901d104a17948e182750ac64662412c4c523811cce13c91c304ee3e2c1318275233254048d5915f30c6131c8e04563b0c6158a33dc2770ce709d4771462184ea09dc131950102f9158e131915e89ff09dc7c544cda13e10ae08e950887e702d48b64363ab8a526a13fd45d003a46d2101c787093250a44a741fb96c607eca00940283f72adc1bc8c8082f31a9c9939346825b09f413f407383f605e438f807309ea5a849c9807309e204b40bc81fb0a9e0b944be954524e64d0449a86d10e061c7438f8673308e1c5427a96a10ab2271c4758f7903f24d7c2b3959d06be119cb8382db23c2264c87893c1168505e603982db00e61d6c3b183f303f60b94008861f273e0a0409689350e6a1c0c39b842b12fa)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x53bc1538dc88737174407182b11b2a374a124c24905620abc72a424982a6026c0b382ad1c0108660c88ed904320ab4735421983223b6433d948902360ac470b41f788e2396c033950883bf09240b3809a832309e42538b5d073a0a0c7298401032219bc249909b1caa038c10c840d042a103c208840b03ee399c0ef890301125e1ca918e51067e2ea45d78ba515122e145d8839b263a200cbcc44a7873a064472a866f042a1c740fb875f23e910061ce827902a50e760c8866f01c61034207840b047a0abc1248e1b1c02028c6fe8321050636c46ff42d18d4a36ca0c8c66f013a0a14398828316ba09e407f81911be2370472980e300b21034207841109923934b568297053211bc2398015003a270472d8ecb0e021c744d28e511cde0e7416841918e6203fc13c8283050a19bc157954d013a038c20084110492386c6ff80a31b7237f419685dd25d20a9419f81910fd611bc6fc954b1bda381c42784bb0c76001c253920e8cdf02ec0b38279013518e629f9544874b1c14a8942ff855a0a9c83242b9997205145e640578baa1a64016879f12464bbc3a7874b1086015c422420f815a137406798170961039626e9306814310f4422879b109222fc36585a72679015e45188d5043e203c17f81b912e21a6409282330a6200ec21180e5074a18f445380570fc617c4483405780ae02843ca40e58dd2101c0b78125046600ec211882b105e20a440f88d9041e22f48b7964d01ca17c43438639057219ba6fac4772ced07660ec81dd03b640da0ecc1d9242932960938ca49b8b00cc016803b1e651f8e3f188e12c991e7e3cf80d4922f109448b4d9b90961964ab54d9580b200c423b8a2d0cb257c21a3d1f7068d34e694e82ad231129deb5a8a768b7b16f47944ceb8cd20b0266dcded000a0942654c94d0ec131e66548c78999702c407c84b2995332a46378445209a52bc79e805b09125a84022928f0886418c82d800d001e16bc2d8833709664d4482f84cf0a6a27d43f587f10f2e22fc22e85a711f532be4e58ef699534e747ea4c6f98de130c25d84bf2462460c82f4c9398de12ec25f92312a02453a647c11b01ed31e6a808fec98df31bc82a84cb248d31be8c19227098a491a539c78114e526ce10989b28bcb059c2f24c6d8ba25bf2151c57f24c5086e07d82a28127086c0494c6782ce5ada4eac16713a9305e60d93d096c7059c95f4b5d850a48225abc3ef28292c06219904a859f01a416740cd808e033457fc16725a1114e2e684528a931e0c2a44afb881e4d122b4c569219929de205955694e71e0c84749b982ce45524cfcd392ac525d639c875a916b4fec14d4811808e07bcada478b8f1e1e2c6b3469d843e08841118a768ce7418433980950a464172339c5210a5e3f42326d7510c9a41e4291914c8c9b148429790728c5f4c2c15d4491986247bc6a1448b8b72267a240c2a5230d0a8601f81172fe9025624590c714e6025209fc04929e5025604a90790c5e122c863813f1ea60a44870809504f241e2148c0590062175cab584770bea210cb3b95f109a251149418689044a4abca71428f88e6288434e88da812b04fc7a9848b218e175c04a846f092611fcae990e1219e21142f98c1700b61e6c34d9529215a0ddc2684095812a0abc08d8fd6812b1204248848b218e04fc7a982ad21760a94846869b012a438415082c30ce653bc57d90ac812b124424590c7054a42340559511055a42ec485828f21aa0254723829105064aa48678b571382224c8414491851e435424590c7027e3d4c23b847321c2433c1578fd70523025486f85fd2c3e122c8638e47054a0ab484690bb0156242ca8892ab0b5e4e1cace949b074e53ec02a88110522436a147c13f1ea6122c8638095092243843268473219e1374147464d8916431cae988430f2e04fc7a9849121c2025427d84cf09ba433cab1897489230a8415289cb211904fe3268fd7023200fc5b18281092a19347eb8119007e004486f848b050a09dc2f69079218e391c24890cf00ce5c1c0d496cf004e04fc5ae84e5026e3f3c86d829100a904fe01f827720f2122c8638e470d360a9419a947f211a04fca4d449184ee41e414290e10916431c2388b57092118be1319082891718bc2458e890c5f18bca578f528c5f18bc7eb82af15fd18be4dc90e10ce601d414384890c5d19ce13a8269054241e2317d2b50bd616bc83c8893054a423204ac095116a19cc83c8481116a025490490e11ea619cc83c82a104d242b4863847705b618bc84691bf29de435425d869b066a2bee18983a700a918be45a80950ce618ba45ac0951ea622d47eb82af20f209e457d48b5916a42341728a4495f743841318b00916b0a9457f409584ee41e424080950c7f0b942b34095812a18fc86788b504ee41e49fc84808c7f19347eb848315f618fc9fc90c68c7f0b94723864d1fae00fc31f846f2e0e06a41728a248c7f09dc83c828521c21a1431f464d84ee193257dd43f15f522d613b9079218e00f414290e10ba61a1423896fd116222d445b928310961fd4a1888c704d60a0484190ad2e320c4c19e805525e6257260bc269054118fe978849184d6420a09fc067058a4e1ca7785b7074e18fc09f4095812a12448634095812a11bc13b9079055e3f5c01f8c17050209ac8418b57090e433a60bc4c909763f5c5b1d7f521a9) (q (ReplayFast.packedGroup 6 0x1ce44ba95cb0bc24aaa3ebd76700b613423dfcbd719e6358c57091ef18791e7e00f96a90d511e16189832b213a424c23890948f070c4c195909c8eff0cb404a475f803e499c00e94d88e9f2abc64a8b9918e247bc601474ba5ae55aa398c0c117a91be654e80c117111b2e56d8d5519de354c40a8c348d7708949fb43bb8452199c07083bb07811a7600f8e9901fa3f0a207c2e10706103c63280730d3a2eaa207c073071e103c59b8b130d3b0f941c7816507c61a1a207c38f0722103c55b80730d3a2f92207c40f19420e3c039869d0df1103e36586bb081d1be63658be30d762e6a365c225043e01cc547440f82de2ac41c7836500e62e6c0698c9b02ca103c06089c50f8e09d416b930b1f7e3014152931c8d771ba40b7878f27ba01cc1c78bdd0d3b05941f281450d0f107c04d466f86f25bd2315c22104462d540448aca88b72cdc1b38b44885b3ffc701442b803e288a208c1d502ca0f8c77386d901290f8e0ea840f16de0f8c59b440f828a051c64d440b801e0c0491743b18eb61ce41d8439d803e11fcaf084dd0622251c51a854512590c4626e8e3a853f007c29f8894845b1a9462f420f83620d0a04dc20f20d6026c1578fc88137083c835809b215e0c441528a452111083e107809b091242ba107c09b0bd642ba04dc22d1e8e09ac1168f4704ee41f4835809b041e42c414f90b908220bb62fb805f007a08bc2eb84232ba64bc4200869b1086193c15287972506229c459845b14425c6489d836b05de05d441095c8841f08b47a3839d045a3d1c04d906b007a41f42eb8311055e3f2401f828121420bb421d84bb041e42ca176c01f045a3d1c2418067055e3f242fa803d109a21143fa879b05da0bd499e8095054a0c4c3809089129e4244bf484e51f9d0a7e116829e813708b47a3809b073b0a1485c409ba0d6026c1529088813708b47a384712162263c237860d0502428485b839d2bbe54fc7b186f90842153c2a890b50a3e026a1cec01f00ce11bc18887d709ca0abc7e4803f01565c1ca068a2a845b08b4835842b0816103c7e484c9045a0e74835440f845a41ac216822d20d609e485c826320fa51ec207442dac1a10b2205c40b217110b609f90b2881708b413c906a845b102c85c862b08ee08f434d82a521120abc7e480ab2a2208b483e82c31126306c00f85bf0b5e09a419a84990db508b6ab588450f36210c23b822d0bae108c97885f5052210b432786ba8c570a94844840b217211dc2eb84bb0cb242cc4e591bf0ffe41f2253c01f2721102e208823d0bae10cc34982830926428485b840b0bc21c74136863520fa17f402c90b108e6574c34d84d110860da4c344411898a42da207c27521410c4618890af023a3d1c208842b02363f2407f840e885711dc13c90b88823046c7e482af20d50c4608d8fc9055e0c42207c26320fa0164437440dac8a31b2205d0af20d6025419a922308310e7613a82632142618c83e4311aa0241aa14fc2851e8d092603980d280f7007c03d421994ca022458880c716c1085666f8c7b07be2e620fbc1f705620abc89441f79fde0ab481c41df803e22d20c8c32506220c9c8334155844a18ac3e74153803e3f3a071c5f51585028e046809113bd026e04d9559168e0dbc5ac409bac162df200fc0e3048e028c0a98155050e007c04d943e82ab026c2f5801e82a709d40a9815482cf39e4ad5415582aa026c947801e82ab007c04d800d081a104422185af053e1e1400f804f00961dfc10a8783081607cc4f1900282a7026cb50801e8147007c04d8e88813b06540ed81548137122400f40978d3a5c3cad4408b835e0bf2041c08d0122009a00fc1910106007c6f282770116026c0b38e168117007c0c880831bca09dc253401f8106022c00f82811b820abc00f808b0106026c0b382811b71007e045801f073a022c00f82af1ca5007e04580a3043202241248097013a007ca4440a38136059c051401f8112062c15780370d0a038c264967708e207dc72d8e1f2a761f747378e491ca20cfc18a801f09e23d8a051c1df02a6028c1968e1a803f14d429f8e631c621a7c3df801e8147038c2fa809d0146077c0a9809b007a231c0b387eb1c3637f4941833f19b508660c8808b01c6091c10c828688031744a2342fd9d32542210cc191081e102c59e919703be02ec10c8e731d3210aa045c08304320644207840b04ee09d433d8dcf291202243658b3d1ce6547c8cb408383220274071840f0816016417e82750cf6522407f80890cde02ec04185d108ee022caf88701167a517a041d489011203fc13a80e31d8610043658e4301061a1c3d78eb1109a392495d8f228d97103c2058c01232e2cf2343c0e3067e103c0ca8315165d19be17e867b2912064404e866f0236385a337c08901fe09d4071840f0816022c3808b3d023637fa17ec09d00620644071840f081654b433780a303be054c04d81671c2e386c6fe847706420bf49738cb71d9e37fa337c19101c6027403a8247081e102c253866f01fe02240458701072e0a1a337c09d032254b410c84a70cde01d4071824708220aaa337c0e308ee00c43428df5018a28b2253c2af1cd510062638f1a873b026c0b38dfe873712547d742498322382a045c059006217442fa84770115086610c824904ee19eca4480ff013a0e6c2e880e3081a10446ca8db91ba6) (ReplayFast.packedGroup 6 0x5f41e88b1d25920b8c4ae892885bb05740448213042e29540f98e2702ba295410981f3042e155cc13808909f615442b984630436156403982dd0cee180471f8a25036a012436c83f712ba17145c6915b0b9337944f94463925a33bc27384fb0cee118a2b9c15d0aa202240e3968f0f9a17240d58451118e15cc4be8c708ae715cc27096b28b930574b4787cd0aae071cc13821b0aa201cc04486011c7e31c4a6387c10b911f363be95e1277d17260448e3f060e156436c85570aea15cc4ae8947027e13c436c96e522b63032231d7332cf2145a1e8c9ad02f90b7e3e68465116a0714992421b8aae154410d821309ca1f3210dc5570aa20c440ae807301120f4410e81f3146a270c0fa845116ba05dc27884e3121631c410d857305be32da1e8c5570aa201cc0e281c707a2119499288b487a3057410885570aa201cc0e281c7196e019c0da836500164a3c49683110ab213c42318e8512ba0f440af891114710f462ab800b251e1c341c483d088c7155c2a88073038a071c65b846309c613c40ae821100ce06d41b2800b251e24b41888f370ab2022400889090b922df4414895d16560f443868a3887a31544496855700164a3c0ae895d06ca1564039808917fa2af451c920b071e0f44a438d01156e48e4658490989c6057410885570aa201cc0e281c7196e019c0da85590b624c8c1c48c8882bf155c2ac8089154105762ab85510ab2022400881af0362057cbb8815d0426071c4bc892d12123cdc0be8f3703d610840e381c503d201cc36c831109f6138c68186310e1a3b9c902926b242e484c900851f1c2524260d8815d03d6108404481c503d2155cbb881af0aa2156403986710e1a05740e380890ab215440d7815f002225e410989651bb919c636c8ee718c648145e8415d983e15442ab89bb0b6e2b0c0af815d14822424044801101f25dc40d881af034e156403984fb02fa19c44f18cb9185526ee04480110aa205740af8a411996307c48480f90aae5dc40d881af034e156403984fb02fa26ec4f18c2b931e1b64349870d1dce0f2c6314c1f82ba057c0448011148203e42ab8e80980f08a4bc54b8d993619746594b299a7634146a38ad701c21e341f093d2885702240088091011a10aa550cd3d1a2a35e46bb923915cd0f461e88c808f9b270c23343d19a5e349c6948ce907a233120cfce931652067c3e68e6b18551f366298e931652067c6038365186a611c5c6814502ca39cc55083e501360fbc60f81b9258202043e64c3585c6315432b8c508f9b155461a419f8f9a3a446298e93165239cc550822501c230d4040819f1d291f366268c431d262ca47398aa118a613b461a80810a9e313c8dc87cd0f6e616274ac54f189d3a4e2ac8c5398a63a4627a8e9118a1314e7398e9318a63a0617184fa98a73a4c6298c2b18861e447398aa1045231340708e81083a20f43dc80c5021121f64e1887c9d273a442788c509d2319646214e8186ea301a73cc49b277139ce16c8e72947328e464d4e7398860b9432c8c509cdf1e1c39c8ba89cd70dcc6034e6799623ef46d24e6393463f624f2c3a713c9182ea12860b1951396e16582e69cab0c4c196805490b3216415482af20c919fe33f82e69ca745240ed90728fb340143ec80951ca30c7c02a47d986421f625d9c07302c919fe33f8bb287474bec1d181b917d53936bb6802f2a3939267189476994f2ad46588c812eea329a408c3e5028a026a00fc01f1021043e00f810e9c8f007c7e1499b803e266a721c01f22d902fe00f80be9c77007c9a64993803e264a1b1c01f06c50fce00f83f2876f007c1db4e31803e4fea713c01f21e50c6600f83189c3f007c8834203803e080a70dc01f24dd385e00f925e9c17007c9454601803e180213fc01f04fd250600f89409c0f007c8424b31803e2cc21a3c01f068d1eae00f87aa8d43007c35043a9803e0ea24f2c01f13c9260e00f8982919b007c4664943803e250a700c01f223137fe00f95749bfb007cb6f47c5803e1f126fcc01f2af137c600f942a81db007c0764ded803e4f9a6f2c01f2651377600f96c09baf007c7534dd3803e597a1bec01f06f915b600f856c9b9f007cada4dc9803e43ba6e0c01f217936e600f91f09b63007c8b14569803e15a2681c01f20a533ce00f8f7899df007cac94cdb803e4fca65cc01f2c31289600f8a24996f007ca5c4c89803e54ca638c01f2199317e00f950a981f007ca2e4c03803e37725fec01f29352ec600f9454975f007c74a4ba9803e4f3a5d2c01f29192e1600f917296fb007c98a4a43803e290a5aec01f26e928d600f8a34968b007c9bd4b2f803e4632561c01f21812a2600f8c889483007c5204a2b803e28aa522c01f181d28b600f8f1e9447007c5fe49e3803e495a4e9c01f13a5044600f81108d47007c351491f803e247a4e1c01f1385126600f8498938b007cb4249a5803e57ea4c7c01f1a0525c600f8dd692af007c9544451803e11424a7c01f27f924b600f9730920f007cad748d5803e5e4a463c01f2d9d1aa600f86a8917b007cbe248b5803e5e92451c01f231d225600f945890df007cae7482f803e4cb2415c01f112920a600f941a826f007c09b4821803e255a401c01f26211c4e00f87128fff007c9514787803e1e1a10ec01f04391f9600f8f508fc7007c3f247dd8fba24644ba47dd803e))) (q (ReplayFast.packedGroup 6 0xe1c089827b00622a8406a827d008e0bc4bfa8f0884fb044c13d803101ca0e7413e8abd10ea164cbf680e5070e3c44178847994ee3c2213ec11304f600c407285db00ea03543f5884311ea10f4237847313ea11e42c988971e3a0bc4136827d0fc63c2244bc27b022600c459547e382fa37a22c9c0e5070e3bfa23cc0e5070e39a21cec0e5070e3902089c0d5017e03942cd8e051dda1d4408988970739044e05f8e0501ca3bb43a880d50b36044c1ced4fd0b25044e0728eed0fc63b9405f8e0501aa227c468839d01ee11e40f78112873b03943cb8eed0fc63b943a8827b0b3e166c719839d1dc213746c789751b210e762cf859d00b60d2422e8ef10b4e23ec19b832f1cb209f475c427b81aa02fc072827b1c0a3bb46ec839d0fc62d2477247e3897e5f621cec27b1bb23bb405f8e0501aa039429785211c661f8c774427b81aa03941ce827b0a5614944be8de31e221f8ea84856300c3018c0308afe84f70e7406a80e504f6378c3f18e4101ee39a401e82f11e1211e40f787631dae1d4c1998cb28fc7035401d82f116923c2213dc0e504f600ec1c3427b873a03540728c0d0fc62cac01e8c1f01ee36fc24a827b098a2e3471695a7112e22643828e3d109e1e6ca6487bd1c6e28e471c4b2b870e03923f1c0e516561f8a606c0d5181a09e460fc0e51c42370c5c695092a8e225c0338e4b0f2e165472e4c0d81ca2cae01e83868fc7391407b8e6c873b039405f8e151b76131429595a72fca2a8444b803b007a1e5c6f982651bee1654a7240d581aa046c05f87e281ab02fc06a8b2a82275ffc72c40d5817e039406a852b0236385206ac03101ca2a841788113070e3c241ce8eff08e625e496b80d4870f176c1c34b8d898a5f92595c11b1c092af6239897925ae248a550c0e50bb602fc70a8387898a0e1cbf2443f898a378a052c0ad01560292178c7bd10b6591a05fc0e50baa02fc55e803709924ccc21f8849113a2cac78880bf157a039417880370baa132421f8849113a2cac421879715423c241578a391dfe39a44bc85951bc609947434abd971a307c17885eb18562af405f80e50ea2132c15782a9181a393a615c2af1cc1307e5c68ee5017e0394776875109960aa474b8c0d888225d46bd4b8d817e0394261859f02ae218444e97e505e23bb4261859f02ae218444e97e5055e17ac73445958b3e1674b2440bf971a165407285d505e23bb44be803709924ccc78880bf1bc609dc55e40bf899202fc01b891d08763c244218a390f2e25e477f40bf88e611dc77f8f1d0d2602fa5c6c2f10bd6165455ec2af1cd11656072852b0a4214bc2ca8ee9273a38f22cac4cb01ca1d441788595171a16747708e330a7e41c44ba8d828b2b132c3a8859b171a38cc09982af1cb230342ca88970f2e2af4bfc4c0d809a07540b44abd80b6167c2ce834915792e362f5939d055e3882595c4cb2fc90bc6072859d16561224249847f092a3b8491a8ef11bb20bc475c82af04ea39625bec2af1cb12cae595847f08de039401b84c90872210c4248797113a1154bf78efe965711fc01b846f092612547818de708724b5c4bc40a59d2e02947724b1d9de211d46ec4abdafd63bc23f1c11d1b7515ae270856b0fc52a8625e97df10b65572050c5db014129de23f8a398a7e0c424ebd2d708a926ee1428f1c92fb14ac2988e4092cb11c422a49298e8a4efa417c06702325c1c0ae80d288af137405880b51469039622b847f08ae24a478784451dea0394738813f1c3a132426e882f0b3e34ea494c82f01ca39c44948ef50bae247425d87bd1c3a217c42397d3023603dc04a492988ae03949428e70905f039473882791e4a11bc0728e71105e37ac23b892888af03947388f0508ae11bc4b28f2508e224a24b2c0e52fc124a62f58ef4921300dc21c445788ae37ac417c0e504ee39c222bc0e51ce2167c2ce805b08ae214c42f882f1c3a24243de813f1e1d24260728e71105e3874024928d1de920be2cf859d00b6115c3cb884301ca39c401584392a023bd221cc5d71dbd039649489651dea242421c87eb0f2e213c3de8f0f023625e478280e509ba19144be846f08ee0c4427d8f250a8a20ba4bec9651dea10e43f9884b2ba6131479049798b3e167402d847308ad1ef625d97e2887310e4792811b0bb21ef40238ec9012910e64b28ef5121211dcbb682a5055a3a9476e811b015656347908095098a0c7c21c805513ae3c624b2c2af1c3a012c08d87bc921324246f543f381620fca484c90912530abc70e4909807e04643dec2a52bd23a92338c35906a205f20ccc0810d764fd40cc46018a9e34722b9c64712ad136e14c8a77129e16dc2df817b2435086e9568ca10cba32ea0e1d60522690576044855702ba086c2b981c309e2136c8c194af251e110cae081f9036a00342d784b52542058a26dc1c309e202242a885570ae6118c0ae855900e61b64215c95d0df50b7697e85b705b907d60e283ed03e90f460d488c725950b7697e8e7519b5070e044855709f60b6c0ae8073038607cc0fc81c50f7a05740e195c103e60b7421593628387155c9fc83d103da070c0e282110ae605749a080890aa2118c10d855900e62894965804926c20d94300891109b625748f08a388c03022433883d524150f4616e857302ba4d04044855709f61544231821b0ab201cc515845113b2) (q (ReplayFast.packedGroup 6 0x836ae68f171c81039643f88770fea2144072812d92ca16540968285040f022c7228e8b038f0464aa3412d8b2a25e46e38dbf025a379c238827c825b02fc2f0871d04ce23aca458dc31ba2372c01e83131c5d039643b88510b2a25e443f87f5086602fc13d80e51bce371c2f084930e3a17fc1388635025a37442eb95911b85039601d827b10ee21442ca887f0fea0394745826504de39b476285df2b21039678b869e8117115c04581c70b36039426384bd0972083410381c7017e1ad471b84dd08fe469cb57822d1c4a36fc1488e450bc21c742fe81cf0c6a15143468e0a897b022c0e384c7040e150425e8e4511ee186442144bd8116071c263859b0973076c28940e588ae081c0e38e4101ca08b477f827b137508b624a820d017e137403395bf25aa44c451688bd30121ce436a40e5840e390422b81c7011602fc25e8e6901ca08b478897db10f612e2072cde3040e390422b820d038e3b042c98f1d08ee23d4072947b1dfe24d47434593897a09e473444bd855e022a22bc1c7097a14b42938f110b263bfc3a58f1d08ae15023a5c1c7097a14b42938f110e0f3afc05f469f92f216546f182731d0d12f610381c701163904263851f1c7a164c71b8541097a391230cc79712f216546df82731c49164e53b820c8a83071c2e8808b006e11c44eb843a897b02fc10381c71c82147c75f8e3c841b12f4103808b038e166c1068f091c72076c29685138b22227425cc84911ed083604581c7006e0bc404584bd2fbe213c4218207038e02fc2a08e410a3e38f41068e450ba255ac48e8dbf08de11c414f8e36841b12f405f84b92efa08342a885128a8312f40e380bf0b3614b42938f110a823c7435084b900e65df42a8973917c1150625e81c7017e1744ab597d31bc611bc2388eff053f14fc7b184e5053d12e635285e10d42124c38e93a90e724da446a8541280d115629397da841b081c0e3808b1c72175c48e420788aa08340ae84b9017e164c2a894350f4e050405f86b50ee2081c100876b0b3a50d46b9980f1b064f7c67c96808b2712e425e4455841a0574044808b0aa21152106c4b9017e167c2cd859d041a13b425e8d6b0c3235b225ec1c7097a022a106c4b9038e022c10684bd897a131c784420d841a167c69d84f30b3635042ce8d3f0972022c05f859314c9083625c8141017e167c2ce8513041a13cc30c8d6a841b050428984b9017e1674106861916e108360a085130402082c10681990b3a2ba425c80bf0c3305942c9d4090a9e1b62289c59f0b360804105820d1ada2dcc279819915d512e622b84b909e213b428984f3028202fc100820b041a16742c980730db2153c69f8b7103322ba22c9c457097213c427681650a2702fc35a87770eea1dac2ce85510ab234fc6bf87071b0112e622b859f0b3a12e40b285511ad512e605f807302ba5c54b2e4479a54a057474c4457838e1324045417982f2218a0e3c457017e071c23796a088af022c22b84b91de1115e2898ee5038e022c2c984790ff611bc23a82af1dc2396426e91a71cfa538c19e82752102115c75c459390f6144c7728eed038e022c2c9847988f237622c9c60d08de02fc03a84751dc2469c51c8ee90a4a38cc475882c8a27022c77681c7017e167c0ab82af10c2396443d8513048a30046ec800f1c6611d42928ee10c723ba2292c5232fb5144e23c808a88af0cfc75544558b3616745f98d7d01862bf20e3c08b08aa03540e384570b3e166c27684f500e65a3c6cb8d6d0caa366222bce330b3e13b427b845717b635a40a7851288af167c06380c51521071e22a80d51c66022c0e38eed03b6132c5e641c781aa3bb422a808b0b3607cc0e384cb1a81115605f808b08aa115c6008b7c8a27167c27b8ab3018a326222bc47b01dd115605f845527323b8222ac45508ae12e613c8b7c88ab115c2cf8ef10be6115442b87970f5e22c42e684791bb200ac1578e5904c609d4a7086191cfa3ae41b8899e88f309dc5be4457a73202fa13ec4550226379a045c0bf04fa37bc04593991c09022e04584c51c290e7634f812b0a25022e1ce808b1b750e7605f827d073a1a8470c86b52ad60a444218df70f2e213c4bc87bd1c1224d4706408b84fa37bc08e808a873b02fc13e8def08660e7470a851f1c221a940998db3307657347048e191fb636ec3a58454873b16746b98551176509f605f8e1504fa386424986a10e920e741c3c59b0a5a00ec2eb84c52ec909f670a827d1c120354702852d04f509f670a80bf08fe09f4291852d1c223814352853f26624ffa13ec3871b7611fc70a80bf04fa0e76b508e0484fb11dc13e43879c2a02fc2ce839f1c0a14b41c38817108621d4bed8e110a7e35ca1c3c0bf073e381423f84b91c1a115ca2b427d8b3e34f46a484b909ba383213dc47101cb275cacb40d584be02fe2cf859b01ca02fc06a827b04fa37bca808e8d295e37cc70c8dbb2fe61fac3cb88750692382423d928f0886002c2d6846b0a2214fc708427da73a035213dd18301a9044e2cf859d2fa9035605f80e501aa09ec08983871c0a3bb42978e3301ee39641ce87eb0bba0ab475c827d1d990e7642797f71dca12fcbf14387822609ec06a80bf01ca14ac292897d1c2a3c4407b8e69070e1fac3cb884f12f21ef423c8efe870f17741568ec11dae09f60d8958a822709ec07281130062) (ReplayFast.packedGroup 6 0x404580bf014a001c9448ee0800f061400080a51cba3c0c013808b08ee001c0478e37008e06c477f820f003e147c77e408f800e000405280bf1dfe2ffc3a48386800f00040528eff0002029475d8f03004e11dc0c28e5d000e38dc2968f00800f02fc003808b286a150c0478c66800f00040528f03004e11dc0c28e5d01163bf400381790a3e38dc00f804701125fd2052c0d5014a03440138075030a11fc07c8f1d1e2a04640998f0c8233009c28f803105e103e608c847f01aa0294068802700ea061423b8133000e03e4784400788ee00c42cf859b0b3a049c28f88f5137a210c4268845109e21d43d7879b0a1a142c00380050b52169c04384ab267a0ddc75e4133a34e0a1a093c0f91e0d046623f80d5014a009c0c2808b0b3e166c2ce8e6d1cca39a423b81790a3e38840238d49140a35446a9846109ba4cfa06ac0d1004e01d40c28118814b03440138075030a035477680a51dd204664e48286814b03547788027030a39642e980d11d72044c71980a502623aac189839d2a0a5db2052c0d51c66034475c81851cb2022c052832525be3b32052c0d51c66022c0238ef1004e061472c80d100ea5db43f5884f014a111a089c32b032a049c29194ea81a3009c0c2808b017e034438f80d51de239644758eed1c66044c774852510fe1fd4bb68331063e3b34755811b1c7e075c106411388fe02fc352853f0c7228e428a801702764ea4964846a81ab022c08980be81a302fc2cf859d0e3e11fc47580d11e3a391429680d51e2a14fc31c8d8d0aba04ec272845081ab14b4013803108aa21ec4248f1681a302fc475871f004e11dc06a811902f2390428f80d08233009c23b81851cca082c1528f0729ea3a7206ac47f011602fc2cf859d0a7e18e46a5855d001e0074279815d019d009e0c280bf0b36035401382811b8610fc4758de31b7e14b44e78849113a163c3a48bfe804f000404580271ba2046475d402781aa009c2e88185000202fc1038ddb1b86378c09987f3109610fc4e78f7d0a5a37841688dbe8267022c17a959106260c946df8dcb25c2375208cc495105d026624a829e804f03540c2800101163c0c6f38e6d08fe019c08c803f0bbe3c74a90809900220394722818b0366009c2968ec5023e291a06ac1850002022c05f8201073e3b8472c811900ce03540999521036621947198eb90fea243c77842018002022c05f8ddb022637620c2c0bf2a3e022a096c0e5025905e629397dd11e904b608c812d01a904ce045811901aa0294096c15d28fd044e2f3847b2569023e099804701125bcca5a81e92746023c0c2821c81f3583442d87bc81ab120c033970681a302fc2cd859d11ea210c94188750a1a0e7408f8e292cde0cf41a5817880c30184a38401f8ba200c421e88450f36212444e884310ea022c2cd859d003e1434285811f0b4e6064b4a861703aa19642c882ad1dad007e045958b055a3b4a001c03f023203940684001817e000c352983b003e03540008ee501f2214c42f82012fc500060008113003e11c42eb8c6f1e1a5f8c432885d0fea214409685951d1609bc1328ec52b2239b200fc0030002007c3838113822611c42398de68227035458e401f8542022a001c00101aa000c0458ee908e211cc78a8de104e600fc08c8e830b2a214c42f87bd2fea3c1a000c00301aa007c77481131e0e175c25d820b000239944bc82771bc1082e25d87bd10b6574a089c003003e022c056811325963782089c00301aa007c774808b027e399401e85df023625e442b87970f5e1fd4421943129c2090c0c5814b1c7e560471e401f81aa022c00f811304023b9409f8e59041608361528e9684170354045859d13961924c008e7c840312fc776411381aa007c1038dd90226214c42f84a50f2e22c442b87f50f5e022c3ba820104161dacbf18ee5027e396401785d9041a3bc4bb6955127ba544a106c0bf0b36124c35086930fba3502103c1c70115007e045801f038f04640c0c495021b4b2c072c0a70152390a00fc0e5003e02fc352808b0db61c7c38e8ec504fa379c42b80310f5e538472f818b1c8a011c1a140e5803e02fc35285d10be625943cb88b115561b6a00fc0bf0b9616d42f085e9003e03942ca896504fa3a2c73682072ba609bc42689311d89039604587971086574c46d97d31b86388424a8b630ac60184086401f8976131478480bf0b5e1a9404592fd0ad64c1a001c08b017e4a2400180e5003e38ca072c0e50006049cbed887710a2165473e80f904e609c46ec8eb904ce065472c85d9148d03e62ca8e7d0b3e3bc41a4826b1bb10396001801f01ca148c776401f8006022c07c839d10fe21dc43c87f510a2217c2ca80a51cfa083400f81c71bb1007e2ca8e7d046e022c02380bf0b3e167402d81130c6611742378ef10bde178438e86a10c6a157459182e50302007a106c08b0b3e167404481af036203dc6ec8eb91cb2016c189802f08ba168412140f98116011c0a08eab0262218c0ae80f882f3538c71240f981165604072c08b017e4a2471940038006147c29384fd01ca0e7443f88770fea214409640e5889a390404580bf0b3e166c2ce80471d5e08ec93681312aa605e476a94c701f2364a001c003108621343cb88750fea5f6c0964003817e166c2ce80e52fb614342858003023e168c34a843d08e211cc106983b1bcd)))) (q (q (ReplayFast.packedGroup 6 0x6e4145838c87f70fb4a5143d58d26286a17dc171044a020417d439d87aa2f0421f8b13073a0fec5ef8089151e2f742be8b9a887f0fec1ce8bdf28662f721eac3fb073a2f7c38083d516262e6c1708a8f044a0b8c5f1878f2c362f721cec43f05ca2a3c2a68bcd07f60e745e0855121ae2c4a21fc39d17820fec2a88b1306f21e44113841d0a9a2f343878be2873b60342a68bcd07f610fc58982e317c643ec1ce443f87f61c041ea443d9cc60ac487243fb97ca0fec1728a8f0ab22c4c11284f5179a02042a78bdf02e20b9454784f105f62f6a1fdcbe507f615645898be3087a2f0421f8be309ee2f342ac8b13087a2f04912883d10e2153c5ef82d909e62e2cc368bda87f72f945f18a8f07f61564589843d1782153c5ef817102aa10fe1b98b9a887b1564589865717ce0b841c882d7151e10845c583ef01be2edc145931d101615543dc86bb179910c69a7986c87ab0b8c5f2855707a90fee2aa8bcc87ab0f545e68be30c261e3c04482d7151e2e2c06f97992f22230c12388d912422f7c88295f317550f565f18bcd07aa2c4c04482d7151e2e2c06f97992f22230c460824711b24c2c98e83fb05162eda1fdc3d516260d9421086130f1e0fbc5cd8be706d61afc5d594cd220a2f7a1eac2e105ae2a3c87d8b8a873b0b5c5c543878a32590c9794385828e053c59a4363828e052c5cc43578a4255c21a5c04d2f8201cc0b443398aea05aca92897a832f15cc312418189e60b6408d82e52db209e42fc86830c865b6c1428443030201cc2a796e707f5060608d82e504f217e4341864320060b943be96db05c21c744b4408b8ab213d417291830302034c31f82db0d261a44171867b0602022c03983572eee0b948c180d305b602ec19c84f1128e482a045c3570176022c34982db05ca034c0c0918309ea0b8c33d863f0d220c042d283c303de0d2c71f87010d0a13c42a789471c4e06241c5819686af0b9404591830d2619ec0c082db0c7e1a4418085a519810d2e1728cc10673341456b8c3127ae1e340398d46832f607c0cb912d22fa56443f6879b0c3631ba180d7cf144658cc14342f380d25a9a16fd52504c105463c88c06825b4fbc1a0408b88fe0b94096939d00c205440f482df02fa3cdcbe6854701150b7e17281b12b5905464c9812d825a0b9471f412d8c7e04b40a882e501a60b6c1c5839503da01bc045898e82a30b94096871f0ec6034c2a782de825b0b9423f812d02a205f42a78f3685bf11fc278981705bd0bc679482ad1e610ae640286ce854317644fa87510fdd0a7e3c3897b181d01864ea8061276909f6017974284f700e44fa87f30f861fac43a83370d9a14442c292b884e74ceca5183d484e300fcb83960f100509be195877e84cb0d6410e42498bb65d5202bc057120e007411b815284770a2415289e0845b2334a47420389c65b9a0b6c23b04061a9cb0e875907860b8408e822d0236045407481d7043a0fc40c383572a8a034427b82e51232274c0b6808905ca13cc98c96a10e1a48fc4b582b916c108ee139820300e609241fa830127560994353961d0eb208ec13885e924fe098c33d800d2c860b9caa2969d040e54d4137427184e601cc12493ab04e2099410186a72c3a09f4068835706aa09eca9a84f105cd09ee13d817d092a579c10e880305b603f213ec69105ce581c340827bacaa13ea139c07304920fd410186a72c3a0d346f286912bb20872124c41f0d4e59cc00b801d001e0fbcc1482710492080c11d8153235e08dc139835505925c7c0684273848a5a2cb2191d484e30994124807304061a9c0bd827107de59cc1c295533052003c00e81530f8209148d782372f0e125413582e305ae1c34c1197671dee26bc2388ced15ae12445e6427184061564132824900e61a9cb0e93ab07ea0c04a4585e10bd209c413980d10dfa0d549c1827b02fa12545158431235e1c345018c6284f70b9c4e68091050d09ce3c086911cb64f22138cde508a21a44aec426f9266192a101c6a70616080c116c11502a5080e353961d04920c2c00e92f304ca003c73d8245040640ec1f783a724da1d64bb38b01045a1264137422d8d4e0c2c00b801d045a523a137d40b1dee1b6c2e5875901a2387c1338535135e11c42f9843b10861e5c2249745092a15447d742678a8a3222101c6a70616007473d83ef074e244c3ac823b040613b4278894105cd080e25a96eb0b5e080a132c6a704ca099c186426584ca099e007928684cb0fbc2f386a70476099451982650d4e0c2c1f783a70bce58743ac823b2f9e0344804871106aa3bcc0b591af0b820b9a132c6a70616179c3ac823b12aa5f3c2cc9008845b0b3411695d8846f0b1414b422d8cea03f2107ca6b01350836348878684170b940088954840f0ad419c895a84030034adc4057858e5ad2000c00100ad0616000888e82f30004a1141218002048209dc001290104ce00088ac824f00043ef411980021e9207cc0010ef1035600088f281a31d643c340bf80b217d422540a58a2e36d428a406380c651c2047d61f0117139410e4027937e0814179401f80e66012003c1ed06c5000605f80070bc200042fe871d090a36f2000c0bf0002022c00f951f1cb9007e0008eff0002001c05f871d0bc2007c3888efc803f0004003808b27363b8426280bf0e3a17847be884310ea0e74a458eac800f) (q (ReplayFast.packedGroup 6 0x1da49dd45a78bce4d2a2d1d63528ea2cec1ba8b7e8b434dbc37b95668b3f167c6638c8706d634d22cfcc6913fd161631787b088b7162c2c28d74885b380c216845a8b3b15640b2443994b61572214c3171fb9004e3ac86d300250d163bd90071a060d7a17bd6c91b810a7e26f829e834711247078f5f00563f8a031c1a300c500ce9298b01295e00ca01ad2cd07fd00ce01a8fe3006641b2146c5f3080108c61f1809a830b003400a896d05ed04de9858827071904a62b48cc8824b3e3c2628f9682071bd44b9401b82e2006a080c79f0a35038eb3c8136810f19dc33a9678808732345b08369199900a60978820800300a4000859d20410006014921f000209dc7974001808600a42eb8423200218f4118921f006211dc00092cf180253dc13193950bea01646ca81010466168c2d59011051a1a641a288a728961ea40948185010d00060218477006200a42eb8423200208c490f9249000253dc1228263001e4e5402c80e32022049411985ab051a1e544218102846711dc01885d70ffa4a0c4258103916210ec32c9568820311dc2eb94e322ae366c3fe40e382da4cbcb378701067a038a000c029008611dc80092490786487c298892310860004808842904c64e52000c3230001010e014921f04f240aa014d21f020253dc0219501048a300413c826324ee003c0148085272a175c915810305524612081c05908ee048494194e3067a59bc154810282431ea42d0410388ee0164117842322e2365421c8125017a4e92080c1010b3a49da080d21f046609e42cf84c905523dd48c2956b10864a0c2d18085099255ac422879b10864a0c23b85db006e108c90f8263272a08bc6ca805929c626a408180bd020204822d1d21f27b20cf413194e3272908ce2ed80370846167c90f84c905523dd48b882330d3209e48c2956b1086098c9ca85f51bea193c45345a190865e3c062843a8b3f09dc90f4429a50617d4a718429067a4bcc813459daa02487a04cc6470131166e17581788b3306e4a35459589960e72002c80f25060cfcacc80050191164e04d96ef06560c548814591ae6e163e156900c8ae71a9c0b686dc8a2317f4288456b8e0a02822b1c1f926d60e722a0c089262514fe0d8873c8a4f00744c5830c8a4b0594042836386c62d92291ca870739145e0b295a50109145636c967d0129144e1948327012904860908794885f3be421796908a231214b0f450d8b2e395477741eb83d60872285c22901c226d49e941f1a61a605c98781f0807700f49274039807600e4b0144c7ab464c3c8be44bf8b6e46b225ed5b302ca026a25cc0c329a9129647c8d04892f0cdc1378290891b539c4fa4483a052409c816827b1fbd11f618386af061511863c383ab120d1116451828687e32d14512433386620ccc04a42a188fa50fc241981308fa17ac9fc8045088616b4947800b08d614fc246800d0b5e5dc41508fe9088a4504261864d1ca645241ce87511af643e41f8829c8543604c23e93f9008a3a3422185ad251e002c235853f2ee20abc230905b12c219cc150448da29a0abc82e448388fa17ac9fc8045088616b4947800b08d614fc241848d055e40ca246c47d0bd64fe402284430b5a4a3c005846b0a7e0ab4241cfe90562448a150c5eb1fd241747e88f39088a1d4419b97f320a21fc431d88bf05421b243098c8c88c3118425f84cb088a4142230d05909861114922445d871e059222bd08b054a41d221bc73f12ad0a4624485eb223a460c11bc2af2059066e338963281330ed414e4085886e3d140428fc7046e428c01b8099052242ac2418439109a1ebc42192830bae42a42638263091a41ec0818df500b2538c2d5808702de0aa498e94d7033510de13b8098852309e404c4237891217ac04cc0851f8e0abc83440858132021424b826b08b902168c190a3013211bc85484c5010a41a4ae988471172115c21b84608133460c85190a9098a02148348237052222ec42595d31efa429c24890ab2ad611c404c8f4489231a4c4cb40998132429221bd0690236460c85190a9098a175c14382a5210e0ab40559511086e4284a3b84988523460c85190a9098a021483482370522046c2eb82ad054a4284843890b0156544424c8437021a0a1a21bc893092218dc74286850cbd0a461428456846f460c851808520d200f485484c5012a092442687f5054a421c11b82f4810b460c85190a9098a021413c90ab0d6a098c13b907b05223d12042d183214609e48558483215213142eb8f43086e210c426827725061ebc0428f44890711dc2414085aa560212248c0ab11260b0c742829716ae0b9a025c0ad00964b72246c2632c5241ea22bcf450866115c15690a0890709dc7a2445d8906429424690a308de09dc83d90ab20d211741764457854a421c22b84a5092112ae1d387d8894b1a4c851846f08e642942fe961f11ce39244ab89c1270e474c10e4491847a428c1578fc708ba118222bc6931236115c38e85e11216124c46a4461a0d2428c34d82a5046e421a042c0bb04f2098c855907b00b216aca718085010e089406f816f0bc5117626290a888af0abc7e34237866a1f641d3959d015616fc11b8c5e88ab1b1404a444b8e2e034436886d312b5112601b8031007a3ca21c2c38504de56821c2cf5b2b8e3d021b1c363070a2c42223c1712cd510fe0088dde871b) (ReplayFast.packedGroup 6 0x1c1caea89bf00ea20f410287db03c205040af94191c2505562ac8013051634543818ae7010218cc6bb879302aa4f141ce415580e635ec3818ae70c6635dc1458d1519360dcc0aa470785163454bb083e100e635ea381c6331aee39cc334808900260a2c68a87930e0601cc1ce97612e7a184c6bc854f1ae605c4b4d8c9a8e0718cc37d428b85160b84573428b8c6635dc16b819f0516004c2fc838f073a10848f7870285170b5c0cf80df0c6635dc35d90fb0f6235e49858391263a108414587038cae33dc1f78d7a8d0f0dcc64d46338d0e156434382e31a2a35e43c8818b0bf234541728ae72b125d849eb86328d0f0b8c68a82e515ce004c112808121ae35e416d819f10821edc3dc883b0f3a4f2c67b8d7b0d0e335c1b6841500e65d82343c69307161bd4aff441188220e720efc94f25f2077a2e1ce31010507060e08bd31f1107062398477236102d6ae081f324d202d453781c10b8626421bfc315067e0944940837e8ce710a49304087810e2712337c22720ee38aa319c2db033d17e60ae8012811b00440d48091011a253c4ef8a8b1455178e75b893a810f0c1c0438dec8aef0cac10d4523a4f20abc80744679f5e51c471d94ac8463368c118446583d62402231c46508ce16e4bf34339988a004c6138f59189105a6098949502ba05a217bc687010908d629185e30bf101563ec8055065a18ca080c1010aae17ac2ac855102ba02240c5842105c613ec13b936312224fb416b827905ee118c4ae8e1f28525d6411a83390431118e13c810105c602242ab84fb04ee24440ae80d30bd61564ac496fb046a298426e870d19ae35e41b58c9a85ef0bdc2b64339848a50a4006829b246d08d613c810105c602242ab84fb04ee06d40bb936302ba034c2f58551046a3f6cb7d84630bd2043c19c90410af65dbc7e944638ce619bc17bc4630efa15da080c5570bd615440ae8089046a3004a0b804d22ee06bc2f2967f24f611e416b85ad0b5e084c17b96891586155c0ae808909c21c3499f923f14ca34f42bd8a1281c7038c08046d58d1a216429697668d9b5a844ba443181be10c4a0746c990d63d3c8128f0b19251afe0558e06834b02240d289b883fb222c3dc8539041207f4084467187ea19c41ff469b920a1a6a357c47f09ca13ea352c15d2b591a86b4183968d3f05743a1469b9f5a3cea0a6ce55029a49e418b87c88d1b278415282af201519de13a90028b4316841b0467594ba34b41b3837519c119c69b392da8cdf31c4452465f8abe46722ccc3cf0b31001618b800484f7148413d43a58b9e0e92326c22f122d192e1618e168adf2ebc2b745b7801a16da0c0c4f7030109f601e827c8c57087c315440b803a102a324c2270cdd191e1098dfc8c87084c3e2408785ca021a31fd4af14d647f2308c2350c2118f60a0968c863308d418c4639842648b231bcbaf24b515b62b687e4821f085c08744ab89560cd231ac9f306aa1182319c317065e419a02ac09500aa0c543ec462f8c5e4374862851f21b118bebc2852d2cd91866c3e921e8c2f107c8144429883e05360a68e5508523fba2ffc0c115da195c57845f981822ac22f1c0c70a45160606280c7152d116e2948ca482ab0204c37820902a908c65fa858117e106f61ce845b1b0e35ea05bc2310739004e0098b790682195c5ba401396de004c039839d016e15fc0de43e381824f1a05bc073073a004c05b81bb037b25d45b940b78bc62d541a08b7500e60e74aea883d0fb618ac5b79321166d004e2f18b5506822dd459b83d900e60e749d9883d0fb618ac35a893f16de05941f1948501362dcc0b683f5277245648df80b70c9206f400980d116ee201437092b28b830e740b285c08bc70d042079847073a0b8453d8b7508420fbc16b8b4f23de2c92118c1650461177e07b809a893f559c3814431826e1ec21a0c2e30217042c2788b6c82172d542188b770f221a4c1728a7b0452133c070810b05720d94715883d106a21c498585df08de17ac24f8c0700ea02ec16d83412b6e0a24226967a8217042c2efc4f516c1042e1728a7b01c22d542188b770f221a4c11485df089a26fc1ce807316f22dbc36386bd107a1ee408580750db20f2a2efc2e514f603842678b5508622ddc3c889bf073a01cc5bc86c7107a21c416d95b688630b9453d84f116da038404584f516c210c43498b55045217e459b85eb0bbe178c16d8b7929b620f441a8871261656dc1a0847505123bda2fcc2e514f613c45b680e1011613d45b0843116aa08a459b85df00ea178c5bc94db107a20d4438930b05b619ec1a095b705121134b6945e385ca29ec1148073073a0f6c078883d0f72178606081088bbf038411492ed30de1edc5bc883b00e610541ed839c886313d42788b6106ca153c5b885df16aa0b6c5b6844f164a56dc218887300ea2034c3c817c88630b9453d84f1108210c45b6434194f62c941a08b6c8573122416d94af07aa17848c1950105c60a842ef928f2ee2110cb50855d00160ae42d68261232225d4b4783fe8bc313d4bb88c090885177e24485bc8b975d1490f819510b117061f180848b7b153c947800f088616c49a88e892d420114a1f91830bd65dc415085bd2272452c7b2864d2a1d16f615790272092416c79c86731fa211d478042f185e20abc2de45b7803a02ac4e645b581be575c9e985a98f62))) (q (ReplayFast.packedGroup 6 0xb84279811d05ca000414482ef0472073ca9f922509a634742f586132b090bbe68d8c471ade36241138a5e8473073c9128c271a263474661913b0f1e184c4c6964c839f20d4387930b189244ec6b840b5804a0b6408d84f705c213cc04480b5097e073ca9f9297002a0a6c11c893b000108e627b80b5097e13cc0e7887d14923a3408d870c839f09e4746807b023613cc08e81cf0e1a4a9cb6941cf9d1a09e403d80250236047458b80b503030b840448804816b13dc279854f039e06044ab8e8d00f60b6408d811d04f202d421b927d2da502d611c96d280f70b8427b811b004a0b6403d8c3109e634ec1728d431a0a02244ac8073073a575441a930b22760a24492800080f702d403d84f705de009416c84f3070f045404482e50aba110c4f796d90ad901ee746807b004a0b6427b811d08864a3c2d6958685df01ec01282d909ee047405a8e8d06ae03fe4c48a53251e002c18040b580f6046c279870d254e1a342629766813b009408d84f709e604747468357131249342b69771008a445c8f691eb013a3e5203dc2e109ee046c279802500f617ac38695a304c609e407f86f530d61d5c05a8ba9070e084400696b281ff02241728659150502d637a82450e4501ee13180890bd62074ad1402584ea0b8416c84f705de046c08e807b2d4213cc35a871f004a09a408a870d254e126c34d82831d6a23ac1b281a300a602d4241808905ca03fc2ae88ab076d120e04482e50cb22d9a1dbc3b7044e5b74241841d107a21c426a941d0cce30ea241cbcf2c7635221dbcbbf1a12051c42c402586ca02241728013186234ec6828d43004a351411392250a6a4acc41e88350dd221c498593e30c3a4d22177c11d00f613dcb50828305b2046c27982e51c02480c08d811d00f613dcb5084f305b20b941778e010506022435b8547022a28d4b7f920f045a0eda177c2750236047403d84f72d420a0c16c84f32dfe0bbc907920285df047408d84f700f60a0cb5096ff05b213cc8848115272e28d2012c36501120b940098d3f13f227f46188d3b1a0a350c113922522ea19a40758839107a351401285cd103e21c41c584d927c63334646863b0be6518c1779518877324e449b435789ee5a82118c3ed077106f611881bc85231cfc9a340058d3200146d7427b84da0d72089c8bd2f8102762e9811304f609bc2ee87050fe61fc43f687c3117e1e6c1ab83a521924124297809c84f7174c017823d010a14bc4fa833704f6120c3f587f30fda477c24d87970f5a1e6c23a84ff09d1044e14880950ba609bc0898195247a11d47264483810a120c13d84c123cd11560a584548bcb0b1c1be436786ce2e5c585836d17250d9e2f28b0f06ce2c322f2c37306d22e9a2e7ce3f0ace0624633458d82ba179229dc22125ed12f61568f5e85ff0bfc04d442f885e021201cc03920d912460a2808488b7124c248443185ca004430f871287d725bc068428b82aa196406ac0d50ab218cc5f68cb107ca03542e78af7018208845bd8bbb07d619ac1458d2b05ae067c2aa80df1aaa020436f87b50f661f2c3ea94a703c10fae3198bed19620f945bd84bd01aa173c57b80c10442292c1b283911a560ffc20a883d006a1ee4225853a851703541b9855916f50356145874901aa18cc5f6828b07d636943c487490b9e2bdc0608221086234ac16b819f01be503c3d8813719fe399c3958da1277215448df938288630a2c3198bed086216340aa44318516173c57b86c7107a18cc5f683eb07c50a2e6d3863317da32c41f28da5051634ac1ba845b16f619ac47884bd04d20e5c6cf92cd02da58e2145c63317da0554218863317da32c41f28b7b02ca2eec14540d58c66399c36c81651776025202dc839107e1f2c44388d90cde4f0c02d80d4886332c41f285cf15ee030c110942f05ae0fbc0cf843119fd14eeaeb819e88b7173c57b815d17da03042ac8da50aa2367c37385571aaa05745f6868b0b9e2bdc114818b137e4f14bca8205041201fc41c883d110e23643ed81fd0a7607840aa847510665334469845a8d171e442ac8da48b9f173c6d3865d02a9173e0448b7b05c234ac2e7868a8d6f15144ca468b85c234ac0398bed19620f6c0448b7b044e055420a8839107a1f2c3ed80c72bf919ae0b28bbb0109173e1b98cb088071d943b7868a81ab1e3420197ad28f245d437385cf2a9217cc35b88b10f361e5c4538727116619ac06a474384021a7239fc15d10c51cf69dc93bf07e91c7634f8717834a5ae2388d44f07963bec298852f305e0f2c8de8efa8e0f01cca26470380ce260a343cb950e764cea28ac7490a29070e1b2838504de070c197906f08e641b217bc165143a0212145c37705ed05560aa8d3d09ee1a1c0af828b0e0e1c4438b97611a2a35dc0aa8d3d15ce5624bba87028e2f103c2e0471182aa155c69e470785161bea381c4ed1ad11a1e145863380e61bea0afc15f1a2a18cc1718d768c67057c68a863301122b9c16b819f2c5e249ca17839d07de47bc67b46338c6635e40aa85551a7918ce00983771935057e0af8ae701121a1c009415f82be35dc145c15509ea34f20afc1551a7a057c1ce815d00260de42aa8d7882bf1e4c11481551a7a4f14aea80c1137e0f7c41e82050fb607840ca85570025055623786331aee0a2c68a87930e062b9c114815512a205741ce9589278a) (q (ReplayFast.packedGroup 6 0x558c154959483970d9423f84dd2a7e10845a1412d83060d940c9846f004204b426e953f08422aec70d854f13e222d20c9d501025304a487e4183830609dc74785908307060c0f488032a41060e13b859082bf026c0a7815482930a04014412d80424854c2182d114ad04a62c88111804a120a066c5910156449c09480470e3a473c189832d2342486450f864324da060c0889365019a01cc9c3806902063a12094d1270136510419591cf066e486411686a7270e16bc60186da821b485401284330176486452b8129021a449c42687f5054a462c24189f5013504a681b8129027e31ba094c025206e03dc04d853102a904364e792bb0bbe449a067d10d055e406a065c7050a4502461d38056811b0594bbb836307fe026a020cf432a8a10ba014c029012200a427884f5295e010404681a902ba0b940088dcf0e1a0fcc041408d82ba0b94008800f002e4b1c16d870d2cf2072c5154041a95e00a40ae804102aa06bc0d482e5002202442e182771b9e1b52020c4f1295e00a40d7815502ba0b9496382db04ee023436a4029a95e13d427882e50736579c16d8cb50052010434882fd0ada018e217815480830b94ad1917d098e00fc06795e1128e04a2014c27700c60b9427a86932bce0e6ca5784f105c61a44135810d00521c3495384b30962515c2b485af175e19142ba87150422032ca45835a80530b9427a810d04d61a4413b806305b61a4caf3839b295e0b8c0088013025a1c042a784992a8a057c60d814920062164020802882931a140a0814902964d4c31782d90bea24e2096c5e30ab9018e13b84f109ea064c03182e505b652bc1718075021a04b4ad1849700261d6c348826b2f9e590c19c893d01be089435d87b50f6e1f2c41d93c31a2e4f2c6c1419380c613c417284f505b6579c65a839b0d22043424b87870d9e487c4d98b85100631da031c2e509ea1a4caf394af05c6018c086842d0326294c49d80cb28ae1c320c9c2e509ea018c216810d0d220bf434994af0bda13c416d95e7196a0e6c17182ef0f0e032c3799565148631c4986895d0ce2525c0c9442d89e24a9c03182e509ea52bc171810d060b1c3421642fd85ca0bf2065c219127627dc75a406385ca13d416d95e70736004406580412ff6018c030954710420c14318961d20060ecc4a740cb85ca13d416d95e7295e13c417184c12e0e032c953870d0d22306cbe7880481970b9427a84c12e0e52bcaf3826b09e213d4a9f86930bda0b8c172801101961354258968f07fe400a26ad64305ca00442f68ef31cad130617284f52bce002c12c8103253d125e36790d1243d04b61728497204a2b5c69d8d051862487c42082890259125e953921e890f004476d93bf29f5120e34f936488e708cc2d54319a8520c62231c5310bb611cca9c8e5e82d3013c0b44439818632aa21bc22314d90fa639689d085830864b7640279a1e057410a8365167e343c51e815d04a64dbc28c95f50f02022410c802704a20fa4a4f80d9042610dc1ba82c11a9910de5648d0d177e298c68483570cae042468887b302d61f54a428d0a87d32cfc1b28d0f26de190c16289d885830dd45708d631c6a5dd2128c0fb2a6a190c4ec40279a1e05740448219155e31ec6488b992dba009c2c48ff484332cfc12882e506ca057427882db086e584c0ae818b0432057434984f108720d5c31080df2a7e0b94342833d02121ec498582c1057e0a2412380d3135e1fdc1f4443981be1da433684388583037c16093490ed210e668389bf179d10de54e8c25187a2e2461986f90f220f7cc38425185ca2cfc19e836505b6289c55f843715922d4c11284f104a2341a21bc2e5179208a455f8b3f05b6289c19e836509e2276c128c66d01be1a4c1728685018a503c3d8930b10d223a415f93e3048e017c2fb825105124a0c458862107d30a1c0868a192a923bda1dbcf3708d618149e4438781ba293a1b6c96d0d390d5e1108229177d0d2e7d896d108ee60ba198c5b904b62d2a18dc0df01c230ca177c4870f0e151438142d98ba6302a149cac115aa0db454241918b26064404283310636440211cc15d0e85075e3ad93b70ec5073e24b80848303294c811417fac861464c35411d86c6026a08dc637149102d63b086870135027613a96fe81270a4c703407b9336381a012c11d09e613dc16c8025016a02742a7807b0bd64a3c221800b0b5a0a1c1c3826080f702740bf80b500f60b6408d811d05ca4e8438685470a8a035c049856f043902760bf80b500f6046c27b811d013a03fe9d083110e19027627b85eb016a009416c811d2d4203fc04e817f05c2022417286590b4504560638902813b13dc1f4817f016a01ec01284f7023a060426985eb022a02720c0c17f016a009408d84f709e6493418883570e1905fe05a807b004a0b6427b84f3023a0b940c085bd0a9e05540bf81cf09a65f348b0924d08c60a1c00b8ba5069610ba0bfc181023a13cc27b802500f602d42a785bd05b2046c170808902fe4f6a0e7c4f305c20b6403d81810a9e073c04480130f26089c1b681d719b2304c66a986d10e6203441f913b054e106a0ebc08909e601ec05a8181004a153c08e84f70b7a046c0bfd53f0dea10e408a817f1fb648fc88482af03ae595c131835c839f022400982e51a360dcc65041818302022400980b500f6009416c811b09ee) (ReplayFast.packedGroup 6 0xb42e681a4819b0b9400b808d082608640e5883710021a4c015818501760a242d2957d01ce0acc2e68105038e0332082c28905ca005c04684130432072c41a930b107a1ee4349802b01761a1411481f901be04140ec82ba83f302ec0fc808d002e30f43c884130432301a073c18505120b9400b808d082608640e5883526161a4c01580bb0d0a00a488882871f1a174c017824701ce2a7461e8791180e07e6278831a81cf0aec15e80df01ce17c4aa741cba71a10541148ae0830b061480141ad88265ddc0398214830b023420991bf030a08540e581ad055e1a4c01585d3011a104c00b8685050209a47988ff703b300bc0d241cb811a104c10a80170432541a0e3d4290eb906b6349802b0d0a06b20c2d1bf002e023420982190d261a1403997770056541c0c281ad82523f9c14082690346447cb3b90e4830b0234209977705120abc0c241a59742455c0c59250830b1a4c01585d3011a1a1414082691e623fdc01792ff0b6a589a091c2290636301c08487910f6e2f5c41d9724823b0b6c2788017011a104c10c82e500e62b8c6b38d4706361e440628c06811b02341718d110cba3412066cad70cba2b8a046c2e305ca2b2416d8c2509e201cc6838bbf14c60d5c6848d0501a632ac2c487b1261644ec310823a8067059408e401785ca02340398a6501a6005cb5086210ab201cc3a486930d0a05941b180331faa3f2c22984c51fa5005e34282e3011a0b9403980d314ca1a4c00b862104d20e5410a816506c600cc7df809501363f547e089a1064221649d58fc4811b1564171808d0d261a14171808b2eee13c40918701019a50e401581850962186c79688b72a025a84221977102521fd401980170b9a16c49c58243071647a2066c2e307ee071404584f105b60b942a780cd03e6080400b8479071603f44b8412385c60692066d6a10e3e022c01483d5048e13c406682e305b60b942e281a50e1a126c8df862102461a342c38d4e834b0b943428d471a0a0d04594805b14c9005e17182db0d260b94b49872314a6262437a862109e200a42ac8301087e002c00b85c5251e31c45a18596819b0b6c17280cd187e01cc5c48a9d05c6309461880c309e230cc1ef89b70a1630e424d89750a9e1b449b440cd85ca0b6c54e82e3184a08a4363883d0f7230c40628cab09e230ca02dc08900b61d2420982e509e2171432e83e1191a261c2a78d3e80b7016c32e80cc83270b9456d40cd8112104c10c8227279620e446c8d45199a1ba4b4f8d3c80b7089c044805b279620d4985865d09e20b6c69d972f1861016e04484130316089c06682190e920b9432e89f913fa33b46a2805b038a34fc0c38c8d09e20b6c10e85c50db25b241b68454819b022434993cb106a4c2c41e87b905b60e2c37a80290e465a840be824701120b9432e8ad71862037c15d82a92bad02264a981931a1a01cc0448b67019a32541b9866a832702245b3807317aa087c06680d508420f0c1f78d43192a33c4b5587d32616209c17082d715be30ec06f838c8113156404481a503260334160866a811332540d28d0d01122b7c6b180d50afa15446ad41a583262f546b180cd01aa06b421083c3034a2d9c0448adf044232541b58ccf05ae30ec06f89530a9633c46a181370fa65aaa0d2c1ad034a358a0d6c19317aa033406a84211a8619ac2c480c70112034c30b419382ba358c5b38193034b0ddc64a41939ac603340398d65034a1084686819307ba32520d2cb67019a15740398d651ac603541e181931a1a0fb464a86d919e2115463581ef199e000404892c48327035435e8b67271a089c95988370eda233c49585871a8503360c980cd0786035420f8d0d034a05745b38c95130e153c6ad41a597aa03340c9841f1a1a0d9406a8a0d192a0ffc1fa85371abe25d40e893b902da112c8df8728832703340c9955b03263594066815d083e2d9c6b180d5192a1b0c1b28a0b141e3434113824b056e1b9437185cd0ca251220c9c07317aa3254066836501aa069468683f50a6e357c4ba93b903a205b439491bf0326358c68680d5192a15f46ad85510d41069620f80cc8327009456f40cd819a2f5406a819300e635945b38c9517fe115434f86c504ea07da0c9c0cd02ba2f52066cc9507ca035464a814f03aa026c0b2808915be1cc464a81d501aa053c04d81ad02ca062c0d28f3104ea15048018fe10586090411f8ff717420a0c066405b844e016c715418388b60a1a08bc11701ca51fa096c4c30cbd04a609491831fc104a69ce80bb224a07e44af8594821b4ee460b927d28c100ae06680bb0056473c13a8590819b40dc06691830259033690a80cd004a5fdc04d918323fe03de2968154819b03348c191fe819b03dc01591cf04ea449c01295e9008e026c0668f67242903de637810d2a3e43f2015c1290056026c01280f7038e034c7d381950bf104a6094812da3fe131490a4129a30603de90a802b013640dc0ec81f90b2900ae0949501025a31bc90681830252098c8b3802501ee40dc8ff867b005611fc27d84cf09ca138c0ab884f108623dc2b69842805747fc2eb863b013e109c7d38059045e00ac90380211212210c3cb884f0f2a193497584a90a0e1a5429a9359242104b60c18fa70252098c8b38059004a03dc81b849b032647fc2eb84c9025a2424268884303161e5c0e59207051e))))) (q (q (q (ReplayFast.packedGroup 6 0x4121e2c3c507b62ee22bdc59928da2faa21bcb9d086e31d2176c47105d9159e1ec96588a6305745444507946204a221cccfd2bc90fa6110843882372ebc08d43d787ae0fa21bcc3790cdd13fe0d485c2827305b409c43f187e23a3a033c0670c2d123623a84fe824300c40904199844a0662191c99d00a90a7e14f8bb084cf099c3c3415986460562043c0871b6104de1e981368917031c2fb43458efa0d12236c47f1469103e171840e88bf159c747442b90b214c429143eb8fca17c463843cf9faa618c7e04351938611b21a6cb3f1576167c77d80e70c5e0c54a76431192fe178a116c581073a030411640b3816615d20eac6812dad04a6094911e821b46fc086415f840e0b9a019c76326021d8439b815f08824bf401985e9200500ce3b193010ec21cdc0af84b5001a4ffca0a801d01d250945d492fd00e60c445da917f00660752188c7630b12122c21041d58ec64ffc8bf839d191a026c3b1938f0b1218f422d826308be0c442ed415f8ec65a84a0a807302be00cc905870d176a1c5c2104033a82a01cc0ea803300e650540ea8c8d0ec6554c98085590e0e18442bd919e82bf5054039834d073a32340ea815e869b01cc13ece8f0e1907561ce8c8d079e33b201cc03b04fa00e2066d5a52452026a00bce8f00e62ffc066854d1d1e057413a9183050617b400b8163087e134420f81d50f021df428387cd040e2ff44968189069a1aca0eac0cd0a9a3a3c8c18017087e1a7c638842a819b3a3c00b816300be03ec5fe841f0a6e1a040f6890b083e29141a886be802f0a0c21f84d1050209d474781ed0d3e007c16d808b0d22460cc0f84f109ea177c00b8a352cae1b6477d834b03aa0f2c38883371b6e123407386950b92127a012c0250199004600883ea8c3b009433f4293804a0a4a243c025090d08e6012823886db00941b645cf804a173a2e1c0110b85185e01297fc8107004404142f7804a0bda233c02508cd038e01280e28c1700943574163804a058a2ffc0252535160601285808bef00942ff429f80220a7a2f8c0252cf1129601284a4846b009411a45e3804a388a030c02500c109c601282708bbf0094b5342f3804a0bca0cbc011032d0e6e012839a8bbb009472d45db8022182a2e9c025194d039601280e48ba3009444d45c58022377a035c02500d516f601286ca8b7300943df4595804a1d7a2c9c0250e9d025e0128096814700440514589802232a22bec0252c0d15d60128e428adf0094a38456d804a5b32155c02505550fce01283f28acf00947134563804a2282169c02505a5141601285048a970094948449f804a127a29bc0252ca114be0088a068a1700946eb4507804a576227dc0112a6113de00889fa859f009416744f3804a373a274c02514c913560128c6289a300942b344c9804a5622263c0112011131600889dc8173004405c44c1804a600a258c02515f112b60128a4c892f009450e448380221a8a078c02501e11206008862488a70044256444b802225ea21fc0251c7d10ee0088622885b00444bb44018022258a1eec02514e90e36008894c86e300444a540fd804a03f2173c02505cd0d5e0128a7e86830094540433f804a2ad219cc02515710cb60128aac863700945634301804a2a9a17ec025153d0bd60128a9a85cb009457a42e1804a29f216cc02515990b460128a848583009457142bd804a2b5a15dc02515390ade0128af285530094549424b804a2b3a124c025158909060128ad284770094572422d804a2bba10fc025154508560128a7083f3009455841d9804a2c220e5c0251529071e0128b048383009458341ad804a2a920d2c0251531064e0128aca830b009456a415b804a2bc207bc0251605034e0128ad080230094008403da6761a1c3b040378902447200cc0d31e623e9426580191f3a4e742b14019803203dc13a8f5c80333e3407b8f5d01a63cc421982631ee205f42648019024613942718037109e210c47b856d007a3e92091c47f00bf009427d403781a63cc426784dd0309006600c802b0bea03dc7ae80d31e6200dc2e884331f3e008421d840110861c149418fa900be5c647c0833d048a003cb3740f781a608f417840d3804a034c352809b23063e747d284c501ed00f628f8fa28033124c00c8e8d1f39006622d8fa9003209e47ae87211f1a3e9419684c51f090066349812304f23d747468f9d007a116c7d4832d05ea1fcc42580190bfa36f47688fa1097609247d2401984f23d747468f9d08b63ea419682f50fd64a0c00c8f9f2e3209b47b8401988b63ea419e82791eba3a347ce803d21360cb455b837102b63e0434c80191f4906160ab8fa082b72d2c979809b02b63e8a064c05b0111017e19f805f0191048e1418f8c823b108c98d890882171a6c2b141059cde1c32073c1c12352469423a8f82819b034c34d408d85623cf202dc621002f0b6c0738017011a1a140ae811d019a016c5b440cd89e2023420980cd0786039c0ae8073020a0c6c3c88123280a042a091c11d011a039c342805a823b04740734105802e02341728ae1155e2b5c53c8ae3115e064a073c0cd011a104c1ff83f50e760b94532801704320f0c0e5883d10e213c40918ae1153a2a3456b8ad90f2220cca0e8add09361cf2066c08d035a061400b808d0826086434986850056033487882810e3a09a47ab809b21c6) (q (ReplayFast.packedGroup 6 0x1b9c102820900fe1ed43d988870faa14e4294852126f101fe0c980db01ba08140a38d1d03ba004c0aa8d1b0232345c2ab8d0513da27a4039839d0c56030403c89450d821ae435a892103c6184c373810700fe07f4464972d0806198c33296690fd2208c4ba800906f63464281857f0aca15e20fec0c10fb607f4294852111fd01e637388df11ba1ee40fe88c5020e042428185012e5a01e403f80db0f42198c33286530fcd078e06086c3029e0f944a288df0fb61ee498141dd8232345c0a38d1d0dce064c0e682db09e2309c68980df03ba0e740f18d05089e4f8c060931e83c713d40e641dd839a13c468981191a2e064c2fc819985f613d4682414783c615640c981dd0232345c00982fb1a2613c493841198a9e15442a68d05028e0e743158119030e1bf40c980130102066427882db1a26309c07092ed0cda1ec498585ff048e0d841b2947d0089051e2a7815d028e06662a68d1b1a3a004c08c81931a0a129415483651479051e0aa8d1d03260574009822509ea13c46828d1301024bb43da87cb197a011208cc2f71986051c2fc816f0326046461380df02aa06640a58044828f05541748d1b09ea34141ce81930232309c06f8cc30aa2051a174c685023258b40ee85510a9a12920f1c5551a09051e009816f028e066208cc2db0232064c0f1839d0c560ba4182cd1301c21782174c4ed1a0a0c1468e82db1a36330c0c9929905d10c160ee8d1f05b6195c68d41e385b6346c66181930bf2078c0c985f905b6046468980e10d760bde2a68d048233346c08c80732c59078e2768d052532180208cc15503c6346408c82e98aa2004a08cc39d0c56346c3d888690f6a1f2c6618407032605bc0a395831a0a13b468980e1275a046424d81b7275258b20f1c39d02aa1ecc3ea81930afe06ec2a880130182078a15bc2b902f90aa6309878f0552232c47097b72e590aa63dd87d10d7608243e7404598fa011432c8c86808b0cb41548b3309ea31ec2788c7f05f6320c2a7832d05522ccc27a8c7b010208942788c7f25da1ecc46787b1111a1ed444087cb05f6320c63e8691156e20c463086fd0f0e0adc0398c8b19021b6421a967d0b0e14cc0229232856f1c945cb82b7190a1ce43a28c8b177a274464042b78b064fa2154c2a91916197463e42a9803e0cb40ae84f518fa2e5c63d8c81018610d42788c7f14ce0384b50839312ea321213dd3a11df63f6c1ce81db06950976ad18062849750ec95281650db2007c48684f50aa23e1c077846b1802480c02d424992ba1ab43ad420f80224e7a105c0110b890796062839c83bb01cc00880350199057e2159766821700443ad843b273d03363b1801188b6004438f80cd19e61082066c20b0da21b4c20081e480231b4c0af838d0eb21564085801104920334039871f0aaa153c22186ad085e060c12e825b1f6a07745a1415f84161b44369815f093107760108efb069607741b342078ac61872085c0730b390046369801124fd014683f8f6b041d004638a8051002203443ac800d0da25b54085854f2045042e03980510022003406896d50e3e002c36886d3040e03f40b6800f04161e9c131855905ce0d741f781d3043a153c0c440518da61b44006800f00a2013402487150b1217bc12480cd00e61c043b087390a3618bc0858c0f0e1a51141ce94bb0ac1082e36886d3041610c400f82e3049201cc38a871f0aaa126467992db088605f44a484f1006604141e3802084930924679871f084201cca1d84950492126439b87390e761c541cf871f019a1b4c2ac854f0736537c13584a1181e241c02084fb0609092636886d30802082c24a805e83cb155402f40cd819a126414586d10da610042ac8249049634845ac81e51a120bec2a78d2683cb1b44369820b01aa0a2c124824b080234840398bc503ca09ec3d88869275a126c066855302aa59842c18d2884f70a2c12583e902a90926039855904f609241ab83730e3e0bda124c6d30da203343b083c304160354103819f01be092425c815484931b4c3688401019a07943b083c3041603540398be92eea132c0aa41e585520ba414586d10da6081c10580d5033e10040f2824b1a42088406f824902124dcc3d881b9037621a46748d291cf24eb2124c28b03ca092c15480c302a9079615482e90da21b4c103820b01aa067c200807304464ecc41e88350fb64c2c18a82b722760a242ac8165092e026c0f2937f02da06dcbdf8248862b0aa417486d10da6082c06a93b307c620f2154c2e905161b44369820b01aa100403982a9178a2fa4114879308365dd441e8871275a130c0aa42e984f60a2c03982e907b22f12174c3e504f70a2c0398b9d19020f7c0398b9d051609ec0aa8c8101aa4ecc41e87b90ab22ce419f80c31d3e174c04084ed192109ee06686d10da6082c24c40cd851601cc39d8739019a2e7419f8c751902160406a8793086e20f43ed91db079206e4a688154819b09ec41388350e761d6414580730ab2160404b80cd01aa0f149d8427b8da60e3439c873b0eb21c943bd828b00e615640b280cd078a026c2cc857b07460ba418a85c30b3e0a0c13d459f8bde1c7c2cf45c3975a2d1a2cfc02b0ab2059438081910aaa09dc2f5951f003245fca2291c48b031b4c2c0428b85c60a2a066c165019916665a881451771160600f877d0ef613d427881550886) (ReplayFast.packedGroup 6 0x5d634986211ded05ae01482db0c4205ac23782b705721a4c27897cd2cae330415782ad1fb600ac26885a508be066c35f41718b22434477b416b89ea016a0a0c685027a0324310802905b61a4c8c18c6f237e330209ec6210d2600a414382db05c631bc277843f003e251c9539307041a16fc303845f04e600aa08ec0e10cce089408486570f621ecc64b88690faa136424d813d17b20f940a2811d03c206ec9dc8d60827b195c09d874d19e904ee11293f1024b0b5c61f411d844a2f6467a80c1080a4fc40dc8c3f027605c40b78d5d147a334a08dd7cd2d8e0b5204fc09f1f1e046ca808f5a8237027c7c782af23063cba07cc07f02c9027e07c811b0866027a08dd26501f2323c7ad811b055a006208dc0f9191e5854ba0409fa2ee098c04f40f9886603e408d8279013d046e13180f9810a3e3c7ad9265055a5d0400c80f9058653bc1d38f7f063e3d9c7cb40f99eb604947c7809f08b60e1420c80f91f1d027e7b78f990bea08bc7c785d708460a1c04f8c8f2a5604fc7c984bb0c76046c4718843114e1a54a8f8f9b0d321a5c7bf8f95027a279cb21830a82370504042409f850e3e3c04f816b010a300407ccf9b0a563e5a04fcf8f1f323dbc797811b05124f942fa822f0bae373447b8843108a1e5c941884f0f3605d47c884d325d6558c63694c914421b9c333868922765654404809f0c7612a407c872f023905d67c78f2f11ee05f4421884f1e5e048c26784dd02ae3e4a0b5cf8f028314b47cb411ba4563cba07fc17b00ba06d207dc4d30e663a3c77d98470aed03ce02f84cf145102267ed976b04ee1e147dc407f8aae01760d881af02ba154402e82e30ab201fc15c82b71e6e092c0aa84d50d260f2c77383b1195901fe02e815d300a0174bb8808900fe568a044c1af0aa20174bb8817d1e6e1a4c9d0405d81e6022432c805c81e75dc42c6805d0ab206bc07d814101e503ee02e84790b1a5dc40d7855101f503ce079805d0b1a5dc40d3855900be06bc2a8815d01fe0404a61826d21361c34270821d0d5617ec08d40ffaee2568c02f80ff009a454401a917e81ff26ac43740f38b1a017423c81af0aa203fc0794141af024e8207fd77101f7063c07f40f38ab22adc02e858d2ee2069c02f81af0aa205740a08b9d067e03ec061868125423f6c6e480f3097e12d43a0897e828301742c6977102ba08d4b338659173d03ee06a8b9d033e0cfc06f9799018614ea02ec5590aa205741ce815500ba07e46508c8d193a2adc37380fb180a5e64c4288c90f7207f207dc15d035e017c2ac858d00ba15440d380fb08f20edc0a08c8d02aa5dc43408dc9195a09b4128936e82833234bb89781046a3f6a07dcab7193a3234650847900be050435a890d285229ccc42846b180a03ec3408639043905066508c8d193a2adc632817502d6184c0aa84792ee205042cb8cad06de09e484d807905ae17ec21087ab2da505ae37384fd1b9214e4330923b111105060c782031b923eaa02ec15508f21634bb881a70ab206bc2a8815d00ba05040b59469032611ac101860b121a37246f8850c832705740d785510ab211e402e8141034e16340b5819300be0664bc08e1f03aa20b20ccc15d035e15442ac847900ba05040d3858d02d6064ca3481552ee20fd408094c30a1a426c9ac4193a8d25dc421083c70326008458d919b08b60c5c5e8419388d6080c305890d033105ae1ce84792ee2064c0b5846b0406182c28792c9033337c4a4b4193873a11e4bb881930332068439d93850eb65e0470f88e7198106860aa86d91dce47947dd858b0ce9066623582030c16143c30283f883275dc41f786d91dce0664235860b1306609410e414180ba05741ce84790b1a5dc42ac81af0aa20edc0a0816b03260fbc36c8ee70333122c7b941938b1a5dc403c81931fb6134c1ba822c8327116c01a416b82aa10841de807920e20f6c4d3802106ea116c6c2857f112105060d7855108f20edc02e9771034e05742d0814108420f1c13680208283069c2d081af0aa211e41db805d2ee205741fe815d07ea040413694c32cae134c0b6831301cd01760aa815d073a11e42c69771034e156402f85510282062c04482bd1a7e351426a878f084204041e1816b199a0edc1a2805d19da16840dc826d0c96607c4d787d7258101760a083ef00ba58840d084e1148105ae36186e7057a08840ba836b0e16237c46b87db1116206ca4285392d86350427e94c719d901766a382bd1a8a01746a04147981e3db425a41198a461a34295976680ff0b8c10c407983260774039839d00f201fc44487b70232341404080c1020d046627681dd00e60e7403f88890f6e18ac182819280ff051c68e81191a2e01e40ee86e7297a13f403f816b1a32111c0aa407f82aa06dc08c8d1700f2051c68e94bd09fa01fc68d817103160774039839d0c561b9c0c984471a3207443d3855d19ca126c27684051a260384a2d407f80f2046468b819309e20664689407983ba01cc1ce81191a2e051c68e86e70326004c2ab8d05018201e416d84f1184e344c06f844f2bed01e60ee8073073a064c00980c10232345c0aa85571a0a18ac0a38d1d13d227b468d861300f2251435a807f02121ec43dc888d1192100c15189751a3101fe68d80130232345c0ee81550aae34140a38d1d032627b44f48073073a18ac0608079128a))) (q (ReplayFast.packedGroup 6 0x7c02f41a1803e311a0ccc01f1941063e00f8b8082d7007c69b4159803e316a0a4c01f1b5904de5fd81d88213007c271805e820f0dc41ad40f789c217c2078c18501822f2a058c477005500562598a49002a007405892b1043903ae24285fd0235034e1a780ec8117448415390f680d72ff4b5d405b82ba557a014c1db0ea2056200fc69305c6188416d84f101a603ac01484f50292016c00f817d00d63f6c04596a12ee2487408689b1142203c49668c4b18b2160c5c840f18f1a0f8432e936d27a501ae00f84f500b6052401480eb01a613c416d86210d26031406095bd05720e741b285f9010201aa045c17d05123f6c2da96a1243a0f0c1f083df07b22cc4aa18ba2803f13d402d814901a603ac11484f105b602ec747815d003e022c3d887b7261620ec363841508360d9407b876928a20f52045c229020e0424aeb808101c22c9a00fce8f02ba022c00f80bb09ea016c07580d305b60f84153813701e2317486b8b2c826f052427a805b054e034c1f080bb01d60b6c1b283d5048e03dc06f85852bad03de045801f18ba435c0c740f181be575c2d48c0680d708a417883c3082a20f43dc92ed10823102014c4f105b61a4423f802900d611b49cb854513d500a60a4847f00b61884349817d029213c426683d506ca113406980eb04520b6c00f808b00521ec43db886910761b1c7158d9d27c63172014d1830176034c278847f00b603ac11486210052042408380d908ee11b469c81ed1d1d03ae27882db0c421a44349813709ea052402d8e8f02fa03c407591e325b61cec0ea40eb81d603c43498621029213d402d81371d1e05f416d86912742487496d96a126cd03ae3498621029213d402d81371d1e05f414480d309e20b6c17182fd04760e740b5862b07be4c2c41a841501d60d9486889b307aa05c410640f1826e3a3c27a805b029213c4310869301e20f54be680f70572480a07bc4f509e2052407883d52f9a1a4c310805b026e3a3c0be82db033219744d8810d034a160c07b4199826e031c32e81a481e304dc17184ad01a60d940cc8417271a03c43c6839503b106660a4813705c620f443883ff036d04de039814905b604dc0cc883d106a21c498581d10342056c180941f283a5cbc07b849b12520c6a0d0c1d1029204dc0cc883d10e206dc41a930b09e20b6c310869309ea016c0ee81df0cba13c416d82fd02d60ae49f1828904d206820efccc10cba0a240b541dd80b613c416d86210d265f3490783d5002e05f20e8c4f103b906de09b84f10c4200a43428019036e07449f181dd85ca197411d41d185b6069e180865d05f904de1e18136833313c406981d105b6069c0a486210d220b8c34980eb03ba13d40ae805b05a2089c324841503320764149903102f9077606993cb044e19742fc41d185ca4f2c0ae822705c1069e180815d2796089c10a40eb8d0a00a43108019036e034c07593e3034e21cc144880d20064d2412383d506ca105c9c6878d033106de5348f77025104de06984f105b6188401483e105ca0c0427a80eb00b60a9c0d3847508e20bc48c184bc81a713c416d86210d220b8c349807901a60b6461480c501be06dc692801f09ea05240398d07178605f411091bf281e1ec409b8ce725b61cec0e889b103ab151445a41d18b064ee469141b785c6197403c40d385c601e416d802901a61ec443481b705ea031407084f500b60744616849d09ae11c41c98b870cba01cc61741d185b60b8c0db84f500b6052403c86210d2604340be801f0cba30ba0dbc0d30f6221a4985866d01d60afc9a493e30512091c0d0c62100521a4c27a814900b60f5423a817d002e3d5a069c2e300f20b6c31080290d261a1406980c501c20fa46558107044a06dc50c81d103aa11d40d041d580ea188401486930d0a4f8c0d38873051220340be89af269203245d0847b03450746590815d170d069e33681a727c506de06982e300f203146558225003e3a3c0ae865d16bd034e171807901a6007c32e818481a713d402d814905b60b8c17a80790c421a4c0be82892b2a127408680d2834f18a415f41a189ea03220cdc08116bd066600f808b03b1064e1568fe2831f007c747815d165905f6b7f82a12cf505d674784d1002e2ff42a38fb482e30b3c4f182652c6505068a38f3e827b0ffc99d801880771124088803a8097173490f85232e8a26bc38288fc805313d434982db027a3a3c0148c6f237e05d2014c13d073a0b8c03c82231d1e0b6c014827500961a1406483650d2613c41ef8ef7082a0a2441a930b0282004c0b580c101023cf20b5c2fd227608ea0a0c13d1d1e1a4c01482751dee0b6c1ca83890aa206ac0ef413d85b60b8c014827500961a14064869302ba04f403c8013044e0504278869106ca3bdc0b885910b1e288c3c389b313ca483c37081f3019e55ccbb888eb156e595c19083ca8283007c00b869f00564d7c52a94a5197d04f6014869318de04f400b869f09e207c209ec69318de3ad4bb884f12d1e4d02025c281005305f4342813d019200a41ea816b0d2631bc02591a702823f6a025c17d02d61a4c0258c7882fb04f401483d50d2605ac63791a701761a1406493a102fa04f4221417d82d61a4c637813d02fa4a3c05d869302d631bc09e802907aa469c34293a1019105f62d7800d09e212ca09ec48902d61a4c75a813d02d5) (q (ReplayFast.packedGroup 6 0x25d43ad87370e761cd400581730c12095c184826300e60154135813a801701cc221928f0b5a002c006800f031a098418781d305ae1ca2032d6a101f2004412081150eb24d6c039806d01e6019412a807109a626b429240f381f2004408a806d010a1d649ad86b5078601cc13082d701e6025c292851705ee10543c988391076236446281252e5a184c3b98708824b2fbc55b40f381f21d649ad8261002203ca08ac75926b6004403992a502ca0984079c5510596387a036c75926b603e4036826105ae004459f8abb0eb201cc02f8681117a1e1c37f85511276240c08a812480db00441208073001601b4032825500e208545ab864b09e6091436a80f281f303e40c3817b02f2082c2ae417981f2124c244810b09da0d64129825b02e60a8c068417382f214ba07cc0f906be05b43ad873b02e6094c27682ce82e703e41af816d04a605cc12d852f04da05e613185ec82e705b43ad8735251e003cb39821482cf50a42e0917d260e568a07cc77b0f021bd437e825304b2059c2d793670bce17a410a807316ae192c07c826b00e63a3c31380530aba13b41f584f7095e1c3436a815482cf4d9c37a86f70db5053e1bb83050332301487d81f881133a3c55b822d01120b4a0a1c00d29be09140c1413b9d1e08d47ed8304808b2adc95980448267025c09992b303b207540f8822125b104ce13981df040a4b640db412b90220f4c6394127918e4b92063c0c70cb2072a092ce8f2ccd047652c8b4d1705043638086d881bb0154255881281b706dc06081c681b3487c1958858819344ac4848fe48053175401440c38396195c0d2407780ea030403b40bb85d20e7203bcb190cae078a03ac2d10cae083200dc1450f26259a004c00916d6156403e8d110036359c1ba8c968037006c03e8d11058203241e0883911b21e4c0048b6b0aa235742ac97ad1acd006e03e8d11058203241e0883d0f7220e440f888700361e4c0048b6b02ba2f6450b805d1a8e154404283bb01863a7c6ae802d2bae301c03a820901b6037407f80bb19a5006e00d8c3f00ee359c03e8d11058203241b283c1106e200441c881f0f2600245b5815d17b2285c50a80d919a61ba41348281192e28dc09e817301825dd46a7953505120acc11f93d3065a0e1a06cc00907122daa05dd4bf0dda518c2fa94f1049e04ac29e401b803601f6160800916d60e3c210815d17b2030464b80771ab2355c36c8101029e02543998523012210a203bc0090ab22daa004c2c10192062c112800906ca01f403b874d17b2325c55480c106ee05141b4811d1ace353c16b8c3f02ca037c05d81e719d502ee37a95bb0816153c210874d048e267cc35846106060eac33c898309023f3452d81172a3e060a03eccf50582032403b833f027501de004831b1a210026064800900fa002405d809f00ee33d40c584210e9a119c5ec8491192d02ee03b8cf50176107c06c93430d3e07d206cc00901760a0420f8019192e0f945ec40779ab2325c03b80bb0012052c0ce87c710360e0c64b8cd305d65b0cb328d5d0a9e359a05dc009019201f668887931cfe35640a58c9680ef0e6400482c10192027c03b8d110f260c5203bc18b29be09dc21082d704e20a5c30c40098582032400480df00ee344464b807d1ac202ec67a81bf01b210841e1881481b30b0411283830722334c2cd8d66817701f46b0800900ee344464b82c101be03243348409044a02ec1c1839119a6359c3c586e902de21b44038133024e4c7439281bb05120fec5ec40bb831601dc06c8d1080fb062c03b8d1100fa33d405d80d98e9a149205dcc970582089406483830722334c6b3878b0dd205bc9ee8d5880fb002403b8d11192e0b0406f80c90cd21024112807d07060e446698d670f161ba4175886d02f2201c1d0813280fb0ad416080c9021a000405d93f080ef0024209801b856a0852004c1251a2230fc0048d67192e03243c9801b19a605bc0b3814b1ab1006e06496971aba006c6ac4009858203240928d11078220e43c98c3f00ee01f41128a17142a3edc307832d192e5ddc4368cd304a60d0460380d90412215c0b3814300110d06160833f818a351a06cc0c90f260b04603977501b2353c22c953506f2250c6ae432d817a036c603431b86e6325a18ac227083a20e43e589992989088e0ae8d8b00f2004c2a68d832866055200dc14b06e6006a07dc22305ed007e00f80fa81e7007c0794305803e164a103c01f040d0bf600f85bc85f7007c1a64123803e048a06ac01f01a90bde00f866a85eb007c37d40e3803e038a0b1c01f02c50ba600f848a85cf007c2d142e5803e171a171c01f0a810b8600f8dfa85b7007c2ee421b803e086a16cc01f0ba10b4e00f85b8859f007c2ca42bf803e15f2155c01f05550af600f85628573007c16942b7803e152a151c01f2e210a4e00f853684e7007c6d54265803e426a128c01f1bf1092e00f856681af007c06b41cd803e0732120c01f165d07fe00f81fe8477007c4ac4229803e13e2111c01f2c6d088600f8d328433007c3414215803e0b9a106c01f0681081600f8b7e8407007c62b41fd803e09020e5c01f039507c600f8bc683c7007c58a41c7803e071a0e0c01f038106b600f81ac83c3007c61041df803e36a20eec01f171d076e00f8c1483b3007c5ad41d5803e34c20e8c01f17f106de00f8bf680bf) (ReplayFast.packedGroup 6 0xcc0a68131014d02d64e5826d1dee028c05283650a46400c13582d72e8a00cc0a681310c6a0cc4320801b01ae133c4d78349252a0e92053c0a506ca400c01986350299028e136826b13963bdc2918859014a0cbc1b292530b96028c150804a814b09a490f40a3a4a6272c657852302fa5d9c0af856a811302b421f92dd2bc202240238017012f00cc31a8054811302b496e804704d2014a041c071308e01fe00f86d880e301d4c238033230601b4032805525a601c203dc7e11df501d60ae84210092547c131806524fe16c424f807500f501f6019836906ee337467091930a2901eec23918300da142c1f8854300e101d6c23918300da4b14083835d014e02b43bd8781277e247c038c95d05e901b638e858d2b161082035c495022d019603283ed1d1d019674781c500ca0e0c16b85b3087e27ccb5283be80cb1d347474053866a00ca009c01300a31964005865d031d011600586d880830f9c019403d801601d201ace990add00ce005821a803f0e442a78421001615642aa828b006600d400f85eb007a50fc143403d803e097c00583910aaa007c210854f0ab20a2c16b8033006a546c8b5401f80160e44210854f0ab215541458033006a007c13b8263007a257421787152e2a54942f493050dba547c0a184fb117a0424703829f0e1a48fc021403d80160e44210854f0ab2155414582d7006600d428c80a52c421bac1fe81f30f9a547c09f86a90301007e00583910842153c2ac855505160b5c0198035007a007ca86800b072210842a7828b05ae00cc2ac8555006a00f400f971523a6011400f821107220be400584210a9e0a2c16b80330ab2155401a803d2e2a474c1099525050e098403586d4803f0e4414580330a9e156416b800b0842155401a803d2a4a01049a9930900a2014c143806505f201b400f800b1d1e09ec0de836309d23f4a036c6eb07fa007eae0801f04750196a9297150ae60d4c10e8065093218d489b932301ee3d341fe406589ce0862029c3910a9e156416b800b084215541458033006a00f438a94df04e2381c36a405180160e44210854f05160b5c01985590aaa00d401e95250e2a01ec4518183008b09c436a404190561464aa2810f04260e6c17c8444807b1c8c4c4895d0bda1bbc37883eb19de5884229403588b60a1413682790e323a347a1895d0a3205fc02a807b05c208a48c98035012a115c3a88338806b464c040809508ae14ac7a4403387220a2c21080330e3209e473b845b0ab2562c4b68e07023100ce2ac855507221084233958b05ae0a2c00580330bd6013460081650472391c1a184e5195a08ea019c5590aaa0e4421084672b160b5c145854f0e02002c1438f3708f225b40b2916b0e9a4e6414b923f00fa00942c3868c804b068cb6989af1dee0a34bb3401b85960862006c5ab00b23dea005c00d00161d8c3b080cd121a16242f3938f094e01cc16b803d0036271c1ce80b702aa15442ab807f0d5a135405a863f00a1006e747917e801b002c3b180cd121a16242f3938f094e50540398215285e1084747800d081e0a0402f80330e1a13749d0400d80161d8c12f94250e0e4e3c0398e8f09da041405b839d0256004a005c00b04d2003200ad54100bd0036006801100e6002c20f8034801b002c20f800b001a155c1cb8073012e3a3c27696f106ca0f0c244854d006a1ad43ac816d07ea058c01280d10dc20054022873d0e1a05541ce801300f2141409980c1003500963c082c729510036005800d004a01cc966816d26ad009620f800a801b002c20f8073006a002c0d985510e0e116c02f80172d420094006827500a5009627194191c3d00360d985512de21c1c039827b09aa1c3427084511fd61312005c00b004a00349b793c902da4d9a006c073008200940d481270aae017c03f800d0aa21564032806d09c20fcc0a38895010501b638681551c3e0922032c1a9024e09dc02f868109ce137c515870d02aa028ca5886d4808300942ab805f00fe00342a88559001603fc9b193ed036a05dc032875902da116c4158b5d00da1a0426f804105f604041554041808245f40aa406d8aa2155c07f85591c3d0196012807f036a05dc2ab80ff001a154400580730eb6566c4ba82490e761ab49c0815504fa01fc9f6855701fe15442ac83c305ba110412e82d51576040402a82d8801b155c2a88559295e5dc412f82a1251e1b3402f80ff27da566c006814709d50096005806504162ecc03980710eb6009412481550aba3a3c276904e804b01c43ad873b176601b400580732c8603ec59e83dd05ae28042a68025073a03cc8f78cfa804b017c0398e8f0eb61cec4ba959b26ce0f0c38684e104fe303c31b895d0aea50f417e8081004901c6b788bb300da002c039875902da01c45ab845b1d1e038c2a6964301f60f7416b829901f222f418c8267011203cc75a80c50c260c141b180d91f7d03e602f8e8f09c6137c044870d01e7053c00940e3ade201c42ae84ed092a038c6ff82d70545038e27d85e9030501c659e964309f615742f4965480db002c03985c11d1e568c032ce8d295e2822005c00b0216155c27680f900e601942448167167a0b5c2a682a31c3d01963ad873b01f2075c4ba800b0aae01cc0b284ed0786098c02a83f505ae038c244895d05b1002e032826d00150196039800f80ba0592005c0f900ca)))) (q (q (ReplayFast.packedGroup 6 0x31bc0719063180203341e74005842a09e415a80e904ee001404f82b101da038c79f40ed84ee027c6008f27019b0c9c0194005842a0b1c13c82b501d209dc88480cd0246133c26e847704ee003c15885cd14c23fe481e822f00b217d42d584270c761ff494187f911521e8c45886150cb2195c251855f000a411460087151f9606541bf80ed2029001619480050d2e4054358903e81d309dc884800f003200ac51d847722ca16ac09187fd099e13743d1815723f103962f58034814316dc96e4099842a00d40418099014202ce2a78866814312c401a4099827e028410a4035810603a40729003050202bca888099035e00d204cc0b500a6026424c40af815e02ca072c0e9007e0184041800f050201ac07280b500a6040c353815d25c60c2a074c083001e03ec3b380ff0306014c0748047052103fe10a9183010601a4141871f0e360e2c05685e500661c7418e40fb81060334034800f20060bc407d80ff020a0a1c1ca803307b20f9c0cd8184820b03ec007810481ff01a4041900301f6003c28380ff020b0e4414340ffa006003c10a828707161c7c38d80330bca0abc93040fb88b61d9c141821501d20b1c4148196812f0ac404b40f9aa6a046a079c3a70a4e0a72077c8672cf502a601980190056141c23b81b1013603bc19b831f015207dc2d382af202503be2838337230655843a3966f29f103a692c803281c70ca40194023801e008a06bd53f03fe195c08e40bb856e017a054c129055e40ba052c99b05363db46e9408380160b9203fc00f0e46381c2ac814280d3002c11d40418502107c020801880970cac04d4025829a487a011d53500bd006e10a82b50bea55fa007c0250d6a09a4131801b058603a410a80890842192c06b83ed001d006e011804b0aaa0afc1318083014a006c2ab893b09121c32025c01f01060094005801b00961c34773404b84c6020c134826b0046155c009939d0b95008e0128263010602941368ef70e0a09ac35a82690046172c42c9253065e012c03482a12ecd008e135826304da09a401182bd057e0ae40419003014a002c01983ff0a6205742a78b408047104c011801f004a098c04180a504da09ac35a8269001600cc0a681692dfe355a011c02504c6020c052826d1dee1c1435a85cd04d65d1413485cb10b2494c197802300960e042dd90f8804b09ac041826304d2009407180a901e6098c0418269004a038c052852301de01fc15f80270ab22d0a054c0bb015103ce041826304d20094071852308b609ac0be40ef810609a401280e304c6085403f852281c709a4131800b01060b0c0748215003e10841e180330db219ca012c2630016020c01280bb01c6148c052900308b603bc03f821505720afc1ff826b059214c40ae96ff0a9e343a03fc00b00fd038e00582c3042a007c36c82c304d609b4074802501762094131800b01060504157823b22a611d489f40bb8176035e16182150842192c86889b307da155cab78e0709da05c205dc2630106035c2914025817603a40128263010609ac054c5570151009607980bb01d2038c01240e9858603a42108214804b116c131800b0106006c38680a500661b64135854f1e6e0092079c0bb04c6020c07940e384c6020c07180f380a6148c074c3a70c95038e131800b0106179c36b8573003e1c5480182db057e0df205dc2630016022405d86d92376007c16d88bc81af002c068c5550db102ee135808304c6006c1578fe7011202d400580b70026172c16182150c960fb405d40b78016156436c40a98b96004a034c523086610ac0344097832640ba041c2630152025c39980b700ca107c3258e8f308e020c0429113039214b417a40b7842a0b2413582bf0572025c131801b087e3a3c5fe80b70aae15340c440b782ea0286950805e812f09a404b80a100da098c05a806501d239ecab098112a2902d60c88032814302840ae8e8e815b3d5c64f8d38814309ac10a82c304c63d5c87882bf0152006c009819505fe02842e740a9a512025e8c1826904c6025c029806d042a0b0c135826d057a0afc15c801b1326014c03681e902ba25c487880a1a3c2153c49d409784d609b4134826301420b6c15e8e8f03de2ff40448135012d028e00583fe81430b5c05082f309ce098c134806d087e025a050c26304d201b4044806505ae028410e8353110636e2050c1ed04c609a4036808902a6019405481d304da15b400d80a10efa4b4c2b840a180da02240328db904b60d543c385ed0895022602a803281070d940414025aece3bdcba2956b109a1ebc0d189af004a0ddcaa840699dee5d9cb7f81a30141006e04480b50036002c03f83fe803701a4320860309be006a034c26304d609a4044845b01460af41648069308e02b43bd96330dea1b62056c0a3011202d4135826308b609a415e88bd07da127c1648069308e085c1af82de814702d4131826b04d202244e580b7015a2ff405182bf01a21dec3ac8c0f0e8a0fda068c45b040e22f43c387152441028e05b808904d2611c05186d8816f02d4131826b04d202244e580a502ba1a3403980130b961b649cc87ff0e2a08042b49767006618d4607915907ee0a2c28f90f906260abc80b40b584c609ac13489cb1eae400c87880ad25ba3a3c02382ff032a029e0ae801281471c7c0418e8e8113098c04489cb016a02941b282db0146) (q (ReplayFast.packedGroup 6 0xa40ae835b042e57040268e468093004c1bb82e4808f00a42aa80370016107c0ae950104ee13b4000801300fa01341b6403780160344005810d000900a616b8047087e0194a77806d001600cc01b841f07220e0c23e8028806f003c01b96550005011e13a8074806f003c0c18070805b0854003802d008e030401b4047805a085400381e5006f155c01e402d805a0314060839c805b00b400584c9018e01e41ce88e502b500d65108f60805b0854003800f06ca595410a802180160082013c489205d008613c800d04ee0ad40079501027a0ffc99d802b00423fdc239902e8043008401980070cae03c41b9837500ee156c09b402184f20ffc99d802b04ee04f4019800d000e008401381fd005a03040f8402d800e11bc15a800f1fee196cb13402784f200ac006800708de0ad4007837306ea004c30d855b1162036c94185ab1fed00860b5837306ea004c2ad8148801b0b5c09f8021230609e46478277000e11bc15a800f00664caca8f85b1001a002c2aa855707ee2cf40fd93b915f62572006c5130056006404d802d032a0cbc00691688043003c01085b7163d008609f918304ea45f4647877d00c6012409f8487230609d48be8c8f010a10fc0aa98211e95005600b8286800f00848c180690066009c00a8733006e09dc13a932b2a3e00d42d6961f000e231c26040378042009c00a80170042009c00a800f050e0f441384027806600848c1828304f2116c013858d2b16011c1489258804f116c0028701097e09941428279050600cc034808900a65874030897f10fa070c01b8085066e4452010c021050609e422d803300b6487c8018523004e0cbc42c405b85ae0084019827908b60a0c002870104ca12fc162805b00c2474c02a8a4100ce1524049406780160fda030c2c7001e03ca02dc0330e021b3cb43925900a607dc1d986c3148207ea013c02112fe0a1413c80691cee5b4c43380eb0bfa14442348551059a1192010c021058e0b1400a82d7000a1c0400583af07fe0fdc3c3815d075a1522011c2af1f890086002800f0042008c2f582871dee487c1cf80ca804701a4002828104ea3bdc07797450c26002c2a88bff01aa004c29180810d7a0702010c06900420a0404e4021801e54d403480050e02008413b8ef72ece487c38284710a4626bc48695de80430004034923f10ce003ca9a82d7000a1c04013401585ae01a40028701001e0054a9a802300d60084924900304ee002c88480d70aa2219a010c06905ae0054011806b000a016c309800f2a6a1c040308003050e006401080672a7e219c2a881fe80d70a0413a80ac80c30ab4034800500b6008c00780152a6a0b5c380806104ee01ac8788d3908e201cc045815d01ad01861538069000a016c3098023001e0054a9a82d70e0224bca9f88670aa2002c03081ff013d016e011800f002a54d416b8069000a1c0401582a721fa09dc13a892f230a219c013c5510016035a011c015230617ac8014015800a1c04037801505ae009a00ac06f06ca008c00a82b5001e0a1c02d807b0bd603a203dc02302ba0b5c019800b19a101be011818b002a0b1415a800505ae01bc13a8451071206ac0d886430066510403d815d0152184c125407b801e01ec8c1803900fe006404d800d22ba0c7c872407f99be0f341ec94a519c501ee00782f124a600344d1843c80df008c00a800f050e540402d8069013e003c14395db00cd016e02480ab00b5019e01584770bd64712030c013010207f41f081c08047008c00a800b05ae001413a80332a0208ec030802b07ce0f640c28b5f02d60ddc154406180661c0430982e70026027c040847703fa0f648e2402385ae005404680050e020e5c011855c807f003c4d190e480531b6418e4023858a003c4a1401584ee0a04011801500c206bc16b8028802b0b1400a8023050209dc05a83b5076628ac16b8029007e10e2014c0050e021b3c2c88d0f0c260b9a00ac023015e0a0413b82c5000a1c04007829d0b7e005405a802914564b8c94f830e802b003c03380148053008c1408277058a0014380800f016a191c0a9964309fe1572011c023050209dc00287010016057401483a70066119c36c805480530b5c0579477058e003c17780ba80470b5c0514005800a01ec00583ff00f60854011807b042a0b1c0058005010600a41d78a22805301ec10a82c5000a01bc2d791d3043a057405080290106003c143807f25c6200c37a8c7680df020c005807b042a01bc00240a18106002c03d8215000a18b4050806f80de0fda050c07b0622017a037c093052a10b2014c5eb00f609e413a82150106003c01480492a3e2624050402980f609e413b8215000a020c034806f01660b1416380cd1df63f6c6e282771df6002c2a793bd0fca0d2c08980e712ba00a41e540cd80f6085405982c7058a01bc041812309ba002c2a7870d0fca0554089895c816701ec13c8277042a020c03480b3247d01be03d8279000a09d413b8215010601a40079417180216b44c4806f01f248fa037d4170b5e00cc600827904ea09dc007942d23a64e1cc358a41041e0ffc3ff81eb00de026626983cb062e039a046c00f050d01ee00f8082806b01ec2694005806a09d4041801f006a09dc0418069042a09e404c80e5221202cc13c8215056a03a413b9109000a09dc046800f05622984821812309ba) (ReplayFast.packedGroup 6 0x2600780090aae014200fc00b0099003e005804d0316002410a803b0066007c005819f0db211540b2896d1d320fb43a684ed070603f41188251194500260048215007600cc032801f0016029c007801305c6040436c852300020c8a007c00500661b0c0cf40098066067c0a5819f001e002c00286bd00c2056400482a90601003e01f8225042a002c007800500624abc0309503008230dc0238c1080830854030800f00160204154815903b6080c0209642807f002c0d3403b8016010c0538043007600fc026c1590cb2312a01fc049002615440cf803f0cae077201fc0050d7a06e41eb858b11da23bc46c87db2f8600fc0d640438016010c019804d18320e0c02d8420809b007c62e8301044a05643c7816f0dd24f740cf40438cae19740d0403f843e251415d403b8016308c0f08655183900de019814506ee0004042403580022442018c78f0f120562000c03100ba0002018c55700030054000402f801a0852000c001004b1c040024001805a0004014845c80031084018804d282e04bc2d68001011e0d42000c031282e16bc210826305ae5404026846700161b64036802f0066009499b956f21da2694a37829b013203dc000870d008500c62108467011a00be0068215050610840128164805b001c10a40278c260742010c3331d35006e13781ce801b002c0068006802b002c006c493001e003424a82870042005401380170035009e5ff9178803700b400a801b045e00340248215056a125423784891ebe068ca698fe300b216acb1395e30bea1ff494187f90c9e02f442a87ad10961e8c458847f01921094b3888a90f3214d434a811f0a1244bc246812d0a39006e006800f0912439a00ac02d001e0abc00a801b09123fe200dc049042a00b415785d9002a009c1638021001e003424a82870aae11bc2448f3329a6006c38083f7072e0ebc14a8036804f00342449766802b0054010c02d004200340078129055e009c7fb918322c9009e24a8021003200b40068129005e0abc01585cd001e01241438557042a0ad423785ab00364a0c38087eb04860e5c01391831a72085416391830222245404d8e8529f2034c97a959c805b00840068049042a0ad40078035006200b4015847321c900b60188035001a175c0078049092a0a1c10a82b508de00b402c847300760b1416383ff07ee0ebc00b81c5148a3fb419e824d024100ee0248215056a00d4006800f092a0a1c018802d08e6005c77b402d802e003c7ec83b9005a085416382c507ee0ebc0e28295148a288c21980378db217b42634031806a00342eb800f009212541438021042a0ad415782a5006e00ec01f84731fe20b1c01883af277a288c7f983210db23ff2018c049042a0ad423982af0062003c121941108fe3fea01fc033042a3bdc16383af277a288c06783210db2451201dc02b08e600fa01bc035001e01240068495050e008410a82b508de0054015847321c6044404d8a3f17fe45a200ac00d001e125400a4035801a003c24a82870042006401a8017055e012410a82b5001e125479e8f2b08fe3cd41768659081900d6006800f009212541438215056a11bc7aa80171e522424421847f250600d2010c47f092600340109183303e0f0c0248215056a125423780371eae12f401d800f055a3d847aa8f69081a288432c95dc806f124c24a802123060034c0f800f00920ac41e18215056a11bc15682a72e9600dc03190e321ce43a42f9806711661e5c42188b12a4e236a033c2ad0926003401091830092133c74781cd254e0f842aa912d0445018ec0f800f050e0d9410a82b508de006c2d587fd0466215487a912b0692044401c95e301c205440e64037b03e003c89e90fd226643ac147898114a231ba010c2b1078600340248215056a003c24a82f11cc6163c2d584890466025a006c00b001a01241ff933b004100360248215001a00da010c02d04ea08540068021203d01861bb803280af148c42c832f243d01262a680290016155c0248061083e0e0c13a944d17fe015c019831d2ac20c1a030c4210092002c02dc02907f901262ab801f00160b5c2a6802900ca015c20f80330db2059402d823d04f2540403091bf009101860b2800b0db21b2420840498a9a155c0328057083e0004019801f0aae002c024405b801e1254143838506461214247852310b2487cbb38463135d015e00f800b05ae00a4210838304ea51345ff86770066029418e40478706590a01bc029047a0854003800b02ba004c01b804700f2088c11383e1279620e440c815500663aa4773814b0675011ea808029042a001c0ae870d09da4c340f994170b5e597201bc029042a1554003402985ae00a40128047200600dc007834702ba25b4651829b026216fc18583832ca9011e01284b6806f009425b8007004a00a45989002804b003c1f68025006e011c00280070e020a6414b84db097e537c155404787da009401b80570066107c007849505ae060c14b805502ba25b201bc2d72195009616b803700660fb420f8029001e011c30c83b9004a148c167832f099e21640ae8d0328d2559c19e85b100b611bc24a899f050e12144d7405b801e001423387010d1e0a1a023c033083e00a4023800500020ddc053404787da107c014800f008e016c16780610f02137c1b080b9009a5702030c829093d016e20f800f008e))) (q (ReplayFast.packedGroup 4 0x3a001c23d0022000c306808c802300ec008871d0066003400b9850802300cc000800d003e02541908022801b00348c18011001a08f400c801d0056006600c82d7006600347468003047a107c15583a9003600d412c8353009e04c40b08a1f090619f407a82ce80330064008c6a7001a46ec00894268033009400c802b8066003411e853f06660abc5174025801a122400c800b277a0a4c02f401d82d2014a00cc033001a05a400d400d801a00b4012803100321c7c5ff9429005659bc09c801d053500ae01683830429006611e8003000200e4141981f04d200cc19989150032026c0158a3f22d2016401f814b045619645d0403f800200cc11e8333055e28bc0018019286202fc0148e8e806300b4012803305060004018803b8e3e0112018c003047a0ccc48a80b1003100b60008025047a00b40294025800200940b68bff004a00b622d8030804b009400b8025006200b40328015000a00a4380956104ca0c32016c493005900c6001823d0119009600a8031083e00b200fc3371ca1000e24a800300020a0411e8033003e009405b8031806609bc0428337046d009611e80250066537c018802d05ae0364048829b052e26cc4428e848063537c9718033047a09bc06e8056803f1b3c192804a801f08f43c1911a8013002400f86570341) (q (ReplayFast.packedGroup 3 0xbc024802f000a001c014800b000200f401b80c2800300bc014800b006610841fe806500020022003c02f009200bc01980010052002c21083fd00ca001c004c0b702020c8c02b4007805e00a40198005000e004c1bb82f6800f004c01780070cd200cc002802901be26141bb852480070a0c0014007800e0022001c281001609d40178391000600bc20f803305ae0e0c36c800103ea021c18e4003801600bc1c886d9000600cc00a8011005e107c13a80010a0e0084007800d000a5a8c01340118016005411d400f883e09d4000831d070655840328306801b000c3a98754800700cc00880030002003411e805508b6) (ReplayFast.packedGroup 0 0x6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39958 : (runProg 6 (evenMask 217) (s39958,get4 s39958 0) p39958).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H4_R1_H1_R1_H1_R1_H4_R1_H3_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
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
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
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
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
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
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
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
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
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
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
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
  have Z739 := (m.upC 14 0 [6, 46] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1026 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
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
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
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
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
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
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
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
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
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
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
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
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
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
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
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
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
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
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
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
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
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
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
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
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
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
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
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
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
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
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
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
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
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
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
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
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3963 := (m.poolC true [55] [16, 32] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4393 := (m.poolC true [25, 41] [16] 0 0 (by decide))
  have Z4394 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4423 := (m.poolC true [26, 28] [32] 0 0 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4561 := (m.poolC true [35, 41] [16] 0 0 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4577 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4579 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4585 := (m.poolC true [35, 61] [16] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4589 := (m.poolC true [37, 38] [16] 0 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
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
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [22, 35, 44] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [30, 46] 1 0 (by decide))
  have Z5887 := (m.poolC false [17] [30, 46] 1 0 (by decide))
  have Z5891 := (m.poolC false [18] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5967 := (m.poolC false [3, 18] [46] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5979 := (m.poolC false [3, 24] [46] 0 0 (by decide))
  have Z5981 := (m.poolC false [3, 27] [30] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5987 := (m.poolC false [3, 29] [46] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6039 := (m.poolC false [5, 18] [46] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6171 := (m.poolC false [17, 18] [46] 0 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6175 := (m.poolC false [17, 20] [46] 0 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6258 := (m.poolC false [18, 34] [30] 1 0 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6271 := (m.poolC false [18, 40] [46] 0 0 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6279 := (m.poolC false [18, 45] [46] 0 0 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6327 := (m.poolC false [20, 40] [46] 0 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6415 := (m.poolC false [24, 34] [46] 0 0 (by decide))
  have Z6435 := (m.poolC false [24, 45] [46] 0 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6459 := (m.poolC false [27, 34] [46] 0 0 (by decide))
  have Z6463 := (m.poolC false [27, 36] [46] 0 0 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6479 := (m.poolC false [27, 45] [46] 0 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6491 := (m.poolC false [27, 57] [46] 0 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6502 := (m.poolC false [29, 36] [30] 1 0 (by decide))
  have Z6511 := (m.poolC false [29, 40] [46] 0 0 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6531 := (m.poolC false [29, 57] [46] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6577 := (m.poolC false [34, 40] [30] 0 0 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6697 := (m.poolC false [45, 57] [30] 0 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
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
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 24, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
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
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [20, 24, 45] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [24, 29, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [24, 40, 45] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [27, 34, 40] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [27, 36, 40] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 40] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  intro h22 h44 h54 h84 h86 h88 h90 h102 h104 h106 h108 h112 h118
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u24 := (R u88 Z1182 88)
  have u40 := (R u104 Z2030 104)
  have u48 := (R u112 Z2454 112)
  have u110 := (R u112 (R u108 (R u104 Z2491 104) 108) 112)
  have u128 := (R u112 (R u108 (R u104 Z2497 104) 108) 112)
  have u80 := (R u112 (R u108 (R u104 Z2498 104) 108) 112)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u111 := (R u127 (R u112 (R u79 Z2437 79) 112) 127)
  have good : Claims4 f s39958 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3528,Z6934,(R u1 Z4 1)⟩,⟨(R u15 Z730 15),Z4560,Z7696,(R u15 Z730 15)⟩,⟨Z1553,(R Z5420 u90 90),Z1553,Z1553⟩,⟨(R u113 Z2632 113),Z6058,(R u113 Z2632 113),(R u113 Z2632 113)⟩⟩,⟨⟨Z159,Z3710,Z7062,Z159⟩,⟨(R u88 (R u84 Z1013 84) 88),Z4748,(R u88 (R u84 Z1013 84) 88),(R u88 (R u84 Z1013 84) 88)⟩,⟨(R u104 Z1850 104),(R (R Z5535 u90 90) u106 106),(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨(R u127 Z2852 127),Z6270,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨Z354,Z3963,Z7215,Z354⟩,⟨Z1273,Z4895,Z1273,Z1273⟩,⟨Z2086,(R Z5692 u106 106),Z2086,Z2086⟩,⟨Z3071,Z6590,Z3071,Z3071⟩⟩,⟨⟨(R u79 Z551 79),Z4332,Z7426,(R u79 Z551 79)⟩,⟨(R Z1420 u20 20),Z5055,(R Z1420 u20 20),(R Z1420 u20 20)⟩,⟨Z2356,(R Z5805 u102 102),Z2356,Z2356⟩,⟨(R u127 Z3257 127),Z6807,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3577,Z6972,(R u65 Z30 65)⟩,⟨(R u15 Z760 15),(R (R Z4593 u102 102) u106 106),Z7738,(R u15 Z760 15)⟩,⟨(R (R Z1655 u80 80) u128 128),Z5451,(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,⟨(R u84 Z2680 84),Z6103,(R u84 Z2680 84),(R u84 Z2680 84)⟩⟩,⟨⟨(R u1 Z206 1),Z3749,Z7107,(R u1 Z206 1)⟩,⟨(R u22 Z1081 22),(R Z4806 u106 106),(R u22 Z1081 22),(R u22 Z1081 22)⟩,⟨Z1879,(R (R Z5556 u90 90) u102 102),Z1879,Z1879⟩,⟨(R u113 Z2940 113),Z6338,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u1 Z408 1),Z4020,Z7239,(R u1 Z408 1)⟩,⟨Z1297,Z4955,Z1297,Z1297⟩,⟨Z2142,(R Z5725 u106 106),Z2142,Z2142⟩,⟨(R u108 Z3117 108),(R Z6699 u110 110),(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩,⟨⟨(R Z591 u44 44),(R Z4376 u90 90),Z7585,(R Z591 u44 44)⟩,⟨Z1467,(R Z5113 u90 90),Z1467,Z1467⟩,⟨(R u49 Z2509 49),(R Z5844 u106 106),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3325,Z6831,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3620,(R Z6997 u110 110),(R u65 Z63 65)⟩,⟨(R u22 Z882 22),Z4638,(R Z7793 u110 110),(R u22 Z882 22)⟩,⟨Z1754,(R Z5473 u102 102),Z1754,Z1754⟩,⟨(R u113 Z2738 113),(R Z6155 u110 110),(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u22 Z261 22),Z3826,Z7131,(R u22 Z261 22)⟩,⟨(R Z1154 u24 24),Z4837,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z1933,Z5598,Z1933,Z1933⟩,⟨Z2979,(R Z6479 u110 110),Z2979,Z2979⟩⟩,⟨⟨Z459,(R Z4088 u102 102),Z7266,Z459⟩,⟨Z1344,Z4980,Z1344,Z1344⟩,⟨(R u108 Z2218 108),(R Z5756 u102 102),(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨(R u127 Z3164 127),Z6731,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u79 Z645 79),Z4423,(R Z7629 u110 110),(R u79 Z645 79)⟩,⟨Z1499,(R Z5139 u102 102),Z1499,Z1499⟩,⟨(R u113 Z2535 113),Z5962,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3417,Z6885,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3666,(R Z7033 u110 110),(R u65 Z115 65)⟩,⟨Z969,Z4704,Z969,Z969⟩,⟨Z1809,(R Z5510 u90 90),Z1809,Z1809⟩,⟨Z2806,Z6203,Z2806,Z2806⟩⟩,⟨⟨(R u15 Z309 15),Z3864,Z7171,(R u15 Z309 15)⟩,⟨(R u88 (R u84 Z1225 84) 88),Z4866,(R u88 (R u84 Z1225 84) 88),(R u88 (R u84 Z1225 84) 88)⟩,⟨(R u104 Z2007 104),Z5652,(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨Z3018,Z6535,Z3018,Z3018⟩⟩,⟨⟨(R Z506 u90 90),Z4158,Z7332,(R Z506 u90 90)⟩,⟨Z1392,(R Z5012 u102 102),Z1392,Z1392⟩,⟨Z2300,Z5782,Z2300,Z2300⟩,⟨(R (R (R Z3227 u110 110) u118 118) u128 128),Z6755,(R (R (R Z3227 u110 110) u118 118) u128 128),(R (R (R Z3227 u110 110) u118 118) u128 128)⟩⟩,⟨⟨Z692,Z4484,(R Z7656 u110 110),Z692⟩,⟨(R u22 Z1515 22),(R Z5160 u102 102),(R u22 Z1515 22),(R u22 Z1515 22)⟩,⟨(R u113 Z2569 113),Z6007,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3462,Z6906,Z3462,Z3462⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3540,Z6938,(R u1 Z18 1)⟩,⟨(R u15 Z735 15),Z4572,Z7704,(R u15 Z735 15)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5428 u90 90),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2636 113),Z6067,(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨(R Z167 u20 20),Z3721,Z7071,(R Z167 u20 20)⟩,⟨Z1023,Z4755,Z1023,Z1023⟩,⟨(R u108 (R u104 Z1855 104) 108),(R Z5540 u90 90),(R u108 (R u104 Z1855 104) 108),(R u108 (R u104 Z1855 104) 108)⟩,⟨(R u54 Z2870 54),Z6282,(R u54 Z2870 54),(R u54 Z2870 54)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z3990,Z7219,(R (R Z377 u24 24) u40 40)⟩,⟨(R Z1283 u90 90),Z4903,(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2099,(R Z5710 u106 106),Z2099,Z2099⟩,⟨Z3093,(R Z6615 u110 110),Z3093,Z3093⟩⟩,⟨⟨Z562,(R Z4342 u106 106),Z7434,Z562⟩,⟨(R u84 Z1428 84),Z5092,(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨Z2366,(R Z5814 u102 102),Z2366,Z2366⟩,⟨(R u63 Z3265 63),Z6815,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩,⟨⟨⟨Z35,Z3591,(R Z6978 u110 110),Z35⟩,⟨(R u15 Z766 15),(R Z4600 u102 102),Z7747,(R u15 Z766 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5456,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u84 Z2686 84),Z6119,(R u84 Z2686 84),(R u84 Z2686 84)⟩⟩,⟨⟨(R u65 Z225 65),Z3767,(R Z7114 u110 110),(R u65 Z225 65)⟩,⟨(R u54 (R u22 Z1086 22) 54),(R Z4813 u90 90),(R u54 (R u22 Z1086 22) 54),(R u54 (R u22 Z1086 22) 54)⟩,⟨Z1896,(R Z5563 u90 90),Z1896,Z1896⟩,⟨(R u113 Z2952 113),Z6410,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u1 Z423 1),Z4032,Z7247,(R u1 Z423 1)⟩,⟨Z1301,(R Z4959 u106 106),Z1301,Z1301⟩,⟨Z2146,(R Z5733 u106 106),Z2146,Z2146⟩,⟨(R u63 Z3126 63),Z6714,(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R u108 Z600 108),(R (R Z4386 u90 90) u102 102),Z7594,(R u108 Z600 108)⟩,⟨Z1479,Z5117,Z1479,Z1479⟩,⟨(R u49 Z2518 49),Z5860,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3351,Z6838,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3637,Z7003,(R u65 Z67 65)⟩,⟨Z934,(R Z4652 u106 106),(R Z7814 u110 110),Z934⟩,⟨(R Z1762 u106 106),(R Z5479 u102 102),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u113 Z2745 113),Z6170,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨Z275,Z3831,Z7139,Z275⟩,⟨(R u88 Z1161 88),Z4849,(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨(R u54 Z1943 54),Z5606,(R u54 Z1943 54),(R u54 Z1943 54)⟩,⟨Z2988,Z6491,Z2988,Z2988⟩⟩,⟨⟨Z474,Z4100,(R Z7279 u110 110),Z474⟩,⟨Z1366,Z4988,Z1366,Z1366⟩,⟨(R u108 Z2225 108),(R Z5761 u106 106),(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨Z3177,Z6738,Z3177,Z3177⟩⟩,⟨⟨(R u79 Z656 79),(R Z4434 u102 102),Z7635,(R u79 Z656 79)⟩,⟨Z1503,Z5146,Z1503,Z1503⟩,⟨(R u113 Z2540 113),Z5970,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3433,Z6890,Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3680,Z7041,(R u65 Z126 65)⟩,⟨(R u88 (R u84 Z1001 84) 88),Z4726,(R u88 (R u84 Z1001 84) 88),(R u88 (R u84 Z1001 84) 88)⟩,⟨Z1814,(R Z5518 u90 90),Z1814,Z1814⟩,⟨(R u63 Z2815 63),(R Z6219 u110 110),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u15 Z318 15),Z3874,Z7179,(R u15 Z318 15)⟩,⟨Z1235,(R Z4870 u102 102),Z1235,Z1235⟩,⟨Z2015,(R Z5656 u106 106),Z2015,Z2015⟩,⟨(R u63 Z3025 63),Z6547,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R (R Z510 u90 90) u106 106),Z4170,Z7352,(R (R Z510 u90 90) u106 106)⟩,⟨Z1397,Z5019,Z1397,Z1397⟩,⟨Z2338,(R (R Z5789 u102 102) u106 106),Z2338,Z2338⟩,⟨(R u63 Z3234 63),Z6761,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z702,(R Z4517 u102 102),(R Z7663 u110 110),Z702⟩,⟨Z1519,(R Z5165 u106 106),Z1519,Z1519⟩,⟨(R u113 Z2576 113),Z6026,(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨Z3467,Z6911,Z3467,Z3467⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3559,Z6959,(R u65 Z22 65)⟩,⟨(R u79 Z747 79),Z4580,Z7720,(R u79 Z747 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5433,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z2658,Z6079,Z2658,Z2658⟩⟩,⟨⟨(R u84 Z181 84),Z3737,Z7096,(R u84 Z181 84)⟩,⟨Z1038,Z4760,Z1038,Z1038⟩,⟨(R u108 Z1859 108),(R (R Z5544 u90 90) u106 106),(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R u104 (R u88 Z2895 88) 104),Z6302,(R u104 (R u88 Z2895 88) 104),(R u104 (R u88 Z2895 88) 104)⟩⟩,⟨⟨(R u88 Z382 88),Z4000,Z7227,(R u88 Z382 88)⟩,⟨Z1289,Z4911,Z1289,Z1289⟩,⟨Z2108,Z5716,Z2108,Z2108⟩,⟨(R Z3097 u44 44),(R Z6659 u110 110),(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨Z573,Z4358,Z7458,Z573⟩,⟨(R u84 Z1438 84),Z5101,(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R Z2370 u48 48),(R Z5822 u106 106),(R Z2370 u48 48),(R Z2370 u48 48)⟩,⟨(R u63 Z3271 63),Z6820,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3596,Z6984,(R u1 Z39 1)⟩,⟨(R u49 (R u1 Z830 1) 49),(R Z4612 u102 102),(R Z7763 u110 110),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5464 u102 102),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u84 Z2692 84),Z6130,(R u84 Z2692 84),(R u84 Z2692 84)⟩⟩,⟨⟨(R u65 Z233 65),Z3793,Z7119,(R u65 Z233 65)⟩,⟨(R u54 (R u22 Z1096 22) 54),(R (R Z4817 u90 90) u102 102),(R u54 (R u22 Z1096 22) 54),(R u54 (R u22 Z1096 22) 54)⟩,⟨(R Z1919 u102 102),(R (R Z5569 u90 90) u106 106),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u113 Z2958 113),Z6438,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u65 Z440 65),Z4046,(R Z7253 u110 110),(R u65 Z440 65)⟩,⟨Z1305,(R Z4967 u90 90),Z1305,Z1305⟩,⟨Z2156,Z5740,Z2156,Z2156⟩,⟨(R u63 Z3137 63),Z6720,(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R u108 Z607 108),(R (R Z4394 u90 90) u106 106),Z7602,(R u108 Z607 108)⟩,⟨Z1483,Z5125,Z1483,Z1483⟩,⟨(R u113 Z2527 113),Z5887,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3392,(R Z6852 u110 110),Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3644,Z7010,(R u65 Z71 65)⟩,⟨(R Z941 u20 20),(R Z4670 u106 106),(R Z7850 u110 110),(R Z941 u20 20)⟩,⟨Z1773,(R Z5491 u106 106),Z1773,Z1773⟩,⟨(R u54 (R u22 Z2762 22) 54),Z6182,(R u54 (R u22 Z2762 22) 54),(R u54 (R u22 Z2762 22) 54)⟩⟩,⟨⟨(R (R Z296 u86 86) u102 102),Z3848,Z7146,(R (R Z296 u86 86) u102 102)⟩,⟨Z1168,Z4854,Z1168,Z1168⟩,⟨Z1989,Z5615,Z1989,Z1989⟩,⟨Z2992,Z6502,Z2992,Z2992⟩⟩,⟨⟨Z480,Z4130,(R Z7289 u110 110),Z480⟩,⟨Z1377,(R Z4995 u106 106),Z1377,Z1377⟩,⟨(R u112 (R u108 Z2275 108) 112),(R Z5768 u106 106),(R u112 (R u108 Z2275 108) 112),(R u112 (R u108 Z2275 108) 112)⟩,⟨(R u54 Z3194 54),Z6745,(R u54 Z3194 54),(R u54 Z3194 54)⟩⟩,⟨⟨(R u79 Z660 79),Z4448,Z7642,(R u79 Z660 79)⟩,⟨Z1507,(R Z5150 u106 106),Z1507,Z1507⟩,⟨(R u49 Z2544 49),Z5983,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3439,Z6895,Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3686,Z7045,(R u65 Z130 65)⟩,⟨(R u84 Z1005 84),Z4736,(R u84 Z1005 84),(R u84 Z1005 84)⟩,⟨Z1821,(R Z5522 u90 90),Z1821,Z1821⟩,⟨(R u127 Z2834 127),Z6231,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u79 Z335 79),Z3879,Z7190,(R u79 Z335 79)⟩,⟨Z1241,(R Z4875 u102 102),Z1241,Z1241⟩,⟨(R u112 (R u104 Z2064 104) 112),Z5669,(R u112 (R u104 Z2064 104) 112),(R u112 (R u104 Z2064 104) 112)⟩,⟨(R u127 Z3049 127),Z6559,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u15 Z519 15),Z4184,Z7411,(R u15 Z519 15)⟩,⟨Z1404,(R Z5023 u102 102),Z1404,Z1404⟩,⟨(R (R Z2342 u110 110) u111 111),(R Z5794 u102 102),(R (R Z2342 u110 110) u111 111),(R (R Z2342 u110 110) u111 111)⟩,⟨(R u63 Z3239 63),Z6768,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R Z718 u80 80),Z4522,(R Z7682 u110 110),(R Z718 u80 80)⟩,⟨Z1536,(R Z5177 u106 106),Z1536,Z1536⟩,⟨(R u49 Z2595 49),Z6034,(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3493,Z6917,Z3493,Z3493⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3566,(R Z6967 u110 110),(R u65 Z26 65)⟩,⟨(R u79 Z752 79),Z4588,Z7731,(R u79 Z752 79)⟩,⟨Z1629,Z5442,Z1629,Z1629⟩,⟨(R Z2671 u20 20),Z6091,(R Z2671 u20 20),(R Z2671 u20 20)⟩⟩,⟨⟨Z189,Z3743,Z7101,Z189⟩,⟨(R Z1071 u86 86),Z4767,(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨(R u108 Z1864 108),(R (R Z5551 u90 90) u102 102),(R u108 Z1864 108),(R u108 Z1864 108)⟩,⟨(R u49 Z2921 49),Z6314,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u104 Z392 104),Z4012,(R Z7234 u110 110),(R u104 Z392 104)⟩,⟨Z1293,Z4920,Z1293,Z1293⟩,⟨(R Z2133 u106 106),(R Z5720 u102 102),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u108 Z3105 108),Z6671,(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩,⟨⟨(R Z587 u44 44),Z4368,Z7577,(R Z587 u44 44)⟩,⟨Z1447,(R Z5105 u90 90),Z1447,Z1447⟩,⟨(R Z2374 u48 48),Z5831,(R Z2374 u48 48),(R Z2374 u48 48)⟩,⟨Z3319,Z6826,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3616,Z6991,(R u1 Z43 1)⟩,⟨(R u113 (R u65 Z856 65) 113),(R Z4620 u102 102),(R Z7783 u110 110),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1734,Z5468,Z1734,Z1734⟩,⟨(R u54 (R u49 Z2701 49) 54),Z6139,(R u54 (R u49 Z2701 49) 54),(R u54 (R u49 Z2701 49) 54)⟩⟩,⟨⟨Z244,Z3813,Z7125,Z244⟩,⟨Z1148,(R Z4825 u90 90),Z1148,Z1148⟩,⟨Z1929,(R Z5584 u90 90),Z1929,Z1929⟩,⟨Z2968,Z6455,Z2968,Z2968⟩⟩,⟨⟨(R u65 Z449 65),(R Z4068 u90 90),Z7259,(R u65 Z449 65)⟩,⟨Z1311,(R (R Z4972 u90 90) u106 106),Z1311,Z1311⟩,⟨(R Z2212 u44 44),Z5752,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u127 Z3153 127),Z6725,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u15 Z621 15),(R Z4410 u90 90),(R Z7619 u110 110),(R u15 Z621 15)⟩,⟨Z1494,(R Z5131 u106 106),Z1494,Z1494⟩,⟨(R u113 Z2531 113),Z5954,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3397,(R Z6878 u110 110),Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3654,(R Z7023 u110 110),(R u1 Z91 1)⟩,⟨(R u84 Z951 84),Z4688,(R u84 Z951 84),(R u84 Z951 84)⟩,⟨Z1788,Z5502,Z1788,Z1788⟩,⟨(R u54 (R u22 Z2769 22) 54),Z6195,(R u54 (R u22 Z2769 22) 54),(R u54 (R u22 Z2769 22) 54)⟩⟩,⟨⟨Z300,Z3860,Z7160,Z300⟩,⟨(R u88 (R u84 Z1214 84) 88),Z4860,(R u88 (R u84 Z1214 84) 88),(R u88 (R u84 Z1214 84) 88)⟩,⟨(R Z2001 u40 40),(R Z5619 u102 102),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R (R Z3014 u90 90) u106 106),Z6522,(R (R Z3014 u90 90) u106 106),(R (R Z3014 u90 90) u106 106)⟩⟩,⟨⟨Z484,Z4142,Z7297,Z484⟩,⟨Z1387,(R Z5005 u106 106),Z1387,Z1387⟩,⟨(R u112 (R u108 Z2287 108) 112),(R Z5773 u106 106),(R u112 (R u108 Z2287 108) 112),(R u112 (R u108 Z2287 108) 112)⟩,⟨Z3210,Z6751,Z3210,Z3210⟩⟩,⟨⟨Z688,Z4470,(R Z7648 u110 110),Z688⟩,⟨(R u22 Z1511 22),Z5156,(R u22 Z1511 22),(R u22 Z1511 22)⟩,⟨(R u54 (R u49 Z2548 49) 54),Z5991,(R u54 (R u49 Z2548 49) 54),(R u54 (R u49 Z2548 49) 54)⟩,⟨Z3455,Z6901,Z3455,Z3455⟩⟩⟩,⟨⟨⟨Z148,Z3701,Z7052,Z148⟩,⟨(R u88 (R u84 Z1009 84) 88),Z4741,(R u88 (R u84 Z1009 84) 88),(R u88 (R u84 Z1009 84) 88)⟩,⟨(R (R Z1840 u40 40) u44 44),(R Z5531 u90 90),(R (R Z1840 u40 40) u44 44),(R (R Z1840 u40 40) u44 44)⟩,⟨(R u127 Z2846 127),Z6250,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u79 Z344 79),Z3883,Z7196,(R u79 Z344 79)⟩,⟨Z1256,(R Z4887 u106 106),Z1256,Z1256⟩,⟨(R u112 (R u104 Z2076 104) 112),(R Z5674 u102 102),(R u112 (R u104 Z2076 104) 112),(R u112 (R u104 Z2076 104) 112)⟩,⟨(R u127 Z3061 127),Z6577,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u79 Z543 79),Z4318,(R Z7419 u110 110),(R u79 Z543 79)⟩,⟨Z1413,(R Z5028 u102 102),Z1413,Z1413⟩,⟨(R Z2347 u111 111),(R (R Z5800 u102 102) u106 106),(R Z2347 u111 111),(R Z2347 u111 111)⟩,⟨(R u63 Z3247 63),Z6783,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R (R Z723 u80 80) u110 110),(R Z4553 u102 102),Z7689,(R (R Z723 u80 80) u110 110)⟩,⟨(R Z1549 u90 90),Z5191,(R Z1549 u90 90),(R Z1549 u90 90)⟩,⟨(R u113 Z2621 113),Z6042,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3500,Z6922,Z3500,Z3500⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3536,Z6935,(R u1 Z5 1)⟩,⟨(R u15 Z731 15),(R Z4561 u106 106),Z7699,(R u15 Z731 15)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5421 u90 90),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2633 113),Z6062,(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨(R Z162 u20 20),Z3716,Z7067,(R Z162 u20 20)⟩,⟨(R u88 (R u84 Z1014 84) 88),Z4749,(R u88 (R u84 Z1014 84) 88),(R u88 (R u84 Z1014 84) 88)⟩,⟨(R u104 Z1851 104),(R Z5536 u90 90),(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨Z2855,Z6271,Z2855,Z2855⟩⟩,⟨⟨Z364,Z3976,Z7216,Z364⟩,⟨Z1274,Z4897,Z1274,Z1274⟩,⟨Z2087,Z5706,Z2087,Z2087⟩,⟨Z3073,Z6591,Z3073,Z3073⟩⟩,⟨⟨(R u79 Z555 79),(R Z4334 u102 102),(R Z7430 u110 110),(R u79 Z555 79)⟩,⟨(R u84 Z1425 84),Z5056,(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨Z2357,(R Z5806 u102 102),Z2357,Z2357⟩,⟨(R u127 Z3259 127),Z6808,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3581,Z6973,(R u65 Z31 65)⟩,⟨(R u15 Z761 15),(R (R Z4594 u102 102) u106 106),Z7740,(R u15 Z761 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5453,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2681,Z6106,Z2681,Z2681⟩⟩,⟨⟨(R u1 Z207 1),Z3756,Z7108,(R u1 Z207 1)⟩,⟨(R u22 Z1082 22),Z4807,(R u22 Z1082 22),(R u22 Z1082 22)⟩,⟨Z1892,(R (R Z5557 u90 90) u102 102),Z1892,Z1892⟩,⟨(R u113 Z2943 113),Z6346,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u1 Z411 1),(R Z4024 u106 106),Z7242,(R u1 Z411 1)⟩,⟨Z1298,Z4956,Z1298,Z1298⟩,⟨Z2143,Z5727,Z2143,Z2143⟩,⟨(R Z3119 u128 128),Z6706,(R Z3119 u128 128),(R Z3119 u128 128)⟩⟩,⟨⟨Z593,(R Z4378 u90 90),Z7587,Z593⟩,⟨Z1470,(R Z5114 u90 90),Z1470,Z1470⟩,⟨(R u49 Z2511 49),(R Z5846 u106 106),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3326,Z6833,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3632,Z6998,(R u65 Z64 65)⟩,⟨(R Z888 u20 20),Z4640,Z7795,(R Z888 u20 20)⟩,⟨(R (R Z1759 u102 102) u106 106),(R (R Z5474 u102 102) u106 106),(R (R Z1759 u102 102) u106 106),(R (R Z1759 u102 102) u106 106)⟩,⟨(R u113 Z2739 113),Z6158,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨Z262,Z3828,(R Z7133 u110 110),Z262⟩,⟨(R u88 Z1156 88),(R Z4840 u102 102),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨(R u54 Z1934 54),(R Z5599 u102 102),(R u54 Z1934 54),(R u54 Z1934 54)⟩,⟨Z2981,Z6482,Z2981,Z2981⟩⟩,⟨⟨Z462,Z4092,(R Z7268 u110 110),Z462⟩,⟨Z1345,Z4981,Z1345,Z1345⟩,⟨(R u108 Z2219 108),(R Z5758 u102 102),(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨(R u127 Z3165 127),Z6735,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u79 Z646 79),Z4424,Z7631,(R u79 Z646 79)⟩,⟨Z1500,Z5140,Z1500,Z1500⟩,⟨(R u113 Z2536 113),Z5963,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3418,Z6886,Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3668,Z7035,(R u65 Z116 65)⟩,⟨(R u88 (R u84 Z997 84) 88),Z4706,(R u88 (R u84 Z997 84) 88),(R u88 (R u84 Z997 84) 88)⟩,⟨Z1810,(R Z5511 u90 90),Z1810,Z1810⟩,⟨(R u63 Z2808 63),Z6210,(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨(R u15 Z314 15),Z3866,Z7173,(R u15 Z314 15)⟩,⟨(R u88 (R u84 Z1226 84) 88),Z4867,(R u88 (R u84 Z1226 84) 88),(R u88 (R u84 Z1226 84) 88)⟩,⟨(R u104 Z2009 104),Z5653,(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R u63 Z3019 63),Z6538,(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R Z507 u106 106),Z4160,Z7342,(R Z507 u106 106)⟩,⟨Z1393,Z5013,Z1393,Z1393⟩,⟨Z2303,Z5786,Z2303,Z2303⟩,⟨(R (R (R Z3229 u110 110) u118 118) u128 128),Z6756,(R (R (R Z3229 u110 110) u118 118) u128 128),(R (R (R Z3229 u110 110) u118 118) u128 128)⟩⟩,⟨⟨Z693,Z4492,Z7657,Z693⟩,⟨Z1516,(R Z5162 u102 102),Z1516,Z1516⟩,⟨(R u113 Z2570 113),(R Z6015 u110 110),(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3463,Z6907,Z3463,Z3463⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3542,(R Z6942 u110 110),(R u65 Z19 65)⟩,⟨(R u15 Z737 15),Z4577,(R Z7708 u110 110),(R u15 Z737 15)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5429 u90 90),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨Z2645,Z6070,Z2645,Z2645⟩⟩,⟨⟨Z172,Z3722,(R Z7078 u110 110),Z172⟩,⟨(R u22 Z1025 22),Z4757,(R u22 Z1025 22),(R u22 Z1025 22)⟩,⟨(R u104 Z1856 104),(R Z5541 u90 90),(R u104 Z1856 104),(R u104 Z1856 104)⟩,⟨(R (R Z2884 u24 24) u40 40),Z6283,(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z3992,(R Z7223 u110 110),(R (R Z378 u24 24) u40 40)⟩,⟨(R Z1285 u90 90),(R Z4907 u90 90),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2104,Z5712,Z2104,Z2104⟩,⟨(R Z3094 u44 44),Z6618,(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨Z565,(R Z4344 u106 106),Z7441,Z565⟩,⟨(R u84 Z1429 84),(R Z5093 u102 102),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨Z2367,(R Z5816 u102 102),Z2367,Z2367⟩,⟨(R u63 Z3266 63),Z6817,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3593,Z6979,(R u1 Z36 1)⟩,⟨Z811,(R Z4602 u102 102),(R Z7755 u110 110),Z811⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5457 u106 106),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2687,Z6122,Z2687,Z2687⟩⟩,⟨⟨(R u65 Z226 65),Z3771,Z7115,(R u65 Z226 65)⟩,⟨(R u22 Z1093 22),(R Z4814 u90 90),(R u22 Z1093 22),(R u22 Z1093 22)⟩,⟨Z1897,(R Z5564 u90 90),Z1897,Z1897⟩,⟨(R u113 Z2953 113),Z6411,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u1 Z426 1),Z4038,Z7248,(R u1 Z426 1)⟩,⟨Z1302,Z4964,Z1302,Z1302⟩,⟨Z2153,(R Z5735 u106 106),Z2153,Z2153⟩,⟨(R u63 Z3127 63),Z6715,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u108 Z601 108),(R (R Z4388 u90 90) u102 102),Z7596,(R u108 Z601 108)⟩,⟨Z1480,(R Z5118 u102 102),Z1480,Z1480⟩,⟨(R u49 Z2524 49),Z5866,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3352,Z6842,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3639,(R Z7005 u110 110),(R u65 Z68 65)⟩,⟨Z935,(R Z4662 u106 106),(R Z7837 u110 110),Z935⟩,⟨(R (R Z1763 u102 102) u106 106),(R Z5480 u102 102),(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,⟨(R Z2750 u118 118),Z6171,(R Z2750 u118 118),(R Z2750 u118 118)⟩⟩,⟨⟨Z284,Z3832,(R Z7141 u110 110),Z284⟩,⟨(R u88 Z1162 88),(R Z4850 u102 102),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨(R u54 Z1944 54),Z5607,(R u54 Z1944 54),(R u54 Z1944 54)⟩,⟨Z2989,Z6494,Z2989,Z2989⟩⟩,⟨⟨Z475,Z4104,Z7280,Z475⟩,⟨Z1369,Z4989,Z1369,Z1369⟩,⟨(R Z2241 u111 111),Z5762,(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨(R u54 Z3182 54),Z6739,(R u54 Z3182 54),(R u54 Z3182 54)⟩⟩,⟨⟨(R u79 Z657 79),(R Z4436 u102 102),Z7637,(R u79 Z657 79)⟩,⟨Z1504,Z5147,Z1504,Z1504⟩,⟨Z2541,Z5979,Z2541,Z2541⟩,⟨Z3434,Z6891,Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3682,Z7042,(R u65 Z127 65)⟩,⟨(R u88 (R u84 Z1002 84) 88),Z4728,(R u88 (R u84 Z1002 84) 88),(R u88 (R u84 Z1002 84) 88)⟩,⟨Z1815,(R Z5519 u90 90),Z1815,Z1815⟩,⟨(R u63 Z2820 63),Z6222,(R u63 Z2820 63),(R u63 Z2820 63)⟩⟩,⟨⟨(R u15 Z320 15),Z3875,Z7185,(R u15 Z320 15)⟩,⟨Z1236,(R Z4871 u102 102),Z1236,Z1236⟩,⟨(R Z2029 u111 111),Z5662,(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨(R u63 Z3030 63),(R Z6554 u110 110),(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩,⟨⟨(R (R Z511 u90 90) u106 106),Z4172,Z7356,(R (R Z511 u90 90) u106 106)⟩,⟨Z1398,Z5020,Z1398,Z1398⟩,⟨Z2339,(R Z5790 u102 102),Z2339,Z2339⟩,⟨(R u63 Z3235 63),Z6763,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨Z703,(R Z4518 u102 102),(R Z7674 u110 110),Z703⟩,⟨(R u22 Z1520 22),(R Z5173 u106 106),(R u22 Z1520 22),(R u22 Z1520 22)⟩,⟨(R u113 Z2577 113),Z6027,(R u113 Z2577 113),(R u113 Z2577 113)⟩,⟨Z3488,(R Z6913 u110 110),Z3488,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3560,Z6960,(R u65 Z23 65)⟩,⟨(R u79 Z748 79),Z4584,Z7722,(R u79 Z748 79)⟩,⟨Z1606,(R Z5434 u102 102),Z1606,Z1606⟩,⟨Z2664,(R Z6086 u110 110),Z2664,Z2664⟩⟩,⟨⟨(R u84 Z184 84),Z3739,Z7097,(R u84 Z184 84)⟩,⟨Z1063,(R Z4761 u106 106),Z1063,Z1063⟩,⟨(R u108 (R u104 Z1861 104) 108),(R Z5546 u90 90),(R u108 (R u104 Z1861 104) 108),(R u108 (R u104 Z1861 104) 108)⟩,⟨(R u104 (R u88 Z2904 88) 104),Z6306,(R u104 (R u88 Z2904 88) 104),(R u104 (R u88 Z2904 88) 104)⟩⟩,⟨⟨(R u104 Z383 104),Z4002,Z7228,(R u104 Z383 104)⟩,⟨Z1290,(R Z4912 u102 102),Z1290,Z1290⟩,⟨Z2109,(R Z5717 u102 102),Z2109,Z2109⟩,⟨Z3099,Z6662,Z3099,Z3099⟩⟩,⟨⟨Z577,Z4360,(R Z7485 u110 110),Z577⟩,⟨Z1439,(R Z5102 u90 90),Z1439,Z1439⟩,⟨(R Z2371 u48 48),Z5823,(R Z2371 u48 48),(R Z2371 u48 48)⟩,⟨(R u63 Z3273 63),Z6821,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3613,Z6986,(R u1 Z40 1)⟩,⟨(R u49 (R u1 Z831 1) 49),(R Z4614 u102 102),(R Z7765 u110 110),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1712,Z5465,Z1712,Z1712⟩,⟨(R u84 Z2693 84),Z6131,(R u84 Z2693 84),(R u84 Z2693 84)⟩⟩,⟨⟨(R u65 Z237 65),Z3794,Z7120,(R u65 Z237 65)⟩,⟨(R (R u22 Z1097 22) u24 24),(R Z4818 u90 90),(R (R u22 Z1097 22) u24 24),(R (R u22 Z1097 22) u24 24)⟩,⟨(R Z1920 u102 102),(R (R Z5571 u90 90) u106 106),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨Z2961,Z6446,Z2961,Z2961⟩⟩,⟨⟨(R u65 Z441 65),Z4048,Z7254,(R u65 Z441 65)⟩,⟨Z1306,(R Z4968 u90 90),Z1306,Z1306⟩,⟨(R Z2157 u44 44),Z5744,(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨(R u63 Z3140 63),Z6721,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u108 Z611 108),(R (R Z4396 u90 90) u106 106),Z7604,(R u108 Z611 108)⟩,⟨Z1490,Z5127,Z1490,Z1490⟩,⟨(R u113 Z2528 113),Z5891,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3393,Z6855,Z3393,Z3393⟩⟩⟩,⟨⟨⟨Z87,Z3645,(R Z7012 u110 110),Z87⟩,⟨(R u84 Z948 84),(R Z4672 u106 106),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1774,(R Z5492 u106 106),Z1774,Z1774⟩,⟨(R u54 (R u22 Z2766 22) 54),Z6186,(R u54 (R u22 Z2766 22) 54),(R u54 (R u22 Z2766 22) 54)⟩⟩,⟨⟨(R (R Z297 u86 86) u102 102),Z3849,(R Z7148 u110 110),(R (R Z297 u86 86) u102 102)⟩,⟨Z1171,Z4856,Z1171,Z1171⟩,⟨Z1990,Z5616,Z1990,Z1990⟩,⟨Z3002,Z6511,Z3002,Z3002⟩⟩,⟨⟨Z481,(R Z4134 u90 90),Z7291,Z481⟩,⟨Z1381,Z5002,Z1381,Z1381⟩,⟨(R u108 Z2276 108),(R Z5769 u106 106),(R u108 Z2276 108),(R u108 Z2276 108)⟩,⟨(R u54 Z3195 54),Z6747,(R u54 Z3195 54),(R u54 Z3195 54)⟩⟩,⟨⟨Z669,Z4452,Z7643,Z669⟩,⟨(R u22 Z1508 22),Z5152,(R u22 Z1508 22),(R u22 Z1508 22)⟩,⟨(R u49 Z2545 49),Z5986,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3451,(R Z6897 u110 110),Z3451,Z3451⟩⟩⟩,⟨⟨⟨Z139,Z3688,Z7047,Z139⟩,⟨(R u84 Z1006 84),(R Z4737 u90 90),(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨Z1822,(R (R Z5523 u90 90) u102 102),Z1822,Z1822⟩,⟨(R u127 Z2837 127),Z6234,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u79 Z340 79),Z3880,Z7191,(R u79 Z340 79)⟩,⟨Z1247,(R Z4876 u106 106),Z1247,Z1247⟩,⟨(R u112 (R u104 Z2065 104) 112),Z5670,(R u112 (R u104 Z2065 104) 112),(R u112 (R u104 Z2065 104) 112)⟩,⟨(R u127 Z3050 127),Z6566,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u15 Z524 15),Z4188,Z7412,(R u15 Z524 15)⟩,⟨Z1406,(R Z5024 u102 102),Z1406,Z1406⟩,⟨(R (R Z2343 u110 110) u111 111),(R (R Z5796 u102 102) u106 106),(R (R Z2343 u110 110) u111 111),(R (R Z2343 u110 110) u111 111)⟩,⟨(R u63 Z3241 63),Z6780,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R (R Z719 u80 80) u110 110),Z4534,(R Z7684 u110 110),(R (R Z719 u80 80) u110 110)⟩,⟨Z1542,Z5178,Z1542,Z1542⟩,⟨(R u49 Z2597 49),Z6035,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3495,Z6919,Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3572,Z6968,(R u65 Z27 65)⟩,⟨(R u79 Z754 79),(R Z4589 u102 102),Z7733,(R u79 Z754 79)⟩,⟨(R Z1630 u24 24),Z5443,(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R Z2672 u20 20),Z6098,(R Z2672 u20 20),(R Z2672 u20 20)⟩⟩,⟨⟨Z194,Z3745,(R Z7103 u110 110),Z194⟩,⟨(R Z1072 u86 86),Z4802,(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z1871,(R (R (R Z5552 u90 90) u102 102) u106 106),Z1871,Z1871⟩,⟨(R u49 Z2927 49),Z6326,(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u104 (R u88 Z395 88) 104),(R Z4014 u102 102),Z7235,(R u104 (R u88 Z395 88) 104)⟩,⟨Z1294,(R Z4952 u90 90),Z1294,Z1294⟩,⟨(R Z2134 u106 106),(R Z5722 u102 102),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u108 Z3107 108),(R Z6690 u110 110),(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨(R Z588 u44 44),(R Z4370 u90 90),Z7578,(R Z588 u44 44)⟩,⟨Z1452,(R (R Z5106 u90 90) u102 102),Z1452,Z1452⟩,⟨(R u63 (R u15 Z2417 15) 63),Z5835,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3320,Z6828,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3617,Z6992,(R u1 Z44 1)⟩,⟨(R u113 (R u65 Z857 65) 113),(R Z4624 u106 106),Z7784,(R u113 (R u65 Z857 65) 113)⟩,⟨Z1735,Z5470,Z1735,Z1735⟩,⟨(R u54 (R u49 Z2706 49) 54),Z6146,(R u54 (R u49 Z2706 49) 54),(R u54 (R u49 Z2706 49) 54)⟩⟩,⟨⟨Z247,Z3816,Z7127,Z247⟩,⟨(R Z1150 u24 24),(R Z4829 u102 102),(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨(R u54 Z1930 54),(R Z5585 u90 90),(R u54 Z1930 54),(R u54 Z1930 54)⟩,⟨Z2969,Z6459,Z2969,Z2969⟩⟩,⟨⟨(R u65 Z450 65),Z4072,(R Z7261 u110 110),(R u65 Z450 65)⟩,⟨Z1314,(R Z4976 u90 90),Z1314,Z1314⟩,⟨(R Z2214 u44 44),(R Z5753 u102 102),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u127 Z3154 127),(R Z6727 u110 110),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u15 Z622 15),(R Z4412 u90 90),Z7620,(R u15 Z622 15)⟩,⟨Z1495,Z5135,Z1495,Z1495⟩,⟨(R u113 Z2532 113),Z5955,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3399,(R Z6880 u110 110),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3661,Z7024,(R u1 Z92 1)⟩,⟨(R u84 Z952 84),Z4692,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1789,Z5507,Z1789,Z1789⟩,⟨(R u54 (R u22 Z2771 22) 54),Z6198,(R u54 (R u22 Z2771 22) 54),(R u54 (R u22 Z2771 22) 54)⟩⟩,⟨⟨(R u15 Z302 15),Z3861,Z7162,(R u15 Z302 15)⟩,⟨(R u88 (R u84 Z1215 84) 88),(R Z4861 u106 106),(R u88 (R u84 Z1215 84) 88),(R u88 (R u84 Z1215 84) 88)⟩,⟨(R Z2002 u40 40),(R Z5623 u102 102),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R (R Z3015 u90 90) u106 106),Z6530,(R (R Z3015 u90 90) u106 106),(R (R Z3015 u90 90) u106 106)⟩⟩,⟨⟨Z485,Z4152,Z7298,Z485⟩,⟨Z1388,Z5009,Z1388,Z1388⟩,⟨(R u108 Z2288 108),Z5776,(R u108 Z2288 108),(R u108 Z2288 108)⟩,⟨(R (R (R Z3224 u110 110) u118 118) u128 128),Z6752,(R (R (R Z3224 u110 110) u118 118) u128 128),(R (R (R Z3224 u110 110) u118 118) u128 128)⟩⟩,⟨⟨Z689,Z4476,Z7649,Z689⟩,⟨Z1512,(R Z5157 u102 102),Z1512,Z1512⟩,⟨(R u49 Z2549 49),Z5995,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3456,Z6902,Z3456,Z3456⟩⟩⟩,⟨⟨⟨Z150,Z3703,Z7056,Z150⟩,⟨(R u84 Z1010 84),(R Z4742 u102 102),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R u104 Z1845 104),(R Z5532 u90 90),(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨(R u127 Z2847 127),Z6254,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u79 Z346 79),Z3884,(R Z7198 u110 110),(R u79 Z346 79)⟩,⟨Z1257,(R Z4888 u106 106),Z1257,Z1257⟩,⟨(R u104 (R Z2079 u102 102) 104),(R Z5678 u102 102),(R u104 (R Z2079 u102 102) 104),(R u104 (R Z2079 u102 102) 104)⟩,⟨(R u127 Z3062 127),Z6578,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u79 Z544 79),Z4320,Z7422,(R u79 Z544 79)⟩,⟨(R Z1415 u20 20),(R Z5039 u106 106),(R Z1415 u20 20),(R Z1415 u20 20)⟩,⟨Z2353,(R (R Z5801 u102 102) u106 106),Z2353,Z2353⟩,⟨(R u127 Z3253 127),Z6784,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u15 Z726 15),(R Z4554 u102 102),Z7691,(R u15 Z726 15)⟩,⟨(R Z1550 u86 86),Z5192,(R Z1550 u86 86),(R Z1550 u86 86)⟩,⟨(R u113 Z2622 113),Z6043,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3503,Z6923,Z3503,Z3503⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3538,Z6936,(R u1 Z9 1)⟩,⟨(R u15 Z732 15),(R Z4562 u106 106),(R Z7701 u110 110),(R u15 Z732 15)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z5422 u90 90) u102 102),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2634 113),Z6063,(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨(R Z164 u20 20),Z3718,Z7069,(R Z164 u20 20)⟩,⟨(R u88 (R u84 Z1015 84) 88),Z4750,(R u88 (R u84 Z1015 84) 88),(R u88 (R u84 Z1015 84) 88)⟩,⟨(R u108 Z1852 108),(R Z5537 u90 90),(R u108 Z1852 108),(R u108 Z1852 108)⟩,⟨Z2859,(R Z6278 u110 110),Z2859,Z2859⟩⟩,⟨⟨(R Z374 u24 24),Z3978,Z7217,(R Z374 u24 24)⟩,⟨Z1277,Z4901,Z1277,Z1277⟩,⟨Z2095,(R Z5708 u102 102),Z2095,Z2095⟩,⟨Z3086,Z6599,Z3086,Z3086⟩⟩,⟨⟨(R u79 Z556 79),(R Z4336 u102 102),Z7431,(R u79 Z556 79)⟩,⟨Z1426,Z5089,Z1426,Z1426⟩,⟨Z2358,(R Z5809 u102 102),Z2358,Z2358⟩,⟨(R u127 Z3261 127),Z6809,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3582,Z6974,(R u65 Z32 65)⟩,⟨(R u15 Z763 15),(R (R Z4596 u102 102) u106 106),(R Z7744 u110 110),(R u15 Z763 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5454,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u84 Z2682 84),Z6107,(R u84 Z2682 84),(R u84 Z2682 84)⟩⟩,⟨⟨(R u1 Z213 1),Z3763,Z7109,(R u1 Z213 1)⟩,⟨(R u54 (R u22 Z1083 22) 54),Z4810,(R u54 (R u22 Z1083 22) 54),(R u54 (R u22 Z1083 22) 54)⟩,⟨Z1893,(R (R Z5558 u90 90) u102 102),Z1893,Z1893⟩,⟨(R u113 Z2946 113),Z6347,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u1 Z414 1),Z4028,(R Z7244 u110 110),(R u1 Z414 1)⟩,⟨Z1299,(R Z4957 u102 102),Z1299,Z1299⟩,⟨Z2144,Z5731,Z2144,Z2144⟩,⟨Z3124,Z6707,Z3124,Z3124⟩⟩,⟨⟨Z594,(R Z4379 u90 90),Z7588,Z594⟩,⟨Z1471,Z5115,Z1471,Z1471⟩,⟨(R u49 Z2514 49),(R Z5850 u106 106),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3327,(R Z6835 u110 110),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3633,Z7000,(R u65 Z65 65)⟩,⟨(R (R Z915 u86 86) u90 90),Z4644,(R Z7804 u110 110),(R (R Z915 u86 86) u90 90)⟩,⟨(R (R Z1760 u102 102) u106 106),(R Z5475 u102 102),(R (R Z1760 u102 102) u106 106),(R (R Z1760 u102 102) u106 106)⟩,⟨(R u113 Z2743 113),Z6159,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u22 Z263 22),Z3829,Z7134,(R u22 Z263 22)⟩,⟨(R u88 Z1158 88),(R Z4842 u106 106),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨(R u54 Z1941 54),(R Z5601 u106 106),(R u54 Z1941 54),(R u54 Z1941 54)⟩,⟨Z2984,Z6483,Z2984,Z2984⟩⟩,⟨⟨Z471,(R Z4096 u106 106),Z7269,Z471⟩,⟨Z1355,(R Z4982 u102 102),Z1355,Z1355⟩,⟨(R u108 Z2223 108),(R Z5759 u102 102),(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R u127 Z3166 127),Z6736,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u79 Z647 79),Z4428,Z7633,(R u79 Z647 79)⟩,⟨Z1501,(R Z5141 u106 106),Z1501,Z1501⟩,⟨(R u113 Z2537 113),Z5966,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3420,Z6888,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3670,Z7038,(R u65 Z117 65)⟩,⟨(R u84 Z999 84),Z4708,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1812,(R (R Z5512 u90 90) u102 102),Z1812,Z1812⟩,⟨(R u63 Z2811 63),Z6211,(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨(R u15 Z315 15),Z3868,Z7177,(R u15 Z315 15)⟩,⟨(R u88 (R u84 Z1227 84) 88),(R Z4868 u102 102),(R u88 (R u84 Z1227 84) 88),(R u88 (R u84 Z1227 84) 88)⟩,⟨(R u104 Z2010 104),(R Z5654 u102 102),(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R u63 Z3023 63),Z6539,(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R (R Z508 u90 90) u106 106),(R Z4164 u106 106),Z7343,(R (R Z508 u90 90) u106 106)⟩,⟨Z1394,(R Z5014 u106 106),Z1394,Z1394⟩,⟨Z2318,Z5787,Z2318,Z2318⟩,⟨(R u63 Z3232 63),Z6758,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z694,Z4502,Z7659,Z694⟩,⟨(R u22 Z1517 22),(R Z5163 u102 102),(R u22 Z1517 22),(R u22 Z1517 22)⟩,⟨(R u113 Z2571 113),Z6018,(R u113 Z2571 113),(R u113 Z2571 113)⟩,⟨Z3464,Z6908,Z3464,Z3464⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3543,Z6943,(R u65 Z20 65)⟩,⟨(R u15 Z739 15),Z4578,Z7709,(R u15 Z739 15)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5431,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2647,Z6071,Z2647,Z2647⟩⟩,⟨⟨(R u84 Z175 84),Z3733,Z7081,(R u84 Z175 84)⟩,⟨(R u22 Z1026 22),Z4758,(R u22 Z1026 22),(R u22 Z1026 22)⟩,⟨(R u104 Z1857 104),(R (R Z5542 u90 90) u102 102),(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨(R u104 Z2891 104),Z6290,(R u104 Z2891 104),(R u104 Z2891 104)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),(R Z3994 u90 90),Z7224,(R (R Z379 u24 24) u40 40)⟩,⟨(R Z1286 u90 90),Z4908,(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2105,Z5714,Z2105,Z2105⟩,⟨(R Z3095 u44 44),Z6619,(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨Z567,Z4346,Z7444,Z567⟩,⟨Z1430,(R Z5095 u106 106),Z1430,Z1430⟩,⟨Z2368,(R Z5817 u106 106),Z2368,Z2368⟩,⟨(R u63 Z3268 63),Z6818,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3594,Z6981,(R u1 Z37 1)⟩,⟨(R u49 (R u1 Z821 1) 49),(R Z4604 u102 102),Z7756,(R u49 (R u1 Z821 1) 49)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5459,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u84 Z2688 84),Z6123,(R u84 Z2688 84),(R u84 Z2688 84)⟩⟩,⟨⟨(R u65 Z227 65),Z3773,Z7117,(R u65 Z227 65)⟩,⟨(R u54 (R u22 Z1094 22) 54),(R Z4815 u90 90),(R u54 (R u22 Z1094 22) 54),(R u54 (R u22 Z1094 22) 54)⟩,⟨Z1911,(R (R Z5566 u90 90) u106 106),Z1911,Z1911⟩,⟨(R u113 Z2955 113),Z6415,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u65 Z434 65),Z4040,Z7249,(R u65 Z434 65)⟩,⟨Z1303,Z4965,Z1303,Z1303⟩,⟨Z2154,(R Z5736 u106 106),Z2154,Z2154⟩,⟨(R u63 Z3128 63),Z6716,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z605,(R Z4392 u90 90),Z7599,Z605⟩,⟨Z1481,(R Z5120 u106 106),Z1481,Z1481⟩,⟨(R u113 Z2525 113),Z5872,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3357,(R Z6844 u110 110),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3641,Z7006,(R u65 Z69 65)⟩,⟨(R Z938 u20 20),(R Z4664 u106 106),(R Z7839 u110 110),(R Z938 u20 20)⟩,⟨Z1765,(R Z5481 u106 106),Z1765,Z1765⟩,⟨(R u54 Z2756 54),Z6174,(R u54 Z2756 54),(R u54 Z2756 54)⟩⟩,⟨⟨(R Z294 u86 86),Z3842,Z7142,(R Z294 u86 86)⟩,⟨(R u88 Z1165 88),Z4851,(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨(R Z1946 u40 40),(R Z5608 u102 102),(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨Z2990,Z6495,Z2990,Z2990⟩⟩,⟨⟨Z476,Z4112,Z7282,Z476⟩,⟨Z1370,Z4990,Z1370,Z1370⟩,⟨(R u112 (R u108 Z2273 108) 112),Z5766,(R u112 (R u108 Z2273 108) 112),(R u112 (R u108 Z2273 108) 112)⟩,⟨(R u54 Z3186 54),Z6742,(R u54 Z3186 54),(R u54 Z3186 54)⟩⟩,⟨⟨(R u79 Z658 79),Z4440,(R Z7639 u110 110),(R u79 Z658 79)⟩,⟨(R u22 Z1505 22),(R Z5148 u102 102),(R u22 Z1505 22),(R u22 Z1505 22)⟩,⟨(R u54 (R u49 Z2542 49) 54),Z5981,(R u54 (R u49 Z2542 49) 54),(R u54 (R u49 Z2542 49) 54)⟩,⟨Z3436,Z6892,Z3436,Z3436⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3683,Z7043,(R u65 Z128 65)⟩,⟨(R u88 (R u84 Z1003 84) 88),Z4732,(R u88 (R u84 Z1003 84) 88),(R u88 (R u84 Z1003 84) 88)⟩,⟨Z1817,(R Z5520 u90 90),Z1817,Z1817⟩,⟨(R u63 Z2826 63),Z6223,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u79 Z328 79),Z3876,Z7187,(R u79 Z328 79)⟩,⟨Z1238,(R Z4873 u102 102),Z1238,Z1238⟩,⟨(R u112 (R u104 Z2061 104) 112),(R Z5663 u102 102),(R u112 (R u104 Z2061 104) 112),(R u112 (R u104 Z2061 104) 112)⟩,⟨(R u63 Z3037 63),(R Z6555 u110 110),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z512,Z4178,Z7361,Z512⟩,⟨Z1400,(R Z5021 u102 102),Z1400,Z1400⟩,⟨Z2340,(R Z5791 u102 102),Z2340,Z2340⟩,⟨(R u63 Z3237 63),Z6764,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z705,(R Z4519 u102 102),Z7675,Z705⟩,⟨Z1529,(R Z5175 u106 106),Z1529,Z1529⟩,⟨(R Z2593 u118 118),Z6030,(R Z2593 u118 118),(R Z2593 u118 118)⟩,⟨Z3489,Z6914,Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3561,Z6961,(R u65 Z24 65)⟩,⟨(R u79 Z749 79),Z4585,(R Z7727 u110 110),(R u79 Z749 79)⟩,⟨(R Z1627 u24 24),Z5440,(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R Z2669 u20 20),(R Z6087 u110 110),(R Z2669 u20 20),(R Z2669 u20 20)⟩⟩,⟨⟨(R u84 Z186 84),Z3741,Z7098,(R u84 Z186 84)⟩,⟨Z1064,Z4765,Z1064,Z1064⟩,⟨(R u108 (R u104 Z1862 104) 108),(R Z5548 u90 90),(R u108 (R u104 Z1862 104) 108),(R u108 (R u104 Z1862 104) 108)⟩,⟨Z2912,Z6310,Z2912,Z2912⟩⟩,⟨⟨(R u104 (R u88 Z389 88) 104),Z4004,Z7229,(R u104 (R u88 Z389 88) 104)⟩,⟨Z1291,Z4918,Z1291,Z1291⟩,⟨(R Z2130 u106 106),(R (R Z5718 u102 102) u106 106),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u108 Z3100 108),Z6663,(R u108 Z3100 108),(R u108 Z3100 108)⟩⟩,⟨⟨Z579,Z4362,Z7567,Z579⟩,⟨(R u84 Z1440 84),(R Z5103 u90 90),(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨(R Z2372 u48 48),Z5825,(R Z2372 u48 48),(R Z2372 u48 48)⟩,⟨Z3317,Z6823,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3614,(R Z6988 u110 110),(R u1 Z41 1)⟩,⟨(R u113 (R u65 Z847 65) 113),(R Z4616 u102 102),Z7767,(R u113 (R u65 Z847 65) 113)⟩,⟨Z1723,(R Z5466 u106 106),Z1723,Z1723⟩,⟨Z2694,Z6134,Z2694,Z2694⟩⟩,⟨⟨(R u65 Z238 65),Z3799,Z7122,(R u65 Z238 65)⟩,⟨Z1129,(R (R Z4819 u90 90) u106 106),Z1129,Z1129⟩,⟨(R Z1922 u102 102),(R Z5574 u90 90),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨Z2965,Z6450,Z2965,Z2965⟩⟩,⟨⟨(R u65 Z446 65),Z4052,Z7256,(R u65 Z446 65)⟩,⟨Z1307,(R Z4969 u90 90),Z1307,Z1307⟩,⟨Z2189,Z5750,Z2189,Z2189⟩,⟨(R u127 Z3151 127),Z6722,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R Z612 u80 80),(R Z4400 u90 90),Z7606,(R Z612 u80 80)⟩,⟨Z1491,Z5128,Z1491,Z1491⟩,⟨(R u113 Z2529 113),Z5915,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3394,(R Z6870 u110 110),Z3394,Z3394⟩⟩⟩,⟨⟨⟨Z88,Z3649,Z7013,Z88⟩,⟨(R u84 Z949 84),Z4676,(R u84 Z949 84),(R u84 Z949 84)⟩,⟨Z1786,(R Z5493 u106 106),Z1786,Z1786⟩,⟨(R u54 Z2767 54),Z6190,(R u54 Z2767 54),(R u54 Z2767 54)⟩⟩,⟨⟨(R (R Z298 u86 86) u102 102),Z3854,Z7151,(R (R Z298 u86 86) u102 102)⟩,⟨Z1181,Z4858,Z1181,Z1181⟩,⟨(R Z1998 u40 40),(R Z5617 u102 102),(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨(R Z3012 u106 106),(R Z6518 u110 110),(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨Z482,(R Z4136 u90 90),Z7295,Z482⟩,⟨Z1382,(R Z5003 u102 102),Z1382,Z1382⟩,⟨(R u112 (R u108 Z2285 108) 112),(R Z5771 u106 106),(R u112 (R u108 Z2285 108) 112),(R u112 (R u108 Z2285 108) 112)⟩,⟨(R u54 Z3197 54),Z6748,(R u54 Z3197 54),(R u54 Z3197 54)⟩⟩,⟨⟨Z671,Z4460,Z7644,Z671⟩,⟨(R u22 Z1509 22),Z5154,(R u22 Z1509 22),(R u22 Z1509 22)⟩,⟨(R u54 (R u49 Z2546 49) 54),Z5987,(R u54 (R u49 Z2546 49) 54),(R u54 (R u49 Z2546 49) 54)⟩,⟨Z3452,Z6898,Z3452,Z3452⟩⟩⟩,⟨⟨⟨Z141,Z3697,(R Z7049 u110 110),Z141⟩,⟨(R u88 (R u84 Z1007 84) 88),Z4738,(R u88 (R u84 Z1007 84) 88),(R u88 (R u84 Z1007 84) 88)⟩,⟨Z1828,(R (R Z5525 u90 90) u106 106),Z1828,Z1828⟩,⟨(R u127 Z2840 127),Z6242,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u79 Z341 79),Z3881,Z7192,(R u79 Z341 79)⟩,⟨Z1248,Z4882,Z1248,Z1248⟩,⟨(R u112 (R u104 Z2073 104) 112),Z5671,(R u112 (R u104 Z2073 104) 112),(R u112 (R u104 Z2073 104) 112)⟩,⟨(R u127 Z3051 127),Z6567,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u15 Z531 15),(R Z4314 u90 90),Z7413,(R u15 Z531 15)⟩,⟨Z1407,(R Z5026 u102 102),Z1407,Z1407⟩,⟨(R (R Z2344 u110 110) u111 111),(R (R Z5797 u102 102) u106 106),(R (R Z2344 u110 110) u111 111),(R (R Z2344 u110 110) u111 111)⟩,⟨(R u63 Z3242 63),Z6781,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R (R Z720 u80 80) u110 110),Z4544,Z7686,(R (R Z720 u80 80) u110 110)⟩,⟨(R (R Z1547 u86 86) u90 90),Z5186,(R (R Z1547 u86 86) u90 90),(R (R Z1547 u86 86) u90 90)⟩,⟨(R u49 Z2598 49),Z6038,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3496,Z6920,Z3496,Z3496⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3574,Z6970,(R u65 Z28 65)⟩,⟨(R (R (R u79 Z757 79) u80 80) u111 111),(R Z4590 u102 102),Z7735,(R (R (R u79 Z757 79) u80 80) u111 111)⟩,⟨(R Z1631 u24 24),(R Z5445 u102 102),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R Z2673 u20 20),Z6099,(R Z2673 u20 20),(R Z2673 u20 20)⟩⟩,⟨⟨(R u1 Z200 1),Z3746,Z7104,(R u1 Z200 1)⟩,⟨(R Z1074 u86 86),Z4803,(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z1873,(R (R Z5553 u90 90) u102 102),Z1873,Z1873⟩,⟨(R u49 Z2930 49),Z6327,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u104 (R u88 Z398 88) 104),(R Z4016 u102 102),Z7237,(R u104 (R u88 Z398 88) 104)⟩,⟨Z1295,Z4953,Z1295,Z1295⟩,⟨Z2135,(R Z5723 u102 102),Z2135,Z2135⟩,⟨(R u108 Z3111 108),(R Z6691 u110 110),(R u108 Z3111 108),(R u108 Z3111 108)⟩⟩,⟨⟨(R Z589 u44 44),(R Z4372 u90 90),Z7579,(R Z589 u44 44)⟩,⟨Z1455,(R (R Z5108 u90 90) u106 106),Z1455,Z1455⟩,⟨(R u63 (R u15 Z2420 15) 63),Z5837,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3321,Z6829,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3618,Z6993,(R u1 Z45 1)⟩,⟨Z864,Z4628,Z7786,Z864⟩,⟨Z1736,Z5471,Z1736,Z1736⟩,⟨(R u54 (R u49 Z2707 49) 54),Z6147,(R u54 (R u49 Z2707 49) 54),(R u54 (R u49 Z2707 49) 54)⟩⟩,⟨⟨(R u22 Z250 22),Z3820,Z7128,(R u22 Z250 22)⟩,⟨(R Z1151 u24 24),(R Z4831 u106 106),(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨Z1931,(R Z5586 u90 90),Z1931,Z1931⟩,⟨Z2977,Z6463,Z2977,Z2977⟩⟩,⟨⟨(R u65 Z452 65),Z4080,Z7262,(R u65 Z452 65)⟩,⟨Z1341,(R Z4977 u90 90),Z1341,Z1341⟩,⟨Z2215,(R (R Z5754 u102 102) u106 106),Z2215,Z2215⟩,⟨(R u127 Z3162 127),Z6728,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u15 Z630 15),(R Z4418 u90 90),Z7622,(R u15 Z630 15)⟩,⟨Z1496,Z5137,Z1496,Z1496⟩,⟨(R u113 Z2533 113),Z5958,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3412,Z6882,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3663,Z7026,(R u1 Z102 1)⟩,⟨(R u84 Z953 84),Z4698,(R u84 Z953 84),(R u84 Z953 84)⟩,⟨Z1791,Z5508,Z1791,Z1791⟩,⟨(R u54 (R u22 Z2773 22) 54),Z6199,(R u54 (R u22 Z2773 22) 54),(R u54 (R u22 Z2773 22) 54)⟩⟩,⟨⟨(R u15 Z305 15),Z3862,(R Z7167 u110 110),(R u15 Z305 15)⟩,⟨(R u88 Z1217 88),Z4863,(R u88 Z1217 88),(R u88 Z1217 88)⟩,⟨(R u104 Z2004 104),(R Z5636 u106 106),(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R (R Z3016 u90 90) u106 106),Z6531,(R (R Z3016 u90 90) u106 106),(R (R Z3016 u90 90) u106 106)⟩⟩,⟨⟨Z486,(R Z4154 u102 102),Z7321,Z486⟩,⟨Z1389,Z5010,Z1389,Z1389⟩,⟨(R u108 (R Z2292 u106 106) 108),Z5778,(R u108 (R Z2292 u106 106) 108),(R u108 (R Z2292 u106 106) 108)⟩,⟨(R (R Z3225 u118 118) u128 128),Z6753,(R (R Z3225 u118 118) u128 128),(R (R Z3225 u118 118) u128 128)⟩⟩,⟨⟨Z690,(R Z4478 u102 102),Z7651,Z690⟩,⟨Z1513,(R (R Z5158 u102 102) u106 106),Z1513,Z1513⟩,⟨(R u49 Z2550 49),Z5998,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3458,Z6904,Z3458,Z3458⟩⟩⟩,⟨⟨⟨Z152,Z3704,Z7057,Z152⟩,⟨(R u84 Z1011 84),Z4743,(R u84 Z1011 84),(R u84 Z1011 84)⟩,⟨(R u108 Z1846 108),(R (R Z5533 u90 90) u102 102),(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R u127 Z2849 127),Z6255,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨Z349,Z3885,Z7199,Z349⟩,⟨Z1259,Z4889,Z1259,Z1259⟩,⟨Z2083,(R Z5679 u102 102),Z2083,Z2083⟩,⟨(R u127 Z3063 127),Z6579,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u79 Z545 79),Z4322,Z7423,(R u79 Z545 79)⟩,⟨(R Z1416 u20 20),(R Z5040 u106 106),(R Z1416 u20 20),(R Z1416 u20 20)⟩,⟨Z2354,(R Z5802 u102 102),Z2354,Z2354⟩,⟨(R u127 Z3254 127),Z6790,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u15 Z727 15),(R Z4555 u102 102),(R Z7693 u110 110),(R u15 Z727 15)⟩,⟨(R (R Z1551 u86 86) u90 90),(R Z5418 u90 90),(R (R Z1551 u86 86) u90 90),(R (R Z1551 u86 86) u90 90)⟩,⟨(R u113 Z2623 113),Z6050,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3505,Z6931,Z3505,Z3505⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3539,Z6937,(R u1 Z12 1)⟩,⟨(R u15 Z734 15),Z4568,Z7702,(R u15 Z734 15)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z5424 u90 90) u106 106),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2635 113),Z6066,(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨(R Z165 u20 20),Z3719,Z7070,(R Z165 u20 20)⟩,⟨(R u84 Z1020 84),(R Z4754 u90 90),(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨(R u108 Z1853 108),(R Z5539 u90 90),(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R u54 Z2860 54),(R Z6279 u110 110),(R u54 Z2860 54),(R u54 Z2860 54)⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z3980,Z7218,(R (R Z376 u24 24) u40 40)⟩,⟨(R Z1282 u90 90),Z4902,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2096,Z5709,Z2096,Z2096⟩,⟨(R Z3092 u44 44),Z6607,(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨(R u79 Z557 79),Z4340,Z7433,(R u79 Z557 79)⟩,⟨Z1427,Z5091,Z1427,Z1427⟩,⟨Z2365,(R Z5810 u102 102),Z2365,Z2365⟩,⟨(R (R u127 (R Z3263 u111 111) 127) u128 128),(R Z6814 u110 110),(R (R u127 (R Z3263 u111 111) 127) u128 128),(R (R u127 (R Z3263 u111 111) 127) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3589,Z6976,(R u65 Z34 65)⟩,⟨(R u15 Z764 15),(R Z4598 u102 102),Z7745,(R u15 Z764 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5455 u102 102),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2684,Z6110,Z2684,Z2684⟩⟩,⟨⟨(R u65 Z221 65),Z3765,Z7112,(R u65 Z221 65)⟩,⟨(R u54 (R u22 Z1085 22) 54),Z4812,(R u54 (R u22 Z1085 22) 54),(R u54 (R u22 Z1085 22) 54)⟩,⟨Z1894,(R (R Z5559 u90 90) u106 106),Z1894,Z1894⟩,⟨(R u113 Z2947 113),Z6406,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u1 Z415 1),Z4030,Z7245,(R u1 Z415 1)⟩,⟨Z1300,Z4958,Z1300,Z1300⟩,⟨Z2145,(R Z5732 u106 106),Z2145,Z2145⟩,⟨(R u63 Z3125 63),Z6713,(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u108 Z595 108),(R Z4384 u90 90),(R Z7593 u110 110),(R u108 Z595 108)⟩,⟨Z1478,Z5116,Z1478,Z1478⟩,⟨(R u49 Z2515 49),(R Z5851 u106 106),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3328,Z6836,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3635,Z7001,(R u65 Z66 65)⟩,⟨Z917,Z4648,(R Z7812 u110 110),Z917⟩,⟨(R Z1761 u102 102),(R Z5478 u102 102),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u113 Z2744 113),Z6166,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u22 Z267 22),Z3830,Z7136,(R u22 Z267 22)⟩,⟨(R u88 Z1159 88),Z4848,(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨Z1942,Z5605,Z1942,Z1942⟩,⟨Z2987,Z6490,Z2987,Z2987⟩⟩,⟨⟨Z472,Z4098,Z7271,Z472⟩,⟨Z1364,(R Z4984 u106 106),Z1364,Z1364⟩,⟨(R u108 Z2224 108),(R Z5760 u102 102),(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨Z3175,Z6737,Z3175,Z3175⟩⟩,⟨⟨(R u79 Z648 79),Z4432,Z7634,(R u79 Z648 79)⟩,⟨(R u22 Z1502 22),Z5145,(R u22 Z1502 22),(R u22 Z1502 22)⟩,⟨(R u113 Z2538 113),Z5967,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3432,Z6889,Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3671,Z7040,(R u65 Z118 65)⟩,⟨(R u84 Z1000 84),Z4724,(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨Z1813,(R (R Z5514 u90 90) u106 106),Z1813,Z1813⟩,⟨(R u63 Z2814 63),(R Z6218 u110 110),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u15 Z317 15),Z3873,Z7178,(R u15 Z317 15)⟩,⟨(R u88 (R Z1232 u86 86) 88),(R (R Z4869 u102 102) u106 106),(R u88 (R Z1232 u86 86) 88),(R u88 (R Z1232 u86 86) 88)⟩,⟨(R u104 Z2013 104),Z5655,(R u104 Z2013 104),(R u104 Z2013 104)⟩,⟨(R u63 Z3024 63),Z6546,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R (R Z509 u90 90) u106 106),Z4168,Z7350,(R (R Z509 u90 90) u106 106)⟩,⟨Z1395,Z5018,Z1395,Z1395⟩,⟨Z2319,Z5788,Z2319,Z2319⟩,⟨(R u63 Z3233 63),(R Z6760 u110 110),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z695,Z4504,Z7661,Z695⟩,⟨(R u22 Z1518 22),(R Z5164 u102 102),(R u22 Z1518 22),(R u22 Z1518 22)⟩,⟨(R u113 Z2575 113),Z6019,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3465,Z6909,Z3465,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3553,Z6945,(R u65 Z21 65)⟩,⟨(R u15 Z741 15),Z4579,(R Z7719 u110 110),(R u15 Z741 15)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5432,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2652,Z6078,Z2652,Z2652⟩⟩,⟨⟨Z178,Z3735,Z7095,Z178⟩,⟨Z1037,(R Z4759 u102 102),Z1037,Z1037⟩,⟨(R u108 Z1858 108),(R Z5543 u90 90),(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨(R u88 Z2892 88),Z6298,(R u88 Z2892 88),(R u88 Z2892 88)⟩⟩,⟨⟨Z380,(R Z3996 u90 90),Z7226,Z380⟩,⟨Z1287,Z4910,Z1287,Z1287⟩,⟨Z2107,Z5715,Z2107,Z2107⟩,⟨(R Z3096 u44 44),Z6627,(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨Z568,Z4350,Z7450,Z568⟩,⟨(R u84 Z1437 84),Z5099,(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨(R Z2369 u48 48),(R Z5818 u106 106),(R Z2369 u48 48),(R Z2369 u48 48)⟩,⟨(R u63 Z3269 63),Z6819,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3595,Z6982,(R u1 Z38 1)⟩,⟨(R u49 (R u1 Z827 1) 49),(R Z4610 u102 102),Z7758,(R u49 (R u1 Z827 1) 49)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5463,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u84 Z2691 84),Z6126,(R u84 Z2691 84),(R u84 Z2691 84)⟩⟩,⟨⟨(R u65 Z232 65),Z3774,Z7118,(R u65 Z232 65)⟩,⟨(R u54 (R u22 Z1095 22) 54),(R Z4816 u90 90),(R u54 (R u22 Z1095 22) 54),(R u54 (R u22 Z1095 22) 54)⟩,⟨(R Z1918 u102 102),(R (R Z5567 u90 90) u106 106),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u113 Z2956 113),(R Z6435 u110 110),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u65 Z437 65),Z4044,Z7251,(R u65 Z437 65)⟩,⟨Z1304,(R Z4966 u90 90),Z1304,Z1304⟩,⟨Z2155,(R Z5737 u106 106),Z2155,Z2155⟩,⟨(R u63 Z3136 63),Z6719,(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨(R u108 Z606 108),(R (R Z4393 u90 90) u106 106),(R Z7601 u110 110),(R u108 Z606 108)⟩,⟨Z1482,Z5124,Z1482,Z1482⟩,⟨(R u113 Z2526 113),Z5879,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3359,Z6847,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3642,Z7008,(R u65 Z70 65)⟩,⟨(R Z940 u20 20),(R Z4668 u106 106),Z7841,(R Z940 u20 20)⟩,⟨Z1770,(R Z5488 u106 106),Z1770,Z1770⟩,⟨(R u54 (R u22 Z2757 22) 54),Z6175,(R u54 (R u22 Z2757 22) 54),(R u54 (R u22 Z2757 22) 54)⟩⟩,⟨⟨(R Z295 u102 102),Z3847,Z7144,(R Z295 u102 102)⟩,⟨Z1167,(R Z4852 u106 106),Z1167,Z1167⟩,⟨Z1977,Z5614,Z1977,Z1977⟩,⟨Z2991,Z6498,Z2991,Z2991⟩⟩,⟨⟨Z478,Z4120,(R Z7287 u110 110),Z478⟩,⟨Z1371,(R Z4993 u102 102),Z1371,Z1371⟩,⟨(R u112 (R u108 Z2274 108) 112),Z5767,(R u112 (R u108 Z2274 108) 112),(R u112 (R u108 Z2274 108) 112)⟩,⟨(R u54 Z3188 54),(R Z6744 u110 110),(R u54 Z3188 54),(R u54 Z3188 54)⟩⟩,⟨⟨(R u79 Z659 79),(R Z4444 u106 106),Z7640,(R u79 Z659 79)⟩,⟨Z1506,Z5149,Z1506,Z1506⟩,⟨(R u49 Z2543 49),Z5982,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3437,Z6893,Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3684,Z7044,(R u65 Z129 65)⟩,⟨(R u84 Z1004 84),Z4733,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1818,(R Z5521 u90 90),Z1818,Z1818⟩,⟨Z2829,Z6230,Z2829,Z2829⟩⟩,⟨⟨(R u79 Z331 79),Z3878,Z7189,(R u79 Z331 79)⟩,⟨Z1239,(R Z4874 u102 102),Z1239,Z1239⟩,⟨(R u104 Z2062 104),(R Z5665 u106 106),(R u104 Z2062 104),(R u104 Z2062 104)⟩,⟨(R u127 Z3045 127),Z6558,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u15 Z518 15),Z4180,Z7387,(R u15 Z518 15)⟩,⟨Z1401,(R (R Z5022 u102 102) u106 106),Z1401,Z1401⟩,⟨Z2341,(R Z5793 u102 102),Z2341,Z2341⟩,⟨(R u63 Z3238 63),Z6767,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z714,(R Z4520 u102 102),Z7677,Z714⟩,⟨Z1530,(R Z5176 u106 106),Z1530,Z1530⟩,⟨Z2594,Z6031,Z2594,Z2594⟩,⟨Z3491,Z6916,Z3491,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3564,Z6965,(R u65 Z25 65)⟩,⟨(R u79 Z751 79),Z4587,(R Z7729 u110 110),(R u79 Z751 79)⟩,⟨(R Z1628 u24 24),Z5441,(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R Z2670 u20 20),Z6090,(R Z2670 u20 20),(R Z2670 u20 20)⟩⟩,⟨⟨(R u84 Z187 84),Z3742,Z7099,(R u84 Z187 84)⟩,⟨(R Z1070 u86 86),Z4766,(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R u104 Z1863 104),(R Z5550 u90 90),(R u104 Z1863 104),(R u104 Z1863 104)⟩,⟨(R u49 Z2920 49),Z6311,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u88 Z391 88),Z4006,Z7232,(R u88 Z391 88)⟩,⟨Z1292,Z4919,Z1292,Z1292⟩,⟨(R Z2131 u106 106),(R Z5719 u102 102),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨Z3101,Z6670,Z3101,Z3101⟩⟩,⟨⟨Z582,Z4366,Z7575,Z582⟩,⟨(R Z1443 u90 90),(R Z5104 u90 90),(R Z1443 u90 90),(R Z1443 u90 90)⟩,⟨Z2373,Z5829,Z2373,Z2373⟩,⟨Z3318,(R Z6825 u110 110),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3615,Z6989,(R u1 Z42 1)⟩,⟨(R u113 (R u65 Z853 65) 113),(R Z4618 u102 102),Z7770,(R u113 (R u65 Z853 65) 113)⟩,⟨Z1733,Z5467,Z1733,Z1733⟩,⟨Z2700,Z6135,Z2700,Z2700⟩⟩,⟨⟨(R u65 Z239 65),Z3800,(R Z7124 u110 110),(R u65 Z239 65)⟩,⟨Z1141,(R Z4824 u90 90),Z1141,Z1141⟩,⟨Z1923,(R Z5579 u90 90),Z1923,Z1923⟩,⟨Z2966,Z6454,Z2966,Z2966⟩⟩,⟨⟨(R u65 Z447 65),Z4062,Z7257,(R u65 Z447 65)⟩,⟨Z1308,(R (R Z4970 u90 90) u102 102),Z1308,Z1308⟩,⟨(R Z2211 u44 44),Z5751,(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨(R u127 Z3152 127),Z6723,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z618,(R Z4404 u90 90),Z7611,Z618⟩,⟨Z1493,(R Z5129 u102 102),Z1493,Z1493⟩,⟨(R u113 Z2530 113),Z5943,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3395,Z6873,Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3651,Z7015,(R u1 Z89 1)⟩,⟨(R u84 Z950 84),Z4684,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1787,Z5496,Z1787,Z1787⟩,⟨(R u54 (R u22 Z2768 22) 54),Z6194,(R u54 (R u22 Z2768 22) 54),(R u54 (R u22 Z2768 22) 54)⟩⟩,⟨⟨(R (R Z299 u86 86) u102 102),Z3858,(R Z7159 u110 110),(R (R Z299 u86 86) u102 102)⟩,⟨(R u88 (R u84 Z1213 84) 88),(R Z4859 u102 102),(R u88 (R u84 Z1213 84) 88),(R u88 (R u84 Z1213 84) 88)⟩,⟨(R Z1999 u40 40),(R (R Z5618 u102 102) u106 106),(R Z1999 u40 40),(R Z1999 u40 40)⟩,⟨(R Z3013 u90 90),(R Z6519 u110 110),(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨Z483,Z4140,Z7296,Z483⟩,⟨Z1383,Z5004,Z1383,Z1383⟩,⟨(R u112 (R u108 Z2286 108) 112),(R Z5772 u106 106),(R u112 (R u108 Z2286 108) 112),(R u112 (R u108 Z2286 108) 112)⟩,⟨Z3200,Z6749,Z3200,Z3200⟩⟩,⟨⟨Z676,Z4468,Z7646,Z676⟩,⟨Z1510,Z5155,Z1510,Z1510⟩,⟨(R u54 (R u49 Z2547 49) 54),Z5990,(R u54 (R u49 Z2547 49) 54),(R u54 (R u49 Z2547 49) 54)⟩,⟨Z3454,Z6900,Z3454,Z3454⟩⟩⟩,⟨⟨⟨Z146,Z3699,Z7050,Z146⟩,⟨(R u88 (R u84 Z1008 84) 88),Z4740,(R u88 (R u84 Z1008 84) 88),(R u88 (R u84 Z1008 84) 88)⟩,⟨Z1834,(R Z5530 u90 90),Z1834,Z1834⟩,⟨(R u127 Z2841 127),Z6246,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u79 Z343 79),Z3882,Z7193,(R u79 Z343 79)⟩,⟨Z1254,(R Z4886 u106 106),Z1254,Z1254⟩,⟨(R u112 (R u104 Z2074 104) 112),(R (R Z5673 u102 102) u106 106),(R u112 (R u104 Z2074 104) 112),(R u112 (R u104 Z2074 104) 112)⟩,⟨(R u127 Z3057 127),Z6570,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u79 Z539 79),(R Z4316 u90 90),Z7414,(R u79 Z539 79)⟩,⟨Z1410,(R Z5027 u102 102),Z1410,Z1410⟩,⟨(R (R Z2345 u110 110) u111 111),(R (R Z5799 u102 102) u106 106),(R (R Z2345 u110 110) u111 111),(R (R Z2345 u110 110) u111 111)⟩,⟨(R u63 Z3244 63),Z6782,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R (R Z721 u80 80) u110 110),Z4550,Z7688,(R (R Z721 u80 80) u110 110)⟩,⟨(R (R Z1548 u86 86) u90 90),Z5190,(R (R Z1548 u86 86) u90 90),(R (R Z1548 u86 86) u90 90)⟩,⟨(R u49 Z2610 49),Z6039,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3498,Z6921,Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3575,Z6971,(R u65 Z29 65)⟩,⟨(R u15 Z759 15),(R Z4592 u102 102),(R Z7737 u110 110),(R u15 Z759 15)⟩,⟨(R u88 Z1643 88),(R Z5447 u106 106),(R u88 Z1643 88),(R u88 Z1643 88)⟩,⟨Z2678,Z6102,Z2678,Z2678⟩⟩,⟨⟨(R u1 Z201 1),Z3747,Z7106,(R u1 Z201 1)⟩,⟨Z1075,(R Z4804 u102 102),Z1075,Z1075⟩,⟨Z1874,(R (R Z5554 u90 90) u102 102),Z1874,Z1874⟩,⟨(R u49 Z2932 49),(R Z6334 u110 110),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z406,Z4018,Z7238,Z406⟩,⟨Z1296,Z4954,Z1296,Z1296⟩,⟨Z2141,(R Z5724 u102 102),Z2141,Z2141⟩,⟨(R u108 Z3113 108),(R Z6697 u110 110),(R u108 Z3113 108),(R u108 Z3113 108)⟩⟩,⟨⟨(R Z590 u44 44),(R Z4374 u90 90),(R Z7584 u110 110),(R Z590 u44 44)⟩,⟨Z1464,(R Z5112 u90 90),Z1464,Z1464⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z5840 u106 106),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3324,Z6830,Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3619,Z6995,(R u65 Z62 65)⟩,⟨(R u22 Z881 22),Z4632,(R Z7791 u110 110),(R u22 Z881 22)⟩,⟨Z1737,Z5472,Z1737,Z1737⟩,⟨(R u49 Z2719 49),(R Z6154 u110 110),(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨Z256,Z3823,Z7129,Z256⟩,⟨(R Z1153 u24 24),Z4836,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R u54 Z1932 54),Z5596,(R u54 Z1932 54),(R u54 Z1932 54)⟩,⟨Z2978,Z6470,Z2978,Z2978⟩⟩,⟨⟨Z455,(R Z4086 u102 102),Z7264,Z455⟩,⟨Z1343,(R Z4978 u90 90),Z1343,Z1343⟩,⟨(R u108 Z2217 108),(R Z5755 u102 102),(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R u127 Z3163 127),Z6730,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u15 Z634 15),(R Z4420 u90 90),(R Z7627 u110 110),(R u15 Z634 15)⟩,⟨Z1497,Z5138,Z1497,Z1497⟩,⟨(R u113 Z2534 113),Z5959,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3413,Z6884,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3665,(R Z7031 u110 110),(R u1 Z104 1)⟩,⟨Z961,Z4700,Z961,Z961⟩,⟨Z1808,(R Z5509 u90 90),Z1808,Z1808⟩,⟨(R u54 Z2774 54),Z6202,(R u54 Z2774 54),(R u54 Z2774 54)⟩⟩,⟨⟨(R u15 Z308 15),Z3863,(R Z7169 u110 110),(R u15 Z308 15)⟩,⟨(R u88 Z1218 88),Z4865,(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨(R u104 Z2006 104),Z5650,(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨(R (R Z3017 u90 90) u106 106),Z6534,(R (R Z3017 u90 90) u106 106),(R (R Z3017 u90 90) u106 106)⟩⟩,⟨⟨Z496,(R Z4156 u102 102),Z7331,Z496⟩,⟨Z1390,Z5011,Z1390,Z1390⟩,⟨Z2295,Z5780,Z2295,Z2295⟩,⟨(R (R Z3226 u110 110) u128 128),Z6754,(R (R Z3226 u110 110) u128 128),(R (R Z3226 u110 110) u128 128)⟩⟩,⟨⟨Z691,(R Z4480 u102 102),Z7654,Z691⟩,⟨(R u22 Z1514 22),(R Z5159 u102 102),(R u22 Z1514 22),(R u22 Z1514 22)⟩,⟨(R u49 Z2551 49),Z6006,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3460,Z6905,Z3460,Z3460⟩⟩⟩,⟨⟨⟨Z154,Z3706,Z7058,Z154⟩,⟨(R u84 Z1012 84),(R Z4744 u106 106),(R u84 Z1012 84),(R u84 Z1012 84)⟩,⟨(R u108 (R u104 Z1849 104) 108),(R Z5534 u90 90),(R u108 (R u104 Z1849 104) 108),(R u108 (R u104 Z1849 104) 108)⟩,⟨(R u127 Z2850 127),Z6258,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨Z353,Z3886,Z7201,Z353⟩,⟨Z1260,Z4891,Z1260,Z1260⟩,⟨Z2084,(R Z5690 u106 106),Z2084,Z2084⟩,⟨Z3068,(R Z6587 u110 110),Z3068,Z3068⟩⟩,⟨⟨(R u79 Z550 79),Z4324,Z7424,(R u79 Z550 79)⟩,⟨(R Z1418 u20 20),Z5054,(R Z1418 u20 20),(R Z1418 u20 20)⟩,⟨Z2355,(R Z5804 u102 102),Z2355,Z2355⟩,⟨(R u127 Z3256 127),Z6806,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u15 Z728 15),(R Z4556 u102 102),Z7694,(R u15 Z728 15)⟩,⟨(R (R Z1552 u86 86) u90 90),(R Z5419 u90 90),(R (R Z1552 u86 86) u90 90),(R (R Z1552 u86 86) u90 90)⟩,⟨(R u113 Z2624 113),Z6054,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3506,Z6933,Z3506,Z3506⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39958 ok39958)
