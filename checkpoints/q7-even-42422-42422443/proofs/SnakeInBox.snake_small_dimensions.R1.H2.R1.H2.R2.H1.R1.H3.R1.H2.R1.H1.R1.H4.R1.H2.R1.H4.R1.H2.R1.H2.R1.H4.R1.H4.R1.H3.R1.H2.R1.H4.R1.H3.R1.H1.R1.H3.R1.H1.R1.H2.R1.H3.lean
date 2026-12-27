import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1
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
private def s18461 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 819734300642705424) (lf 155653) (lf 155653)) (node (lf 100617462112403) (lf 1117010363385823272) (lf 100617462112403) (lf 100617462112403)) (node (lf 1827031) (lf 12818350122) (lf 1827031) (lf 1827031)) (lf 3244301)) (node (node (lf 13624270987) (lf 9150512881256066826256) (lf 13624270987) (lf 13624270987)) (node (lf 1126004372998078618) (lf 1080976072969682998) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 13282160193960349040680) (lf 990866690986508296) (lf 13282160193960349040680) (lf 13282160193960349040680)) (lf 3293521)) (node (node (lf 5838921751) (lf 963875879145439256) (lf 5838921751) (lf 5838921751)) (node (lf 127556839325832) (lf 981897982155374670) (lf 127556839325832) (lf 127556839325832)) (node (lf 16846315699) (lf 127550328487972) (lf 16846315699) (lf 16846315699)) (lf 927831143100301328)) (node (node (lf 6510092321) (lf 963880281889751068) (lf 6510092321) (lf 6510092321)) (node (lf 65426915254355) (lf 122610311200780) (lf 65426915254355) (lf 65426915254355)) (lf 68727732084845) (lf 1008905283517022260))) (node (node (node (lf 1597579) (lf 783705503087001616) (lf 1597579) (lf 1597579)) (node (lf 7852171301) (lf 112163609231406) (lf 7852171301) (lf 7852171301)) (node (lf 106994141370981130044981282) (lf 108858027065412) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3522847)) (node (node (lf 9731956871) (lf 95660598951960) (lf 9731956871) (lf 9731956871)) (node (lf 2072733) (lf 927853686309896256) (lf 2072733) (lf 2072733)) (node (lf 16040943819) (lf 97859890610188) (lf 16040943819) (lf 16040943819)) (lf 3293533)) (node (node (lf 6107389979) (lf 119860458373144) (lf 6107389979) (lf 6107389979)) (node (lf 8634058124478159274122) (lf 9150548944137946316878) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16980549813) (lf 1098993765584617508) (lf 16980549813) (lf 16980549813)) (lf 13423370264)) (node (node (lf 10773348927598900822020) (lf 1008905279020367912) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 1549304248956297302) (lf 945837291984273428) (lf 1549304248956297302) (lf 1549304248956297302)) (lf 2105583) (lf 1135007172595253302))) (node (node (node (lf 1105927) (lf 7084360451406527102992) (lf 1105927) (lf 1105927)) (node (lf 1107989974220161174) (lf 112163609280564) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 1876069) (lf 134153237332036) (lf 1876069) (lf 1876069)) (lf 3457327)) (node (node (lf 3422724115) (lf 1008901980485435416) (lf 3422724115) (lf 3422724115)) (node (lf 581699) (lf 9150548936441364922432) (lf 581699) (lf 581699)) (node (lf 16175194287) (lf 134148203773964) (lf 16175194287) (lf 16175194287)) (lf 3375473)) (node (node (lf 10537361557) (lf 1008926169741606936) (lf 10537361557) (lf 10537361557)) (node (lf 1071978770998050958) (lf 127558314950719) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 2039929) (lf 1098969576328691750) (lf 2039929) (lf 2039929)) (lf 1008913529384468508)) (node (node (lf 7046766631) (lf 109964048203816) (lf 7046766631) (lf 7046766631)) (node (lf 8191345281055680184474) (lf 12818350116) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 8658067521) (lf 131954818441328))) (node (node (node (lf 7305658333200028598407) (lf 918839886764048400) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 3557105689) (lf 9150566944242804670516) (lf 3557105689) (lf 3557105689)) (node (lf 7449927719) (lf 14966161496) (lf 7449927719) (lf 7449927719)) (lf 3195205)) (node (node (lf 29139004497941) (lf 963870381587218456) (lf 29139004497941) (lf 29139004497941)) (node (lf 12027736546106338197510) (lf 981897981886939214) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 140753663541480) (lf 1098959680724041748) (lf 140753663541480) (lf 140753663541480)) (lf 3506557)) (node (node (lf 1269903) (lf 1116978477548240924) (lf 1269903) (lf 1269903)) (node (lf 16309215443) (lf 81370235961356) (lf 16309215443) (lf 16309215443)) (node (lf 8389615707) (lf 1044946171204288580) (lf 8389615707) (lf 8389615707)) (lf 131952334995496)) (node (node (lf 16040452263) (lf 138551887888424) (lf 16040452263) (lf 16040452263)) (node (lf 15101305037) (lf 122606686912550) (lf 15101305037) (lf 15101305037)) (lf 9482761497348356702400) (lf 1117005968225271886)))) (node (node (node (node (lf 77978150488493595035746308) (lf 112159849906192) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 6863008549520194945170) (lf 1117012562409111592) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 140752589668572) (lf 12818513962) (lf 140752589668572) (lf 140752589668572)) (lf 3178773)) (node (node (lf 15944059559941) (lf 9150593946049359642640) (lf 15944059559941) (lf 15944059559941)) (node (lf 1532085) (lf 7600923351756606799930) (lf 1532085) (lf 1532085)) (node (lf 136904835915977) (lf 747672307753074696) (lf 136904835915977) (lf 136904835915977)) (lf 3293523)) (node (node (lf 14429642887) (lf 1116998268757737496) (lf 14429642887) (lf 14429642887)) (node (lf 12175328513094792527882) (lf 1008923977966157910) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 68727597867061) (lf 990889780730806308) (lf 68727597867061) (lf 68727597867061)) (lf 1134996725959720976)) (node (node (lf 15100813457) (lf 981896879422521372) (lf 15100813457) (lf 15100813457)) (node (lf 103367511432038389123694614) (lf 134155384815628) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (lf 14020102025499227553884) (lf 1135014320561684532))) (node (node (node (lf 872488965) (lf 112159850037264) (lf 872488965) (lf 872488965)) (node (lf 16443154611) (lf 6863008549512073887796) (lf 16443154611) (lf 16443154611)) (node (lf 1876163) (lf 115455096930372) (lf 1876163) (lf 1876163)) (lf 3260709)) (node (node (lf 11745222791) (lf 105557411561496) (lf 11745222791) (lf 11745222791)) (node (lf 516155) (lf 1080976073640771648) (lf 516155) (lf 516155)) (node (lf 68727060930661) (lf 7248052236) (lf 68727060930661) (lf 68727060930661)) (lf 3490145)) (node (node (lf 14698111123) (lf 138552156323864) (lf 14698111123) (lf 14698111123)) (node (lf 14765629642) (lf 9150666037728258162766) (lf 14765629642) (lf 14765629642)) (node (lf 8121147447) (lf 134148203937828) (lf 8121147447) (lf 8121147447)) (lf 117658683621400)) (node (node (lf 88859811120685952419553314) (lf 109963377033256) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 1794139) (lf 1044957719029415956) (lf 1794139) (lf 1794139)) (lf 2056431) (lf 112163273834560))) (node (node (node (lf 4764917767) (lf 7896017190651223769104) (lf 4764917767) (lf 4764917767)) (node (lf 3691421737) (lf 963882482523619380) (lf 3691421737) (lf 3691421737)) (node (lf 7047258149) (lf 1004418178912763974) (lf 7047258149) (lf 7047258149)) (lf 3277113)) (node (node (lf 5570453523) (lf 109963242799128) (lf 5570453523) (lf 5570453523)) (node (lf 1663171) (lf 9150593972437638709312) (lf 1663171) (lf 1663171)) (node (lf 16040911023) (lf 81368424153108) (lf 16040911023) (lf 16040911023)) (lf 3195253)) (node (node (lf 14832345237) (lf 1117015860944044056) (lf 14832345237) (lf 14832345237)) (node (lf 6510206993) (lf 122604673597448) (lf 6510206993) (lf 6510206993)) (node (lf 70926621024345) (lf 115454224400426) (lf 70926621024345) (lf 70926621024345)) (lf 102265520603176)) (node (node (lf 7046766601) (lf 981890277923356712) (lf 7046766601) (lf 7046766601)) (node (lf 1810525) (lf 115455096930340) (lf 1810525) (lf 1810525)) (lf 8657969249) (lf 113263389466702))) (node (node (node (lf 9740061023700435124228) (lf 8265006115321614434320) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 8120705065) (lf 9150666023434607001652) (lf 8120705065) (lf 8120705065)) (node (lf 16577798375) (lf 1044956066809110620) (lf 16577798375) (lf 16577798375)) (lf 3342661)) (node (node (lf 10182836929063844724740) (lf 1116992771199516696) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 113812943986823) (lf 1135020369217814606) (lf 113812943986823) (lf 113812943986823)) (node (lf 7852679251) (lf 9003056024455457079316) (lf 7852679251) (lf 7852679251)) (lf 3473791)) (node (node (lf 1826967) (lf 9150395794262824747036) (lf 1826967) (lf 1826967)) (node (lf 8929206034056095482002) (lf 14965571596) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 8255266875) (lf 127550328864836) (lf 8255266875) (lf 8255266875)) (lf 819750800632234030)) (node (node (lf 1974447) (lf 131955086458920) (lf 1974447) (lf 1974447)) (node (lf 123709890863261) (lf 91265841004582) (lf 123709890863261) (lf 123709890863261)) (lf 3227907) (lf 1008923977362178134)))) (node (node (node (node (lf 1335429) (lf 1008885487810838544) (lf 1335429) (lf 1335429)) (node (lf 8929061901273685835922) (lf 1117024657037197352) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 140752589668512) (lf 134155384815658) (lf 140752589668512) (lf 140752589668512)) (lf 3326229)) (node (node (lf 1171471) (lf 109961631989784) (lf 1171471) (lf 1171471)) (node (lf 12953493661) (lf 1080973874214862906) (lf 12953493661) (lf 12953493661)) (node (lf 136905372803273) (lf 9002812823478508863496) (lf 136905372803273) (lf 136905372803273)) (lf 3277145)) (node (node (lf 5972893719) (lf 117661166649368) (lf 5972893719) (lf 5972893719)) (node (lf 113813212455051) (lf 1135026966556016730) (lf 113813212455051) (lf 113813212455051)) (node (lf 136905641320629) (lf 115454224400420) (lf 136905641320629) (lf 136905641320629)) (lf 95668450738200)) (node (node (lf 319523) (lf 1135019266753396764) (lf 319523) (lf 319523)) (node (lf 999917328870719638) (lf 1004393986301149204) (lf 999917328870719638) (lf 999917328870719638)) (lf 17249050869) (lf 112163273752630))) (node (node (node (lf 1409392645) (lf 1080943082922639376) (lf 1409392645) (lf 1409392645)) (node (lf 1499191) (lf 8855274923874838855732) (lf 1499191) (lf 1499191)) (node (lf 1892547) (lf 14965997636) (lf 1892547) (lf 1892547)) (lf 3211559)) (node (node (lf 1140973581) (lf 117653515862040) (lf 1140973581) (lf 1140973581)) (node (lf 1564859) (lf 8043708263219759530048) (lf 1564859) (lf 1564859)) (node (lf 7584211023) (lf 91266713174028) (lf 7584211023) (lf 7584211023)) (lf 3342691)) (node (node (lf 15944730714125) (lf 1080977167783411736) (lf 15944730714125) (lf 15944730714125)) (node (lf 5302214671) (lf 9298140915524447191126) (lf 5302214671) (lf 5302214671)) (node (lf 16712130791) (lf 134148204101668) (lf 16712130791) (lf 16712130791)) (lf 131948912074776)) (node (node (lf 819750800901554310) (lf 1080963973643681832) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 104576584825608357357895706) (lf 1099000914557960212) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 2023615) (lf 1116998271643877440))) (node (node (node (lf 10134560903) (lf 9150395787665754980368) (lf 10134560903) (lf 10134560903)) (node (lf 4362526745) (lf 1117004869854494772) (lf 4362526745) (lf 4362526745)) (node (lf 7852564549) (lf 122608834936902) (lf 7852564549) (lf 7852564549)) (lf 3350935)) (node (node (lf 14161191059) (lf 1008905279020367896) (lf 14161191059) (lf 14161191059)) (node (lf 1459221259480481796) (lf 113263389507662) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 7584211053) (lf 1098959680723779604) (lf 7584211053) (lf 7584211053)) (lf 3252619)) (node (node (lf 221199) (lf 1135043453861691416) (lf 221199) (lf 221199)) (node (lf 184724396556304) (lf 1004411577682149384) (lf 184724396556304) (lf 184724396556304)) (node (lf 141303956283625) (lf 97863783186482) (lf 141303956283625) (lf 141303956283625)) (lf 13423370280)) (node (node (lf 10994736874783047434250) (lf 1135012667535654952) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 68725987057693) (lf 122610311200804) (lf 68725987057693) (lf 68725987057693)) (lf 17249050865) (lf 123158993854560))) (node (node (node (lf 79174032212100) (lf 112163608985616) (lf 79174032212100) (lf 79174032212100)) (node (lf 11511308769138041061416) (lf 918839889314185270) (lf 11511308769138041061416) (lf 11511308769138041061416)) (node (lf 16040911015) (lf 1099005867393450088) (lf 16040911015) (lf 16040911015)) (lf 3162443)) (node (node (lf 12147990677) (lf 112162668757016) (lf 12147990677) (lf 12147990677)) (node (lf 118211393151111) (lf 1008926176720978010) (lf 118211393151111) (lf 118211393151111)) (node (lf 7718199347) (lf 91264028819492) (lf 7718199347) (lf 7718199347)) (lf 89619861667856)) (node (node (lf 2214830097) (lf 7600923335263932383260) (lf 2214830097) (lf 2214830097)) (node (lf 16443482261) (lf 12818350092) (lf 16443482261) (lf 16443482261)) (node (lf 16980599003) (lf 1099005860212703300) (lf 16980599003) (lf 16980599003)) (lf 1080959579020197934)) (node (node (lf 1974417) (lf 981897974504865832) (lf 1974417) (lf 1974417)) (node (lf 9298167940976811278492) (lf 1004418176765280294) (lf 9298167940976811278492) (lf 9298167940976811278492)) (lf 3318163) (lf 1008926176385433690)))) (node (node (node (node (lf 1335431) (lf 702640709391581200) (lf 1335431) (lf 1335431)) (node (lf 7852171315) (lf 8264961095818015064110) (lf 7852171315) (lf 7852171315)) (node (lf 876647) (lf 105015306551346) (lf 876647) (lf 876647)) (lf 3522845)) (node (node (lf 3154239495) (lf 1008892084880637976) (lf 3154239495) (lf 3154239495)) (node (lf 16980123805) (lf 1008916280579457088) (lf 16980123805) (lf 16980123805)) (node (lf 1117024664621449416) (lf 909801897425715208) (lf 1117024664621449416) (lf 1117024664621449416)) (lf 3490139)) (node (node (lf 5972893705) (lf 136352864600088) (lf 5972893705) (lf 5972893705)) (node (lf 129207314800843) (lf 1117024662674407536) (lf 129207314800843) (lf 129207314800843)) (node (lf 16712114405) (lf 134148203773988) (lf 16712114405) (lf 16712114405)) (lf 107214597963800)) (node (node (lf 1466531) (lf 819754091852234792) (lf 1466531) (lf 1466531)) (node (lf 66526963769431) (lf 105013293121556) (lf 66526963769431) (lf 66526963769431)) (lf 909407) (lf 1008913531129298998))) (node (node (node (lf 4630683653) (lf 900815592649768976) (lf 4630683653) (lf 4630683653)) (node (lf 65424633159703) (lf 7600923348458071916596) (lf 65424633159703) (lf 65424633159703)) (node (lf 1925283) (lf 127558314950724) (lf 1925283) (lf 1925283)) (lf 3309867)) (node (node (lf 10805715081) (lf 136347495235608) (lf 10805715081) (lf 10805715081)) (node (lf 1441222253865320480) (lf 9298086860234290741312) (lf 1441222253865320480) (lf 1441222253865320480)) (node (lf 7449731119) (lf 115454224400396) (lf 7449731119) (lf 7449731119)) (lf 3244397)) (node (node (lf 10478164982626875818004) (lf 1008923970718318616) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 113813078204559) (lf 9150666047623862812768) (lf 113813078204559) (lf 113813078204559)) (node (lf 16577880247) (lf 9002812839971183280166) (lf 16577880247) (lf 16577880247)) (lf 878300893853155356)) (node (node (lf 2751782949) (lf 927843783054671912) (lf 2751782949) (lf 2751782949)) (node (lf 121510733373595) (lf 6375686180) (lf 121510733373595) (lf 121510733373595)) (lf 2105473) (lf 117661166649379))) (node (node (node (lf 13355835527) (lf 8264961079325340647440) (lf 13355835527) (lf 13355835527)) (node (lf 8120623129) (lf 9150512901047276126260) (lf 8120623129) (lf 8120623129)) (node (lf 16376463589) (lf 1098993770618060882) (lf 16376463589) (lf 16376463589)) (lf 3506497)) (node (node (lf 14161240211) (lf 864791188308672536) (lf 14161240211) (lf 14161240211)) (node (lf 56630687948871) (lf 131955087179888) (lf 56630687948871) (lf 56630687948871)) (node (lf 8657969257) (lf 1098959680723828756) (lf 8657969257) (lf 8657969257)) (lf 3219847)) (node (node (lf 1319055) (lf 927827290380107804) (lf 1319055) (lf 1319055)) (node (lf 12470404365078690807826) (lf 122604674187272) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 136905708437736) (lf 9003056040948131495986) (lf 136905708437736) (lf 136905708437736)) (lf 117660831105064)) (node (node (lf 61026049810471) (lf 119860189937704) (lf 61026049810471) (lf 61026049810471)) (node (lf 123709890977949) (lf 14966161444) (lf 123709890977949) (lf 123709890977949)) (lf 17249018049) (lf 136353133650040))) (node (node (node (lf 1138699) (lf 927853683088670736) (lf 1138699) (lf 1138699)) (node (lf 11585104751532957909018) (lf 9150449851752004452406) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 1908841) (lf 9002677715489687502856) (lf 1908841) (lf 1908841)) (lf 3178833)) (node (node (lf 1677910023) (lf 1116994970222805016) (lf 1677910023) (lf 1677910023)) (node (lf 8486466157489704943750) (lf 1117015866312949856) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16443662515) (lf 1044926379994693668) (lf 16443662515) (lf 16443662515)) (lf 837759150552727568)) (node (node (lf 4362346521) (lf 9150449837458353291292) (lf 4362346521) (lf 4362346521)) (node (lf 16376283284) (lf 115461539381260) (lf 16376283284) (lf 16376283284)) (node (lf 16846250171) (lf 1099005860212736104) (lf 16846250171) (lf 16846250171)) (lf 112163273736244)) (node (node (lf 32439150206995) (lf 1135020364117164072) (lf 32439150206995) (lf 32439150206995)) (node (lf 778327) (lf 105014501408806) (lf 778327) (lf 778327)) (lf 3211529) (lf 702640708586242064))))) (node (node (node (node (node (lf 286725) (lf 837748699420622864) (lf 286725) (lf 286725)) (node (lf 133602945179827) (lf 1135024762163740712) (lf 133602945179827) (lf 133602945179827)) (node (lf 1827023) (lf 6375899178) (lf 1827023) (lf 1827023)) (lf 3260685)) (node (node (lf 13624369291) (lf 8265105194513416765456) (lf 13624369291) (lf 13624369291)) (node (lf 12953542837) (lf 1117004869988712502) (lf 12953542837) (lf 12953542837)) (node (lf 13282196222757368004648) (lf 1044909887320260616) (lf 13282196222757368004648) (lf 13282196222757368004648)) (lf 3342673)) (node (node (lf 12282159251) (lf 981890277923356696) (lf 12282159251) (lf 12282159251)) (node (lf 127556839325832) (lf 1008919579919646798) (lf 127556839325832) (lf 127556839325832)) (node (lf 16309182643) (lf 97861098684452) (lf 16309182643) (lf 16309182643)) (lf 1008895936393117712)) (node (node (lf 10805813393) (lf 1008916278163537948) (lf 10805813393) (lf 10805813393)) (node (lf 48934106587159) (lf 127558314950668) (lf 48934106587159) (lf 48934106587159)) (lf 68727329366109) (lf 1008913530995081268))) (node (node (node (lf 1335443) (lf 810727101253877776) (lf 1335443) (lf 1335443)) (node (lf 7852171285) (lf 1080973873409556526) (lf 7852171285) (lf 7852171285)) (node (lf 1892581) (lf 122608834625604) (lf 1892581) (lf 1892581)) (lf 3178789)) (node (node (lf 13892722831) (lf 98959536488472) (lf 13892722831) (lf 13892722831)) (node (lf 1135012671697354908) (lf 963882483328925760) (lf 1135012671697354908) (lf 1135012671697354908)) (node (lf 16846250187) (lf 115454224138252) (lf 16846250187) (lf 16846250187)) (lf 3318163)) (node (node (lf 10537361555) (lf 123158993305624) (lf 10537361555) (lf 10537361555)) (node (lf 14765629642) (lf 8265123242996786741326) (lf 14765629642) (lf 14765629642)) (node (lf 9298276040563618513076) (lf 120952453791780) (lf 9298276040563618513076) (lf 9298276040563618513076)) (lf 13691543576)) (node (node (lf 1368103) (lf 1080962874132037672) (lf 1368103) (lf 1368103)) (node (lf 1549291054346977304) (lf 1004418175557320724) (lf 1549291054346977304) (lf 1549291054346977304)) (lf 2105567) (lf 112163273785402))) (node (node (node (lf 2617319431) (lf 900818891184701456) (lf 2617319431) (lf 2617319431)) (node (lf 1107989974220062870) (lf 1008916279774150708) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 7315726437) (lf 134148203995204) (lf 7315726437) (lf 7315726437)) (lf 3506479)) (node (node (lf 5570207763) (lf 1080959575597105176) (lf 5570207763) (lf 5570207763)) (node (lf 614467) (lf 8855419045659984740416) (lf 614467) (lf 614467)) (node (lf 16040943823) (lf 7248478220) (lf 16040943823) (lf 16040943823)) (lf 3482023)) (node (node (lf 14832345243) (lf 1117012562409111576) (lf 14832345243) (lf 14832345243)) (node (lf 1071978770998018190) (lf 666607518017028104) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 66528306077785) (lf 1044926379995103270) (lf 66528306077785) (lf 66528306077785)) (lf 1116999920441557020)) (node (node (lf 2751766537) (lf 112163071459368) (lf 2751766537) (lf 2751766537)) (node (lf 9224371956933029675162) (lf 6375899172) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 8658034801) (lf 131954818023491))) (node (node (node (lf 1122313) (lf 7600923328666862616592) (lf 1122313) (lf 1122313)) (node (lf 8120606761) (lf 8855446060660679245876) (lf 8120606761) (lf 8120606761)) (node (lf 7986798631) (lf 134153237332056) (lf 7986798631) (lf 7986798631)) (lf 3227973)) (node (node (lf 29139004465157) (lf 981884780365135896) (lf 29139004465157) (lf 29139004465157)) (node (lf 12027736550504384708614) (lf 1008919579651211342) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 1990771) (lf 9002902902068126203924) (lf 1990771) (lf 1990771)) (lf 3539325)) (node (node (lf 1826971) (lf 918833290499489820) (lf 1826971) (lf 1826971)) (node (lf 14430134419) (lf 122605478772748) (lf 14430134419) (lf 14430134419)) (node (lf 8389615675) (lf 115454627168324) (lf 8389615675) (lf 8389615675)) (lf 131948912074792)) (node (node (lf 1071961176664227982) (lf 113263388508200) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 16980386013) (lf 860285396503117862) (lf 16980386013) (lf 16980386013)) (lf 3162371) (lf 1135020366734786638)))) (node (node (node (node (lf 1106053) (lf 927820693310210064) (lf 1106053) (lf 1106053)) (node (lf 8929061901273753084066) (lf 1080987063388209192) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 123709958095008) (lf 14965997610) (lf 123709958095008) (lf 123709958095008)) (lf 3227925)) (node (node (lf 9887580933094851559428) (lf 9150666003643397701648) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 1532061) (lf 8265006138411358617658) (lf 1532061) (lf 1532061)) (node (lf 136905372803301) (lf 747672310840082440) (lf 136905372803301) (lf 136905372803301)) (lf 3424599)) (node (node (lf 14429905047) (lf 1135012667535654936) (lf 14429905047) (lf 14429905047)) (node (lf 12175328519691862294538) (lf 1117010369023246422) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 13724918087124272316468) (lf 97863783039012) (lf 13724918087124272316468) (lf 13724918087124272316468)) (lf 107212852920344)) (node (node (lf 15101075617) (lf 1008918477186793500) (lf 15101075617) (lf 15101075617)) (node (lf 135804116164807) (lf 81370236092436) (lf 135804116164807) (lf 135804116164807)) (lf 139105067245789) (lf 837769597188259894))) (node (node (node (lf 1409359877) (lf 927820693310341136) (lf 1409359877) (lf 1409359877)) (node (lf 134702322573461) (lf 7084369478396991160372) (lf 134702322573461) (lf 134702322573461)) (node (lf 1876131) (lf 122609640030276) (lf 1876131) (lf 1876131)) (lf 3309861)) (node (node (lf 13892706439) (lf 13422100504) (lf 13892706439) (lf 13892706439)) (node (lf 516151) (lf 1117004870659801152) (lf 516151) (lf 516151)) (node (lf 13429788193594314408036) (lf 134148203511820) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3514795)) (node (node (lf 14698111115) (lf 963883575726948376) (lf 14698111115) (lf 14698111115)) (node (lf 1802445) (lf 8265123247394833252438) (lf 1802445) (lf 1802445)) (node (lf 7986798647) (lf 1098999263142838308) (lf 7986798647) (lf 7986798647)) (lf 117660831105048)) (node (node (lf 88859811120682653817520134) (lf 112162400288808) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 51133398278219) (lf 81371108990996) (lf 51133398278219) (lf 51133398278219)) (lf 2056415) (lf 927847087293972544))) (node (node (node (lf 4765048839) (lf 8043591143241168617488) (lf 4765048839) (lf 4765048839)) (node (lf 3691421721) (lf 981896881033134132) (lf 3691421721) (lf 3691421721)) (node (lf 7852630117) (lf 990900776048754758) (lf 7852630117) (lf 7852630117)) (lf 3359035)) (node (node (lf 10134659219) (lf 112162266054680) (lf 10134659219) (lf 10134659219)) (node (lf 1728707) (lf 9298167925027583557696) (lf 1728707) (lf 1728707)) (node (lf 16040714415) (lf 81369766330388) (lf 16040714415) (lf 16040714415)) (lf 3277173)) (node (node (lf 990879889489084564) (lf 1135030259721961496) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 7583948817) (lf 1004393985495842824) (lf 7583948817) (lf 7583948817)) (node (lf 8121032793) (lf 5906137130) (lf 8121032793) (lf 8121032793)) (lf 105557411561507)) (node (node (lf 10920940888539839889416) (lf 1008911876090232872) (lf 10920940888539839889416) (lf 10920940888539839889416)) (node (lf 68725987057755) (lf 122609640030244) (lf 68725987057755) (lf 68725987057755)) (lf 8657969217) (lf 117661435715670))) (node (node (node (lf 9740061028098481635332) (lf 8855301925681393827856) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 8120705049) (lf 9298239976024551850036) (lf 8120705049) (lf 8120705049)) (node (lf 15638257863) (lf 1044957723861254236) (lf 15638257863) (lf 15638257863)) (lf 3162439)) (node (node (lf 10537312403) (lf 1135007169977434136) (lf 10537312403) (lf 10537312403)) (node (lf 127008023060679) (lf 981902379933450326) (lf 127008023060679) (lf 127008023060679)) (node (lf 7852679219) (lf 1098959680724369428) (lf 7852679219) (lf 7852679219)) (lf 3506559)) (node (node (lf 1564815) (lf 7084369465202851627036) (lf 1564815) (lf 1564815)) (node (lf 16443482323) (lf 105014500835340) (lf 16443482323) (lf 16443482323)) (node (lf 8255135803) (lf 7248478276) (lf 8255135803) (lf 8255135803)) (lf 864786796906020910)) (node (node (lf 12953444497) (lf 136353133035560) (lf 12953444497) (lf 12953444497)) (node (lf 139103322218653) (lf 122606687125542) (lf 139103322218653) (lf 139103322218653)) (lf 3252619) (lf 1117010368419266646)))) (node (node (node (node (lf 1597573) (lf 1080943082922508304) (lf 1597573) (lf 1597573)) (node (lf 1482805) (lf 1135039055815114792) (lf 1482805) (lf 1482805)) (node (lf 843877) (lf 105015306387506) (lf 843877) (lf 843877)) (lf 3375389)) (node (node (lf 3154255887) (lf 112160655245336) (lf 3154255887) (lf 3154255887)) (node (lf 16980123829) (lf 112163609378880) (lf 16980123829) (lf 16980123829)) (node (lf 1117024664621465828) (lf 990866690986770440) (lf 1117024664621465828) (lf 1117024664621465828)) (lf 3293529)) (node (node (lf 2214797333) (lf 119860189937688) (lf 2214797333) (lf 2214797333)) (node (lf 129207314784459) (lf 1080987069562355808) (lf 129207314784459) (lf 129207314784459)) (node (lf 16980549875) (lf 5906137124) (lf 16980549875) (lf 16980549875)) (lf 98966985670680)) (node (node (lf 352291) (lf 864786790262095912) (lf 352291) (lf 352291)) (node (lf 1108007568553951382) (lf 81370236141588) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 17249050845) (lf 927841589735833654))) (node (node (node (lf 2483134469) (lf 1116971880478474256) (lf 2483134469) (lf 2483134469)) (node (lf 3691405351) (lf 9150422829054728552500) (lf 3691405351) (lf 3691405351)) (node (lf 1892515) (lf 120952655151172) (lf 1892515) (lf 1892515)) (lf 3326247)) (node (node (lf 1140957193) (lf 119852807553048) (lf 1140957193) (lf 1140957193)) (node (lf 1564855) (lf 8265069192104676802624) (lf 1564855) (lf 1564855)) (node (lf 7584210991) (lf 97861098684428) (lf 7584210991) (lf 7584210991)) (lf 3211625)) (node (node (lf 18143888187405) (lf 1117005965339246616) (lf 18143888187405) (lf 18143888187405)) (node (lf 7449731143) (lf 8855446079352376918102) (lf 7449731143) (lf 7449731143)) (node (lf 16712130775) (lf 91264028852262) (lf 16712130775) (lf 16712130775)) (lf 136350381572120)) (node (node (lf 1035927981531652258) (lf 1116992771199516712) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 121510733439179) (lf 105014500835364) (lf 121510733439179) (lf 121510733439179)) (lf 1958111) (lf 13691846819))) (node (node (node (lf 11208302727) (lf 9297969740255699828752) (lf 11208302727) (lf 11208302727)) (node (lf 8120705079) (lf 1135019268364009524) (lf 8120705079) (lf 8120705079)) (node (lf 7852564517) (lf 1098987168514957382) (lf 7852564517) (lf 7852564517)) (lf 3375425)) (node (node (lf 12013723795) (lf 1080962874132037656) (lf 12013723795) (lf 12013723795)) (node (lf 1459221259480481796) (lf 117661436018774) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 7584211049) (lf 8560036929110215540756) (lf 7584211049) (lf 7584211049)) (lf 3424633)) (node (node (lf 86441664369572614215221262) (lf 864776894657396764) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 1728595) (lf 945830694914506760) (lf 1728595) (lf 1728595)) (node (lf 1153058410315284712) (lf 1098976173398458418) (lf 1153058410315284712) (lf 1153058410315284712)) (lf 13691543592)) (node (node (lf 10994736881380117200906) (lf 13691846696) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 1567320846489067610) (lf 127558314950692) (lf 1567320846489067610) (lf 1567320846489067610)) (lf 17249050849) (lf 123158994116704))) (node (node (node (lf 109960357789828) (lf 927851484065415184) (lf 109960357789828) (lf 109960357789828)) (node (lf 1531963) (lf 7600923349557583544374) (lf 1531963) (lf 1531963)) (node (lf 16577781959) (lf 134155384815724) (lf 16577781959) (lf 16577781959)) (lf 3244363)) (node (node (lf 12147925125) (lf 927843783054671896) (lf 12147925125) (lf 12147925125)) (node (lf 127007486173319) (lf 1080983770759037018) (lf 127007486173319) (lf 127007486173319)) (node (lf 16577896691) (lf 891803990382395428) (lf 16577896691) (lf 16577896691)) (lf 783715955024183312)) (node (node (lf 4362346525) (lf 8043645193033766928412) (lf 4362346525) (lf 4362346525)) (node (lf 16376365266) (lf 6375899148) (lf 16376365266) (lf 16376365266)) (node (lf 16846315739) (lf 134148204101700) (lf 16846315739) (lf 16846315739)) (lf 1116988376039227438)) (node (node (lf 131954281660560) (lf 1008919572671741992) (lf 131954281660560) (lf 131954281660560)) (node (lf 1826911) (lf 122606687289382) (lf 1826911) (lf 1826911)) (lf 3326211) (lf 1080987066810892384)))) (node (node (node (node (lf 1597575) (lf 6641530507245635469328) (lf 1597575) (lf 1597575)) (node (lf 64324987412517) (lf 8855256906177794457646) (lf 64324987412517) (lf 64324987412517)) (node (lf 942183) (lf 1044957721042681906) (lf 942183) (lf 942183)) (lf 3359007)) (node (node (lf 5301723143) (lf 1080949679992307736) (lf 5301723143) (lf 5301723143)) (node (lf 1482909) (lf 1080973874617516096) (lf 1482909) (lf 1482909)) (node (lf 7315742795) (lf 1044909887320686600) (lf 7315742795) (lf 7315742795)) (lf 3539291)) (node (node (lf 1269787) (lf 138551887888408) (lf 1269787) (lf 1269787)) (node (lf 120410416439435) (lf 1135043459230433400) (lf 120410416439435) (lf 120410416439435)) (node (lf 136905641205941) (lf 108857557303332) (lf 136905641205941) (lf 136905641205941)) (lf 105557411520536)) (node (node (lf 10773132748219717271556) (lf 864790088797028392) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 53332287348761) (lf 81370236354580) (lf 53332287348761) (lf 53332287348761)) (lf 115457138689183988937637950) (lf 1080963977066709046))) (node (node (node (lf 4630814725) (lf 9150368766067990708240) (lf 4630814725) (lf 4630814725)) (node (lf 100617327796375) (lf 8265006135112823734324) (lf 100617327796375) (lf 100617327796375)) (node (lf 1990851) (lf 12818677828) (lf 1990851) (lf 1990851)) (lf 3359023)) (node (node (lf 87970662170760) (lf 138546786926616) (lf 87970662170760) (lf 87970662170760)) (node (lf 1581217) (lf 8043744292016778559552) (lf 1581217) (lf 1581217)) (node (lf 16175194347) (lf 5906137100) (lf 16175194347) (lf 16175194347)) (lf 3309933)) (node (node (lf 10478164982626875817996) (lf 1080981565829988376) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 131405532717199) (lf 9298276037806919712880) (lf 131405532717199) (lf 131405532717199)) (node (lf 16577781975) (lf 91265371242534) (lf 16577781975) (lf 16577781975)) (lf 819744752848519196)) (node (node (lf 22542605918217) (lf 1008908577555300392) (lf 22542605918217) (lf 22542605918217)) (node (lf 138003407855819) (lf 14965620772) (lf 138003407855819) (lf 138003407855819)) (lf 8658067577) (lf 119860190535770))) (node (node (node (lf 11208417415) (lf 8855256889685120040976) (lf 11208417415) (lf 11208417415)) (node (lf 4362510377) (lf 8855401024664405458996) (lf 4362510377) (lf 4362510377)) (node (lf 1892455) (lf 127558314950744) (lf 1892455) (lf 1892455)) (lf 3522881)) (node (node (lf 14161436819) (lf 109963377033240) (lf 14161436819) (lf 14161436819)) (node (lf 56630687883271) (lf 136353133691000) (lf 56630687883271) (lf 56630687883271)) (node (lf 13577380161132323242088) (lf 801722103438393364) (lf 13577380161132323242088) (lf 13577380161132323242088)) (lf 3375485)) (node (node (lf 1564833) (lf 963856087935942684) (lf 1564833) (lf 1564833)) (node (lf 12470512451469747699730) (lf 1098953083654496264) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 140754200477928) (lf 1098976173398786098) (lf 140754200477928) (lf 140754200477928)) (lf 119857706909736)) (node (node (lf 11142328850567594852366) (lf 123158724870184) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 14832853197) (lf 134148203995172) (lf 14832853197) (lf 14832853197)) (lf 17248952545) (lf 138552156905596))) (node (node (node (lf 2885787659) (lf 1008918476381487120) (lf 2885787659) (lf 2885787659)) (node (lf 11585104751532957843482) (lf 9298023804341949300790) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 66528037642281) (lf 747672307484622856) (lf 66528037642281) (lf 66528037642281)) (lf 3211601)) (node (node (lf 3691192343) (lf 109964048203800) (lf 3691192343) (lf 3691192343)) (node (lf 128106595147913) (lf 1135030264822464608) (lf 128106595147913) (lf 128106595147913)) (node (lf 16577880275) (lf 91266713174052) (lf 16577880275) (lf 16577880275)) (lf 864780748316999696)) (node (node (lf 6509830169) (lf 9298023790048298139676) (lf 6509830169) (lf 6509830169)) (node (lf 16376365204) (lf 122609640030220) (lf 16376365204) (lf 16376365204)) (lf 16846119099) (lf 927840490224205876)) (node (node (lf 63225878454323) (lf 981902372551442472) (lf 63225878454323) (lf 63225878454323)) (node (lf 778319) (lf 122606687453222) (lf 778319) (lf 778319)) (lf 3260681) (lf 79167521751056))))) (node (node (node (node (node (lf 155655) (lf 864770297587499024) (lf 155655) (lf 155655)) (node (lf 133602810945683) (lf 1008926169741606952) (lf 133602810945683) (lf 133602810945683)) (node (lf 1843297) (lf 14965833770) (lf 1843297) (lf 1843297)) (lf 3293453)) (node (node (lf 111061010333835) (lf 9150548910053085855760) (lf 111061010333835) (lf 111061010333835)) (node (lf 1581243) (lf 9150666024534118629430) (lf 1581243) (lf 1581243)) (node (lf 136905372803303) (lf 74774038741000) (lf 136905372803303) (lf 136905372803303)) (lf 3162451)) (node (node (lf 14429642899) (lf 1008911876090232856) (lf 14429642899) (lf 14429642899)) (node (lf 15570903176) (lf 1080977173957705806) (lf 15570903176) (lf 15570903176)) (node (lf 9224480056519836713138) (lf 945853783786012708) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 1080953530431176720)) (node (node (lf 12953329821) (lf 1080973872201596956) (lf 12953329821) (lf 12953329821)) (node (lf 103367511432038939215151126) (lf 7248535564) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 14020102025499227619436) (lf 1080962874132037667))) (node (node (node (lf 1597587) (lf 864770297587630096) (lf 1597587) (lf 1597587)) (node (lf 64324987297813) (lf 9150593962542034059310) (lf 64324987297813) (lf 64324987297813)) (node (lf 1925349) (lf 111057050353732) (lf 1925349) (lf 1925349)) (lf 3195173)) (node (node (lf 11745222795) (lf 100059182333976) (lf 11745222795) (lf 11745222795)) (node (lf 1564735) (lf 981896881838440512) (lf 1564735) (lf 1564735)) (node (lf 137454927306954) (lf 5905874956) (lf 137454927306954) (lf 137454927306954)) (lf 3375457)) (node (node (lf 10537361547) (lf 131955086458904) (lf 10537361547) (lf 10537361547)) (node (lf 14765629642) (lf 9150566958536455831630) (lf 14765629642) (lf 14765629642)) (node (lf 2023543) (lf 127550328864804) (lf 2023543) (lf 2023543)) (lf 13691805720)) (node (node (lf 30239724216359) (lf 1116991671687872552) (lf 30239724216359) (lf 30239724216359)) (node (lf 1549304248486510616) (lf 105013293285396) (lf 1549304248486510616) (lf 1549304248486510616)) (lf 2105535) (lf 927843788759089210))) (node (node (node (lf 4764803079) (lf 918833289694183440) (lf 4764803079) (lf 4764803079)) (node (lf 9076653868811560468630) (lf 1080973873812209716) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 7852597349) (lf 134155384815684) (lf 7852597349) (lf 7852597349)) (lf 3522863)) (node (node (lf 3422740499) (lf 819754091852234776) (lf 3422740499) (lf 3422740499)) (node (lf 680003) (lf 9298140903429819285568) (lf 680003) (lf 680003)) (node (lf 16040943791) (lf 747678904554389524) (lf 16040943791) (lf 16040943791)) (lf 3539313)) (node (node (lf 10805813397) (lf 1135026961187029016) (lf 10805813397) (lf 10805813397)) (node (lf 8781650092016033906830) (lf 105012487553032) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 8121131113) (lf 1044926380263669798) (lf 8121131113) (lf 8121131113)) (lf 98966985670696)) (node (node (lf 7046766629) (lf 927847081589604392) (lf 7046766629) (lf 7046766629)) (node (lf 9224371956933029609626) (lf 14965833764) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 8658034785) (lf 136352865214584))) (node (node (node (lf 22541129293831) (lf 7896071233846752313360) (lf 22541129293831) (lf 22541129293831)) (node (lf 8120606745) (lf 9150593965840568942644) (lf 8120606745) (lf 8120606745)) (node (lf 6912794663) (lf 134148203995224) (lf 6912794663) (lf 6912794663)) (lf 3260741)) (node (node (lf 83417800140907063963435012) (lf 1008906378532012056) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 118211393167559) (lf 1080977173689270350) (lf 118211393167559) (lf 118211393167559)) (node (lf 7986913395) (lf 909808494495481876) (lf 7986913395) (lf 7986913395)) (lf 3359103)) (node (node (lf 1237135) (lf 8264952078723155656732) (lf 1237135) (lf 1237135)) (node (lf 16309248211) (lf 12818087948) (lf 16309248211) (lf 16309248211)) (node (lf 8255332443) (lf 1044950569250865220) (lf 8255332443) (lf 8255332443)) (lf 136350381572136)) (node (node (lf 1581231) (lf 119860458373160) (lf 1581231) (lf 1581231)) (node (lf 15101304989) (lf 1004400584578973734) (lf 15101304989) (lf 15101304989)) (lf 3187075) (lf 981902379597906006)))) (node (node (node (node (lf 1138821) (lf 963849490866044944) (lf 1138821) (lf 1138821)) (node (lf 8929043885775664726162) (lf 1117015860944044072) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1153045214564941984) (lf 122610311200810) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 3277077)) (node (node (lf 1206973497100812292) (lf 85764591550488) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 2072763) (lf 8855301948771138011194) (lf 2072763) (lf 2072763)) (node (lf 132506789388489) (lf 8560036922513145774088) (lf 132506789388489) (lf 132506789388489)) (lf 3490135)) (node (node (lf 963870385950048390) (lf 13691846680) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 120410416455883) (lf 1008926176989413466) (lf 120410416455883) (lf 120410416455883)) (node (lf 139104933028083) (lf 1098976173398310948) (lf 139104933028083) (lf 139104933028083)) (lf 10939072536)) (node (node (lf 1008911880453062800) (lf 1080976071224852508) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 118211661586583) (lf 122605478903828) (lf 118211661586583) (lf 118211661586583)) (lf 16980599029) (lf 864791194952532022))) (node (node (node (lf 2483101701) (lf 981863889644093456) (lf 2483101701) (lf 2483101701)) (node (lf 16443154581) (lf 918834391621746740) (lf 16443154581) (lf 16443154581)) (node (lf 1925351) (lf 12818513988) (lf 1925351) (lf 1925351)) (lf 3326245)) (node (node (lf 13892968591) (lf 13690535960) (lf 13892968591) (lf 13892968591)) (node (lf 516143) (lf 1135019269169315904) (lf 516143) (lf 516143)) (node (lf 1639371844329750628) (lf 91264028819468) (lf 1639371844329750628) (lf 1639371844329750628)) (lf 3162467)) (node (node (lf 14698373275) (lf 981897974504865816) (lf 14698373275) (lf 14698373275)) (node (lf 1695823) (lf 8855419057754612645974) (lf 1695823) (lf 1695823)) (node (lf 7986667575) (lf 127550597431332) (lf 7986667575) (lf 7986667575)) (lf 123158389325848)) (node (node (lf 100617059360903) (lf 927841584031383592) (lf 100617059360903) (lf 100617059360903)) (node (lf 67626072694859) (lf 122605479493652) (lf 67626072694859) (lf 67626072694859)) (lf 2023663) (lf 927848738507571264))) (node (node (node (lf 79187223900077411688054791) (lf 8264952072126085890064) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (node (lf 8120623157) (lf 1008918478797406260) (lf 8120623157) (lf 8120623157)) (node (lf 7315693637) (lf 1044957722384859206) (lf 7315693637) (lf 7315693637)) (lf 3391803)) (node (node (lf 10403094675) (lf 927840484519739416) (lf 10403094675) (lf 10403094675)) (node (lf 178127595151426) (lf 9150666030031676768320) (lf 178127595151426) (lf 178127595151426)) (node (lf 8855513644349823500462) (lf 1044916484390027284) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3309941)) (node (node (lf 270363) (lf 1117024657037197336) (lf 270363) (lf 270363)) (node (lf 7584096273) (lf 74773166587912) (lf 7584096273) (lf 7584096273)) (node (lf 113643749955258445950943320) (lf 134148203773994) (lf 113643749955258445950943320) (lf 113643749955258445950943320)) (lf 105564055535656)) (node (node (lf 32438747488267) (lf 1080969471201902632) (lf 32438747488267) (lf 32438747488267)) (node (lf 53332555816989) (lf 12818513956) (lf 53332555816989) (lf 53332555816989)) (lf 8657838145) (lf 117661435977814))) (node (node (node (lf 110510650499207) (lf 9150449830861283524624) (lf 110510650499207) (lf 110510650499207)) (node (lf 8120508441) (lf 9298276004821570879540) (lf 8120508441) (lf 8120508441)) (node (lf 15638257831) (lf 122610311331932) (lf 15638257831) (lf 15638257831)) (lf 3227975)) (node (node (lf 12147925139) (lf 864793387331960856) (lf 12147925139) (lf 12147925139)) (node (lf 118210990497927) (lf 1008923977697722454) (lf 118210990497927) (lf 118210990497927)) (node (lf 7986896979) (lf 91262283989028) (lf 7986896979) (lf 7986896979)) (lf 3539327)) (node (node (lf 8191210140627507527822) (lf 900825489059872796) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 14832787605) (lf 122606686879756) (lf 14832787605) (lf 14832787605)) (node (lf 16980599027) (lf 134148203937860) (lf 16980599027) (lf 16980599027)) (lf 112163273687086)) (node (node (lf 1581201) (lf 138552156323880) (lf 1581201) (lf 1581201)) (node (lf 16980353229) (lf 1004411579695415334) (lf 16980353229) (lf 16980353229)) (lf 3285391) (lf 1135024766928781398)))) (node (node (node (node (lf 1138823) (lf 1116971880478343184) (lf 1138823) (lf 1138823)) (node (lf 3557187621) (lf 1135043453861691432) (lf 3557187621) (lf 3557187621)) (node (lf 876645) (lf 122607492431922) (lf 876645) (lf 876645)) (lf 3391773)) (node (node (lf 5301739535) (lf 927827290380009496) (lf 5301739535) (lf 5301739535)) (node (lf 1581213) (lf 927851487286640704) (lf 1581213) (lf 1581213)) (node (lf 1080992019110461640) (lf 74774039003144) (lf 1080992019110461640) (lf 1080992019110461640)) (lf 3359067)) (node (node (lf 48929945329673) (lf 123158724870168) (lf 48929945329673) (lf 48929945329673)) (node (lf 120410282221707) (lf 1117015866581385312) (lf 120410282221707) (lf 120410282221707)) (node (lf 16980582645) (lf 127550328700964) (lf 16980582645) (lf 16980582645)) (lf 107214463729688)) (node (node (lf 417827) (lf 1008901980485435432) (lf 417827) (lf 417827)) (node (lf 1108007568553853078) (lf 801722103908155412) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 16980549853) (lf 963870386754863158))) (node (node (node (lf 4630618117) (lf 1134986279256391696) (lf 4630618117) (lf 4630618117)) (node (lf 65424633258023) (lf 900825490670485556) (lf 65424633258023) (lf 65424633258023)) (node (lf 1990891) (lf 122610311200836) (lf 1990891) (lf 1990891)) (lf 3424553)) (node (node (lf 2214731789) (lf 123151745089560) (lf 2214731789) (lf 2214731789)) (node (lf 1564847) (lf 8855365002464456196160) (lf 1564847) (lf 1564847)) (node (lf 7449960495) (lf 1098976173398310924) (lf 7449960495) (lf 7449960495)) (lf 3309929)) (node (node (lf 51129237020685) (lf 1135020364117164056) (lf 51129237020685) (lf 51129237020685)) (node (lf 61028197556239) (lf 9150666042126304673878) (lf 61028197556239) (lf 61028197556239)) (node (lf 16712130743) (lf 1044926379994726438) (lf 16712130743) (lf 16712130743)) (lf 136352529055768)) (node (node (lf 1035923583015338118) (lf 864793387331960872) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 138003542139091) (lf 91265840758820) (lf 138003542139091) (lf 138003542139091)) (lf 1958079) (lf 13691846851))) (node (node (node (lf 13355786375) (lf 6863008529720864587792) (lf 13355786375) (lf 13355786375)) (node (lf 3691323417) (lf 8265069185507607035956) (lf 3691323417) (lf 3691323417)) (node (lf 6778560549) (lf 1044957723190165586) (lf 6778560549) (lf 6778560549)) (lf 3408193)) (node (node (lf 14161207443) (lf 1116991671687872536) (lf 14161207443) (lf 14161207443)) (node (lf 1459221259480481796) (lf 119860459274330) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 7584194665) (lf 9002758786880050085908) (lf 7584194665) (lf 7584194665)) (lf 3449251)) (node (node (lf 1319067) (lf 109961632088092) (lf 1319067) (lf 1319067)) (node (lf 63228026216531) (lf 990866691188293640) (lf 63228026216531) (lf 63228026216531)) (node (lf 1153058410315284712) (lf 9002902918560800620594) (lf 1153058410315284712) (lf 1153058410315284712)) (lf 113260637044776)) (node (node (lf 1433647) (lf 113263120072744) (lf 1433647) (lf 1433647)) (node (lf 15101305051) (lf 7248273444) (lf 15101305051) (lf 15101305051)) (lf 17249018097) (lf 131955086876784))) (node (node (node (lf 109960827576454) (lf 1008916277358231568) (lf 109960827576454) (lf 109960827576454)) (node (lf 32439015923739) (lf 8265006136212335362102) (lf 32439015923739) (lf 32439015923739)) (node (lf 16577781927) (lf 747672307484426248) (lf 16577781927) (lf 16577781927)) (lf 3293515)) (node (node (lf 810733704834072708) (lf 1008908577555300376) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 8486430125394151096454) (lf 1117012567778066522) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16846332147) (lf 945847186716147748) (lf 16846332147) (lf 16846332147)) (lf 810737552788455440)) (node (node (lf 6509830173) (lf 8265006121918684200988) (lf 6509830173) (lf 6509830173)) (node (lf 14765670548) (lf 14965833740) (lf 14765670548) (lf 14765670548)) (node (lf 16846315707) (lf 1098989367538155594) (lf 16846315707) (lf 16846315707)) (lf 819754099167117364)) (node (node (lf 1466419) (lf 1080977167783411752) (lf 1466419) (lf 1466419)) (node (lf 794719) (lf 1004423674323501094) (lf 794719) (lf 794719)) (lf 3350935) (lf 1117015865977405536)))) (node (node (node (node (lf 1204363) (lf 7084252365015470014480) (lf 1204363) (lf 1204363)) (node (lf 64324987412501) (lf 8265006131814288850990) (lf 64324987412501) (lf 64324987412501)) (node (lf 843843) (lf 122607492759602) (lf 843843) (lf 843843)) (lf 3408159)) (node (node (lf 5301985295) (lf 1116978477548142616) (lf 5301985295) (lf 5301985295)) (node (lf 2072757) (lf 1117002671636545600) (lf 2072757) (lf 2072757)) (node (lf 7315742763) (lf 1098959680723648524) (lf 7315742763) (lf 7315742763)) (lf 3244381)) (node (node (lf 3959660571) (lf 113263388508184) (lf 3959660571) (lf 3959660571)) (node (lf 129206509461643) (lf 8043744299713359953998) (lf 129206509461643) (lf 129206509461643)) (node (lf 16712114357) (lf 1098987168514752548) (lf 16712114357) (lf 16712114357)) (lf 105564055535640)) (node (node (lf 10773348921001831055364) (lf 109963242799144) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 66526426882073) (lf 122605479165972) (lf 66526426882073) (lf 66526426882073)) (lf 2105595) (lf 1116992774085738550))) (node (node (node (lf 10000343173) (lf 6715425569931664982032) (lf 10000343173) (lf 10000343173)) (node (lf 855784546461073558) (lf 8855301945472603127860) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 1990819) (lf 7248535620) (lf 1990819) (lf 1990819)) (lf 3408175)) (node (node (lf 1204243) (lf 864786790262095896) (lf 1204243) (lf 1204243)) (node (lf 2105537) (lf 8265105220901695832128) (lf 2105537) (lf 2105537)) (node (lf 16175194343) (lf 127550328700940) (lf 16175194343) (lf 16175194343)) (lf 3342701)) (node (node (lf 10478164980977407000588) (lf 1117010363385823256) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 1071978770998051014) (lf 122606687084582) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 16577781943) (lf 1044926379994939430) (lf 16577781943) (lf 16577781943)) (lf 112163273539612)) (node (node (lf 57727112241189) (lf 1080966172666970152) (lf 57727112241189) (lf 57727112241189)) (node (lf 120410684874907) (lf 97862910623780) (lf 120410684874907) (lf 120410684874907)) (lf 8658067569) (lf 123158725419104))) (node (node (node (lf 13355901063) (lf 9297978747454954586128) (lf 13355901063) (lf 13355901063)) (node (lf 4362510361) (lf 8265123228703135580212) (lf 4362510361) (lf 4362510361)) (node (lf 7047274567) (lf 12818677848) (lf 7047274567) (lf 7047274567)) (lf 3547567)) (node (node (lf 1220629) (lf 112162400288792) (lf 1220629) (lf 1220629)) (node (lf 12027736550504854511682) (lf 138552156946556) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 16175194345) (lf 81369766592532) (lf 16175194345) (lf 16175194345)) (lf 3391869)) (node (node (lf 1826977) (lf 1008892084880736284) (lf 1826977) (lf 1826977)) (node (lf 12470512453668770955282) (lf 1099000913752653832) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 140754200461544) (lf 108857557303364) (lf 140754200461544) (lf 140754200461544)) (lf 123156241842216)) (node (node (lf 11142328850567594819598) (lf 131954818023464) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 16980353243) (lf 134155384815652) (lf 16980353243) (lf 16980353243)) (lf 17248952513) (lf 1008919577168183374))) (node (node (node (lf 5033271307) (lf 1080976070419546128) (lf 5033271307) (lf 5033271307)) (node (lf 12550824091) (lf 112163609296950) (lf 12550824091) (lf 12550824091)) (node (lf 13282196226605860044900) (lf 801715503818375176) (lf 13282196226605860044900) (lf 13282196226605860044900)) (lf 3244369)) (node (node (lf 5838675991) (lf 112163071459352) (lf 5838675991) (lf 5838675991)) (node (lf 15570903238) (lf 1117024662405972080) (lf 15570903238) (lf 15570903238)) (node (lf 16577880243) (lf 1098969576328445988) (lf 16577880243) (lf 16577880243)) (lf 112161125957648)) (node (node (lf 4362346513) (lf 112163609083932) (lf 4362346513) (lf 4362346513)) (node (lf 1761367) (lf 12818513932) (lf 1761367) (lf 1761367)) (lf 9298289549712696230074) (lf 963877534721294388)) (node (node (lf 92487031301390908245950482) (lf 1008923970718318632) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 1843423) (lf 1098983323579875366) (lf 1843423) (lf 1843423)) (lf 3293449) (lf 783705503086870544))))) (node (node (node (node (node (lf 548883) (lf 109960826650640) (lf 548883) (lf 548883)) (node (lf 133603213631667) (lf 1080983764853276712) (lf 133603213631667) (lf 133603213631667)) (node (lf 106390194929471084095537184) (lf 122608834625578) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (lf 3326221)) (node (node (lf 15944059559947) (lf 8855446040869469945872) (lf 15944059559947) (lf 15944059559947)) (node (lf 16980123835) (lf 900825491073138746) (lf 16980123835) (lf 16980123835)) (node (lf 132506789404873) (lf 1098953083654012936) (lf 132506789404873) (lf 132506789404873)) (lf 3277139)) (node (node (lf 12282159239) (lf 1080969471201902616) (lf 12282159239) (lf 12282159239)) (node (lf 1663051) (lf 981902380201885782) (lf 1663051) (lf 1663051)) (node (lf 2007157) (lf 97862440861732) (lf 2007157) (lf 2007157)) (lf 1116982327450206224)) (node (node (lf 15100813469) (lf 927853683893977116) (lf 15100813469) (lf 15100813469)) (node (lf 103367511432038939215052822) (lf 134148203995148) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 14020102025499227619420) (lf 1080962874132160564))) (node (node (node (lf 7158066364012550996100) (lf 109960826781712) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 12148170901) (lf 9150666020136072118318) (lf 12148170901) (lf 12148170901)) (node (lf 1990885) (lf 115461539381316) (lf 1990885) (lf 1990885)) (lf 3227941)) (node (node (lf 13892706443) (lf 102258474024984) (lf 13892706443) (lf 13892706443)) (node (lf 532543) (lf 1008918479602712640) (lf 532543) (lf 532543)) (node (lf 68727060930667) (lf 127550328438796) (lf 68727060930667) (lf 68727060930667)) (lf 3408225)) (node (node (lf 14698127515) (lf 136353133035544) (lf 14698127515) (lf 14698127515)) (node (lf 1679562) (lf 9150593980134220103758) (lf 1679562) (lf 1679562)) (node (lf 8121147479) (lf 7248478244) (lf 8121147479) (lf 8121147479)) (lf 113262784528408)) (node (node (lf 56628003266567) (lf 864791188308672552) (lf 56628003266567) (lf 56628003266567)) (node (lf 1549304248956297240) (lf 122605479329812) (lf 1549304248956297240) (lf 1549304248956297240)) (lf 2056439) (lf 112163072270400))) (node (node (node (lf 2617434119) (lf 7600869285471334072336) (lf 2617434119) (lf 2617434119)) (node (lf 4362526773) (lf 927853685504589876) (lf 4362526773) (lf 4362526773)) (node (lf 7047258181) (lf 945864779774967878) (lf 7047258181) (lf 7047258181)) (lf 3162419)) (node (node (lf 5570224147) (lf 864790088797028376) (lf 5570224147) (lf 5570224147)) (node (lf 1630403) (lf 8855446067257749012544) (lf 1630403) (lf 1630403)) (node (lf 16040911055) (lf 801722100888141844) (lf 16040911055) (lf 16040911055)) (lf 3178869)) (node (node (lf 14832378013) (lf 1080987063388209176) (lf 14832378013) (lf 14832378013)) (node (lf 7584096335) (lf 74773166325768) (lf 7584096335) (lf 7584096335)) (node (lf 8121131097) (lf 1098976173398310954) (lf 8121131097) (lf 8121131097)) (lf 100066497314856)) (node (node (lf 57727112224777) (lf 963875879145439272) (lf 57727112224777) (lf 57727112224777)) (node (lf 9224371956382669815962) (lf 122608834625572) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 8658034753) (lf 113263389204558))) (node (node (node (lf 22541666230281) (lf 8043645186436697161744) (lf 22541666230281) (lf 22541666230281)) (node (lf 4362412057) (lf 9298167918430513791028) (lf 4362412057) (lf 4362412057)) (node (lf 16040927463) (lf 134155384815704) (lf 16040927463) (lf 16040927463)) (lf 3293509)) (node (node (lf 10182728842672787832836) (lf 1080963973643681816) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 127007486189767) (lf 1117005970708299854) (lf 127007486189767) (lf 127007486189767)) (node (lf 8255348851) (lf 81371108933652) (lf 8255348851) (lf 8255348851)) (lf 3383707)) (node (node (lf 1564823) (lf 8855247889082935050268) (lf 1564823) (lf 1564823)) (node (lf 14698569875) (lf 6375637004) (lf 14698569875) (lf 14698569875)) (node (lf 8255332411) (lf 120952453791812) (lf 8255332411) (lf 8255332411)) (lf 138549404860456)) (node (node (lf 1433745) (lf 123158993305640) (lf 1433745) (lf 1433745)) (node (lf 139103322218701) (lf 105014501081126) (lf 139103322218701) (lf 139103322218701)) (lf 3219847) (lf 1008923975214694486)))) (node (node (node (node (lf 1204357) (lf 981863889643962384) (lf 1204357) (lf 1204357)) (node (lf 8929061900174174208146) (lf 1135030259721961512) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 1153045214564941984) (lf 127558314950698) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 3293461)) (node (node (lf 1206980094170578948) (lf 864776894657298456) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 1581237) (lf 9150449853951027707962) (lf 1581237) (lf 1581237)) (node (lf 136904835899593) (lf 747672312182259720) (lf 136904835899593) (lf 136904835899593)) (lf 3211609)) (node (node (lf 48929945346069) (lf 113263120072728) (lf 48929945346069) (lf 48929945346069)) (node (lf 129206509478091) (lf 1117012568046501978) (lf 129206509478091) (lf 129206509478091)) (node (lf 16712114419) (lf 108856349327396) (lf 16712114419) (lf 16712114419)) (lf 13086556184)) (node (node (lf 303139) (lf 1117004868243882012) (lf 303139) (lf 303139)) (node (lf 1108007568553951430) (lf 860278798225293332) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 141304224719069) (lf 112162401181750))) (node (node (node (lf 4630585349) (lf 1008885487810969616) (lf 4630585349) (lf 4630585349)) (node (lf 134152566751380) (lf 9150404814656219037748) (lf 134152566751380) (lf 134152566751380)) (node (lf 1990887) (lf 6376063044) (lf 1990887) (lf 1990887)) (lf 3162407)) (node (node (lf 1187857) (lf 113254932480024) (lf 1187857) (lf 1187857)) (node (lf 1581247) (lf 7896134310629814681664) (lf 1581247) (lf 1581247)) (node (lf 1639378441399517284) (lf 1044926379994693644) (lf 1639378441399517284) (lf 1639378441399517284)) (lf 3195235)) (node (node (lf 1286173) (lf 1008919572671741976) (lf 1286173) (lf 1286173)) (node (lf 5302214727) (lf 9150566962934502342742) (lf 5302214727) (lf 5302214727)) (node (lf 16712130803) (lf 1099005860212703268) (lf 16712130803) (lf 16712130803)) (lf 131948911812632)) (node (node (lf 127005875364007) (lf 1008906378532012072) (lf 127005875364007) (lf 127005875364007)) (node (lf 104576584825608357357961242) (lf 1098959680724262932) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 2023647) (lf 1080969474624847936))) (node (node (node (lf 9597689991) (lf 8855247882485865283600) (lf 9597689991) (lf 9597689991)) (node (lf 4362526761) (lf 1080976072835465268) (lf 4362526761) (lf 4362526761)) (node (lf 7315693605) (lf 108858899685446) (lf 7315693605) (lf 7315693605)) (lf 3506491)) (node (node (lf 12013707411) (lf 981883680853491736) (lf 12013707411) (lf 12013707411)) (node (lf 178125514752004) (lf 9298239982621621616704) (lf 178125514752004) (lf 178125514752004)) (node (lf 1974385) (lf 81371108507668) (lf 1974385) (lf 1974385)) (lf 3342709)) (node (node (lf 778273) (lf 1135039055815114776) (lf 778273) (lf 778273)) (node (lf 184725470445646) (lf 122604673859592) (lf 184725470445646) (lf 184725470445646)) (node (lf 136905775554793) (lf 134148203937834) (lf 136905775554793) (lf 136905775554793)) (lf 105557613084712)) (node (node (lf 58827831894059) (lf 1116998268757737512) (lf 58827831894059) (lf 58827831894059)) (node (lf 68725718605853) (lf 14965997604) (lf 68725718605853) (lf 68725718605853)) (lf 17249050873) (lf 119860459233370))) (node (node (node (lf 110510650499205) (lf 9298023783451228373008) (lf 110510650499205) (lf 110510650499205)) (node (lf 11511056562061215858712) (lf 900825490804703286) (lf 11511056562061215858712) (lf 11511056562061215858712)) (node (lf 16040911047) (lf 127558314983528) (lf 16040911047) (lf 16040911047)) (lf 3260743)) (node (node (lf 10537312389) (lf 109963645501464) (lf 10537312389) (lf 10537312389)) (node (lf 127008023109831) (lf 1080981571735781462) (lf 127008023109831) (lf 127008023109831)) (node (lf 7986896947) (lf 801731996492808228) (lf 7986896947) (lf 7986896947)) (lf 734172510832263184)) (node (node (lf 2214830105) (lf 918839887569354780) (lf 2214830105) (lf 2214830105)) (node (lf 16443400341) (lf 122607492284428) (lf 16443400341) (lf 16443400341)) (node (lf 16980599019) (lf 127550597431364) (lf 16980599019) (lf 16980599019)) (lf 1008901984982138926)) (node (node (lf 1974465) (lf 963883575726948392) (lf 1974465) (lf 1974465)) (node (lf 14832738461) (lf 945860936248999974) (lf 14832738461) (lf 14832738461)) (lf 3293443) (lf 1008926174237950042)))) (node (node (node (node (lf 1204359) (lf 1134986279256260624) (lf 1204359) (lf 1204359)) (node (lf 3557187605) (lf 6715425586424339398702) (lf 3557187605) (lf 3557187605)) (node (lf 942181) (lf 1004411580500721714) (lf 942181) (lf 942181)) (lf 3490077)) (node (node (lf 5301723147) (lf 981870486713761816) (lf 5301723147) (lf 5301723147)) (node (lf 2072769) (lf 981894682815184960) (lf 2072769) (lf 2072769)) (node (lf 1117024664621465800) (lf 891787498916200456) (lf 1117024664621465800) (lf 1117024664621465800)) (lf 3391835)) (node (node (lf 5972893717) (lf 131954818023448) (lf 5972893717) (lf 5972893717)) (node (lf 129206375243915) (lf 1135030265090900064) (lf 129206375243915) (lf 129206375243915)) (node (lf 139104933028021) (lf 7248314404) (lf 139104933028021) (lf 139104933028021)) (lf 100066497314840)) (node (node (lf 1368227) (lf 1116988373152940072) (lf 1368227) (lf 1368227)) (node (lf 9076798001593970114710) (lf 1004400583371014164) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 1153060609606975708) (lf 1008906383028650038))) (node (node (node (lf 2483200005) (lf 6641611572038928285712) (lf 2483200005) (lf 2483200005)) (node (lf 65424633258007) (lf 918839889179967540) (lf 65424633258007) (lf 65424633258007)) (node (lf 1925315) (lf 127550328922180) (lf 1925315) (lf 1925315)) (lf 3162411)) (node (node (lf 9731956873) (lf 131948911853592) (lf 9731956873) (lf 9731956873)) (node (lf 1581121) (lf 9150512907644345892928) (lf 1581121) (lf 1581121)) (node (lf 7449927727) (lf 108856349327372) (lf 7449927727) (lf 7449927727)) (lf 3178861)) (node (node (lf 85837127537679366701088780) (lf 981902372551442456) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 131405532717255) (lf 9150593986731289870426) (lf 131405532717255) (lf 131405532717255)) (node (lf 16577880279) (lf 8560090982201348735014) (lf 16577880279) (lf 16577880279)) (lf 89620666974236)) (node (node (lf 1035927981061849222) (lf 109963645501480) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 138003542139083) (lf 122606686879780) (lf 138003542139083) (lf 138003542139083)) (lf 9445859000902036996286) (lf 113263121031246))) (node (node (node (lf 11208351879) (lf 918834389205827600) (lf 11208351879) (lf 11208351879)) (node (lf 8120623145) (lf 8855364995867386429492) (lf 8120623145) (lf 8120623145)) (node (lf 16443580645) (lf 122609640243282) (lf 16443580645) (lf 16443580645)) (lf 3440961)) (node (node (lf 12013756563) (lf 1135006070465789976) (lf 12013756563) (lf 12013756563)) (node (lf 1630279) (lf 123158994157664) (lf 1630279) (lf 1630279)) (node (lf 8657969261) (lf 81369766379540) (lf 8657969261) (lf 8657969261)) (lf 3187075)) (node (node (lf 1319063) (lf 112160655343644) (lf 1319063) (lf 1319063)) (node (lf 12470512453668972421186) (lf 74774039224328) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 140754200477940) (lf 1098976173398622258) (lf 140754200477940) (lf 140754200477940)) (lf 113262784528424)) (node (node (lf 25841409253391) (lf 117661166649384) (lf 25841409253391) (lf 25841409253391)) (node (lf 123709890977997) (lf 7248535588) (lf 123709890977997) (lf 123709890977997)) (lf 17249018081) (lf 131955087138928))) (node (node (node (lf 109960827576452) (lf 1080973871396290576) (lf 109960827576452) (lf 109960827576452)) (node (lf 67623924949035) (lf 8855301946572114755638) (lf 67623924949035) (lf 67623924949035)) (node (lf 15503777959) (lf 666607514057605128) (lf 15503777959) (lf 15503777959)) (lf 3342667)) (node (node (lf 1237015) (lf 1080966172666970136) (lf 1237015) (lf 1237015)) (node (lf 8486466154191170060422) (lf 1080987069293920352) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16443662547) (lf 91265370996772) (lf 16443662547) (lf 16443662547)) (lf 819744752043212816)) (node (node (lf 2214797329) (lf 8855301932278463594524) (lf 2214797329) (lf 2214797329)) (node (lf 134155184259220) (lf 122608834625548) (lf 134155184259220) (lf 134155184259220)) (node (lf 16846250203) (lf 120953527566424) (lf 16846250203) (lf 16846250203)) (lf 112162266964020)) (node (node (lf 32439284441139) (lf 1117005965339246632) (lf 32439284441139) (lf 32439284441139)) (node (lf 778331) (lf 1044957720237375526) (lf 778331) (lf 778331)) (lf 3408135) (lf 1117024659922944112)))) (node (node (node (node (lf 1335435) (lf 918820095554453520) (lf 1335435) (lf 1335435)) (node (lf 3557072917) (lf 9150449847353957941294) (lf 3557072917) (lf 3557072917)) (node (lf 942147) (lf 1099000916571226162) (lf 942147) (lf 942147)) (lf 3490079)) (node (node (lf 9731956875) (lf 1134992876326060056) (lf 9731956875) (lf 9731956875)) (node (lf 16980025501) (lf 1135017070146060352) (lf 16980025501) (lf 16980025501)) (node (lf 7181262891) (lf 91262015537164) (lf 7181262891) (lf 7181262891)) (lf 3277149)) (node (node (lf 6107144219) (lf 117661435084824) (lf 6107144219) (lf 6107144219)) (node (lf 8634058123378647646346) (lf 8265105228598277226574) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 16980549861) (lf 111056580591652) (lf 16980549861) (lf 16980549861)) (lf 105557613084696)) (node (node (lf 88255274414891845003001860) (lf 112162266054696) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 66526963769369) (lf 1004411578487455764) (lf 66526963769369) (lf 66526963769369)) (lf 2105591) (lf 1116999922186387510))) (node (node (node (lf 9933226117) (lf 6862999522521609830416) (lf 9933226117) (lf 9933226117)) (node (lf 1107989974220161190) (lf 9150449850652492824628) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 8929278100447367282850) (lf 14966161476) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3440943)) (node (node (lf 1543675923) (lf 963865983540641816) (lf 1543675923) (lf 1543675923)) (node (lf 565315) (lf 8855401031261475225664) (lf 565315) (lf 565315)) (node (lf 16175194319) (lf 7248314380) (lf 16175194319) (lf 16175194319)) (lf 3285391)) (node (node (lf 10478164982626875768844) (lf 1135024762163740696) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 999912930287337614) (lf 12818571332) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 16577650871) (lf 91266713419814) (lf 16577650871) (lf 16577650871)) (lf 963877533110681628)) (node (node (lf 2751782921) (lf 1116994970222805032) (lf 2751782921) (lf 2751782921)) (node (lf 9224371956933029675210) (lf 122607492284452) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 8658067553) (lf 131954818023459))) (node (node (node (lf 13356032135) (lf 900825488254566416) (lf 13356032135) (lf 13356032135)) (node (lf 8120705077) (lf 8855419039062914973748) (lf 8120705077) (lf 8120705077)) (node (lf 7047274535) (lf 7248535640) (lf 7047274535) (lf 7047274535)) (lf 3178821)) (node (node (lf 15944596496389) (lf 927841584031383576) (lf 15944596496389) (lf 15944596496389)) (node (lf 12027664488512300269574) (lf 963883583377424462) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 17248952553) (lf 1044916484390289428) (lf 17248952553) (lf 17248952553)) (lf 3416479)) (node (node (lf 1269911) (lf 1080949679992406044) (lf 1269911) (lf 1269911)) (node (lf 14698602707) (lf 105013292728332) (lf 14698602707) (lf 14698602707)) (node (lf 2056315) (lf 111056580591684) (lf 2056315) (lf 2056315)) (lf 131948911853603)) (node (node (lf 11745419407) (lf 136352864600104) (lf 11745419407) (lf 11745419407)) (node (lf 14832853149) (lf 105014500868134) (lf 14832853149) (lf 14832853149)) (lf 17248821441) (lf 1080977171206242382))) (node (node (node (lf 5033517067) (lf 1117004867438575632) (lf 5033517067) (lf 5033517067)) (node (lf 16845856947) (lf 1008918478931623990) (lf 16845856947) (lf 16845856947)) (node (lf 108807751488355205487820840) (lf 74772696563720) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (lf 3260753)) (node (node (lf 5838659591) (lf 927847081589604376) (lf 5838659591) (lf 5838659591)) (node (lf 13490503816) (lf 1135039060915486832) (lf 13490503816) (lf 13490503816)) (node (lf 16846315731) (lf 115454224187428) (lf 16846315731) (lf 16846315731)) (lf 112163273441296)) (node (node (lf 6509830161) (lf 927851484870721564) (lf 6509830161) (lf 6509830161)) (node (lf 48934106587207) (lf 120952655151116) (lf 48934106587207) (lf 48934106587207)) (lf 2072701) (lf 981891933230809140)) (node (node (lf 102816619602099) (lf 1080981565829988392) (lf 102816619602099) (lf 102816619602099)) (node (lf 1827035) (lf 1099000915765919782) (lf 1827035) (lf 1827035)) (lf 3178765) (lf 810727101253746704))))))
set_option maxRecDepth 524288 in
private def p18461 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x6440d541a9832206a20eec2ad03b90c261618308833f063c0cf41a1831e068232ec039059d0d6e162835a85bf0b0416f42e185820b821abc2c506ad0d66162835887630fdc1d845f78cba17da32dc65d0cb5191632e864482a71aac0a946178d56185a328c6ab0d31002632880088c5b194431646078ca2181a2f7c6a30bdd1a8635186a08d271a8c34946818d461a02302c6a30c091a2635186888c831b0c320468b8daa1a2a35fc6df0db91a5e36f86968c9b1b7c326461f8dce187a2f9c6e70be51a5637386948c971b9c32546af8d7e1b2a34fc6bf0d3d1a4635f86908c931afc324469d8da21a7233ec6d10cf919ce36886728c031b44300468f8db21a3a33dc6d90cf5186e36b861a8bc71b5c2f146858dae1a122cdc6e90b351ab6376859a8c431bac2cd461f8dca166a210c6af0841186e356842082a7187c0a945f78c42054a2f9c61b02a501362fb804c801317cc00445ef8bde00222f4c5e90011178e2f1800884f30aa413c427b855209ea1d7c3f7075d0e161fc838487130fe41c4438787f20e1a185c2c306150d76162835c880f0fd4203407787fe01da208c3fd0821127e24f8dde9b83140c6e04d95857e3652705c44f1b3d36c60c38db09b670aa46d94da9858236a26dbc3ff1b6d078e15a81e2868b100c1a243bf87fe0efa190c2c906410cfe201833e867b100c19e434388060d0a11fc2b3047d090e1598242848b0acc122428185620a020dbc197036d06ce0cb81b284130664104420d833208321b4c2cb06d106c60cb81b085ef0b1c17b439788020e5a1cac40107290e4e2008392847b0acc11e424185660902108c1990421082e0cc820a841f066410742f9858e0be217ac2c705e90c7e164831e871f10041c7439188020e421e3c3ff078d0f0e1ff83c287830ffc1e043c587fe0f12205c3fd081510261fe8408881f0ff420740a9858e02a26c8c4011b2136be0cc8dae9b2f0acc6cb4e09807a1eb407a461d8c3a054a703c0c305a5381622b84931c0710bc2914e018d8e142a31ac6d50c691a36355868c9bff142c16a8a6f8cce1b324d4c0c105a502a602f847705f1029605480a5004d10361f1840c8e4f29bc39388ab04a226a2393c2670e4d29be47d8a6f04aa27026fec1731bf7047409c4a798256027c0b646198cba186225ec18114f112ee25e84bb087d1b4e36a86d29bf337e46fd88a904a622926fdc26b04b2269a6fcc26d04ae09a446c4df788da124a6fac053136700f403842d3857e00e40748dd705a523a64d988e89be70b2c1bc4db5880214ec175839494f30fd42e684071b6a0ae24d9ca7904ce09444d94a79939e095453c48e991d222e4127890891b7004c00d80708f5b005c038475788ea11c42db41fd832a07f2393c8db049e23ea2fec6a30bf91ac63ab872704ce1eb22fac19708da06ca231c09303b908d623184ef046a10840d585f50d6137c62dd85090b0d37be26484c5087d37b61bf83a49bd7064c03d81d28823176c2084de9873a0e6c57c4de7888e0b4a6f2c6390bfd28be6c18de51bce28ac1358a2e9bcf094412c8a3e9bcb360c46a88c504a6231a6f1c5a70b3a156a6f0c5bd0b0d17c6161849f0be2377a168c03505a1377e0c9807f03a51796226849d057e064c03d80350bc9199e35186669bbb030c01b82251b26376e6c680e88c1f1a8c3074dd984da142a6ebc6690c2319443084dd5885a10bc2be4d8588ee36126e9c2bf05a31134168402980f600a26e8c44f093a064c03d8d9f03a218e43114dcf89d6030407481fd0c8e18226e6c56d0b9e16da6e5c2c70806100417c4dc98bbe371a323c6d70c8d371e1fe818b0821371605180ba9b87370c229844f1ae5370e68b844b1a31370606d83688abb15743304dbf805e0b426dec2c700b202b417c4879869a0d1c43c463b8dce18ea0adc15b02d602ea30ac6a70adf1b7c30a456d8ade15b421f41b5832e06d26c2c1971b0936ee08f83b09b7312cc0d281dc8683100c05683409b6f15cc1b283c29b6b1964354c6ab0d5136ce2b5812104f136c61fe83e5081936be28180db041936862108da1095d36b6133825514e136ae224819e9b53119402582e28bf318942aec6d90bf115662ae859f0ab1369e31b86269b4b071c6be402980521ae6059808c8bd7198c26a85eb0d7212b26d1c66b0cbd0b3615f82cc9b431adc36b86ac9b3f063c01981a09b3b126c25642d5857e0b526cdc49d0959366616884af0cc618de36886b88bcb074c31b85e50cbe0b526cbc53f021609020cec035032611540ce4d9588a200e416a4d9388a608940d04d918a7e042c1c94d8f82ea054c203861b0dce1a926c6c6290c1b1afc3064d8b811a0d2c25646718ce21b5c2ff46b38a9e15442db40778ae20f0a03ac077001601d2066c3fd0821000e06580f48003000c00086b281970334065816c8683132c1a04d81833208ac6c046b389d607f2319c403068117d62fa86328d0f1b5c338466b8bca19aa31cc6d70c6d17b62f686868bcf179c35945f1861217c431c46758ce21b5c35b46318db218c22f8c5f10ce918be36b862e9b13041408480269b0f041c08180269b0b017c0db42b9854e0ae26c1cd831b0a099412688d89b0b360c53c824b1211360e12f824704ba23a26c0c0cf09f208326bfc927162a0e6c5854d7d831e06726bdcad7069a21c2167c2bf059d) (ReplayFast.packedGroup 6 0x2b947488ea09d4711742404ea18b6a169415a82af02b613840f94e9f818603a262cc0c305620acc5fe821109f2316274ec07b18013a2e745899880d701140354e9b8a8228ba74cc03b14da067a5f1c2b1056631045f18c129d2f01ec0464e958cd6197c16a4e938c56199c6e94e91976607326bfc927111322245414be786fa35fc1cc839d12452226128825915551a66222821d17cd120e22484830d31220e1ce839f11052216442881507362222747c37f127937661fd809d02a52f9e2758dd88bdf17bc3154bb385660ad42fa41cd976607341098be71ce311547384d8b8c4618ac31386870c0a18dc6c583089d1304640354e87889239c601d8a6d034101a6059806885ef015417b4dd98a86142a5fec2b105662fe606d850304211ab65b5808c8c8b19143564bef9bb203a25f1c4f904152f7e03d808e971f12746f54b6b8c02189a514c5a50b62156a50bc03b1ce11b2e27880c906b5073e08b80e8839b0ac415982af1d122ecc0e68be3041636bc72c8e8709f22fbc5c78a2b13322ff413386ca839b2ecc10a82b31d120ad450b82b114522ecc7478b6b17f22f7c0198e0b039e073431586270c0a18dc15882af095e023c2bf812f05453a3e5d9845517cd3a3622984eb0d9f142c367862d03413a2674482af1d173a2c1278255118d3a2e451825113353a265d98e87042a2f8a743c2b10566082c72c84f9171e2ff41128bb295cb0acc15a805303610e161ce838490eb0aa42b1861e90e72b944398ae3069621d2439c34d068e21ca572c87715ca0d2457b496980760b34280c9691af913f628084fc8b13158c2c44e85806e066a741c15f078d020604083269d0300b40e18453044217e603585f9033d1576021802f00d615741674e7f825a15ec1e14e7d8b9e14542ab4d938b7e364a73dc5d70aad39e61f28dbf8bae36fa1f3c5d307cd39de08e856304f129860c58a609ceb175c0664e7387a204ea1c2c0fd0a4e0e12738c45505a939be1e58b0e9cdb361c013820104812b9e57e834715cd39ae1a389849cd337a45764e6782160e5a44fc3cb113d03661cc839b1231035606c80d502d92ca649483d1112526961f7832a911725441e5894282470fbc4d28123004d22064408b3911160d24594488191020d341a58b26910322241a388809ccb132c05683429c27029c7094e638c9a19526eec1811bb904862b5812090ff21fc58a834d163112661f68e32892f125c21184989cc30d7c1c94e5f81c205bc09c4e5d8ac21622720ce410271048e09180eb0295396e0fb8db29cb3033c1044e5782160e526c9c4071b26161a72ac35f0b4e0f0a729c2cb05920f02728c31502560f12727c01701e939361868e48820304042968a789c9704a40b64e498b3a1684723c3c51c8b05843194e4390a204ea720c6170c9d38fe0b083c49c7b00f46c780269c7706242084e3981ba141c71bc35306f138d6186840b081205542ce83c49c670c341924e318ca2047c2b0815307060eba2b7c56f0275383e0c585df1c1d373e2e98dce9c5b0b9417e4e19857204ec30b865887d7174c1f54a6d92d20b520c3c5d3030d04960918125004d29960b6823b03c529862ef840e94b3181c35e44fd89fa16da241c4830bce1892528c18b081b174c2064a3f823a04ea1f3c3e7081d28ce15c85890d7e19524d2c0ef029525a631686688a57361c12144b78af60f1a13dc563023a0aa41e885bf02ea0fd435286a70c9615bc35f827b04f204e409d85890b0e1b7403d849d09d6030425686b70c72191c30d81d103fa14ac25b861e90a3186437142bd9c320af2374c5130b2d0af652882bd06530f2419542bd9c5a28fc4d28a65057a21441a48a5914a206046ee86590ca21ba4536828b1466158c1f78329060e0c34530812182420ec215ec1f105791ba64d28a651c5a28fc0c08a6d057a25a41e88ddd0cb219440f888510692294452c8327060e0c343748a609c5f014c0da4e2d83de0af2715c46d036929a62e082b887d70f9c2044187830e0fac20749a594a20af42f0c5db1c19164e09383c4857b29a452889a5057a17842c9832a857b0af44d24e2988ee0bda534ca5114d20fa61f48e27830e102a710c161017529a653489a50bbe174c5368a510b4225a451f8df90cb219441f08e2510a20d2c52c840b02b238843194e2587c2388e0c4840a9c430c1c1868a611c3f047c1e78e1d8ac20ec270dc18707ca102a70cca511c2f0fb41954e15889e382c6d384ae9c270c440424e11861a0d02707c3e1081d37fe1868dc7825a15ec1e249a5934a29a46e38dff147d38361f084089c030b941a185ad072937fe13388d49b8f07b4428834d1b8e29926fcc1731bcf172c15c4ddf831203326eec5cd05711b1632d86c49b9f06242064dbf830e103a6ddc1ed00e936ae25c81dc8bdb17b43324d998d0a38026c9c6bf0d4d363e027805102d929e60a9862091d311446ff46ed897e1382375c2e507291ba62b086aa8dcf16fc372c3d1080d1b7e06d8503041d1b762c3844b0b111b661fa8d8e8daf0afc6cc4235832208d20cac1951b9d10361fe840c8dab0ffc53c45f1805e379a03fc07f0be1118e15684628da337e447446cb831e3772361c2bf1b7d1aae1fb8dba8d4700dc6c94699831e36aa0cdc18f0335076e15681da83a7064c0e941d18326074216ec2c105b90b8e16082e28357)) (q (ReplayFast.packedGroup 6 0x3c0248053033a0b5c23c8dea82c705746188bc5043e2dd408b80c3006e376c61f415d88f201a45ba40e789f2148a04bc6610bce1202024cbf317d611e4024806916d9012634c84470be2067459e82c1066a0ff420083f308060b5432f86690cca198433586850c221abc34885e702ba2fd435e852117e20dfc1ad83590f722b7c57682e309da159404b804902c6039c6f68549023e05d40a983330c41148620083ff059637041b585208d7b10041ff80c301822fc45198be482c717c40ce833507fa100420184791c4211f40b18adf068e2bb20b1c5a307fa16bc1bf8de917e20dac2a9415d81ba17c41fe840102ba058c1ff83c90d7a2bac57683cd0296260235ec699033a111c16a86690c2217c420083ff06fe2fc41658dc117ca03041e480dd07fa05740b18b6d029604d44c1839b01cd1a6601d8bb68be3067416b845c8a432f9434c8bfe8a031004201890288bf100420188ce882700b44b1419d92fe06745e3844908f201a46288c07093a399c35e862d043e14820cec401080602a45db847908262c54201840101522fac223803905aa19a4316897f17c207140ce441388f2037420941cf8186073a22ec47905f9104e034897e866b11e422d845f08ba104c5a0833517da140458a82fd0ce514065a5821f1215104e20981c7121510761b483788827242c016841d082617c446a4413882614025a5c8d51d0e242a5a0c40108062d440548b4a92ff1004201897e92171004201890a8bf3010c2fc4b1580d22d8a573c65f059917ae3358da880d32b9c034809b177612742218bc5006a17aa573c06917b118be274850a80d3026c58a8ae7175a00cc5a08b590c5e071c4b1862b0bfa01a25a0c44900662e0c6be862b0cce2d025c1c033089206f45fd8df5015e3a5c303866916830b5461f4ae7962a1274019809b0892399c35e862d15cd17ae2f582d4962b026c2248c05038a25a257cc0cf01e92b9e0e28d7c92c711246d24945888e0b52317c40108060114021862e9217117c22e8903976e02a45e348eb931e0f3458a48d58802100c22f845d119f2fac0548c228ce700f402980728c5f2fec0548c508bd3033c10745218892367a115c4f9019e08ac107409b98722e0c01a809b17a6115416a89690cd218b41308bfc88c319a4303808e85c3012c23282e087630e7c59043818bd219cc70c435d89d6114410e80c10a1609640fe433580aa372a148ca4d12c60f34525424d886a0da20d4cae715f1026e62d88cf05220fbc04d83c91c522d042d183f30b5e30e40d48c7106ba154c228856111aa09342df8399113a1cd4166811f02ea199435784610a16148462a837907060e0406e81390c261a542f9861f066a0ec2290c40107fe37041b68c1b043a2ea2230c40107fe0d542758c551b82306a126cc39035231c422885af0b46154c04d857f07fa148416686690c5a084c5fe8bd2835330e4148809b079238a45a083fd08020fcc1ff840306e20dac5d48c550072030c1bf8381189a02a45fb865d0cbe19a433286630c5e184430386910c6e03a4475892f12820e9c2b085bb1be21b6c30f84b908c2098c12681a891d730e401c8c6f17061134607849d1d2e0d3425648d7860e0c9a467c09b0afe0a4471483fd07fe0fc409788cf06e20dac61c8ba918aa00e432e80c31bad23561fe840311a9026e04d85b30b460ff427088d71246238e1a3892491af100c48e409b85220fb41fe894b080624d42d985a3068e13844a74097812e026c2f148d5925e0e64499435d87fa0ffc4a08e290b4616bc62d855306b9233e2d183fd0b5e316c2a98be6911710041ff8a3286bb0e644a14291852216ac2d1859706b914261a388d286bb168c2d782910aaa31c463583fd07fe0d74290888b11aa0f2c28488ce91ab235c13188ba8a43252c468850912910d7663583fd07fe0d740ae816301e2052a148cc6b07fa0ffc6c088d5052214841aec35d11c625041e8894491c70f341e7894a8523360446a8c6b02d216bc1ff829f04520a4412088eb11c6240c129851d128523ae1fe83ff11d6241447282530a3a2522475c3cb121623ac129851d111523566358e2907fa0ffc46888cf0796235c28a88d50732316a6c0ce2917a605a420085af0806087c10a8ba91836360462d836f048602a462a837f1899375e6eb80e687470e8c347c68f0cc138a620085b30b4638a4270893a9c5310041fe893908060d1c4954e218a820ff4200839f1cd11ad635a8667059937ae17e807296ef03441b44b6f96f62dbc519c2cb1b8125fe5bb80a916d9227e2e085611465225e02f8e28910739ac4bf435d912e227c44c42db8baa156a07fc1551c4102664418884809b186c03d81930c7237ac0e882c50d0a178c1ae835b01fe02640d382db1b6619340264d8b80fa126c6c54eab88d60bd2301c60d0c053aa62d483be9d4f16b42704ea58a860e82750c54308f93a1603e808c9ccf13542564e1980fa126c1844ddb9bb6382a62cc53f1ccd30b622a8bfd807606825bcca690be6194a5b2c1731c312d7e5b281f5039a2d7c22a845317c63104109822b173206e401b8bfd1d0a18ac30780e9022e30b25afcea116be2de45b84bfd817a31625bcc1cd007606e410f819f0c56183c5fe8b79018603a408b8b7c9d430ac415982271cb13a460f8849495cb1514285448188ba135424041cd839a) (q (ReplayFast.packedGroup 6 0x314c5ad83fb07ea285c330867b06a202cc5c34c53807a2f6c1fd83f5142e197c330866b0cf60d44057807107f60fe4020805505be314a76fca170cfa0d4276ec2131ce113c627881fc8617126c1854a55869a0d2c52a487190e22b5c1a48ad09db70acc29a85b68a7714ec1ca46cf88a61b3a27dc4ff09f616da76cc46d036d19f633e866289eb13d427985b69daf12442704ed581d603bc0524dab813a36aa298c5310a5e10fa769c3e30811154e29985529da314cc767c2e50dd63b360b2834285b7124416d46719d0a19c470c438781fa0e741c3456d8912123c2b64ecb8b9e165a764c2e51cc93b1e29983949d8b175c2044eb188e616da718c5d7081d369e0cb81e29b1b05f415c46459b4e366a0cfc3fb055a12e432281dc81cb00dc0cf8d8d01c917be2ce85a70aad0126024809a833711ac17d8494831f063c0dd80430bde066a6f5c267049e23926bcc5c90b7e2b3a6a1c4551d6105de0bb8dea98b714dc62d4bf58a6e2fd25d6c5d71bbd11de29f8bac80bf11dc02f4d3b87ee38c2532c2b514c92c3e58781c5038233da587cd250372350a555cd3b0372344a493cd79161e249c5554b0f84d209b447e48eb91d62c3a493c267124d3b0e007801700e53b0650689fd073a22d275fc2e5119d3af60af83c28bd717ac32f4e9988aa3a626f2cde513d13aee13489489d7306246e24eb787362afa53aca7504aa241253bca7704aa241a75ac9c113be09ac4554bed97da22e41cc88b097db0e7c5f648e9806a23a2759c8ad138609444d54c8f991e3acc6424c8f9d6606e46474eb3838606fc67d4de593ce0d1c4f14029805237940e8490f921e245a72ece5d15b135e645689eb04d6270a646c4491af1320e7598c8d1906070463d4c8d838a06e46464eb3839206fc0e18cf89d6311342238d2c9d5f112422784551add3ab623881b49d5711c40f081b4890706f42414e87805e23a2739ca9304ce24324eac9dd13aa0d1c4ed4e6b93be276c1cf88aa9cd300e44744e41889a370a562ce41158936e608e8b64958b2b146dc419d823e0f340ce4a9595322a5454d47b7865e1eda733c45512d139761a38ad084a7094c13588dc952b0d1c54a45178a2e155a362c5cb09b61b146f34e5782ae059405d4e4b858e0bfa720cac502f205cc44c4e3581b60de2714c561023e0f3c1d74e219cc20fc25f3c46f17cd19361ee8596840f081c15141ab8c9a39da025c04b03551b962dd839f0dc937d61ea8a609bd705e40b7881c92e70f2c4b94de99bd237ac4368265100937ae12e825f102937a615e884104d61ffa2c0c0dd045d084614482108a9b187c2c0854c97532ea40664ddb869a2aa26ecc399101910761ed841c980f16b460384809baf03441b94dcb8dbe08ac1ba406185d201825fec2030a091ba62d485a10dd12fce2d485ad17e52cce0198bfc921f243c48a4a57879a2a9249dca57166624ec4a34b33873e0e74599493b873224ea6e0c0a3067d2b160c0817502f6223a4bdc97b079a2b125fbcbff17ed36e6482816f12e935f627c8d7c9b4b2aa4553834715410d6628f83589b3f0a041514d8185960dca6bec50306f121462b083cf023e214256fc3cb14951b661e6811f0db118561e8861515bd243e1a3890e997f119c24a4851827221446f84c7184ba0af2637c11d12fd31ae120823f020e06d262dc361072531560af807698a30d4c1c24c4d832e066411f4c3990ea158c36d85869837119c2494c0f9cee04747204c0785ca2fd2240c4c709010bd61c9838f02120bd25ffc2cb058e0e3a281c1990596140c21f4bfd889e35f25fdc50306f12fde6c4839497eb0d841c74bf3878e057c1cb4bf18ac2047c2c38851027114a629488748c2b18542034bed87362802108c211045d2fae0aa83c296b32d6457b43878a4e0e1a5f3c2e509992f8606b816c97a700ec0198cbe975b042c1214ba982ae0e525b1c0d716c51a5e34b8654966b00cc74b8b6b1af9053608f8e431cb904fe1a389c4827b04f40a6813e94af2ce44a6839b166920c652b884f0692298a415c831105620be1a3882e970709b44834b6d80b606da4d8c8b7139a09444d8405f80be06d255acab506922b1a5b1c27d041d2d661cf8afc94f3003400a807281f714a407d8a7896a3033c1064b4b823a1b625a0c2fb00aa3aaa59ec0c102c51b5e22686d695cb11145724adf82ea39ca0cac21d032915260ba854894d300cc6be4981806a0b524bfc2ad1bb1258e1568db892230f84205490b82e629a2168c2bf05a11a8e0c786a283a301ec24e81d092070ecc18f48d58622029c19f48cf8a7e395a234c46708d216da3dcc3df06be1cae09383c28e53087c1118c868d7b057c0ab814a8d331284190405980b205b22f8c34d15b116ce0c180a102d9159627e820e8a930f3420345218e521cac21f44ed82e605f40bc87f88903130c21f447987ae38d222ec5a90c650d662d085a90b2d0cce2e7855286030ffc72542e3830637120d4c51d0ab106760ba813882c713ac0fe415d879624a206cc68506b5025e1bf86ca8093067416b804908ba16bc23c85a30ab6111c06c8bcf18c200ec0e280971ba503662d985a307fa100c23c84e10a9606a2024c19d05ae0ff420083ff08f230c40ae8049169e0c0408a8911122624541bf80d9185614541b5891b079630d2024c40107fe058c61584f706d2) (ReplayFast.packedGroup 6 0xfcc2db8167063f0b9419c4167872e0eec19e40db89ea13dc27981670725010606d831f077a010418f80db0d43167c1ea8e6102ae102a340c5a10b3e3b3a2ccc42f08660bbc2c14041863e036c1fd83f9008216642eb8b2108f22c2a33fc3d50815166618f83bd01b5010618f8dc907f60fe40208aaf04d624aa020c599063e036c02083f908f20f546c08409081639240aa8159063236dc1a187cb087e0b9c5694599863e036c2d083bd87aa102218fc599063e036c1fc83f5077a1a04172867e8d030ef406d859907ea0fe40a7867f8bda0dca1dec599063e036c02083f307f20fd4165867f05fe0d7c3f3836706ca120419e834306360ef41d9815902d638f41bd467f8596166418f80db00820fe41fa82e505ce1f9c2b98365090210fc18c863302c217b41e241298252009a2ccc3fb07ea0fe458f80db06be0dcc1d1c3db16050c7e1fd83f515c6036c18f835f0745160e240833d06860c640b2845d8a7610fa1d1c3f907ea2bb218fc0db07f20fd418f83a3061a2c221d1c0db077e0fe41fa831f0bd90d860af816508ba0f1a18fc0db029e0c7c2d685a9066e3a0c1c9431f863e036c0b28633061a0ce61fa8ad6863f053c17782c701b601041fa83930b4e14dc16f863306321ef421f42df82c20ce41e3414f87220e3c0b285ad0685036e1fa83f7029e1fbc1fd8b2307f22cac3f880db00820c7c16f8c071d9a0e4218fc14f05d70fdc1fa8af0829f053c06d82eb07c20dca175c3f907ee2c1a0a7c3fb07ee0bac18f8b0105d60c7c06d838f07ee053a18fc0db0726055c48842eb81b6167c0668157072210241fb83e10d42053e1728ad481b70fdc1fc867f063e036c33e8b3081b719fc6e483f907ee0c7c55d80db074616640a786810bb62cb417585830d890bae18f867f06c21a042eb85db00820bac06d869d092631a234ec3f907ee0f84583468187ee0fe47068b068cfb174c769431f87f60d84020867f05d60c7c17283f7125a37245588b011c1a0e562eb826b16490c7e18f84111cea124c17e431f87f60fdc0ab8159072a167c2d68e0d12d10bae34080cd0b420fec1fb867d063e36d4175816512d10c7e217842d07f60fdc1fc8b1d06d20b9c00e831f06791a061fd83f707f2055c0ac8db5163a0b9c26383428cfb10bc1f0891102ae0dec6da8b7686c319fc020869d0d020f84204840b0b3e16840ab82cb07f60fdc1fc8aeb15c21eec1b083950c660bbc33e496986862c02350c3fb07ee2c0234ec15908161a0e1f0868187ee2b5233fc3f707ea2bc41fa83f70fde0fec59183f916560b2c02082df180e0d0c0b28b0d0a761bac2d68537067a19f6187843e8cf70cf419f85ad0cdb05941cb44b7867a0cfc2d48e3e877f0efc1e085a91c8904b609684b68bdb0f6c584457797e60cf22b9c5730aee10fa22cc4bf0c651106051834288330fe41fa8b0886af16b419b839685bb079c02f40db8746036c26a83fb07ea0b741d180db185e111433d435187f60fe41fa8b211d8a2c7a06dcc3d0746111406d42df87f60fdc1fc83f516560b9459142dd869e19fc34882de80cb106c23e404180ca30f416e83a316e60104193845908460fec1fc83f517860d5c5cd86a3044a188c315866b0d020d441a780af0166133c5a68c031ba2075471781f317d20a3c6d48c2103720bec4ce435797860d5c0598b4d07c200f4215842907f60fdc1fc83f507b60db45918af116560c4417d8d8907210d5e01983fb07ea0d44341860706ad010603283fb07ea01041a886830c0e2f0c01983579d2e300a16fc3f907ea3a92020c065187a0b741d1845901662d340578075178601041108e0a80832f0c0598b4d05f6308401980af084a11041fd83f90c46362c3358685184a0b7c1ab80411852240c1e9c00d00e10b7603283a3186619f461b8c3d16e61a8461e858308820fec1fa84af08320b742f6835085bb0fec1fc80af01662d3403a82fb18420b741e9869d0cd91a8635d86a107a51a7e17282fe8cfb01941d18c33187a0fec1fa84d5069e17b633f869f07a5036e2f680da8cf719f41fd83f509aa0d3a2f6c3f907ea150c166868f0741036e1fd83f5059a198433d834f09aa317a032c3a301b62d543348ae70c5a01945ab8b47007617b45a9836d0d462d0a032c6610cf60fec1fa835101662d9c2208b5b00ca25a25adc4411d02019c4b44b5588821b0c5ab8b470076374a573c6650d3e2b9c5ab83d316a92b9e332869f08822b9c1e98b5b01662dfa573cbd7170e02cc5c240db87462eac22083fb07f22b9c0208055059a197c332866b0d0a1a7c16f835707a6311c625836d01b52b9e2208ae70d0a0d5c5d789b301b72eac5d783fb07ea036c5e48b8b1b2a198433d834f16ce133c323863908462ee40e88b8f03aa09cc0f98e2f051e2ed436f8bbd04460304119816281b72eac2138a170cd218b45c980db16c12e4e3518ba096c3285c334862d0d462d8206dce0b0d46084c10d8b9501b6083c13985e517252eae5d78bd7142e197c334862d0cd62f6c4d986a317552f6e1fd83f90082015416f8c4e975f02bc2208b5b87f60fd41a8867d8cfa0b321abc4e907ee0fe41ab43d387ee0fd41e945ed87ee0fe427485ed1ba50f4e2c183d28bdb17b41ab466f8d2219ba1d1cc4316b62ebc63283f907ea197408b83a296b72d6c6214b8787f60fd476f4b5b97b6)))) (q (q (ReplayFast.packedGroup 6 0xd403e808d0bfe181c3438669054a0c2233fc8db0b3118a633f859911b60b246af82c71aba18a419786b08cff16640f688da8c2b16fc30a467b8c72127a2ccce4b0ea219ec2cc8c9b038a31fa2ccc2c919320b1c64b8e4b085210c42cc467b9c961d442148431058e0b240e181c91a3e346c6928599892a16643db466d86f216541ba464987c21ed228bc025002603d2279c4b309621db427987c888cb173c28b404b88ca012a314c2c705923702301c3ed06450c9616483ef064917b616483270f51178e1f085828b330b1c16484f08aa710ec21482cb06ea154c1b94583804a004c165837506e6147407a45779a560864684455381e2148a27bc53317fd039616380e505f913ce26582c7059202b41a244f1897e0cf2277c1271ca507fe0ff8046820f14d41598241047e05a40838eab0b6d11ce12184730a7e0bda257c083064112ae12e824b134d1176132899a883f14d473e4419920e3adc563441593ea0d2450543d98b5a16842ad42b1814e0ac21e9ceaf1a86345c2218d14877f34942a28d28874717641004395942209944d1431d97da3b02162c3b307e10afe1f883b306f10ac618e8632854b105416a4277869224c2138cbad00e10896095855283f70b94220406b823201aa021c043037e3a220fcc1d503a105361e7814c832312fc1788342800b001462e82b1056608946318191183213e45e68edd04150646604849d089a0afc0e68b7d006a01ec5e681f9025e2f7c2ff86050c7218ac5c781d1032206820fccc0916fa2f3403d8035093a113415f81cd04e218e45c781d10322069e5368e0a832306440fd81f90c36069c2f1427185620abc31186b703420e54109857f054508965e682b1056639c4109822504362e9472c8c1884df0dec4818378836b077c0da423d924608d6471891c8413170408f83cf16c9080629a855a83fb10b421a820f18d507663d487a7004d075e3928723004d032606484f083a709a45c1418f929a099c5664113885a109424940e5886210a424940c5886610ac249408b919e017c23b404d8566040c5f080478a6a0902003c2010479001615782b3054a073459f8bc10746084c14d829d18022dc461d8e9d008e3104003849d1c16188c31c81d30c4e18dc31486490c5618143238dd103ae0764227803303720012003c04718822f045b883a3042630ec7058623089e300424e80331d3a07340c882b10566304c5fc8209184e0b14274818f0099001624e827504ee13ac11981fd000e0014062823504e2022c0b9816f04dd022e045817d12d5011e6008c3b093a2dc474e8bc10746084c70586230c72074c31386370c52192432381cd1ba2075c0ec844f00660a740c88b3f054a0acc1578229045a304c5cc827504ee03040dc823303fa107c27785e3008e09c4099811301c909c60a986590c4209c453d8de7095509c62e085bb04e10e8e1d18bc1042a0e8c5e081cd056606e4119899887472f0415882b3055e304c5f18b5f1cb2082c0198b9909c6089474d86ce841302f415882b317f208241138c2701862e621cac49d095d0d461668a6f15c90cee19d8bd081d3180c074433b970200cc61a845505aa19a4303833b0cc618dc1a88c0c86af00541e94351815e0ff42018c6d0656366c43c834b16050cee74b8c0c866f0d344f9431f8d8619a430386b883ef200440181f70ffd0bae45b895f01c2268a0b5c3d102ea364a095c5190a1e10fa020c16b00820fec1fb812b05d60f8458042eb87f601041fb816b1b922ac42048395125904ae0b5812b06be05ac6e4804107f60fe4557892b07aa09ac1a842df87b2389a095c67f02aa0f541e1859d081104a6095812882d70fec1fa804102d60cac581416b80820fec1fa83f707462c8a0a7ce430b0d010602082eb0d0205ac1fa8ad700820b7c0a742eb829e010416f83f907ea05ac58442df87b639320b5c14f08f201042ef83f902d60b7c55183f904d6247a16fc16b029e11e402085d707f22c2a0b5c14f0d4201020a7c04107ee053c0b585df0d8a177c340891304d62a5a0b5c3f507ee053c4a083f507ee09b4502416787c20caa0a7c041029e0fdc1fc83f51656175c597414f829e01042d083f707ea2cdc7688af0829f01041fb85d70d022bd206dc66d0685010602086830832059c27b84f301b619ec17282eb06c20e4a06dc04102ce13dc20c83f301b60cdc0a74167863e059c20c868300820fd40b584571c5a0f6c56b416b88320c7c16f81670d060fcc1fa816b07b61f4216fc2cb05920b1c2bb416b890216642c18573087e0c64319816b05be16da18fc16708321a0c02083f707ea0dac19d814e82cf106434183f707ea059c19d841900820c7c27b814e863f1a0c20c816707ee0fd41ab831f0fde1fc4240834302ca2c34187845c86af01041fb83f508ae0bf4578431f8d06059c18f433b85ca2bc218fc3f707ea0c8c58641678832059c1af83be82cf1064341830d063e058419d8e5502cd0c7e18684190d060d5c2d4831f06850d5e18684190d060fd41af83c302be0d5c1a182e515ad10662f6868307ea0fe41fb8b2b1c661a0c20c45ed8d060fe41fa83f70bda2caa341c4090d060f5434e4683881203340ab81591c020f5434146c587ee0fe455d826b126d0ef6371865b05710eee23582f6872f14cc375433988ae138216fc5a707160b7a0b3c16b02ca) (ReplayFast.packedGroup 6 0x2d60208249058e024c0d282ad0332065c05a81ab006a0e9c22681a719da33bc24e89810dae197c33186390c6e2e3c6cd856304ea12cc2de823712c5069e2268035034d0e9e0cb8cfb08aa30b43158667130106ae12481a5032e0e9c0d58d3e874f065c69941ab80820694163819719e212741568033089e382c70a86230c56189c31c86050c6e2e3c5ef84ad0ac6047425985bd12c618f411b81aa83f700c433841a58bc60b1c0d281fb051e1c5c38e861504d21cca0fdc1fb04ce07bc21b41fb858e07542f1828f03e60a2414d829d034a10ac219862909260e9c30a87970f1a1e8439d878b0f360fd46ee85cd07a212cc329878f10ea166429281fb0ad918a62f1828f035218a439982670f6118a613682690e3918560cc819702d50c9625f83248bc70b1c0d285e30eea185437b825b0f1a07bc3cd878f1c1e0d343cb46158bc60b1c0d281ed0f1a096c3ba41fb885610cc74881f1058e075421c81fb17ce1a041c7855706d60caa2f1c199032e05ac2f681ed0bc517b60cb819902d600642158433002201c4641849303de178e010871d04b61c4a2e2c5c50e2e09843ba45c584aa092438945998f2e1e4c1a3879a8b070704680456d8f2e1e5438b8553873612f2260c427098115260ba8614820f176408345218ae2193227bc5d71c1906460558190800f040c00344f38b9a35e2158c4c30561029600981d5058e029220ec41d06f513062178d7c88c705bc37240618156018221dc0a30c6510de0cc819704aa09b43c6816b0f6108de321864102a608dc2cd4431889e3682199c3330eb910a61e686aa8437086c7464411879e397a1f1c6530c761964156809302fa118c11c8152878f17046c6890b0ddd0eb61228746874f07c42158433175a124a199c6f1069a1d82165c1bf19ed0b1e16381e905950c962ea8ed685970ccc19282c705960e9c1a2c3450fba0d2c38143a7864a0b1c16587050fbe0d243f94345869a0d1c380433383ce0b1a192c333032e0b1c2d081e302b2244419243339c1a0c92197c16503c50c9616381e70dfa0b1c0cb83250faa13040f1815908210c9616382cb06961f1a165c0ad0996369a164c3ef01e20dea163c2c70ed606640cb871104d609443b9816b0ed10b1e0f681ef0de61dc41a68dc90edd0aae26281e2825b05bc73b83d10c9e303c354811702590a6600985150b4e15b4199418782e605c437d41818d021bb20bdc2a7023e2de2097c535048504b62df840681cb03840ce40258b8a1522010c26104da0af200dc3d10979004e096802500260b2c00d837306ea0394165801b00420dd427b80f10aa6008427b82c70596316414c8a2e8043006c0bd80210fd204bc0c38dbf0aa504be00d802500260b2c1b9837501cb08b407a4021803606042c18021025e0e7407287c4825f1c84072c12f01c9060600d81810042061c2a9418180360b2473c83230fa505ee00d82cb06e606041cd817b0b06147438a82950bda096c387418180360b2c1b9843b085210dc2188521073e1fac2c1851d0efa0eb4197417b87320e6c39a40fb874e025634782ce80431a843fa401b81f605ec04a80250036008400986b882f7025432486b70d0605ea097c2c7025d05ee1f087d8825f38ec33f409582f613dc04a8629004a006c0108013025e06040eb412f825e0aac1f7870a85570e7c1f78740825f0fbc3a14095858e2ffc16482cb0722057c2d383c7025e0c9404a83f101f70b241934095804a006c01080130d6216641f0816f058e2ffc2d682c905960e440b2834502be169c1e382ab02ae167c27b87d90f9e1f243ed83f7023e16ec2b084111bbe1f5c37f84f3012a03ea192c3e3004a006c0108013064a0fb40eb432589ee0fb40c0c7d3073e1f620bdc43b085210dc218817b064a1faa0bdc17b0fd20f942f187cc82f710ec2148437086205ec2f6852104ce1d620bdc6c30fda10ec21484370862148414781810efa37cc283817b052a1cfa0bdc17b0b7e0f240708bf10fca0f6c3e646c387da1f3235cc7d30736075a341cbad0d051ade1ce80250036008400986b187c2075a350c399073a1cb2192c3250fd20e7c290469d854e34ec33d4683858e19fe46d82fe8cf71964485462987c20f9439e4599858e0b2c27b8c590e321e7c1cf879907c21e4228bc5350aad13be0b9811f0271127e2b085c10b0d0eb621d8429086e10c412e8520865f0a542f64181804a004c0c0432587c21f32152c5351cf509ce7318e768303052407a416b8a6a08fa096c2a5065e009400982cb064a060413983ad025a03d41ba412d8fa6141c39e82c9059616543ed83f102d604b42b187a2875b09cc0c08599087610a4165851706ea0f8c2918bad11b5060615081810fa60eb416583e506e50eb621d84291cf2148a0c0c2a10fb60a2c3d18563052a17b40c082730a0e364c1e483cb09de1f3a139c2730ef10c9619282a5065e0b2430183ad065509ce21d80250592088410a8d571aea35b41078a1704e6197c33d8d4e875b0f841ed82c90596127c6af8d630c52141c1b88cdd043e1ce43c4877f0f060eb40b54629859600940098628893f009400982cb142e39c432f8639093e18a607a8378893f0dc424f8215043e336a24fc43b004a0b241078273043e339424f8cd68bff16fc36c432f8c52084c73882a5858e346c1648d1f065e18a433f80af194a)) (q (ReplayFast.packedGroup 6 0x100c10680a917460dfc5cf41eb880607040df81b901362f2c5a4837f16822f1a0b4c20b049209840b484010b5e07ac0d1824311c107ae25c85070416096c130811d06760ff420083ff0806165449c89371256240449f85610b7e161c36d863b069236ac40681eb117d14462d584b98c4e12e4288803d0426157457c450197960dfc280455d823a052419d4511841614445a481bf0a02047419d862706da2f2c13182610b4610042d7855d0aae3a3a288c22103862d72105c5e30c4e047419d851117ba082c280836d1796168c20085af0aba155c1bf8547140114462f185cc897312e42888c1e8bc7082c08e833b06d610042f5821f179e2f2c28081170bc517ae08e833b0bd60dc45c645eb823a0cec1b88e671739178e1bf88b0841b2e4410f8bb68417084c08e833b02d216bc0d182430bda189c1b5820b043e085458a8ba717462e5c27c820d002e2e7428d845500762e7c74a83c6841716bc0b481a3048617b408e833b0c4e16541b58213179e2f2c5c68117042e2efc27c820d002e082c22b851b01ce2f1c2a085ea841717b45c68627042616bc0b481a30486085c5df84f90416168c2ad85e28c4f189c5ee82231719189e10f8221176117b62d785ab0b46155c2d781690346090c2d584b9042617345df85e31cb117ae1e3866f1bd9178e1428d828b9b08847338c448b5704741b8833a8abb319c1108bce843b08744d4452997963a7c5c640c984660322291c119037e157228dc40108060be2169c11705a514461108bbe8973086410a8bdc85f311ac17c44838a3a155a208c41104c2096c47d4411915609744e043fb979e087c5d340f5807a03d21f5c46d09290f8e19a8ea0878f0dfc6d442d1976e2f645e38bc516d22f2c5e782d106fe17aa1d8c0330d9d04761e4832b02390e2627484eb07122f2a1d6c40107fe30745198c568713222c5df42918d1a0e220aec037090504761fd82910542047425c83ff07620572148c291079216ac2d1841107590a4625c83fd07fe0f1c1d6829707d623ac1fd825f05210f1e25c83fb07fe0a5415083c7023a097c1f144b987fa0fec5268511097221ea288c3fd03da144225cc3fd07f6293425c81ef0a232a9c12d89e689730ff4201843d96060d2c58944118a2a165a1fdc29d05360eb21f5ca5712dd0ec61ff826107610f8e7378b1a878f2a941e58aac876327b41e589e482bb057449043ad87fa0ffc1c7c38f162e2c341e7898a871f0e3c4c883cb13110e3e1e683d1162104761fe83ff023a294a148c3fd07fe0a421a2c4e909d630ac4458c14866716b42d084c70986155c28d8511046d09161228933073224aa122c39b076108e610c8d990d9507761c781050721047656f8a4c802302d408e874500220a6c14e828f0e6e1d9c3a6890b0cb219443a98327060e0c3470f875a823b047405a81ef0bda097438641d98a66155a0ebc11f0821061e1f0837a823b02d416381d503e6372419940f782b20332008c0f7078e061c08e81dd0bc2007c0118019002237240ec411d8fbe1ebc1a4811d0fe5061e0c38213078e03dc21e8023085600440eb87df06921fcc3ea8e1b07c2383427b85d30a4603d41bd41dd816a1d741a4875483af0f1c0eb83490b99075e1f181870bc2008c00c801f002209740eb41878c4e0a7414d8187075a0f1a0c3c3c7051e1dec1a487811c1e1dda08ece0f0fa903de1a2811d0e021bf407b83eb0e1103de16384b30b7a383c0cc8e1b1c1a2444377859d02aa03dc14086f8823b0b1c259804106961f1c1f587e30b7a047470787aa823b363432983eb0fc6047427b87e0823b06640cb8e0d1222167c2ce815502ae091414087930a521e9207bc11d058e02741fd8199032e061c37d82b90cb2194c4bf863b10ea03dc0ee85250472091437b43e3816a1d721e3c0b50de10eb614482c7055a06640cb80b50bda178c3a487370eaa05f42e083c7023a158c1fd84b90cb2194c4bf861f01ee14941f183ac8c4f02d43a24605816a1d4a2f6c0b50e99178e05a87668b9b02d43aa405d86ce03ac1ba405980ba01622e2c48f091208da219c433029516660c1814a8ae702ac013456d93fe0d1c4f743dd86be39841ee8c548a6f0d2c417438f871e233c29b820c8a631a2435d446f87aa103c0ab8e60844b11bc758401380260892095c013025514ae00985728253004c09444ff80263b52092c013024912ee0098530895b004c29544818026301a226c013090110fe0098e6c8247004c0914437802637ba219c0131c790fd600984ba876b004c6e643a78026361a13ac0131b11009e0098026846f004c21f41a789fe0ed41b441a584461abc3068bee816b06940cb80b5034e33ec11b81f103da031467c84d503a61fda11bc0b5034a069c13a8237074e09b4134871d051e17b43ba43a78032065c008870700e21ccc0338c7a846f02d413a821304c617b43ce41a7816a08dc0d382758492095c12782bd051e1ec211bc0b5034a06640cb80af03e203140e28caf1a6e34d46a28033042a113c0d08b6b1d2d069e0d282c703aa00640cb8011034e17b4109828f00e207cc64784cf089e070c6448c750c8a382a0d5c5d109c102d60cc819702d602d40d3c1a70f1a099c38b41a7851e171205ac0b50492095412781a703da1c720d3c6f5051e1bea05ac249034a065c05a8c9f196232b401d8e931859) (q (ReplayFast.packedGroup 6 0x1b7c33640d781ae0112294ce8514b23672291c8fd049e237228dc3d115b91406295850484eb09d41c941a7834e0dea219c15d08ee0eea1fac48d046d0afe15f837a839b060c05d41bf839a06fc0dc8b44820b04145fa8027062e08da1acc1c30372322a0afc35902bd067e0d181b30137073404d415f8dd20fd20adc43311f609a448c408582be02141d34123813a067a08ec18302b6395c07f80bb023a048a27ec0ff0b3113d645a89cb04a226ba1ffc3ff139511f650188bb0736283a18fc0c1063d111e223847c872300841c8825b04c624221c8c4f505790416082839089f707040e28cf089eb09b413488c689af145476544b98b3e3a9a06ac02700d301a406a837881cf08a4073449d915e27dc13589c488fb1ad423e43b986420ee4195446984da099c4bc445f85da009a219c26d04ce2a7220bc2510e8d037615982370416037463544039d76241212fc9db11560e6c4eb4253914622a412f88b8839334940e48c7e834f069c1bc41bd9afe06f412988fc837b06f44444401861e12921c8c36307210ffe454839b138d0ff61b283f087f715e42ba85c4867711b402d833a856b114422a8e411a610a0614085750569058e099816306f1048e04f812287e716b42d0855681db03b401343b58b4e0ed21f1c3d112e50ed6252820a875b2d6448b40e181c221421d0c3110c6506962ec81a48713173c098420d841a20920dbc09b036d07766d781dc86bb0d2455042b58af208da0c9c2b5032636f20dec1bd04b229c2105c53d0a7208da04cc09904150d162518048847313ac11c433b836e04941d38044866b169c2ce8554863f0434022414f823e15840a7431581060112168c21f044634a2167c12b00850b062d285b10aad089626e8cbe843b128c19040e9806203a474241f982520c5404241bd84a209ac54140a5814a078a064c2190191016e02d8057008906ee1a38810805f00bc18f4003807a000a0d2c5350aa90166299855a805700ac02c4193805608920b6c02b08650136015804c82d300ac2b24163805613ea099c02b09e904c60158eda823b00ac2d94101805611a206ec02b09f9035601580d4819700ac53240c18056363a04dc02b0ead023e01583b4811b00ac35940038056000a034c02b0195012601585b6808b00ac0b640438976155a015c403023a0cec01580450086012401a80691682064c0468b8d06da374c168865f02ba18e40fc8bba811b064c5ec404983262da2021c04502d239c4022804300720b3c32f863906a6100c015804916822eec1688bd916d207440ea815c8087011401c808d1ba619a4316804302d2023c5c48e0b17b9023e0228039011a374c334862d02d2047419d836b16f6382c5e5408d8086047419d8c7306d6315a021ce390086023c1d6404388020ffc046804316de023e022845100720b5432f864702d213ac10e80c102c609647344043808a114401c82d50cca010c06184e903490236022845100720b54334862d0d462eec022845100720b5433186370cd2181c32f86470cd618e42838403005601245a080dd02d20ff420083f3093a01ec2f28d9b03a21b5c154856309a2135c047808d03aa024c0998131069a0d2c0ae8b1f02020b041bc8b3d05c2222c5f240498086011401c809b128a198c31b8049037a01142238bbb066a2f62024c0450072026c4a286630c6e111c02481bb18e6304419ac4d51b3506ee04d8049008a00e44a286630c6e111c02181bb066a11ec2a18c611b36302a19ac0450072026c4a286610bce111c19a816908fa39a426a84eb0759010e021865d0089010e1a286690c22010c022803902d2047419d8bdd06d62f2c0e78bce868b05a40228043071239a42a083fd08020c745e742c1808a141c33286af0cbe191c0dd8c491116305c1ae821c8087010c02241bb81ba38da0c9c3fb008905760298e2a808b0114618411583e221c206cce0b00661ab202ac42f084e1252022c0d9008a168c1fe84010b5e100c02a8b1f125e0e742ab8b2680ab01146228345005605a408a8c2300aa146c04d84450a86142c36485e707c6135461f411581b2301461f8169008a31141a28193089612742a382c10a161b1c366861b0d260b641d040d981b2168c02285af0aad03661fe840101b20d1c1a4893b03e2221404c8dd881b310042018244808b2dd4618811d06760dac6158403005603645a08c2306fe10041fe8371173a00c40228169022e073c49c892b0c160d24300808c81b330c408e833b06e22e740b4809b00920cd42a5815d1789011603d8c04805700ac2ae404382d23a62015c0430056070c0b480d902323a64622802b038605a474c84531d0206ec022845e81b300ac0e181691d3230c2021c02b038605a474c8c31023a0cec1b5802b038600b40b485ab1d3205a46158043173a17ec30681ce8087010c035845e8057047419d802b171a0dc45a48bcf02d22f741c48547097100ae5a48bcf023a0cec06e802b06d6222c08a8bdc80572d245e78119178a00ac06e8169179614a40618e070a46182420b850101b1165631285e71d4515765a783fb169104565df8b8d178a045410e4511884e124a25cce8717890fee0b48e70837700b40dd85f8843b114410e420d86922712105c811101a0e6440a41eb8016393a0b4c51107f612e42d5811d067612e41b58169041607ac280821f0802) (ReplayFast.packedGroup 6 0xdfc11c4013891e004a237c3d506be11bc20785a717d51aee54d898515e6082457f441983e21062347cd2509aa349a185c07d06150ad615a8dc2888b07c422243f1837234f21bdc3f106f511166e286108887110c696844b1a5d110e2248445088634c21f1c3cf07a22812079c15d01e50d8e1f1897a84f709ec2314275803a0d8c13a41dd919e07722d8c68f156a0d342d845018016005c17444ed89da223a1ccc2bd109a0e6442443fd87e20ff428042f985f20bfa01ac03513011ae66f58a74859f12ec2ad8489059d0f7e173860a86cf0f7c1b340598bae016235bc01103e21f022ddc01103e21d822a6c5bb0a990cee0cb833a8a870a742a1414f879e053a1fbc17307ed06be0d7847687430e84174c2e90d551ad607780eb004d1ace6ed886088c310bc29c8c6a806b00d423046b19142265c1358992815336f405481e28d071a0c55440ab8682017c0554629814e11362268632819f033c31446ad857a29241ce88ca8d57029c1a143a1804e029c1d0468f8d1e21aa1bdc37306f60da2347c68f10d10dee6eb837a8d47259440d834d12cd1a8650a8a0d07a2258219fcccb1cce3372055c33f067a02ac756468f868e0d3443145eb95fe2bec1a38ae88bab209c4ed834d13b916c61a58ab2837706ec497834b128d15ce25986208137026c02440a7814e15ca266cd7b15b1026e04d84cc8aeb0594305451f948a290c1a688428a2734a47388d6c89c339946c280ac894709a444e425f8aea2adc136825e8917242c4e2448589f205aa241ccab1ce2330217ac2f50d1d10264d789a1049622d21c6c31b004d02160b2808486cf0d9c39541e983d2017a1c5c5130a3e08da06ec379071a0e2a002c0dd000a0dbe2ea83d909c103760f785fb060a00161b78491000a176c0f780dc86df00142ed840907c207bc49342f585ea099c2f542f5900a09a440a425f8aea23fa106c1ef0da106fe68182191a31026604c8221043231f204ccc91042a321a002c1ef0132001449384df01bb1c9c2418390800b07c400880dd0916121426f82cf041a02640f782f5037e097c002836e837f07c4008848b090a137c16781ef037e0dbe19387270a6a0d1217ac5330aae0dc41b78323061e0bd2106c4dd09be07bc0f8801101ba122c24282cf064e128c1898131041a091e2d882471d150b2e28e8390841b14742ab83790a6628cc11740dd813207bc2fd4099892207bc493832b03d20bfc02f84870922123426e84df03de07c400883c908061b4404580dd064e0c3c04c831d041902660f786d103d2022c20181f10596091404c420d897a083234ec3f308ae32fa324c27b02e9064e05481930555132e0808236815b132c05644838a6a120a0e4c1c9038a1922056c0ad03c51a3e3fd883304d620921c5c37906f60e2c710420b841608fa04ac0950749124e22b849281e7017c17f40ed81e603b2324c1c3193516ae1f6837a895716ac4e542478956091a2d8c6490b62231c12788c48b63099c12a8a2a86b316ac2d8890485970d64165405b80b638aa0fece2b002e07f232ec34711bd14ee6c28b6d1d8d06c632e80211232098c4644109811606c402f81b3021214ea32ec65d13bd0b2e1658c7e841f034c1074689889a0cf21d9c37907660dea126c41d04990ede1958327076e0872341c86106962a8233fcd1709aa3452338c2e70cdf0c3c11b4245869209120a1c1470286011213bc1bb069a09da306c4f513620d1c30642c98a3a0b221dac5ad0769035e2118e0281a7034c06b466d8eca1c34135874c8403175c1004247914a091c4544599824e1662333c27d02860a8a2ccc3df0b3119764ce8265115512ae13084aa8c9b21343ff839b1091128653188d30736296a137c4a11196099c51b424d86f20dec13783b304991926130825b04922362313c8ff120e0d1c48245098a1223322aec55907e6189a250c26104b623f21a2c4a1068910f62ae843c8acb1134220455d90f221f41a48b0488bb278c4f4834b105110464188a55108e0d1c42643918aba10442b28a3484a70e44129845d04d631c222ec45d139d06de09881b68c8b0d1c47f839b155d034606880f4819f033c71a41bb902606ec405463d90122494300c34d1245074e5278845069a29320c7c18f116e18044e6418f83a6063a316c42d084a1252314cbfb0839111e73989d28837106c223462785f6110210dcd171ae635445e9821a887b10f443d461b9b460b82308ce5d15ad144621785108c1b22bc4d68251138914de44189828a47148c75944159ace39c46914337905610544158537066d182e22683428c1327a4414834d13cd18061358a108bf7056c75a45f9801e1eb22f6ce711ad105ee0b9817a88670bec219405d87be0172260c435098105d60ba86e687770bec1dd445183e2004204dc1a301350fde1e7869c86a311441a8417b87ee05ea1cac021072910fe626843e8bd709b443641af9b2e06bc28143b987720c9a2f2c3270642178e1ed832a8b6716cc52045cd845e0a8a291cdad0a4516de12589aa8b672b7456d897d121a2b54070c16f01c116c61308a3a8b5f16ac4828a3b04c2272a2d5c5ab04ba096c45a45ab91a2099c4d0456584ce2322201c4030ac9169609689588b4709ac4a9457584d2099c49944038806099c1368ac88acb272c506826b11691576208899c895b31342564543851a))))) (q (q (q (ReplayFast.packedGroup 6 0x167c29e89431c5e15ac30f84b112660d0418380cd0852100a042c1f1009a063c037806d016e02e402582331bf21964328865300ee09a413380230da2094c098809b127a172c04281991285021632583f905521b442b58db303ea02ac04283070852387c201867d12a102ae3688023008a090404185250156187c258825e813714fc6cb810b087e07d402286d5023604944a18123113901de037806d016e02e402682330262094c0f8818f0da2008c03b88a9013622c429f8d97021610fc0fa80450daa046c09288b3111a048e2b58df91cc609e204dc1e7009a01dc45c852707f207c40c785c3115202dc02581a30262094c36882030d6238bc21183df115e04fc6d5829f0c7622343298df880ef01bc03680b7009a012c11982a9034604c412981f1031e1b440118239139e170c0f382030d6238bc02f8423085a11d41ef89c5013a36ac31f868b119e271c1ce852701fa0e1409183530abe158c2b5809b13a2272414f85d3025201dc4a9840307922d2a11cc17904d607c4026818f0b9602dc02581a30262094c36881e704061ac4717842307be27dc6d5863b0ca60ae2119c239046626fc4da826b114d08e611882338512094a118c23104ce09b4547423191f209a447641f986220c9a0ccc1f9124d022e14d897880970134493804b00de01343688253000e01b4098802703e2063c1938e250622100c1a3825e8097013412982890116012c50a89bf03ce273c0f8818f0b7a22e40bc82b90ca61b4423b8a0107f2094c35884b310ea149411f81f504e60a6c4b0404b80de01343688253000e01b40988027011611dc0f8818f016e170c0cc88a9138e27441fc852703ce0a2435889b5055a12cc2b186210d1a0e141c3823305ae1d3c3a586d1046212a4253892711aa271409182d9009618c40fc842106aa2722119c5630b8621d436086db09b615142c2419983e201340c785c30da2022c23b826b11620fe4293813f9176094c0f8818f03ce0a2435888a7096621d43298df905362232098c0b50cd9022e026829d04a50136045804c81ab07c4313408b832e066405a870d0e9a05ac20b404d800206a411980011bc60f6412381310b7201bc03680b9016e0134013838903ce022c2ac8507145209c41e483710a1e0bf402f816b041e09f41458ac5027e035417382b1025503561e481f1047203541ed8de484730d6411c8645083108e60f8826704b6142206ac1f107fe11f425582b90caa035435f839b093e22ca09fc1f1161e12ac19f801f097a0bac709813e84670cac00f420384061182064c0c91bc908b62ec8516843b0d3440f41b79bc60f640db41c7885e10b41f3840f07ae15f2035c085076a090a016c2fb00e900a66a98d0d005234e40dc8e66805300a46ad8d0d1aa6285c32f8639043a32d2014c0291ab200b426a8d5a805b00a46ac8d0d00d63244016805f1aa901ae0148d591a1a07142248e2f08b632d453486250bce11fc2a58d56805b11240e38595082500a665a815d192234340168d5b0052017c6aa81c3166618ac2fe806b1aad00a66ad81d50052351a10ec1d503a2351a10dcbf704ea117a0efc1df0675069e2c7858b0266132a0a8c1f100ea0012086c4bf05ca0bf419e8bf5091a121c337410782a202c409d41058a96151c69740f7820a0b9434080f70685041617285a10b5a2ea206ac56d13f9025e17c83048003025c00082fb16820eec1788073007a07c424b819b08ae015476181d90bb2084412340978002079c21940018002025c06a40c983e208f41338da4812f00040648535012d03260f3815d01920fcc22085ef017239d4000860503e2155c2e785d90a46007c11f82030536089c08285c50c21041615f84a481b3147449340c98002032406ac1ed124d032600081ed0a3a007a04bc1ed0a4501a6626823f09f208da011c2af05661b4200fc26f138622b412e899e80030c9c01185e3012e01b400f8003000202e405b81f1019201a408984af0642011400e810d03e2044c2888e17083a115c70282291bee082a034c0c90046178c00f8097134a000c00080b9016e123c2448069003a0c5c041812b063e16ac06781a70502041c2e640698172008c2f1809700da007c0378003016e1a6410e8027011a01a2064c0230bc6025c036801f00de0354064401f8872007c190409783e2025a06ac48f09120412064c8cf03da1b42001c0d505660abc368851d058100060f3815d0006084c057822d044e0cac1b68000812f29e4316832080030ad410d80d91ce20b3432f86690cca19ac32386850c0e1abc11c800119ea33dc679809719dd0006000824b0192341a000cd0519fe328c11980011d2d092e27485470a1508e62898cfd1a3a0f1c69040d981b2120c6a08d4d1a3206e459a40d981b2352c5558cbb166a344a06cc5470496036465c8cb7047232ca06cc0d9076201ec2748d488497151c6818d110472343a10dc24b1ae635ac2a3821a849739c46988d271952342c275854711d1000e05c80b701aa000c0a4832a81ab0abc1598246804702dc0f88e65068623540ae84670986196c037806d01aa115c60d851d0b5a12b40118027016a1c343a3824b0e89008e011812a81ab02dc1a1806f017201b42da81f10aba031406a46c39132252c13988f48d3b283c4dd895d04e709cc485465b816e0d0c0f8869d092d0dfe32d8de68473) (ReplayFast.packedGroup 6 0x3ae1c68628814f12fc07580ef014e1aac22c819105e60c6c35a419185ee001206dc127097e06441af87b90782169c2ce831b01b61ad4177852b06720dda05bc0b715aa0f34180416f80ee0b84655410d821a28340b785df1c1a27aa0b7c195021a2834146867d02dd06564f58235021b0a3420283170d4228544b089eb063a273c0b7810d032a282218ec1ed10660d340f78a10862f385c4f5428d934a27aa11ac5e1141904360f88833041212f41a480b113be27dc1fb810d1401065650681f1106612f41a489df13ee12fc186833d05ca0c720b7c9df02de284450a819512c106ae46b8e1e832b273c48586590c2e22e40b9819510660d2c4f589f701ee11e45008a0901fa0f3c083817a832b38944f5416f9422273c50686a1069a20cc25e8e6b063a0d1c09889f681771aa40ba86510c2e05bc0ce811f1c3e043c1988152806306ac492831f12460a3405d8b29062e23f4494821d121a08d448586550d7e196430b8653069a20242de8131123e0c84478856304e636e42c48dfd0b0e134401881950a5a0aa2190c289062e007a05dc31f124606ac11a831f035618f40c180a3017503060608070817702ec011890c862f07b418b831f9b920a344948e1b043a23f448586550d7e0c7c0d589250b7a0a9400f85070b0e158c14488f0863f0c7c1e48a61124d0c7e1e48ec4862b14cc1ee428d851a0c544934317835618f218ac1ed035624944048a510c010a3618a828d11e10c56150851504ea248414e8315052e23f218ac8cb043a06ac4928df90ca6192c20f8e5b11b90c06150821c835707bc137890c82bf057c0d542f990ae29fc1a68a8085e316dc4cf42eb864610f2174c1d51c5d0b9e1118221199d05a615c8de702d10a9649382a50a450b8610c8ca085b7121c1fa42d9804600442808070808b02040418044859b32147338c94858717041de849e8583026c4394073861e1a22038c07100e509de03b8576837709dc0dd427f8282051402241bd9cea102c1b58d911b9224440de41fd87aa07f2080cdd5020109d62e7852082d3171c2e08b3a8093012413f8168844f089c5a84077844201da06bc27501ad08de2a78233046d0afe0e8872918ed0a7e35c84f4843f15bc14f421d843e0b040f7898d0586262c15f821c858325bc1358892857f087c44981ed04d625ba009c423084a004a10fc2c1057e0b3416c821e858325bc160889285b30b644c3898f064a25f216cc1f1103e0d24166c98b0587224c6e4896f0583099c4ab42bf83da207a10fc34d1319067e2aa83350a6a067a0e8c21f03a108ae146822b0a850ace22b8101092905de0ea82c7086d01060208176856301042a642af808230e2154c04110e90a7e020861c82a701040a94281808217ca13ec0410bed09e6020862084eb16442c68048846f115c099823683fb11bc2cf859d03f909c62eb81d884df249c291853505b5092e14a81f2848303b4067822e847b07c453b81f104ce093c473423b804600fa019c4fb006508e611c81b9038a32ba11ccca70382327a013cccd00723452001c003004d069e00181a6836f000c0db41df8006077a107c003041d050e00181428467000c1a241638006058a10ac003067500ae001802a82db000c0b64169800605a2099c0030265040600181008183000c060408f8006023a046c003011901260018048808b000c02240f581ea38240118ec28417000c2e88571020107f6730835f1d790746110802c819307c40644115822a184209dc5331cc103a6338844c81870f3c2b0811f02e6196432a86170ca21afc277813b1c3a0ebc6f880c301d1072e085830d1d5105de1568572820b04141df407d858601f41c040cd819a05dc27641c383e20014248807480b72ecc02d41b580a619cc01189b2834b07c445b419985fe125a038c02300e1065e05a870c821b1144086411b8a722ff200cc019023504fe01182fe8263008c34f405780ae06d2094c023039904960008074824707f42fa411b80160ba2085c30d0875034e1838e1e819b05bc0b88173100902e61a38a72816f2b741e58ad48137008c0f681f1121e026c54a40ab8a3a069204dc26713a9022e28c848f0ab1021648a8807069a245a01dca99069a2a6a019c3f11a2900b66708cd11cce00cc674802d038631e2019ccd119c20714733402d99a200040168033065a338422a803b19c639940ae82d50c363352019cce11682338c22a803b05aa197c33486630cd6181c31b8ceb010a33541708ceb19c2115464e8cd91b360d2c019408599c200ec22a82d50cbe18e40ae81d519b2074464e4077842a00a2036cdf70226082a031c5a312c101360118e568097008c182403380663a5a013c19701a608ec18a8026804707b402686d104a6012c0d1823300ee008c031826d00da097c0f38a1f00be36ac32188cf158203f4045806f82de31ba031c07703e201340c78023121211ec02085c30e3e1c6c05b804b04660aa40d1813104a61b4403181e7040622f4717805f0966108c22d83df04be233c6d589010c7e18ec32085270c6a1b042cd81cb09b6158c2b485670861008e026807704d2099c011889d0536094a036c0b700da012c75582dd0685008e03b8269009a099c037806d016e02e401186d103e2063c1298131009608cc04d893d07f2172c1548df90cb2194c3288085004e0e9c21f83010a4a)) (q (ReplayFast.packedGroup 6 0x2c2358492801f137c0f8801109ba04cc00782db08ae001400b800b1c1a0bec03981ef06560f2436882f50806233c12284bd0692097c4e24017801e07bc137400f81e2002e0e1800f051e002c026800f050a0aec14b81ed0aa2115c02484950566005c080405d87b60172024c00f03da00442a785510091013601882f104c209545164049814e08cc193401787b603ac02e400f80161474123400b8a9e002c007848918d6313427c85c50a3a005c0f9804900be04fa024c04d0485005e2a78c6b09f2005c121815702ca0a1410740178a9e0a14091400f8a3a153c22b83eb0486040c0b58551044a0122005c54f08ae005c007800b07d60cbc121400f82ee0784242400b802e1224034854f00160234050800f047e365c02b81e10c66025a007c1e50aa2115c2a781d5058e1224047806909f208a42e2817700922d8c08a800f003a372c151806b028e077a046c489064e01a60ea82c70a9e154422b823704660784034401783aa0b1c092801707f6023200bc1e703aa0b1c22b801706ae066c0508e65076e0236094808c802f115c2a781d5058e0494244808f0aa2079405681e11db214ec0468133002e14ac1b48ed909122db402b851d038e0a8c0a18374815b04942a781d5058e12240f38551025604a405682ab046605640b2812701520bfa093c54f037a0e4c1b582ea824b115c092822507d612540f3846b03c602b40ac8e75024d023e2868177011d027e2b085c102f2047c1e78185041206bc04f8138835f061471483ab113d069647d827311dd06562ee86ec82bb06bc6c8414b8bb20652085c5d90085037e44784a31119028606f812505f602846e4800103e6399422e40df824a0bec0508dc9000207cc732803104ce1a0a050c03100021824050825505f1028600084cd087a0bec73281f30c1200c40ae8011014209b443f40a1891e14d4116823f025e13e42ba401b8142282c00d810d01be0e7c45b40df916e028450580df1426085c085801b021a1d8c3af82651346192414189bc8217063c00dc14b139a006c14a895e8037028400d8337021605cc50380df1426158450583d10b7e034c37085870a0e052c4e6801b0142175419b85d9021616ec05383f30bde10020a5c10b01be284c00d80a1066e26940b9895f140e04c6069867a825313141f984c90255037e05080df003616ec4f4816d0ba9042e050810a81bf037c45b410b8036182206fc18f05260e52050c16713d1006e00d8218813f037c36e852880370284711809f12be282c098810b0036284a085ca0b0262027c4af82b7097a0f34503810b031d02861e480a1141604c425e40a187c227a204fc9e90b760fbc04f812913b9027e0c18161013e028435a814a826306941cf810d175a282c15b81a504ba26c44d1853508ca04c4509421983da2732098c13107a2085e4f489a512bd04c64ee84bd073627fc20281311bca269405d832a835b14bc282400b801600540d684ac841732047388c9283f7071408641cb889e32320e3c27f03d5070657e826b153506ae0f883ac81d303a430541a787ae3b12051c5330a3a17642ab40298052088405141958976156a0c8c2650219057e01e82d881cb133c0af8e0f066e05cc0728a05069a20b2072c15f052e057c70780e5099e0cdc14789a51c1e25740b98a0f07c62684193811f060e387c34d86191cbe22d2072c15f134a0d3440c8e17106a0c9c1838e1f0d361864147882301ca1fea0afc1911c2e057a0c8c8d7069a26942678167066e272c4ae8173140a061470b8a0e830b242c34b8e1e82e70f6c719415f934a2094193815f09ee1fec135810c82bf0c1c412881902e6133c19b830d02be20b20b6c3ed0532135a0afc825103220d470f837f0d3502ee1e481f103da05b44af81a5139a0a9c1f68a131216196425e839b07b627744ff8a070176057a0b6c34707da17240f68ac5015e0f241ed816d02be06440c28953111a154c4ad419193a211f425e418583da2b141ed83c9030a0ffc4e484070d4a1a540d5418587b60f246ee84bd0cb2194419383071c3e22cc1cd89fa82bf07b409889f912b227c40af81718cb2034e193865101a505b64f0895513b2270408f8b65113e377432c86170ca213bc0fd8e1e82bf27e42458958824f0bfc43941158af21292009c42b0025042e28a827481cf08ac0734019802e0062083c42f07f901b6062806c81e3054424b40eb8b3a071a06dc457034d02de0b88106814f022c16740a38432088c663409b813607140e08cc4813733340dc8cd2805300b410b802880bb38cc439402b853a00ac1e4805d061a042c0e584b70b52131c1af83c505ee03fa02ec1f10792101404d85eb07a214dc07884fc8057017401581ed1526243414e825d148100ae015851b12f900ae02e87b3080a045405180b70792049c06d831b005611042d48367014d00ae1e48405022a02dc02e80a301b61ecc01540db8c6616a42c9402b8306049c015811506361ad42cc40a7830605b4171405d816e101408a83c9099a01742b884bf1c8e029c18c80110716082c0af40a78ba2165a02ec405016e0f2456e83d1043a045400884cd01b6049c25f80a700ba0644075405d822a004426680db014e049c25f805d01d70d0c0ac814a80bb108c00880db014e225c179800500ba049c6db80eb001a1af40b68473030a00c453e82511525) (q (ReplayFast.packedGroup 6 0x40724073801e01ca021c00f008504ee000824a81d3003c07440cd8002033209cc0010731041e0078106826f00042d840a7801e029a09ac00f074104ce00086b2825f0004351412d8002147a095c00103a504a600081ba81db003c076412780020bd2092c00108b9048e000843c823f0004208411d8002193208ac0010bf1044e0008608822300044d9410f801e0cca084c00f0b89040e00081f68203003c27f40ff800237a207cc00f090103ce000887e81e3000444040eb800207ca073c00103190386000881281bf000441f40db8002214a06ac00110810326000883c818f000442440c58002213205dc0010ffd02e60008820816b000442a40b18002200a057c001106d02b6000880a814b000440b40a38002217a04fc001100d0276000883881270004443408f8002213a046c00110b1022600087fc810f000441d407f8002211203ec001102101d6000880c80e3000440a406f80022172035c001103901a600087f880c3000442d405d8002201202bc00110c9012e0008860808f000443740238002212a00bc001101d00460008866801f0004008400799ce330c09a8d76800307b4000800f04a6091c011813e8003017400780070352005c00081f10912395c0f380610096008c09781ff008e233c0d1805703ea0734037806b00361a741a389f913721694034406f81aa01bc0388971157204b4544407183e20d1c0388977025a2a32037cab315962a2c4ba8abd143a39dc07e806f0c9d01ae13380690d8607c46ee86530c760d1c6d588c280d3225449a827311e5018603481e70912005c0f8829f036601ac030808d0c1a099c127865d0479018600580011cae0e5c03081f9048101ae05a8747032e09443a64069802e0324291804b8c2a012c24780230ac9012e0f38202800f003c493804b002e000420181f1031e0d1c36881e701fe395c062829b065602ec12f8e1301e600041218061000e16b4076823b0741017614e82530b9e091c29a85570016156a007c0011cae005c2fd87270722011c0ff81f505360a74007805d04ce01a202eca9912da2a7c0968a86802f062400b840a80b7097c24e401780ba00040c481e701fe016c16e8303175a005c1f08dcf07aa0f942d9401787c201740f38001031203fc084829d0536016c75c81ed13a625f41ea8017039101765d681ed0da2377c2cf80011cae090a015c02b04e1016600080748057002c02c400980120cac01581ed00ba1332015c02b00ba1334004832a80572a6c48b802b011e2bfc14e83908057000402e86b7023a01f2004c05d00d62bfc0048001122e00ac54d808f07de01f60c18444805707b4004c05d099a017457b887702fe01ac57f83c900562bcc1f7898500122a6c35d8185010e227c161849b08960d246ce86750611002602e806b15fe21dc1f7898500562bcc08f8af702fe16fc1e481e514460024156809300fa387c714814f043e15240a6844b09d2031c1c18d9d0a620d6a03ec17f0d361a5430c827d0d4a04dc0ba810f122d00260358aff10ee0fbc4c280b10112021c02e8af7069200ac579811f02fe288c156800902ea01f41408613122e017457b802b15e62d641cd81d715de028c522407d80ba2bdc1f7898500d62bfc43b817f0692021c04480b1144600240ba8111122d0026156802b15e60fbc4c2811f00ba2bdc0358aff0b7e0f243df87c30d4a1a9c31d869505021afc70f8e29018e002407c8916801301f400485890cee01fc18484b503b501ae1f68ad880bb027402e8a9b1c36027a02ec06b1d8a0f8456c402b8056017404ec67d15fd017602e809d1536027e0478916813b00ac1ea818b1c6201aa02ece1b005700ac02e8af6805721dc0f68a9b013a2bfc6e7802a813b21dc48b808f0d6e000408e82df03060004222402b83da2a6c04f8af7097a00ac04e8a44813f245c57b81ab07360c54577409d84ba245a02ec0af00ba17c2047c1790b820ae432c86170d522614047809d15ee05d41e881170279027604782b70afe1aec1ea8ec50381023e0478ad904d613dc57e408f82f2170415c86550d7e1964354898515ee118c0ba8afd07362bbc0478af30276027c04e84cd0002395a04fc2c11cae21ca04ec09d02f217042bf82b70572196430b89850d7611e457b83d1147e0f6c6ff8a90813b0cb40bc85c1057219643288985013a2bdc1a784790cf22bcc3438e1f1c3206ba04ec1790b820ae432a86bf0cb21aa44c2846302ea2bf41cd8aef0a66023c579830d1cc20d7c1b0408f8d5205d4328861702f20a9c08f819d013e043c0588152811b0a7c0f8860d01aa08f412a80b880e307c456783471595012e02585fa8047000416e8e57025d000601180010ab201c2007c00f112101c60f680708047008c6dd807100460b2a038c0230bf501b6248836e80c7037c234806280d737d40c5806b081a2bfa035caf30bbe01ac6d8898480d72bf4035828f148901ae070891680d326dc4f0827312a9017e429884d0796212a00ec4530395003600e800d0149013642f882704ce201a024c2010a6a002c73d401794422b445498ad315ba2b5404e83f6801f069448d400b8016000400b400b8022005c024800f0016115c0508c1b0226036c19540498016115c0738049001e002c1478e048093003c005845700da1b4200bc017001e002c0cc4015802a00340384017801e) (ReplayFast.packedGroup 6 0x941ea8a61054615ec6e380311ca20c4c23c85e4804b00946e48022804b0094011c0230251009601282890161009601680a5000a01a4012805d1216038404484b3004e01c40d38030805b00c433e8499025100960188025014a038433e807d1c220d1c05640258062009403e800500d20f5c530805d1216009403e83d71d8a01c40708e11015a12c401380b10af6371c72883130bc9009e32980e10b7a0aa42938074804b10140188e110251008e0b98030800b269401840018002009406a400180020014011814a800b001433e81750b8236340134023800a008c0d1867d02ea00b432b868b02e203641eb8ec5057a383448881fd0b3a05540c58c51078500b6000818c804f000404740259b920012011ce1b000b000400240079bc6002c2f74005800a385c0364005800a047c0368007011e05fc0ba8023004a19640b989a50346034c06c402582d20352011c17500da008c4d281a28047001c00280d5023e04b41e88013037612f2002c11f025a0a1414b8295033a05d40d18023057a004c002402382ae054c003827b0319001e0c48001800e0004193806c8003000415e80230bb2001c08f812d00da0c3c0534023800e01b44d2800700460d34036812d023e05cc52e8001057a04f4533803901a9001e003802380020af40128001057a009c036811f027a05cc06d8023005a176406a89a5007304c4097402d8002009c06282bd00da047c00980c702e6008c09e80db0176047407e808b014e10d418780e906820c8c04880af07de0ab42ff812e80273b44340801301f1009e00082bd025a009627b807e8003009c03f80270002150470780fe8003009c096811f00023afc064825901750006013806d023e05cc01180c500020f344d2812e800301b40008603060e009c2a08139023e05cc01180c5004a1a9434a812101be0a1c25e80d4804b0094150812e8003009c036811f02e6008c06d85610002031c2938541027203142e189a5097a04bc06a80d3008207940574027800e02ec003834d04da2682003c167000e372406a4007804e0d2c5208a4701ee1ab45208027057a19f45298e1b043a0adc1a58a4701ee292448586570da6196432885270ca605f41538269005a06bc52582a307aa330c73f800701660344166402d89aa134415840279c360d2c33e80271d8a0f2427b803114a6291c10e80f71216292432c80fd0c2e02dc0bd83d51495009e27b8a40803b156400e8105004e084c014814300b613540a68379030e033c6d78ebf01e1009e17e82d7003a04142ac82bd045e009c6898cc90cfe045c0cb4027804e00e40168ccf09aa106c1a84039804e110c01c82d50cca1a440328d291a62045c26a83a503860532032c03905aa19842f386650d221abc317850b00ca1394273868f09aa134c26c82d3022e2f5413c80bf05220e92013c4431a4a34546668d2f004e0b4c7348117012a03ec05e84e306fa101420e80f28343233c108405b999a088c69740379b9203aa00ec01d03a200dc2a3854b1ce235c201bc1d1006e07142a28e991ad900de0e885ec803b07442ac801d03f617b200ec01d03a215640fd805a803b045c01b81d10ab20af4117801d034239c4311862b0d0e183c34981cf074a0df40fd8d6f1aca28cc1d483b31ac20c2c65e415982b209540cb4005837600120e1c37d019d03962c18cec8127039400d406584462b942a2806480cf019c04940bb91a202ec1a6818c838339dc6fd81f50b0100160028188837b0d34004405f9c2203aa002c00500bd00ee002803a801300140044085800a0212050c0050141006e002801a82d300140b4413b800a04ea09bc005026d04ce0028132825f0014097412d800a04b2094c00502510496002812480ab001402a4123800a048a08fc005023d06ee00284a0831f00140c74113800a044a0d5c00509e50696002893a81e7001407940f1800a03c2075c00501d5038600280e0834700144b3419d800a28c20cdc00511ed066600288c2832f00144a64195800a251a049c0050125023e002808e831b0014469418b800a296a0c4c00514c5060e00288e68303001444d4179800a2b0a0bbc005144d0186002806082eb0014535416d800a1cba0b5c0051435058e002873082bf001459c4159800a2a120abc0050f09054e002878682a30014483414f800a2afa0a6c0051631052e0028a4e828f00144a7412b800a2b3a06cc00514bd01b6002812a80b739c466f400583de03642f08151000a01b402d414383a20b9c69840d983de09bc0f784468183039c060405b824e100c1a4805a8007039c001407583fa01d2025c2130bd2026200fc01f1526012c553835d000a04ca00fc01f01b20a9206ac0d5057a051c46340d5828628f406a834d147613dc51b41438296176c0a1414b947628d406a8349069a28e40028a3c828f09b44cd41439c1a28da035c06b12ea0d241a6896d12e200144bb4073884a01ca083c427020d01ce21a807281470b440e88cca807700ec051405f94d61e143c389670c9228c200ac1dd019d00160028181032a017c19282fd03d212e4368892704a608fc11480ce800b017c19284bf000a045400a82fb09be002c2788163049a233c106405f897e057c0024045864e01141dc40018002017a042c00101090136000804c801f003c10d413f801e052a085c00f021504f6007816c81cb)))) (q (q (ReplayFast.packedGroup 5 0x4ec15a8015020203bc1b981e3042a1b7c03c809902de00bc01240078042005400583f3000e000c247800d01d60a3c14b85d902160764252800f03d6025a006c01505fe008400583f30006122400c81d91d920bb42e7802b086a00346c8836d0656048a006c1e5000e14ec11381e3001a05840768d9e8057002c00c83f30912123c084815d0a76078c0b28c5a803300540f282ff0042002c1f98007000612242478dbd01520d0427080190a6a0e24007810900560cac188836d01da039c0d68667019500ae01582c5020e046c103402b86e6140c1b2838f04ee00c410581190829003e21a8401001d008600a80070016123c6e485d7009200ac075804305fe13840c9400f86320dea001c00f005a0054005829d00420a3c14d803f05fe000c01580dc8007005417f80eb00160fcc2448dbd015218cc0f184e100320124001400f801600b400a828f01d600fc14d83f30042122424782ff064e00e4015853305da003c0738081010600340658ed8807336f405480e9040a04d2016c02d0016005400082bf01460464018402d802a002c17f802100020afc0518119005a04a417280ce805b37240248246802b002c17d80a1005a00e400a80208073269407a402d805a00f4247800b05f6028401c81b50222014402782c909ee0a3c07580e701820aac022403980e6399408580ea805b0454005802101420bec06784c10341003600680ea805323941a68182803f006c0ac826d04ae060a009c28f0001004600f80390026017c0088039003e0e6c1a6814e802700a4016805d002600ea01cc011003e00a4016803b026e004c02b839b0009004600f8029005a004401d813d0265004600f81ab005a0104562805b06c6101c3528695026e01ac032834d008e00e40084065805a04dc020806b003e06ac562805b06c6101c3528695025605e401cce1f060e00e202fc34d02a10176016813680b700b400f813700be04ca00fc02d007600b409b802d0b5e00b414f8ebf00521474087801f003207e407680cf004101064d2801e80730d040754029831e00a41a68126805300b4564802904da2412016c167003d00a604989c2804f0d3400d402580ee06fa011c423085a11b42388475027e035a010c22f0052000200bc00100420642002c031004e001427b807c800b0014034802500ba008c00b802d02620292016c405004e04f40424027804a03fc0128027053a0292013c07100ba0014011801700d2030c4854025804a008c00b800500d20f341e7807d0cfa0292012c28501620a3c000800500d20a5c0528023002e15ac07080d30c9e1b846d98de11be2040c283822d00e1008e0118005005a) (q (ReplayFast.packedGroup 4 0x2792007c011021a09ac0074035800606a200dc29d052e003c000825d0021001e0f28006801f006c002800f1b9219f445d801100620fa44468035026222ca01ac01b000a11e41a588ae8053245413389da801b00dc14780390472003403d8dc900020f4c0198029006900e62ec8053036d00de14785d903ca320c0cf83a3004606ca014c28500b2079400382970bb200a41d185590ab6092403080b50a0e1494046806f096617241e882ae805f057c1368194805b0d340b68163042606943248293028d00a6014828f0033000400b801904c6065c015c34d129100a600181a907460004014801b069a1022014c261049200a2013c003002d00966e480218126044a00cc01b000a3724007c34d1169001e0078006802b158c0e085071bc1003e0758dc9002a003c0cc834d1181003e00a80eb1b9209541308001001e05ac1a68a18801f03ac00780190155003e00780eb004237245124021802a003c1a6817680330054007801902ee00dc1a68a24803303ac6e4828f0002006413088c08033000c0de8015801e021c00a800301390056002800f010e09840d48000801f00dc007826d1181003e007834d04da0012007c26d0331003607281c5037234d2003c0eb000e37244ca4007804e02e2001c00b0006001c14d83f300020a2c0a281490282) (ReplayFast.packedGroup 3 0xd600380008033075400c40278426009a00bc213002d008e10980228063084c07a402d842606c200ac06703290006000803505120a6c14e80cd0022003c0c7806302d208c413382690cb2194c32a89510c2e192c35f80150652249a010c34d12290006000801f8022096c007401b869a03ea00cc019080a003c075801b032e0a3c000824903060e8c0018084803703ac00782610025006600d8031004226940c08405003604a40428005004215040c7801f00323afc141802d033500861a68005003709b4007c09302263724010800f1cf2008400784f7003627b4008800f01d6008410e812506820c1c762818507aa))) (q (ReplayFast.packedGroup 2 0x1c9a001c009069a0132000c001002e37240018007001e00bc00c802704c600ac002401780020a5400b83050062006200bc001052a000400b800d001d005e0008035060a007400c8017004a098c002889d032e008c587809b01c6006c019402380460ba200cc013000100560078019002900be0078019005d) (q (ReplayFast.packedGroup 1 0x37240008003001e0164006828500160154004801504c2008404f400980960afa002c01f0007003c00080030026056a001c0130022000400180290092) (ReplayFast.packedGroup 0 0x2000c0168005000e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok18461 : (runProg 6 (evenMask 217) (s18461,get4 s18461 0) p18461).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1.H3 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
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
  have Z353 := (m.sepC 7 (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z745 := (m.upC 14 1 [15, 30] (by decide))
  have Z746 := (m.upC 14 1 [15, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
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
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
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
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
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
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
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
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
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
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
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
  have Z2516 := (m.upC 48 0 [50, 32] (by decide))
  have Z2521 := (m.upC 48 0 [56, 32] (by decide))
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
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2647 := (m.sepC 51 (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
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
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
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
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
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
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3342 := (m.bitC 2 1 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4077 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4109 := (m.poolC true [11, 55] [16] 0 0 (by decide))
  have Z4111 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4209 := (m.poolC true [19, 31] [16] 0 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4241 := (m.poolC true [19, 55] [16] 0 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4409 := (m.poolC true [25, 55] [16] 0 0 (by decide))
  have Z4411 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4565 := (m.poolC true [35, 42] [16] 0 0 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4577 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4579 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4642 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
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
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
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
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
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
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6111 := (m.poolC false [9, 20] [46] 0 0 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6171 := (m.poolC false [17, 18] [46] 0 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6175 := (m.poolC false [17, 20] [46] 0 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6183 := (m.poolC false [17, 24] [46] 0 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6225 := (m.poolC false [17, 53] [30] 0 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 43] [30] 1 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h28 h36 h38 h40 h76 h84 h86 h88 h94 h98 h104 h106 h108
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u85 := (R u94 (R u88 (R u86 Z1104 86) 88) 94)
  have u82 := (R u94 (R u88 (R u86 Z1113 86) 88) 94)
  have u70 := (R u94 (R u88 (R u86 Z1116 86) 88) 94)
  have u118 := (R u94 (R u88 (R u86 Z1117 86) 88) 94)
  have u24 := (R u88 Z1182 88)
  have u92 := (R u28 Z1394 28)
  have u30 := (R u94 Z1500 94)
  have u42 := (R u106 Z2136 106)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s18461 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4738 u76 76),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1264,(R Z5301 u84 84),Z1264,Z1264⟩,⟨(R u127 (R u79 Z2446 79) 127),(R (R Z6310 u85 85) u98 98),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,Z3375⟩,⟨⟨(R u65 Z233 65),Z4881,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R Z1499 u85 85),(R Z5622 u38 38),(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨(R Z2670 u36 36),(R Z6760 u82 82),(R Z2670 u36 36),(R Z2670 u36 36)⟩,Z3694⟩,⟨⟨(R u15 Z531 15),(R Z5006 u76 76),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R (R Z1868 u98 98) u108 108),(R Z5791 u38 38),(R (R Z1868 u98 98) u108 108),(R (R Z1868 u98 98) u108 108)⟩,⟨(R u113 Z2956 113),(R (R Z7199 u82 82) u85 85),(R u113 Z2956 113),(R u113 Z2956 113)⟩,Z4018⟩,⟨⟨(R u15 Z768 15),(R Z5151 u36 36),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z2192,(R Z6088 u70 70),Z2192,Z2192⟩,Z3182,Z4406⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4769 u84 84),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u28 Z1303 28),(R (R Z5464 u36 36) u38 38),(R u28 Z1303 28),(R u28 Z1303 28)⟩,⟨(R u49 Z2524 49),(R Z6535 u98 98),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3467⟩,⟨⟨(R u79 Z331 79),(R (R Z4922 u76 76) u84 84),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R u94 (R u86 Z1546 86) 94),(R Z5717 u38 38),(R u94 (R u86 Z1546 86) 94),(R u94 (R u86 Z1546 86) 94)⟩,⟨(R u113 Z2738 113),(R (R Z6904 u70 70) u82 82),(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3747⟩,⟨⟨(R u15 Z634 15),(R (R Z5024 u38 38) u76 76),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1923,Z5826,Z1923,Z1923⟩,⟨(R u106 Z3010 106),(R Z7282 u82 82),(R u106 Z3010 106),(R u106 Z3010 106)⟩,(R (R Z4084 u36 36) u76 76)⟩,⟨⟨(R Z889 u22 22),(R Z5231 u84 84),(R Z889 u22 22),(R Z889 u22 22)⟩,⟨(R (R Z2263 u36 36) u42 42),Z6147,(R (R Z2263 u36 36) u42 42),(R (R Z2263 u36 36) u42 42)⟩,(R u127 Z3250 127),Z4466⟩⟩,⟨⟨⟨Z88,Z4815,Z88,Z88⟩,⟨(R Z1390 u92 92),(R (R Z5542 u36 36) u38 38),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨Z2541,(R Z6566 u98 98),Z2541,Z2541⟩,Z3540⟩,⟨⟨(R u1 Z414 1),(R Z4962 u76 76),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5741,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u127 Z2841 127),(R (R Z7000 u70 70) u98 98),(R u127 Z2841 127),(R u127 Z2841 127)⟩,Z3826⟩,⟨⟨(R u94 Z703 94),(R Z5047 u76 76),(R u94 Z703 94),(R u94 Z703 94)⟩,⟨(R Z2027 u104 104),Z5942,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨Z3071,(R Z7361 u98 98),Z3071,Z3071⟩,Z4176⟩,⟨⟨(R u28 Z979 28),(R (R Z5258 u36 36) u84 84),(R u28 Z979 28),(R u28 Z979 28)⟩,⟨Z2343,(R (R Z6194 u82 82) u98 98),Z2343,Z2343⟩,(R u63 Z3268 63),(R Z4578 u36 36)⟩⟩,⟨⟨⟨Z139,(R Z4850 u38 38),Z139,Z139⟩,⟨(R u28 Z1408 28),Z5579,(R u28 Z1408 28),(R u28 Z1408 28)⟩,⟨(R u49 Z2607 49),(R (R Z6684 u108 108) u118 118),(R u49 Z2607 49),(R u49 Z2607 49)⟩,Z3633⟩,⟨⟨Z471,(R Z4985 u76 76),Z471,Z471⟩,⟨(R Z1788 u36 36),(R Z5763 u36 36),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R (R Z2906 u104 104) u118 118),(R Z7136 u98 98),(R (R Z2906 u104 104) u118 118),(R (R Z2906 u104 104) u118 118)⟩,Z3878⟩,⟨⟨(R u79 Z748 79),(R Z5071 u84 84),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u106 Z2112 106),(R Z6031 u70 70),(R u106 Z2112 106),(R u106 Z2112 106)⟩,⟨(R u63 Z3127 63),(R Z7745 u98 98),(R u63 Z3127 63),(R u63 Z3127 63)⟩,(R Z4242 u84 84)⟩,⟨⟨(R u88 Z1162 88),(R (R Z5276 u36 36) u84 84),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨(R u106 Z2385 106),(R Z6236 u85 85),(R u106 Z2385 106),(R u106 Z2385 106)⟩,Z3316,Z4642⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4742 u38 38) u76 76),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1282,(R Z5305 u84 84),Z1282,Z1282⟩,⟨(R (R Z2501 u104 104) u108 108),(R (R Z6330 u85 85) u108 108),(R (R Z2501 u104 104) u108 108),(R (R Z2501 u104 104) u108 108)⟩,Z3412⟩,⟨⟨Z258,Z4899,Z258,Z258⟩,⟨(R u94 (R u86 Z1531 86) 94),Z5655,(R u94 (R u86 Z1531 86) 94),(R u94 (R u86 Z1531 86) 94)⟩,⟨Z2681,(R Z6764 u85 85),Z2681,Z2681⟩,Z3704⟩,⟨⟨(R u79 Z556 79),(R Z5010 u76 76),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R Z1894 u38 38),(R Z5803 u38 38),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨Z2978,(R Z7223 u82 82),Z2978,Z2978⟩,Z4046⟩,⟨⟨(R u79 Z793 79),(R Z5160 u38 38),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z2215,(R Z6100 u70 70),Z2215,Z2215⟩,(R Z3201 u30 30),Z4420⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4775 u38 38) u84 84),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u94 Z1321 94),Z5509,(R u94 Z1321 94),(R u94 Z1321 94)⟩,⟨(R u113 Z2528 113),(R Z6547 u98 98),(R u113 Z2528 113),(R u113 Z2528 113)⟩,Z3493⟩,⟨⟨(R u79 Z343 79),(R (R Z4926 u76 76) u84 84),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5722 u38 38),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2764,(R (R (R Z6915 u70 70) u82 82) u118 118),Z2764,Z2764⟩,Z3762⟩,⟨⟨(R u79 Z657 79),(R (R Z5028 u38 38) u76 76),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R (R (R Z1974 u70 70) u104 104) u118 118),Z5835,(R (R (R Z1974 u70 70) u104 104) u118 118),(R (R (R Z1974 u70 70) u104 104) u118 118)⟩,⟨(R u63 Z3025 63),(R (R Z7286 u82 82) u108 108),(R u63 Z3025 63),(R u63 Z3025 63)⟩,(R Z4098 u76 76)⟩,⟨⟨Z939,(R (R Z5237 u36 36) u84 84),Z939,Z939⟩,⟨Z2295,Z6160,Z2295,Z2295⟩,(R u127 Z3254 127),(R Z4520 u38 38)⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4820,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u28 Z1396 28),(R Z5553 u38 38),(R u28 Z1396 28),(R u28 Z1396 28)⟩,⟨(R u49 Z2545 49),Z6580,(R u49 Z2545 49),(R u49 Z2545 49)⟩,Z3585⟩,⟨⟨(R u1 Z426 1),(R (R Z4969 u36 36) u76 76),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5748,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u127 Z2850 127),(R (R Z7043 u82 82) u98 98),(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3843⟩,⟨⟨(R u94 Z716 94),(R Z5052 u76 76),(R u94 Z716 94),(R u94 Z716 94)⟩,⟨(R u40 Z2039 40),(R Z5964 u82 82),(R u40 Z2039 40),(R u40 Z2039 40)⟩,⟨Z3088,(R (R Z7447 u85 85) u98 98),Z3088,Z3088⟩,(R Z4206 u84 84)⟩,⟨⟨(R u28 Z990 28),(R Z5263 u84 84),(R u28 Z990 28),(R u28 Z990 28)⟩,⟨Z2348,(R Z6211 u82 82),Z2348,Z2348⟩,(R u63 Z3272 63),(R Z4592 u38 38)⟩⟩,⟨⟨⟨(R Z164 u36 36),Z4855,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨(R u28 Z1412 28),Z5584,(R u28 Z1412 28),(R u28 Z1412 28)⟩,⟨(R u113 Z2622 113),Z6691,(R u113 Z2622 113),(R u113 Z2622 113)⟩,Z3641⟩,⟨⟨(R Z483 u42 42),(R Z4989 u76 76),(R Z483 u42 42),(R Z483 u42 42)⟩,⟨Z1798,(R Z5767 u36 36),Z1798,Z1798⟩,⟨(R u49 Z2920 49),Z7171,(R u49 Z2920 49),(R u49 Z2920 49)⟩,Z3884⟩,⟨⟨(R u79 Z753 79),Z5113,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z2135,(R (R Z6036 u70 70) u82 82),Z2135,Z2135⟩,⟨(R u63 Z3139 63),(R (R Z7760 u98 98) u108 108),(R u63 Z3139 63),(R u63 Z3139 63)⟩,Z4318⟩,⟨⟨(R u88 (R u86 Z1212 86) 88),(R (R Z5282 u38 38) u84 84),(R u88 (R u86 Z1212 86) 88),(R u88 (R u86 Z1212 86) 88)⟩,⟨Z2389,(R Z6255 u98 98),Z2389,Z2389⟩,Z3321,Z4680⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4747 u76 76),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1287,(R Z5310 u84 84),Z1287,Z1287⟩,⟨(R (R Z2505 u104 104) u108 108),(R Z6348 u85 85),(R (R Z2505 u104 104) u108 108),(R (R Z2505 u104 104) u108 108)⟩,Z3420⟩,⟨⟨Z300,(R (R Z4911 u36 36) u76 76),Z300,Z300⟩,⟨(R u94 Z1538 94),(R Z5669 u36 36),(R u94 Z1538 94),(R u94 Z1538 94)⟩,⟨Z2690,Z6817,Z2690,Z2690⟩,Z3729⟩,⟨⟨(R u28 Z575 28),(R (R Z5015 u36 36) u76 76),(R u28 Z575 28),(R u28 Z575 28)⟩,⟨Z1901,(R Z5810 u38 38),Z1901,Z1901⟩,⟨Z2995,(R (R Z7251 u82 82) u98 98),Z2995,Z2995⟩,(R Z4062 u76 76)⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z5164 u38 38),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R Z2237 u108 108),Z6108,(R Z2237 u108 108),(R Z2237 u108 108)⟩,(R u94 Z3216 94),(R Z4436 u38 38)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4781 u84 84),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1341,Z5529,Z1341,Z1341⟩,⟨(R u113 Z2532 113),(R (R Z6552 u98 98) u108 108),(R u113 Z2532 113),(R u113 Z2532 113)⟩,Z3500⟩,⟨⟨(R u40 Z357 40),(R (R Z4931 u76 76) u84 84),(R u40 Z357 40),(R u40 Z357 40)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5727,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u63 Z2814 63),(R (R Z6930 u70 70) u118 118),(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3774⟩,⟨⟨Z676,(R Z5033 u76 76),Z676,Z676⟩,⟨(R u40 Z1981 40),Z5856,(R u40 Z1981 40),(R u40 Z1981 40)⟩,⟨(R u127 Z3049 127),(R (R Z7292 u82 82) u118 118),(R u127 Z3049 127),(R u127 Z3049 127)⟩,(R Z4111 u76 76)⟩,⟨⟨(R Z964 u84 84),(R Z5244 u84 84),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z2319,Z6168,Z2319,Z2319⟩,(R u127 Z3259 127),Z4546⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4824,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u28 Z1400 28),(R Z5557 u38 38),(R u28 Z1400 28),(R u28 Z1400 28)⟩,⟨(R u49 Z2549 49),(R Z6596 u118 118),(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3613⟩,⟨⟨(R u65 Z441 65),(R Z4975 u76 76),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R (R Z1735 u36 36) u38 38),(R (R Z5753 u36 36) u38 38),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R u40 Z2862 40),(R Z7052 u82 82),(R u40 Z2862 40),(R u40 Z2862 40)⟩,Z3854⟩,⟨⟨(R u15 Z732 15),(R Z5056 u76 76),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u40 (R (R Z2052 u36 36) u38 38) 40),Z5996,(R u40 (R (R Z2052 u36 36) u38 38) 40),(R u40 (R (R Z2052 u36 36) u38 38) 40)⟩,⟨Z3108,(R (R Z7595 u98 98) u118 118),Z3108,Z3108⟩,(R (R Z4216 u36 36) u84 84)⟩,⟨⟨(R Z1046 u22 22),(R Z5267 u84 84),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2364,(R Z6220 u82 82),Z2364,Z2364⟩,(R u127 Z3292 127),(R Z4606 u38 38)⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R (R Z4859 u36 36) u38 38),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨(R u28 Z1416 28),(R Z5599 u38 38),(R u28 Z1416 28),(R u28 Z1416 28)⟩,⟨(R u113 Z2633 113),Z6708,(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3661⟩,⟨⟨(R u106 Z504 106),(R (R Z4993 u38 38) u76 76),(R u106 Z504 106),(R u106 Z504 106)⟩,⟨Z1809,(R Z5779 u36 36),Z1809,Z1809⟩,⟨(R u49 Z2932 49),(R (R Z7178 u82 82) u98 98),(R u49 Z2932 49),(R u49 Z2932 49)⟩,(R Z3982 u84 84)⟩,⟨⟨(R u15 Z760 15),Z5140,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u106 Z2181 106),(R (R Z6062 u70 70) u98 98),(R u106 Z2181 106),(R u106 Z2181 106)⟩,⟨(R u127 Z3153 127),(R Z7767 u98 98),(R u127 Z3153 127),(R u127 Z3153 127)⟩,Z4358⟩,⟨⟨(R u88 (R u86 Z1224 86) 88),(R Z5287 u84 84),(R u88 (R u86 Z1224 86) 88),(R u88 (R u86 Z1224 86) 88)⟩,⟨Z2398,Z6272,Z2398,Z2398⟩,Z3326,Z4696⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4751 u84 84),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u28 Z1292 28),Z5439,(R u28 Z1292 28),(R u28 Z1292 28)⟩,⟨(R u49 Z2514 49),(R Z6430 u108 108),(R u49 Z2514 49),(R u49 Z2514 49)⟩,Z3458⟩,⟨⟨(R u15 Z317 15),(R Z4917 u76 76),(R u15 Z317 15),(R u15 Z317 15)⟩,⟨(R u94 Z1542 94),(R Z5713 u36 36),(R u94 Z1542 94),(R u94 Z1542 94)⟩,⟨(R Z2699 u84 84),(R Z6858 u108 108),(R Z2699 u84 84),(R Z2699 u84 84)⟩,Z3739⟩,⟨⟨(R u28 Z585 28),(R (R Z5019 u36 36) u76 76),(R u28 Z585 28),(R u28 Z585 28)⟩,⟨Z1911,(R Z5814 u38 38),Z1911,Z1911⟩,⟨(R u106 Z3005 106),(R (R Z7256 u82 82) u98 98),(R u106 Z3005 106),(R u106 Z3005 106)⟩,(R Z4072 u76 76)⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z5222 u84 84),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z2248,(R Z6130 u98 98),Z2248,Z2248⟩,(R u63 Z3244 63),Z4456⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4803 u36 36),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1361,Z5534,Z1361,Z1361⟩,⟨(R u113 Z2536 113),(R Z6560 u98 98),(R u113 Z2536 113),(R u113 Z2536 113)⟩,Z3524⟩,⟨⟨(R u88 Z396 88),(R (R Z4935 u76 76) u84 84),(R u88 Z396 88),(R u88 Z396 88)⟩,⟨(R (R Z1630 u24 24) u30 30),Z5731,(R (R Z1630 u24 24) u30 30),(R (R Z1630 u24 24) u30 30)⟩,⟨(R u63 Z2826 63),(R (R Z6995 u70 70) u98 98),(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3813⟩,⟨⟨(R Z694 u30 30),(R Z5043 u76 76),(R Z694 u30 30),(R Z694 u30 30)⟩,⟨Z2016,Z5869,Z2016,Z2016⟩,⟨(R u127 Z3057 127),Z7331,(R u127 Z3057 127),(R u127 Z3057 127)⟩,Z4136⟩,⟨⟨(R u28 Z972 28),(R Z5250 u84 84),(R u28 Z972 28),(R u28 Z972 28)⟩,⟨Z2330,(R (R Z6175 u82 82) u85 85),Z2330,Z2330⟩,Z3264,(R Z4565 u36 36)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4834,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u28 Z1404 28),Z5564,(R u28 Z1404 28),(R u28 Z1404 28)⟩,⟨(R (R (R Z2593 u82 82) u98 98) u118 118),Z6670,(R (R (R Z2593 u82 82) u98 98) u118 118),(R (R (R Z2593 u82 82) u98 98) u118 118)⟩,Z3618⟩,⟨⟨(R u65 Z450 65),(R Z4980 u76 76),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1782,(R (R Z5758 u36 36) u38 38),Z1782,Z1782⟩,⟨(R u40 Z2876 40),(R Z7081 u85 85),(R u40 Z2876 40),(R u40 Z2876 40)⟩,Z3868⟩,⟨⟨(R u79 Z744 79),(R Z5065 u84 84),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R Z2105 u42 42),(R Z6024 u118 118),(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R (R Z3121 u92 92) u108 108),Z7631,(R (R Z3121 u92 92) u108 108),(R (R Z3121 u92 92) u108 108)⟩,(R Z4232 u84 84)⟩,⟨⟨Z1142,(R (R Z5272 u36 36) u84 84),Z1142,Z1142⟩,⟨Z2378,(R (R Z6228 u82 82) u118 118),Z2378,Z2378⟩,(R u127 Z3297 127),(R Z4616 u38 38)⟩⟩,⟨⟨⟨Z194,(R Z4868 u38 38),Z194,Z194⟩,⟨(R Z1470 u30 30),Z5606,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2647,Z6747,Z2647,Z2647⟩,Z3689⟩,⟨⟨(R u15 Z517 15),(R Z5000 u76 76),(R u15 Z517 15),(R u15 Z517 15)⟩,⟨Z1817,(R Z5784 u36 36),Z1817,Z1817⟩,⟨(R u113 Z2947 113),(R Z7185 u82 82),(R u113 Z2947 113),(R u113 Z2947 113)⟩,Z4002⟩,⟨⟨(R u15 Z764 15),Z5146,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R (R u106 (R Z2186 u98 98) 106) u108 108),(R Z6078 u70 70),(R (R u106 (R Z2186 u98 98) 106) u108 108),(R (R u106 (R Z2186 u98 98) 106) u108 108)⟩,⟨(R u127 Z3165 127),(R Z7852 u118 118),(R u127 Z3165 127),(R u127 Z3165 127)⟩,(R Z4388 u38 38)⟩,⟨⟨Z1241,(R Z5291 u84 84),Z1241,Z1241⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6286 u118 118),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,Z3352,(R Z4733 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4739 u76 76),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1265,(R Z5302 u84 84),Z1265,Z1265⟩,⟨(R u127 (R u79 Z2447 79) 127),(R (R Z6311 u85 85) u98 98),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,Z3376⟩,⟨⟨(R u65 Z238 65),Z4890,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u94 Z1527 94),(R Z5623 u38 38),(R u94 Z1527 94),(R u94 Z1527 94)⟩,⟨(R Z2671 u36 36),(R Z6761 u82 82),(R Z2671 u36 36),(R Z2671 u36 36)⟩,Z3696⟩,⟨⟨(R u79 Z550 79),(R Z5007 u76 76),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R (R Z1869 u104 104) u108 108),(R Z5792 u38 38),(R (R Z1869 u104 104) u108 108),(R (R Z1869 u104 104) u108 108)⟩,⟨(R u113 Z2958 113),(R (R Z7217 u82 82) u98 98),(R u113 Z2958 113),(R u113 Z2958 113)⟩,Z4034⟩,⟨⟨(R u79 Z786 79),(R Z5153 u36 36),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z2193,(R Z6092 u70 70),Z2193,Z2193⟩,Z3194,Z4408⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4770 u84 84),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u28 Z1304 28),(R Z5470 u36 36),(R u28 Z1304 28),(R u28 Z1304 28)⟩,⟨(R u113 Z2525 113),(R Z6536 u98 98),(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3488⟩,⟨⟨(R u79 Z335 79),(R (R Z4923 u76 76) u84 84),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R u94 Z1549 94),(R Z5719 u38 38),(R u94 Z1549 94),(R u94 Z1549 94)⟩,⟨(R u113 Z2743 113),(R (R Z6911 u70 70) u82 82),(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3756⟩,⟨⟨(R u79 Z645 79),(R (R Z5025 u38 38) u76 76),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R (R (R Z1971 u98 98) u104 104) u118 118),Z5828,(R (R (R Z1971 u98 98) u104 104) u118 118),(R (R (R Z1971 u98 98) u104 104) u118 118)⟩,⟨Z3013,(R (R Z7283 u82 82) u108 108),Z3013,Z3013⟩,(R (R Z4086 u38 38) u76 76)⟩,⟨⟨Z917,(R Z5232 u84 84),Z917,Z917⟩,⟨(R (R Z2264 u36 36) u42 42),Z6148,(R (R Z2264 u36 36) u42 42),(R (R Z2264 u36 36) u42 42)⟩,(R u127 Z3251 127),(R Z4480 u38 38)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4816 u36 36),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z1392 u92 92),(R Z5547 u36 36),(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨(R u49 Z2542 49),(R Z6567 u98 98),(R u49 Z2542 49),(R u49 Z2542 49)⟩,Z3542⟩,⟨⟨(R u1 Z415 1),(R Z4963 u76 76),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5744,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u127 Z2846 127),(R (R (R Z7029 u70 70) u108 108) u118 118),(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3830⟩,⟨⟨(R u94 Z707 94),(R Z5049 u76 76),(R u94 Z707 94),(R u94 Z707 94)⟩,⟨(R Z2028 u104 104),Z5959,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨Z3085,(R Z7389 u108 108),Z3085,Z3085⟩,Z4184⟩,⟨⟨(R u28 Z984 28),(R (R Z5259 u38 38) u84 84),(R u28 Z984 28),(R u28 Z984 28)⟩,⟨Z2344,(R (R Z6195 u82 82) u98 98),Z2344,Z2344⟩,(R u63 Z3269 63),(R Z4579 u36 36)⟩⟩,⟨⟨⟨Z141,Z4851,Z141,Z141⟩,⟨(R u28 Z1409 28),Z5581,(R u28 Z1409 28),(R u28 Z1409 28)⟩,⟨(R u49 Z2609 49),(R Z6686 u108 108),(R u49 Z2609 49),(R u49 Z2609 49)⟩,Z3635⟩,⟨⟨Z476,(R Z4986 u76 76),Z476,Z476⟩,⟨(R Z1789 u36 36),(R Z5764 u36 36),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2912,Z7144,Z2912,Z2912⟩,Z3879⟩,⟨⟨(R u79 Z750 79),(R Z5106 u38 38),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u106 Z2113 106),(R Z6032 u70 70),(R u106 Z2113 106),(R u106 Z2113 106)⟩,⟨(R u63 Z3128 63),(R (R Z7754 u98 98) u108 108),(R u63 Z3128 63),(R u63 Z3128 63)⟩,(R Z4243 u84 84)⟩,⟨⟨(R Z1181 u85 85),(R (R Z5277 u38 38) u84 84),(R Z1181 u85 85),(R Z1181 u85 85)⟩,⟨(R u106 Z2386 106),Z6242,(R u106 Z2386 106),(R u106 Z2386 106)⟩,Z3317,Z4646⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4743 u76 76),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1283,(R Z5307 u84 84),Z1283,Z1283⟩,⟨(R (R Z2502 u104 104) u108 108),(R (R Z6332 u85 85) u108 108),(R (R Z2502 u104 104) u108 108),(R (R Z2502 u104 104) u108 108)⟩,Z3415⟩,⟨⟨(R Z268 u22 22),Z4901,(R Z268 u22 22),(R Z268 u22 22)⟩,⟨(R u94 (R u86 Z1534 86) 94),Z5659,(R u94 (R u86 Z1534 86) 94),(R u94 (R u86 Z1534 86) 94)⟩,⟨Z2684,(R Z6774 u108 108),Z2684,Z2684⟩,Z3719⟩,⟨⟨(R u79 Z557 79),(R Z5011 u76 76),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R Z1896 u38 38),(R Z5805 u38 38),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R Z2989 u42 42),(R (R Z7225 u82 82) u118 118),(R Z2989 u42 42),(R Z2989 u42 42)⟩,(R Z4052 u76 76)⟩,⟨⟨(R u79 Z794 79),(R Z5161 u38 38),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨Z2229,(R Z6103 u82 82),Z2229,Z2229⟩,Z3209,Z4422⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4776 u84 84),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1324,Z5510,Z1324,Z1324⟩,⟨(R u113 Z2529 113),(R Z6548 u98 98),(R u113 Z2529 113),(R u113 Z2529 113)⟩,Z3495⟩,⟨⟨(R u79 Z344 79),(R (R (R Z4927 u36 36) u76 76) u84 84),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5723 u38 38),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R Z2775 u22 22),(R (R Z6916 u70 70) u82 82),(R Z2775 u22 22),(R Z2775 u22 22)⟩,Z3763⟩,⟨⟨(R u79 Z659 79),(R Z5030 u76 76),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R (R (R (R Z1976 u70 70) u98 98) u104 104) u118 118),Z5853,(R (R (R (R Z1976 u70 70) u98 98) u104 104) u118 118),(R (R (R (R Z1976 u70 70) u98 98) u104 104) u118 118)⟩,⟨(R u63 Z3036 63),(R Z7289 u82 82),(R u63 Z3036 63),(R u63 Z3036 63)⟩,(R Z4100 u76 76)⟩,⟨⟨Z941,(R (R Z5238 u38 38) u84 84),Z941,Z941⟩,⟨Z2300,(R Z6163 u118 118),Z2300,Z2300⟩,(R u127 Z3255 127),Z4522⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4821,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u28 Z1397 28),(R Z5554 u38 38),(R u28 Z1397 28),(R u28 Z1397 28)⟩,⟨(R u49 Z2546 49),Z6587,(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3589⟩,⟨⟨(R u65 Z434 65),(R (R Z4970 u38 38) u76 76),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5749,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u127 Z2852 127),(R (R Z7048 u82 82) u108 108),(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3847⟩,⟨⟨(R Z719 u70 70),(R Z5053 u76 76),(R Z719 u70 70),(R Z719 u70 70)⟩,⟨(R u40 Z2040 40),Z5968,(R u40 Z2040 40),(R u40 Z2040 40)⟩,⟨(R u28 Z3091 28),(R (R (R Z7448 u85 85) u98 98) u108 108),(R u28 Z3091 28),(R u28 Z3091 28)⟩,(R Z4209 u84 84)⟩,⟨⟨(R Z993 u24 24),(R Z5264 u84 84),(R Z993 u24 24),(R Z993 u24 24)⟩,⟨Z2351,(R Z6212 u82 82),Z2351,Z2351⟩,(R u63 Z3273 63),(R Z4598 u38 38)⟩⟩,⟨⟨⟨(R Z165 u36 36),Z4856,(R Z165 u36 36),(R Z165 u36 36)⟩,⟨(R u28 Z1413 28),Z5585,(R u28 Z1413 28),(R u28 Z1413 28)⟩,⟨(R u113 Z2623 113),Z6692,(R u113 Z2623 113),(R u113 Z2623 113)⟩,Z3642⟩,⟨⟨(R u106 Z492 106),(R Z4990 u76 76),(R u106 Z492 106),(R u106 Z492 106)⟩,⟨Z1799,(R Z5774 u36 36),Z1799,Z1799⟩,⟨(R u49 Z2921 49),(R Z7172 u118 118),(R u49 Z2921 49),(R u49 Z2921 49)⟩,Z3885⟩,⟨⟨(R u79 Z754 79),Z5116,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u106 Z2168 106),(R Z6038 u70 70),(R u106 Z2168 106),(R u106 Z2168 106)⟩,⟨(R u63 Z3140 63),(R (R (R Z7761 u98 98) u108 108) u118 118),(R u63 Z3140 63),(R u63 Z3140 63)⟩,Z4326⟩,⟨⟨(R u88 Z1216 88),(R (R Z5283 u38 38) u84 84),(R u88 Z1216 88),(R u88 Z1216 88)⟩,⟨Z2390,(R Z6256 u98 98),Z2390,Z2390⟩,Z3322,Z4688⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4748 u76 76),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1288,(R Z5311 u84 84),Z1288,Z1288⟩,⟨(R u49 Z2509 49),(R Z6410 u98 98),(R u49 Z2509 49),(R u49 Z2509 49)⟩,Z3451⟩,⟨⟨(R u15 Z308 15),(R (R Z4912 u38 38) u76 76),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R u94 Z1539 94),(R (R Z5708 u36 36) u38 38),(R u94 Z1539 94),(R u94 Z1539 94)⟩,⟨(R Z2695 u84 84),(R Z6844 u98 98),(R Z2695 u84 84),(R Z2695 u84 84)⟩,Z3730⟩,⟨⟨(R u28 Z577 28),(R (R Z5016 u36 36) u76 76),(R u28 Z577 28),(R u28 Z577 28)⟩,⟨Z1905,(R Z5811 u38 38),Z1905,Z1905⟩,⟨(R u106 Z2997 106),(R (R (R Z7252 u82 82) u98 98) u108 108),(R u106 Z2997 106),(R u106 Z2997 106)⟩,(R Z4066 u76 76)⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z5211 u84 84),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R Z2238 u108 108),(R Z6111 u85 85),(R Z2238 u108 108),(R Z2238 u108 108)⟩,(R u94 Z3219 94),Z4438⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4782 u84 84),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u28 Z1343 28),Z5530,(R u28 Z1343 28),(R u28 Z1343 28)⟩,⟨(R u113 Z2533 113),(R Z6555 u98 98),(R u113 Z2533 113),(R u113 Z2533 113)⟩,Z3506⟩,⟨⟨(R u40 Z366 40),(R (R Z4932 u76 76) u84 84),(R u40 Z366 40),(R u40 Z366 40)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5728,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u63 Z2815 63),(R (R Z6961 u70 70) u98 98),(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3794⟩,⟨⟨Z682,(R Z5034 u76 76),Z682,Z682⟩,⟨(R u40 Z1983 40),Z5857,(R u40 Z1983 40),(R u40 Z1983 40)⟩,⟨(R u127 Z3050 127),(R (R Z7297 u85 85) u98 98),(R u127 Z3050 127),(R u127 Z3050 127)⟩,(R Z4114 u76 76)⟩,⟨⟨(R Z965 u84 84),(R Z5245 u84 84),(R Z965 u84 84),(R Z965 u84 84)⟩,⟨Z2326,(R Z6170 u82 82),Z2326,Z2326⟩,(R u127 Z3260 127),(R (R Z4554 u36 36) u38 38)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4825,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u28 Z1401 28),(R Z5558 u38 38),(R u28 Z1401 28),(R u28 Z1401 28)⟩,⟨(R u49 Z2550 49),Z6599,(R u49 Z2550 49),(R u49 Z2550 49)⟩,Z3614⟩,⟨⟨(R u65 Z446 65),(R Z4976 u76 76),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R (R Z1736 u36 36) u42 42),(R (R Z5755 u36 36) u38 38),(R (R Z1736 u36 36) u42 42),(R (R Z1736 u36 36) u42 42)⟩,⟨(R u40 Z2865 40),Z7065,(R u40 Z2865 40),(R u40 Z2865 40)⟩,Z3860⟩,⟨⟨(R u15 Z741 15),(R Z5062 u84 84),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z2083,Z6007,Z2083,Z2083⟩,⟨(R Z3118 u108 108),(R Z7596 u98 98),(R Z3118 u108 108),(R Z3118 u108 108)⟩,(R (R Z4218 u38 38) u84 84)⟩,⟨⟨(R Z1048 u22 22),(R (R (R Z5268 u36 36) u38 38) u84 84),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨(R (R Z2369 u38 38) u42 42),(R Z6224 u82 82),(R (R Z2369 u38 38) u42 42),(R (R Z2369 u38 38) u42 42)⟩,(R u127 Z3293 127),(R Z4608 u38 38)⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),(R Z4860 u36 36),(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨Z1447,Z5600,Z1447,Z1447⟩,⟨(R u113 Z2634 113),(R Z6712 u118 118),(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3665⟩,⟨⟨(R u106 Z505 106),(R Z4994 u76 76),(R u106 Z505 106),(R u106 Z505 106)⟩,⟨Z1810,(R Z5780 u36 36),Z1810,Z1810⟩,⟨(R u113 Z2940 113),(R Z7179 u82 82),(R u113 Z2940 113),(R u113 Z2940 113)⟩,Z3990⟩,⟨⟨(R u15 Z761 15),Z5143,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R (R u106 (R Z2183 u98 98) 106) u108 108),(R (R Z6063 u70 70) u98 98),(R (R u106 (R Z2183 u98 98) 106) u108 108),(R (R u106 (R Z2183 u98 98) 106) u108 108)⟩,⟨(R u127 Z3162 127),(R (R Z7768 u98 98) u118 118),(R u127 Z3162 127),(R u127 Z3162 127)⟩,Z4362⟩,⟨⟨(R u88 (R Z1233 u84 84) 88),(R Z5288 u84 84),(R u88 (R Z1233 u84 84) 88),(R u88 (R Z1233 u84 84) 88)⟩,⟨Z2401,(R Z6276 u108 108),Z2401,Z2401⟩,Z3327,Z4710⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4754,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1297,Z5440,Z1297,Z1297⟩,⟨(R u49 Z2515 49),Z6440,(R u49 Z2515 49),(R u49 Z2515 49)⟩,Z3460⟩,⟨⟨(R u15 Z318 15),(R Z4918 u76 76),(R u15 Z318 15),(R u15 Z318 15)⟩,⟨(R u94 (R u86 Z1543 86) 94),(R Z5714 u36 36),(R u94 (R u86 Z1543 86) 94),(R u94 (R u86 Z1543 86) 94)⟩,⟨(R u49 Z2706 49),(R Z6875 u108 108),(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3741⟩,⟨⟨Z618,(R (R Z5020 u36 36) u76 76),Z618,Z618⟩,⟨Z1912,(R Z5816 u38 38),Z1912,Z1912⟩,⟨Z3006,(R (R Z7260 u82 82) u108 108),Z3006,Z3006⟩,(R Z4077 u76 76)⟩,⟨⟨(R Z885 u22 22),(R Z5224 u84 84),(R Z885 u22 22),(R Z885 u22 22)⟩,⟨Z2249,(R Z6131 u98 98),Z2249,Z2249⟩,(R u63 Z3247 63),Z4458⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4811,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1381,Z5538,Z1381,Z1381⟩,⟨(R u113 Z2537 113),(R (R Z6562 u98 98) u118 118),(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3536⟩,⟨⟨(R (R Z401 u70 70) u104 104),(R (R Z4936 u76 76) u84 84),(R (R Z401 u70 70) u104 104),(R (R Z401 u70 70) u104 104)⟩,⟨(R u94 (R u88 Z1646 88) 94),Z5738,(R u94 (R u88 Z1646 88) 94),(R u94 (R u88 Z1646 88) 94)⟩,⟨(R u127 Z2834 127),(R (R (R Z6996 u70 70) u98 98) u108 108),(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3816⟩,⟨⟨(R Z695 u30 30),(R Z5044 u76 76),(R Z695 u30 30),(R Z695 u30 30)⟩,⟨Z2019,Z5872,Z2019,Z2019⟩,⟨(R u127 Z3061 127),(R (R Z7357 u98 98) u108 108),(R u127 Z3061 127),(R u127 Z3061 127)⟩,Z4138⟩,⟨⟨Z973,(R Z5254 u84 84),Z973,Z973⟩,⟨Z2338,(R (R Z6176 u82 82) u85 85),Z2338,Z2338⟩,(R u63 Z3265 63),(R Z4570 u36 36)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4835,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u28 Z1405 28),Z5574,(R u28 Z1405 28),(R u28 Z1405 28)⟩,⟨Z2594,(R Z6680 u108 108),Z2594,Z2594⟩,Z3619⟩,⟨⟨(R u65 Z452 65),(R (R Z4981 u36 36) u76 76),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1785,(R (R Z5759 u36 36) u38 38),Z1785,Z1785⟩,⟨(R Z2881 u24 24),(R Z7102 u108 108),(R Z2881 u24 24),(R Z2881 u24 24)⟩,Z3873⟩,⟨⟨(R u79 Z745 79),(R Z5067 u84 84),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R Z2107 u42 42),Z6027,(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R (R Z3122 u92 92) u108 108),(R Z7632 u118 118),(R (R Z3122 u92 92) u108 108),(R (R Z3122 u92 92) u108 108)⟩,(R Z4234 u84 84)⟩,⟨⟨(R Z1153 u24 24),(R (R Z5273 u36 36) u84 84),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R u106 Z2379 106),(R Z6231 u82 82),(R u106 Z2379 106),(R u106 Z2379 106)⟩,(R u127 Z3298 127),(R Z4620 u38 38)⟩⟩,⟨⟨⟨(R u1 Z200 1),(R Z4872 u38 38),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R Z1471 u30 30),Z5607,(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2665,(R Z6748 u82 82),Z2665,Z2665⟩,Z3690⟩,⟨⟨(R u15 Z518 15),(R (R Z5002 u36 36) u76 76),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1854,(R Z5785 u36 36),Z1854,Z1854⟩,⟨(R u113 Z2952 113),(R (R Z7186 u82 82) u118 118),(R u113 Z2952 113),(R u113 Z2952 113)⟩,Z4006⟩,⟨⟨(R u15 Z765 15),Z5147,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R (R u106 (R Z2188 u98 98) 106) u108 108),(R Z6080 u70 70),(R (R u106 (R Z2188 u98 98) 106) u108 108),(R (R u106 (R Z2188 u98 98) 106) u108 108)⟩,(R u127 Z3166 127),Z4390⟩,⟨⟨Z1242,(R Z5298 u84 84),Z1242,Z1242⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6288 u118 118),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,Z3355,(R (R Z4734 u76 76) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z4740 u76 76),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1271,(R Z5303 u84 84),Z1271,Z1271⟩,⟨Z2454,(R (R Z6312 u85 85) u98 98),Z2454,Z2454⟩,Z3378⟩,⟨⟨(R (R Z244 u70 70) u85 85),Z4892,(R (R Z244 u70 70) u85 85),(R (R Z244 u70 70) u85 85)⟩,⟨(R u94 (R u86 Z1528 86) 94),Z5650,(R u94 (R u86 Z1528 86) 94),(R u94 (R u86 Z1528 86) 94)⟩,⟨Z2678,(R (R Z6762 u82 82) u118 118),Z2678,Z2678⟩,Z3697⟩,⟨⟨(R u79 Z551 79),(R Z5008 u76 76),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R (R (R Z1870 u98 98) u104 104) u108 108),(R Z5793 u38 38),(R (R (R Z1870 u98 98) u104 104) u108 108),(R (R (R Z1870 u98 98) u104 104) u108 108)⟩,⟨Z2961,(R Z7221 u82 82),Z2961,Z2961⟩,Z4038⟩,⟨⟨(R u79 Z787 79),(R Z5154 u36 36),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z2212,(R (R Z6095 u70 70) u118 118),Z2212,Z2212⟩,(R Z3199 u30 30),Z4409⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4773 u84 84),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1308,Z5504,Z1308,Z1308⟩,⟨(R u113 Z2526 113),(R Z6539 u98 98),(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3489⟩,⟨⟨(R u79 Z340 79),(R (R Z4924 u76 76) u84 84),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1553,(R Z5720 u38 38),Z1553,Z1553⟩,⟨(R (R Z2750 u85 85) u118 118),(R (R (R Z6912 u70 70) u82 82) u108 108),(R (R Z2750 u85 85) u118 118),(R (R Z2750 u85 85) u118 118)⟩,Z3758⟩,⟨⟨(R u79 Z646 79),(R (R Z5026 u38 38) u76 76),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R (R (R Z1972 u70 70) u98 98) u104 104),Z5830,(R (R (R Z1972 u70 70) u98 98) u104 104),(R (R (R Z1972 u70 70) u98 98) u104 104)⟩,⟨Z3018,(R (R Z7284 u82 82) u108 108),Z3018,Z3018⟩,(R (R Z4088 u38 38) u76 76)⟩,⟨⟨Z922,(R Z5233 u84 84),Z922,Z922⟩,⟨(R (R Z2266 u36 36) u42 42),(R Z6150 u108 108),(R (R Z2266 u36 36) u42 42),(R (R Z2266 u36 36) u42 42)⟩,(R u127 Z3252 127),Z4482⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4817 u38 38),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1393,(R Z5548 u36 36),Z1393,Z1393⟩,⟨(R u49 Z2543 49),(R Z6568 u98 98),(R u49 Z2543 49),(R u49 Z2543 49)⟩,Z3543⟩,⟨⟨(R u1 Z420 1),(R Z4966 u76 76),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5746,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u127 Z2847 127),(R Z7037 u82 82),(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3832⟩,⟨⟨(R u94 Z709 94),(R Z5050 u76 76),(R u94 Z709 94),(R u94 Z709 94)⟩,⟨Z2029,(R Z5962 u82 82),Z2029,Z2029⟩,⟨(R u28 Z3086 28),(R Z7395 u118 118),(R u28 Z3086 28),(R u28 Z3086 28)⟩,(R Z4198 u84 84)⟩,⟨⟨(R u28 Z985 28),(R Z5260 u84 84),(R u28 Z985 28),(R u28 Z985 28)⟩,⟨Z2345,(R (R Z6196 u82 82) u98 98),Z2345,Z2345⟩,(R u63 Z3270 63),(R Z4584 u36 36)⟩⟩,⟨⟨⟨Z147,Z4853,Z147,Z147⟩,⟨(R u28 Z1410 28),Z5582,(R u28 Z1410 28),(R u28 Z1410 28)⟩,⟨(R u49 Z2610 49),(R Z6687 u108 108),(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3637⟩,⟨⟨Z480,(R Z4987 u76 76),Z480,Z480⟩,⟨Z1796,(R Z5765 u36 36),Z1796,Z1796⟩,⟨(R u49 Z2914 49),(R Z7147 u108 108),(R u49 Z2914 49),(R u49 Z2914 49)⟩,Z3880⟩,⟨⟨(R u79 Z751 79),Z5111,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u106 Z2115 106),(R (R Z6034 u70 70) u82 82),(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨(R u63 Z3136 63),(R Z7756 u98 98),(R u63 Z3136 63),(R u63 Z3136 63)⟩,(R Z4246 u84 84)⟩,⟨⟨(R u88 (R u86 Z1210 86) 88),(R (R Z5280 u38 38) u84 84),(R u88 (R u86 Z1210 86) 88),(R u88 (R u86 Z1210 86) 88)⟩,⟨(R u106 Z2387 106),Z6244,(R u106 Z2387 106),(R u106 Z2387 106)⟩,Z3318,Z4676⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4745 u76 76),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1285,(R Z5308 u84 84),Z1285,Z1285⟩,⟨(R Z2503 u108 108),(R Z6336 u85 85),(R Z2503 u108 108),(R Z2503 u108 108)⟩,Z3417⟩,⟨⟨(R (R Z270 u22 22) u38 38),(R (R Z4904 u76 76) u84 84),(R (R Z270 u22 22) u38 38),(R (R Z270 u22 22) u38 38)⟩,⟨(R u94 (R u86 Z1535 86) 94),Z5660,(R u94 (R u86 Z1535 86) 94),(R u94 (R u86 Z1535 86) 94)⟩,⟨Z2685,Z6776,Z2685,Z2685⟩,Z3722⟩,⟨⟨(R Z562 u76 76),(R (R (R Z5012 u36 36) u38 38) u76 76),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1899,(R Z5807 u38 38),Z1899,Z1899⟩,⟨Z2992,(R Z7226 u82 82),Z2992,Z2992⟩,(R (R Z4054 u76 76) u84 84)⟩,⟨⟨(R Z810 u76 76),(R Z5162 u38 38),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨Z2230,(R Z6104 u82 82),Z2230,Z2230⟩,(R u94 Z3210 94),Z4426⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4779 u84 84),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u94 Z1333 94),(R Z5512 u38 38),(R u94 Z1333 94),(R u94 Z1333 94)⟩,⟨(R u113 Z2530 113),(R (R Z6550 u98 98) u108 108),(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3496⟩,⟨⟨(R u79 Z346 79),(R (R (R Z4928 u38 38) u76 76) u84 84),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5724 u38 38),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R (R Z2776 u22 22) u38 38),(R (R Z6922 u70 70) u98 98),(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩,Z3765⟩,⟨⟨(R u79 Z660 79),(R Z5031 u76 76),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1977,Z5854,Z1977,Z1977⟩,⟨(R u63 Z3037 63),(R (R Z7290 u82 82) u118 118),(R u63 Z3037 63),(R u63 Z3037 63)⟩,(R Z4108 u76 76)⟩,⟨⟨Z960,(R Z5239 u84 84),Z960,Z960⟩,⟨Z2312,(R Z6164 u118 118),Z2312,Z2312⟩,(R u127 Z3257 127),Z4524⟩⟩,⟨⟨⟨Z113,Z4822,Z113,Z113⟩,⟨(R u28 Z1398 28),(R Z5555 u38 38),(R u28 Z1398 28),(R u28 Z1398 28)⟩,⟨(R u49 Z2547 49),Z6592,(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3591⟩,⟨⟨(R u65 Z437 65),(R Z4971 u76 76),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R (R (R Z1733 u36 36) u38 38) u42 42),Z5750,(R (R (R Z1733 u36 36) u38 38) u42 42),(R (R (R Z1733 u36 36) u38 38) u42 42)⟩,⟨Z2855,(R Z7050 u82 82),Z2855,Z2855⟩,Z3848⟩,⟨⟨(R u15 Z726 15),(R Z5054 u76 76),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u40 Z2050 40),(R Z5991 u98 98),(R u40 Z2050 40),(R u40 Z2050 40)⟩,⟨Z3092,(R (R Z7452 u85 85) u98 98),Z3092,Z3092⟩,(R Z4210 u84 84)⟩,⟨⟨Z1037,(R Z5265 u84 84),Z1037,Z1037⟩,⟨Z2352,(R (R Z6214 u82 82) u108 108),Z2352,Z2352⟩,(R u63 Z3274 63),(R Z4600 u38 38)⟩⟩,⟨⟨⟨Z174,Z4857,Z174,Z174⟩,⟨(R u28 Z1414 28),Z5586,(R u28 Z1414 28),(R u28 Z1414 28)⟩,⟨(R u113 Z2624 113),(R Z6696 u118 118),(R u113 Z2624 113),(R u113 Z2624 113)⟩,Z3645⟩,⟨⟨(R u106 Z495 106),(R Z4991 u76 76),(R u106 Z495 106),(R u106 Z495 106)⟩,⟨Z1800,(R Z5775 u36 36),Z1800,Z1800⟩,⟨(R u49 Z2926 49),(R (R Z7173 u82 82) u85 85),(R u49 Z2926 49),(R u49 Z2926 49)⟩,Z3886⟩,⟨⟨(R u79 Z757 79),(R Z5138 u36 36),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u106 Z2169 106),(R Z6040 u70 70),(R u106 Z2169 106),(R u106 Z2169 106)⟩,⟨(R u127 Z3151 127),(R (R Z7762 u98 98) u108 108),(R u127 Z3151 127),(R u127 Z3151 127)⟩,(R Z4336 u38 38)⟩,⟨⟨(R u88 (R u86 Z1222 86) 88),(R (R Z5284 u38 38) u84 84),(R u88 (R u86 Z1222 86) 88),(R u88 (R u86 Z1222 86) 88)⟩,⟨(R u106 Z2391 106),Z6260,(R u106 Z2391 106),(R u106 Z2391 106)⟩,Z3324,Z4692⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4749 u76 76),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u28 Z1290 28),(R Z5312 u84 84),(R u28 Z1290 28),(R u28 Z1290 28)⟩,⟨(R u49 Z2510 49),(R Z6412 u98 98),(R u49 Z2510 49),(R u49 Z2510 49)⟩,Z3452⟩,⟨⟨(R u15 Z309 15),(R Z4913 u76 76),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R u94 (R u86 Z1540 86) 94),(R Z5709 u36 36),(R u94 (R u86 Z1540 86) 94),(R u94 (R u86 Z1540 86) 94)⟩,⟨(R Z2696 u84 84),(R (R Z6846 u98 98) u118 118),(R Z2696 u84 84),(R Z2696 u84 84)⟩,Z3733⟩,⟨⟨Z580,(R (R Z5017 u36 36) u76 76),Z580,Z580⟩,⟨Z1906,(R Z5812 u38 38),Z1906,Z1906⟩,⟨(R u106 Z3003 106),(R (R Z7254 u82 82) u98 98),(R u106 Z3003 106),(R u106 Z3003 106)⟩,(R Z4068 u76 76)⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z5218 u84 84),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R Z2240 u108 108),Z6119,(R Z2240 u108 108),(R Z2240 u108 108)⟩,(R u94 Z3222 94),Z4446⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4783 u84 84),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1356,(R Z5532 u36 36),Z1356,Z1356⟩,⟨(R u113 Z2534 113),(R Z6556 u98 98),(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3510⟩,⟨⟨(R u40 Z368 40),(R (R Z4933 u76 76) u84 84),(R u40 Z368 40),(R u40 Z368 40)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5729,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u63 Z2821 63),(R Z6970 u70 70),(R u63 Z2821 63),(R u63 Z2821 63)⟩,Z3799⟩,⟨⟨Z689,(R Z5035 u76 76),Z689,Z689⟩,⟨Z1993,Z5860,Z1993,Z1993⟩,⟨(R u127 Z3051 127),(R Z7304 u85 85),(R u127 Z3051 127),(R u127 Z3051 127)⟩,(R Z4116 u76 76)⟩,⟨⟨(R Z966 u84 84),(R Z5247 u84 84),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z2327,(R Z6171 u82 82),Z2327,Z2327⟩,(R u127 Z3261 127),(R (R Z4556 u36 36) u38 38)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4826,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u28 Z1402 28),Z5562,(R u28 Z1402 28),(R u28 Z1402 28)⟩,⟨(R u49 Z2551 49),Z6664,(R u49 Z2551 49),(R u49 Z2551 49)⟩,Z3615⟩,⟨⟨(R u65 Z447 65),(R Z4977 u76 76),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R (R Z1737 u38 38) u42 42),(R (R Z5756 u36 36) u38 38),(R (R Z1737 u38 38) u42 42),(R (R Z1737 u38 38) u42 42)⟩,⟨(R u40 Z2871 40),Z7067,(R u40 Z2871 40),(R u40 Z2871 40)⟩,Z3861⟩,⟨⟨(R u79 Z742 79),(R (R Z5063 u36 36) u84 84),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z2095,Z6015,Z2095,Z2095⟩,⟨(R Z3119 u92 92),Z7604,(R Z3119 u92 92),(R Z3119 u92 92)⟩,(R Z4222 u84 84)⟩,⟨⟨Z1129,(R (R Z5269 u36 36) u84 84),Z1129,Z1129⟩,⟨(R u106 Z2375 106),(R (R Z6225 u82 82) u118 118),(R u106 Z2375 106),(R u106 Z2375 106)⟩,(R u127 Z3295 127),(R Z4610 u38 38)⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u84 84),(R Z4864 u36 36),(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨Z1464,Z5604,Z1464,Z1464⟩,⟨(R u113 Z2635 113),(R Z6715 u70 70),(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3668⟩,⟨⟨(R Z506 u76 76),(R Z4998 u76 76),(R Z506 u76 76),(R Z506 u76 76)⟩,⟨Z1814,(R Z5781 u36 36),Z1814,Z1814⟩,⟨(R u113 Z2943 113),(R Z7182 u82 82),(R u113 Z2943 113),(R u113 Z2943 113)⟩,Z3994⟩,⟨⟨(R u15 Z762 15),Z5144,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R (R u106 (R Z2184 u98 98) 106) u108 108),(R (R Z6064 u70 70) u98 98),(R (R u106 (R Z2184 u98 98) 106) u108 108),(R (R u106 (R Z2184 u98 98) 106) u108 108)⟩,⟨(R u127 Z3163 127),(R Z7811 u108 108),(R u127 Z3163 127),(R u127 Z3163 127)⟩,Z4370⟩,⟨⟨Z1235,(R Z5289 u84 84),Z1235,Z1235⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6280,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,Z3328,Z4716⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4757,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1298,Z5460,Z1298,Z1298⟩,⟨(R u49 Z2516 49),(R Z6444 u118 118),(R u49 Z2516 49),(R u49 Z2516 49)⟩,Z3462⟩,⟨⟨(R u15 Z320 15),(R Z4919 u76 76),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R u94 (R u86 Z1544 86) 94),(R Z5715 u36 36),(R u94 (R u86 Z1544 86) 94),(R u94 (R u86 Z1544 86) 94)⟩,⟨(R u49 Z2707 49),(R Z6900 u70 70),(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3745⟩,⟨⟨(R u15 Z621 15),(R (R Z5021 u38 38) u76 76),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1913,Z5823,Z1913,Z1913⟩,⟨(R u106 Z3007 106),(R Z7264 u82 82),(R u106 Z3007 106),(R u106 Z3007 106)⟩,(R Z4078 u76 76)⟩,⟨⟨(R Z887 u22 22),(R (R Z5225 u36 36) u84 84),(R Z887 u22 22),(R Z887 u22 22)⟩,⟨Z2252,(R Z6132 u98 98),Z2252,Z2252⟩,(R u127 Z3248 127),Z4462⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4813,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1388 u92 92),Z5539,(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨(R u113 Z2538 113),(R (R Z6563 u98 98) u118 118),(R u113 Z2538 113),(R u113 Z2538 113)⟩,Z3538⟩,⟨⟨Z406,(R Z4955 u76 76),Z406,Z406⟩,⟨(R u94 (R u88 Z1647 88) 94),Z5739,(R u94 (R u88 Z1647 88) 94),(R u94 (R u88 Z1647 88) 94)⟩,⟨(R u127 Z2837 127),(R (R Z6998 u70 70) u98 98),(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3817⟩,⟨⟨(R Z696 u30 30),(R Z5045 u76 76),(R Z696 u30 30),(R Z696 u30 30)⟩,⟨(R Z2024 u104 104),Z5890,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u127 Z3062 127),(R Z7359 u98 98),(R u127 Z3062 127),(R u127 Z3062 127)⟩,(R Z4156 u38 38)⟩,⟨⟨Z974,(R Z5255 u84 84),Z974,Z974⟩,⟨Z2339,(R Z6183 u82 82),Z2339,Z2339⟩,(R u63 Z3266 63),(R Z4574 u36 36)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4837,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u28 Z1406 28),Z5577,(R u28 Z1406 28),(R u28 Z1406 28)⟩,⟨(R u49 Z2597 49),(R (R Z6682 u108 108) u118 118),(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3620⟩,⟨⟨Z459,(R (R Z4982 u38 38) u76 76),Z459,Z459⟩,⟨(R Z1786 u36 36),(R (R Z5760 u36 36) u38 38),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u88 Z2892 88),(R (R Z7132 u98 98) u108 108),(R u88 Z2892 88),(R u88 Z2892 88)⟩,Z3874⟩,⟨⟨(R u79 Z746 79),(R Z5069 u84 84),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R Z2108 u42 42),Z6028,(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R (R Z3123 u92 92) u108 108),(R (R Z7736 u98 98) u108 108),(R (R Z3123 u92 92) u108 108),(R (R Z3123 u92 92) u108 108)⟩,(R Z4238 u84 84)⟩,⟨⟨(R Z1154 u24 24),(R (R Z5274 u36 36) u84 84),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R u106 Z2380 106),(R Z6232 u82 82),(R u106 Z2380 106),(R u106 Z2380 106)⟩,(R u127 Z3299 127),Z4634⟩⟩,⟨⟨⟨(R u1 Z201 1),(R Z4873 u38 38),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u94 Z1479 94),(R (R Z5608 u36 36) u38 38),(R u94 Z1479 94),(R u94 Z1479 94)⟩,⟨(R Z2668 u36 36),(R Z6751 u82 82),(R Z2668 u36 36),(R Z2668 u36 36)⟩,Z3691⟩,⟨⟨(R u15 Z519 15),(R (R Z5003 u38 38) u76 76),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R (R (R Z1865 u98 98) u104 104) u108 108),(R Z5786 u36 36),(R (R (R Z1865 u98 98) u104 104) u108 108),(R (R (R Z1865 u98 98) u104 104) u108 108)⟩,⟨(R u113 Z2953 113),(R Z7187 u82 82),(R u113 Z2953 113),(R u113 Z2953 113)⟩,(R Z4014 u38 38)⟩,⟨⟨(R u15 Z766 15),(R (R Z5148 u36 36) u38 38),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z2189,(R (R Z6082 u70 70) u108 108),Z2189,Z2189⟩,Z3175,Z4400⟩,⟨⟨Z1259,(R Z5299 u84 84),Z1259,Z1259⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6290,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,Z3357,(R Z4736 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4741 u36 36) u76 76),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1274,(R Z5304 u84 84),Z1274,Z1274⟩,⟨Z2477,(R Z6316 u85 85),Z2477,Z2477⟩,Z3380⟩,⟨⟨Z249,Z4898,Z249,Z249⟩,⟨(R u94 Z1530 94),(R Z5653 u36 36),(R u94 Z1530 94),(R u94 Z1530 94)⟩,⟨Z2679,(R Z6763 u82 82),Z2679,Z2679⟩,Z3703⟩,⟨⟨(R u79 Z555 79),(R Z5009 u76 76),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1871,(R Z5802 u38 38),Z1871,Z1871⟩,⟨Z2965,(R (R Z7222 u82 82) u108 108),Z2965,Z2965⟩,Z4042⟩,⟨⟨(R u79 Z788 79),(R Z5157 u38 38),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z2214,(R Z6099 u70 70),Z2214,Z2214⟩,(R Z3200 u30 30),Z4411⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4774 u36 36) u84 84),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u94 Z1320 94),Z5506,(R u94 Z1320 94),(R u94 Z1320 94)⟩,⟨(R u113 Z2527 113),(R Z6546 u98 98),(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3491⟩,⟨⟨(R u79 Z341 79),(R (R Z4925 u76 76) u84 84),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5721 u38 38),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨Z2755,(R (R Z6914 u70 70) u82 82),Z2755,Z2755⟩,Z3759⟩,⟨⟨(R u79 Z648 79),(R (R Z5027 u38 38) u76 76),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R (R (R (R Z1973 u70 70) u98 98) u104 104) u118 118),Z5833,(R (R (R (R Z1973 u70 70) u98 98) u104 104) u118 118),(R (R (R (R Z1973 u70 70) u98 98) u104 104) u118 118)⟩,⟨(R u63 Z3024 63),(R (R (R Z7285 u82 82) u108 108) u118 118),(R u63 Z3024 63),(R u63 Z3024 63)⟩,(R Z4092 u76 76)⟩,⟨⟨Z936,(R Z5236 u84 84),Z936,Z936⟩,⟨(R (R Z2268 u36 36) u42 42),(R Z6152 u108 108),(R (R Z2268 u36 36) u42 42),(R (R Z2268 u36 36) u42 42)⟩,(R u127 Z3253 127),(R Z4518 u38 38)⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4818,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u28 Z1395 28),(R Z5551 u38 38),(R u28 Z1395 28),(R u28 Z1395 28)⟩,⟨(R u49 Z2544 49),Z6579,(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3553⟩,⟨⟨(R u1 Z421 1),(R Z4968 u76 76),(R u1 Z421 1),(R u1 Z421 1)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5747,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u127 Z2849 127),(R Z7040 u82 82),(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3842⟩,⟨⟨(R u94 Z713 94),(R Z5051 u76 76),(R u94 Z713 94),(R u94 Z713 94)⟩,⟨(R u40 Z2038 40),(R Z5963 u82 82),(R u40 Z2038 40),(R u40 Z2038 40)⟩,⟨(R u28 Z3087 28),(R Z7422 u85 85),(R u28 Z3087 28),(R u28 Z3087 28)⟩,(R Z4202 u84 84)⟩,⟨⟨Z986,(R Z5262 u84 84),Z986,Z986⟩,⟨Z2347,(R Z6200 u82 82),Z2347,Z2347⟩,(R u63 Z3271 63),(R Z4590 u38 38)⟩⟩,⟨⟨⟨Z158,Z4854,Z158,Z158⟩,⟨(R u28 Z1411 28),Z5583,(R u28 Z1411 28),(R u28 Z1411 28)⟩,⟨(R u113 Z2621 113),(R Z6688 u108 108),(R u113 Z2621 113),(R u113 Z2621 113)⟩,Z3639⟩,⟨⟨(R Z481 u42 42),(R Z4988 u76 76),(R Z481 u42 42),(R Z481 u42 42)⟩,⟨Z1797,(R Z5766 u36 36),Z1797,Z1797⟩,⟨(R u49 Z2917 49),(R (R Z7165 u108 108) u118 118),(R u49 Z2917 49),(R u49 Z2917 49)⟩,Z3881⟩,⟨⟨(R u79 Z752 79),Z5112,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u106 Z2116 106),(R (R Z6035 u70 70) u82 82),(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨(R u63 Z3137 63),(R (R Z7759 u98 98) u108 108),(R u63 Z3137 63),(R u63 Z3137 63)⟩,(R Z4250 u84 84)⟩,⟨⟨(R u88 (R u86 Z1211 86) 88),(R (R Z5281 u38 38) u84 84),(R u88 (R u86 Z1211 86) 88),(R u88 (R u86 Z1211 86) 88)⟩,⟨Z2388,(R Z6254 u98 98),Z2388,Z2388⟩,Z3320,Z4678⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4746 u76 76),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1286,(R Z5309 u84 84),Z1286,Z1286⟩,⟨(R Z2504 u104 104),(R Z6340 u85 85),(R Z2504 u104 104),(R Z2504 u104 104)⟩,Z3418⟩,⟨⟨(R (R Z272 u22 22) u38 38),(R Z4910 u76 76),(R (R Z272 u22 22) u38 38),(R (R Z272 u22 22) u38 38)⟩,⟨(R u94 (R u86 Z1537 86) 94),Z5661,(R u94 (R u86 Z1537 86) 94),(R u94 (R u86 Z1537 86) 94)⟩,⟨Z2687,(R Z6777 u118 118),Z2687,Z2687⟩,Z3726⟩,⟨⟨Z569,(R (R Z5013 u36 36) u76 76),Z569,Z569⟩,⟨Z1900,(R Z5809 u38 38),Z1900,Z1900⟩,⟨(R u106 Z2994 106),(R (R Z7248 u82 82) u98 98),(R u106 Z2994 106),(R u106 Z2994 106)⟩,(R (R Z4056 u76 76) u84 84)⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z5163 u38 38),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R Z2236 u108 108),Z6106,(R Z2236 u108 108),(R Z2236 u108 108)⟩,Z3215,(R Z4434 u38 38)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4780 u84 84),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R Z1338 u82 82) u92 92),Z5519,(R (R Z1338 u82 82) u92 92),(R (R Z1338 u82 82) u92 92)⟩,⟨(R u113 Z2531 113),(R (R Z6551 u98 98) u108 108),(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3498⟩,⟨⟨Z353,(R (R Z4929 u76 76) u84 84),Z353,Z353⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5726,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R (R Z2778 u22 22) u38 38),(R Z6929 u70 70),(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩,Z3767⟩,⟨⟨Z671,(R Z5032 u76 76),Z671,Z671⟩,⟨(R u40 Z1978 40),Z5855,(R u40 Z1978 40),(R u40 Z1978 40)⟩,⟨(R u127 Z3045 127),(R Z7291 u82 82),(R u127 Z3045 127),(R u127 Z3045 127)⟩,(R Z4109 u76 76)⟩,⟨⟨Z961,(R Z5243 u84 84),Z961,Z961⟩,⟨Z2318,Z6167,Z2318,Z2318⟩,(R u127 Z3258 127),Z4542⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4823,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u28 Z1399 28),(R Z5556 u38 38),(R u28 Z1399 28),(R u28 Z1399 28)⟩,⟨(R u49 Z2548 49),(R Z6595 u118 118),(R u49 Z2548 49),(R u49 Z2548 49)⟩,Z3595⟩,⟨⟨(R u65 Z440 65),(R Z4974 u76 76),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R (R (R Z1734 u36 36) u38 38) u42 42),Z5751,(R (R (R Z1734 u36 36) u38 38) u42 42),(R (R (R Z1734 u36 36) u38 38) u42 42)⟩,⟨Z2859,(R (R Z7051 u82 82) u118 118),Z2859,Z2859⟩,Z3849⟩,⟨⟨(R u15 Z730 15),(R Z5055 u76 76),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u40 (R (R Z2051 u36 36) u38 38) 40),(R Z5992 u98 98),(R u40 (R (R Z2051 u36 36) u38 38) 40),(R u40 (R (R Z2051 u36 36) u38 38) 40)⟩,⟨Z3099,(R (R Z7482 u85 85) u108 108),Z3099,Z3099⟩,(R Z4211 u84 84)⟩,⟨⟨Z1038,(R Z5266 u84 84),Z1038,Z1038⟩,⟨Z2358,(R (R Z6216 u82 82) u108 108),Z2358,Z2358⟩,(R u127 Z3291 127),(R Z4604 u38 38)⟩⟩,⟨⟨⟨Z180,Z4858,Z180,Z180⟩,⟨(R u28 Z1415 28),(R Z5598 u36 36),(R u28 Z1415 28),(R u28 Z1415 28)⟩,⟨(R u113 Z2632 113),(R Z6704 u118 118),(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3647⟩,⟨⟨(R u106 Z503 106),(R (R Z4992 u36 36) u76 76),(R u106 Z503 106),(R u106 Z503 106)⟩,⟨Z1808,(R Z5776 u36 36),Z1808,Z1808⟩,⟨(R u49 Z2927 49),(R Z7175 u82 82),(R u49 Z2927 49),(R u49 Z2927 49)⟩,Z3978⟩,⟨⟨(R u15 Z759 15),(R Z5139 u38 38),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u106 Z2172 106),(R Z6052 u70 70),(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨(R u127 Z3152 127),(R (R Z7766 u98 98) u118 118),(R u127 Z3152 127),(R u127 Z3152 127)⟩,Z4354⟩,⟨⟨(R u88 (R u86 Z1223 86) 88),(R Z5286 u84 84),(R u88 (R u86 Z1223 86) 88),(R u88 (R u86 Z1223 86) 88)⟩,⟨(R u106 Z2392 106),Z6270,(R u106 Z2392 106),(R u106 Z2392 106)⟩,Z3325,Z4694⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4750 u76 76),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u28 Z1291 28),Z5418,(R u28 Z1291 28),(R u28 Z1291 28)⟩,⟨(R u49 Z2511 49),Z6416,(R u49 Z2511 49),(R u49 Z2511 49)⟩,Z3456⟩,⟨⟨(R u15 Z315 15),(R Z4916 u76 76),(R u15 Z315 15),(R u15 Z315 15)⟩,⟨(R u94 (R u86 Z1541 86) 94),(R Z5712 u36 36),(R u94 (R u86 Z1541 86) 94),(R u94 (R u86 Z1541 86) 94)⟩,⟨(R Z2698 u84 84),(R Z6851 u108 108),(R Z2698 u84 84),(R Z2698 u84 84)⟩,Z3735⟩,⟨⟨(R u28 Z581 28),(R (R Z5018 u36 36) u76 76),(R u28 Z581 28),(R u28 Z581 28)⟩,⟨Z1907,(R Z5813 u38 38),Z1907,Z1907⟩,⟨Z3004,(R (R (R Z7255 u82 82) u98 98) u118 118),Z3004,Z3004⟩,(R Z4070 u76 76)⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z5220 u84 84),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z2241,Z6120,Z2241,Z2241⟩,(R Z3224 u118 118),Z4454⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4799,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1357,(R Z5533 u38 38),Z1357,Z1357⟩,⟨(R u113 Z2535 113),(R Z6559 u98 98),(R u113 Z2535 113),(R u113 Z2535 113)⟩,Z3517⟩,⟨⟨(R u88 Z385 88),(R (R Z4934 u76 76) u84 84),(R u88 Z385 88),(R u88 Z385 88)⟩,⟨Z1606,Z5730,Z1606,Z1606⟩,⟨(R u63 Z2824 63),(R (R Z6992 u70 70) u98 98),(R u63 Z2824 63),(R u63 Z2824 63)⟩,Z3810⟩,⟨⟨Z693,(R Z5042 u76 76),Z693,Z693⟩,⟨Z2015,Z5864,Z2015,Z2015⟩,⟨(R u127 Z3056 127),Z7329,(R u127 Z3056 127),(R u127 Z3056 127)⟩,(R Z4122 u84 84)⟩,⟨⟨(R Z967 u84 84),(R (R Z5248 u36 36) u84 84),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z2329,(R Z6172 u82 82),Z2329,Z2329⟩,(R u127 Z3263 127),(R Z4560 u36 36)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4829 u38 38),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u28 Z1403 28),Z5563,(R u28 Z1403 28),(R u28 Z1403 28)⟩,⟨(R u113 Z2569 113),(R Z6668 u118 118),(R u113 Z2569 113),(R u113 Z2569 113)⟩,Z3616⟩,⟨⟨(R u65 Z449 65),(R Z4978 u76 76),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1765,(R (R Z5757 u36 36) u38 38),Z1765,Z1765⟩,⟨(R u40 Z2873 40),(R (R Z7077 u85 85) u108 108),(R u40 Z2873 40),(R u40 Z2873 40)⟩,Z3866⟩,⟨⟨(R u79 Z743 79),(R (R Z5064 u38 38) u84 84),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R Z2104 u42 42),(R Z6023 u118 118),(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨(R (R Z3120 u92 92) u108 108),(R Z7626 u108 108),(R (R Z3120 u92 92) u108 108),(R (R Z3120 u92 92) u108 108)⟩,(R Z4224 u84 84)⟩,⟨⟨Z1141,(R (R Z5271 u36 36) u84 84),Z1141,Z1141⟩,⟨Z2376,(R (R Z6227 u82 82) u118 118),Z2376,Z2376⟩,(R u127 Z3296 127),(R Z4612 u38 38)⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u84 84),(R Z4865 u36 36),(R (R Z193 u76 76) u84 84),(R (R Z193 u76 76) u84 84)⟩,⟨Z1465,Z5605,Z1465,Z1465⟩,⟨(R u113 Z2636 113),(R Z6731 u82 82),(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3670⟩,⟨⟨Z512,(R Z4999 u76 76),Z512,Z512⟩,⟨Z1815,(R Z5783 u36 36),Z1815,Z1815⟩,⟨(R u113 Z2946 113),(R (R Z7183 u82 82) u108 108),(R u113 Z2946 113),(R u113 Z2946 113)⟩,Z3998⟩,⟨⟨(R u15 Z763 15),Z5145,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R (R u106 Z2185 106) u108 108),(R Z6068 u70 70),(R (R u106 Z2185 106) u108 108),(R (R u106 Z2185 106) u108 108)⟩,⟨(R u127 Z3164 127),(R (R Z7844 u108 108) u118 118),(R u127 Z3164 127),(R u127 Z3164 127)⟩,(R Z4386 u38 38)⟩,⟨⟨Z1236,(R Z5290 u84 84),Z1236,Z1236⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6284,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,Z3342,Z4722⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4759 u38 38),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u28 Z1302 28),Z5462,(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨(R u49 Z2521 49),Z6448,(R u49 Z2521 49),(R u49 Z2521 49)⟩,Z3465⟩,⟨⟨(R u79 Z328 79),(R Z4920 u76 76),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R u94 Z1545 94),(R Z5716 u36 36),(R u94 Z1545 94),(R u94 Z1545 94)⟩,⟨(R u49 Z2719 49),(R (R Z6901 u70 70) u82 82),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3746⟩,⟨⟨(R u15 Z622 15),(R (R Z5023 u38 38) u76 76),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1922,Z5824,Z1922,Z1922⟩,⟨(R u106 Z3008 106),(R (R Z7267 u82 82) u108 108),(R u106 Z3008 106),(R u106 Z3008 106)⟩,(R Z4079 u76 76)⟩,⟨⟨Z888,(R (R Z5226 u38 38) u84 84),Z888,Z888⟩,⟨Z2261,Z6136,Z2261,Z2261⟩,(R u127 Z3249 127),Z4464⟩⟩,⟨⟨⟨(R (R (R Z87 u70 70) u82 82) u98 98),Z4814,(R (R (R Z87 u70 70) u82 82) u98 98),(R (R (R Z87 u70 70) u82 82) u98 98)⟩,⟨(R Z1389 u92 92),Z5540,(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨(R u113 Z2540 113),(R (R Z6564 u98 98) u118 118),(R u113 Z2540 113),(R u113 Z2540 113)⟩,Z3539⟩,⟨⟨(R u1 Z408 1),(R Z4960 u76 76),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5740,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u127 Z2840 127),(R (R (R Z6999 u70 70) u98 98) u118 118),(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3823⟩,⟨⟨(R Z697 u30 30),(R Z5046 u76 76),(R Z697 u30 30),(R Z697 u30 30)⟩,⟨(R Z2025 u104 104),(R Z5915 u98 98),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u127 Z3063 127),(R (R Z7360 u98 98) u118 118),(R u127 Z3063 127),(R u127 Z3063 127)⟩,Z4168⟩,⟨⟨(R u28 Z978 28),(R Z5256 u84 84),(R u28 Z978 28),(R u28 Z978 28)⟩,⟨Z2342,(R Z6184 u82 82),Z2342,Z2342⟩,(R u63 Z3267 63),(R Z4577 u36 36)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4849 u36 36),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u28 Z1407 28),Z5578,(R u28 Z1407 28),(R u28 Z1407 28)⟩,⟨(R u49 Z2598 49),(R (R Z6683 u108 108) u118 118),(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3632⟩,⟨⟨Z470,(R Z4983 u76 76),Z470,Z470⟩,⟨(R Z1787 u36 36),(R Z5762 u36 36),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u88 Z2903 88),(R Z7134 u98 98),(R u88 Z2903 88),(R u88 Z2903 88)⟩,Z3875⟩,⟨⟨(R u79 Z747 79),(R Z5070 u84 84),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u106 Z2110 106),(R Z6030 u70 70),(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨Z3124,(R (R Z7743 u98 98) u108 108),Z3124,Z3124⟩,(R Z4241 u84 84)⟩,⟨⟨(R u88 Z1161 88),(R (R Z5275 u36 36) u84 84),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨(R u106 Z2381 106),(R Z6234 u85 85),(R u106 Z2381 106),(R u106 Z2381 106)⟩,(R u127 Z3300 127),Z4638⟩⟩,⟨⟨⟨(R u1 Z213 1),(R Z4874 u38 38),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u94 Z1480 94),(R Z5621 u38 38),(R u94 Z1480 94),(R u94 Z1480 94)⟩,⟨Z2669,(R (R Z6759 u82 82) u108 108),Z2669,Z2669⟩,Z3692⟩,⟨⟨(R u15 Z530 15),(R Z5004 u76 76),(R u15 Z530 15),(R u15 Z530 15)⟩,⟨(R (R (R Z1866 u98 98) u104 104) u108 108),(R Z5787 u36 36),(R (R (R Z1866 u98 98) u104 104) u108 108),(R (R (R Z1866 u98 98) u104 104) u108 108)⟩,⟨(R u113 Z2955 113),(R (R Z7196 u82 82) u85 85),(R u113 Z2955 113),(R u113 Z2955 113)⟩,(R Z4016 u38 38)⟩,⟨⟨(R u15 Z767 15),(R Z5149 u36 36),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z2191,(R Z6087 u70 70),Z2191,Z2191⟩,Z3177,Z4404⟩,⟨⟨Z1262,(R Z5300 u84 84),Z1262,Z1262⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6292,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,Z3372,(R Z4737 u76 76)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p18461 ok18461)
