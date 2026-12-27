import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1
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
private def s36481 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3375445) (lf 9002956940865608237068) (lf 57349)) (node (lf 221199) (lf 4832387136) (lf 221199) (lf 221199)) (node (lf 51132458639373) (lf 1116992771199516718) (lf 51132458639373) (lf 51132458639373)) (node (lf 1657386792662171752) (lf 105013293056020) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 40133852209159) (lf 3383707) (lf 945863679390810148) (lf 40133852209159)) (node (lf 32438747488267) (lf 918817891967762448) (lf 32438747488267) (lf 32438747488267)) (node (lf 12618104422856248573974) (lf 117659824472136) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 13872528070710259515448) (lf 108864469516344) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 10035172900632860393480) (lf 927848735823216664) (lf 107764085456946) (lf 10035172900632860393480)) (node (lf 100617327796375) (lf 7526974227183351070744) (lf 100617327796375) (lf 100617327796375)) (node (lf 1827031) (lf 1116994970222919738) (lf 1827031) (lf 1827031)) (node (lf 8658034785) (lf 15838576735) (lf 8658034785) (lf 8658034785))) (node (node (lf 31338296188937) (lf 123158389325870) (lf 7453376426261984362564) (lf 31338296188937)) (node (lf 55531042086981) (lf 819754098697355292) (lf 55531042086981) (lf 55531042086981)) (node (lf 16577781927) (lf 123152819290196) (lf 16577781927) (lf 16577781927)) (node (lf 3309863) (lf 9002893888271801679880) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1597573) (lf 3342685) (lf 990873288056438804) (lf 1597573)) (node (lf 1564815) (lf 136352529055808) (lf 1564815) (lf 1564815)) (node (lf 1062970472097464460) (lf 123151745351726) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 16577880275) (lf 97862910623780) (lf 16577880275) (lf 16577880275))) (node (node (lf 5033271307) (lf 13086916643) (lf 1062970465587003428) (lf 5033271307)) (node (lf 61026049810471) (lf 123151745138704) (lf 61026049810471) (lf 61026049810471)) (node (lf 136354475983000) (lf 119858847760468) (lf 136354475983000) (lf 136354475983000)) (node (lf 8255135803) (lf 127556167467068) (lf 8255135803) (lf 8255135803))) (node (node (lf 14161207443) (lf 819744752848519196) (lf 13153894456) (lf 14161207443)) (node (lf 33539064487979) (lf 981883685014552600) (lf 33539064487979) (lf 33539064487979)) (node (lf 942187) (lf 7516782656) (lf 942187) (lf 942187)) (node (lf 3350935) (lf 1099008064269221996) (lf 3350935) (lf 3350935))) (node (node (lf 1946378259) (lf 12080283715) (lf 8560235113882099269700) (lf 1946378259)) (node (lf 98530627489893313900199942) (lf 819740901605031964) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1925227) (lf 801715506838388744) (lf 1925227) (lf 1925227)) (node (lf 3359031) (lf 666609713080860684) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1409392645) (lf 3211625) (lf 129752305074196) (lf 1409392645)) (node (lf 123156108116120) (lf 1117004870861127756) (lf 123156108116120) (lf 123156108116120)) (node (lf 50033618231379) (lf 136347495825454) (lf 50033618231379) (lf 50033618231379)) (node (lf 16443662517) (lf 122610311200804) (lf 16443662517) (lf 16443662517))) (node (node (lf 1155085) (lf 13086752784) (lf 7748515307749944885286) (lf 1155085)) (node (lf 102816485367955) (lf 100060390408208) (lf 102816485367955) (lf 102816485367955)) (node (lf 1810525) (lf 9150422830154240180278) (lf 1810525) (lf 1810525)) (node (lf 16443613405) (lf 1098986074036666436) (lf 16443613405) (lf 16443613405))) (node (node (lf 99516071190675) (lf 963859940924637212) (lf 15838576696) (lf 99516071190675)) (node (lf 1126004372998078618) (lf 918817891968090136) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 8929278100447367282850) (lf 927853678659469384) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3457297) (lf 8117233999950018412552) (lf 3457297) (lf 3457297))) (node (node (lf 1286173) (lf 107214598045750) (lf 129755928952906) (lf 1286173)) (node (lf 1477237857281687620) (lf 918820091528314908) (lf 1477237857281687620) (lf 1477237857281687620)) (node (lf 15772246187) (lf 1062972116733624328) (lf 15772246187) (lf 15772246187)) (node (lf 3506497) (lf 93467883945996) (lf 3506497) (lf 3506497)))) (node (node (node (lf 4764803079) (lf 3178869) (lf 107756703383588) (lf 4764803079)) (node (lf 56628540203047) (lf 117660831318102) (lf 56628540203047) (lf 56628540203047)) (node (lf 51132995625029) (lf 981886985428484154) (lf 51132995625029) (lf 51132995625029)) (node (lf 16712130775) (lf 14966669354) (lf 16712130775) (lf 16712130775))) (node (node (lf 13758472325) (lf 136352529055760) (lf 8560172049193664806954) (lf 13758472325)) (node (lf 134152566751380) (lf 112155286896656) (lf 134152566751380) (lf 134152566751380)) (node (lf 123709890977949) (lf 8265069186607118663734) (lf 123709890977949) (lf 123709890977949)) (node (lf 2105591) (lf 990902981514461258) (lf 2105591) (lf 2105591))) (node (node (lf 5838675991) (lf 102265520603182) (lf 13288128572) (lf 5838675991)) (node (lf 96718788228421268288241696) (lf 9150512885654113337368) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 15906676933) (lf 981896874993287244) (lf 15906676933) (lf 15906676933)) (node (lf 3522845) (lf 7231889363602151653384) (lf 3522845) (lf 3522845))) (node (node (lf 121506572230797) (lf 107214866546746) (lf 9003056058540317540434) (lf 121506572230797)) (node (lf 129206375243915) (lf 102266661453870) (lf 129206375243915) (lf 129206375243915)) (node (lf 1941709) (lf 12818939916) (lf 1941709) (lf 1941709)) (node (lf 3162443) (lf 107761535320076) (lf 3162443) (lf 3162443))))) (node (node (node (node (lf 548869) (lf 3408215) (lf 81367887282196) (lf 548869)) (node (lf 1319067) (lf 112163272884288) (lf 1319067) (lf 1319067)) (node (lf 130305886871749) (lf 102260219002926) (lf 130305886871749) (lf 130305886871749)) (node (lf 1990771) (lf 909832138022010900) (lf 1990771) (lf 1990771))) (node (node (lf 40133852274697) (lf 3506559) (lf 13288128548) (lf 40133852274697)) (node (lf 10994736874783047434250) (lf 98966515712016) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 16577650887) (lf 927853685504589900) (lf 16577650887) (lf 16577650887)) (node (lf 136905775554793) (lf 1826872) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 1224996691971768328) (lf 1008895936929988632) (lf 120958225186866) (lf 1224996691971768328)) (node (lf 1107989974220161174) (lf 83567179055128) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 1585320401457348640) (lf 9150503897146556252218) (lf 1585320401457348640) (lf 1585320401457348640)) (node (lf 8657838145) (lf 16376389748) (lf 8657838145) (lf 8657838145))) (node (node (lf 10330428896601853558792) (lf 136350381572142) (lf 8707755023276515573828) (lf 10330428896601853558792)) (node (lf 97926681115941660810297348) (lf 918833290499686428) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 66528037642343) (lf 105013293342740) (lf 66528037642343) (lf 66528037642343)) (node (lf 3244331) (lf 9002902895471056437256) (lf 3244331) (lf 3244331)))) (node (node (node (lf 1597575) (lf 3440993) (lf 1062930883168141332) (lf 1597575)) (node (lf 2214830097) (lf 119859854393416) (lf 2214830097) (lf 2214830097)) (node (lf 12322920488879339945998) (lf 112157702848558) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 16309182643) (lf 14965768228) (lf 16309182643) (lf 16309182643))) (node (node (lf 5033517067) (lf 107212584452112) (lf 765703200144965670) (lf 5033517067)) (node (lf 11142328850567594852366) (lf 102266661453840) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 104576584825608357357961242) (lf 981902378591273046) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 2056379) (lf 1004413780731969604) (lf 2056379) (lf 2056379))) (node (node (lf 7748434236364146507923) (lf 89620667170844) (lf 1098986069003108408) (lf 7748434236364146507923)) (node (lf 67624059232283) (lf 6863008534118911098904) (lf 67624059232283) (lf 67624059232283)) (node (lf 1925349) (lf 981896874993221696) (lf 1925349) (lf 1925349)) (node (lf 3211529) (lf 7231754255613330292744) (lf 3211529) (lf 3211529))) (node (node (lf 3959644171) (lf 119859855130714) (lf 9003056050843736145988) (lf 3959644171)) (node (lf 127008023109831) (lf 918820090991345692) (lf 127008023109831) (lf 127008023109831)) (node (lf 7315742763) (lf 891817738707189768) (lf 7315742763) (lf 7315742763)) (node (lf 3211577) (lf 81373255860236) (lf 3211577) (lf 3211577)))) (node (node (node (lf 4630683653) (lf 3178861) (lf 882796790993436708) (lf 4630683653)) (node (lf 352291) (lf 1008919579315667022) (lf 352291) (lf 352291)) (node (lf 63227757748243) (lf 918834391621926966) (lf 63227757748243) (lf 63227757748243)) (node (lf 16443547829) (lf 134153237332004) (lf 16443547829) (lf 16443547829))) (node (node (lf 15944059559941) (lf 113262784528400) (lf 9002902911963730853926) (lf 15944059559941)) (node (lf 133602945163411) (lf 1008906378532012048) (lf 133602945163411) (lf 133602945163411)) (node (lf 51133398294605) (lf 100061195796534) (lf 51133398294605) (lf 51133398294605)) (node (lf 140754267504860) (lf 13288333382) (lf 140754267504860) (lf 140754267504860))) (node (node (lf 99516071190661) (lf 1008895937198424092) (lf 1044956066809086008) (lf 99516071190661)) (node (lf 173727132655674) (lf 83570400428056) (lf 173727132655674) (lf 173727132655674)) (node (lf 7047258181) (lf 1008918473160097864) (lf 7047258181) (lf 7047258181)) (node (lf 3178773) (lf 747672307484622856) (lf 3178773) (lf 3178773))) (node (node (lf 33537050976269) (lf 927848737836482614) (lf 120960372670546) (lf 33537050976269)) (node (lf 58829174317131) (lf 918820093407363100) (lf 58829174317131) (lf 58829174317131)) (node (lf 62129722662989) (lf 1004384090159480844) (lf 62129722662989) (lf 62129722662989)) (node (lf 3195205) (lf 882782497342423052) (lf 3195205) (lf 3195205)))) (node (node (node (lf 10134560903) (lf 3342709) (lf 115454224302116) (lf 10134560903)) (node (lf 10847144912192639614982) (lf 1117012567442522202) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 46734814781461) (lf 12080185408) (lf 46734814781461) (lf 46734814781461)) (node (lf 16577781975) (lf 1004410480989077554) (lf 16577781975) (lf 16577781975))) (node (node (lf 1140973579) (lf 107214464548888) (lf 8560181056392919564330) (lf 1140973579)) (node (lf 31339772796951) (lf 136347495497744) (lf 31339772796951) (lf 31339772796951)) (node (lf 15101305037) (lf 1116992771199762486) (lf 15101305037) (lf 15101305037)) (node (lf 2056439) (lf 1098989372571549770) (lf 2056439) (lf 2056439))) (node (node (lf 10268893319) (lf 10939334702) (lf 990902974870536252) (lf 10268893319)) (node (lf 565315) (lf 9150593950447406153752) (lf 565315) (lf 565315)) (node (lf 7047274567) (lf 8265105227498765598796) (lf 7047274567) (lf 7047274567)) (node (lf 3490079) (lf 1098953083654176776) (lf 3490079) (lf 3490079))) (node (node (lf 121506572181645) (lf 927848738104918074) (lf 121506572181645) (lf 121506572181645)) (node (lf 8043708269824413548682) (lf 113261777895470) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 7584211023) (lf 1004418175020449804) (lf 7584211023) (lf 7584211023)) (node (lf 3359055) (lf 9002893890470824935436) (lf 3359055) (lf 3359055))))) (node (node (node (node (lf 155659) (lf 3359067) (lf 990873288056274964) (lf 155659)) (node (lf 1826977) (lf 117660831105088) (lf 1826977) (lf 1826977)) (node (lf 130305886871693) (lf 4832362542) (lf 130305886871693) (lf 130305886871693)) (node (lf 7986896947) (lf 14966489108) (lf 7986896947) (lf 7986896947))) (node (node (lf 9740205143287027277828) (lf 89620398759960) (lf 990902974870536228) (lf 9740205143287027277828)) (node (lf 15771984011) (lf 927827290380009488) (lf 15771984011) (lf 15771984011)) (node (lf 16711950551) (lf 1008918478797406284) (lf 16711950551) (lf 16711950551)) (node (lf 17249018101) (lf 129755190755384) (lf 17249018101) (lf 17249018101))) (node (node (lf 5570256915) (lf 1116982327987077144) (lf 108856349261880) (lf 5570256915)) (node (lf 66524816023607) (lf 1116976278525034520) (lf 66524816023607) (lf 66524816023607)) (node (lf 17248821469) (lf 1116994970223018042) (lf 17248821469) (lf 17248821469)) (node (lf 3162371) (lf 1062964973599031378) (lf 3162371) (lf 3162371))) (node (node (lf 10268893333) (lf 102266662314042) (lf 8117477227315245695044) (lf 10268893333)) (node (lf 112163408068740) (lf 981883685282988060) (lf 112163408068740) (lf 112163408068740)) (node (lf 62129454227529) (lf 1564767) (lf 62129454227529) (lf 62129454227529)) (node (lf 3359023) (lf 127552476479496) (lf 3359023) (lf 3359023)))) (node (node (node (lf 1335443) (lf 3539297) (lf 8117450179329202356244) (lf 1335443)) (node (lf 4362346521) (lf 112155823800387) (lf 4362346521) (lf 4362346521)) (node (lf 131405532717199) (lf 1117005965339246638) (lf 131405532717199) (lf 131405532717199)) (node (lf 66528306045013) (lf 111063492804644) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 11476770955) (lf 13086605328) (lf 91263492096038) (lf 11476770955)) (node (lf 63225878470707) (lf 113261777895440) (lf 63225878470707) (lf 63225878470707)) (node (lf 121510733439131) (lf 1117012566435889242) (lf 121510733439131) (lf 121510733439131)) (node (lf 16846250171) (lf 14966882372) (lf 16846250171) (lf 16846250171))) (node (node (lf 46730922074117) (lf 918820090991108124) (lf 1098987168514752568) (lf 46730922074117)) (node (lf 67623924883483) (lf 7600878297068635340824) (lf 67623924883483) (lf 67623924883483)) (node (lf 1925351) (lf 1008919572671742016) (lf 1925351) (lf 1925351)) (node (lf 3522827) (lf 8117197971152999383048) (lf 3522827) (lf 3522827))) (node (node (lf 12550643867) (lf 13087703152) (lf 120959567364166) (lf 12550643867)) (node (lf 963883583311200390) (lf 1116978477548437532) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 16040960235) (lf 9127583752) (lf 16040960235) (lf 16040960235)) (node (lf 3178813) (lf 76969572335628) (lf 3178813) (lf 3178813)))) (node (node (node (lf 13221568645) (lf 3285391) (lf 93462515236900) (lf 13221568645)) (node (lf 1466531) (lf 123158389325908) (lf 1466531) (lf 1466531)) (node (lf 102158438020455122562727954) (lf 100067638640694) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 8121147479) (lf 14966636582) (lf 8121147479) (lf 8121147479))) (node (node (lf 9887797112474236461066) (lf 117660831105040) (lf 9002956955159259398182) (lf 9887797112474236461066)) (node (lf 8929043885775664726162) (lf 918836583665713168) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 53332555767837) (lf 100061195862070) (lf 53332555767837) (lf 53332555767837)) (node (lf 1056887) (lf 990900782491205702) (lf 1056887) (lf 1056887))) (node (node (lf 810733705035423890) (lf 1116982328255512604) (lf 891820483057057852) (lf 810733705035423890)) (node (lf 532543) (lf 83570400493592) (lf 532543) (lf 532543)) (node (lf 7315693605) (lf 119852807913544) (lf 7315693605) (lf 7315693605)) (node (lf 3375385) (lf 891787497707962376) (lf 3375385) (lf 3375385))) (node (node (lf 85835946946058649289785356) (lf 981891933365026870) (lf 127558113624156) (lf 85835946946058649289785356)) (node (lf 99740291179273090748661770) (lf 9150512887853136592924) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1639370194860933196) (lf 860285394758287372) (lf 1639370194860933196) (lf 1639370194860933196)) (node (lf 3342661) (lf 1044912086343680012) (lf 3342661) (lf 3342661)))) (node (node (node (lf 13355835527) (lf 3449251) (lf 107756703416356) (lf 13355835527)) (node (lf 15503515783) (lf 1117015865977405536) (lf 15503515783) (lf 15503515783)) (node (lf 64327672045589) (lf 117659824472128) (lf 64327672045589) (lf 64327672045589)) (node (lf 2039929) (lf 14966734898) (lf 2039929) (lf 2039929))) (node (node (lf 3154239499) (lf 878304192119652376) (lf 127554758180906) (lf 3154239499)) (node (lf 65424767508503) (lf 1117005965339246608) (lf 65424767508503) (lf 65424767508503)) (node (lf 1008927827197264028) (lf 102259413745722) (lf 1008927827197264028) (lf 1008927827197264028)) (node (lf 2023663) (lf 14765514844) (lf 2023663) (lf 2023663))) (node (node (lf 14429642899) (lf 113254932529187) (lf 15570108476) (lf 14429642899)) (node (lf 1614019) (lf 85766202310684) (lf 1614019) (lf 1614019)) (node (lf 6912794663) (lf 113257214541902) (lf 6912794663) (lf 6912794663)) (node (lf 3227941) (lf 1044909887320457224) (lf 3227941) (lf 3227941))) (node (node (lf 990879889489084556) (lf 981886984287633466) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 1679437) (lf 12080513070) (lf 1679437) (lf 1679437)) (node (lf 7449731119) (lf 1044957718492545036) (lf 7449731119) (lf 7449731119)) (node (lf 3490127) (lf 8117477196528920117260) (lf 3490127) (lf 3490127))))) (node (node (node (node (lf 1106053) (lf 3490139) (lf 81367887446036) (lf 1106053)) (node (lf 1826971) (lf 123158389325888) (lf 1826971) (lf 1826971)) (node (lf 130306960629901) (lf 7516717102) (lf 130306960629901) (lf 130306960629901)) (node (lf 16577896691) (lf 1062954525352886292) (lf 16577896691) (lf 16577896691))) (node (node (lf 1138699) (lf 10939293760) (lf 15570108452) (lf 1138699)) (node (lf 15906201741) (lf 102258474074128) (lf 15906201741) (lf 15906201741)) (node (lf 16644833494) (lf 981897980544761934) (lf 16644833494) (lf 16644833494)) (node (lf 2056315) (lf 108864469516348) (lf 2056315) (lf 2056315))) (node (node (lf 10403094675) (lf 98966515769372) (lf 129749620326456) (lf 10403094675)) (node (lf 1405189058732695606) (lf 98966247637016) (lf 1405189058732695606) (lf 1405189058732695606)) (node (lf 876645) (lf 5637734464) (lf 876645) (lf 876645)) (node (lf 3227907) (lf 1044956072647655516) (lf 3227907) (lf 3227907))) (node (node (lf 10268876937) (lf 112162266251299) (lf 127556503011396) (lf 10268876937)) (node (lf 1630279) (lf 819740898383806492) (lf 1630279) (lf 1630279)) (node (lf 13282196222757368004680) (lf 105012487553032) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 3522863) (lf 8560235080896750436360) (lf 3522863) (lf 3522863)))) (node (node (node (lf 872488965) (lf 3260771) (lf 111060607123476) (lf 872488965)) (node (lf 6510092321) (lf 1008918477656555596) (lf 6510092321) (lf 6510092321)) (node (lf 1071978770998050958) (lf 136347495596078) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 1675403390463279188) (lf 1826852) (lf 1675403390463279188) (lf 1675403390463279188))) (node (node (lf 11476885643) (lf 107214597963792) (lf 990883183661121574) (lf 11476885643)) (node (lf 11289920815357025861650) (lf 123157382692880) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 8191345281055680184474) (lf 837769590544482358) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 16846266589) (lf 1004423676336767044) (lf 16846266589) (lf 16846266589))) (node (node (lf 10182981044251920580612) (lf 927831143905607708) (lf 1062960569982206008) (lf 10182981044251920580612)) (node (lf 138001260109995) (lf 837753097870065688) (lf 138001260109995) (lf 138001260109995)) (node (lf 1990891) (lf 136347495596096) (lf 1990891) (lf 1990891)) (node (lf 3326221) (lf 7231790284410349322248) (lf 3326221) (lf 3326221))) (node (node (lf 12550627467) (lf 136352529547384) (lf 8560280150977884684358) (lf 12550627467)) (node (lf 57729259987013) (lf 981870486714122268) (lf 57729259987013) (lf 57729259987013)) (node (lf 16040943819) (lf 990896930509520904) (lf 16040943819) (lf 16040943819)) (node (lf 3375425) (lf 9395535884) (lf 3375425) (lf 3375425)))) (node (node (node (lf 882786900221427845) (lf 3482023) (lf 11408850980) (lf 882786900221427845)) (node (lf 1315106069256880132) (lf 981902379597906006) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 981902380672499858) (lf 918836590645182522) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 7986798647) (lf 882810541734133802) (lf 7986798647) (lf 7986798647))) (node (node (lf 112710479093899) (lf 123158389325840) (lf 11408998442) (lf 112710479093899)) (node (lf 12148162708) (lf 113254932676624) (lf 12148162708) (lf 12148162708)) (node (lf 105180088500219139439820828) (lf 918834385179476022) (lf 105180088500219139439820828) (lf 105180088500219139439820828)) (node (lf 1007727) (lf 13557555274) (lf 1007727) (lf 1007727))) (node (node (lf 1237015) (lf 12080144430) (lf 990899676335603772) (lf 1237015)) (node (lf 1564859) (lf 8043699234030272217112) (lf 1564859) (lf 1564859)) (node (lf 15906709733) (lf 119854284357704) (lf 15906709733) (lf 15906709733)) (node (lf 3375389) (lf 1098953083654012936) (lf 3375389) (lf 3375389))) (node (node (lf 85837127663780156267462668) (lf 1116992774085738550) (lf 134155988795496) (lf 85837127663780156267462668)) (node (lf 129206509478091) (lf 1116978477548601372) (lf 129206509478091) (lf 129206509478091)) (node (lf 15906726093) (lf 891817738975625228) (lf 15906726093) (lf 15906726093)) (node (lf 3293511) (lf 945832893065166860) (lf 3293511) (lf 3293511)))) (node (node (node (lf 7305658333200028598407) (lf 3187075) (lf 129749620326436) (lf 7305658333200028598407)) (node (lf 15637733513) (lf 98966247243792) (lf 15637733513) (lf 15637733513)) (node (lf 1761367) (lf 136351522422848) (lf 1761367) (lf 1761367)) (node (lf 70926621122617) (lf 1044940128856637490) (lf 70926621122617) (lf 70926621122617))) (node (node (lf 13892706443) (lf 918817891967852568) (lf 11945836594) (lf 13892706443)) (node (lf 65424633159703) (lf 810733705034432536) (lf 65424633159703) (lf 65424633159703)) (node (lf 778327) (lf 102262098100282) (lf 778327) (lf 778327)) (node (lf 1958079) (lf 15570108511) (lf 1958079) (lf 1958079))) (node (node (lf 7896026202252887867526) (lf 5637693486) (lf 1098993765584617532) (lf 7896026202252887867526)) (node (lf 1613893) (lf 85767544487964) (lf 1613893) (lf 1613893)) (node (lf 15638257831) (lf 117655261069396) (lf 15638257831) (lf 15638257831)) (node (lf 3162407) (lf 107761266884616) (lf 3162407) (lf 3162407))) (node (node (lf 270359) (lf 102265521045562) (lf 270359) (lf 270359)) (node (lf 59929625469003) (lf 918834384642424878) (lf 59929625469003) (lf 59929625469003)) (node (lf 62129856946281) (lf 1099000914021089292) (lf 62129856946281) (lf 62129856946281)) (node (lf 3227987) (lf 127552744914956) (lf 3227987) (lf 3227987)))))) (node (node (node (node (node (lf 90117) (lf 3391829) (lf 8560280119092047478796) (lf 90117)) (node (lf 188431) (lf 112155286831139) (lf 188431) (lf 188431)) (node (lf 59928551661581) (lf 102258876825646) (lf 59928551661581) (lf 59928551661581)) (node (lf 1657395039200723052) (lf 122605479100436) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 13745036271621) (lf 3408255) (lf 990899676335603748) (lf 13745036271621)) (node (lf 58827831894059) (lf 1008889885857349648) (lf 58827831894059) (lf 58827831894059)) (node (lf 14430134471) (lf 119858847760456) (lf 14430134471) (lf 14430134471)) (node (lf 13872496543863466164280) (lf 111063492804664) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 1224988445433233416) (lf 107212584943640) (lf 108863597101106) (lf 1224988445433233416)) (node (lf 135801968418983) (lf 9150287705672744402968) (lf 135801968418983) (lf 135801968418983)) (node (lf 1827023) (lf 918836584202731578) (lf 1827023) (lf 1827023)) (node (lf 8658034753) (lf 15839518828) (lf 8658034753) (lf 8658034753))) (node (node (lf 84626873552489231146975240) (lf 10939662382) (lf 108864805060676) (lf 84626873552489231146975240)) (node (lf 46734412128261) (lf 837768497206870044) (lf 46734412128261) (lf 46734412128261)) (node (lf 15503777959) (lf 1117015860944044116) (lf 15503777959) (lf 15503777959)) (node (lf 3326247) (lf 108860778528776) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1138823) (lf 3318163) (lf 1098959680723943444) (lf 1138823)) (node (lf 8191210140627507527822) (lf 112163272884296) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 8707854107422429315212) (lf 7516782638) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16577880243) (lf 122607492284452) (lf 16577880243) (lf 16577880243))) (node (node (lf 2885804043) (lf 117660831105059) (lf 1062977062656868388) (lf 2885804043)) (node (lf 61026049810447) (lf 7516569616) (lf 61026049810447) (lf 61026049810447)) (node (lf 16644833432) (lf 123157382692948) (lf 16644833432) (lf 16644833432)) (node (lf 2056435) (lf 129749620613180) (lf 2056435) (lf 2056435))) (node (node (lf 12013756563) (lf 878301993364799516) (lf 945863679390810168) (lf 12013756563)) (node (lf 33539064487963) (lf 1008905282778824728) (lf 33539064487963) (lf 33539064487963)) (node (lf 876611) (lf 136347495497792) (lf 876611) (lf 876611)) (node (lf 3482023) (lf 5460866824533992112136) (lf 3482023) (lf 3482023))) (node (node (lf 3959660571) (lf 13087703124) (lf 8560280149878373056580) (lf 3959660571)) (node (lf 98531217785703672605851654) (lf 9150404801462079504412) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7449976939) (lf 1004400582565707784) (lf 7449976939) (lf 7449976939)) (node (lf 3424567) (lf 666609714423037964) (lf 3424567) (lf 3424567)))) (node (node (node (lf 2483134469) (lf 3309929) (lf 134150351650836) (lf 2483134469)) (node (lf 1335331) (lf 113262784577614) (lf 1335331) (lf 1335331)) (node (lf 63227757764691) (lf 837769598329110582) (lf 63227757764691) (lf 63227757764691)) (node (lf 16712114405) (lf 127556167467044) (lf 16712114405) (lf 16712114405))) (node (node (lf 15944059559947) (lf 13086818320) (lf 9002893904764476096550) (lf 15944059559947)) (node (lf 133603213615283) (lf 918834384642424848) (lf 133603213615283) (lf 133603213615283)) (node (lf 53332555817045) (lf 100060390490166) (lf 53332555817045) (lf 53332555817045)) (node (lf 1153058959936815324) (lf 1099000917779185732) (lf 1153058959936815324) (lf 1153058959936815324))) (node (node (lf 99516339626131) (lf 963877533110681628) (lf 16375513144) (lf 99516339626131)) (node (lf 1126004372998013082) (lf 927825091357048856) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 1876069) (lf 112155823800392) (lf 1876069) (lf 1876069)) (node (lf 3490065) (lf 8559955857719852957704) (lf 3490065) (lf 3490065))) (node (node (lf 15944730714125) (lf 107214598111286) (lf 134153975529546) (lf 15944730714125)) (node (lf 1477237857281671176) (lf 7896125283639350624284) (lf 1477237857281671176) (lf 1477237857281671176)) (node (lf 9224444023324234301610) (lf 1098983321566609416) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3522881) (lf 801717703512834060) (lf 3522881) (lf 3522881)))) (node (node (node (lf 2617434119) (lf 3195253) (lf 108856349229092) (lf 2617434119)) (node (lf 10846928735012479320070) (lf 1008926176385433690) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 64327672045651) (lf 1008908583192756282) (lf 64327672045651) (lf 64327672045651)) (node (lf 16712130743) (lf 1044940128319766570) (lf 16712130743) (lf 16712130743))) (node (node (lf 13758603405) (lf 878287699444989976) (lf 9002893906963499352106) (lf 13758603405)) (node (lf 16376045716) (lf 5637734416) (lf 16376045716) (lf 16376045716)) (node (lf 14832853197) (lf 9150512902146787754038) (lf 14832853197) (lf 14832853197)) (node (lf 2105583) (lf 1004423676739420234) (lf 2105583) (lf 2105583))) (node (node (lf 3691175955) (lf 107214866432046) (lf 990900775847247932) (lf 3691175955)) (node (lf 11806492703664705601568) (lf 981868287690965016) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 16443547845) (lf 1008918473160163404) (lf 16443547845) (lf 16443547845)) (node (lf 3359007) (lf 9127264264) (lf 3359007) (lf 3359007))) (node (node (lf 88521223348365) (lf 918836589504331834) (lf 9003056064037875679324) (lf 88521223348365)) (node (lf 129207314800843) (lf 12080119854) (lf 129207314800843) (lf 129207314800843)) (node (lf 1957999) (lf 9396019212) (lf 1957999) (lf 1957999)) (node (lf 3244363) (lf 7748515293456293724172) (lf 3244363) (lf 3244363))))) (node (node (node (node (lf 90119) (lf 3424599) (lf 882786895388770324) (lf 90119)) (node (lf 1319063) (lf 10939433024) (lf 1319063) (lf 1319063)) (node (lf 112713566560397) (lf 1008908577555300398) (lf 112713566560397) (lf 112713566560397)) (node (lf 8255348851) (lf 1004413777510744084) (lf 8255348851) (lf 8255348851))) (node (node (lf 9739988966106397196292) (lf 3539327) (lf 1044943972181000228) (lf 9739988966106397196292)) (node (lf 10994736881380117200906) (lf 85766202163216) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 14430036119) (lf 112162266316876) (lf 14430036119) (lf 14430036119)) (node (lf 16712130805) (lf 115461539381304) (lf 16712130805) (lf 16712130805))) (node (node (lf 1204243) (lf 1008913529116033048) (lf 127555295051826) (lf 1204243)) (node (lf 1107989974220062870) (lf 83567715926040) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 12987084341976450695200) (lf 981886979388637242) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 2105593) (lf 990907379560972370) (lf 2105593) (lf 2105593))) (node (node (lf 10330428900450345598984) (lf 136347495456814) (lf 9002902928456405270596) (lf 10330428900450345598984)) (node (lf 97926681115943859833552900) (lf 927840489754443804) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 62129454243913) (lf 12818571320) (lf 62129454243913) (lf 62129454243913)) (node (lf 3260715) (lf 111059801817096) (lf 3260715) (lf 3260715)))) (node (node (node (lf 1204363) (lf 3473761) (lf 1098959680723976212) (lf 1204363)) (node (lf 4362346525) (lf 123158389325896) (lf 4362346525) (lf 4362346525)) (node (lf 12322920488879339913230) (lf 1117004865827602478) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 9224480056519836713138) (lf 107764957872164) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 80396297311661228071944203) (lf 89620666875920) (lf 7231889380094826070054) (lf 80396297311661228071944203)) (node (lf 11142328850567594819598) (lf 12080119824) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 104576584825608357357895706) (lf 1008923976355545174) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 16846315739) (lf 13153894463) (lf 16846315739) (lf 16846315739))) (node (node (lf 1220629) (lf 107212853215260) (lf 13288128568) (lf 1220629)) (node (lf 32439015923739) (lf 819738699360550936) (lf 32439015923739) (lf 32439015923739)) (node (lf 1990885) (lf 1008918473160097856) (lf 1990885) (lf 1990885)) (node (lf 3227913) (lf 7305541231908302716936) (lf 3227913) (lf 3227913))) (node (node (lf 6107389979) (lf 123157383241824) (lf 111063962566726) (lf 6107389979)) (node (lf 118211393151111) (lf 85767544635420) (lf 118211393151111) (lf 118211393151111)) (node (lf 8255266859) (lf 909832137216704520) (lf 8255266859) (lf 8255266859)) (node (lf 3277113) (lf 7748299120674179547148) (lf 3277113) (lf 3277113)))) (node (node (node (lf 4630814725) (lf 3244397) (lf 891803990382395428) (lf 4630814725)) (node (lf 417827) (lf 113262784806990) (lf 417827) (lf 417827)) (node (lf 102158438020456222141603906) (lf 100067638411318) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 1117027414004498612) (lf 134155384815652) (lf 1117027414004498612) (lf 1117027414004498612))) (node (node (lf 42332338626565) (lf 10939432976) (lf 127554489745446) (lf 42332338626565)) (node (lf 133603213598867) (lf 100063074762768) (lf 133603213598867) (lf 133603213598867)) (node (lf 51133398294557) (lf 1008906378532094006) (lf 51133398294557) (lf 51133398294557)) (node (lf 137455329968348) (lf 14966898758) (lf 137455329968348) (lf 137455329968348))) (node (node (lf 99516339626117) (lf 1008913529384468508) (lf 1062970465587003448) (lf 99516339626117)) (node (lf 173726931304476) (lf 918817891968155672) (lf 173726931304476) (lf 173726931304476)) (node (lf 7047258149) (lf 112157702848584) (lf 7047258149) (lf 7047258149)) (node (lf 3277077) (lf 74770549080072) (lf 3277077) (lf 3277077))) (node (node (lf 51129237020685) (lf 107214598209590) (lf 127557442535506) (lf 51129237020685)) (node (lf 58829174300683) (lf 9150503880653881835548) (lf 58829174300683) (lf 58829174300683)) (node (lf 1639371844329750628) (lf 105012755988492) (lf 1639371844329750628) (lf 1639371844329750628)) (node (lf 3227973) (lf 909804095509299212) (lf 3227973) (lf 3227973)))) (node (node (node (lf 11208302727) (lf 3252619) (lf 120952453529636) (lf 11208302727)) (node (lf 88859811120685952352403462) (lf 123156241973344) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 64327135158293) (lf 112162266251328) (lf 64327135158293) (lf 64327135158293)) (node (lf 16577781943) (lf 891817741525762098) (lf 16577781943) (lf 16577781943))) (node (node (lf 1140973575) (lf 819744752580083736) (lf 9002902914162754109482) (lf 1140973575)) (node (lf 65424767508531) (lf 112155823800336) (lf 65424767508531) (lf 65424767508531)) (node (lf 123709890863261) (lf 1008906379606097974) (lf 123709890863261) (lf 123709890863261)) (node (lf 2056431) (lf 14094426194) (lf 2056431) (lf 2056431))) (node (node (lf 12282175639) (lf 13086818350) (lf 1062960569982206012) (lf 12282175639)) (node (lf 581699) (lf 1116976278525575192) (lf 581699) (lf 581699)) (node (lf 7047274535) (lf 8265123241897275113548) (lf 7047274535) (lf 7047274535)) (node (lf 3522847) (lf 882780298319200264) (lf 3522847) (lf 3522847))) (node (node (lf 720662262378037388) (lf 102265520816186) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 8634004080183119200394) (lf 12080283694) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 7584210991) (lf 990896930777956364) (lf 7584210991) (lf 7584210991)) (node (lf 3408207) (lf 108861046964236) (lf 3408207) (lf 3408207))))) (node (node (node (node (lf 548875) (lf 3391835) (lf 7231871355800711905300) (lf 548875)) (node (lf 1269911) (lf 119857706909760) (lf 1269911) (lf 1269911)) (node (lf 130306960629957) (lf 112155286831150) (lf 130306960629957) (lf 130306960629957)) (node (lf 8255332403) (lf 1004418175557320724) (lf 8255332403) (lf 8255332403))) (node (node (lf 10268778631) (lf 89620667195420) (lf 1062960569982205988) (lf 10268778631)) (node (lf 1053944578863022218) (lf 1008892084880637968) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 15101255833) (lf 112162266546252) (lf 15101255833) (lf 15101255833)) (node (lf 16712114409) (lf 134153237332024) (lf 16712114409) (lf 16712114409))) (node (node (lf 5570453523) (lf 1116999920173121560) (lf 491576) (lf 5570453523)) (node (lf 66524279136281) (lf 819754098428919832) (lf 66524279136281) (lf 66524279136281)) (node (lf 15101304993) (lf 9150566947541339553850) (lf 15101304993) (lf 15101304993)) (node (lf 3187075) (lf 1062972121699680338) (lf 3187075) (lf 3187075))) (node (node (lf 10268893321) (lf 102266661527610) (lf 8707773037675025088580) (lf 10268893321)) (node (lf 1026932878448541828) (lf 1008905283047260188) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 66528037642313) (lf 860264503768612872) (lf 66528037642313) (lf 66528037642313)) (node (lf 3440943) (lf 129751499767816) (lf 3440943) (lf 3440943)))) (node (node (node (lf 1597587) (lf 3162467) (lf 8560172037099036901396) (lf 1597587)) (node (lf 6509830169) (lf 112163272949836) (lf 6509830169) (lf 6509830169)) (node (lf 131405532684431) (lf 117653516222510) (lf 131405532684431) (lf 131405532684431)) (node (lf 1675405039932162148) (lf 122609103093796) (lf 1675405039932162148) (lf 1675405039932162148))) (node (node (lf 13624254603) (lf 12080930832) (lf 882796790993616934) (lf 13624254603)) (node (lf 11289668611578869858322) (lf 12080283664) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 138003542139083) (lf 123157382824032) (lf 138003542139083) (lf 138003542139083)) (node (lf 16846119099) (lf 945863686705791044) (lf 16846119099) (lf 16846119099))) (node (node (lf 10182728842672787832836) (lf 918823944650850332) (lf 13556596792) (lf 10182728842672787832836)) (node (lf 94905178124558541550665754) (lf 819738700702728216) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1990887) (lf 1117005965339246656) (lf 1990887) (lf 1990887)) (node (lf 3178765) (lf 8707493781512778776584) (lf 3178765) (lf 3178765))) (node (node (lf 14698127515) (lf 136351522422819) (lf 127556637229126) (lf 14698127515)) (node (lf 1035941177349128326) (lf 918820090991411228) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 16846266603) (lf 14966390792) (lf 16846266603) (lf 16846266603)) (node (lf 3244349) (lf 76969840771084) (lf 3244349) (lf 3244349)))) (node (node (node (lf 10000375941) (lf 3375473) (lf 882798990016725028) (lf 10000375941)) (node (lf 160531180961796) (lf 10939662420) (lf 160531180961796) (lf 160531180961796)) (node (lf 102158438020456222074355730) (lf 1116992775226589238) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 8121147447) (lf 1004418176765280294) (lf 8121147447) (lf 8121147447))) (node (node (lf 9887797112474035109892) (lf 119857706909712) (lf 801734196187250730) (lf 9887797112474035109892)) (node (lf 8929061900174174208146) (lf 1008908577555300368) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 53332555702301) (lf 1008906378532159542) (lf 53332555702301) (lf 53332555702301)) (node (lf 1056879) (lf 1044943978019749958) (lf 1056879) (lf 1056879))) (node (node (lf 810731505810817156) (lf 1116999920441557020) (lf 909834881834975292) (lf 810731505810817156)) (node (lf 516155) (lf 1116976278525247512) (lf 516155) (lf 516155)) (node (lf 7852564549) (lf 123151745450056) (lf 7852564549) (lf 7852564549)) (node (lf 3424537) (lf 9127100424) (lf 3424537) (lf 3424537))) (node (node (lf 85837127537679366701088780) (lf 1008913531129298998) (lf 129757136912476) (lf 85837127537679366701088780)) (node (lf 99740291233316286277107722) (lf 981870486714220572) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 1639371844329701452) (lf 105012756152332) (lf 1639371844329701452) (lf 1639371844329701452)) (node (lf 3162439) (lf 1062926485121597452) (lf 3162439) (lf 3162439)))) (node (node (node (lf 11208417415) (lf 3473785) (lf 491556) (lf 11208417415)) (node (lf 1035927981061849222) (lf 136350381572208) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 64327135043605) (lf 119858847760448) (lf 64327135043605) (lf 64327135043605)) (node (lf 66528440393833) (lf 945860937054306354) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 5301723147) (lf 89620398735384) (lf 129753781469226) (lf 5301723147)) (node (lf 30239992635415) (lf 123151745450000) (lf 30239992635415) (lf 30239992635415)) (node (lf 1826911) (lf 918836583665762362) (lf 1826911) (lf 1826911)) (node (lf 2023647) (lf 14764728412) (lf 2023647) (lf 2023647))) (node (node (lf 12282159239) (lf 113254932701230) (lf 15838576700) (lf 12282159239)) (node (lf 1630403) (lf 85766739181596) (lf 1630403) (lf 1630403)) (node (lf 16040927463) (lf 9150593980134220103758) (lf 16040927463) (lf 16040927463)) (node (lf 3260709) (lf 1062924286098374664) (lf 3260709) (lf 3260709))) (node (node (lf 990878240020267148) (lf 981891933633462330) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 51132458688581) (lf 136351522422830) (lf 51132458688581) (lf 51132458688581)) (node (lf 16040943823) (lf 1062954524816015372) (lf 16040943823) (lf 16040943823)) (node (lf 3539279) (lf 8707773006888699510796) (lf 3539279) (lf 3539279))))) (node (node (node (node (lf 1138821) (lf 3178845) (lf 882786895388934164) (lf 1138821)) (node (lf 1237135) (lf 10939662400) (lf 1237135) (lf 1237135)) (node (lf 1062970472097464516) (lf 136347495432238) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 16846332147) (lf 1062972117538930708) (lf 16846332147) (lf 16846332147))) (node (node (lf 1006739467) (lf 13086818339) (lf 15838576676) (lf 1006739467)) (node (lf 1941645) (lf 4295344144) (lf 1941645) (lf 1941645)) (node (lf 15034138776) (lf 1008919578309034062) (lf 15034138776) (lf 15034138776)) (node (lf 8255332443) (lf 1564732) (lf 8255332443) (lf 8255332443))) (node (node (lf 12013707411) (lf 98966986522652) (lf 134148203708472) (lf 12013707411)) (node (lf 1405189058262908952) (lf 918833290231250968) (lf 1405189058262908952) (lf 1405189058262908952)) (node (lf 942181) (lf 117653516124224) (lf 942181) (lf 942181)) (node (lf 3285391) (lf 1098999268176199772) (lf 3285391) (lf 3285391))) (node (node (lf 10805780617) (lf 112162266251331) (lf 129755526299716) (lf 10805780617)) (node (lf 47834058006599) (lf 819740898920677404) (lf 47834058006599) (lf 47834058006599)) (node (lf 16712016103) (lf 122604673597448) (lf 16712016103) (lf 16712016103)) (node (lf 3162419) (lf 9002956938666584981512) (lf 3162419) (lf 3162419)))) (node (node (node (lf 1409359877) (lf 3309923) (lf 115458653700116) (lf 1409359877)) (node (lf 10805813401) (lf 1008918479804039244) (lf 10805813401) (lf 10805813401)) (node (lf 1071978770998018190) (lf 1008926169741606958) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 1675405039932047444) (lf 115461539381284) (lf 1675405039932047444) (lf 1675405039932047444))) (node (node (lf 13624369291) (lf 102265520603152) (lf 1062940778772791334) (lf 13624369291)) (node (lf 102816619602099) (lf 12080513040) (lf 102816619602099) (lf 102816619602099)) (node (lf 9224371956933029675162) (lf 837769591081353270) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 17248985325) (lf 1044942878508122180) (lf 17248985325) (lf 17248985325))) (node (node (lf 10182981046450943836164) (lf 927827290380328988) (lf 14093533240) (lf 10182981046450943836164)) (node (lf 138001260109979) (lf 7527109335172172431384) (lf 138001260109979) (lf 138001260109979)) (node (lf 1925315) (lf 123152819290176) (lf 1925315) (lf 1925315)) (node (lf 3375377) (lf 7305577260705321746440) (lf 3375377) (lf 3375377))) (node (node (lf 14698111115) (lf 837769597188259894) (lf 115462277578826) (lf 14698111115)) (node (lf 40136939708425) (lf 1008892084880998428) (lf 40136939708425) (lf 40136939708425)) (node (lf 16040943787) (lf 1044940126038065160) (lf 16040943787) (lf 16040943787)) (node (lf 3408193) (lf 990868890009763852) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1105927) (lf 3506545) (lf 97860561813540) (lf 1105927)) (node (lf 1315106069256880132) (lf 1008923975214694486) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 1089988771729391762) (lf 927843789899939898) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 7986667575) (lf 891817740988891178) (lf 7986667575) (lf 7986667575))) (node (node (lf 13758472331) (lf 10939662352) (lf 1062942977796046890) (lf 13758472331)) (node (lf 16376045746) (lf 5637668880) (lf 16376045746) (lf 16376045746)) (node (lf 12839366271999406604316) (lf 8265060179407863906358) (lf 12839366271999406604316) (lf 12839366271999406604316)) (node (lf 974959) (lf 13556768842) (lf 974959) (lf 974959))) (node (node (lf 1677910035) (lf 13087703086) (lf 1044942872669356092) (lf 1677910035)) (node (lf 1564855) (lf 8265060162915189489688) (lf 1564855) (lf 1564855)) (node (lf 16443580645) (lf 123152819290184) (lf 16443580645) (lf 16443580645)) (node (lf 3391773) (lf 7231871349203642138632) (lf 3391773) (lf 3391773))) (node (node (lf 85837127663781805736230924) (lf 1116999922186387510) (lf 134156257230956) (lf 85837127663781805736230924)) (node (lf 113813212455051) (lf 8265123215508996046876) (lf 113813212455051) (lf 113813212455051)) (node (lf 15906676941) (lf 1004411577950584844) (lf 15906676941) (lf 15906676941)) (node (lf 3342663) (lf 990868890009960460) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1122313) (lf 3219847) (lf 891820483057057828) (lf 1122313)) (node (lf 1908873) (lf 819738698689216528) (lf 1908873) (lf 1908873)) (node (lf 47834326425623) (lf 112162266251336) (lf 47834326425623) (lf 47834326425623)) (node (lf 66528306077753) (lf 1062954527366152242) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 13892706439) (lf 918823944382414872) (lf 11945869362) (lf 13892706439)) (node (lf 93696104730989123407855654) (lf 6715317487938654404632) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 778319) (lf 1116994970222854202) (lf 778319) (lf 778319)) (node (lf 9445859000902036996286) (lf 15571083368) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 1253401) (lf 13086916654) (lf 1044956066809086012) (lf 1253401)) (node (lf 46734412161093) (lf 1008892084880785436) (lf 46734412161093) (lf 46734412161093)) (node (lf 16040911047) (lf 1008926169741606996) (lf 16040911047) (lf 16040911047)) (node (lf 3211559) (lf 7748515291257270468616) (lf 3211559) (lf 3211559))) (node (node (lf 270351) (lf 107214866874426) (lf 270351) (lf 270351)) (node (lf 51132458688525) (lf 100061195714606) (lf 51132458688525) (lf 51132458688525)) (node (lf 70926084186217) (lf 105013292859412) (lf 70926084186217) (lf 70926084186217)) (node (lf 3277139) (lf 129751768203276) (lf 3277139) (lf 3277139)))))) (node (node (node (node (node (lf 155653) (lf 3424597) (lf 8707854071681992327180) (lf 155653)) (node (lf 778263) (lf 112161125400640) (lf 778263) (lf 778263)) (node (lf 59929625468941) (lf 102259413696558) (lf 59929625468941) (lf 59929625468941)) (node (lf 1657395039200723048) (lf 882810540257738772) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 40133315338245) (lf 3441023) (lf 1044942872669356068) (lf 40133315338245)) (node (lf 58827831861259) (lf 1116976278524854288) (lf 58827831861259) (lf 58827831861259)) (node (lf 16577650899) (lf 123157382692936) (lf 16577650899) (lf 16577650899)) (node (lf 13872528070710259417144) (lf 1564728) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 1224996691971784716) (lf 963859940656201752) (lf 111062620389426) (lf 1224996691971784716)) (node (lf 855784546461073558) (lf 98966247424024) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 1843297) (lf 8265060181606887161914) (lf 1843297) (lf 1843297)) (node (lf 8657969249) (lf 16376127604) (lf 8657969249) (lf 8657969249))) (node (node (lf 10330320810210796666888) (lf 13087146030) (lf 7748524331441874059332) (lf 10330320810210796666888)) (node (lf 97926681115943860034904130) (lf 98966516006940) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 9076870068535266164902) (lf 136347495825492) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3162411) (lf 7748524298456525225992) (lf 3162411) (lf 3162411)))) (node (node (node (lf 1204359) (lf 3375457) (lf 882786895388966932) (lf 1204359)) (node (lf 1318945) (lf 13086916680) (lf 1318945) (lf 1318945)) (node (lf 1062970472097415308) (lf 136347495497774) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 16846315731) (lf 12818251812) (lf 16846315731) (lf 16846315731))) (node (node (lf 2885902347) (lf 119859854393379) (lf 1099005860212703268) (lf 2885902347)) (node (lf 11142112669538808283150) (lf 136347495284752) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 1794139) (lf 12080513108) (lf 1794139) (lf 1794139)) (node (lf 2056427) (lf 891820491177246788) (lf 2056427) (lf 2056427))) (node (node (lf 14161240211) (lf 837759151358033948) (lf 990899676335603768) (lf 14161240211)) (node (lf 33539064422427) (lf 98966247964696) (lf 33539064422427) (lf 33539064422427)) (node (lf 106994141370981130044981282) (lf 112155823800384) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3383707) (lf 630578717038575624) (lf 3383707) (lf 3383707))) (node (node (lf 6107144219) (lf 117660831875158) (lf 8707854102468317904964) (lf 6107144219)) (node (lf 98531217821732469624815622) (lf 7527109337371195686940) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 8255283307) (lf 105012487716872) (lf 8255283307) (lf 8255283307)) (node (lf 3506487) (lf 666609714691473420) (lf 3506487) (lf 3506487)))) (node (node (node (lf 4630618117) (lf 3342697) (lf 8707854076080038838292) (lf 4630618117)) (node (lf 303139) (lf 963883583041880142) (lf 303139) (lf 303139)) (node (lf 47834460741651) (lf 100067638247478) (lf 47834460741651) (lf 47834460741651)) (node (lf 16712114357) (lf 129755190755364) (lf 16712114357) (lf 16712114357))) (node (node (lf 42332338626571) (lf 112161125400592) (lf 108862791794726) (lf 42332338626571)) (node (lf 102816619585683) (lf 927841584031383568) (lf 102816619585683) (lf 102816619585683)) (node (lf 53332555817037) (lf 918834384642506806) (lf 53332555817037) (lf 53332555817037)) (node (lf 140754267570412) (lf 909835989198389318) (lf 140754267570412) (lf 140754267570412))) (node (node (lf 86321931657349) (lf 981874339434151964) (lf 990907372917112888) (lf 86321931657349)) (node (lf 35738222026781) (lf 83568521379864) (lf 35738222026781) (lf 35738222026781)) (node (lf 7315726437) (lf 963882476215304264) (lf 7315726437) (lf 7315726437)) (node (lf 3522833) (lf 8707529810309797806088) (lf 3522833) (lf 3522833))) (node (node (lf 33537051025429) (lf 918834390481076278) (lf 8117513259410799607882) (lf 33537051025429)) (node (lf 1663051) (lf 8043699236229295472668) (lf 1663051) (lf 1663051)) (node (lf 1941613) (lf 1099000913752653832) (lf 1941613) (lf 1941613)) (node (lf 3547567) (lf 97865930522636) (lf 3547567) (lf 3547567)))) (node (node (node (lf 4765048839) (lf 3277173) (lf 111055640920100) (lf 4765048839)) (node (lf 10847144912193109418018) (lf 119857707090010) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 51132995624981) (lf 102266661896250) (lf 51132995624981) (lf 51132995624981)) (node (lf 16577880279) (lf 105015306321970) (lf 16577880279) (lf 16577880279))) (node (node (lf 918820095354028164) (lf 89620398587928) (lf 108863060230186) (lf 918820095354028164)) (node (lf 1499191) (lf 123151745351696) (lf 1499191) (lf 1499191)) (node (lf 121510733389981) (lf 1008906378532257846) (lf 121510733389981) (lf 121510733389981)) (node (lf 2105567) (lf 1044946177043005514) (lf 2105567) (lf 2105567))) (node (node (lf 5838921751) (lf 10939269166) (lf 1044943972181000252) (lf 5838921751)) (node (lf 11806492703664705568800) (lf 83570400591896) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 1099008067021611204) (lf 112157702914124) (lf 1099008067021611204) (lf 1099008067021611204)) (node (lf 3408159) (lf 945830694041878536) (lf 3408159) (lf 3408159))) (node (node (lf 121506840682645) (lf 918841538850160698) (lf 121506840682645) (lf 121506840682645)) (node (lf 129207314768011) (lf 12080185390) (lf 129207314768011) (lf 129207314768011)) (node (lf 7584211051) (lf 14966423564) (lf 7584211051) (lf 7584211051)) (node (lf 3293515) (lf 8117450174931155845132) (lf 3293515) (lf 3293515))))) (node (node (node (node (lf 155655) (lf 3490135) (lf 9932406804) (lf 155655)) (node (lf 1319055) (lf 13086916672) (lf 1319055) (lf 1319055)) (node (lf 130306960629963) (lf 102262098051118) (lf 130306960629963) (lf 130306960629963)) (node (lf 7852679251) (lf 12819005460) (lf 7852679251) (lf 7852679251))) (node (node (lf 9740205138888510980100) (lf 13086515216) (lf 1098987168514752548) (lf 9740205138888510980100)) (node (lf 12550758539) (lf 85766739034128) (lf 12550758539) (lf 12550758539)) (node (lf 118211661586583) (lf 963882482523619404) (lf 118211661586583) (lf 118211661586583)) (node (lf 16712130793) (lf 120959097602104) (lf 16712130793) (lf 16712130793))) (node (node (lf 3422724115) (lf 89620399128600) (lf 129754318340146) (lf 3422724115)) (node (lf 9076653868811560468630) (lf 918817891967942680) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 12987084341976450695200) (lf 1008908577555513402) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 2105569) (lf 1004423677276291154) (lf 2105569) (lf 2105569))) (node (node (lf 10330428900450345582600) (lf 136352529055790) (lf 111063828348996) (lf 10330428900450345582600)) (node (lf 125907840311429) (lf 98966516170780) (lf 125907840311429) (lf 125907840311429)) (node (lf 66527500755017) (lf 107764958093380) (lf 66527500755017) (lf 66527500755017)) (node (lf 3309867) (lf 115457848393736) (lf 3309867) (lf 3309867)))) (node (node (node (lf 1335435) (lf 3490145) (lf 7305793440084505690132) (lf 1335435)) (node (lf 6509830173) (lf 13087146056) (lf 6509830173) (lf 6509830173)) (node (lf 131405532717255) (lf 113255335444526) (lf 131405532717255) (lf 131405532717255)) (node (lf 2007157) (lf 122608700391460) (lf 2007157) (lf 2007157))) (node (node (lf 9597722763) (lf 107212852920336) (lf 7305676356389798494246) (lf 9597722763)) (node (lf 1466419) (lf 12080185360) (lf 1466419) (lf 1466419)) (node (lf 121510733439179) (lf 1008926175378800730) (lf 121510733439179) (lf 121510733439179)) (node (lf 16846315707) (lf 13154902084) (lf 16846315707) (lf 16846315707))) (node (node (lf 46731190509587) (lf 85766739091484) (lf 945864778902454328) (lf 46731190509587)) (node (lf 67623924949035) (lf 819738699897421848) (lf 67623924949035) (lf 67623924949035)) (node (lf 1876163) (lf 112157702848576) (lf 1876163) (lf 1876163)) (node (lf 3293449) (lf 7453115184498247565320) (lf 3293449) (lf 3293449))) (node (node (lf 10537361555) (lf 123158390014048) (lf 7748542346939895201862) (lf 10537361555)) (node (lf 127007486173319) (lf 1008892084880932892) (lf 127007486173319) (lf 127007486173319)) (node (lf 7181262891) (lf 1004413776705437704) (lf 7181262891) (lf 7181262891)) (node (lf 3359035) (lf 8707529812508821061644) (lf 3359035) (lf 3359035)))) (node (node (node (lf 9463472261) (lf 3260781) (lf 11140382756) (lf 9463472261)) (node (lf 1368227) (lf 117660831105108) (lf 1368227) (lf 1368227)) (node (lf 102157552558725185994768402) (lf 981884786405228598) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 2023543) (lf 12819152934) (lf 2023543) (lf 2023543))) (node (node (lf 42333143965709) (lf 13086916624) (lf 129753513033766) (lf 42333143965709)) (node (lf 6863008549520194945170) (lf 1116992771199516688) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 51133398229021) (lf 100063074844726) (lf 51133398229021) (lf 51133398229021)) (node (lf 140753864851676) (lf 945864786217418822) (lf 140753864851676) (lf 140753864851676))) (node (node (lf 6641530511650192507012) (lf 89620667564060) (lf 1098999263142838328) (lf 6641530511650192507012)) (node (lf 173727132655644) (lf 83568521445400) (lf 173727132655644) (lf 173727132655644)) (node (lf 7852630117) (lf 1117004865827602504) (lf 7852630117) (lf 7852630117)) (node (lf 3293461) (lf 74770817515528) (lf 3293461) (lf 3293461))) (node (node (lf 51131384569877) (lf 963870386754863158) (lf 129756465823826) (lf 51131384569877)) (node (lf 99740291233317385855918146) (lf 8265069172313467502620) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 13429734148749317144652) (lf 122604942032908) (lf 13429734148749317144652) (lf 13429734148749317144652)) (node (lf 3260741) (lf 9395699724) (lf 3260741) (lf 3260741)))) (node (node (node (lf 13355786375) (lf 3375481) (lf 129749620293668) (lf 13355786375)) (node (lf 12282290311) (lf 123158389456992) (lf 12282290311) (lf 12282290311)) (node (lf 64327672045637) (lf 113261777895488) (lf 64327672045637) (lf 64327672045637)) (node (lf 16577650871) (lf 12819251250) (lf 16577650871) (lf 16577650871))) (node (node (lf 3154255887) (lf 878301993096364056) (lf 115460130095146) (lf 3154255887)) (node (lf 31339772698647) (lf 963882476215304208) (lf 31339772698647) (lf 31339772698647)) (node (lf 15101304989) (lf 9150593966940080570422) (lf 15101304989) (lf 15101304989)) (node (lf 2056415) (lf 14093639762) (lf 2056415) (lf 2056415))) (node (node (lf 14429659287) (lf 112161125400622) (lf 14093533244) (lf 14429659287)) (node (lf 614467) (lf 98966515859484) (lf 614467) (lf 614467)) (node (lf 7449927719) (lf 9150593979034708475980) (lf 7449927719) (lf 7449927719)) (node (lf 3178789) (lf 891787497708158984) (lf 3178789) (lf 3178789))) (node (node (lf 8117288054694580748428) (lf 107214866645050) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 8634058123378647646346) (lf 119858847760430) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 7449960527) (lf 1004423672578670604) (lf 7449960527) (lf 7449960527)) (node (lf 3440975) (lf 8117459182130410602508) (lf 3440975) (lf 3440975))))) (node (node (node (node (lf 548883) (lf 3440987) (lf 7748380189865518874644) (lf 548883)) (node (lf 1269903) (lf 119859854393408) (lf 1269903) (lf 1269903)) (node (lf 121509793800333) (lf 5637668910) (lf 121509793800333) (lf 121509793800333)) (node (lf 7718199347) (lf 1004423673115541524) (lf 7718199347) (lf 7718199347))) (node (node (lf 10268778629) (lf 10939293742) (lf 14093533220) (lf 10268778629)) (node (lf 1400973) (lf 12079972368) (lf 1400973) (lf 1400973)) (node (lf 16711868569) (lf 1117004869854494796) (lf 16711868569) (lf 16711868569)) (node (lf 17249018089) (lf 107764957872188) (lf 17249018089) (lf 17249018089))) (node (node (lf 82814444134824463330082835) (lf 89620667023388) (lf 115454224334904) (lf 82814444134824463330082835)) (node (lf 66524816023577) (lf 837768496938434584) (lf 66524816023577) (lf 66524816023577)) (node (lf 1153045214564941984) (lf 1116994970223247418) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3195139) (lf 1098993770618060882) (lf 3195139) (lf 3195139))) (node (node (lf 88520954912905) (lf 12080930880) (lf 115461874925636) (lf 88520954912905)) (node (lf 125357547602052) (lf 98966516400156) (lf 125357547602052) (lf 125357547602052)) (node (lf 13282196226605860044900) (lf 1004379691844468744) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3457327) (lf 134149546344456) (lf 3457327) (lf 3457327)))) (node (node (node (lf 7158066364012550996100) (lf 3195235) (lf 108861583835156) (lf 7158066364012550996100)) (node (lf 4362346513) (lf 963882483530252364) (lf 4362346513) (lf 4362346513)) (node (lf 1071978770998051014) (lf 123151745450030) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 1675405039932162132) (lf 1564708) (lf 1675405039932162132) (lf 1675405039932162132))) (node (node (lf 11476787339) (lf 13087703056) (lf 909818389160493094) (lf 11476787339)) (node (lf 11289920815357227327522) (lf 117659824472080) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 121510733373595) (lf 1117015864970772576) (lf 121510733373595) (lf 121510733373595)) (node (lf 16846332141) (lf 1004418178778546244) (lf 16846332141) (lf 16846332141))) (node (node (lf 83418980732527781374738436) (lf 918820090991370268) (lf 945866977925742648) (lf 83418980732527781374738436)) (node (lf 94905178124558541550600218) (lf 8264961083723387158552) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1892547) (lf 123151745450048) (lf 1892547) (lf 1892547)) (node (lf 3244301) (lf 666607514057605128) (lf 3244301) (lf 3244301))) (node (node (lf 12550627475) (lf 136351522775160) (lf 129755660517446) (lf 12550627475)) (node (lf 1035945575395639430) (lf 927827290380369948) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 15906726091) (lf 945860934235734024) (lf 15906726091) (lf 15906726091)) (node (lf 3277117) (lf 882782497342259212) (lf 3277117) (lf 3277117)))) (node (node (node (lf 13221601413) (lf 3441009) (lf 891806189405683748) (lf 13221601413)) (node (lf 160535408844834) (lf 13087146068) (lf 160535408844834) (lf 160535408844834)) (node (lf 133605361377491) (lf 102266661503034) (lf 133605361377491) (lf 133605361377491)) (node (lf 7986896951) (lf 1099000915765919782) (lf 7986896951) (lf 7986896951))) (node (node (lf 9887797112474236461060) (lf 119859854393360) (lf 93462515351594) (lf 9887797112474236461060)) (node (lf 8929061901273685835922) (lf 4832362512) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 51132995575837) (lf 100063074910262) (lf 51132995575837) (lf 51132995575837)) (node (lf 1056863) (lf 1098987173548294214) (lf 1056863) (lf 1056863))) (node (node (lf 810733704834072708) (lf 12079972387) (lf 13153894460) (lf 810733704834072708)) (node (lf 516151) (lf 7600977376260437671960) (lf 516151) (lf 516151)) (node (lf 7852564517) (lf 136347495596104) (lf 7852564517) (lf 7852564517)) (node (lf 3490073) (lf 945830694041714696) (lf 3490073) (lf 3490073))) (node (node (lf 85837127663781805736280084) (lf 100066497790006) (lf 134155183489116) (lf 85837127663781805736280084)) (node (lf 99740291233317385788735498) (lf 1008892084881096732) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 15906726093) (lf 882810539720867852) (lf 15906726093) (lf 15906726093)) (node (lf 3211591) (lf 882782497342455820) (lf 3211591) (lf 3211591)))) (node (node (node (lf 13355901063) (lf 3506553) (lf 120952453562404) (lf 13355901063)) (node (lf 1368201) (lf 136352529055856) (lf 1368201) (lf 1368201)) (node (lf 12544308438262509879316) (lf 123157382692928) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 66528440393785) (lf 1004418177570586674) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 3154239495) (lf 107212584779800) (lf 134151828045866) (lf 3154239495)) (node (lf 65424633258023) (lf 7516880912) (lf 65424633258023) (lf 65424633258023)) (node (lf 794719) (lf 102260219052090) (lf 794719) (lf 794719)) (node (lf 2023615) (lf 14967079004) (lf 2023615) (lf 2023615))) (node (node (lf 14429642887) (lf 113262784528430) (lf 16375513148) (lf 14429642887)) (node (lf 1663171) (lf 918820090991198236) (lf 1663171) (lf 1663171)) (node (lf 16577798375) (lf 1117005965339525198) (lf 16577798375) (lf 16577798375)) (node (lf 3309861) (lf 7305793433487435923464) (lf 3309861) (lf 3309861))) (node (node (lf 990879889489035404) (lf 1008908582051905594) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 59928551710789) (lf 100059853537326) (lf 59928551710789) (lf 59928551710789)) (node (lf 16040911055) (lf 1062972117002059788) (lf 16040911055) (lf 16040911055)) (node (lf 3162451) (lf 115458116829196) (lf 3162451) (lf 3162451))))) (node (node (node (node (lf 1204357) (lf 3244381) (lf 9932570644) (lf 1204357)) (node (lf 1564823) (lf 13087146048) (lf 1564823) (lf 1564823)) (node (lf 990904631520952460) (lf 112155286896686) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 16443662547) (lf 105014769303588) (lf 16443662547) (lf 16443662547))) (node (node (lf 1812045835) (lf 112163272884259) (lf 16375513124) (lf 1812045835)) (node (lf 15839084684) (lf 4832215056) (lf 15839084684) (lf 15839084684)) (node (lf 136354475983000) (lf 113261778174030) (lf 136354475983000) (lf 136354475983000)) (node (lf 8255332411) (lf 778300) (lf 8255332411) (lf 8255332411))) (node (node (lf 14161191059) (lf 98966516031516) (lf 891820483057057848) (lf 14161191059)) (node (lf 1405189058732695576) (lf 927840489486008344) (lf 1405189058732695576) (lf 1405189058732695576)) (node (lf 876647) (lf 119852807815232) (lf 876647) (lf 876647)) (node (lf 3293443) (lf 1062977068226936936) (lf 3293443) (lf 3293443))) (node (node (lf 720660063086346376) (lf 113262785364046) (lf 134153572876356) (lf 720660063086346376)) (node (lf 56630687899719) (lf 7527091322972686172188) (lf 56630687899719) (lf 56630687899719)) (node (lf 16712016101) (lf 860280996443275272) (lf 16712016101) (lf 16712016101)) (node (lf 3227955) (lf 8560280116893024223240) (lf 3227955) (lf 3227955)))) (node (node (node (lf 2483101701) (lf 3342691) (lf 120956211920916) (lf 2483101701)) (node (lf 15100813469) (lf 112161125695564) (lf 15100813469) (lf 15100813469)) (node (lf 8781650092016033906830) (lf 123152819290158) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16712114419) (lf 122609640030244) (lf 16712114419) (lf 16712114419))) (node (node (lf 13624500363) (lf 107214866432016) (lf 7305793449980110340134) (lf 13624500363)) (node (lf 100617462112403) (lf 136351522422800) (lf 100617462112403) (lf 100617462112403)) (node (lf 9224371956933029609626) (lf 7527109351664846848054) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 17248985309) (lf 1062957277017636932) (lf 17248985309) (lf 17248985309))) (node (node (lf 10182981046451145187332) (lf 927848736091652124) (lf 14764703800) (lf 10182981046451145187332)) (node (lf 855786745484361882) (lf 9150422813661565763608) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1990851) (lf 1117015860944044096) (lf 1990851) (lf 1990851)) (node (lf 3408145) (lf 81372987424776) (lf 3408145) (lf 3408145))) (node (node (lf 14698373275) (lf 878304194132918326) (lf 120959835799626) (lf 14698373275)) (node (lf 57729259986953) (lf 85769423749148) (lf 57729259986953) (lf 57729259986953)) (node (lf 16846250187) (lf 1044909887320743944) (lf 16846250187) (lf 16846250187)) (node (lf 3440961) (lf 747674507984289804) (lf 3440961) (lf 3440961)))) (node (node (node (lf 1006706695) (lf 3539313) (lf 11945787428) (lf 1006706695)) (node (lf 1368103) (lf 1008923977362178134) (lf 1368103) (lf 1368103)) (node (lf 1089990970752647314) (lf 102266661666874) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 16712130803) (lf 12819185706) (lf 16712130803) (lf 16712130803))) (node (node (lf 10537246853) (lf 13087146000) (lf 7305793452179133595690) (lf 10537246853)) (node (lf 134152566751380) (lf 123151745286160) (lf 134152566751380) (lf 134152566751380)) (node (lf 123709890977997) (lf 918834387058524214) (lf 123709890977997) (lf 123709890977997)) (node (lf 115457138689183988937637950) (lf 14966931530) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 1677910023) (lf 100066497314862) (lf 1062957271447273532) (lf 1677910023)) (node (lf 70922862567481) (lf 918817894384107544) (lf 70922862567481) (lf 70922862567481)) (node (lf 15638241477) (lf 1117015860944044104) (lf 15638241477) (lf 15638241477)) (node (lf 3473693) (lf 7748380183268449107976) (lf 3473693) (lf 3473693))) (node (node (lf 86322065875085) (lf 102265520652346) (lf 8560280157574954451026) (lf 86322065875085)) (node (lf 129207314784459) (lf 1116978477548830748) (lf 129207314784459) (lf 129207314784459)) (node (lf 1941733) (lf 909832137485139980) (lf 1941733) (lf 1941733)) (node (lf 3424585) (lf 1062926485121630220) (lf 3424585) (lf 3424585)))) (node (node (node (lf 13745036271623) (lf 3416479) (lf 909834881834975268) (lf 13745036271623)) (node (lf 15570616456) (lf 83567178874896) (lf 15570616456) (lf 15570616456)) (node (lf 12617996332616565440534) (lf 113261777895496) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 70926621024313) (lf 1098983324385181746) (lf 70926621024313) (lf 70926621024313))) (node (node (lf 113259295359110) (lf 918817891968114712) (lf 990889780730888242) (lf 113259295359110)) (node (lf 93696104730989123407855638) (lf 702645109048705048) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1843423) (lf 918836583665827898) (lf 1843423) (lf 1843423)) (node (lf 2105473) (lf 15838576703) (lf 2105473) (lf 2105473))) (node (node (lf 31337759301641) (lf 117660831105070) (lf 1062970465587003452) (lf 31337759301641)) (node (lf 55531042054213) (lf 85769423536156) (lf 55531042054213) (lf 55531042054213)) (node (lf 16040911015) (lf 119854284357716) (lf 16040911015) (lf 16040911015)) (node (lf 3227943) (lf 8117450172732132589576) (lf 3227943) (lf 3227943))) (node (node (lf 778273) (lf 1116994973108994106) (lf 778273) (lf 778273)) (node (lf 59928551710733) (lf 1008906378532012078) (lf 59928551710733) (lf 59928551710733)) (node (lf 13577380161132323242088) (lf 122605478903828) (lf 13577380161132323242088) (lf 13577380161132323242088)) (node (lf 3293523) (lf 134149814779916) (lf 3293523) (lf 3293523)))))) (node (node (node (node (node (lf 286725) (lf 3359063) (lf 81367618846740) (lf 286725)) (node (lf 86441664369572614215221262) (lf 112155286855744) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 121509793849541) (lf 918836583665713198) (lf 121509793849541) (lf 121509793849541)) (node (lf 1657395039200706664) (lf 891817739512496148) (lf 1657395039200706664) (lf 1657395039200706664))) (node (node (lf 40133852209157) (lf 3473791) (lf 1062957271447273508) (lf 40133852209157)) (node (lf 10994736881380318601250) (lf 85764994203664) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 14430134423) (lf 12080513096) (lf 14430134423) (lf 14430134423)) (node (lf 13872528070710125199416) (lf 778296) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 1224996691971784712) (lf 963877532842246168) (lf 8117477217419641045042) (lf 1224996691971784712)) (node (lf 1107989974220161190) (lf 819738698689396760) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 1585337444088922204) (lf 918836586081779770) (lf 1585337444088922204) (lf 1585337444088922204)) (node (lf 8657969217) (lf 16375513183) (lf 8657969217) (lf 8657969217))) (node (node (lf 10330428900450345598996) (lf 136347495284771) (lf 8117459212916736180292) (lf 10330428900450345598996)) (node (lf 97926681079912863791333380) (lf 98966516072476) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1908841) (lf 1117015860944175200) (lf 1908841) (lf 1908841)) (node (lf 3195179) (lf 8117459179931387346952) (lf 3195179) (lf 3195179)))) (node (node (node (lf 1335431) (lf 3408225) (lf 9932603412) (lf 1335431)) (node (lf 2214830105) (lf 117660831105096) (lf 2214830105) (lf 2214830105)) (node (lf 1695823) (lf 1008918473160097838) (lf 1695823) (lf 1695823)) (node (lf 16846315699) (lf 12818284580) (lf 16846315699) (lf 16846315699))) (node (node (lf 5033385995) (lf 89620398407696) (lf 1099008059235991588) (lf 5033385995)) (node (lf 11142328850567594852390) (lf 100067638165520) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 51133398278219) (lf 136351522422868) (lf 51133398278219) (lf 51133398278219)) (node (lf 2056411) (lf 1004411581708681284) (lf 2056411) (lf 2056411))) (node (node (lf 14161436819) (lf 878304192388087836) (lf 1044942872669356088) (lf 14161436819)) (node (lf 67624059232299) (lf 1116991673835913240) (lf 67624059232299) (lf 67624059232299)) (node (lf 1892581) (lf 963882476215304256) (lf 1892581) (lf 1892581)) (node (lf 3178761) (lf 630578718380752904) (lf 3178761) (lf 3178761))) (node (node (lf 3959644179) (lf 119858847760419) (lf 8707908145663846449220) (lf 3959644179)) (node (lf 98531217821735768159698950) (lf 85766739329052) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7315742795) (lf 882810539452432392) (lf 7315742795) (lf 7315742795)) (node (lf 3178809) (lf 7231790286609372577804) (lf 3178809) (lf 3178809)))) (node (node (node (lf 2483200005) (lf 3539307) (lf 91263491948580) (lf 2483200005)) (node (lf 319523) (lf 981897981551394894) (lf 319523) (lf 319523)) (node (lf 63228026200147) (lf 100067638313014) (lf 63228026200147) (lf 63228026200147)) (node (lf 136905641205941) (lf 129757338239012) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 42333143932939) (lf 112163272884240) (lf 7748524314949199642662) (lf 42333143932939)) (node (lf 133603213631667) (lf 100061195714576) (lf 133603213631667) (lf 133603213631667)) (node (lf 53332555816989) (lf 927841584031465526) (lf 53332555816989) (lf 53332555816989)) (node (lf 140754267570396) (lf 13289119814) (lf 140754267570396) (lf 140754267570396))) (node (node (lf 99516339658901) (lf 981891931620196380) (lf 1098993765584617528) (lf 99516339658901)) (node (lf 1423172670715281436) (lf 1008889885857677336) (lf 1423172670715281436) (lf 1423172670715281436)) (node (lf 7852597349) (lf 981896874993221704) (lf 7852597349) (lf 7852597349)) (node (lf 3391763) (lf 9002677715489687502856) (lf 3391763) (lf 3391763))) (node (node (lf 33537051025421) (lf 918841538581725238) (lf 8707854105766852788298) (lf 33537051025421)) (node (lf 50033081294923) (lf 8265060165114212745244) (lf 50033081294923) (lf 50033081294923)) (node (lf 62129722712141) (lf 860268902083624972) (lf 62129722712141) (lf 62129722712141)) (node (lf 3178821) (lf 76969840934924) (lf 3178821) (lf 3178821)))) (node (node (node (lf 9597689991) (lf 3309941) (lf 458788) (lf 9597689991)) (node (lf 10847144907794593103878) (lf 119859854573658) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 64327135158341) (lf 1116994974249844794) (lf 64327135158341) (lf 64327135158341)) (node (lf 16577880247) (lf 882810542271004722) (lf 16577880247) (lf 16577880247))) (node (node (lf 1171471) (lf 107212584632344) (lf 7748524317148222898218) (lf 1171471)) (node (lf 31339772796967) (lf 7516782608) (lf 31339772796967) (lf 31339772796967)) (node (lf 14832853149) (lf 100063075008566) (lf 14832853149) (lf 14832853149)) (node (lf 2105535) (lf 1062960575552520266) (lf 2105535) (lf 2105535))) (node (node (lf 10268893331) (lf 13086752814) (lf 13556596796) (lf 10268893331)) (node (lf 1597507) (lf 1116976278525345816) (lf 1597507) (lf 1597507)) (node (lf 1892455) (lf 1117004865827668044) (lf 1892455) (lf 1892455)) (node (lf 3473695) (lf 990866690986672136) (lf 3473695) (lf 3473695))) (node (node (lf 121506840682637) (lf 927843788759089210) (lf 121506840682637) (lf 121506840682637)) (node (lf 8634058124478226456770) (lf 112162266251310) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 7584211047) (lf 945860934504169484) (lf 7584211047) (lf 7584211047)) (node (lf 3342667) (lf 8707745985290935238668) (lf 3342667) (lf 3342667))))) (node (node (node (node (lf 286727) (lf 3539287) (lf 945837291111481364) (lf 286727)) (node (lf 1564833) (lf 117658683621440) (lf 1564833) (lf 1564833)) (node (lf 121509793849485) (lf 1116994970222805038) (lf 121509793849485) (lf 121509793849485)) (node (lf 7852679219) (lf 9932890132) (lf 7852679219) (lf 7852679219))) (node (node (lf 9740205143286557491204) (lf 10939293712) (lf 13556596772) (lf 9740205143286557491204)) (node (lf 15772115115) (lf 918820090991050768) (lf 15772115115) (lf 15772115115)) (node (lf 9076798001593970114710) (lf 981896881033134156) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 141303956283625) (lf 127556167467064) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 5570207763) (lf 107212585173016) (lf 107756703416376) (lf 5570207763)) (node (lf 35737953558553) (lf 83568521232408) (lf 35737953558553) (lf 35737953558553)) (node (lf 1585337444088922144) (lf 102262098264122) (lf 1585337444088922144) (lf 1585337444088922144)) (node (lf 17249018081) (lf 1044950575089516626) (lf 17249018081) (lf 17249018081))) (node (node (lf 84122774184073) (lf 107214598996022) (lf 7748542345840383574084) (lf 84122774184073)) (node (lf 125358017388738) (lf 963869286773473308) (lf 125358017388738) (lf 125358017388738)) (node (lf 66528037642341) (lf 1826879) (lf 66528037642341) (lf 66528037642341)) (node (lf 3326251) (lf 120955406614536) (lf 3326251) (lf 3326251)))) (node (node (node (lf 1597579) (lf 3514795) (lf 107762072190996) (lf 1597579)) (node (lf 2214797329) (lf 112155823800355) (lf 2214797329) (lf 2214797329)) (node (lf 113813078204559) (lf 1008919572671741998) (lf 113813078204559) (lf 113813078204559)) (node (lf 66528306159701) (lf 108864469516324) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 10403029131) (lf 10939121680) (lf 801731997163995174) (lf 10403029131)) (node (lf 32439284424723) (lf 112162266251280) (lf 32439284424723) (lf 32439284424723)) (node (lf 138003542139091) (lf 119858847940698) (lf 138003542139091) (lf 138003542139091)) (node (lf 16846250203) (lf 13154115652) (lf 16846250203) (lf 16846250203))) (node (node (lf 46731190542357) (lf 107212853280796) (lf 1044943972181000248) (lf 46731190542357)) (node (lf 67623924949019) (lf 7527091320773662916632) (lf 67623924949019) (lf 67623924949019)) (node (lf 1876131) (lf 1117004865827602496) (lf 1876131) (lf 1876131)) (node (lf 3326217) (lf 76974940848136) (lf 3326217) (lf 3326217))) (node (node (lf 10537361547) (lf 12080930928) (lf 115462009143366) (lf 10537361547)) (node (lf 1035945575865442498) (lf 85769423683612) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 109412288176133265261412394) (lf 12818907144) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (node (lf 3391803) (lf 9002677717688710758412) (lf 3391803) (lf 3391803)))) (node (node (node (lf 10000343173) (lf 3342701) (lf 93462246801444) (lf 10000343173)) (node (lf 1400995) (lf 119859854393428) (lf 1400995) (lf 1400995)) (node (lf 102158438002440724053245970) (lf 1008906384169500726) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 8121147495) (lf 11140849702) (lf 8121147495) (lf 8121147495))) (node (node (lf 9887797105876965343236) (lf 117658683621392) (lf 134151559610406) (lf 9887797105876965343236)) (node (lf 8929061901273753084066) (lf 102258876825616) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 53332555767885) (lf 918834384642572342) (lf 53332555767885) (lf 53332555767885)) (node (lf 1056891) (lf 1004418178912763974) (lf 1056891) (lf 1056891))) (node (node (lf 702645114753925252) (lf 107212853608476) (lf 1062977062656868408) (lf 702645114753925252)) (node (lf 1564735) (lf 1008889885857742872) (lf 1564735) (lf 1564735)) (node (lf 7315693637) (lf 117653516222536) (lf 7315693637) (lf 7315693637)) (node (lf 3326229) (lf 882780298319003656) (lf 3326229) (lf 3326229))) (node (node (lf 51131384569869) (lf 963877534855512118) (lf 134154512400466) (lf 51131384569869)) (node (lf 99739700883462732043010058) (lf 927827292662120476) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1639371844329750604) (lf 1004393985764278284) (lf 1639371844329750604) (lf 1639371844329750604)) (node (lf 3293509) (lf 990868890009927692) (lf 3293509) (lf 3293509)))) (node (node (node (lf 11208351879) (lf 3424633) (lf 134148203675684) (lf 11208351879)) (node (lf 15503646887) (lf 1117015863829921888) (lf 15503646887) (lf 15503646887)) (node (lf 51132995510293) (lf 12080283712) (lf 51132995510293) (lf 51132995510293)) (node (lf 9150697582724241866934) (lf 11946156082) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 5301739535) (lf 837759151089598488) (lf 120957688315946) (lf 5301739535)) (node (lf 65424767508519) (lf 1117004865827602448) (lf 65424767508519) (lf 65424767508519)) (node (lf 14832738461) (lf 1116992771199991862) (lf 14832738461) (lf 14832738461)) (node (lf 2056383) (lf 14966997074) (lf 2056383) (lf 2056383))) (node (node (lf 12282159251) (lf 112163272884270) (lf 14764703804) (lf 12282159251)) (node (lf 680003) (lf 819740897712652316) (lf 680003) (lf 680003)) (node (lf 7986798631) (lf 1117004865827897420) (lf 7986798631) (lf 7986798631)) (node (lf 3195173) (lf 9127297032) (lf 3195173) (lf 3195173))) (node (node (lf 990879889489084564) (lf 963877535123947578) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 8634058124478159274122) (lf 123157382692910) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 7449927727) (lf 1044940126306500620) (lf 7449927727) (lf 7449927727)) (node (lf 3457359) (lf 111060070252556) (lf 3457359) (lf 3457359))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3473755) (lf 9002758786880050085908) (lf 77978150488493595035746308)) (node (lf 1564827) (lf 123156241842240) (lf 1564827) (lf 1564827)) (node (lf 130305886822541) (lf 123151745286190) (lf 130305886822541) (lf 130305886822541)) (node (lf 111830139851395719213236274) (lf 1044940126843371540) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 83572078723204) (lf 13086752803) (lf 14764703780) (lf 83572078723204)) (node (lf 1941675) (lf 100059182383120) (lf 1941675) (lf 1941675)) (node (lf 16711950489) (lf 113261777944654) (lf 16711950489) (lf 16711950489)) (node (lf 1153058410315284712) (lf 122608700391484) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 10134659219) (lf 107212853067804) (lf 120952453562424) (lf 10134659219)) (node (lf 1405158271937331224) (lf 98966247571480) (lf 1405158271937331224) (lf 1405158271937331224)) (node (lf 843877) (lf 112155286896704) (lf 843877) (lf 843877)) (node (lf 3219847) (lf 1099000918718709842) (lf 3219847) (lf 3219847))) (node (node (lf 10805780629) (lf 13087703104) (lf 120959433146436) (lf 10805780629)) (node (lf 1026932878448541828) (lf 1116991674104348700) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 13282160193960349040712) (lf 666607518017028104) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3506479) (lf 8117513223126915891208) (lf 3506479) (lf 3506479)))) (node (node (node (lf 1089541) (lf 3228003) (lf 8560181044298291658772) (lf 1089541)) (node (lf 6509830161) (lf 981896882039767116) (lf 6509830161) (lf 6509830161)) (node (lf 999912930287337614) (lf 7516880942) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 13724918087124272316500) (lf 778276) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 13624270987) (lf 100066497314832) (lf 11140562982) (lf 13624270987)) (node (lf 11289920813158002606098) (lf 119858847760400) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 9224371956933029675210) (lf 136351522422896) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 16846332125) (lf 990899682979577924) (lf 16846332125) (lf 16846332125))) (node (node (lf 10182981046451145187346) (lf 918841536836894748) (lf 990902974870536248) (lf 10182981046451145187346)) (node (lf 102816351084699) (lf 819738702581776408) (lf 102816351084699) (lf 102816351084699)) (node (lf 1892515) (lf 7516880960) (lf 1892515) (lf 1892515)) (node (lf 3293453) (lf 666607515399782408) (lf 3293453) (lf 3293453))) (node (node (lf 14698111123) (lf 136351522422851) (lf 134153707094086) (lf 14698111123)) (node (lf 8486466157489704943750) (lf 85767544700956) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 15906726059) (lf 1004418174752014344) (lf 15906726059) (lf 15906726059)) (node (lf 3350935) (lf 909804095509135372) (lf 3350935) (lf 3350935)))) (node (node (node (lf 13221666949) (lf 3457393) (lf 909820588183601188) (lf 13221666949)) (node (lf 1315106069256880132) (lf 136352529055828) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 1089990970954113218) (lf 102266661568570) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 7986798679) (lf 105014769418282) (lf 7986798679) (lf 7986798679))) (node (node (lf 10537246859) (lf 123156241842192) (lf 1044928579018096682) (lf 10537246859)) (node (lf 134702322573461) (lf 112155286831120) (lf 134702322573461) (lf 134702322573461)) (node (lf 12839366271999406669900) (lf 1116992771199664182) (lf 12839366271999406669900) (lf 12839366271999406669900)) (node (lf 1007735) (lf 1099000917913403462) (lf 1007735) (lf 1007735))) (node (node (lf 810733705035423876) (lf 12080930862) (lf 945863679390810172) (lf 810733705035423876)) (node (lf 516143) (lf 918817892505059352) (lf 516143) (lf 516143)) (node (lf 6778560549) (lf 117655261069384) (lf 6778560549) (lf 6778560549)) (node (lf 3522841) (lf 1044909887320260616) (lf 3522841) (lf 3522841))) (node (node (lf 85837127663781805736280076) (lf 107214598438966) (lf 129757942218856) (lf 85837127663781805736280076)) (node (lf 120410416455883) (lf 85769423847452) (lf 120410416455883) (lf 120410416455883)) (node (lf 1941739) (lf 1004410478438940684) (lf 1941739) (lf 1941739)) (node (lf 3227975) (lf 9395732492) (lf 3227975) (lf 3227975)))) (node (node (node (lf 13356032135) (lf 3539321) (lf 127550328635428) (lf 13356032135)) (node (lf 1908903) (lf 702645106632753168) (lf 1908903) (lf 1908903)) (node (lf 12544308438262509764628) (lf 12080513088) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 66528440295481) (lf 990896933328093234) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 5301985295) (lf 107212584845336) (lf 97860561862706) (lf 5301985295)) (node (lf 65424633258007) (lf 136347495596048) (lf 65424633258007) (lf 65424633258007)) (node (lf 778331) (lf 1008908577555349562) (lf 778331) (lf 778331)) (node (lf 1958111) (lf 15570821224) (lf 1958111) (lf 1958111))) (node (node (lf 14429905047) (lf 10939433006) (lf 990907372917112892) (lf 14429905047)) (node (lf 1728707) (lf 927827290380156956) (lf 1728707) (lf 1728707)) (node (lf 15638257863) (lf 981902372551442516) (lf 15638257863) (lf 15638257863)) (node (lf 3326245) (lf 7453367386077380771848) (lf 3326245) (lf 3326245))) (node (node (lf 270363) (lf 1008913531397734458) (lf 270363) (lf 270363)) (node (lf 42336231399437) (lf 100060390408238) (lf 42336231399437) (lf 42336231399437)) (node (lf 131407344877774) (lf 1098983321835044876) (lf 131407344877774) (lf 131407344877774)) (node (lf 3195219) (lf 120955675049996) (lf 3195219) (lf 3195219))))) (node (node (node (node (lf 1335429) (lf 3277149) (lf 945837291111645204) (lf 1335429)) (node (lf 1826967) (lf 136350381572160) (lf 1826967) (lf 1826967)) (node (lf 1062962225558880396) (lf 5637734446) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 16443662515) (lf 105015306240036) (lf 16443662515) (lf 16443662515))) (node (node (lf 2885787659) (lf 112161125400643) (lf 990907372917112868) (lf 2885787659)) (node (lf 25841409253391) (lf 5637521424) (lf 25841409253391) (lf 25841409253391)) (node (lf 16644751512) (lf 117659824472148) (lf 16644751512) (lf 16644751512)) (node (lf 8255266875) (lf 115461539381308) (lf 8255266875) (lf 8255266875))) (node (node (lf 12013723795) (lf 107214464581660) (lf 909834881834975288) (lf 12013723795)) (node (lf 1531963) (lf 98966247735320) (lf 1531963) (lf 1531963)) (node (lf 942183) (lf 123151745351744) (lf 942183) (lf 942183)) (node (lf 3318163) (lf 1099005865245966440) (lf 3318163) (lf 3318163))) (node (node (lf 1269787) (lf 12080283683) (lf 8117513256112264724548) (lf 1269787)) (node (lf 98531217821735768226848834) (lf 819740899725983772) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 136355080093924) (lf 860285394489851912) (lf 136355080093924) (lf 136355080093924)) (node (lf 3277107) (lf 9003001974662858768392) (lf 3277107) (lf 3277107)))) (node (node (node (lf 4630585349) (lf 3178857) (lf 127553281785876) (lf 4630585349)) (node (lf 15100813465) (lf 112163273179212) (lf 15100813465) (lf 15100813465)) (node (lf 1728595) (lf 1117015860944044078) (lf 1728595) (lf 1728595)) (node (lf 136905641320629) (lf 120959097602084) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 7453250302387237781643) (lf 10939269136) (lf 107763280150566) (lf 7453250302387237781643)) (node (lf 133602945179827) (lf 100059853537296) (lf 133602945179827) (lf 133602945179827)) (node (lf 9224371956382669815962) (lf 837769591886659638) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 17248919773) (lf 1062972120760156228) (lf 17248919773) (lf 17248919773))) (node (node (lf 86321931657363) (lf 107212853379100) (lf 15570108472) (lf 86321931657363)) (node (lf 1126004372998078634) (lf 83567716073496) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 1990819) (lf 136347495825472) (lf 1990819) (lf 1990819)) (node (lf 3440913) (lf 7748299118475156291592) (lf 3440913) (lf 3440913))) (node (node (lf 8043618171440365453450) (lf 100066497396790) (lf 127556905664586) (lf 8043618171440365453450)) (node (lf 57729259970569) (lf 1116978477548503068) (lf 57729259970569) (lf 57729259970569)) (node (lf 16846250155) (lf 1062954524547579912) (lf 16846250155) (lf 16846250155)) (node (lf 3473729) (lf 91268860657676) (lf 3473729) (lf 3473729)))) (node (node (node (lf 2617319431) (lf 3424627) (lf 4026990628) (lf 2617319431)) (node (lf 30239724199943) (lf 117658683834454) (lf 30239724199943) (lf 30239724199943)) (node (lf 8929206034056095482002) (lf 963872586918969402) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16712130791) (lf 11409285162) (lf 16712130791) (lf 16712130791))) (node (node (lf 112710479093893) (lf 136350381572112) (lf 107763548586026) (lf 112710479093893)) (node (lf 134152566751380) (lf 136347495432208) (lf 134152566751380) (lf 134152566751380)) (node (lf 15101305051) (lf 9150503894947532996662) (lf 15101305051) (lf 15101305051)) (node (lf 2105595) (lf 1004418179181199434) (lf 2105595) (lf 2105595))) (node (node (lf 3691192343) (lf 107214597963822) (lf 1098986069003108412) (lf 3691192343)) (node (lf 11806208975238779568160) (lf 9150503878454858579992) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 16443613413) (lf 136347495825480) (lf 16443613413) (lf 16443613413)) (node (lf 3490077) (lf 9002758780282980319240) (lf 3490077) (lf 3490077))) (node (node (lf 121506572230805) (lf 107214866481210) (lf 8707854110164899299410) (lf 121506572230805)) (node (lf 120410282221707) (lf 100067638165550) (lf 120410282221707) (lf 120410282221707)) (node (lf 15906676941) (lf 9395757068) (lf 15906676941) (lf 15906676941)) (node (lf 3490121) (lf 7453367388276404027404) (lf 3490121) (lf 3490121)))) (node (node (node (lf 40133315338247) (lf 3359103) (lf 13153894436) (lf 40133315338247)) (node (lf 1400875) (lf 83567715745808) (lf 1400875) (lf 1400875)) (node (lf 12618104422856248672278) (lf 12080283720) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 13872528070710259515496) (lf 107764957872184) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 10035172900632860393480) (lf 918841536568459288) (lf 1062947375842558002) (lf 10035172900632860393480)) (node (lf 93696104730989123407757334) (lf 702645109585575960) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1827035) (lf 102262098165818) (lf 1827035) (lf 1827035)) (node (lf 8658034801) (lf 15839256684) (lf 8658034801) (lf 8658034801))) (node (node (lf 31337759285257) (lf 119859854393390) (lf 1062977062656868412) (lf 31337759285257)) (node (lf 46734143692805) (lf 1116978477548290076) (lf 46734143692805) (lf 46734143692805)) (node (lf 16577781959) (lf 1117012562409111636) (lf 16577781959) (lf 16577781959)) (node (lf 3260711) (lf 8560172030501967134728) (lf 3260711) (lf 3260711))) (node (node (lf 221207) (lf 4832362531) (lf 221207) (lf 221207)) (node (lf 59929625468997) (lf 100063074762798) (lf 59929625468997) (lf 59929625468997)) (node (lf 13577380161132323242088) (lf 860280997248581652) (lf 13577380161132323242088) (lf 13577380161132323242088)) (node (lf 3342675) (lf 8117513225325939146764) (lf 3342675) (lf 3342675)))))))
set_option maxRecDepth 524288 in
private def p36481 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4bbe28084fd09314bb61ad816b06094bae11684d109ea1c0428591798cfe457e414886f90e221ba868c4f5045a1344285502b8dc21ba43614f9f86d2012409c8f9f0711116e314845aa02f06bc06b81ea9fb3405c868846921853f56815917908d2457a22dc12708b53e967ec8fa508d23f52974c4f50e12142c93b8362a5cf0dd42e08540872f01541cb434186b20d02972c209042606723c7c5a9013e1494144883d0f6e1e3a971c211043e0672970d2d50476084c0f752df823a117296ec50109fa127296dc6e30b621b2296cc4ff0a02115a96bc5810afa1bea15bc24b056d4b5611d819c9a232f6468883451a71427e1bb811d08b540463548340a01f427c80784612021427e2378469213d34266978bcb068a3422969c37708b54b462b480610b32023c421872d90461cb2967c3730aee0eca919c6050f2348cc3c852cd81da0aaa2b7c56f0c220bd429282690e4220f21a1c35906854b2e1ac86a906854b260d881f09fe315242cc4fe78492027c1454b27964e3f9c7f283f520093f9e5938ff107e63f9a7f9c3bf0a920e227f8c3f9164f3fcc7f883ff1fbd2c4e5898b27188a0c546294b27861e0c4c63c4b13964e2c4c1888b16a34b0fec1fb91a4a58f011496152c5849202a414552c38a9e0e2a3e7c8230f9d4b06087804708d649043a581388e9b208c3a64f9f8fa21d3e3db874e8f133e5c7cf84671ef91d0611b870509ea17ac1ab80ed063e2094415888110b21d8c3c8887f0e82215c95f82ab020a041c301860504fe15ac02f809f007216a42a2828b0f1a1e24411886b0e3a20dc3be80170a4a09a40b18655040e1b740cf869906854afe2f5835701da0aa2286c4f50e0a1432366c0e301ae1b340378034a57b153495dc03d04ad4ae62a685d0a56f1e143b647498f361d2295ad29b0e161bea959c0a905111e6e43c879aa5634ac48cd855323b54ac62a6854f23394abe31e8540a55b049c22f42fd86aa0bf293ac35124e94aae01f8386859300d490382c906114aa605983e8a54f1ee4952c8810f214a8e27a850d03a64a86413875b90fa1d6a94fc605253b48cc3f4529b8d4a1a8c2a052998b7217da94bc0b307d54a56949919b250a4632949d29307ee0fd47fd5293a382100c7f752918b7a0fac1f3802d0d561502947cf79251b3e4c1fa8f8aa517080408252898d4e139c3645287834a12aa942c3fd07ea3f82941c0b307d94a0627386caa4ff3de47c984031e5d49f693e919b08023fea93ec3ff080a3f8293dcff723a6100c8cb527989ea08e493a850d24ef1f04416c82f105949d611c8364a4e71a840d58332a4e313fc1ac86b30df50e4e02b8392a4df18a409382d083eb18642a0865f0c9507ce0f9820903e94976292925d0ba149b6239810d027509662a58258a4d715c403283a4a4d3095c04692678ede1ca643d8728a4cb09143b68258a4c7212c3b8526180a607a4072525f8e261f1a92ec84910f220ca92dc4710c710956122825484b70914021825aa4b3169c2e65257838204ea92ac5a90b99494e9088848a4a30e1c927c5d10f96212e435884a8e3f1f3c38f924d8eea095a38dc71b10ca18e2925c66d02ee0c223f0c7e110f21f1a924c7e110f21db2923c195031e088a922c553009211cc1c54397882a0e5a921c46b021e04ea920c55504b548fe11682070a161d8c44088248e971dcc428874aa47b01541c9523b8d0a48e63aa882f10e948b61aa815f0ca60bfc34287a1110221b20abc6a7097505460ab801d02a1485e34686950df5174e1ba92168b9f174c28c85cea43f169c1fc85d0a42f170405e83ea8fcb14742cb47798232045c11140098012485c90f803d24560dc401b8397007a158484d43918b3248b43bc400981da03bc90b921f007a0024001839107e2102c84785a707a21f9438f878d000e488a1c8c371006e0e428f4c37107211b360ee81e301ae088c08b91e88d971b2c36f86cca3d30934072803503ba078c8f451fd84a20b5c8fe52258012000c912478382d6067221cc50308711c863908782a46f1e043ecc8230fb148d636e860510fe48ce4408852a46321e43f047d386e20e5a389c7130fa548be3e9922d90f220fa915c417213548661b89218a0af16a42d390568f0b21e43c24007800e000c2d48288a45305b411147fb8e361fea913c009000221062b483a28e2f1c5c420479f8e361e7a3eac7170fa948962d383d0a4470a5482c522186e20e5290fc03f007a41fa90ec5d124371f8443c88488ef721ec3bd52198ac60e5a90bc03d00723ee290ac11b02a9484e3bd887b0f0d484643c87788f4f1de443c87a68f3b1e74907c86b0f114836084920b9056482642c874082e305c40ba8034a40f05cc0b78034a40b05a40b38034a4071a9c0d984ba8e4b03b4083436386a20d8a391c5eb0e0a13dc07682370a1a209441587250e4620443a08857095604141fe8602a40302d414951ff87fe3e3a8fec11b0c3e0b428fdc20b042607c288fd11f224a0fdc89b511f87f6100488f516b86ea0dc48fd916b0806454a8fdc3fd07ee45728fcc24d005214d413951f7841a08540f851f588da11848a34257848a095a8f9c24d0a660b1c13951f1946e47be2208a34a3db1b9c36f81b1068147ae03791e980e6088a8f3c05302a947968f291e7007200f47d051e7a3ca3cd40218f22a3cb00ec02080471e49) (ReplayFast.packedGroup 6 0x314e1858c52a6cb05ac18453378bd24cda9b1c0ef08560ef4302536181da4d729afc05301c94d761b1933d02094d6e2f593412652180a9acc1d70ebb1d740825357835612aa9aac16b06154a2e94581d6a6a715841c75351847a13b428a534f836612f29a6c5e908514d2e2c183b4a6934cc4974534787ae12f29a2c55126321b4e93185d08c0f06f435984bc8c03181c3698600a68708b498e534184564cfe3838362a67b1d0c3e0533b899e329a99cc70906c54cde0778428a66b4824083533390a21812998c4d1194d4cbe0eb92a126394cb635384bca65717a41cd842aa6531f0c42e5327a63e143a992c7550f814c8e22084a8a6434c7498fc82d10b54c2e9488106a5ef1fa439d52f18be20aaa3aed2090eb94b463fd87cca59b0fdc83f52c79052202c23f52c3a6364b069058106a5671c7441252af80ce01a4111520da41a4c6a955c20710714a8e082860325231d1442e52878aa64c2a93dc0ef020d49e6093862905a549b600c802502a91d061ac87408d9b014c36652698aa649923c7c2490f1d0b261ad82c8a4b7157c957523f89ea48fa928c36924a11c8e2628722a483194497b456f848e15ba916c3bd25a1469611692a29fe700f4934450b8e02142a445c313245922262a6925a910f155431c488586a249e2441d27d24f5220627b92f090ff0ff48d2487d88064b1a43dc03f1fe521e61ab92cc90e30914960486b86d24b0a432c3692555217e2d692b290b313dc943484186d6210242bc047248120be2aa825684b3091412c482386ea4a4240cc04924d90ace12582b284a70914129436586a20d92154c35705510a1e124828685170924145428984920a221eac36d07a91f1611a8724873f0dac1cf43a586d60e9217fc35505fd09a6123826884cb091c1324267848e099a131c24704c509ae123826a85570d5c15542a586ae0a921e8c36d07a10bee1aa82fa854f0d5c15342b984960ae215ac24b05690d861a8836086bf0d441af438786d20e1a1c2c36907090e2e1b4838a889f0dbc22743a186d60e821d1c36b07450e9e1b583a688970dbc225445386de114a226c36f089912ae27b84aa885313ec21447318f8a1cc2055c7c501551f0e3e287c28f331f143cc47578f8a1d5a3a2c7c50e89081e41782068ebf20bc3af47f1905e1fc23efc82f10311d0e41787428f6f20bc3ef4755905e1d523bbc7b70eed1ce63db87388e5f1edc39740179046005a39bc8230e6d1ff641187fc90a3216442b47ef90b21fba3cac8590f29185e4388616900b21c4402480b90e2202a3eec8710fb9045643e8114902721f4409480390fa200a3d7c87d0f5d20d644088348e3b220438e481191022042403c881100d1fa644087e88f5b22043d647a191021e82423c85110c9207e428881e8f6b21443da47ab90a21eaa40ec86b10391f8e43587e28f6721ac3d9473590d61cd23d4c87b0f511da643c87688e2321e438847f590f21fd236ec8870db920f644586dc9077220c36e483991121b7241bc8850db920d643f86dc8c2f217c30b45af908e16ba292c8390a4920ce41b85248ed720d42924769906614923b3c83d0a491d8e41d8524840f1da410347478ece081a398c76b040d1c763b18206822b1d1c08a40ab8e6202aa00bc71d002d1c6638c80168e2b1c5400b47118e22005a199c35306650cd61a98334895313dc254447f89f211fa23ec4f908f9120627c8480885713ec21543cf86da0f3a1e9c36d07a50f361b683cc88a30dbc228531d89ea142a283c4f50a0d142627a8508a5ff08e497f508186b242021cac3710729055e27f8156a5b71bac96d439786e20e5a973c24f25cd40461ac9010a5bf0ddc96f531b846e143293ac70924e94b162d692c4a5530dd495452ad8c524ab2941c375250549161b49244a633154412d527386a649ca94bc375252d49ae1b5926a87270dc41c9523d86e248f298bc55d2441480e2739202887b140c21e44b789fe12da1c7c371071d0fbe1ba83ee87d30dd41f443e786ea0f9a21bc503086d10d628184348877140c21d430786b60c1a185c35b06150c361ad830c88af0ddc22b433f86b20cfa19ec359067909ce1268272a403093c90042cd84a20b32168c25105a1117e1bb845e88b30ddc22c43b586e60ed2247c501091d0c161ad830486130d6c18442d584a20b52167c251059d0b4e12882d28527093c14943b386e60eca1d7c373075d0ec61b983b087d70dd41f543ed86ea0fb222ec37708b912fe27f84be897713fc25d44b989fe12e225ec4ff0979145627e8514876f0dcc1db52d986ee4b62937c25124dd492e1ad924aa62b015c90c531390521d4e43887528ecb1d94103531180920e22987c10f1f3d2036417880c8f4721c43d1530d836207aa985c63726130e24983c7cf10cd404e0868f9e9fb3404c7ec53058e9a219a1dbc0770b060eda981c2510d521a8c16a438986d20e22980c35b0cc605ac18452ff89ea1c2428552fd868a4bf280ac6a709ce1b1a22dc37708b5404e809901508e64302809c46b08ce404a97ec4d125e54bee11583450346075297cc47308d6468297bc70109f24bc422088111026220443e88251012142c0fc847ea5eb1c0426890d10ec308b441881d50f8a1d82979c23925d14bc60d586a1088212a2840c6a9067d403e807908120161194841450f89ea143a1cac0510729)) (q (ReplayFast.packedGroup 6 0x52ee1ac880d8b8202f414946118ad2018412585a904ae1db43ba876f0e261da4396871710820e9430a86130c22023c2cb85990bd2500c37f880d107152e601e8258a96f39341c7835b0a4e09cc00c91e8a96b50ec44454b38b521da2a58c2771c9952be2d683d0a95b2d7ca54d4a919bd52ae77881cb1c1952a618783131a5d4e662a5939904b1529e53d831114f9515e0869456818f1db43ba87110e9a031c09d54a58ffa1dd2a51c35b2943160c03b8272a93f011c0bf9456a93b16d4941549b8aa2095c931921ea933025ca4bc02301c9525638f838aa9271ddc12b5491909e523e3bb8254a91b2e5c0ea548b8aba0e4aa44c0a1290f1dd439b80d2a90b15a41cf5483895a4a0aa40c48328ff01b41da547d8142034aa3dc563072d51e63b988470c652fd61ad8b0997ea0c4c5845477882e1f4aa3ac55d071d51ce1ac835b28e3049c31482d4a8df015c98b546d9096172aa2dd45b019d51ae001800505161e7415c4ccd9a7e0c4c666546990a61812a33c5eb054e1e6441e5465869e05f40c094670626306ca328adea8cf0d3c1ad8bf5157e519607692bf0f2a1d1aa31c139260a18daa30c61f059d517e04f80d2a8bb16a47f3545b8e6a1dc2a2cc1e923cd515e09c874b04b151562b08413071d514e1de856900c20e92a28c0470272513e3a58256a89b0ee42b48ff0a897120c84f54498906511e2bb83b4a88b04740a954438ac60e52a20c35b287f311c58c830f18d150f612b86372877211c3b954398c1e18daa1bc057033950d62ae8394a867187496f52c788de11a496392fea863482ca02542f8bd6180a9e6c20d042a4f32a16c70726bb08d49ae542b8f8620f2a14c441078e13248e246238c4e188aa13c04704a55096066822903ad508e328867ea84317ac302539d81ee4e72a0fc0b7015a107a9e9c23701de4f4c287541d807a1554a0dc08f2833499c12b5417837a1acc25d5415847e2af63868abca8274cf41b2541189d21c34a07c5e10d915036262940b878e46f2a04c7092809501e11b89b8a80b08dc287540382c2194423f54018eee1d9a9ffc2ad0c5a0b829fed207006a0af418442ff8626057c32982fea7f705dc24753f98ca21a029fbcb2710fe464420191c6a7eb04940908222a7e70d640d88222a7e306c41a153ef83660f7425e53af81124eba9e3c165278d1eee02b81528f5f0cd43d787baa7674ecc1c3533984724ce29f6c6a126ad4fae0d89010a7d3187c32553e7846a4afc9f2c707254a1ee41b253a9906a4ea2945c2290e861d7c94553e3a41604129d5d3ab02094f8611b9375020d4ace27a81612566143a9ecd3d9036e0b329efc29906854f7602f8268a7b702240c553d9a4de4f6416747a583161d543d253d98c4e12ea9ebc04f012d4f560b78304a7a710a49e8c7ef10554f3e07192c8a79b038c0f553cb81de03b461844b986ee0dd425c53c9836207ba9e3c65b05f90f7e1ef81bb09794f1604b814d804a05329dfc3d7277d4f0e39887f2a783059432d92aaa77f1b7c37184bd042a10e29dec3530f5a1c741998159055a0c229ddc1a509511ce639c87d0a7730a2c02f80170f194ece2cc93878e2e1f229a4c6ef0d914d1e0278152a677013c9578034a66301448f451ed8ea61ef41b24cb78d4e4d1a65ac1b309c207c2658c5290a72192a653c28d27653256405882898f34e1c2144bf38ab6192a55ec4e90a2926ce4288600910b2fcc4428abd136631e411a80c126a232d438480e3192a4e14904882b26764c72442c885196d319e11d81f0910b26cc55e8c67192a4d4465a8c79110a2fca633d351196a178427786cb084a10842b183c5194e192c351861f0c3a1b2437291ed240632dc6338cb10d4206ac26184ab263626d64098826936732dc4d982951369494e1b181d7172f1d7c3e049b981de04124dacc790e0e03041a88abd172e08a44dc89b517e603b49c2938b0bd64d8439d92090e860d1495287bf10b6319c95f887906ca181496585a904ba161c2a2856b033e06f40da81b904fa32c402684f701ca00d438e83f100b60bb42e8925304d126ce65b8c790e0e26cc64a8b97157a03341148bf3270a4e2c39d85c5254a4afc4dbc27f053926ce5cb85e1196e2fcc4db8cb5136631e24dbc70d09d21b2c21286c90ac61a8c32549b3957a08a44db89b326920d14633874126624c6a9dbd37707114ed6247816d09454ece1628034a76306b40d78034a75f057c0c553ad8c3a427a9d5d2090e8d1fae40987eaa753214c3014c5383624b2a442d3a923f64cec2f583570e0a08dc27a89b713664c6c44292e9104a1d049528c67257e21e4193825d106a19341778c52a75326dc4d984c109ce4c6c658874118ce1c8e0d586a10e454e9e37086e90d914e9639c884ea7470a4c14e53a18e1a1aa436446658cca1bea9cfc3c7273b17c421446238c461bea9cdc5f105514e662cc93978e2e1dba9cac60f0ed14e4e02280d2a72301b404b538f8d4e137c364538d8e2249929c5c0ed0bd64a8a9c4c1a3068a075a9c3d2f702094e160768104a707158c91052298a0248a29c0c145027e00d29a8c70d26a14dfe0448106a64f4c9c301537d86162c4a9bdc7c1105a143a9bcc05523d14dde3bb87d0a6eb482c2875373a54a1cea9b8c21b03394dbe35083c709554db6903830aa6d703dc21553698d6612fa9b3c12f030d) (q (ReplayFast.packedGroup 6 0x390c00094a31c5e0f2c71f8e250d8216bc72443cba94638bc1e58e49108738942d7c67b28990f2e1e594a31c5e0ee42b485c506b616bc71287d10e5e09d46cc8061074651342cb9269011a19f42f48313062a06040778cc508024a8a000d4a31c5e390c1dc883f10861c4c3e782851bf6000471f85af1c9211b41c48385008a489c1f98dcb084e38c42da92968b5f528c717835b23f209342af83cb07120e1c23083f3080238ec7188dcb0c3a04742da80b300a6150401a805b29950f2e01f94c88003528c7178e430772210c3e782851bf620fc00083238d823922000c713294638bc1dc856906d21bbc10b835b064621ec1c483851b320004022922700d60e946e582731c4a11e429994cb0cf6427c71884bf078e35fa191c71306d2119c71d9473023a387c125860f0ed20c8c1c38865006e01146cc8dcb073f06640f4814e8647528c717835b064609cc299909f25be11e4256839f079238c2191c5a100b6008c1d1842707920fac718428580920e24239846f1c921b0471f40c58216043416a8e1e815719c4a518e2f1c86171437386f51c4a1a5c31f94c9077215a41b4803f00c248b4a26817f107e210c6fd87130f361cb43e782d707460e9404683871c3e389c07784790496427c71d861502261da415c87110bda0a141e5869f0646031405585ae9b6b12b422b43839b3a528c1ad94dd1b6a38ac7218e2f1c3e0ee473d8e1d0ce239f40bd8e25092e12546348c4718f631fc6408c8505d20bac1c192c7245a37ec0cc8d989cfb36d4a518e2f1c56390c1dc94411c4938762af94a31c5e38ac72183b929ba387c1ac835b0c9614cc29c82731c4e008c73e82931c3939ee7218e492986221433d8e249b6b528c37386f51b6a39ec7698ed50d2e528c442867b1d0139eea6e8e7b1e223c7c73c94c3299a05ec02582570eea1d3439687cf299e0eec6dd81991c2e11cc0868138a99f05ec1c484731c2e06649348dbaa99b0d6c5898e8ea9871b9c37a8696a02711cc80954bf8ce23b960258ee504ad49a6030808e9e230ee402586e706b61bd434b888504ea369403082570eea1cb4047817b1d232c4c7424da59b8619ec6d24e7b8dce1bd475d8ec11cfe1a5c33d88849cef011c0bf941a9b6b18b46ce8e771b6a39ec74883bb1e2249a414b8e62a4d339f47504f118776018402583690abe0d6c12b94bf0d821dd43b7887b0e5a1c5c047944d02f619c43258b130c3a3a342308e8a9d2318b46da804b29463b4c1df82570eea1f3c1c38dd91cb6528c74c8e7d86b20c8462b4dd9853252ec6ec83f71d8939eea518e7d1cf6533273ec2751b7539ee73b83b929a2012c1b4855f048a1bbc10b835b04ae1db43ba876f0e261f3c38b8387289a19c432586c10a66182429c861d04e61da425d805b004601ac1d183ed079236aa73bd4a31d4a3aec6df856906b600f41de806104ae1dd43b7872d0e2e023c2cc817b0ce22c4c73f4e73803200940a94db5a9ba528c73e94d91cf2012c12b83b90abe1dd43b787cf0e2e0e24a2686710c9618743608e7308c239da6cecd9d294636d47528ebb1c5615a413a8da7077a00f412b876f0e2e1664722c67b1cfd36d66ce94c51cf636d4722804b1d22095c33d8ee58ede1c5ca264db59cf636d471a4e7ba9463b926dac04b048a0ee42b4836904ae49a43ba876f0f9e1c5c1c48387289a165c3178d9f8b8e1da26ced4a306b20d6c6ce8ef729ae367c6da802500d60b5430f8ec11daa370c7248f21007e537a6dacd9f29460d641ad82730a660b5408d8db51d4a38ac7028255008e39fc3ba872d04ea369c030817f011d36d61ac835b04e614cc16a811b28e6528c7888db51c5e3b3473d8e069e2339147888e191cf7012c12c8469276d36d61ac835b04e614cc16a811b0056042c2b3853128e636d471d8dfb08d23e7c712817f299136d61b48245009609643b687750ede31e438987cf0e2e533c1c483870b2e530c2e383eb1b6a1da42138443073d367ea518e671cd6387c73d804b04ae31e413a8d9ea9bf31e412b54dd86b20d6c16782cd0a66009413954db86b20d6c76094611ccd53661ac835b1cd6518476a54d7a9465356a6a8ea5077a36faa6ad4a31e3b0ee41df94cc9b3b528c6ce8ebb1dcb3b4c7218f1d009609d46dd83bb1dca37bc20194d69dcb528c76983bb0096535477283f529af1c7c43240b181620a4aa6ad4a31da60eec030804b06b6535412b80190eda09cc38994caa9ab02cca518ed30776018402582571d1e1dd439687cf011e21940bf83ff01ca385c0f48f18a99714c42b39297084e0e8aa5ec09f019d3676a5e94cb1b3a36fe13a8da69b3b367413a8dbe9b3b533ca6194bb29aa16a46ce54d5a99e530ca6a86090c2a36d2a61c2751b5536d602594a306b609d46d48db50772095c3ba87cf070e0ffc2018db92986364aa6ac04b06d2534412594d3a9261d9aa68d4a306b6159c2b4827300d636a2a67c3f50096528c12b87750f9e0e1c1dc94cd84ea36a26cec2751b39532ea5e94c984ea3662a5ed4bd2989531e38f8386a98b528c76354bda97a38d2a61c4ad016611741f68025298314c41394c79807e0ef43ba87cf10ca100c1fa8c78a97b3ab4a5f83bd297a2192a5fc03d0e3d52f601e8eff08060fd412b8c798ad20ef4030876d0eea1dbc389872d0e2e2104047808d0b2e08bc07785f918f1) (ReplayFast.packedGroup 6 0xd641ad847304ae1dd43b9874d108e18dc30482d50216495c717471f80963ba438f92449dd3012ca3994951dab11a43498f149d1751cc74584691dd53a2e025947306b63b5431682570eea1d343e792451dd20704921813d1d1605ec1718b129dd30fc4316835906b638bc17182cc9dab012c1ac835b1b4a095c3ba874d0f9e04ec1c581c107e238bc16a8ed38a6614ac2cf4dd5809a52626d2c10b1b49332618983151991369e1cf8dd51b4e3812768c2570c1a11ac73fc71b0ee5369e14d8ebd008e51cc759835906b6095c3ba87730ee21d34423884b1bde3b0430f82d51cfe007401580251b4e070407283f11d9a0a5472c4ecd8b5217426d3c10f026605ec0bf80971b4d37be2358e4c873f387c1ad91fd073e3754443c6ef0dce0a6c362439f80960e7c2d7d49310d10e7e1ad85af0a56182429991fd28e60e7c6f78de71bee119c31b86710b3d0e7e1ad85af023647f4a398ecd073e221c7684b0786220c5458348878c12221a768c27b1e3d02c61ac80b0873f014c7688f1508c20e7c78d4ed180a6119c236839f1e153b361ad85af0c1247f476686331e093b3633885af0a5614cc2cf8ebb80023a9612e827c9d2b3bac2338f049c3f51cc1ad8ead0096387c8fe85af0c1209643b988471dd63c1474284671d0319ec31b4e1f9c3e383273ec25d1cf701ec13e4e1f9d5a012ca3982590ee6211c70f84731dd6393630686389c3f378470f82951cb9387e025825928e63bac3ba87cf0e9a00042b5835906b6043c234813b071607041f88e1f1c8b0b54717c01d0056039270fc6090c3e0da400082470eda1dd43fa87690f9e11442d485ad071612947908ee907e252726c8c41129392fd61ac85b70161165e3bb8258865f129c1e9400197ea0cbc71a8e2f0a9600041f88e4d29460d6c6c88ec71dfe39b412a87750e6e1f3c72285971b5e01ac13985330b5e387c75683b9070d387e1f884170826378442fd4ab28bd165e5fa8eff1c6a38bc2a58e4d04aa1db43898e450ede1c5c3ba87cf0e5a1e14a518ec70ad236441228001077a018470f85970b320e8c0468ead0dfe17a420480ab10be3b626c8cbf51dfe0a5c72e4bf59b2252ec72694a31d8e39742d48bf49b233934a518d911d8d38ee93185cc9b233b642d38bf59c9a0cbc7368e2f0ad20dac71a854b048a09543b687750ed21cb430485af1c1a09d40238e851b5e05fc1de9268865f38d4717854b000238ec73d832f0816105412b877110962fd476c921f1de12fd673d8001065e105c77f467d8b9a1846a49884e865f39f471d8e351c5e152c7268359069e0d6c13a82570eda1dd43b787130e5a1c5c740836b0ad236446d78e85077a018404786110b32165c1d2817b062a0c4c33886510cfa2fd4a328cb9065e519a740d4c51c9939f677f8e7b00020a5c72e84131c7638d4717854b07e2095c3ba87371bc2517c77881cf1d3539ee7568e3b1c6a38bc2a582571c6a38bc2a5800107e23934a5187750f9e3c741c34e49a6ee096271dce3b1c99391671a804b1d5a38d40218001082e378271dc2751c6a00f46d74e3181420f4270fce35007a00041f88e1e9c5f52c477b4e1f9c3e0e1a715c32128d5389600c92209c3f52c472694a3077e0eec7694e1da4ce509a703c61d25a537ee2ad92209bb30eec76340019c9a09dc0004dcb99860c4c6914dbf8a720a4a6d4c6930b3d3696087835906b651cc16a861f1e29366601f87d10f921cbc38b808f06263fc2000d4b700020e0e1c1854b0a9238aa1c1cebb0aae390a000c0011ded0c8e322869680033934a5b800107060c8c6cc83690096095c3ba876f0f9e1c5c6d2887b08ce18b4a518da90ad23b34a3982da9b530efc7f8867b1d09369600083830c5a0d6c6df862d294636a46d28ee49b333934a5b8dcb1b32095a6e5c76f0e2e3934a5194b71d4a15a4316835b1c8a16641de8da71b7f01ac13985331b3b0b8c2d782da86473934a5b94a329aa3934a5b80010646210ea47884486473934a5b80012946210c75285690b32165c6ce8da7007a0c8a6cec2751c990c8e72694b7000236741c182550eea1cb43b687130dfe528c75285690b8a018404683a30bd202ac6df812b064536fe76086c11d6e3a5410782171c0a07bc0e68b7902561194759947305b10c8ea5b8e4d000236741918d99807a36fa191d4b71c9a528c75285690b8a095c3b687750e261cb41918dbe90873934a5b800107063674a51804b04ae1dd43b987cf0f6a0e241c388431daa376472d8d991c0e0b5c3608e6b1d323b4419084d50695366623786c11da1210e72694b70002012c12b87750f9e0e242b48597108604ac234846f1c9a52dc1c18d9d05c60b6436094731e15210e72694b71b3a000477285690096095c3ba872d0eda1c4c2e2832304ea36ba2d7c35906b60f2e08d82d486471bfc0309269011a0e8c1d2817b045e17a40558285062a2fd2142c16127f2031691c8186815750bc3c8887880030e0c6ce94a306b638ac7218e2f077202ac00080c50fb61cbc71282751b3200fca26926906260c5466140c59b3a38ac72194a31c5e0ee41e58dfb00920a143e8874f0e5e0c8c71f846f1c7e37ec1ac835b0b5e09cc2998e27039a031409d45af9bf6528c717806b1b3249a40bf8e24864736741918d9d070638ac0558e430002528c4218e2e879736741c18e2b0156)))) (q (q (ReplayFast.packedGroup 6 0xc2418582bf266709bc2a052b781ee4e6a933c6ed0dca0e4c98a85610d8948761168f479bda4c726fccdc906c937c6382931b1bdb4c7c3024735819e1cd438c4dc9a6661efa048d419012136566f8921d0a9236546e4804927c20e243e487171e8e373e33892ee9b2b373c6f88df924ce376c6f4921d0a924adc6ca872f0fa20e2423086c11bd94ade108821902a21b040f84df99bb637a46f8921d0a9213f42808df924ce119c1c487d10f921cbc38b8d95256e3d1a6edc50109fe4b1a6e7d2671be248742a48dcf1bb60e226e7cdf1243a15249a592dd0ce23d1c6e78844a6974d2c6e653e188e611a46fc8de926ef187496c534b8a02095c3ba872d1b2a372416c846908b637a2963c11d08b14ade338849ca55b0ddc9564ddb8fa2373e3bb82571b993656280850302f606646ca9269011e376c02f83b71b9d499e0258dcca49b13fc28192398b6a0f9a90ec5010a060efc1dc8d951bb63f9e03683b09e8f15242808503289a376c1db8dcf0ad616641df83b100da36520c5c65102c21c0c18a83650f7a1d4c405886f031612041de86849e8b1acc0de83429e6f01dc9a54f3380ca099a197c0a107f60cba796c7372499149612285249e5310fc2608f289e571a9c25b4f29896e129c1fd8d609e47129c6b04f218aaa0914235860d1e413c7e2da83ea8a4b1ddc42b438d8b820fb2063c05500a2015c01b85630ac20e342ae80c70a4a11ac7ca80370a4a3c7c2358ffc9e3f00dc292846b213a00dc29280370a86095c3ba874d021e11ac01b8f1f026607248ba4f1f82fe450a292d03f2086150c806860d0a49173625186610935149612b8773108e18cc33d901c818f00dc00d80191e3e031c2928fa9208214a42a18527201a410c12b877110961db4122836f0c1a3c8c81c85a707fa1da42e6858b1a853c8e30682570eda1fd438983ed07d6129421384510896003423c83b51e5240d273fc0a10b4e3f9a292c5431e8a3cd47a38f230c1a4c643b988470c6e19ec79b40c78a52150c29380370036006490e80c71ea61834087836f048a39fc7999239089e114423c84a5076a0fb47958f2d0ad2169c38d8524a473165c3ff4e7f9f26183473f9318818f150c0639238a4a715a41de8061074537be6f781c910ce1d3492140c78a4e150c063860d021e499c43088670fea1d342279243027211e4929817f076a0ef483152678a86031c306863724af19ec83352539a86033457140c7821e031a91cc60d247239fc12b5239a472183443486370cf63ec291cc10f0e9e04e40bf8fb08ecf15ac9ee47218e421d9a90ed21d1ff9489e2b483bd0b3148767ca8543213a043c01b80c786de091406382569fcf0ff41e84f29877a2102063c7750e9a04e4063807d01022b8a063c7750e9a04ec3b680c70e22030c5754f1fa07e3c7c8ec4f219cfe215a78fc5431e3d3c7609c8637089e05ec78e4f1f9e3e426278dc17b1e353c7e306810f048a21c442b817b0eda1dcc3fa8847089e18dc78ec4791e3719c424f4f158b52095c95b8fe69e231d3c09c4f0b88060e1a77bc6e90dc219243624ee98cda4fea76ac02307d53b0605085a707fa48741e847b384ae0d2c3d987709d7b010c01e8f289c0b044c15c8e0504ad386675e851b04aa1db43c2879b1c313af615a946b0f3e1dcc1294eb785ae4fa2759d2d107153a4e12b82691ccf1dec3b74e598c3a395e25692de9c330ad4159852100220a2a702c79b0ed937fe01582929be70fd46f94dd18456494a6d2d44f02750d3e089834e9b1b155c5f0c04b04ad0d3e30a845081633a6c1cf820f042e02c46e881eb05b20d3a4c9c3f50b4e17421a7c0011b4e0b9c6e940b19c6a0e7c0588e0505b20e7c733810d008e3634000824706b20d3c1ad82951cb20c844c98be118aa310c14f82f304be509c3b68711155202946d24d8985ce0c6a058c2d901612fd600882b8816339b42ab804b00020d64107821706b63624058810d17ea0b9c5ef8c43188a369c12b834506ba07bc3ba874d09da04cc5538c4f02fe03b49f04bf5852a395a058c557009637fca5d8bf50162382470c85a107ea362e36982569b13155c025800106b20d3c1ad832104ae2f8462a8c430eda0a7c17987851b16362414d8aa91c3208d42d4828b014a4eaa6c5c32106b20d6c621800117c20bcc173829f04be31541b48247069e043438880a51b16369455448778f8621da745c29b0d91387e20794829bef1c0c34088770f860d926f3c70306c9371e2568e2f08b9370e1ff886a9b4f0d641ad8c43188a0d145c04cbd973a33141a28cbc8e93043402481390e920ada6d2c2352755364e39087d0873f0e7c71a471fa422099a1cfd473055a0e7c28d83830aae15542a88eb329b63b0475e82d71c0a011c6d294270eda1dd43fa874d0e3e11943608eb68e3f113c09c847902f61a4c24f439fa8e60d641ad8e1f073e369c025871f1bce371c08784691b8637dc30f82d51ba6007401282570eea1d3409c817b02fe025c6c94dc39b4e0e7c70f871f1b8e51cc7458de68e3f51cc706871f1e1e370c745c04b1da1370ea398f0f08d2043c025835906b63c7c30f82d51d1e007401282570eea1d3409c817b02fe025c6dd471f9d1619c438f8ee928e63b546d2871f07e2012c1ac835b04ae1dd43a68139027605ec0e08e2f1baa0b5430f8dc302fe3a4a774c3f10096) (ReplayFast.packedGroup 6 0xee47c14e1980023a3c7318e7906420b9c70c4de98462061a483c24d06e6160c94d4905920a241c2a04a77845608d41188a769b9f20743fc4dcd9b9a0ffc1fa91689b9b45641fc91529b832e14637812f162d36de1a28b92971f0d145c74dad8b8202f427784e707d936962f480ef0f821efc3a187f110a24d8c0834da38be615026cdc4dd07ae4efc28a8209041a12f437584389b1f03b49f1931a995303bc2f4842a96d302ec25a83ec934f1b8c37586c28e9f1aa415d834104260c12279c5e91be111ee44089b50a11105e11681d6876f08ac9c443a586220c3c5b443978c1e0ada197c3b9262103ce0879450814f011c6d2400f801e3ac41db874f077a029c7168e3929aa3a22053c3b70e9e0ef42c384171e06158c2c38e11262a0fc419783b70e9e01841de9377296e13cc7778e891c72363c6f2803d072e4f0c77a8edd0b4e129c12c876d0eea1c4c918872d074a0f4c934808d08f6029c0c093ab01e6494a3a7d4431b65003e4d3800f1b360edc1dc85491c5a012408783890fa21d3c3bb82571c5232a46e64d9b8b0e4e1a654c1c90275269e00793771bd2161c1978041076e0ee42a48e2d07121f443bb80411951003e1db83b90a924ddc00789a71c5a01241c487d10eee32a612b8e3c934f0ee42a484fd0a02161c70884171bb63c4c71e804b04ae3b9463c86711b6e066424e400f876e003c654800f00920edc1dc85491c5a0e243e887770e9e269c1db83b90a92012471683890fa21ddc12b8e46934f043c09d82570d82269a654c3b90a9213f428085871c22105c723804b04ae3b943ba86710e5a12740bd819924d237024d3ce41039a38a2007c3b7001e38e41dc8549296e012c1c487c90e2e373c2cc400f876e38b42308e11001e00fc0258d9b1c8206647f981e90c8a0542007c461077215241b594b709fe36b4719871319521da4007824504960e94711844105ae269a654c3b90a9252dc28084ff0886111c30a83a51952018416b8da31c4652fc7f94e3389fa13fc3b687c704ae0e1c72083f129a136b62a485a10b4e520c7198ee504ae19c463c8ff31b5938b6716854b076e13f42808e4b1dca19c424c4e4ba5ba3ac2716d2dd299a38b42398e4aa99b53349bb8e3ca99b4b742348e2ca83313f428094cca5bb4b7429592d90ac63bbc2358f08a5bb0e541db94d7072e36cc09591e51c720ef42a592dd283249a296ec54b296e05ec12b876f0e2e4b742cc54d7a9b2535c77a54d9a6ee3bd42388f089e1b1b9427e85010de64b8c78654d788ca3bba1dbc5030a0239441db8eca9c4b38941d852dd8ce24b72a6ac54b293e003473b54cf88d618da729d4cf1ca553460f484f0a99f376c70854cda5c6126a729c5010a06394c1db8ecea997119c76754c983323c8aa5bc5690ace3b2c9efc5010a060eba791c4fd0a02126a786c6970939365608d805302a5105e708832f1df613fc6ed8d951c7a37346c884170d8238cc7168e410a920fcc23083850f8e1fd41a78e231c2252ec1978dcd0dda08649ef4edf88c20fcc7914d959df6152c7088ddb065e13fc786804b1b2a095c6c887750f9e0e1c1c486c11dbe118477a54b3807a017ca0d4f0d9c220cbc78694b31bad3c3620b8eb09dbf3c341f98edea967384419784171bc9520e27f850301660fbaa32c05524414f0e27f850308164aa29c3c32f1bc9483611b920c9fe7066496e4f2984921514a594eb9839e034a197c32f1c713a5e9c38ff09cc300e491645978c1a18da197c597065e3c0a39cc05f1fe50cbe39c832f1df6398420284031dea51947584e618086152c308c6111d991ce619794831cc1165e197924d07e2010c77d854b0b2e1f4479487388b2f010c2cb8efa8e7313fc19785030b6a0fbc04c924d081252dc0218efb0a963ae479683f10086034c0e78e968da70e2c39c80d2865f0cbc7818efb0a8a3b742d383fd0da638e477d8f032786151412b54c5877e21929e1c0431c7136661df8d989cab194c41a432f9caa0cba794c3871c2b0efc1dc8ecb1c2a36ca72ac6c11ca93aa611c870906ca49dc97f4d7f8e720e1a197ce111bb63bbc1978ef51afe118c7844e558dca1bcc34b92ee9aff0cbc77a8edd094e395437286f309fe1a5c6bf4e55865e3bec784867b1d11386e9e184289c2b14042818fe69c0714042818e55076e3b5a6fec11b05a50cbe77d832f1bfa3bd470193770dda385470d8ea91ddd3b8e27e84ff099613446b54ea988c23ca270dc3fb26ee030437684fd0422086427f8eb5094e3ca46b584d103e22f1270ac0c10839382e98f86029c074ddc0608edf1dc63aa42008461083a13f4108821909fe35846b184c703e22f026fec0c1262a10842f09314865f4ddc06082110432385470581ed1c26129c7018e1b0a8a169c19787e70eee096c6fe4e0387f653140e78e02a98b13fc2f08bc4869f129c1a754bb8c3e046c16b82d2a96f103492654b18cfe21bc41b43a380ca15c41d154ab8c1a4c14921547780aa1584a3b54a387ea169c3fc87fb0fc61f341e9800310d51c6e38d87cc882f105c98a549d882652662b08392a92b0fdc1c55493803a1162788cf110fa1520e27f850328d702f42e083eea8cf187c1695465880e513e27f850307d20f9c00d85290fa54ab628084ff2559510601183eea7f7012ca4a53e988020e2a9f0c11b02a54c169828638a697)) (q (ReplayFast.packedGroup 6 0x55d2ae5c57b08660ebaae4c87727f12a2e11882271515571e0a782d8ab8b08e428755c38bba1502080c10126395706093845cab7f137c3614f699ed20eec89455bd910a2aac18a8a78ab7746748db83bb1f292f7e1888bdeab732aac4428311154d56de0a392d4ab6b051c17155838dd61bc4a83c2bb2b060d02a53c2c305b12b7e0329506959b013404b4a85950a529c55fc31506262afa542cadf150a0c3c56655b384121452a4bc3ab00f12ce600f802d01c92ca600c949695f72bf41888afa94432ce41888b2891db55fc18888ec93b7288418789da93b3287c18789d8ab63190415f82daaa131be437b811f2a1156be05c95a2ab5b1c0c1b055ab823a053aad4cc7118aa31cc4408c6e9a77187c1684cef98ca31da5a4c7010e0634ea59bcb3706222d22666ccef1999569e6908d5f062a2d42ad2ce4127f9568e2dd8292aacf156cab355a18af60ebaacfc02700460064136920700f1567681c904107ea40ba164ce410591566e18a8b18ab331c0c3838d5eab2f1564ab34d13834a068c6894c65972a0d14632558d8df21bac37b86e32b1956562c98f9d237346e41dd91a2ab2702bc0568222ab23006400d80fcab1f01c41d955158ca20e6ca8a8480ab1b4b5c139557da40a55f401a558b8476051c97081ef012a024c0d681af006a562612882d8ab0f47441dc91b0ab0b0aec808958384260c22abcc02b029d1d46abc8750aad31104ab45581898e069491f5367844e4d9aabfc8f5062627029e8c39b0a1e4f449b5545982365162abec141033955ee7a284f0aaf3069438e55778a6614e42fb557589f64dbc350883aa9ff089ca7f8360aae7082c28a54ff8f7a1f043a9875f29fd03160af8653018955c6097837b205d55be0d8956d85760d02ab5c24d04a20c1aa7fd4ff030d55a6a0184751006202241dc8131075559e2b9859e9b4717d46d1556585860d02ab1c4d1025e1424989d3130309558637c86f70ef2053aaafc62d27f1420e2c99082aabb014c0a7555b8dc61bc431f8696aab309441bb86290a81555e15f8308a1070c448415555857e4d92845d08b07764212343c61d0c951a0e34386d10d05554e0d9845caaa303f4111554f845a2a2aa99d5330a11553621f84beaa974b4c25f5549a6de1fac9cf5547825e2db2aa2d13f2a8744ac1dc9120aa83043c053534f89ce4d3a062c0c50d0154fe380850eaa7b00ac01280fcaa770aec925553982ee0c32a9bc16508fd54d65ca812f19491d863b0931caa674a8420b55319ff219ec7fe552f9e5e3fe41df8fe0aa5b01b421b552b888211fa677c315061e33baa94d5252131549e1e391baa1cb43941dc90de9c5b38b48ce55259c6641faa91c2bb2021548615d92dda022084c186472982be4b7238ac7290e29547e25e84b7036e4b4aa8ec5930472542aa8dc7050a1d54663828506aa2f137c25e5515840610aaa89c3bf077a41eaa88cf5320fe0efc84c550f8ad24e62a86c04b07153cb67968f92aa171c142fe850e812300f404855098246088aa83c571074d54160de81b508b9540e0bb830a8e3f1c7c3b654c7804a025a3dbc7b710b552f67c991d7077a46d2874c3bb21d143b623390eca8db012ca634f33a8da1dc2003c849109e1e143bb800704ad3cb68cd81f9877646d2080d20b020107de2b88f3283b744847b183bb225507660218f2d297903460218f2d01a106360ec81f703b506260c681f9031154060d192f4a9ff07fc0ea54fd88e64feaa7dcd2119aa0c3c5a854f99b0a34dc1888ce6a14310548f4509380d2123a06ac0d52126421c1f990a0a477194c91d93aea9e73d4ca79907ea9ef01d424583b4a9eb194c0af92aaa4271c046c9c2330a1d0cbe6c9832e84cf484c13354e78036539aa79c3bb211153c637186f10c8e167434b54ef80763d3aa76c39b090153ae08d82d0a107194c34240d581aa420c1fc907c81ab0fd41ff909081a3035400180d0a9d321bc42a45fd905621442fe54db8ca61e84a6d54e78046025aa72c11f05a1538e03683b2a9c3183c08682b8827704eca6fc01101a553760868396a9b721b434054d9835a04a2366c24d0d9952ae23594aa9c0b185470252b384664aca164c53d059149462a792509d03151c74054d79c52466223dc4c308f53ae604f8eb89bdf15346f74c798a9e31e2a2bc04728ad02ae2f580aa9dcb152477253af845e4eba9adc70726b54d8611a93609d1f15cc7474e239c52388a6c7c2371b1d4fee2ab93faa9ab011c12b5495808a5252197c549065d499e2779266a7d301149f449938a9e264a9cfc0f7273d4dbe0d5936ea70b08d49c252e9846e4ba2285c4f50a1553362ab94cc9c8305cc7204ee389aa3b8a75ec04b1d7950463549410a7df13949f74cb5847a32d265bc4e3196d21f61b4887c90f70da443d4857848a215a901c4ff240553360258386a98b1524a6254bf8aae11bc9fd54b7895a0fb2a41c77902a94f0e1ed80f9086d4efe027819902a54e262b985750df54d8e12293118e221db4129523d8aba48f296ec65305f9454e98e93d108553fce29a852d0b3d3e4603a83b09f07084c10581ec9e2716e41f74e8f8b6215642a04e4b8af60eca723c07104453906136830a9c7b38f47208e29077a4662720ce231ef138f671e8e231ee938f671491829c670ee48444e2da36e0ee48ec4e29877e0eec8d94e239f22) (q (ReplayFast.packedGroup 6 0x5ab6b5b96ad09ad5b4602a80e4ad9f00940a756cd89b62084b65c77726315b2603696c7809e066404b43cf89f613dc1e744d789ee13d426b56c589ee13e4306844aad870134b554dcf89ee13e430684632d86373c22556c389ee13d423184d6ad8302cc01a56bf815e491c56656bd804a4b4a968c4f709f2119c30692d110d55aee0cc95fea5a34b4422556b98e260e82b5bc4fb09ee169c1e6548589f613e4a4243cf81420f3ab5ad2d12d615ace0e584d8ad6313dc27c810f08995abe1e796ada462206ab55c0b301c95aa630a8452ad4f1e14052828b034e1c42b52c615056d5a8e2779640ad43169c1e9569f80720232b4ec7db2d371ddca5c4d998ad6017c3e38d9924224f7264ad51b192a1202b4cc54d0b9504f607b813cad2f18f43218da2ad2b0d6c33186fa871b02f41c6569380ee5a4a8f5c6610d2d43a68f58272a1c30efc874508ba1ba43841de8f609eaf3d5ca89908aad27160c1d94f579eae3d3c1dc8f50ad23188c167543d8aaa50f2310c6250c421beab47c22704522a0230dc61b0c321beaae4c2350e0657241b2568da5061ac42e08342ad170d0409486b30d5a115a978c0f725e14dee384937aad1315642cf56878e0e4dea32ec65f0cba1502b42c7070f8a4a44a10568386ca080c3de875327b54ebe11a830f23da4ebab40c6c52b87175cae1567f8bd2180aa09c235282559f610d843aa827504c083567b82c2194438183650f7a1d4c405886f1bd2500c2358680a7b708bc9ed5325a64a5782b3cc705280959de38586c2aceb1bfca028829105621bc428867f2ce71b6c3025671862a49d2982c48d00ea0ed240cc5531032183c982566f80aa4c5ab36c5b507dd59ae1d795a12cd315fc37d5667a712167ab32c421083a44c62b092209ed33da489851e188c211b48f05663846a3f22b30c5272441597e2f58b34acbb08d41b1565b828e07caa74c5930bd653a4a114da5846a1c1c6d283628f2317ac1558791166959662f586030f220aaa59ac6ff166904f62f8939d027a0aaaa8ac5e90dfe164c302885510b6202ca8a5657a8260412b2ac37106e638f2b18d631207d1d2e02382570e9604cab29c23510ed594613d819caa2b1fc4a8a564f8a4e5936b218434ac97187422b56498aee167ab23c5930d09591630f82d4a9d353a43025643876a01c421c56418bc21b2a749c30f1d2558fe02b91e8ac7b16f41f351938f7a1ee43d187ad23260bf259ec6ff167958ee13a819cac73191436556378e064dee11c937aac6b4adc9ce813d8fe21e5a007c00f1df503ce2ab846901e504de09e8005026d4c46122805f26214876382921cac6715cc6d45631a05e0ee481a562b86e658aa6f7c0411bdd49062619240ac1f0a34b07457d8b7615f2b02c5572c0957fe0f495fe951708bc5454b498dfe2d22a8bc6a72a2d1ca61898728a6d717c49b555558cce55529a7c6a7269d58be3369502a7df1abc9f74e1b89f6386a849c06d212557b6af6951aac5b1b04171562b8af61502b14d1412c4f3f342019120a62708cc989562588023f32683cd2d1a0e0d145e4562394c2299c2208a54ac4316e41f3561f88d2408ab0ec06d1c95586e2b985f6aac3013cab0561989ae585e40e87caac2b0fcc7f75613899a134c6bd4fe388d63f8ab08cc09182a0d145bc560f83720d0ab06c04900964032135c06504d5582e2a9804908e64c2431d5519a39646bc1de8f8c9c171c1470595189a0b0d1468245ff8bfe5782990c7052642180ab04c34321020b5c97253b7a76e5782a7fc2bb210117f638285fd263915f62be85f6a65304bca7f45ffa65217fa7e4d3b7267d3c9e79383bf1f9152be32284a2831708c40c553b7a652577a987c0a9295d3e6e23684611f35408e6c6855700964eda80fc553261d406e80d902308ce407a7cfc10f08d23e7ab03c2e32bb60b6ab02c54f0a92428a8d3c54b0aa2155c8d35603a1360fd48475147ac0611cc2349146ac0744a42359122ac03183c31c55ff80a656aaafec4a3093205b424755e7868a579a7a3c7051e8d57ee89095f99ec60efc89f55f79ede45c41df915496630c4459855f5885a4a62943c04908e64a1aae0c60d0c6545fe31495c0a2bb011c79c4f73808e526a724cf7322fe41e48ae803f1c925312af9c06100be4312af8c6490ac957be18a8b5aabdb1c146f64dc98e0e37249a055eb898e3582af4cd5f06223352af3c1a31ba157960ce816d0931331e1898cc696070c4c0624afb95f62c0a43bc70310ee0d92af1d3f508b12bee18a8afa967b546c2c98dec966b164c3024913847208c448443a5874a2cf418a8b3491db23b448955e18e0e0d92a36c55728d955fe1888315165d23b647683152afd0bee32982faabbf1c1c30155ddaa324c7e98f8600a6f74dec93a55db8236053aaecc705264d575e11c95c78e12143c93b93388bff1c1c2ff55af8dc61bc419155578ad64e62aa6c3d7086d4d2e994933ea667007c01882512b8d33b6ab5934a974755ac0bb95032aae4cca581cba3061e2c0a59ec3a519d9276e59e830f1981244e4ed8912a7ef0fdc899532f833e553237bc6f90dee16ec14995af016a088a8c9c1ff06652c9e11b932e90ff2c9c9fb887f080a10048c9532f819a134c997487790ee1a0aaead2791dd1574e0328268aba303342668fda985f03bc0768c2eab9f013407255cd8992) (ReplayFast.packedGroup 6 0x4129f1c23727c64c72bb8c9670bd65dc446048f586e60ddc77484931382057c47a577789be3caabbac49b0b9a123abb9c37106ea108c43f8a08aee308dc990576f86ea0ddc4f0936914515db64e98ee914b9234645c8ee911a15dae3808506aed35da4538870514e95da637f870114d95d9e8e991972ecb0fd48de576192463ba44a14f2b86ea0ddc795575f8bd25762471c93f11c624ba3f5d34d0fd62162270c2bb05b512fe34c84be8973138425c529d81de0fdc201934d253a59faa6dc4c314195036066920ca293084c10581ee9ecf45241df8f66a60f038c2114e8ba07a11a48e448e391c600a41b88021115a025c0448e8b1f2e3df42348f409f2f11942308f389e7f08fc28a4e8b86e20ddc79f8f9708de3dea4dac69317e512e60d984b885330ef48c340c5927e031414c49a385aa0b6a062c0c51419240e1b983750bc617a421e8a42818b031410a88cd120626d40d98a4f036227b4350819f134526d61b88375084621fc51949a38b8a1c2411b837306ea17845198a55098a26d4521843d0bc64c82481c0c50366293c0d889ed26a22944466897b14aa1c8cbaf40c5818a0a669a88a50818b268ca068903018a3a2c4f695232022272c506930705321c24a6d429998a60a6436554db8c5a191452b94db2ec13a2e50684b9149e031474584c52ebd3a2e38484b9149e06ac1a989a3281a240c1199769018a13dcbb3931d104a1c74bb286e31d155da61b9837702be0584bb1576783560d4c11984f706e60ddc37486eb263a2094bb2871d02b205842478a4caecb0dcc1ba80e7087a290c07788ccaec30ab415d87291395503611d814703dd4c1e06289a30972293c1b98375062a0c3c52b89cb2ade0aec37596ff043610f40718a43281a28ca062c9a303e607c40a38225047a283446680c513da2944481952313960c3c6ca8a54850b154c98340c583e208f45288a0d0e1223344d181f3028e240c112812b0972293c1b983772ec218b43228a57062a0314142976393963ba45265761ad4628cc52a872312f55d7e0718a32aebb189422b575ba6f258fc0f6575984764fcababc6bf0d721beabaac30b2ea715fc336947ea0fb42648e5903f01e646627efd04308d2473a5e9c4c509a6133c5e94ee788060fdc7734fb79fbe3edc022907c9fbf010c0258fdeaaa315fc330947e87a3109c1e845b388020fdc77045b18b6216cc37d45dfab2655422ecc5df0bb21502a9ad53516495d468b7915508023f5aba7c6470ac95d361fa9132ae97138c0ab560598a22c941878c76a34f187422e5087816a02dc2e15085a34e5814843854521095d2631e86430a815c46b888ff8a6134c2431c574781ae55e25fac32117ea0a2a063d1e9018e0e3aba2c69b0da15d0e2699320ab532044ad4553f846e54faa9cc66d2a713a5e1df8e9729895d06256917eae7f01841b787130e221124a29476380c215a41b780390a8a092404f85a90ed61d8c3ea8017088a514ab9ec583249609ca259c5bd09660fb2b9dc62108b95ce6259963cae6f12d40ef84f0ae6b0fc499857338c3a5cc6256845cae5f198c9aa572d89a23aa299ed33d0205591e3289646ae5708a4066938aa46717ac91992beae530d149a05727861e4edaaead5d52495523ea478868ae4b11b49f457238a721172332c5010cc9205e31182d48fdf0f1c35081ab26de12ac40b81fb0fde10a2a31c60d021e518a084c46102112dae6668b6a8213155c9f44103820607ec08456738dfe1ef43df886f10a259cc342482786aa057c3984803a63a11dc4018826936b13141e384aba63a26d425547af868a4d040d187aeaacb1ab4ab2531fa63e4c6ab90d29d273d5c7e2f58ded8e0a37b4b3c571d895e115a80dd14720355c4eb898ffcae372824502803491ff23fc47d8034ae33221418a8b1aae2f06248f6c23123d937366e69172ad4b044cb5257158a960952966d2cd211d5c4e8ce840323b55c468cc840323ad5c3e2da83ecae1b166c2ce8540ae170fdc76c53f79f9a4fdc8905709849e0a72b83c41d2cda1092b82d17f28660b6ab81c40321355c0629885290b3d5bfe3318308adfb0af418256fba76207aab7cc0410392034a71dc5511c764c623bcc779009e520c0a981df248d2a0e118823515055b4634995fca4cb1554932530788ce52549838e4c8b5f15542d78e4ca777043c23584518c1a11429cbc40b2da1145e04f8267a72e146428b826705114e5e12b871f0eda14743c28288a4ef152ca5c9397244d1c7e38f82569b2b59e493b95e090274fac0d892c91b2a07ba368c4cb27751b3e07693aa88ff1b44367844108fe12a4404c81310111d463a88186adef038c21256f58aee0ebab79c4df02ad5bc627183de836f06ec0db56c1809a5b02b0bd61709b15bbe0de86b306815bb62b1838eadd7158c910801f0a815b9e2fa83a908755b4e1ba856324420e3c00f96e68bab0dd42af96d2836f06dc01a43dd87ba138c2ea841aa4770c4c91d4b97972e0d82b74c0cd1ba15b9e1ec8540adcb10d421b86f10436123ab71c215097d5b8635384bea6d306f49b455178e1a137cad995168d571aac3578540adbf15542318e4cadbb1a9c36356db80ae4882b6cc6f1085a123aabcc01b2af15b5e24184ad296e14e422b56d5903e1362b69c5b50a811ff63fe8866905f010c41743d589f613dc05485ad07a9))))) (q (q (q (ReplayFast.packedGroup 6 0x1b4234fc75f0fbe4bec368812b08d63f52285c44711c2293c53386ff26a2251c2558a3709aa068c34d88d5068a5ba2255c37106ea13a4460444791c20dcc1ba83772ed2111c52a8a6d14ce490453084ab130a17c4b728a4a89570dcc1bb924114c23ba44eb86530d4213d42618353106a2094285823711b9111e39183f12ed20d4c4708367088e229453189c109ea25fc46a85eb046e59e4b8f88252bb216242c788350d3a1a7c92e4447aed20d4c47084f70d42111cbb68a512e7e20e43ef84ab09ee5da44708a510ec62944bb488e106e23fcc51585932962119c8cc476389ee5cfcbb688390fbe20d442986d107e2574c524837106ea106c2e2967e8c9f1104a9b44ab86e20dcc1ba83770bc25b9420d8a5d09822202223d769088e12aa301c6510ca65d8a255c6a109ee0d4c47088cd2482130c4688653095220d4412976a895317ac458444783561a8427b835311c208dcb3c8825088e194423d84a8888f59e441284f711c20dcc1bb8447149a3ba44e58653095320d42f5897a888f59e44128811046e13dc1f884c3095612a422387631146180c32988350bd625f2301d6791056214441283670fde20d43018df10c9e169c2c7925c8ec759e44188825046e0dcc1bb87630fde20d4326848f02b21cc407697828fdf17acbc14763acf2209432988350bd217ac1b9837506ee5b944ba4723aed20d4c470837306ee1c8c5198a3b147e277c51b88c7248213d426186a12636263451a472391c20dcc1ba83770fde254c3918a5514da299c92096e514c11c8e3f789532ed20d4c470876309ee1a84391976d2e7e1b744288b3514551c8e35084f72ed20d4c470837306ea1314283882d0e465dcc41c47238ca2194cbc1872311a11d8e1a988e106e20dcc1ba8377149e298c4bf89c111aa133c27a850701da5c7c2f582371b1e20944159321254a20d490483fd08060aa434e810723021d8c8c747efaed20dc447a85e90fde293c531897f11aa133c11b93d31b1e4c840609284948f4bf434d48f594da299c47a8984948317a42f8898493930c4493a49c186e60ddc32886532f01263677488251caa271a3f7c98d098a1fba4c6c35311c25db4ae68a5092a75da41a988e1148629245258a4709ea490426186a11392141c329882d107217ac4ba48e1931a23844e0895314e229a45208a57099e08dc284882b10a21a6c384942f14e927064708a7512a629c44e08a691482295c267898d1be2172438282370a1220ac904837106e60dd46c780ed08060ff408393d32302494c917922694d3254c5388a5706e20dd453a9769112e29a42619799105621444c688e11b1e5e5ca17579b86ce1d02bccc95314e229d4b3c88e0af2f1714060841eaf27410c233902eaf230ddc81d495394ae00bc1b8802106ea0ddcbc8979314824d444a988e101ca033494a8ff51fc21b04bcac4671ff95e4e274979186e20dd44608a57005e0084520977726a229a44a980e511c21324a14c0cd1fed3e761ba837728513e1e7be8f8707723e72bc7c9c3011222e2bc6c3bd09015e2e1a9835712c55e262f588e6a9d31bfca745787844e08bc45657859386164c4eb52c1846e4b02bb8c2bb05b14f462f893d0a9635db4bb8973f0b2652c2bb6c37306ee1944329976c94b313e427b8a58948b03b44c049c986e60ddc4e48ee9148923461b9837711a15e0e1b9837712be3ba44be576186e60ddc32886532ec15e0652c8ee913a11e7630a879caee7178c21a577186ae2602ba2c7070c095cfe2f58980ae3703b44b755d3929613bc51d548da91a5972aa4c0cd1b1d536e2f58a4aa9a708ac0d281d49d67086437d434f8096155c1f98eb3069d531633183068f3b044c19082b90f3a4b129c6c1b1067947c6087874a9b335ddc24984e923e1114e27c84f708a52876122804301424e3250cc2450aa2169ca694a1586e20dd44604a11805e008407245178086145a33ec5510cf92836139827c94133664a6249df8bd625ba4e0c5eb1319240e10a8902932f15c4ae949678d2e24ae37486c491eb1314aa4489789c63caa34dc37106ea225c34d88c18bc2106a34dc8c114321a6c017802126a20392460c8971e56285434d80c1143a259c4608033005200bc0108d8f098a131cb8d80e31255225e34d80c1143a23044b384c1112e363c50c469b91821a6c50c88f5132e13a42769744932f23d434d8a191182265c50480cd26a224aa4cbc5e12ee523d634d8a19112e5dcc2f088f50d362864bbb8a151412132450648f58d3628647fb8897aeee285427b8a1d12ce23040768357098213b44958a0d0452069408293ab0e7623d4952881114224afc440816504fe277c4e094ff132d1a6e50e88c112ce536c2608d8f11820ddc34d8a152406138cba2469b9182287411b89670bd61304990973f263637c42a28ec1104a4a9443c856b257e16a4408889706ce5dc41f884ef24ba24ac34d8858aee312944b38a1d1182130498d8825254a4afc13f8505141213c43918c5313bd5d1650480cd1255536e50e8f2b2ee628542e294db2ee15cfe4608237143a1c144b385eb01da225c0198029005e0d9c01084c126424c6c6f89153104a20ac2a28569254a1fa44089209257e4d34083809f0b5a0ff401c925d2e36174427784e3109224ac50a8a0d2e7e5d12bbfc37506ee5b82bbec0ed2ef708dc08257798182) (ReplayFast.packedGroup 6 0x420475b907d2f0a0c44754954514550bf60c481d511c227dc4f089fb117a0bf44b14381894606260628033005200bc01083810926062425588fe83130dcc1bb83811dd20314470850b09d213b45198189138e231cbc3893709ee0d540af83132e3604bc3a8450b818a142c2558a228a170e0424980290042025c3aa837306ee3ba4bbb88e1006614b47f9869f0a161e840a787ef025e21b453388dd099602247a0486d86e20dcc2c9959508c240ca285c1d511c227ec28588bc8eab12ac3aa450b8112142a3f7c0330042053c47147a18d521c3427693eb047a06c43638eb703dd1d561c0849326a2031449b8a33006600a4017802111fe053c0979790870312ac0628381147e288c47083770b263fcc8e54381818a28cc8f7818885fb164cb8f4189818a07541ba837713ca4da451b41318ca60c4434040d58c5a1a04188869a818b03140ea837506ee03544fd936914ce04c4b11837106e60dd41bb96e514960f1c0c4918c826303541bb837503aa27ec9b48a6706e604c453096e52a4e292a0c4c37b145904c647080c501aa07544fd837706ea4da453384c902620624536865106ee0dd49b48a6713621aa4ab789d70c9e201c412889683134d44098c0c501aa0ddc1ba81d513f64da45338373026229b40c48a4b078e0bf4b118a61235a0e6c51642fd929e00cc1b880210926053c48795711459062606a837706ea07544fd9369129e0fc4017802106ee039446e80cd0312588c7fa418986e60dd41bb96e4826303541bb837503aa27ec9b48a67129e069406284c907e2238401783710042141438084f101ca237446080cd1fca11a48d240d5826203541b88375252a0a5c36080c506e20dd40c492cd05fa470c1fb919c85fb010c06281d511c20dd41bb863104ae1db43c282fd08ce0fdc8dd42fd86e20dd48c692c521bd06261b883770da104c60ea80d5018213041f8802f0042039414a84ed18a627dc45e8d8f12c5035606280d502620a5c14d818909920bf446041898d521a6c6298f2b018a23844a384d507021b1c370870d031226a21c0c0c518a63cac4a384d50a5a1a6c470853d06e20dd432594ff13a20c4488f8fce85fb035409882972596082434d8c530b8a031447084c908820bf4386851485fb0dcc1bb82fd2e7e29744a58ee90456274c18893b685fb3aa470583110fdd06265318ea9062256144e8413181aa0fc41b8837510fe00bc010829518a6039206acf2b018a07544f984c9070204c406a86ca82630dc41ba8377238a467c1fa91de81ab18b41b88375018a075479589f30992238437f837306ee11044f788a30ca622942e493a7091e03540ac816d11e20c4c340887510da1d543d082fd1c0a04c401e8188914b0dd445291c68703031426481d50a7a00cc1b9837705362304220838113de3ba416a48c186e20dd41bb91c5233e0fdc7ff4381818a13240ea837106ea11044f788a5220e46448488fb707023812452c37306ea0ddc1e396e513d1228e1b9837713de3ba44de48a18dd21b1a062c8e114aa1bfc0ea89ed114625ec0e080c509da2944260850711425e6c46648a386ee0dd40ea89ed26d2293c1f88371127e13344518a5109e208b44528a1110fd229652a85c5052e4c8448192ca91471c340ea89ed0d52228c36482972b664b2a451c70d03aa27b4354837706ea4da4527837106e6228c362829705364b2c10a843714860f1c7db91c3237616bc84748a387e20dc41ba86c114224a5244bd2ff0d3520ee52094db12e91d8e1a2836283ab07541bb9203112e1d8c49b893f129e20ec470837106f63fcc2c9919890771d8c1bb81d5240624ba38ac715011d1d8e0ea88972eee1d8c41d8a47147520ee0ea97772ed2075479584c12efe067cbbb869b04560d1441d812b0ec2523446c483b868a08ac3b1802f03aa225c01083772406039479584c12efe067cbbb883b11462364a99962d22d5228e1b88377019a3e9241dc9ad164e22d23b1c1d52efe067c44b977711c2294451988cd0e022c9c1a2869a8e47194441d88808d3f23844668a5513961bfc2c9923a8a170dc41b983770b2656547bf84611f31111e1b883750bc24c1a1b0c2312bc1075628584470e1a00bc010837306ea4d4425583610a2a1a6c106823f01ca10dc34f81d5127e24f4264940a83ab13340ea94291199075634d8345099a238429e852d0a7614d40ea8603120a3e7448046038e06180a34fc8e10e0600cc014802f004228cc49b88ff09960d14301c31526510d8622384ab0c0628fc301844726a2253c30184c10a161a7c47041d58d360d1411588e10e0606ac1b983771dd2124c47683610f821d7c3ef81d526de04bc480469f8d360d1438181ab0d365ba446e46038982111c25593510a1623841b983750dfe1a7c30187230bc617a421a8a428c0723841b983770c051c8e51986a109ee0d4c0178371004220e441a87df10a64d5c4bd80e5250a50ba34fc8e10dfe130422384ab26a2142c35084f706a60dcc1ba83770d3e24dcbb08723107255d43ef893d11025b944a1472386e60dd42f185e9086a24f234fc69f0d351b467f097951fe91a7e47086ff0982111c25593510a1606ac350802f06e200841ba822b068a039436892950d821a7c3e0933e8d3f0d14350837106ee1a7a368c22b098200cc014802f0042231cb2e948d0f8204bc3ef88ff1b32)) (q (ReplayFast.packedGroup 6 0xcc0ea869b0472546c41592091052202c062839d092a256c4d288b50f8a059432d978c806700cc062839d092e5cfc528849514ba1a6c383898111b2508442a88530892202c9528a6310f20974b9789d30957196c327403383aa0dc41b985871c7a03141ce849711b2291434d82351302125452e84f92e7e1c1c1a8853d006601ec0cc8275020e5cbc39d920913a64a940b2865b257e26b43a3883504fe0b640cf869906860b52224c85d0f8603141ce849714da1a6c1ba837726d227dcb94934f12950e760148021012e1a6c017890f0e0e11242c388e711525c7ca1084ab1216216c1ce8900895700bc473890f2f121a6c38381d5018a14f4019837106e60dd43028853254a22a4b428879257e097413f94d7086a10dc34986eb042a086c1a180d5134623a2224d65503a90e7607780c509220754017853d0a5a14ec29a87f12656125c482437d8bd65c84aef432384aa0bf6043831a83ab00bc47b869b018a125c5158a25092a289c46182370e12143c1bb82fd14525dbc90181d485fb230c11b889b06ce11ec4f0896b0e8228b20ead2fd125d06a6774849a831317ac25540818e160c8a017c17b03aa0dcc1bb978b03123ba4040802f13c2230c4b58a2706fa08bc07684f902c21c7439d8106805f02041b9837703120b9401781d50a760a4c014802102f6025c062836706e20dd40d4869304ee0bf47ad8f7b1eea3ddc7b08f4f1f02091c032857104d218342d685550e410bf61b982fd1f123d647af8449132d0bf6062867106e60ddc2a982fd073a18dc28f860d1eba3e147aa806504d211267338d8c873b154c1b9837708ce0dfc7ae8f851eaa01942b88e930d350bf6430886924221ddc5f08f49132e3d420d4c37306e200a4010817b012e38f208ac7c526e621e2043c7a90edd020604088b1011225aa040c115031200a4010817b012e06a4044802f03aa14ec14988dd0bd60b9446884f9111a22f4040808702fa0604bc5836706e20dcc1bb839d05060a0413b8f570d361c1c45a82530eda5a9c38882fd0c0a577c1de83bf0b163ca4224918485fb03141b9837510b6081c07382fd2b5e10f225cc6eb0d8d0e7613b837106e6438484541a9822a09740be818106e60ddc0c48ee903aa5e2c4f088c3144e13e40d48a2c86fb06ac0d18a29125e12e424d41a981da17ac1558797105a081cb3c81ab034628ac51484b9125d04560be818102fe03140c4837306ee3ba4172802f03aa14ec149978b005200840bd8097298a0ab41be808900fa020c4f0896b1136289c07684f904fa161c34981a9145a17acb8f8a2b144a0e742768281022a1a7c34d44ed86e20dcc1bb90e721ba119c87541a981da226c062867106ce161c3498a2d0bd65c7c515839d132e1e043bf87ab06325d1442d8207034e06a400b439d944a00cc1b8802106ee0aac7ec8797029e081c25c81ab14510df60ea80c503125314156817d030205fc172802f0a760a4cbc58029004205ec04b836706e20ddc45e88d1111a230c4588087010209f434d85870d262374276837d0506142c1dd839d2182412486182530c1a1554a00450b818a19c41b8837306ee431c82590bd088e4322276c4f906ce13b4140829f0a16045434fd3dd0cae120440787c30e620c9499f411589f20314338836706e20dcc3c0877f2422005c423876d034e094c3b2811520f6423422484450aa618da285c5eb132e1e04ba2801710b6069c10344ed86e213b44cb83bb2422414c93290e289db0314338837106e60ddc87390dd20aa43ac223c60d08ce50f21bec37106e60df20c4c1890d350df685583bb215906260ea978b061e26f4bc788b912be06243e28231018a1cec904882b2812274c24889cf09f2058438e81ab0346274425c892283ab1a6c18781d51172257c1be89d30e125e3ca028381a4161f121bec69b061e07540628491139e5e3c1bb837526d22744014853504e605ec1b8802106e6270c04b89cb08823d747c28f7b00ca15c41bf837d1d263d520eac1d5070222d20eac447018a198c0ea869b2b0a256c28580c506a208c41bb837526d20dcc7748a590be226940b0869f135205ec3a881a5123e1d5495b8797105a50144d6823d09da204a3aac27f18a51d462f8823106a21d1c3ca82a904fe4b2a34fc19f04261d1c06a879509570974155444783aa1a6c1c0895b133a0dcc1bb8ee9134a05841ba936914b20314223821b01aa0974255450b8e0e26c2255c37706ea4da44d4823106a212ac3cb882d040e069448f89b12cf24d444d644ab855617ac4d8444786ea0dcc21b4381818a198cac241d58d360c3c06281890cc60754ac288b483ab039c1b9837501da03bc4ad81d512e90bf645880f711910756ac1843c8313257c07688b881ab198c18540c5818a05ec1c040c5831203140ea88e106ce035417e89e5113a28ec463953f12de1d0451f42fd89de111a06ac2fd115a06244a588e12a7e20a443781d5124e1aa438080c5126e5d841b983770bc21264afe8ee90dc21b1406a892285fb0e040c480c503aa23841b9837506ee0bf44f28a2326d213c42558ee902da271c24786530dc203140ea89e50d52062451d8a3311c21b1c31692eb0b2628fa255c18909310bf60c48499142a13041b883750bc2107c1b98377070205b424786e90dc23ba47f9818911c214b41b8837306ee0a5417e869b0d8a) (q (ReplayFast.packedGroup 6 0x1c66126904704a242bc121824f07e2178414e90bb018216a42a881d1111e1744086804710961c6220bc4170bc21fc49798929143628143828b27117d202611c880904cd1fc620b85e10b8a099c3f782390fe22026404894c8fe3099c269935b14791fbe49484d31409105e128824d049e0a74060841709821fba20bc4170fe224a497488aa8fe313d4128824d04ce0d5c116869f0e39105e3ac87b9082e1fc2404c5eb1f911fc699c8928861b0c3426093a68fd7099c076835704a209347de8fc305e64eaa3a8c5eb2e850cd63f58335142e252413388d714d64afc9539728866b1fac133824f066a22fc4948a1b01da08a438292bf0f2e4a943a18853020a1d44a17433584ce093c11c83351156253407685eb257e1e5c952874310a604143a895de866b099c128824d049e0d140d190a921a64ce43dc92a50f5a0cd436c86a1055203b4469828921aa231417385e109c622dc3f7d3a7060d1fae128824f2102099c49289f513ba08b445d80ed13f217ac95f87970f4220b43a193392636073c08247d985b24bb40a747a98bd61e863df88510f821d0c133824f2bbe1d449c2479f85da43da17cc7b9254a1f041ab80ed046a21e417c82068adf0ccc2b783348f1b1c3c28a477f84a20934a62476b9226285c11988f28ecb18547158e048eab171414e47518b8a030414e456f850615ba390cb3905391a7e0ac830486530ca441a469b8b0e09f2327c35504a2093412790fb21b242dc19582f5865a0bcc17a92aa8bdb20ac03d93348b5b133c4654591899e282a2c5c4d1141514f64a4834513e914ee45f88bb068a22aa29ac239264114be11a95e08a5b26cc4394449803e14bc910442b901222021e4c3c70fd5099e133825105b6255a144c4d325e5099e2248983115e2454128824f210225840d18965045610ac383965d0f821efc3af885104ce25b459c80cd284a0a747d98fc303a213542e283c928ae1802133c96508561c1cb2e87c10e861d7c128824f210225840d1822b112a09341f885e12e120304af381d109820f249d388e526aa2574a16810301d203ac004826700760944126824f01d203ac14490a921a6414408693108513094412185a9051214b43c68849002e3b34157855120b511264c18449097f1784071970888932594457842b0e0e59743e0874304a24fac4b0889504860934127896d08925c24060942d020603a4075800904ce17242e3852d0eda095c823905120b60a243c68787002e1dec25f452d84a2090c126824f0f0a484438882892152434c25fc2af04c5099e126824f217641e413390da889325b421586c1053607cc98a9750885718b44b28251049e42044b0834512ae2454322898908562394222c14705b110ae4b28315115e594c2c98968879304bc4bb439b84a2093c840438187361fa4403842b0db653b20d3c3812811061e329815f0ea61e8c43781870e521a0409593fe830309a428f82b4811b183c1dd85710aa600fc1b4805f048e0b9c4cb87810efe1dec3ec872d0f9e1e7c3b583a324d202341c38397056a17b41e480ef030205f40d38e1a873b120c79b43778d161a4437d437583d20dce059935e86e311bc234914486cf15ac2a585988647197c2c241d5807e4942062cfd722de072c8134085845a08ac1148adc806708ac11488be805f1c1c6fc402980523dac1de915a80530eec1dc8f708043112434d8707064600bc062836706e20dcc010973f1456260446c93e7148a08d4af094130f821ee43df807b010a02243a192a510a2242c08288790c0a1254019809f2a26297452884452621008634d8449005e0314014837100420ddc2488497012e0dd40ea8693073a23dc5138a25046205848a3852c873b00bc062867106e20dcc0198f690c1a12fc88e9063007e0e74a1e44bf805e0dc425f41d58052008404b802f018a19c41b8837304fa097429a81d51eae449c93b911c8a6b1a6c224802f11ee25ac46182310bd64f9443c432386461a6a296d3251bd1142e2a98388897f0eec89044a98e0e4eba224c44902f600a40108097145a2374044837488931a6c062890f092e0c8c536439d805e0dc41b98f6908ce00ca1bac02f1ec50c8e017937a85fb133c75441d5805e0dcc1dd83bf225d00ce017837106e60ddc896912307763d92017c0c50ce20dc41b9802f03aa1a6c1ce8497006629b44c288dd281220ac90487c500f6021419189d72e5e09dc7ab82fd04a50c8e1b9803303aa1a6c062839d092e29b43848239092a29844c293d114960dd419185e3087a085436d88dd281220a44058a550c9e5dfc5334323818a0e7424b803314da1a6c46e9409104a4a94414880b130a03b4384823906ee125453084f914aa0d441ba887904ba5cbc4eb81650cb6193c38e883514ce067c25f40338d361c1c01982392a3620ac428844910760c8c302444980661a6c11c951b105621449048707073a031429d837306ea0c8c30286010bc617ac25485c5087a039c08280c10892257c3319301053a480419c950712b5112634d80330472546c41588510e0e0c8c30284a924120dcc1ba85e3087a039c083807b020a086c062839d092a17ac4be88252b8e13d41a8816512b61c74adb81c7122d0c8e22481d50b22161c01780c50ce20dc41b9827523f23d5c17283228893161c062839d2e5e112413e819909db19141714449931e) (ReplayFast.packedGroup 6 0x5c7c486403384ce285c45f971f143500c61338a6f11be5c7c539402d84a200b401988ab1252246c018933305b62484249862d0c8a25044a883112b9100ce13381ab11b6094412790811176068c29d88bf00665ca43e0875f0486562409581d101820a742e2935a848722cc0d5c267053e06ac11480ed04a2093c8408357049a090ca9c82a313f2297c0d184f905621c743dc82ae85630944126869e855f597438194c514e5090e133829f035608a40768251049e42041ab824d04860abc27b81a5054627e44ea8a730d421c0c18886532cba1f048c9820705e642c2157c243053e06ac114802d04c21c344ea8a7314ca1c0c18886530d4e137cb2e86c70f7a18b4437868084870a7c0d5802d0e1a090c2e282af0562299435384df0d8e19144d742b1a6b6099a157c2430b8a099c14f81ab26b60a6c0d589d5055e57442f08a3c855f069427b81ab045200b42748b39147a03343f54243853e00b412782a1055e299412186cb09d21c82157c29f03560a8e114826184c24cfa121c6450546068c27b8243135d0a8e01682a104a2093c84089f913e213dc0d2824285431c349c742618f52099a121c2290356099c99f87c104c203b41ab82070546090a130c4970059090e13385eb045206ac99f87b9254a21e407682a90f861c1c128824f21020d5c12188ef11d6224414182f904c20bd441e905b21fe0a8434e8868854700b40af81610922273214fc1ab0452099c076802d0e1a094412790811026286c14f829b167213a436586c9274e1a64353956b137e0a8c50f864513290a8e50984f704ce17ac1ab86ff29ea4f044798493141d0a7e1148267049e0a742e285e1140a5cac06686d50dfe1fac50f82818efe26fa0d5c281068a09441279081035600b450d829f05b6191450f86ff0542505450242a184ce093c1f8972b16721d5214fc251049e420499981aa80630944018824d003e1f62140c251049e42040d58031049a007c14087d913750a06128824f210206ac114828083af17ac0eb428184ce0944127908113ba27e416d85eb0c8a27f418881d78f4257820d5c991068a2652016c1ab005a24a4128824f2102285c20b8a1b04ce075c14e80c10a76162c6c741d784ce17ac2e285e10fde4c820d5c02d04a2093c840853d082e1c240d5829d0b8a178414081d712990a06133834513f21d444f141ab84a2093c840802d0a7a06ac13380c105020d144fc89910bd614ec14d87a11b1e2724260963913f90a060168251049e420448d8267129a17ac29e80c1035614ec14d87a11b1e2724260963912a106ae14081ab142d0a060d58a1b035600b4128824f210226fc29d8251049a54e4507824f2102204c382826706ae03b495992ed11e506ae016833504a2093c840826706ae093429e84f5082e1c240d589251242253419385eb2a36209441a864d060d075e13385eb03ad06ae128824f210200b429e8709082e099c1a289f90bd606ac0ebc5c5264d06ae128824f210200b41a2853d053a06ac26889ea8357030413389f91b1e14ea016c1ab03ae00b449089bf0e12099c1278289138a178414e80c126c222da016c1d7082e0cd4128824f210200b4492828113ba099c150829f0e12094412790810512278c2f0829d01824d7445d42a184a2093c840826726720a2419887c113c6080407680f501e21d7c38c428184a2093c84082670bd627e2016c1d7082e13d419a826706ae094412682a1215e0cac01685eb0546286c99c87c1040e0ba4858402d84a2093415090af066a0cb419582670506075c20b84f506ae0a0401682ab061a1e5c3ca820705ee1b72016c1d7082e099c076802d0b8a178450288ab2e86236a016c24d04ce0cd407b9047005a093c14e90bb0aa20abc2e88849109e48c43bb930f1b1a42d49cb90b2855f093c39a829c8503094412682a1215e0abc1588335065a0cac13382810506075c27a8357049e1c2499c83310f821ee407680f50ebe20d432c864f053a42ec32a873587e22ce232ac24d208e15440eb8417066a090c92e88930e32227a327c24d208e090c2e285e1053620247de80430512227c39a4331a6724a9c15542a1866a099c14181d7082e13d41ab825104860a8414f82611076416c327870926721ee43cf87f103460cc41f885e1112620d487f865510d3154492e479fa6721f041288267082e13d41ab879f040d193e20b84f514361c14327483b84ce0a7c15084f506ae0cac18682f4882f08e41168928861b1c243828a1a83af25240eb8267142e235c53580ed2859075e12780c1053a178451c80cd11ad06ae0d588d70356285c4a481d714720944127908113ea0cd4133824d019a2ce47de82a114d61e84b9441d784a20934a9c8a5b09f208ac127908113ea068c13385e1053a030446b80ed03ae1f04b2e8703298a29ba0ebc26706ae0944126875f040e075c0ac830c835709441279081082e067c40987f10bc20a7406093390f821d0c41d8925115606aca038945196e24e241dc19f04a2093c84081a3034a22ec4f89407196e279a3f8c251049e42043f889e3034624ca3f8c251049e4204409870904021fc49ae92f3019a1014404481393ba068c49447f18fe2068c45547f184a2093c84088ba882f099c20b80ed117e099c20b80ed1156099c19a841726721f043af829f01e203d407681fb0e320a2413380ed1189)))) (q (q (ReplayFast.packedGroup 6 0x3bea007c219001e38e401e86e509fa14043798499093619c434b92e31176376ca3788c70aaa095c3b988470a0618dc44f88c11d4d227e1dd94ca8a0722cc30683bb1d9d086600782191dea13f427f850309e2227ca3a92671e19227e0078e39007a234c6c687750e5a227c791817b24d2234244fce392046227c23988d71b1a1dd43968557007a52cc9348e5291a713f40078e891c7200f42808ec31166155412b87750ee61cb442386330ce219ec24e8efb02f622ec9348ea68a0738e41f8946d1d62003c28188d711a63c2246bc4fd0a0205ec24d48d39c7200f42aa82570eea1cb49348eca913f183444f400fa83204ac00788d3115e4e1a007c3f11d12506446a88af001e3ac246ac0572705233e4678e1091a7086477a84fd09fe5342467cf9f1dde4ddc9568f09119e39c2468ce031d86155ca5948cf8aa6404a466ce111e123bbc80f8eb0919714cc325432f865e265a281c5010a064f7c2938e249193100ca36414d80320532463cdc51d860eec76b48c58f0a5172461c03d0b5d1d96190876491833ac41dd8db2917f5b2c3ed48bd808650f245dc5010a065bd245cc5552c011bb612a87730ee2211c42586390a424ae210fc54900920e2a10cc2190bc2130437686e50d910846a218563043e13f42808211244250dc24d400f9df6282400748af8d264bba456c6090c1a183c96c8e748433130437686e509fe140c36486c7247222b49bb8219115d22de1878cda916b5c64635421984220864a3b949903d922be76e8eef1dbe3ac2456c8af09fe22b4458c8b109a257aa458cbc509862f02457c8af1dba0fcc75888b1115e3b741fd94771bc922be92688ae916718343078eb5255a39a2458c8af1e060fe476e48af89fe140c954944f115e3afc2028dd6915f0ffc2008df4915b13f427f88ad17aa2f1c2648bda915b13f427f8ee30066358a455c35909fa1c3435487a0915347a41c780190a4e0eca453c0ef2735229607181f29147196ca9b46478c8e18fc20b444f821e11a4227489f8aae012c2339308913b154c23683ff0e3621aa44dcf4505a922661da8e3c8e671ccca2f489781da20ea44ac4d32a91224e274842080eb01d472348918e0a4d0a447c0cd25151ace0de86b32ad922366c883ed0b7a1b2243bc23b25ca07aa43ad117222a1184887487381f600d2436c79f051e3bdc20b48698c3a5414808483b846e4b0a41ac555291e3a02409c5370af215dc03c803490131a9c36247f186f6309a3f7d5d52d2658ba3f5c6f10dc61a5a3ecc22f01121ea69858b348f4315ecb34442b885612aa010c0212e91176601085d88f3f0084ae1477f80425c323b5c0212dd51d8601096c08ea30084b4046ab80421aaa0dbc021036d1cd601096fa8e4300849d8465d8042197238cc02126d91b7601096968d9b0084676469f80422e8a34ec021194d1a06010959e8cb30084ad24655804255f2327c0212b1517b60108da28b5b0084747459180424ff22c5c021270115be010933a8a830084366453d80424ad229dc02124b507d601081f4897f008494d445f8042481a222c021240905c60108170806b008401a4417804215021a7c59328450cd6206923886631894257845e865b094412692ec806300c420f4329842e3aca186c23506c90c1e230834e85f317acba242f780ee5cf2179c6ff2c8d0ba611c8d948593156cb1941878a7e061a158c7092b890abe312971c853f154cb9242818a965352130c2391505090e059939683af05bcb7e41d1845a1d82080c237020106ae1139562830f199c16440638e06420a003c551000d00ce26a96128063109427283ee805b00c4031802d117e231415788d70b5a4bca016c033005a061c0318a3d26a200c453592f3099e294a0c3c23500620982019c063143600cc11b818680c712fc016403384ce17ac1278a0500660a742e282af142e16449904033940a099c07680c10536041439d87ad03561724019806309ea13dc50b82a1142500ce0198031005a09449398a1309ce0a8487e8591142d018e13385eb254a21e495f87ad113203b4019803106ae0cac196871d00c615bc41a82af0e0a285a0d5c2670bd603b4082873b254a21e495f803300620d5c1288ea321fe4a8c19586ff0e3a287c17982808067093c12890810066030413388bb01da00c44fc942d13b900ce128824f210222ec0188267053a17144fc85eb2cc62772018c02d26a200c44d588b3006626ba0c3c2af142d00ce11b82670bd603b412796792bb220ac2e292092ef20a72018c02d0062286c9a881d0806300b41288267049a00c4019829f1222237c539822f0bd61e84af089d92a724d4424e403180621c0c128824d006606ac0eb88a704620c54af087bd10de061c45b9539119e557c16d41d78356075c01982af046a0c541218908855f4d4401641d7846a075c13341ab805a4d440d542438486229c151c31526f5090e133824d01da09f42f6967883a30a7c019876b04a2093c8408a1713ba22fc4798a1f061a090c0e889be853f094432282da8487484c18981871051074650b826701da13d42f5835704a20934a9c877f141e59e450f92b30ca20ca441241ab94d61c24128824d0066243413e82db05b201ec322812b14e60c54b8b4033805a094422240318b0e00b412882db05b218b4322814726a21dac0198267006221dc18a8909114e) (ReplayFast.packedGroup 6 0x1c048684a6d881e0dd2535c4ad080e14a41f6802b0a561172534c02d00691b9612e86e494cf08a4a464a1d86da2872532c46b28c5298e2f5972691a7008c4694a6184925a9a52fc1b52d1514d62f485348d3b094434e4591aad616424afc3f112bd2976ba69140868306d41a0478f8c1e1e3a52dd17522aa11cc8134a59a242407423991429413282420f445f861255ac22f49ed93da09341824a57a37a3fdc1fb919694ab419c81191208e3355ac38c48358c1a20d2529cc49124a31aa4bed14122420ffc89e43a5874a25f2528cc7516460c3c62748b7916e2d6a527ccd3169e0c3c68f4341805a0d041a14a4d8246088a161c2c3067d292e81e847323a929261fe9136948f31d46db8c6292930b0419e4341851e25241a0489f87fa227a0b8c171090601e2522cf8f232e0efc8e849c193821402521d5090599290605d83e8947f186c5f94a3d8dd61b2251dc143029600d251cd1731fae100c8aa4a3788e611ac8ab4a358292050401a4a339e66095a372c0010dc928b63d089ca94330db450c4a2b9ed6443c0bf902494530ef47a94a27868606d448a833e944b06dc4854a2385764d9250fc8b11ad6358c2658bc691632f4c4584a1b80923e82334c6690b09285e9668fb8942b589489e4a1386b2088a508c02d00421b12507c4952b41282e02988b294130fbc25a8424940b02ec0db83ee93fb46d48cd83b923ad27ee307909c8917003c245822293f3202427849f780f21c824fac9f116a62cb41888b3e93e7189c16d49f19b960c3c18a8cd693df358c7548d24921352b4484957f1681242648494a893db262418449eb93124d924f4c0572261279e235918493cb068c0e844dd884a1374a3549e38e0245e4a0249e18dfe1a124efd547160927761888bf693b305fc07949d78cda19624eac6ad0d621dfa4e7c6e9139d274e890867b2339274649e94e6939f170c4c44179804605e24e6c62125a50f6e1ed84389397003c1da49c9805603f24e3c9890a01271629992d29387198c04049c18cca19a420b49bf955629e41878aa6937b128c8f5849a93770efc1de91852316118c8c349b395b62bdc1888ac692fb332c4be8d3c846708cc53e49b1a3b619ec8eb49af9fa63f2c1fc8fce935b12b4a3549ab89361c2c8f549a9871a21fa4d2c46908e640024d1c6fb25a526767d38faf08ce3eaa484c909062633124cad587232d264669b8b65061e339a4c7c7a1076526364c690331e860eec81b498d931a0efc1dc8f3a931b3ce41de902c931319ac33384168b7b16f42804985a626364a4c1c64705bd260637f87011ab525fe7f58fe107723fe20bcc02b02f1237e830906b08de401a094c8df025125f61898b4692f702d407e4977847607aa4bacc01061e2c424b7d15522e20ee48b0496da1ca43c24b5c483076125967b7896522e125a632e8696929b06440cb8222805300a44a6915092cb0ef48b04963aa623f324b0cf271fa1257e2e9929492bb255c37480808c4709740008623060616c420b495badc213c24abc6450e161b124a9c215041a07ba36fc6e90dbe1a5a4a8c1e703c2088a4a7c6eb05921b1a4a6d165077e3db24a5c23b245125261658416928f45847b783bb22a9251632e853c92870b0c16d448b89160ec24a0d077077e3d3249fd5770b5924f60c9819b044524e66088b0b062a309249bc721044524ce08d8034925f019ca9643e1956629e40978a88817f0f8405f492986b20b044668034924f2b04574831115a92496188888482771dd4020874d0e6e04ea491d48704a524866668b3716d5247e699830f19c5246e68f831119a5245e19b829c922b188c1684913848a091c82649118b7a0fba487c6ab0979227e050889e921b06e40da803491ef014c0c78195119a23dc07281dd0de5242e05d83ec92130c3c18a8cde920b08349b8490386b605ac11149019e8a45fa357c3e30d5e5b8c21e48ffa5ce16dc20f48f7805a2334029858b01c923d62ab950c91e701cc037822291e30efc811444f8c1a113a476c061077a23b2477c0410396490a476c17f0076023a475d2ed11d358bc22d48e78056054a472c8b311c7077411148e18172088a03ac55104a9003e00780748f43003c3d04377801e0dda46fc00f2d21177e00785de8b63003c2d848dd801e5cea46dc00f2eb12366007975691af003c90b4817801e205a469c00f2d7d1de6007877891a3003caf148cf801e599a466c00f2b25188600786208c37003c30d48c7801e59aa460c00f21d122ee00796949167003ca4148af801e491a456c00f2711188e00786228e93003c9f946fb801e4fd22b7c00f0add1bce00792ae8dcb003c96b4541801e150229ec00f0a79140600786fa8447003c11144ff8366139c63344fd825e2c0a10cc22b068a2e5c97d421180220014067400f801e13fc10c8210801f08443728e11001e22bc78484730aa6012474484fd0a02126c977817b0ce2518c77792ad1ce222b43a4827905ce3942372d4c9001d13fe27e850109323c8c0bd821106f2003c372819909fe10fc7088469119913fe0078f230dca0664338850109fe1bcc22b86091c2208449438f088de7084478b960b1c251b96791817b0422003c3498efb0a92066446742119d62084400786e509fa14043798499286a1a5a44fd3190086516a281c5710ed108461088eb0801f003c6d942199c2a)) (q (ReplayFast.packedGroup 6 0x2c045e48a6316e941e65b68b8515f2298c5c04dd99d5a37646d75077a05e40fc1df8f3ca0c7083428a46f7901a1bda7d0c07101f93d2e0e681cf1f51354635a86bb119d0b1e4c482c725b92ede7a580348bfb33bc2fe8a468c4b18947d049c9845a143a264c4c91766350c2658d46899313246a884cd176d132626484d5177122ce93688b313920552275c23d09d64f3a79ac03f00923cd25edcdf518ed07960f28e12828709740008142943f315c6348345170d22c64588bdb143d416e241845aa0ab085410681eaa0a745c47b7907324ee4582828d02f2046403241cc5eb10714026804850090e703e4439504ba87618d2824c06f08750cd62168334a08f47648ce83bf1f2940de1639080a05b10ec07c970e89731b8c25c4fa7a6f632cc7d38bee91431b844504669875219a2812c6e50f3d407e1578f5f145a12c44684d6b98de35ac11a8ab283cb07940ef822291cf006c4735013a33a4274631946ca0131b942fb50078aea2362800c55528f2095a7ffd1bf077e3e2a7f9d1992396119c8ec4fe986d20dbc8ca4fe59d2a3ab27f1c23d0a293f4601685dd097e1b1a7e5c62727e10cee111833b1bc93f0e3868f3e9f7b120c73a4fb78d4e5d727d9d073204645527d7c621213d3eae8f091a108c646a27cdd1e32346119c8ee4f819f363dec2318f80898b32842628c8a9f43328c5c684d30bc2322a6d1cfa1191e130c6484a1f9162368c50f4f9d84763e7219ecf4522fe0cf2312c625099e13442f08b888c4b2e4c26a85e119210cf619f833d0c4a54127d3c5eb276d2f6e50f84c909aa2f6a7d2d1c923aa119c8cb4fa1899e13246564f999f3245fa7cec1f3259237f27cccf4524f11b3e1ab86ce9f2303340814f89863e0d227c2d237132d3dfe00896f89eef01147dc4f758dd21bc437a89c0921716d44854901920251c27b8c7a1082d3db683a900903963eca7b5c3f12e1e13c452b4f699e3e295a7b2c2bb14461ba419f4d059a5634145e34c6d910a2c7418a8c6c9e67079c0f085de934b3ccc43b491b923635724cec99d134a3f8c7f44f61807652aa7afc215044228b27aed12108ce44ea5cdcb9b06222efa672cd3519ca0c446c149f793ee07c27adc88518ea0c446274f59910a31bc1888c4a9e9302d44a64f399e923ce27abc23f0f053d5625f86c49ea3333c68b83111a993d2e22280789e93051c7994f4393124d527a0c31118913cee86f90ed21e93ce60a388769e67037406b844525a9238605a88e09e572214623831118d13c9e2e78f23a4c601d278bd02720e64554079916c81bf169c9a240d981be03642224cb9862632e2784c3b51e12272a786c4891c293c2601181be9e070224b8b4efb9f2a119c7c64ef5a39a11a48204eef9fea11a47d44ce999d20c3c69c49f7a3ee27da771c3a909353b7e21c8ddb01f60ed245bc8b71a552e660ba8b989dbb45548b383f522e527ce4f983ca9daf58bc24d4bb198d2566c4424b9981f6525a53fcae9062a29fa57dcafb17322bf41898bb09d9f02dc1f64ecb816e088a761d3f11e8a58f26b6cd2b2bde35b275fc88518ea0c545914eb5a4161422759c03f00963d2a758d1211d4f51b48334ea3a24a51b48354b5596aa4dac5864e8fac1e0cfc1608343006a084c10a80789d13037406b87189d0323340724bc1978234941a28d029ceb188422b4e71851e0d0a1e5c2db07960b8a0a1c1430a8139a600c83b49ccf590cb7a4e5596f6302c1a28c1694bb2974890431d863a021c12b4e2bad2638aa729c5771395394628088ad0bed391e45684169c7326241854e2bac5e0ebc7c8857f0615389605989109c2b14043d0866e9c270064b674e118a92153c8a74e0391d251c26fcc11f05a918ee19b81be8c6b18ec28d86349beb17acaec4de5823e0b4a50aca152241376e2f684349baf2f5469a83451a19361e5a48d869b9751b471a4dc5a20644041dc910a9b7f245c0df437d990631ec6348be5190e0df463e44dd89ba107a6dbd09508d240326b5cca5005e31ba52bca5717ef35ac5fb4db3a32e51b484b4da380662f524fdc9fb20b9366684a846721391e768e490ef237a1e748844d959b2a3f940e68fa69b2b073c0e490309ad71004b0a4a75842629d24e7c6f1139d29361f8946c823f047c5264d3d8d6a1b9429d4d3b8b7a0f9a676cc8526f631a2671d4b70a725cc2509cd3b0c3e048c08f8a13059d336e2de83ec99af49ec948967e99a741fcb818fb8999b1c2c34b45bd8b7216f2665d72307dd329e6518ea918dd319e256845898c7470c1fb8ffc97ef3f841fd918c966f466459b91be97c30c544424bd3805a14f25d1c6430a791bde21b8435041a086c37b4b9786b6198c2d84b6b8bba25a2581c04b16052d4e3858968969f1c2c3634b3f8876174a4e3c35b138d2ce68b78ff7039240f259bc3f71ff12cb66c68b0304a52c9e19b8b119b7e0b5247fc5310a5214e447f4b0ba4965d047744a1b808a286a581c043008e3e9a563cac710192bde1c696ef10192b6e21d86f10dd618ac2f64ac7adde51aa4d6c41f135a1092068c54b01a12b0610781ea950717b421d4a75841607aa27ec22709f9298e1188a6291a702b44694735805a1cd2539c2312cf5226e2a88ecc82631c0c09848198c3e226a1a7c6ff069d1ab623988188d3f19b434f42c38d5a0b0a538c05521411abe2f986ae94df) (q (ReplayFast.packedGroup 6 0x318c1a583350506140c8db50598aa641f4319904d1f7241644308867008a027c389873701a6285c19a94f30746422296ed17520e645542a9907ca5b33ab46f08f05008a400471a49f7a6a227dc96bc2e3028e128a4fbc5e1240a5a242ba8ed32b2e0a6c2eb85dd005a27dc27386b90d7e23644e38ead15823a1496f8e951eb127de2f092052d1215dc2bc85d70bba171401691fb1c7209ec4fb823b21a62c4c50a492b8dc224aa966cc7518aa360c639847b18e113ce6498c91191213cc5574ac1842e2b02723c6bd0d6e186c72352c981c603743e940ff846a03fa961d06507ea41b2519c551146539a61c791e90a4e39a295bcad7182634bc696926516814a9e322849e9ceb1b0c95392ac825339d409452b5a3de088a959d3bf033242a2957c87312994ab636f86c2a54f1a94351877ea547010ca44825a800f001c44d529ba8be4e947664725846e1c92945c14b00b14a1e937941727b14a160d293229bcb3794169802b242d2e8e12e8001049a2e8a93dc3c70e761fa499b527786f646527b8cf710a5d49d641582032669499e0b093daa4cb03b42f587d8a4c708bc0448703062a5a0ca09438181de49ec1c0873a9ca316f4728468980421a2434785bca4b716a41454d7f808a35fc9c94a1b9606286a773d34b05f137ce5fc830f161937767738df31bb949362aa907ca48f58bc4844dd39ba610047464c49861e3122921d19b231a0fe48cb524187fe5d9251ec6e3147948eea2390a4a46f482c08149458ab22514b445093812e424c24f522f807a506a7a4c145027e093c01a87211e9123a64748900a44f13bc0f95049a9424124139521780ce03f27cdc35506a2330a4ddc78913763e6a909c229019a074a903c4ef0d9548162ae87d2a3f347341fa91baa16715ecafa4c5fa166317a3dbc3bd1fd50f062c98b350f6e0f028f7c4871345478e2b58268a3c31a4c8cf51df85220a728eec6e30dd61b124f3c47313cd471e35491c58e1a1b128d6d011143d46a63d083b4a34334647548d52a33f3b4c5f95193ac0641fa8afc551214527868af89e09ed713c47b58882a3230c44b434a5f8582297a8c7c6910d1616c429d85f50d6a0dda5b5c6c116d5462e29396daa30b0ec41d780192cc1460605096a08d07164c3414db3a03a4484234913a9aab5d9c6d94cd999b2359c1888d2499a3346466883111aa945ee1268077006945e6aad94f10bd92f4e2fb8bd2922b2454168516ba24a0dc481051659a42575c6ad515bac5e5cbc24c48cb8a4e232a8abc6a72a3d451e01684bf169d3dd67ba848ea25f187c86d512d877640d2894c6e72691447e13e8f371c7924964928c50922b55dc48a50a7896a290238dc5530e3502e61ad8903023e02e2506c5330a56167c50650a59e6e09f2851d08d21461534852508d8a96151c2a290a68c7731dc7548cb2817302e431d4f718b2659ca5a3c223023e2c9a119c26104652d0e1308b43045e2b725a1c26104662d1a1c2c549070908ce11b8232922b423448a4afd8b623dc253bca7715f92cc65988b42a22b119489150098b624022885c0ab1825409635d86b50bae157c4f58f430c3e4092884c6e504e5441e1738c429b07360c63a51038a02161435550ffa1b222122a0c13f0a813eaeba392609f373eac7cd50fd8bae2512053c10f08ca029a421c54b1086166287bc3a52bb22482761c2e300ae581a663d1b11f1e425c93b91d096d7175c35f8b6a923f331c48f4e718ba63b0a593c0b9164d29ce18a8a728cd317d433446b18d6239c2499c25112650bd61a982f482e300640b8494f84524d62494c6e3129d239612889288c470944311488d80a62392376c54d0dd921b6059888c87370e6c4364751805a1d42508c70b142143be3a08890a1db17942f38768a1d7038caae4cc7862a331a4bac97518353e8e80c81cf039a3e8a491c04312452ce639081f0818b031459c5019a032445c0e58fc69f97046c7e550e9a3ea44a27e5d4eb1f960b32873c0e100b13c3635f86b91e1a2362142d13b228644cc89082851f9905e66d181792e1d436e16882cf02464b2a765c70d09be5b726d1c90b1d965c3a262cda3098a328a801cdfd29d605ac46d4f5d932e460a726c4671c99295652a8f5d2285150612e80010a813e9e86d888497b73e9c5f18bdb18e93dd63708f749b0708dc5554bd99a222f6469c8d830512359a7f6c4d328193e0611b954e93a7274c8cc4b9f973e2f641888baa8f133e043c44fbb82d61b364c486cc86830b441a082ce9e633fb48018fbb24ee3cc2872ca85019a2bea871c2772c5d43860668b8ca1b72f8c18a8b04a1b32e1418a8af8a1ab31dc18a8b24a1a72c6c6248c6b17ce298c64950d1845203349515063886a10dc3719062a193132c10c50c784421be421c4f5f841a3d7a861c3bd236143069f8957aa17b10e421b85f5076942ce859847108c640ea512c215144a10da85dc7051a7d42de2f684389e973d2c85ac041008e3ee27a5d00d00863ea2062cf4b0189317e85991c908d640f25c7cc5f171e31c2859d043239e11948ea50b1a4ee4762857cf8d212a46bc93b91caa15b458c8bd83b922b142ae9229630a1530074a6350a190e610ea848c46722d942361ac82cca11745549fd907287b700d443983daa0f341e45ca50838c1e41f6a3c82549d8f0ee476347798ef207aa83dcb9d1752) (ReplayFast.packedGroup 6 0x17ac2c385ff061e32f4ad8877ea02b34245478bb30b265c7c5ba4f338bd62dd262ccc6b17120d1462c4e919d22304a215cc6b005a19142158d05202a255c5a78d070b8a13042ee85d70cba02042c3931f15ad10ae6358645085624fc6798c6b2c7213043228bc11d9634a44e184911e6510ae6358645005a17742eb865d199a10ac2488d26885733cc63586451d9634a4385802d0b3624fc16d8fd10f3e13045e082bf0855405635186a518d619140168f618efe1b7a799cd27085710ac65e4e919b1e4afc4dbc0c1136d3a2681692389c8f0c7c4064e11832e06447404df38ac651926f7c2f71e6d37362bb8da98ab636a269ec043200214849a24c738aaa4aea2b0c5610729315602781992b5531362a583bd00c248ba624c6631999310e204838e96ab212c7664a1981762742427c55b1c8d1e763c587b506950f9e0f383410f3a213c1f39626937b14041bb8cb103e90f9e3ce83e7068226f427981e714312cfeb4e925294330fc44be8a5d09ce1adc94192a9196217cc7428376909f13cc1a091408f3b0d0427991410682079c89083410f3a213c75380dd0682079c0a595fb2722550a427c341029644fa3cec4f3053a0d040a584f31c22070450c85d1109e1ddc3ce845f1b1a3ec23cec3e7068213cc0f391331b5a170405e8a3d23ee07cc212879d24060fb250cc34109e60f9c4de81e70b42169c50c91331b5a28f48fb81f3084a239c59f879d24052cfe21283ed226d28662d385a107ce0d044de84f303ce130451e91f703e61094473879d24060fb4899479d887e18743ce944b167d1e769a7943322691de699e852e88bf02844c993a527250f9e9a884f3029624ac66684a2868326f4279814b08be2c4c385896708be26f4589870b09e60f9c35286c909de13144de845f162618f432183e70a621a941a093eb0e1613cc36484c125124d440f3802d14a208ccb02850d105648244128811137e1de41e2929501820a546c794070b8617b45f447798ef231549f68c728ef31de49f68c43061e2c523bccc4d061e2c82262cc6b18922c6a1f3c7790d6e13cc0f396f726a226f422f8b130c7a1de435482cf0d6e1bbc375814b09e6190c01681f5082e5814385928903ce0f9c2c282751c7a50fa1f3ca5104660e647718fbd07ce546c41287e91432220c6e68295098a1e7250ccc6b18922d523bcc9bd08be2c4c0a584f30c8600b431e84170e164d4452886c90dca1de49a889bd08be2944b028705098208cc98e8825254a13bc27981e7053a09fc6d6929518d631246f992bf15011de62609605018209f403d920d137d117e9a884a3029600b438586630d2e190c22f86b7097e09bc3318e8923f6035222fc14b0e16198c34b863d0c8613cc1ad89bd005a1b2428085ed0ef215f4629845f2dfe519c0128f330539117e180829d01ba035c22f47798cc60d6c74480d50426082c10d877904f926f60a584f312ba27da279d35102960a6c27981f30d821afc4de44f3943213cc854934694334d440a585d70bba00b4a578b53094522a6b1681f289e700b40a585dd0bae09f44fb82e18e1634f45a941e7917a079c170856325910b8617081e7244e5bb2170c1e7262a015c07184ef23ee0a0c9f58421101a0a72141c61f05ae400c9f041f180de09f20f3c1e72d4658fa0f3c4f32d4607c414e8a7523ba41543658dad08720a0c9988f4b25aa19c436584c112564a040a59351093a123c8bf93eb05c219c4aea8b1321f244fc89990670c76450c8a0860f03cd0a0eb5188a883e3477427990550d965a8c14e8dad08722b049408283115207c2141d17f05c2221438588dd003a47a20f8c14b2d460a0c27981c1266207c2141d0a3211a15448eb41f1a0a642bc0f882831e7a3cbc7ca8def1f2513ceb519378850700f412b8773108e570485891b683e342747a98f612019079e2c48a188297052c0f886cb09e6079c0f480d701ba00b4141814b03e224fc4fbd351094513ce0a581f1127e4d4496b84f2927f00b4385859b0b3a3d52279c14b03e21b2c14e8dad2d4613cca3a929489e7052c0f891dd127e4154365829d1b5a10e4b519351098213ca49fc14b03e21b2c14e8dad2d4600b49a8893f016a27dc07d858b094527de365948b09824a54279c58709e524fe0a581f10d965a8ca45829d1b5a13048ee858726a210e494a84f2866b0414bbd8b42865304fca6c4283888a59420f8c693233e07c419481f326a20a0a194c55b2ace5c0401693511c8e467c5608283828e52ba0f8d5672e02156c01680c101c648f40f881e90162391a0f8d3511da607c4327919e83e352bc4da414b805a17742eb814b0d821aec35a82832d12565c46785750652083c14d81f0850718f43bf414b917a0cd406e827b00b2052c14148bd8bc24d4a141c33501ba4d442ee828303e6051445e91470b3d22f62cd84a2850709ec19a80dd26a217842eb85dd005a070427386b90d7e51d402c8145050615cc2cd88ad138e3a42141c5e128ea1afc35c85d70bba00b42cf879f0ce21974304849b25ba4b644e08bd3084e0a0a28bcead1bc238d474a88bd1e090cd64fb85dd0b36451c01685d70cba1784902829b0ce21dfc30492d911b21c2c80a81c125ba24fc213827b050709dc14b891305064674926907e85070da482c8f951ffa427487a90cf00be36342ab8517013e1db43b989230f6a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1c8a5a1c5bb2c350cb61968fba95c3132c9424a1b828e400a19dc6ef067523de11088f691a70884469452d8e1a2b82194c5e10a59059e0b3832892930de450d41b5836a2522119cb430a0a08ca593c123164d238e0f1822111c53a3e11c8f80865700b474742f586560bd276fc379215514fe2f68ede858f14fc1634e6788063bd2513c4031ddd05c61ac8a26804f009c0b84d498aaa420a19dc627067535067e886ca983b15dc7334b4b805a3d521d1cf8507452ce6274964095c31a9cadf4101818204023acc0ef034a0f1c90987590fd2204421486d910b129f6016823b1671253e07680cd0346253a514c8ad2d11242e1138229045629f2454d09914524222168d1f3082e09bc16845359f4640647e781c9204114b663d829b0bba0e3c29a8d171a962b8438385c51dc614b4b2e87bf10a250bc60e453587ce051c454452d983a0a5c01685dd0b8a2ecc29681cf05864b2c7a294ff042a242c85b8ccf1a2e352c6a08eb10a6a298c7a88d49092e2d2a771cd171a962b8411a87070b8a4e2c60e4e3980a2025a6aec03d008e3cf24c0c9811aba1c246914a5f846e4dd419a43a9875242642a4907e8753152c2ab9198825317d421a8577075a0ea452f8527218e15fc21c85310b06086c29b8e3901f208547718095033240b401a808116a61c2c996812906ed40b629b85310a4e2d4c35b83769dc717d421a8439041a15dc52f857f218e40b42fa8ee3086940b638785010d2e1adc28a5015a8625dea52fca5f0bea10d41d48498a00f419c9fd912094bf17d421c820d157a297a7e5c2e31ebf28d49eb4a5f8bea10e410684350afe431c52f8f058e1a236428a4a5f8bea297c21a85771e0a149c1ca92951ebe2212782c5f5087203e47824f5f992631ec5578be71e6631aa52fc5f5086a0eb41d4843901f2297c782d3512b9d297e24f85310a6e28d410d8095006a297c900829c82531aa40944ef78b4e0ff49a247b79e5e1edc7fc4ef1a3560ef47c54e9187fa46fa73ec5592b2e401c2cf4aed959a3754033806912a1062e5778a8115ae062c5764d518dca412220cc4191a130884930805303d23844ba34d079e5e3de41fb8f8a9a0b3834a7e8f0499fb38340e48e9a8c47492c311962e997b472c62cc3bf1f1905ce0b98304980f301c874914c980f301c8a284672249301e8fa846322452f16a508e3c910f1b8437486f113790886110888697833c142368ef0844308840cc822102f623547568e350aae000412e827d0536156c349859f0aee44a45368dd928da52cc946422191aa3ab471a8d8d0eea1f3c000825d0df20884ba38bc103d2384c5e2827d14da49841f894cd1bb210e49674bc580a642a40a74bc1853644a2568d4c105252456998804f22620664854814f2886481a46dc70706910e461c887668e9309bc7a146d3808a1b4a165c55f1aa100c6071803083df06c41ac802d03de04fc0a38145129a21cc9f5870b18a63d24037972f122907be11d802d261a405c06e844511b607bc90b890483df00b411d9017261a037422288db092a06c40f7874927d621cc1658bc103621c2c27386a92d1a2b425e0c6e30dd617d436e87508e9308ec0168bc1178a1d2406c930c978b4f345e0c1b106b208ec0168199032204fc0a2894d10e62f040f48bc51e922384037828f052e00c4a37827c978b2f040f481b106b22534016814704764fc49c68fcb2e5e23cc2c580b713aa1b7c46a86c1083d2f0611d93ce95a33d7c21a49c9a3a23e3c84b88f1232d262688991710cf645d2440c5530c7106de0db845c8e472434965435386a61c8a40acef71311202630694ce8857341c1a78bc510aa20241a28b410856342462c8c1315a22b5c07685eb0452345c73e87a8869f2f04316852d10aa20241a2842b1a122f145a08d071392124c1508d271a52132c440881510de0d3c68b49c990aa20241a2842b1a12341c37f8bc10a5a2b5c68289c909a220949528e908a5b21544048345178a2d042158d09005a17146838d170dfe164c67e8cbd0ca6301c316852d0cfd301e016885510120d145e28b411a0e10ac68486ff180e33f656b85d70bba17147a1825d2215301e62c885510120d142158bc516822b446838d171a12164c17183cb05b658fc5e086291fe52b467698d03079520265e28c59005a2cec6038d090c8a1c2c40485dd0bae2b442c3896890131c2c32296391012125c2784ad19a0e2f1459d8ad1180e342467987070b8a180442d882d092e50146824c0799fa33cc5e28b3b1a0e316480a8c07197940566838ad119e60c447b84c078ce22b446818c071e67164c07696851cfb39f43c84d0382d600b4b8086cd0ab23bdc13b9354978b05ec5e28d031e074adc68b4d0390aa0d146818855025e2f146848855068a1c0c18a8cfd1e062b425e2c85508560d145e2902d180d2f1662c8ba58c8a416242ac855151d1c8e35084f70e452cd638383510622194ca15852e90ab2ea462c8d0720f6342480a8bc71e662e943168bb324c62cd45808855092621bc1a78bc2974b2ea46838c5920f6342480a8bc71e6608d45d28ecb178a13dc350907d0b262eca83ec70706a248d40178651062a2f0c2498b00a0f7191482c864505b600b42e285dd0bae2d4c2c3877f0b360afc8a384c12bba41ec24b8bc6a0b324fc4ae502d84623164322802d0b8a17742eb8d0716a6) (ReplayFast.packedGroup 6 0x253249ec0011279263e000898e929700044a548f3800223ca007c001001d1e8600087a086ef00041bb45df8002177a46ec00111b9236600088d891af000446b48178002205a332c0010cc9234600088d0919f000446748cd80022332310c0010c41186e000861a918f000446348c180022302664c001245122be00088ae915b000445646fb80021bea2b7c0010add1bce00086f28a7b000429e450180021402111c0010445330600092b498a30b5c90a42dd82560b72377c46f0ddd2f0696980012aee18825b3c00111c20a4a5b0c22f26fd1f662f487d8968b436c8404b3384ea5cba598c2772e5d2cae106963a95831aa44ab4a8b800204fc0a281df255d053e000804f0ade06540a74729855a1ca253bc22904562b5a531c6410c92105a49bc001047624da51fc63f0069287658d812f1915247e08681c902651ec63d887b50f0a1dcc12a82530a32000c14547b3808e1eca485c321220d227e92091c107e6474a183d0fb22da4554839830722cd217e90a8f9d27c120e692994688fa74dcc08246f5800228fa377c46d20851b9e000869305951b0e016870b138624fc5cb877e8c7f024c0ce45ef80ae014c21243c98c1a11ac0878f1c873f16b43f54391899a0f221acc3571071083e2b5839081a7024c04a890c810f021c6648b3306222d12043cce916cd0006000825d01a609f4043835926620fc420a8407010e0d64a2a820e86b30d6437386ef010e0e7c02891310d8516ce33d9042873f034c75d435981a6021c000825d288609f215bc773108e2022110d6db0a56512a10ed1ed1bd1083e6f08e351dfe037c76c40d39c6a17bc2a885b3010e087410782b70dea010c98c876d0eea1dc4918874d0e6e212c31f819d28ea0fc41ac80d3073e072c1108e8c873f3bdc7044221810e51d41f885510b660e7c00081cb039236e4770822100be05fc73b8a1d1cfe49640968da51689034e02180d3254600447418e091dc636aa1acc3f106b2203442f8e5c8deb0e7c6f042b7873e378431f82b71d0918fea378086856f38d42f7821d0b66083c0ce8587010e36bc70682b71db2101ca3a42b78aa2000402f8e7726321dd439b876d0f36484405083fd143a5be415b810f1cda51cc77545ef810e22f477f45b3a86a021a1cfd66f010d0e0e48f8b3116c10d6e2a894b2869f242c5458a7684433b8471f889f1bd5085e20387d28213024c04a8034816315249d940878442000412e8e7b0bde0a5c7428221070617bc75680871d4236ec721804b04ae1db43ba879b0f9e02c4a398f0f073e042410b8f190d82530a10bc22128e6390c756835906b61bd45e094731e1e05ec0cc80f31c2d02c673180011cf2386417383210a420ad2043c5ef1d5a298c31f8087016205ec0cc80c1041e085c1ad81eb069e0b6479585b30df3164c44245b380020d641ad8cef1cca0b9c628434fa8e6083c10b80c103d60d641ad834f1e562214560859319dd0d3ea39820f042e03040f5835906b60b8c560861f05aa00ac36085d70bc2055c1a783ed0b65021e31f8a6304423ab41ac820f042e0d6c37a94c301620664060804503d6021c0409460810f0664338817b00020b640438da705ce39b231fca63044217bc2e28ead16563304058863f041e085c06081eb05b20d6c67e90788c7f5b1ca61802d0002097437c86f500da39cc2c2863f0baa5c2c7638dca99832cac5318ead00020d641ad8b1305b227d49eb8921077201b42c98e991cd6396c173832119812cae531822106b20d6c37a947316562f0658990a905aa187c171804f21252cae1ac835b2986187c85482d49583389c70080f31d3d021e0008e271cca09640438d888bdf17bc531c2211d7517be74d8ead04420e0c058835901820a7440685ef1bba107c56045ef8182377471a81991db24a8c0e085179c265b1a058c0b11bc1088671a82211bc209ec6d785ef1dfe145c03d82211d5a1a4cb4485771bb200042ab835b28da52cc4f886c11ba5145e7568d8d0eea1f3c2f785570442161c59593e914c6367416d86091da651cc338851694c70d6c6258ca518de2facaee8a630bd635ac6518b1f092e3d62595cead00f61be45958e3b28da37645e08fe51a0a120c08e8c67183938ee2f780011d5a155c1ad837b29661ce40bd80cd029641e2595cb2b1d5917be75685ef0dce1bbc2e288c907764c643b8884b06b22034362855b0d26167c2bb89931d892cae16d94731d2917be2e2822105390ade000805f06b60b9c9ee82630a3a147c2f78e3b056e00441088923011237245954fd58c3a512a7e8c4832de9088606080b1844202c2560cac108553f3e35b86bd0dc93eee2418e069f5b21cc21b4f819f0240a47d681cf208904d6a6f81349f0b120c7c24fa3895a0e323e4c3890f921c5c3e688470c6e147c7f84f8598ce00acb6b4f819f0207340e490049f033f740e5917c946f28dc7ea4f559fc207248aa471b8456379a285c71b0a153bd68968f3c8a070dac281403b9aba403401d8f529d2317ac155439387260b8a671c3950a4e52022d8c417097e16c436447d394d61f4c00d801d19c539c605b887307d5054e08d921502a637f4738887314350fe674891bf07ea466453891bf07f24742273c4e722fd3bbe0bf8af89dc705fc09947ffaaf20392292d3bb0a4a1ffa748ce911ff1009e0118026911b08844464723805a)) (q (ReplayFast.packedGroup 6 0xf41f8840b1db607f62d38d8a82770f547838f0103fa3bcc71b840505fe383c23881cb0276215a17fc82f1d5e0bfc77687a504423b223d2c2ff1dda20bc75784fb28de30cc77c8b3f1b6107f678383d51e020bfc7768e370f4a3abc20181fd1c1e04745bc8edb18ce120c7648c3528d91e9617f8eed042e2de476d41fd85fe3bb42a680c109ee13e427a83790806491423987e10f8e1f3425697410e261e6c4238d771af639bc241849329ba50e476481fd16c51b5636a8eda85ff0bfc75786d51db6222c3d28ef2961f4c6471b488b880a373a3d2c407018d1b5627d8b0f1c6d0bfe0228cc8840b12b46b041fd862607f410286d509f22b7c44582ff28a61e92664c40325a12b7e27d84f915bd330633d8d3c9867101427b84f518aa0704b664bfb814213ec27b83fb2d5e30ca206c40d17f5312e2588cc098730fc420483cf1db530de3108d8925be12142578500986b0ee41dd8ef904f636c2619c4f709ea0fecb594c2d8f9a072cb6a47e19bc63b6c757855308e61f82417c4f709ea0a7c200846d2c311f861fb83cf0fc252523e4c5530f911b4e6f18ef308023aba206d25f29090f5614d8de31d3a3c1c14d840d0da64d4c71b882f0eea1f3c3b687f50aaa0a5c75783d5292a5b1427b8e5f1dda3b6c19e84ad2e82342c1908e6e87ab48c438984671cbe3bb41ea8edb0b6a2da4a5b8f85016e27447648c1f874236c2369c29705363c1c9a98de31cbe38dc74e8ef31d5e027c2aa86d2881b0fc414b8de31cbe38dc74e8043105e1db43ba92310e6e0f3c75c8edb081a3bca369c40108da073c3694c1587725212604c04517f7153c78543a189f613e403083bb07412fae1fa96b6943302dc50c4b7989f62c3e73f96cb0fcd06061738180953f382485f45bf8b7e235a4bccb6b0c8a2284040407380e609b45a34893a0c2100c836485d876a10bc66443f987f2475a3eec95303051f6684a946d23291ebe71e87790f1f524c8f447799c7a031ca8c4681a52a31ea1d6c6eb096610e21b0c2352cad099e0168145031e24da0c1c02d012a024c49b400f801e0ec20b9ca9f0d022c3c117817304ce060c60a830f17d62fec3318c370e0e0d842c3859b0b3a561429e85e32bda181461a885d075a1f0cb2e436182e61a045878183182a2fac18789c317f5060e0c18c1486bf1cf43ad921283072a7c3408b0f045e060c1af87bd0ea60d8460f9267186612440b94361a6f630d20c1c3610f821d0c3de8753153e1a04587822f186e4dec61a83ad183e02240838779040603040c1812b03922de411e930c86c31a045878361186d1a0661b8681186a125c0b9468182e62a7c1339679105621445f5870b174a19142e285dd0bae25a42c38600878755547b2839b144505ce61c8a9f183e05cc61680ef07862c3c3ec8c3687871a0461c83c3183d1a060b98c1f187230b461b9515092630ca0b9cc1f187205cc1e1cc35186e164c54f8701280a20c43e1882b10a220a44378c152ce2575cb3a860100c62c3c31685c517f62fac4958a232b6a58420b9c173186d0eb69a8961082e7305454f8c1f1872099c9318f71161e0c4411f8beb17f605ac24983c32b6e1e0c0a4814110e6240c3c7826d02e61a041d682bb05ae3b2c69d478f8292099c0a08873146a02ec85e43c398722a7c60f9263161e3dc45f5831117f6124c619816b047e099c04a80930786051c49b88732c76075a1e1ca9f1ee2498c587807b06222fec5f585930dfe25e45bc81992ee23024b0897291b921ef43e087b90f7e1b642f387dd10de1d0c3d688510f5e0f0ca118103189618042a9878e902f14043538ce884871c342748b390486235470b802d102e510c3498f57093e492cb17866d0c3e15e42d848178e1a2ce412188d5282237ec00e82c923c2205c16c42439c2e519471d889309d21c342f093a7005a2ce43208e170b620a849a882431e7e145414e820d28d65b9c9534e3b9672385c01684e90e1a38ec31e94652886488400d801d0922381c44388930b7a1454104820d02ae0fbc36e8a8306ee241c13e48938bc2224a6c5c5511b1538fe35293a28b0b4e9c2c285b09c7713a42f08b390e1a385c3258a3d0c3538d600c90bc9c4f4d440a84e15a972413a625c1a3066512a66378ab3194a2c7c2548c4a990709d470a4c579762221463f8b871906315c6348b190e0604bc8644e1991ba123a70bc5db09d2158c3654e15a6aa025a708c5a50f5d1c9675a87249c1b3f9ca3f853102522da4217893c9c133efc20190cc945318b43654001800228a22d8c0010b6137e60008df8910f000444349d180022742700c0011e090b2e00082ca95db00045764deb800239f26f4c0011c2128660008a1891c30004470468980021a224dec0011379213e000884e9bcb00046f24de1800239424a2c0011289377600091a89bb300048044dd380023d226e5c001231d36ee00091ee941700045054bd380022f4a57ec00115f92d1e0008b469b7300048814daf800243f26d1c0011b4505e600081789b5700047864da780023a026cec001203d36260008fae83cb00040f24d6b80023ef2459c001116534ee0008f0892a300044a84d05800238524e6c001139933f60008e5299b7000466d411f8002047a4d1c001134516f600085bc99d3000469d49c180022702516c0011459122e000848a939700044e5494d8002) (q (ReplayFast.packedGroup 6 0x125422294612c96059c51f44f5828e08ec9d3914912a64f2497088cd1bf201342c8806b06150d6697091490fb90016002835889b7001459a44d9800a1b3a17ac00505e9135e00292aa88bf00149d44453800a48d2226c005104d112e00293bc8823001441b43f3800a1d1a103c005040d0f56002871c8713001439842ff800a20f213cc6410c9217b20b2c70b1ce904ee03493d6822700140b2835510522094405871d265e228a057c9511651001600282791b9a04ea002c0051d920e2471b8ef91d0e113475783bf02260bfc7768461015d0bfe2268eaf02763f547dd8e0f021611bca4f41139df20e242268eaf077e38dc2a58e87022604ec17f8eed1faa3eec707810b02fe51b43a583f1038238ba17fc2ff1c1e112c6c694a507a90e860bf810f08ca51421c4cdb10226013477c8389000a04ec7648e3700da5b1c70782810eda1fd422f8eed2902120c7dd8fe7024a04a4217893d012d0e2609d8db128863aba17fc4692d6a21ea13cc0051d91081610293d6815f152401f83892d361f42056c0ad015e2742002c44d000a044c09d8eaf1dda09e4294855f0ab63c0477c8e37077230543eb87130fc61f1c5f594cd1db60ffc70f8ef284f3113475783a11b62135c1d08db104f21c4c3e387d70fc6044c0268411000a3bb42268eaf073213e427a84d905fe353c6a9849326a2375217fc13b0c3a044c17f8f010d823bcc01683f308de3b6c70780b31e3e04742f690a085ff04ec30e811317d60bfa1d0c13b089a3abc01f83bb07421c4c3e384531df21a4c1658f010a9e0e1c1ff8ef30d6e1af44674453889a3abc1d084530fb510462268eaf09b636c401f83bb07421f5c38987e30f8e104226dc2790e261f1c2268eaf09b6135e1dc84d684f311347578adf182a09e226dc3f1089a3abc26cd4cd1c6d0bfe76d83ff01663bcc25682ff1b69104608984fb09ee0fc41c385190a9e0f3478084111db5113609d856328ca044a002c113000a01549c1813a800b3abc002846108d2113426d83d4889b383c225c113027639bc77982d728b1001600287c70e261362002c13b09f613dc27c84db2d620f54226844b000a0034085851b0a3e18241c483a707720eec3ed87770a4a365c6d08dbd05ae26d2292ce0f02764efc16b8d8d1c41136e3fb87d509b3305460f84d784f63be213cce4f04f23be222fc4692d6110364a5814510e50fd69a8926c879f0b5c30f885e85070a0c6284113879e378c09d83f51c1e103422f8f0109b2136c0898e6f04a247f408d82d70cc6135c36a8ef90d1e16f434786b7115a008226dc45f1e02378c1e7840328da38da26ccde3079e117c780840302760fd470781131cde046c30f82d71c6e2fcc77c946d09af0efc9df8db08227378c22f8f01081a04ec26b810b02263bb4b9986d489af378c22f8f01081a04ec1fa8e0f079e153c71b825b0eda1b543fa84d71cb23bb226bc4f709f25aa222fc4d7081b3a742068ef3079e0de43698de309ee13d40e787e109b1103674e8ef31bc6073c1e784611dda0fd4707813b0c3a512c76483790da630d471b83cf1bc613ec27c8557299a35fc3e3800b2d710fd66f183cf008a13dc27a84db1e02100c1fa8ef308de30b46e143f589b63c0422f8ef9081a3b2409d83f51dda378c1e784030c3a0de427c84f51f76120c0928db5055e107c6b485110a2628b2206cde3079e01141dc840c88bf04ec1fa8eed1bc60f3c26d8f010806153c30e80450ab61adc35e88ad005a3a7420b81c92536117c72f85c11db5136e26d8ef90276149416544db879e0de46f184f709ea152426b86d31de611bc0e5961727d1135e360813a87eb378c1e7813b08d25ac43fd87cd10fa3c0436083cf08d25ac43fc881d06f2378c27b84f50da65acc77943cf9bc604ec1fa8eaf11aa158c26b84db1c1e3be4a2192211b6238dc00e83bd1d923eec776854d079e3bca2a6c46503960fc427b84f517f6136476d882108121ddc98c8f0089b704ecb768eae89af3abc6f184d7286a04ec26d85631e0236c429284fb09f209dc2cf8e4f0ace15dc02f8ec91c6e22fc1d345258d2604ea26dc5631885135e26b813b0dce3c0226bc6d51bc50fd626b8de302763abc70783f509b63bcc0e596ed09f613dc27a8bb51776366c5dc44db89b60f3e1f884071db60f3c3f38777082615321fac1c11bc604ec2928ef32dda0fc41fa881b104248c43bb8c390a9b2c3c780452589de136eb76813a89af04ec46a8eae88a71ddca5c8e3687eb13dc27a84da87ab1854089845285ff121435e8cda840b01a403388e2827704ec1ea8f071e02378c17f820507ea3bb426b8eaf08e6383c02981e92bfe31546f48db114da0fc471b8edb2d6e492463944d78276378c53882fe87eb119c2358eaf1c1e015420a81e906eb37a43ff420585fe04ec6f1820514e23aba102c2ff1e0e0f54780854d0276378c27b8e3700960dd477683f507161f1c9188beb1db6103c10243f586ea3bb426b83f51db6387c29c83f11b8d0dd602584f72d8a4b44a5183f10a4a3b6c1ba8e0e89af07040f48e0f0d5a139c73742ff87aa3c0477982ff0f4a3abc1ff84d70fc3207c3e688f51c6d1e9677982ff07aa3c0409d8de300aa47a41f8840b2d5a3b6a17fc3d51e023c1c09d8de308c611b42388eed1d5e383c71b82ff1b6231540cc81dd03c61bcc71c42ffac7e) (ReplayFast.packedGroup 6 0xb1e000822506820a6c01686bf0d721b042e28671189222ec3318b97073e156413b827b0bc63904a2a8609058e56c4b17944702a20d3c8f285ff143e31a47e48c868bff53cc80095ba844b1b041128b31189108962ee82250bae0cb2112c5e10bba0a5c6f5874902d6000401686bf0d721b042eb875105363d0c4e387e72aee40dc13a826d0bc60894a4e802d110a2a2c2ff8a1f131117fe44c90472bee5b6433d8b37085508966f5816b2c764b547ab8225110a262450f8cef167a291a22ac151203a0a163988c7e80030a140168b6b08aa128c000832928aa0a6c9fb8455050a00b45b585e10bba175c35f86b90d823b2c289849f07da48e46d189c10046539c2f68177141913b60668ae888ab0a6c14b8001065217842eb86c128aa4fdc8338b6925961154890902314aa33b452c84ad2e0911562eb85e116d2177401686bf0d721b04765823f092648e46d18ecf145a05ac0c888d108762b6c1718a42889f3a3c0428bac850b1afc35c88ad0ab2167c338802d0d82235c1cf86092286493483340018d7e1ae414280010bba175c01686bf0d721b04a2a95452bf61e84a40947f29c61d4423c89c10c1210cc22a93510a26124cab0901b203a450c890913b11021ff42274455a8aa551435c86bf0f4257eca4086c1050a1304251819920360b8c653428591ee09ec48186c1005a0e7c2f194550b0e17142f0814b0bfe125424884ed09e21064709845503b64b3c21682848bff1b04481814b0bc651542c384c10b8a24c4b7a94472b9610b400c802301ca4fdc2ff84ed092e29644f745ff8032008c0728e13092e253427884b1050913b61a7901d09da37042ff95349263515413d81da92071ae446b48f78d823334a2a95452aa257ea471c96f0d26296a45fc1c92df200443a548b78a4240021b8d16b06e24452450c1db1d61222e6c28d3729f20c545b28d03194921ee0258f348093012402394ee9047208c52083e92c42421c1114869a5222d8242fcaab18ee2f8cb8f8c7490ab3e0c96a483d91ae233a41bc2351dcd20be0238e1d011d209ea5a885690433e3c86191d0903f0494aa943bd877a40fa3f0d353103e1f8406391cc903f120c73447e1818e0e3c29391e900320ed4241916d018e58fc1c7852723d200641da848320764de4063838f0a4e47a400c83b50906425400d85290a8617147fa81c90f660c7c9d147dd8fc21f7240ec9d511ad04d639b874d0396101409a47af8f5e38f43bc91e9071e29ac258801d0a56552a40dc0ed020e4bdc9ce47ff9f5240bc20190408ff7154495147f98f320bfa3fbc6bb0a011d2601685270a621d223f3d55913d91d1e022803f00963c92398c7310e8e2bfa3f0ca21062a32e23eec9db19f51f6e0b0952a82cf4e9c0b388a08fab1adc35e8500870325d45838b0885e705841178089070104565d487d517861f6c08a8703151e08d41b287bd10de2f241798bb28fb72ea408a8311173a2e245d98bc9151e04545ba8593046a03b43c88ee704ba1d3c21547d784fe0a923eac11517521f5c18a87d516011f5e08a87d7178e58dc5d447d7975204542498b011766498c54747cd8e8259e208acba9022a2f245478931126a5024aeb87cd085504565e38bcb17922a3c5d98497160202245d482310e0e4ebc5ce8b8916ea17ac3e28115241209743df94c5267e0aec21547d5892a2f2c2498311178e2e745c4866d14462154aeb47cd8e822dd23d2c2372ebd1d1e0978b188e6304bc5c3471d88c6165a135c57104d51bce98a805709de314236ac1990da7019c03481e48b7f16fc3bf46cf916e57b4aeb8d2c8d5b48dca9f41758e024052057c3b32b1e05d405746ab8a021aac66d469fa5864182102c8f7040a3752347c3ff212d186601e915c81bb037402c4615a2e641cc7eb80df22cd164602385ae8a9b127c79f849880e7227c921406f80de01ca292c05304da05dc92588cd1265146692384a089ff1a7c196849e85931a4c1649701109d13de8bf886889eb190c25142d39efa3e5c7bd41e1929a24f402c41b1891234120d6c03d1b1505be1f3861f03c219240d882cf05a605bc0d694bb00f208ec4818b2b26a258bc24c41b18362314c0f0855b07ce187c128823b09ea046c50d8145016a24cc2b781f089eb0a544bb44e7830656da0f0c07926a2070430f825109ea130427386bd0d6e3adc325814b03ce13dc1f3908502f608ec80b84ff0182078406e82950de6111449e803501ce042c15e82750bbe12642f689c10cd2170c42e851b0a3236cc8d0451baa521d2cb1845199302249c9f1891a89ff415453a818289eb01e427a8eb703e513ee905967889eb01e430f84f50c9513e60768a5e89eb187c27a83e689e71ad435d81670a02178c36085c500f24d4414d81e70bc213ccb2d84ff23f608ec6d18a570652324c6488c6b2a3a22120b3c02d0d8201e430c829b0f3e13ccb2d88ca80f3059c01686b50c86191438589bd02ce00b435a86c10c7a190c38586f10dba2bf46ec829b03e613cc8fd91f7028a29f40cc807882cf059c0f783e682cf059c27c8a7507ce41540c1887689f31a2c1f3823b02ce0a74385819111c2568c71f850082cf00b431e86430e16059c0f481dd147a052c1f380d70a8225342c580710b09059e0b3827509ed059e0b384f7805a26941f341678e164a240168645009a0f9c06b823b2e5e)))) (q (q (ReplayFast.packedGroup 6 0x4bb43338dfc84c3249463b41e182ca3cac0b282892b7203b40e8818d009e015c029801b2e020a4c9d182610b8a22142bb8947085633bc2f586ff21a22e041888b8483a3063413b858702ca015c02981d106ba05240f08431052e28e2218c2611da61d245a2435d82a20d3c3a78a850702248487280ed020a1cec3a192a510b64afc30082d184fe1d520f0c1d1031a09dc0b2814903c24d543a486e10dd21bc433386f50ea10986b44829c83c3161cadc828903c209fc7698b4483c30784130822917090a265f18bdf1109098607681e1170a033463b87d3257d07861ae9233124907460b2818d04ee07840a8827703a21b849aa8a5283c3007c00d8019146a1d3c48441d19da6467c35488ad0ea106360278057003209f4367826f03a206340f081490926226463d41e18032007c00d81d102ca22d451d86cf03c210ac027827d04de015c0298037003e006c48193a31c9216846c58f4d20e225040ea41e183a2059445a804f04fa1b3c13795b129fe0e6cac2418d83a21b3c0b2812b003e006c00c818d116a35b451d81e12a7612720f0c1150856575c43f418d83a21b3c027827d04ba059402b8053003e007400c8149028a32447478be703c209842608225053a063413f828f2dde0b4418185650d7a49c42f182a70f2e20b4284426183c205140a481d1009e09f402b8260831b05140a4842b0319098663d8e3d2bee0e74a0b842a83c307440a48145009e015c27888b1148a31ea0e8c1d1028a098414486cf03a209840a4804f04fa015c029801f003a00643f3829d252a220c4af85c115ee2034b9b830305a2159435e9271086207823f3c16b028a0524027827d04de015c00f85dd044a175c81287e70c4a3e944e4428980ae014c00d8f6a84c31b3c0e8804f04fa09bc02b8053003e1c34130829d05420e3494a4261844a40946a041d1809e09f4367826f00ae014c00f834102a2240caf8829d06820544ad892e72529063609588dd03a206345c984d519450636095828904c20d8c3e0875f1726063497d80cd15a50d8e1b1933f1b0d0a2667b8bad182e253c56e41d191ba254c26781d125e62e120e8c289099e25d40d192f5217607424bacacf1806552467c495391ba2f645a4895312ea0a244f28cf492eb4bcc5d5495389a6575c5d548dd822a324443f88dd09a2322a46ed2f3192121fe6928d2f2a0233ca367c1650d9e254c02b804f003209f4139805310fe23724a9c01f0036006451a8a3b12532a141c0890912422bec44a83a490ff14cca758b452dde2bdc9f5829709e221fc52948dd809e09f400c82730b0214cc29894a12b1a059402b805300364e8c1c983cb1c7a3caa367c04f04fa006413985810a6614c4a50958d02ca015c029801d00361b3c9d1839311b21c3476583cb11ba3d644dd8f2a8d9f1c34354910882cb25d40b286ab8032013c13e82730cbe14c4ac6805300361c2c666839322121aa49d14165803e161c2cd859d12a605942e28297097e36bc0a589290bc613040bc90c10292217c13085fd106d059634686950d2616742cd867100ae014c01b801f0036059494a8cd30d9e5c4c35585ed0c1240020b2c9530d2625d400f89b502ca1a5434989f8936b013c02b8053251605142624953892e254c24b86930b3a26262cd88f791ee2e924bac97504ee1a4cb9794c50682054415f86c292eb25d44e1849712a525d6331870b0d2e013c13e826f00a6007c4ba93010c3e2e8c3cf829d0dba15f24bac6630e161a5c24d924b05ae254e1a08150804316f4010494b8f9a2f9a130c22b047208d41308145152524d61158235151124c62eb85dd0cb9245624b8150920756c43cf48f782f2451a459d591116520de9798ab9196620dc5f748af9e4244ea440c8810096010c7f048819eee41fa3a3c02d1f59063e3a38ebd1e9e00e47da413b831e04ea133c097115e099c08c81548fef03ec217812907691cc65818fb50082402a38cc11502a2287481346f3818a0452369c6630e311b3e94a88832e7237822e6c5cd01010f3e37983ce8d0f158c343917f05b117fea2194350bfe1b7c02892210a52149c8988a108bff2454a2182e3286a2624442439791c20a7215bc2b710ad00363cd921105ce0e5c00691e28bef4dcc15444b189064b1c258944b0a6653dca248071129a0792223c67b2a1d0e7e2bb94f687271ad43fb42c78096111a161c16b29c905e60bc85dd0bae000414d82250bc200b435f86b90d82171416182e3162619c45b5865d115a09ec45e89450efe2f4c869803b0c1217fc21682c6858705e40008341053608942f0802d293a0b0c5b5851715f6242454280cd2a5d0b0ea4e817900020d041a782970bba175c14d82250bc200b435f86b90d82161c45688cf04f625143bf86710bc617dc30481510586384cb0380370bfe511c2168491058e10ac36742c7942e4004631919c82f317742eb800106820a6c11285e1005a1afc35c86c10982171419489f5287e53ec338897905c60e4c16d88ad128a1dfcaed85e30c1200dc7058a4f1d96144c2488179142e400480942258d7e1ae436082c71bd60e7c112827d2b621b943a84225873e0894360802d29ce3f2c36982e2873f08941638001068217842e288b5176256f41cf807b110a435486c85930c024a447c8439f844a00041638bb12b7a37ac7d3827d01da0974442879121a9) (ReplayFast.packedGroup 6 0x5160348e3d035205ec0cc96312a521cc45968775075224543a68737028a0b344b6809f03a23714937896f03925be48f89277026d07460e88914859b05140348e3d03520664b189529165a1dd43a689150e62024c0cd819302f625ec5a38dc503a3247c4b741459c7a06a413a8093012a066c97681450d3a38f40d48275012a066c0169355028a1ba40698342835338f4aa28275035222146368b1303a256f47d395151e6658bc63841a99c7a06a4a949545075209543b6878512da09d4a7390a90ce20394262896f0b1a0b346e294c512150b361669467189116364b6831f1e8a4b14b3683b9a37e46ac1dc918c898b01a414e81a98b1a0a3c13f8e3d29ce485c034807b04ea0a5caa29529210a257c12a8771109613142db84dd006226b412084a30352284c33888b71c5916de5f38aaf18d6324c95f93730f8913164af8ac7083e1314a6288b48b1b38f4a738069052620342d085b7252a24544fe93452a510996a6a876d110a484449291b3218a164c2c68c7706220992492c1f721960ee485f491580d225fa47ec5e90e0a4f4a369cef7237d039686590bf1dca4312034c8fd2c6238f4056804d005a01a40bd95290752509c3b8884b05360a544fe896d012600d4085851b038203921c1c5a9146501a636988fd05c6191447e86d31c7a0b8c16c861f2c6254a4a13876d0f0a0a544b6804d012e01a48549545018200b403d8915150a248416a881902060c7c39d92c50fd24cdc1c1917f125e4284b6c849e922b38f402680ad005a275c24f46d39c7a013404b806700d601a4aa288fd2c6202b403d95290752509c14d82950ee61dc44fe896d0f56212c36981d116262214ade8fa705ca499479983168da703043699605137e040c904882b2cf2294438780e512a23f8a072c0e507e23b3247ece3d11835b1c0cc88c0829b5b1c0cc814c91f719ec404919491f35c546c694272065146e1d4851a91e717742eb87e705c20c8a29dc53b0fd521f68ca8ff506f621f245bc8812a5227f445b92b883b354a41d4896d03b225fa46ec4832d7a51220dbc2230df606da460c02521d60812167c3cb059d22b61d783b10a665af243fc5772d1121a62ba9688903f152ca2847bb82361eec09f81548d5b030403d86ac8ff74b6cb1546d78d8a0004363466793be05ca2c5d6ed26a614b22a0c87927720aa20d5c1ab040620ea273cae10dae1f6a206c13f13490df62d688d684274d4409f8a7520aa139c63a410181ce040482a41df8bd61e5442892bf05a2577a0d9c61f1bf106be65893a2827f04fc0b3c14b005a01e466689311255051e5a985dd0ac904fe0cc813e828b024c13a8c8325da199c6f2413f82ce04fc0a2814726a200b48ad849904da1c846e9840d18a61fba0b3c14b04fa4d4424c85412942084c10a81df0366059cafe9433035e1b2a109d4a1032208ec016894d11e623042c585270a6214cc05b8f75269e4b7a0d7c213030606bc0d989e9027e051c40f84590a66125424196890ff6171420e84371c7a0df23fdcccb097210ea0d4d72f035118fe08590a902f651422c8c67b21390f0e1e18a228a070ff43fd446388c616420b4c1690c7d1236123850282430484246473192921cc20b7c4f302dd186602586188fa7086c3e9475987e23daa266c4cd0eb12056016881490bb00b47af481d8e164ab23f3c5dd1b5d1f760298de88fa7082c6dd4755903a27cc46b430585760c123a8c707046a335a246c48d138a4c1230dc61b0ba919ae6348aad25d232121cdd4ff0cd6199c1cd43c38cd60f0a393c17301da21a4a1740ff80f603fa379c8b5022a0544379425f91f62c6c12f85ab8c8a2e942ee898912f1097e58d8a8107ce2d742d5872708561d3c12f8b0c8e4f1c9c2d5832916ae0f9c08a82a116b2132c0d28a8116ba2d0438393411ba21ee406092a5053a09fc95f8b0c8b572d7c1f3811516822d743a88b3b0b565ca23a8cb5d15022d7c58d8b410e9e24247b8474fab625614a7f866b07351c9e5ad8a8107ce2d045ae88f911fa575c21587cd161916ae3df885116ba597c586425f8bd603b45a0823506a22d7c38188f911fa2424597852f27ce504c1b084db0f821ee404f85ab00724a9443c825f011e1c54393816314c2081a37ac06128391bce50e901c8d9f51d499896ed2c7e1f841c791e90a560074367870b23d64b4c3bc46cf85c631ea1dec3bd20691aae0f986f28c0315542a891da83c302b4ae740219eba42fa00fc05300ae059400c801b003a07843008749003e0082344ce05220100860cb85e1084a107c2718021157a1262010d24b161638ac6df885c803f18043a4816500ae014c00f86632e5e4c0413b8c490c3e1764385841f003e0082300c6010d121aac79546898c0207842c38689122a2ab46438be52e3e3212344cf2b0c03059402780570c02161c34495b9051209842f58ded282a3d6a344c057009e18042ce859b02ca014c00f85e10e16107c3448b4a8c032f1413e443181da06221afc74126350626b8f96790b0e2094952818904f90d762f5873b0e864a9442d8e910c0a097434d416582ca07860a2834083a331dc5f08b2482cb0594095801f003600640e881e1146a0d3c1ae8909150a0e040438afb21ca1f7407684d5020a068c1af435d831a09dcb1781650032007c00d81e1146a127a0f0c1d1031a09dc0a881e126aa)) (q (ReplayFast.packedGroup 6 0x394b18809b150a26fc33891792e9e0c8c20b89830c8e556430481d91c59026e0a78e3d2a5203541aa813907e201ec0e8815f045e2454491809d0136062a0e8c147210a04e4a9483f10e9600444918914838738f40a3908502f654a40cc9631005a00c409c93c30212042c3a5814f92de072448a41478bc204e206ac1390bc20352072c6d52d8d0356aa28e3d2a52421412a87730f560354959814f063605ec854814700d204e439896312a52421412a87750f9e1db49088031083e0f5c1f889fd004203944358edf08d2265c71691a7235d053e71e8069027203549599631028e54a4aa2908504aa1dcc3d5876d242200c420f83d9029e4f0c016867103ae070c0e8826483af19c413090d525da042416293a281ab38f40a381392a52551484282550ee61eac3b692110062053c9e1802d00f603540bd810906360c5c0eb81c317fe069ca0a8cea8387164c79991b304d6432a06ace3d028e01a409c84252a8a1304018814f005a01ec85480d503860e0449080ed107613a41d241c39c7a051c03481392a52421412a8773108e1db49088031083e0f64016867122f25d3c8508323082e013c32386092c62260c71686290c6e279c4cb8fd881ab58bc06a414f9c7a09d40348139029e10942608031278600b471e95452a52421412a87750ee61d343d581c315962a5c2f581eb02f60664084831b2c621cc4085859302664874a0a8ac883d738f40348139029e5514a9481c3154e421412a8773108e00c420f83d907e200b48548a7b150a2afc8bc974f21420c8c20b804f0c8e1824b1889831c5a18a40ecc63725f253f447d41c39c7a04e401893c3005a58bc0e181d70212035624f80d522f259f20e1ce3d00d204e40a784252c5e54a4aa2908504aa1dcc3d584c10062107c1eb93c3005a2a5455592b3156e2aec55a85eb2c621c1c0e1817b25da042418d863f058a0d4c55441c3ac5e42a4ade80d5298a086c21d87eb28ce126c27583e0829f04e41f88069052e07620a3c2751c7904e60a3896f052e04e471e95290062109c48a83a912da096c04f876d124648c40e0930f08560ee47a28a192e1d051e09c8e3d2a5209d4018842700f6421412a876d0ee248c448a89fd1cfe0ee450c81c3029e58bc0f5814722b6126a0f5c1c313fa01a471e88812a52551484282550ee2212c3b987ab027201ec0f582131852495433e80ed0f8a168c2fb4213806238f4aa295290272421412a87730f56070c0f587750f9e01a444089fd0eda484413a802110d601ec3b88915029e109c9188e7f07722864016821304be0c6c0848f3303ae2f9a109ce3d04ea58bc010952902f6498c24f80e501aa53144cb813b08b646bc234963083d734b4609831903a3499418b41c3827207ac0e181d11a5907ae71e8031084e2454a949545210a09543b6923113fa39fc1dc8a19027201a401681d915ae2abc37b8af7061e0b04084825e83a304e403481c303a208a411b822f022a084c12f41d18272070c60980ed0bd638f4635807b0f52257469741c386aa38f40188427122a54a4aa2908504aa1db491889fd1cfe0ee450c806911021dd43a6813904ea00b403d8311061e08d4072825f05ce0bb40cd819902123714b18810b023e04cc07381c30317041c90483f2829f33145618cdd17f21f1439d92a516aa4afa0a3c02d155e2b0c0eb962f0212062c331870f22f25d3c6dc8cda827301a471e8139252a220c50c84b31c7a051c8549529210a09543b787170eea1f3c3b692110e2601a4b888275153e15ac4419295048a00c4213891513fa100c8c1802106d601941d382e508f2053c24f952904aa1dcc4238031005a19c431a84a91c5a45e41bb414f88f2127c633867110fa16542218d9e828f38f4a94908504aa1dd43a68069252a2864016817b0332025404996310e6200d4085863f02660dec0348f54827338f4a94803100d200b44b781d1028e05ec0cc8095012658c43988b2d144a1dd449e874d10e6042c09c813306f607247f04147805a00c40e88e3d04ea053c0a3962f093e1c3c3318dcb0d2d051e016803103a2053c0348e3d29ce09d4aa290a903d65c3c65a84371b96051a21bd0e5122907ae0e890631f5a10dc21a81290d82063410d86f10a760b8c9be41d18a5214e42da8dda829f38f413a8ed704661714aa28031005a053c2f185f50a7643da0a7ce3d215255140188069005a10ec8508215041a06340f588f312510516260927d17ee28642624031aa5201a471e81d1052e25bc4af908504aa1dd439b8881122a00c42e983b928fa07040e482cd2c6100c671e806903a20a5c48a8145110254a484282550ee61ed43ba873712be25bcaa28275005a23fc26e841f143220345639217141200c418f82c1029e24f4171963109460724b7c86710c8e0d1c005801101ca159c749851a83a338f4aa28275028a54a403483a9122a09543b6921103a237142c685b713fa2a7c20182e7004116de16c82db2d8e1b0401184c48b1b54a41d482550eea1cdc4b6891500d2220471e945f03820b64166c1990a2d07460a29529075209543ba8737122a25b404f8069110238f44b7829d03a2539c16696312d8e1b542628eb9132913161f88f68859b04acb7c82e307e21b047b441d192de09543ba87370e9a24544b6809f1c7a09d40bd81992c620724b7c91f1026e0dec0d4c8e92329) (q (ReplayFast.packedGroup 6 0x58d45e78bcd152224ec3e642cb96de2dec5b88b7d23222dfa0ddc6930c3a2fcc373802d004e06ec9d3842501b6038432c829512020b620ddc02d059102d6373802d004e0b2420d40498092402a013c14b1b521a4c46582cb0ae614dcb808533109e15e46e6855b016a09ec01385d3252e0a72013c3f30d4e545c25e84b722ae128c10a81bb25ca009c51a43f3adda0edc45891b11f1e465c1dd8d54876f4e8438685150a9a082c7ba8e0328660b6205acda90d26232c16585730a6e5c04299884f0af237342ad827b076e4e84150870d119e02d44369062816b38fc05a829c876f12642518b99150603e451a8904874f57cc04743a586060b621c0cedd255228e2199d1ff1f250b767bc817f205d07ae2f581df8dfe181207fc4731de900ce0b38ca31a6a020407f8d0d15e62f54b9487b90f5a1f043af81a31bae1c2c3228033042619140d185e12c82255c260869925f60b741994033a84a1304b6e8032834f03040ef40ff805a03fc651418ba4da05a204dc4d327c5020669b809b0702020204dcaf501363604384818b0f8220b4a02418b81020e9c0d38bd715ea00b4b2e83451a1e329407fcba50c8a0edc2eb89430efd026e0408497074d020665280ff1b0a1c0c21e87bd10de02046bc93f90c5a194434285870f46026c0d38bd7074a07ac9e340ff81364dec221409b813636140d3802d04621c2c32281c50dad026e1a8843d0f7a1f043d1809a810302046c2843d0f7a1e8c3e083f306a2026e5b28af5034e2f5c1148231086203fc673815f0316081a040c3f3034e1984385823101022e94322859b01350fce24a83f28887125c6c043f39b0a10f43e0882d0e060fcca028af4887b069c38d8bd6834f4d446c08d37034e4dea16ec2ad05b90e9e1d38ca4886f08dc6c99275130908c60a89535203903fe69b817306ae00b457a823501da03fc5b285ab1b0a0c546f387c107ce2f5c21b8231040d0d5665b917e81ff1d2469b8af5046a00b41e189031a1e2e946c283a70e06379c3e0875f06aa05cc5eb80ff086e0d1413b911920be4d5479393a70982509221bc19f0346548c68742319b0a0c54118820303fe05846bc962f2a7619b412e81731a1e0d14ad687b9254a112c36c82aa8317062c57a4431834606946878d7d0d665bbc3948ce687e7124c6c043a5874a339a1dcc02d076f25e44ae43a7834e2f5c6c2888b29f20c543818b65074b2bd40b980ff81da55543a48235005a0f0c3cf8d0f068a068cb2e87c10f721d7c3a192a50f5a03fc6b883a504ba0a94155827f0db20a7422580c1274e13041db43a58e924d54b1792ed11d609f440a82ad28fe1abc9398d7c81ff03b445392f104fe097414e827d018203fa1d1c13f25a90e064c88b65062a361465286452b621b0a0d3cd3715ea00b40b9838113224d442068d8100f6069a1c0c02d06820d569a8840d04ea456a1a9c6eb085a3b544c74323a13247648e5846323a1037609f89370306037218ccb93171a130c5c842f5890622b2125c24504964172162c06d1bb909962ae9648841f2d3c0e2c6a50d463d820c2c13f047605a443b80950e690446385893f12cd032e3838265061e04443df965d02c208d41a880ed07e60c94065411181da1c1c904879510a22d843e28e91285e0be42e4820e819709941628111100e1cfc065411184ca1c1c3a9880b019648243a187bf10b60614b2e40cb86a208d40768161058a0f5405292a51d221fa4124830f16c24e143e280cb00fa07149ee87810efa483c14592c50a464cdc00b83a3022211f20e2c6570ae212020c2c351046a03b40b08265058a0f5405292a51d220c3c383942f05f2496c3c587870f6a1dec1a58767038a0612162c7070e761ee442993852cba50bc066826b8f3a5172132c0ed0e0e17ac11a852f276e4f9c1b09413005e1ef43dc85c901121e8c9528e910ad6083c2cc93c7107e0bd446242139a86322c0b9821304ca4d446b28d670b26349457582350bd63b9c017842b0e9e3362132c213092e097c6458d2515d602246b2870702e61c9cb4285c50b0e2572109caeb1ac6084c12f8d250112069c0b942139aca358c57582131ace164cb8f8172842734946b28d6315d608dca8d95d7042601e4ada8c8a842728bc518842b0e8205ca0f5c2ad05b502d605a80bd08790746769887f1bb5070e3f196a0836b58bc0da93550616126c24f820b0f1906d637086630a99062e0768172810f084c672818b29f233640438d391366084c6729351173e08a40b981eb01da17ac03d87a919a1021e1098ce5010e01ec0c581d0810f084c672818b29f226cc1098ce526a22e7c1148cd91f221cec90492a50f7e5ca499f81c31eb253e404389b3005a1aa4b07817303a2042407685eb055209fc0da4213842653e44d98cd100f608dc0b980ed0bd6041c3d492091a7220ac158410189820402109c9b329f210c40b941d1936605cc0768cd90426339413294f90e0a0742132c087136600b47ac80cd1e722e7a109ccd929f207ae4d99351173e0334114817301da04141ae86ff0e0e34e20ecc35d2709075e38380ed03a30d74bbe41c39a220c4465f418ba82a021a0a7d2a5136e0aa206ac8cd072d0276295853311ed026e0bc8d4080d34bec95092fe806338f40168069006204e41f880d505ca551413a9529028e107c212908507b209543b988470386) (ReplayFast.packedGroup 6 0x1db49088295007a161c7558277224242fc010801314663c9c28e929527ba20341888f88802748442aa80150bd6004c27583c10c1616942464021a33a466c83f8555110a4004ae082db0a4246546c5917f252a12b4441401380be00f42aa8013283a4004691851f1d25005602f803d0aaa1c7c0fb82630a3e15b4319831307820d6a009c5eb03d6214c95282a7257e1ce2008c003052e437a001d1550006466c13f907f005a00448ce8555002646644e99715249a35243b7851f0c1a440438b8599232a00c44748f991202160c4814013a0fe00448ce827f00260054442827705b6493430681a8802b0044001919b005a004c107919d20fe1ae413d8deb1ef200f4800860906f9004e001919b0ce2004c6f59196802741fc008919d0aaa000c8cd91210ce209dc12a87730f6a1db4908829b10fe3f8401081cf06220d32008c003233600447f0801320fe009c8cc97150ee61ed4360834b039e465a009c0111fc2027c440907f0006466c890802723325c543b987b50eea1cdc3b69211005a0c7c19091010c3e52ec8178f552df2004c52b85d50d761ad43d0834d0dca06dc18880208027000c360919a8023000c14d919a800741fc2d48015006a00447bc9155002601ac8ce802723325c543d8876d0f0a0a2c00180991b160d2c1f881c12b9d01ae2d4855100d61e1414580030132095c3b987710f6a212c1a592b9038204da035c76d00e9004e00a907f0aa23f844408f148023455483f8015007a154489082570eda1e14962918d00d616a414385eb0516028c04c801300161dcc3da879b24221c4c01a80a51fc2014c75588db0022440408d8181030e147c13490bf027a0aac8bd92a51072460a0c3d07f007a154412b876d2422014c12287690566466401381868567478c2b490bf22f6460a0c0c2e523fa061a008c28b01460044005828717ea0acc0c082eb0c261fe41554187a0fe00f42a882570ee2212c3b987b5233a4ae41a583f103820dca09bc3f126bd029683f803d002a154478a406ba0fe00f41c14035802a16a483f8551205e011c01a8f7922420b7412b876d0eea1dcc3b887850e9a1cb43d5884b28ba0a2c143800b002203c40528e77011604cc11484d9020a1cec3a192a510b6172cb2f8e9105da0c6a01ad07f205e011c00a85a90aa2448412b876d0f0a517414592c51fc2002c0088099231a00d4013919922aa40bc03581c1039a1314b61406ba0fe40bc02382570ee61ed43b692110e960d1c28d830f23c642fa01ac02d009a41fc817804704ae1db43cd9211233a04dca7091952202049c01a806d00d6008406bc2e505c649ba00ad07f0aa20c7c29b801501ae04dc8ca82e324f104de83f919d205e215c3b9884709ba448206bc015233a41fc8908537063e16a42a882451d56046c06b947105aa3fa43049155064e01d4926876d0ee2212c291969881af14dc1688fe100a6005418f85a9026e37f40c380d7242904de8ce907f00ea1dc44258773108e014c12885c525720fc409b81e9232e01ccb6f80b3232a275c1ef413780a6467483f87dd026e56ac8cb96df232904de0f480530fba581a00ad12120fe14dc18f94bb205e009c8cc861f05a23f8414087730ee21eac4259155002a07041a2889b07e204dc18b82e51c8904de0bd8dd505b9005629b831f297640bc013919920fe0a043ba874d0aa2005409b95410a36380c8ca40158a6e0c7ca5d902f05a23f8483f85510a7600542328571232d0056013919920fe14dc18f94bb205e16a40238a330bf217ec2a89155064e0a043b987ab0eda18b41568eab232a51c470182e50a361d2c18d80150cee162420886171e5115c6817907f23e205ec57682dc8a7741fc29b831f297640bc013919905021dc442583f1113514de880832122a9148e87684ea85a30304168451b84ea0b72275c6750cf219ec22944dd90e2202416e827b13a513162079196836f460c8cc80312a1d048629b8533024206da25ed629096f000450a447d873a09f21e6c4a5079911ae8ec91cb08d640fa225c323207d110e16086a92c1e042221ec6a9004e09f412e82a704fe5822218c927019a2e6c5d343f3a21200d4028827c87bf4eb422d82da87bb2e1457c830f17010f5e0f482d883b31c1c07681d8876f224c7d84207840e1e5c74840bd817a0a721b8c6a72de10c3652e80b32c510b2e36e853c829f03b41868361029e1ee2164cb23025e2e4a0efcfcd0392444a0ddd1331f9a450477b906682eb0dc480e4027a3c21b9c0138693054200b41648da90af25c046e6855b076d052e2f481de804f36a42ba80271b9a5b4205ac7490945009e6e686e7005a009c1f886930ab618b42c3861d0fa6052c0dd946f1d6e4b7c9d6811d18aa02d4b77924b09c61a9c1ef83dd05420f5c1e284250bde1b2420b80c110261bf445080e705960fcc21881750622194c69889e315b105d6562817519c110c66998d751ae630c40eb8af087e7021421e83f31abe34fc68a8345128d0fce21e83f3086110f62f4929f269910c661e817515450fce09e939d0be21fb43f987e910de1d14429867f020a18141778aca85970b2c1f9939d0be21fa44298605175e2f741888ba087e72f345e88175152106ee2ad8693029618745f986e7005a009c0dd93832cde090cb8082c909fe006c14e868708424e8c13f83d7078a031413b89130596))))) (q (q (q (ReplayFast.packedGroup 6 0x125c0ae80190036007401b805700aa0144482819d092a3e0c01a80cf03761b7c16f923b0876029463f8aad1902321c6428c4718fa2e1c62f82292a3603bc47e88d1078a044a052c17b014a022c33888211152155412b8773108e1c74a8c82b9199906ee9808905019e125470381bb247610ea0ddc3772dda1a2c972808b2e9624441c98420819f1bac371802d07e500d60ae805700a212544828019023e00b42ae9447004e51d406780352a9a234456d40358116057402b811f00a251d424a92e5120a01540168573006a4a6421040358ae61baca3a868d004e1574204837d121e00d20aed317011644c49c1881c823f056c0dd808b023e1584a1a881c823f022c016819d25ca047c0f680d92eb5047e48287830116125422d92e5038a047c0dd86710385047e08f81bb0116125c45885e102b9071625d94170c4e37e20e1d03d23aa425c8e48555056d06ee30f9443033a1914161415dacee1e0c98140d1819a2e1a045ca71092a51540459317286a51bca3a8019120a101c85e80d116860a72068c08b019f009c46b80a1805a0712045c4950116033c050890501a206ec21d84070fc103463f596ed2706101c71a40cfa8861fac0ae40a1adb658fc46a8527080e1facb26408ba8aa12545388671230a02847fc80cf0116092a050ca7106f251540218f4b092a46140bd86710142426c8448fb90a8a48b40458f52814329c41bc80431e96152c24a918502f619c40688feb245a543c797944301410346538837900863d2c2a58495230a51540bd86710116092c06881c28497101c10b80c7215d022ea21808a838746d49168f9281a33d2c0688ef72a1e46aa067cff9019e475a050c4950fd602840ae81bb080e085c3f08778837710e4b26918b120905769988395080e593a050d455092a29c41bc817b0ce246140218f4b02ba4cc41ca84070a86022c7d48ff91ff63ee47f58ffd1fde215c5328569048a0dac2d3876d1fea1da422d860f1f89022e1ca852b0a864cc420383f114e20de4a2a80431e9612548c2817b0ce2022c84c900d2136422484e908f0ad229941b580a10b4e425422d8457049627ec25281c31065022e1ca852b0a86066c538837928aa010c7a5849502f619c4045904123b629948e692d32a7a268a045c379008629c47a59455072a150c9988407092a05ec3388ef7037640e48df91c314ca46ec22d808b2209057624a91850dbe515453894bd0f5e101c068415b86f2010a00bc15b02ba005a168ccf11a020c4465d42c9946e409a15cc6e1090a273215ad21b244903fe07f95ba8567411c2399076855758bc22d93d525a50a1e001846108da1bbc8e7944b2b750a0e82091cd08c6474a131c0032136464c82b9250849f46bc23391b68423000cb148ea6841f43cc2018fc083ef0b2465141eb8e16175c2ee802d1b9625a20dbc5dd2be106a640487fd08a10496625845c801f231c00781250661061e08e8bc08303022421b415380ae0f3a037c191032e23840378654827b581c0a84137827e0d0206fc5450fca28ca021c00311aa015cb1f83f12db614ac2a1913128de04dc20a840701be010c09e8fb92132423c2d380a1257221244269231108e0f4c25292df212a495cae0413d8006235402b8137226258fc20a804307e2101c06f96db0a8651bc03a87711096174429085a7249a46fc33d91328087235402b91312c7e10541f8840701be5b6c295854328de426c8eb82550eda1c4c0728f930086088484f91b508f2514a021d46f228226c4926860d1fea493402185210c1a362c8e640dfa3b63ff48e180df213904de4f488d50d95034645487b71dee3bc48df40cf8da64262052cf95236e427462691d8814715742bc859e8133151484d408b8c1e19ec800403591a218aa00fd3a70611000e8908035003e0fc400190df052a004494a88831f464654406831f15ee466c83f8fe126321dcc3da884722aa004c1a581c101160634628408b80260ea48ce89d32b8101ae0b28152806b007c00190df052a004494a880d063e41fc8aa8013075240bc7aa87b2803f000c86f8295002200d420f880d233641fc7f093190ee2212c2e793450a421694212831f011601ac7aa902f0146070404c919d18a20b5c0a8801f2241028e008919b002646642fc831f20fe000c86f82951fc24c643b987b50eda1e6c440915507524404b778e05056a0d248ca84db286635248ce408b8022466c83f800321be0a547f093450a424c643b8884b0b9e1dd439b876d0f362204009919901a2084406781c11eaa002c81780a301160ae488040a38006437c14a8f55205e07044408013075241fc0278099233a3964628868923290266008919b20fe000c86f82951fc2004c8cc8cc12241022e008919b20fe000c86f82951fc24c643ba872d1102004c8cc8f792d3e022c2c9817b02a20b5c926919c806b000c86f8295006a4634406831f00d63d548178af72242046c00190df0b820a547f080112336004c8cc824f20fe05946608e7105064672035c011233641fc00190df052a3f8498c87730f6a0d2c8aa40358022466c83f800321be0a5444081fc80430ce416d4013804e467483f80130ce2000c86f8297052a466c7f08881200214843069345232a0fc494a8fa31105004e13d8012802b3e241674013a0fe009c8ce8f790022466c00190df22aa4af43b987b5108e) (ReplayFast.packedGroup 6 0x28c0138ff9289a3fac9fd83f1204609d4a7382c70d2209442549755036a58bc715821b075a0b12163c49f2c5e021a128c0a9004e0ee2110c0a3004e3fe47dc876f0e2e51347f5806d0eea1f3c13a8fbf06ce0decb63810d81463ea4089846f08d21a447fb8ff52902120c15787a08153023413d8ff91f9a3ee4006c0a31ffa154c02582591dca1db43b98feb108e085c1ce84831f7e003422d8fc4811b05ec7978fcd02fe3ea40468ff91e5e3ee405188f11dca3fac0548ff708da11841768ffc81533fe405183792a5e3cbc7dc8fd7007e555c7df8ee51fd601dc9cc85670a3a23c4a3683f1005a155c0548ff50da21b0494a810d110a0b5c7e287651c0a391c7e0410d8d161a441d985bd085e10b4323837711ce0eb2054c3f1005a3f5482d944b1f0a0b6c29c852b25260b84442408d9f723f340518557004e3ff46398773108e04340468fc5042e416c7f583bb204611b40548ff6842f3ff405183791fea1b442cb40a984a21a547dc80271ffa31cc3b8884b0ee6211c05183790c52416cba08c370b5a3fac20f80a9252a0eec63d408d804e3ff46398773108e028c2ab83791bbe0232086cfcd1f72009c7fe8c730ee6211c051855706f2377c0868fc5011b50e423686d11fee12c47f5808d038709dc7df410d9f72009c7fe8c730ee6211c051810d1fee11b431a410d804e3ff47dc8c730ee6211c3b8884b110a02a412880a3058e3fd4314970508b616b425784850a02144425140a99f72028c7fd82c70c6a264c7fa846d1fde5c142568ff68147010c7f08fa90146009ca218ff91e5e3ee42a580a91fd61edc0308e771f9902a67e68fa901463f849c1801d1f763fd408787e107e202a47fd80271ff23ee42a594431e5e0a041d083050eda3fdc005805f24620bfc7df8fef2d26169c1e840a9917a3f82051cfb91ffa3f842aa80a31fea02a4a378fa91e963b4206bc0570f7502a67fc8ffd061e070c0218fa881473ff47f080a31ff20c3c0e18fa904423fac2b48ffd1ff20c3c4b1884281473f847fe946f28ea4c5c7d4801910ae51243b687731fd61c4c42380a908b645fc23c80d701463efc935832108e2138c7fb40d79fc251bc7fe8fa910ae1db43b98847015250d479787ab0ce23f340bf80d7063502a6a1a8f2f262e0064a248feb00c20dac3cd801b089251bc7a58fa90aaa09147e288bd021a183ca708ffb0e22222418f8ff7042e3fbc2d380a9091a3f047df80a32b461a5431085be86433ff47f088bd1fc20c3c7fc947507e21bb47fd430f80863ea442b876d0fea3f8485a87750e9a15543b9884707923fd42c3830f0662120c3db83210ac23fea198c8570ee6211c2aa845b1f8a515c78d943886430c3c2c38fe10f6e4cc41f886ec861f161c0218fa910ae1db43fa8fe1216a1dd43a685550ee6211c1e48ff5048a11c47fb821728aa3fbc7fd836d0b4e0c843db9735061d0c861ce84831f7e116c2b593951f890c3e0218fa91fc211c47fb94551ff6215c3b687f5216a1dd43a685550ee6211c1e48ff5042e07f47f741c3a16a161c0e18ffd1fc242d412c8773108e1dd43a6876d0fea152c2c383c91fea338c23e43059f9a3f841828563216a152c2c3807b1cee1edc9c1838f003a0fc47dd8ff508ca3fdc20384131fde07f47fd43059fc20c14a218f2e860b009c7fc949f1f990bfe20396ec85db3f547fa42eb990e0bac0b38bbd22ca0d1467f832915810bae6ad82eb02ce2ef2175c70915ce033426982eb27c50b7eacc8ae7019a0b7c1a28c8719fe0f0c0c4836105d703b461142dfab322b9c066936118450b4638686d6858703344dc422b84561d8a14cc3051a75007e16b801e820314144c08189127230445f295d7153a05ac14c813f0746060c327807b02010a666088b73068a1d3c60241a79e6e0ed42bf9354831306244fa8f2b034e07145cd41d785c605bc16c41a7853227d44938189046a3cac161898112364bcc98e834510560b44af482b705be069c0eb42c383820b0c14c818913ea249c79584e91ea210c4af495992bce0b4415b81d905bd0b0e0c489f51e56193c5cd8299124e0bac7a882c32bd2246c44a82de858727d4795864f1ea210c40c48b9b124e57a4acc95e705a20b7c16193a085d727d4a0a818913ea3cac3278b9b0532249c11a898112364bcc98e8345104a590416892a52bd20adc16f85eb08790a660c48f2b13ea130414c864f17350a6617582991ea10bae26a808685330bac14c891a85d750544fa42df93ba30920c4c18918210a6626880868313348479589f50312071609f81c505c506264fa8189053233c20c4c9271a461bfc5d382c30312021a0e2c1850c9e05bc1eb4189924e03b42f58d230dfe330c3298f9b038a2e9c0d182dd0d423474150891b09a2225c03d818885bb03b417f84d70f320bb443c42999a4600b47958d210dfe330c49382b7081a2e9c60885eb05860a6421e80870f261e5c405882d14de347c24982a11a3612ac68e42c38b8a5cac1944299982227fc50086cb238e130414c42b7805a034c221901085330d7c48d424b8bc24d4c3738031065107b609f8854838b08a411a8ba683873f347f58ff91f72111c7fe41bb9f0e46e41df829882bb388c02183bd1e79047e28084890589044e47a8fa9093e11a42418ff4819f492c4f584a0814b0b6c46a82d8806b065c08f93010116)) (q (ReplayFast.packedGroup 6 0x12dc16f80b50d721afc6f5883d0bc600cc1bd809d2bba086457240b58bae009c2c393530022003420084b9021e10142cd857723620eec05a8430849f4d4c008800d008a093c16f81150646000489e81cf22250c8e16f8297004e059419186091da61a8c3388b4f218210ac8ba900120e50c8e19482df0bae0a5c13b935307420e0c2bb8519128e1d242158a530d520caa127c27d26a60a5c16f8329027257dc2c194a1085640dc1d04201ad2609f207fd1a504024f8a009c0ff0025091e12783bb1df508cea37804327f653ca019c5c5010200cc747950a83ef08cc1f081f71b82199c28487091056575c9bd84f92412072477787c4843f55943588346835302a4001410f9f1e09ec8e840a784f6121204cc09908961214250848c8133317c25580a7212e427484a90990a8e20241b7860d021e2184433886303521d343e78717094a129c477908f001a364484d8275209a091c2b585950ed2171c2d0821f01324a0a053c4ab0646152c2558c5f014e011c82582588957317c80e9043207e40ec41a900c890b121484c44a18896152c053867b2276118c89e40a7a39e475405381cd22e912362d9901c890b1644833447f86ae03b41c4447da52a36d4441441196d210dc4a642cba5064aa42988529196210441654461846a2a4a21cca3d0871053e2f5814e809321ec30c804888af000c74589c8867323c4947402d805a0ce216fc02d05bd033e01680ce859700b4165406f805a01ba084c02d0211074601681d081bb00b406e4451805a186a224c02d14c5111e01687fa888b00b43aa4443805a2eda21ec02d120510e60168584881b00b42064279805a09e2069c02d01a510de0168e70882f00b42d84413805a2432208c02d110d0b8601682e0881300b451a4405805a25121f9c02d13ad0f6e01686cc87af00b43f343d3805a42821e8c02d07b50f3e016887281b300b406c43c9805a14fa1e0c02d14090ef60168dda877300b44e043ad805a273a1d1c02d0bb10e86016879e870700b43bf437d805a1d821b9c02d0e410dae016865c86cf00b436e4361805a19621afc02d0bd90d66016856e86a700b429e41f5805a07d21a6c02d097d0d260168444868f00b420b42af8f5e0abc3bc43398dba4772198c05302790c864d7840514910c765b3829c861f089435c80011bba00c40c4430592560c2a17fc7cb1096264a176d215027e4f82175c6291cad0b7e20683e68463106c7128424843303345dd409d85be2d44118821901024d445de812f1a42321c32284911aae058459c809d1d96356426481a508fe087436194fa85bf086424b823184320bac690421981020bb45de8d2104320b7c6ad972d25fa062467f83c3190d08666af8d210e060bb45de808116a2569c0978a730462087480e8d5702be3354a9d924b19fe576ca5d83450432015c887846d22350b7e1768bbd1a420b7ca0a8d4a85db4d4417f82ed1ab50bfe0c489f726a208ec09f816b2c76456a176d37b1a4107ee9f5816f0d9502ae17685c50bd602acb2c8ad503f64edc1dc8a7e85db00b438386ff12f2348a163c02704f909463ea8420849b26ac25142219be6000a10dd4912571085e09f835882ff1714514414589061fdc37d412189de2292086cf5b2b720a24747872481533f7c23384732075023604690968133102c001408d9496408a035c54b013100562039330801b3f3400a80650019005600a827b1e5d00560518fb90aae0de444080651ffa095c3b987ab108e02340898feb002a0c6c10b839d1f7e0b9c82d8fc4802b028c7dc855706f222040328ffd04ae1dd43e7808d02263fac00a876d242219c4188887f0152028c0468fb902263fac1bc89d9248a3fd41f892931f0a220a00ac0a31f72155c1bc888100ca023418e896304f63cbc7dc80651ffa028c2ab83791102095c3b987ab011a0c5c17281131fd652847df82e71f8a0c744b186710f6a3b4c00a8fd6801b3f347dc8ff912c60032032c1451fee019403580a31f72155c1bc888104ae51b49fd87750f9e03947dc80a306f23ea42348ff5004e00c4036810d2902120c04a819b02421fdc7f3414580ca3ee4051837928da4fec23784611f523fd40138fd5006101960358fb9011a028c1bc83f104f63fe40328ffb2526220c14e8fa31b5a2bdc7fa81451f52289c087881e828b013c628406581463ee42ab8379110201ac13d82570eda1c4c36086bb0d6a175c7fb8a5702fe3fe41f880a306f2051421381c31fd600c4032884083870d4c08f406b81460de4013952f1ff23cbc7dc8557011a3134811946d29663fac1f88fbf049a3f341ce8def1fea187c4ec84611f523fdc16b86c100d64a4a0bfc2751f7d044e1dd86f4811b044c0e18275004e3fe40468fcd01463ee4797817f1f52155c1bc888104ae1db43cd8713062619c40bd849f08f2514c7f5839d1fea5a947e2816f05ae0542089c1c3004e3fe40518fb90aae0de4440808d1f9a095c3ba87cf0eda4844189867102f63efc13e91e3132e016c7f58113058e028c0468fcd0ce205ec1bd849f2c5e27c2089c6712d8e044a0e1c08d12c609ec0468fcd12c6028c7dc855706f2220412b876d24220c4c3388f2f02fe02a67d481c31ffa028c1bc89971fd63b4ca258ff50da2230a046c0a9004e3fe47dc80a306f222042a4808d02f6095c3b7871704423f340bd808d0152) (q (ReplayFast.packedGroup 6 0x10fc1cc848f191908ae26682c30e761cf4952875b257e484c13f819f03460d0c63041ab993a324c2668cae8303089c2608645030232cc5f8850906ae03b4415920918ee0cd4083863b0e12071c0be923e8303190c31e811f06be191406b80790bc618b43388227025e13041158705243a4c840d580ff1006060406681d50a3a3a5a115c227025e130464d8bef185e31d4523835704561cec3dc880110a64e140838b612bc211dcaef81c7181205f417f8e1a84574a943f4880710224afc654827f07323d1419e8b45195a3ba42738caa83972fb45f484cd17cd05c61e39038823f1adc1bb402d805a035e06b863d0c86191403c870b171a2acc637811f068a31740b8835f001e325c04086c90982072ca0882a10426328493d82c282e322ec2808171051e0daa0e5cca31342267c559817321de020208fc0d70c8a047c0e1c36706ed035e32280790d6e1aa435a86a7171a2acc62e8ca118de0d1406b8ca3092e054458f8081204e1c1c11587c10ebe1d0c3ef81c3039631fc044810283870d140d194251ba24fb410980c1078a090c21140d78c8a31bc03c8b8d0d5231741a286a719422acc26392e8805b00b432295d700f2035c5c782390a0a2e0c23d8b910d4e191403c808d0e161b2404584e30385032e322807904721414046870b2bae1b2406b802d01962e3c5c1811508f6138c5c840cb8562209495295d70c8a01e433880d7005a0bbc0fb8b8f16da33bc06592be838710ac0e18a1e805b1914aeb807901ae2e3c158882510224bf401686990d4e2b84630402d80f21914aeb80d7171e07dc97e82b1105648243168505011a1c2c36482410392501c62d802d06ed090697e84d103ee0ac441488052bae1c2423a80ff0882033463084e3085507de54492fd155105de322807903ed035e9bd95d70c7a190c32280790e121414046870b0cc2035c364850109820d7c24a8a1f0fde26fc17781f70301035e158882b24124decaeb864500f2141450f80d7151212541208af907ba2d84925817701ce0cea06bc70925fa2aa424a80d716290bbe57c92fd162908ae5c6822b18b90bb611d93512bc90ba610688b2858708a416142e18aa63932027c04f27890b7e700808c85731bc415c42cd8b8a457a159c13f0fb90a5e09f897684cf093c94441fb83f6093e9a8808c826b16d44114041808204d20d8c1b10a0108f6046895e8467013c13342198a4a58ba057c0af075d081e5718d5305d234620f9d71100060efc93f41dbabee29c46f986ca83870dec00141b5a5be120c0f5418d81464de4001418b86ae0bbc1788206828f010c1238232821f000c8238ff308ce316206bc12f0301021627d977a8033052402c4011810a3a3c230844e801f0a6c008827b0ac201ec0078019006238aca718533052e436a00cc5c5013a2ab463e875118d100460068011003202745568c7d18d21c1c06b945500064a7419440d783e603145c340198022006406281f3001e035c013861f058e5a4c14b8e3d225e04349a940d7801e2e3462f82971f31006636094550006003400880190152070c15940198102325c5598c6f0e0e4a742f082128023003c06b80110d82039402182ed00320a5c7cc810f028e53cc0ed824727f60fc40b24147808631fc52a8d99149a0592087ce2b076614cca754011801e035c176801b028e0044b8392871c56043c0da4147a6a23f0c0a84139831a57ea007c08d02723f0c0468139047e4d4424988bd001e14440c58deb061d04e60468e27117a003c09c808d093e492c0c68a590431003e04684970e1e003c28a820b2dfe051c10cc4a918fd051e04684970e1e003c28a823d02a222f410596ff0272124452c8c5f287e051c0e1c2f503d5003e04685130272124438784971c4e51540e1800f163e2acc64b82f3193d003e00180a9001e00c40f5c27b0025070ea2a8c7f14b20894a1f41398d82023409c80270922125c3488515041608f4b7f8151117a000c0a3913d08aa407423784a8828f50fc0a396931fce09f209cc08d02721b04386913d004e44fc83385151e7e08f40a888bd203a000ca5f846f11e20fc450a8dd51ec504e6386818d004e178445e86c10d6a3cfc46381391761063692584931625047e63f80811566325c6d28c6e821f043c13b8030821f171404e8aad190a1e9463e410d84de0e8a067c11f006102d69609678811b1784008c29b002209ec032824d030a004413d8065049a02d413a915b011a01ec1718625021a000205acccd0fd6197c1eb408dad8e066473985cd0945019627982cd0d8209d413d8561053606d403286bb0d6a13cc35585d7142a295c0e18a1900623c7c0f5843080230a6c008403390ee0d02008c00d26a600442e28033011a161c013829705be0b8c42f893517b6033c20080b5106e1ae46f588d70bc643042fe40cf8b8a1aac5578c911926130498f408da6a6023419480112a2241dc9fd82b308de1b04522408d84fa4d4c008840107ee023409c8a451ffe5a4c79b86c10d721afc112842d0cca47ac6d5408d80221004000827d011a06242eb85dd05c1023613e801104de08941d084570c3a0232019c00d26a60044127840100660006000913c8067093c019827d0bae177417082df26a600440068401031a043c5228431019e09bc21e82ec821f0894043837b031100ce9a98011001a10042e285870ab2) (ReplayFast.packedGroup 6 0x1f41fa82b30926003c1d8804301064a4c26f81358426010cb1f807d0332124c9638c7b0062009c123408380fa4d4485382e9129901f60cc8493047e4d440a48141092e064403e85110106053c20885310a5214e42de866f02c2429c09a894d07ca07c407e41618a6216e41e983e31e6e0a620a7c08300fa0acc24b963f03324d440a7929527ee2cdc3608159808600346838c63077e19ec2768bbe829f020c0a081490332053c03e821301061444b1f8199092609f40c38f37055e35143ec84df0882351a0a7c493214a1d1a041c49700fa3b4c1598deb004e064411f91c702b20f2a03ec497029e009c03e96891da61c3436387490d520f2a03ec14f010601f41598497047e0584013963f092e021c0cc8ed303120a1c7d24161804e06440acd70109c20c720a7c07d0322125c0a7818902b2007e00f86ca82b3053c24b807d031255540cc818904fa09bc1d0414fac7e066471e819909264292041c4972c7e06642498083213e14cc295859f223d020e249849708b6050415c9365031201f60a0849300fa11647038eca80fb0accb1f8a1504264d4408a8199180e009c43a842b282e01f48928f671d4501f60e789610991005e00b9351022a017c693808900fa0584041880f0eae03dc0bd8a7715ae084c9b38909182611fc0cf81a32a4633ca041c0891a5e017c693807d002e1944a01843f01065bcc69487db0425020e109820900be349c03e80891a5e005c38686510fb634a426f851480fb097c02f8d27002e345c9a8811514ee1c340448d2f0ca22b5c609835701da34b40a785930bd653a43c884530f5218b412e869900f647143638deb04f9017e00b808909263c0a00bcc131a56017c12f8ad7140e280c69685eb01da0d5c11b951b016a37d4b8f8085104a20c403e8083254a4afc43c85a9013e005c53081590e65005e22683d50ece005c3c0415981da068c0d0854080bf34ac6968c130bd62b5c076817b046e546c05a8df52e3e02144128545254a4afc43c805f03022cf41df81591a5d060601c808f16aa1caa0acc6cf0005053e69686ff0e0a34bc24b8d2a823f105400640f78112032e634888518ee2aac5f180ed0bd6597c932885b162e1d0c0658b8504522cf40828c75019a03da088cded2a361b6c4f040f7a82a31aa065d351019503be5c28c6918d62aac0668c6f01b30dec0c640d781de0e42065cc6918ea035c11d813f00f61e0c622819d02da31c432d80cb1b06143c414880b02b212041dd88a301b2031c00140d798ee31d455580d70169036663a80cb027e08ec6c1819d02da036428782ed03da20940f784c109ca56a206bc0ed17c5034e3288c9504060212065c70101432214044c02d0e160444050808d0d8e125c0bc402d804e00b203cc707029d00b632180cb069a022408f849701a600b406b864500f212440bb8fb702ea0b1c138826f247603dca1f40cb8c8a032c0e1800e81970224065417784860e3a0b8ca1d0229053626a888e823f023401680890c861c2c364811f0112023438586c90d4e1aa403c8645005a035c3389053198e291c2688318823f241c16340f7805226340dd81cd07b9034e016864500f2054424b808d006a49b433884952476034c35486a5297606440cb8b67053a282c10a8031235a414a069c64500f205440448497011a032e38586c88117220c355402d81160ddc353868b0726510c044864500f21c2c0a6802d0462205c03981e10d5500b603c8645029a022c1bb86a70d52190c34583530726510c013808901ae18f438581291432336c212804d04ea10e43348d6b00da025c0bd84971e2e4b340168a468117022432286430c7a0d7c0078a3c81131adc1bb80890d82130431e86430c8a01e41af808b02a2409c0bb84e909be1c641c78380811718f4321835f01121adc36084c101ae191403c870b02f6022c24b8495118e000c8b9854f0196238c33540cba2c2000c338926d05d208cc7b7803f245a009c8b840898d6e1b0431e86430c8a01e4385811f06be022404580cb025649b4174849504663774013815d129a06440cb8a1f0372104c44681bd1e26084420f816481970224045863d0c86047c1af80d70c8a01e43388027092e283c0188003013a287c1b480cb08d2034c00681c917762a345b9892d0f99034e35b8295067e4b2c7cc80d3215d032e81a903f289a21143bb8d8d2019022631e8643023e0d7c2f184c10c8a01e4338808915f229e45928b05163a08a407680cb16461c146f888971b1e57648a985451cc1032e53c84e909be097c59082c325ee4e7a044c63d0c86047c1af864500f203dc5448b9516da2e2c11780cb172613a426f811517220f1c40d8089170d032e32280791512247448c86b701ae1f340658b8481ef191403c81510c7a190c08f835f0bc61bc436084c101ae18b4097822703022aec5588a9506ae03dc0b88ab90a121c1441488251006454c40588050fd220441bc839908ea10a421f83c52b3a2abc2718ab72b02139c0ac848f156905c655884e909be2abcb108171156d060611380d7025e18f4321811f06be1304322818109d2137c0e580ed0356326464481a5019a1d7490941ab8c8a190c31e811f06be13a406b812f09be072c0d580ed06ae1bc435b84c10c5a08ac647824116c231ea120c1a5044e04bc39f873b101620143f4881107aa11d465484e702b2)))) (q (q (ReplayFast.packedGroup 6 0x362c04c8d5c81a740e423191ba807750d401d85af293646ea04fd1bd207a169c0238d8a80bf13a40b8404b8d7a1adc05e86c10096137c27493512dda017c06980dd252a38bc59491a7013e011424989052179027eb76802d093e4a5414a809f005a5b9452e87a108922ec206ec09d26a213a426f80bd0d6e1af401684c10c5a084c6a68d47022a1bfc06e825f025e13f466795691a8a19b43ea827918f50376016823f008a31ec324864104f21e0c0d883bc81a7017c02584e92dda4d4405e86c1125e04a4069964d217a09e407c95cf0d01034e27496ed26a202f436084931baa4a5405e84df092642a48d396e5013a4d44274802d0c5a084c6a681150dfe097c27e8ccf04ea5d4ca81405f809613a4b76802d0d7a1adc0ac80310d82421405e84270006034c1df80dd001a4a4c081805f22e63b048b3405f8f424d440168159058a017c215829d051e11245578be7110a3ccc64941039ffe3b047c940dd809613a4b7680030d8202f401686bd0d6e056401880d3077e1e849a88b29076a124c0b28dd504f257e494788b481a7034c84c404b805a1af435b8159017a109c360814f009646fc1fc91d70b4e15442e88ec1109200349188295261e43c2025c0bd005a12640b282790bc6053c251817b0d7a1adc0ac84270d8213042a5804b01ba000c02181812dda047c1f8825b1d821dd48b390390e6e22fa06ec02d0d821af435b81590946053c24c816504f2012c2a5802d094605ec05e86c10006010ca3d96ed023e0fc412d87750ee21cdc4258615117e221482085930b9d012e2f1849902da0de40258103077e00c41d5843304b21dc442580dd0df202041bd85cf22e63e4c6778095082624f2081c17b098206046428aad013a17ec283882b2412152c4648085020603ac9174181813a382c6424165817a10d424487d4829f00b424c86bd0d6e056405e86c10302061c0a783792326109c0b2414f86f2464c7199511211e426c3d0948107565b1c2d38db72c1a053a0c3c181084e02f43608003211e426c035947b1d8200320c0c02d0d7a1adc0ac909882cb423c84d85a713260ad492840d3a37e0fe406991d682b3156c46740d3809607f205ec6b70d7a00b40ac80af00ee192405e83d904f20ee424c40bd8d8202bc20784e328d60a7203bc027015e00b465888cb09c602f406987d500ee12241da40778d7a1adc05784e3005a32c405e816502b201b403b8b99093105961f78023131d034e21694411c9502f605e80af080e056426080d300f600c404e8aad112e2f92069c031190902f60578407081e138c1f881590d6e1af4360829d28d61bdc27b818f210a00c40168cb1000612641c393b51dd21f4437881f51aa213d4397877702f60e9c12b8f52815f056435e816104ce02bc01380bd28f6034c018809d170e2ab463d8c85112a2f92069c0270d821af40b08267017a51ec842802d015e5b0c53688cb095a056485987d504ce2ca40b28399091212740bd818101a622120c0c00320a2408c7cf909481a700440608f1701ee0a547a28c65171e291c06981f682cb122444c40bd805a1b040ac8161095a02bc01384b5017a404430f864b0ac6003400181650062126477491fd18f6334c733902282cb05640168161096a02f480886bd0d6e42cc3ea81650cda12620b2c61f036102f601686c1015e02f40d740af8d7a0584133816514da0b6471784ad02b200b4057829510323ba424c40af82ca058435b86bd0f4202bc1f1844882cb190432481590d8200b414e80270ba64b9c7e78669093105860b0815902ca13c40b78a6d05b105960168cb116d24a0c0ac84f1052e0f9a0acc6c109be13a41c68159053905861c686c10539056627484df071a4d4435e86c1005a29b40598b292506336c2988cb102b20a74b6182c682b30e941394155869a170c1a3414f8a9e493c4354137826e0c848a540fdaee210aa05bc0b701f904de2608321135e0fec89c4033826e00ca099c1c90e9a1cdc7bf813280ab009c0bd9171222e409c16c90750c3e0a043b69231029e17fc9c182c71ede0154b768c4d1fb60fc48b185832d261dac21396d30b4238c48b4414f804e45c414087750e5a1db4389915901e645dc0938fbb1c0e458c856847911da49ac7b782752171046605b8fa08147000c00acf63029e04640aa9067002a010c80e913d104e4cc429083f108164d14051411982320556a219142823304d480e943528860b340aa8ce3266244fc83391332256091442b836d0b4e15a43b687692462183c87c917f04ea12947018119023e181a0aac135203a22bc833414f9ec615848a0413580a20394b1f81990a2e038cb32411987fa4602068c0450339032e0139475035102ee0688aac813f17cc2e140838e0e299a03ec885019656e418880cd170101167e1808302b2137c159800d008601141b4807d07ea58fc0c884970332124c11f935102f6368c1c680bb18f658a493f820f080610c4124809f034e05948da815500c2042c38a40bb847e06446d182b3001a010c03e83f52c7e066424980bb03e649fc201944703f102ee9a8807d07ea124c09a814f076a22ac08c80bb037d0566159807d07ea125c0cc849326a242f410a84df02b2053c63d4159801a010cb1f929527ee0fdc3608deb02b246fa0a7c19909264b1cb1f849700fa08fc1098135139633f4465810e8107) (q (ReplayFast.packedGroup 6 0x38bc00b91e704262ca4027870d00be124c79f84df18f6116491d80cb055d017e9a881151c5e479c02f40138112005c009823f0161017e50e80b88027013c00b870d26a2145410984df0106017c249804500ca51d4013839f002631ea032c07d00c902e645a901c8107020c02f40b1a6a21bca02fc01726a20544386851500be137c0588027017231eca3a82132f2640ec6ce81ea8173009ca3a8213092231ec76981b5035102c600b935102a21c3428a805f009e31ec83b87e102b901f6063807c8107013c068407d8fc21e3ca8c8c7a80cb045463d95f720ee0724006404f802e1c349a8827b009e08fc2498f3f266238340c9803100fa019463d407d919a573a032c70d009e4cc479f8073252a02bc50c84b32389013e9a8870d00e601f426f9331002e013c6ea873104f60034032808300be4034820903f1982362c82185a700ee40e2041d33129ce013c6ea827b252a1ffc1f483ed09660a142f980ce80fb4d4400b8dd500e61b2c01696ed11061bca039c07d002f000403980c501621c3405c821301a6190432481610d6e005c249964b02ee009c04180311a8a351c22087d881071e841e488c6802f01cc06986b7018a02e41099351022a022426080b10e1a097cb47808301de005c1cd9506802f005c6b787070426097c097890919be057c10e40ef802e04bc32486410c5a0c546f387031bee1f043dc84fd043a193436d875f254a080c0ff850103a60d7c060829d04fe15f4154952117f1020e041811481a7031403980b904264d4408a8089098202c48e380d304be020e09780170856180c6b78aef1a26020a069c0d30e1a1b148e380c50172084c9a8849308563edc02282c881a70314b1f82e2817301cc06280d301de034c08180f926a21c3436286a30d4a471c058829d24023b0c1e582db047e02e2081c70d0d8a1a9406280b1071a4a0c14e40f981a601cc062929501df0b8c0228faa81a701cc06280b126a219040b080d3252a38bc22e80ee81bb000c06e959c81df4a548c9935116521adc3868d09004e012c4c780032b3a00c406ed61f23f1034e324817680e70314058870d26a23cfc28a820b041a02249d086cb0c921b241a693a70a9a034cb738ce900e6097c08a8213085604bc813916f28660b5c18340d3adda47a43f0902b134e007470c40c581122af410684e9048602c43868b390c82192436493a7082e08c4b73854c8163000415040ad8bd603b41ab818b05b902ae20d837d0849027e1bc83b70d3e0ffc536906a812f51b40014065ac5240740ef8114800301f4032808d0536003404b8089013e22f4001870d0bae1774194840100020624112957307b5027e45e8030812f022403e802705c651bc16d829b00ca0234acb886904f6025c2f08ecb11b20ca47448a56812f21a4acb946f0086009c00694f32b7636343ba87730f9e211c14f808d1d962364170917f239101f6032808d001e022445e829b0bc21774006807d0062009c0e895971d963a2203ec8bd000602343868329080200045d88189044a3cfa032c08d00fa019404b8089117a000c14d83290bc200342008001176206240228493047e05a40d34097812e023438680890abe190436086b5088e15343d086230361025e03e8065013a023416d82e320b6010cb64837914aa09f412e8f3709261244055893880fb022443f4065917a0a6c2e2824f00ca160c2bd857f04fa0e4c16f88d92d92082c0cd82e3018a0c2c83c40658bae023438685e100ca11246a082e3008a05e2032c3a1011a1c3404485e100fa1b04032861f0272153203ec5dd069a02343868089049e178414d800d1a820b440778225110a01f47a0403b813200eca888f53000600fc20c8a6d052a098a01dc8c10076009c84c900d015a025c04f40ad80da2b340bd80b12c1a40341bc803b004e0ea402680ad0336064c534810b01a60374788838a81bb01b402683f10536573c8c98373030610bc2ef40d39b6e051417a40978ce240340568275209a02c41bc803b004e42640269089014e034c04b90a900ce03742378db70946425c30e851302490376833832f06262d32069c0b106f200ec01383a904ea05ec084900d209a419c7cf90950c3a049c155905d05b20b9c62340b1844200ea053c0270061027e01d8099000604acb068587006242242b4829b213602c48c980bd0d1d00ee01d909d01a609ec84c8547013e403402683792c1a029ca928593015a01b45348acd02f6066c5329095290225ac37d842f0251029e069900d213a11cc13d9099014e58343e440d3809a06640699095023a3154a2281e303ba0d641ef84871199034e14d909d0c1a00ec07296c921361a3c069827b2131034e84480d300760de41b495250ad20e143e38f292445034e01d909d08da3664b5d9096813f027c01dc03b0005027e84e900d08e6020204ccdf300774de420583f128ee00ec8e191db0b4e026409a909d035a3e5204cc03b208651dc8ed9379082a475420591c31ee6427201dc15b26f200ec915841502fd00ee9bc840b07e21054a3b8601007659bc04c809f237a169c10d409f808e40e4791921e808f011c41385211b15026630090412382474c8eb847110ae1db43b99231108e020477e86350c7222e437f86730a42182c886845f22fe17a41e6403ba6f21054a3b828326f2105462f840b07e2027c01d80d30b4e) (ReplayFast.packedGroup 6 0x2845cc894722ea3f44020400d850e001403b811b1266104c4728223001a507c21b807081370074035803104fa447c1ce8005021e0b5c17b406b8086007405183f127f65444a79802700d6511c871809a8147084c000801d01460acc0f940a3808a000409f801d004e001405180a1165228e2051c27708120c348ad808681435c0413b8005001e023409f801d02f6008c035935f0142084c25e875927461acc04340a180464d7c00697011da6010c1bd8115085612640e78b9907d601c6021808d00e22374a7995bb1e5a3bdc7c58113235501c67d2936909e101ae7698277000a010c00e800f011a4ac403b83f109322e6487183cb00d6051c0cb807109160cdc04d8d9906fe3cec30891cd08ce476a04dc087200d01ae47482951359010602190912115007600e815b00fa22f4023806b270600dc02083f11be605ec006903f01364262035d383006e01041f88df30ac605ec00280a504fa187c006806b0142095c45485832d265b4c025842081431dd43b881331096057482085d10b0616841a3409b82661dd4a13404782b600ba00ec15b008222f404c801c80835bb4017401da0e6056c813817b07e2026c21380a1001a45cc98c876d0eea48c473f9167080e45bc023804122ea11949c1916d003a3eea04dc15b0136028603e8964813709941004081810200ba042c00104210206b22804e80fb009c017407785b60012039d1871efa23b48d1404f85b2001201cc42f023100be1718005801e0014559804f000a05cc2f5802f046e02244428b3d18fd002e2608a28800b00e4002804f005e03dc11c850d10621f0c0058073110a2a542978fa7081a1ab40c2407382ce002e005800516d900e6002800b16da00bc07b82b110621f0c11c84c101ee059c4428de7042e0d02002c02f000a130c26784c10016013c07b807301da08e42f582b1016a37b46fa8085104a00e42a292a525364afa039c08d15122abc55b81fb01c64fbc1b893a2800b013c2f5800b005e03dc11c8ea925e60014044802f01ee08e40278081110900162868825254a20b441885eb26423d1c3828d8f112e4afc43c826b064a0c9c23f8005015a05f433b831b0f4e1d9a005c0a100ee00bc027822d09a214344168825254a20ac428807300fa0fc404d80f725fa002c54a895512b2020c05196748107134404d86310105028e027859317c9002e38285eb05f237d42c78677000a16942e888490f0a4844051828b001603c48f18e9081470aa415380f504d1026e2c485e72439020e268862f0cf64c7c90e85e524b901de03b80f680fb00bc07b972d005e1344116804f0a1a20c43e180f72672070403e842b155e26644cd894a80fb00bc338822d009e03dc5f0807d152a17ac040cb3d155901f601784d1009e1c1444a80cd1fda01944aa8959001303fc07480eb001204b406c871480ef5cb40174073805e03dc188972c809f013c07b4065819a026a027c089009e2c940178709157608dc04695d7056220944158831254a48243e1836504c205ac5f880ed270a1f14060807b030a31940328073004e09f412e87d7053901ce495891726c9019655d8bf101da4b2c13f82a504ba0b1c182404f81420a8c017c02f009e022475f404f81122214017804f1eb5017e4959354809f2ae45f780ed196632143c8825d22b500be6598ab9009e2fbc2f580f7046a14bc01787b90b0e4a947528878809f328c032804f00be32aa032cc85196622142c9827b227d013e24a804f1645017e03d80a308f2126c24c8199203a11a402f88a31666313a02fccb31572203c3e1852f01ed013e55c8c8501ee498c050401780260e1c8308c4d2239004e3e887cb0eee212c0098ecd229e52e483640139c2a435a007c08900265054274801726a2003c2f093a101ee0544813901d21fe2f84027400f80262ce400994110e1a005c009824309d20224465800f282a4d446e083e12a6a054455e820d0416017c2ed841b05421b2451e93a7078a02cc4888699087635ac0329461061609743338707069e17ac43c8797254a1f7c3dc83652cba43fc5f081cd10b22c82032c309162622140ba8f7118fd017e04488cb069a503a007c3f1084a1074007824b085a1142027c3451629004e027801726a2017c0a880650112004c039870d00fa000c04080a91cce32c40068db700ee145444f82092de64a0a03bc073002e01dc06e408180fa004c039808101064a5405788828107013c02f8089002601cc00b93511c5e469c26f8bb112f90206027801726a2017c04480730a5a471c62b407d809e005c9a88013013202ec006404f80ca004c027837b000605dc8f494750fc214ac00e87790b16117202fc70d1e7e137c022849302f60194027805f2dda031c3f0878f212a46bc7c68c4d019611aa02fc70d26a2005c039804f002601942498f3f008a137c03e808100be01dc94a4081800638bc22c8db701520b2c06e407d86f601f415787e1000501f61bd9475000501960328013002e4d4400690e1156501960448013009e01cc00b870d26a201942498f3f09be31fc040807d0d8a47744428ca115662e3434c86a50b26035c94183f9192e307421a406580ca005c0448885163e2acc93180f680fb03040c68099004e0b2ca88833907f1019600b8c7e80bf220c94a851300be11f446885391d9d017e4ce8e670005004e04493510026))) (q (ReplayFast.packedGroup 6 0x7e00280010016000c8fe801f002e1b2a00fc00904fa000c14e8069029201ba00cd5791621004e04484a28017002c007802704ee023402f90e30935002e005800305ae0012005c003000a0afc004827d0602003c002800904fa09b4137808d0aca0d1c1268409032e23348ef4003801e00bc01380050006002416394a100164b940bd8007011a00440db8039005201047e78271002651b400f82c100464b2c53482950031007e1f894710102055c717801e802700bc00482c7000a02240db80411f9e14c447c87730f6a004c18f92cb06960a546ca4013801223e43ba872d005e0b1ca508055011a421402494710102055c01588b105260fc4009806105a6021a020c273043e00940404029a10a23e43b787170eea1cb400480491ede45c48b98029012249a406f805d22a217ec1ae88c9020900e6053802e8017003c005402991f200247b7902722e200a48b9882f1cee28ac63c9110801700bca578004800700bc00482c704de001c0318f57011a1124001805900a20a72001c02f00120b1c972890504de112401c8027036e187c7ab808d210a05ec47c87730f560af417280c1052a01040aa92db12b6000c7dd8031001602749478a5d0122076418b4041805e02f40204055a06201cc8924041818200bc01380091eae0234842817b058e23e43b987ab05ca000c02a80fd12fa0ccc18b80410122076404e404180060024714839d0081015600180270012409c02a81db08de3eca01cc00921ce00e414880db017d018e017800f295d0146148803986060d82004c0050012066401c404d91a60e5a01cc00f00720024b1f808d007209ec00493d7040a04ec033806d0062010ca3681e5110500e613d800927ae01b41f8804300170de400540378312021200fc9a90539002e018946c8013003c004800b00a24864171400b8012023413d81b705c6013c0b7800b009a09d414a8dd51c5e5aac15b8081075a4d52005c003011a0a74045804b0d7a1adc11e946d00621e84a7140098012510c171400980120b8c04690a904f60fc4001946d006201b40558acd017a107a004c3f1011a09ec04a8093000651b401882e30012538cb0e85310afe1f5420d83c1016e066c245400987e2000c13d946d00620b8c0498095011a09e4025804f07a2106c09180391279001e0078065182e003c0028089001201a4005807b0106001c72a83c317fa2a84188852f0f7a21bc0318c20800f05cc002800f01120024034800b01062dec550823500f60d8c3e0875f000e30ec26594d302560b8c01391710b263082003c0050112003c0048069001601ec550808316f605cc11a83630f820534613808d00fe01ac2718371000e59049d383110c922ff40b58361065a007c01b80e10b423e046c58f6c800f417c88c80750aa21dc442580071c22174203fc00f000a0224004806900162a8411a83630f7a21bc3d1808d00fe01ec1e182b72dde2ff47b782ad06220bec82f911900c60d6a041c00f000a022400480690016061406080e3184206343f8817280d30224034407f811205ec0344009801230fa03dc00f187a0196002800f011a2e94032800b00d101ae0448c0f001e302c034800b0009019604480088047006c011828d0e45002660d817300f62dfcb968101183601ec5bf8c41013605cc26892e9000a01a41a28c0f0786300415b88911056482441883510e0a262c11b806501fe030c06481c70012041c1c4807f02c64d8c006900c8013306c03d8b7f1882026c0b984d125d200141a28c0f00d20adc0bd89871316002461593cb001a013c972835500d5019615b83c30d5204ac0e482e3294e4b9480a8649058e009c1a193cb06be087ca508581052a1f54798400989a21c141f880cd1fda0024032407b82e6306c04d8c4100d204fc0e2812118560bf403d828880d3003c251400b812e026c11b8505011a002c365807705c60524034801703320a74037869b022101a600582e30a0a023404186ca801730640e28b7d0a0a023417186cb025613040348c0d0786002c5ff4097838a18b40b9809716fa3064537882910de04c45ff83c325fa303204bc09b0c5a025cb3c88310f8620a4437852f0d063042041c083032e064400b8396810705cc1718141029201dc282808d12561b2c04d967910562144204836106920424050867b0292026c0e28505011a065c00b829d029601bc5a3827d01f6011c11e8b7712e225cc04140a185c6050408481490a0a023436580770136005c14e96750b0e01bc13e4097acea164c080407b80f6025a04dc005154a2a6c04d8a8700162a5c3a78a9925fa05ca04dc1c507cd002e11c8505011a194c1888df700163aa204bc13f047605ac0c1878280f7039c482807b016901f62048004808f009c0234035806a007201dc13f07cd005e68483f114da07a420c829500a6026407280050076009c09e8017174a003201dc0e504fa00ec0f4955d022e014caed95ff1a1237bc27497748077039413e8d0901b6014c04c8005028245ec0188d0907e2026404b803a802f000ca368f53007e098a009d0851ec6004c00b8865224d018612b922f0ee2018442590dd11364622009c0131ec501c67b18789010d01ae0bd801d00fa0106001951120ee03cc65e400d81363b4c00e806b004e003c021837b0932438c00283cb029205b4b808277000204fc0bd8197001a) (q (ReplayFast.packedGroup 5 0x5c01f826d021a035403e4007806a00f2002c02f005a00bc027861f000e001413a800f00be380c0cd915b03660b54a9e8019009600ea002c007005e013c013840d25ca09f4000800f008612640028049007209b402b800b001203040088a6921ce10ac0c6801500c202f402d401181b602cc030842a80170a7402c829100a5001613e802f000a52847e78e3d013a06240288206800f00bc2b18395005e158c004804f0c3e009c206827d003a4e0c0008df32dda006c14e800f000e0044137804906064b9cad18250800f001c80e800b0055005e0c4801e80073acc012802300ee00bc00b800324a200cc29085a70a16008423382eb0051001602080048007000c04f40618006464a02fc2b700090176037800480b7000c347405789fe001202ac85d0009014e1f9800480a3000c46f4049aee20012021d5f1000900feaaa8004807b000ca88403b8006403a01cc2bd000900de00190608067000c835403182920012015c0031f6100a60019068804b000c8364023800641ba010c00320c9007e00190668033000c0439066802f00fc1ff889d0a420752005c1c900150056001909a801702745468079174d00268398003800200240018077058e002c002801700a6050c00a83f106e9005e0018017053a00541f88af72529005600c800300ee009c00482c7002e005200cd46d0086002a00bc15b001500566f780308017013c001c005000622f40018047001209f404c829d0016015c16b806f03ce3b0a005c00301320a7413f83790016005401e82530ee61ed43b68713008e002413e800705c6158c00b94a1164e01042988fcf0a6a006418f834b22e23f1c888917324a6140cb1a40199bfe020200bc00305c6158c1bc8015007a094c3ba8737008e002413e82bb06060c041ed880d0b4216ec3ea8535026e362c7e9947d2271002e0058003008e02640a9800904fa0a7402b806f007604f2005c00301120024007800b2ee200460c4801d0945002e0018099053a011c004827d00160204015802515a1002e0018099053a00241718563011200cc0078011008e09f4003830306020f6c2d085bb0faa026400491e509465bb400e83f1013a362c7c08df51775000e00280030076075c001c0050002000c00c81910292002c8fe819702f6007c13b811b00124ac412a87750e5a008414a8017119a2404204805b004601c401e800d011d008e00484450dd6008c1958443059e0f3cabb4021832205248fe819702360a744708b4716220f3c0108b4311ae002400680368033003c25180010016000c8fe83310031008e1cf90b30836369a00cc01f0b3a166c001800b02360a74593821f0031) (ReplayFast.packedGroup 2 0x3c0098089000a0004001827b0019000e000827704f6009c023800f011a24ac9aa8189006e000c7b14001800a001c049805502760654000804c800f0014018827d000e065c004808d0932005c925821900ba0a72004c005000e06440cb827d008a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36481 : (runProg 6 (evenMask 217) (s36481,get4 s36481 0) p36481).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1.H1 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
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
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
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
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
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
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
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
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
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
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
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
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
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
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1619 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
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
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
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
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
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
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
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
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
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
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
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
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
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
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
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
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2519 := (m.upC 48 0 [52, 32] (by decide))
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
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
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
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 0 [48, 60, 20] (by decide))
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
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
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
  have Z2979 := (m.upC 57 0 [59, 49, 41] (by decide))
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
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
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
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3084 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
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
  have Z3177 := (m.sepC 61 (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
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
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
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
  have Z3264 := (m.sepC 63 (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3370 := (m.bitC 4 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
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
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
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
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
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
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3894 := (m.poolC true [7] [16, 32] 0 1 (by decide))
  have Z3895 := (m.poolC true [7] [16, 32] 1 0 (by decide))
  have Z3899 := (m.poolC true [11] [16, 32] 1 0 (by decide))
  have Z3903 := (m.poolC true [13] [16, 32] 1 0 (by decide))
  have Z3915 := (m.poolC true [22] [16, 32] 1 0 (by decide))
  have Z3930 := (m.poolC true [31] [16, 32] 0 1 (by decide))
  have Z3931 := (m.poolC true [31] [16, 32] 1 0 (by decide))
  have Z3934 := (m.poolC true [35] [16, 32] 0 1 (by decide))
  have Z3938 := (m.poolC true [37] [16, 32] 0 1 (by decide))
  have Z3939 := (m.poolC true [37] [16, 32] 1 0 (by decide))
  have Z3946 := (m.poolC true [41] [16, 32] 0 1 (by decide))
  have Z3950 := (m.poolC true [42] [16, 32] 0 1 (by decide))
  have Z3954 := (m.poolC true [44] [16, 32] 0 1 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4085 := (m.poolC true [11, 37] [16] 0 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4133 := (m.poolC true [13, 25] [16] 0 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4149 := (m.poolC true [13, 35] [16] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4153 := (m.poolC true [13, 37] [16] 0 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4313 := (m.poolC true [22, 25] [16] 0 0 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4315 := (m.poolC true [22, 25] [32] 0 0 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4337 := (m.poolC true [22, 38] [16] 0 0 (by decide))
  have Z4339 := (m.poolC true [22, 38] [32] 0 0 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4343 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4361 := (m.poolC true [22, 59] [16] 0 0 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4375 := (m.poolC true [25, 28] [32] 0 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4385 := (m.poolC true [25, 37] [16] 0 0 (by decide))
  have Z4387 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4393 := (m.poolC true [25, 41] [16] 0 0 (by decide))
  have Z4395 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4401 := (m.poolC true [25, 44] [16] 0 0 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4413 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4414 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [9] [30, 46] 1 0 (by decide))
  have Z5907 := (m.poolC false [27] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5926 := (m.poolC false [39] [30, 46] 0 1 (by decide))
  have Z5927 := (m.poolC false [39] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5979 := (m.poolC false [3, 24] [46] 0 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6073 := (m.poolC false [5, 39] [30] 0 0 (by decide))
  have Z6074 := (m.poolC false [5, 39] [30] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6183 := (m.poolC false [17, 24] [46] 0 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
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
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6267 := (m.poolC false [18, 39] [46] 0 0 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6324 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6506 := (m.poolC false [29, 39] [30] 1 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 39] [30] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 39] [30] 1 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 45] [30] 1 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6630 := (m.poolC false [39, 40] [30] 1 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [39, 45] [30] 1 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6645 := (m.poolC false [39, 53] [30] 0 0 (by decide))
  have Z6646 := (m.poolC false [39, 53] [30] 1 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6650 := (m.poolC false [39, 57] [30] 1 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [20, 39, 40] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [24, 34, 39] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [24, 36, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [24, 36, 45] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [27, 34, 40] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [27, 36, 40] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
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
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  intro h26 h40 h82 h84 h86 h88 h92 h94 h100 h104 h106 h108 h126
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u22 := (R u86 Z1076 86)
  have u24 := (R u88 Z1182 88)
  have u87 := (R u88 (R u86 (R u84 Z1209 84) 86) 88)
  have u96 := (R u88 (R u86 (R u84 Z1219 84) 86) 88)
  have u72 := (R u88 (R u86 (R u84 Z1220 84) 86) 88)
  have u120 := (R u88 (R u86 (R u84 Z1221 84) 86) 88)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u62 := (R u126 Z3177 126)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s36481 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3707,Z7026,(R u1 Z3 1)⟩,⟨(R u15 Z732 15),(R (R Z4515 u96 96) u100 100),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1942,(R Z5441 u87 87),Z1942,Z1942⟩,⟨(R (R Z2882 u24 24) u40 40),(R Z6126 u94 94),(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩⟩,⟨⟨Z150,Z3881,(R Z7251 u82 82),Z150⟩,⟨Z1037,(R Z4742 u72 72),Z1037,Z1037⟩,⟨(R Z2214 u44 44),(R (R Z5545 u26 26) u100 100),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R Z3094 u44 44),(R Z6458 u92 92),(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R Z375 u40 40),Z4092,(R (R Z7590 u40 40) u104 104),(R Z375 u40 40)⟩,⟨Z1381,Z4912,Z1381,Z1381⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z5670 u100 100),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u63 Z3270 63),(R (R Z6647 u40 40) u104 104),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨Z582,(R Z4356 u87 87),Z7733,Z582⟩,⟨Z1729,(R Z5102 u26 26),Z1729,Z1729⟩,⟨(R u113 Z2635 113),(R (R Z5847 u106 106) u120 120),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3505,Z6847,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3749,(R Z7114 u92 92),(R u65 Z23 65)⟩,⟨(R u79 Z754 79),(R Z4548 u96 96),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R Z1974 u104 104),(R (R Z5469 u87 87) u100 100),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u113 Z2952 113),(R Z6183 u82 82),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u1 Z201 1),(R Z3946 u106 106),(R Z7288 u82 82),(R u1 Z201 1)⟩,⟨Z1142,(R (R Z4809 u72 72) u87 87),Z1142,Z1142⟩,⟨(R u108 (R Z2293 u100 100) 108),(R (R Z5567 u26 26) u106 106),(R u108 (R Z2293 u100 100) 108),(R u108 (R Z2293 u100 100) 108)⟩,⟨(R u63 Z3140 63),(R Z6522 u94 94),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u65 Z447 65),Z4138,(R (R (R Z7645 u40 40) u92 92) u104 104),(R u65 Z447 65)⟩,⟨Z1452,(R Z4974 u26 26),Z1452,Z1452⟩,⟨(R u49 Z2518 49),(R (R (R Z5714 u96 96) u100 100) u120 120),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3328,Z6710,Z3328,Z3328⟩⟩,⟨⟨(R u15 Z619 15),(R (R Z4395 u26 26) u106 106),Z7756,(R u15 Z619 15)⟩,⟨Z1787,(R Z5124 u120 120),Z1787,Z1787⟩,⟨Z2700,Z5979,Z2700,Z2700⟩,⟨Z3572,(R Z6884 u82 82),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3794,(R (R Z7156 u40 40) u104 104),(R u1 Z40 1)⟩,⟨(R (R Z810 u72 72) u96 96),Z4616,(R (R Z810 u72 72) u96 96),(R (R Z810 u72 72) u96 96)⟩,⟨Z2084,(R (R Z5506 u87 87) u120 120),Z2084,Z2084⟩,⟨(R u126 Z2998 126),(R Z6220 u82 82),(R u126 Z2998 126),(R u126 Z2998 126)⟩⟩,⟨⟨Z247,(R (R Z4008 u72 72) u96 96),Z7356,Z247⟩,⟨Z1267,(R (R Z4828 u72 72) u100 100),Z1267,Z1267⟩,⟨Z2348,Z5596,Z2348,Z2348⟩,⟨(R u126 Z3220 126),Z6566,(R u126 Z3220 126),(R u126 Z3220 126)⟩⟩,⟨⟨Z488,Z4166,(R (R (R Z7671 u40 40) u92 92) u104 104),Z488⟩,⟨(R Z1496 u94 94),(R Z5003 u96 96),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u113 Z2540 113),(R Z5753 u100 100),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3395,Z6744,Z3395,Z3395⟩⟩,⟨⟨Z671,(R Z4428 u96 96),(R (R Z7801 u40 40) u104 104),Z671⟩,⟨(R (R Z1839 u40 40) u44 44),(R Z5158 u106 106),(R (R Z1839 u40 40) u44 44),(R (R Z1839 u40 40) u44 44)⟩,⟨(R u113 Z2745 113),Z6024,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3618,(R (R Z6939 u40 40) u104 104),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3842,(R (R Z7228 u82 82) u92 92),(R u1 Z92 1)⟩,⟨Z935,(R Z4684 u120 120),Z935,Z935⟩,⟨Z2141,(R Z5527 u26 26),Z2141,Z2141⟩,⟨(R u127 Z3050 127),(R (R Z6324 u40 40) u104 104),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u86 Z292 86),(R Z4044 u72 72),Z7450,(R u86 Z292 86)⟩,⟨(R (R Z1339 u82 82) u94 94),(R (R Z4859 u72 72) u100 100),(R (R Z1339 u82 82) u94 94),(R (R Z1339 u82 82) u94 94)⟩,⟨Z2378,Z5628,Z2378,Z2378⟩,⟨(R u127 Z3249 127),Z6614,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u15 Z519 15),(R Z4322 u87 87),(R (R (R Z7698 u40 40) u94 94) u104 104),(R u15 Z519 15)⟩,⟨Z1629,Z5034,Z1629,Z1629⟩,⟨(R u113 Z2573 113),(R Z5797 u106 106),(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3458,Z6783,Z3458,Z3458⟩⟩,⟨⟨Z706,(R Z4476 u100 100),Z7841,Z706⟩,⟨Z1907,(R (R Z5419 u26 26) u87 87),Z1907,Z1907⟩,⟨(R u126 (R u86 Z2799 86) 126),(R (R Z6074 u40 40) u104 104),(R u126 (R u86 Z2799 86) 126),(R u126 (R u86 Z2799 86) 126)⟩,⟨Z3661,(R (R Z6994 u40 40) u104 104),Z3661,Z3661⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3718,(R (R Z7042 u82 82) u94 94),(R u1 Z7 1)⟩,⟨(R u79 Z742 79),(R Z4520 u96 96),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1956,(R (R Z5447 u87 87) u106 106),Z1956,Z1956⟩,⟨Z2912,Z6138,Z2912,Z2912⟩⟩,⟨⟨Z159,Z3885,(R (R (R Z7258 u40 40) u82 82) u104 104),Z159⟩,⟨(R Z1046 u22 22),(R (R Z4754 u26 26) u72 72),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨(R u108 Z2223 108),(R Z5551 u26 26),(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨Z3099,(R (R (R Z6468 u40 40) u92 92) u104 104),Z3099,Z3099⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),Z4106,(R (R Z7614 u40 40) u104 104),(R (R Z379 u24 24) u40 40)⟩,⟨(R Z1390 u92 92),(R (R Z4955 u87 87) u96 96),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R (R Z2476 u40 40) u44 44),Z5678,(R (R Z2476 u40 40) u44 44),(R (R Z2476 u40 40) u44 44)⟩,⟨(R u63 Z3274 63),(R (R Z6652 u40 40) u104 104),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R Z589 u44 44),(R Z4362 u87 87),Z7739,(R Z589 u44 44)⟩,⟨Z1736,(R Z5106 u26 26),Z1736,Z1736⟩,⟨Z2652,Z5883,Z2652,Z2652⟩,⟨Z3521,Z6855,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3760,(R Z7126 u94 94),(R u65 Z27 65)⟩,⟨(R u15 Z760 15),(R Z4572 u100 100),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R Z2001 u40 40),(R (R Z5478 u87 87) u120 120),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u113 Z2958 113),(R (R Z6192 u82 82) u94 94),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u1 Z213 1),(R Z3976 u72 72),(R Z7296 u94 94),(R u1 Z213 1)⟩,⟨(R Z1153 u24 24),(R (R Z4814 u26 26) u72 72),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2318,(R Z5572 u26 26),Z2318,Z2318⟩,⟨(R u127 (R u126 Z3154 126) 127),Z6540,(R u127 (R u126 Z3154 126) 127),(R u127 (R u126 Z3154 126) 127)⟩⟩,⟨⟨Z455,(R Z4146 u96 96),(R Z7651 u92 92),Z455⟩,⟨Z1457,Z4979,Z1457,Z1457⟩,⟨(R u113 Z2526 113),(R Z5720 u96 96),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3352,Z6721,Z3352,Z3352⟩⟩,⟨⟨(R u15 Z632 15),(R Z4404 u26 26),Z7767,(R u15 Z632 15)⟩,⟨Z1808,(R Z5139 u96 96),Z1808,Z1808⟩,⟨(R u49 Z2707 49),Z5994,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3582,(R (R Z6894 u40 40) u104 104),Z3582,Z3582⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3810,(R Z7178 u82 82),(R u1 Z44 1)⟩,⟨(R u49 (R u1 Z830 1) 49),Z4636,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z2099,(R Z5512 u26 26),Z2099,Z2099⟩,⟨(R u126 Z3009 126),(R Z6230 u82 82),(R u126 Z3009 126),(R u126 Z3009 126)⟩⟩,⟨⟨Z258,(R Z4020 u72 72),Z7369,Z258⟩,⟨Z1277,(R Z4834 u72 72),Z1277,Z1277⟩,⟨Z2353,(R (R Z5601 u96 96) u106 106),Z2353,Z2353⟩,⟨(R u126 (R Z3227 u94 94) 126),(R (R Z6575 u40 40) u104 104),(R u126 (R Z3227 u94 94) 126),(R u126 (R Z3227 u94 94) 126)⟩⟩,⟨⟨Z499,Z4174,(R Z7682 u92 92),Z499⟩,⟨(R (R (R Z1522 u22 22) u26 26) u62 62),(R (R Z5009 u96 96) u120 120),(R (R (R Z1522 u22 22) u26 26) u62 62),(R (R (R Z1522 u22 22) u26 26) u62 62)⟩,⟨(R u49 Z2544 49),(R Z5757 u100 100),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3412,(R Z6748 u82 82),Z3412,Z3412⟩⟩,⟨⟨Z688,Z4440,(R (R Z7819 u40 40) u104 104),Z688⟩,⟨Z1874,(R Z5162 u120 120),Z1874,Z1874⟩,⟨Z2765,Z6032,Z2765,Z2765⟩,⟨Z3633,(R Z6972 u92 92),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3849,(R (R Z7232 u82 82) u92 92),(R u65 Z116 65)⟩,⟨(R Z941 u20 20),Z4704,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z2145,(R (R (R Z5532 u26 26) u96 96) u100 100),Z2145,Z2145⟩,⟨(R u127 Z3061 127),Z6412,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u15 Z302 15),(R Z4068 u26 26),Z7458,(R u15 Z302 15)⟩,⟨Z1344,(R (R Z4866 u72 72) u100 100),Z1344,Z1344⟩,⟨(R u126 Z2388 126),(R Z5636 u106 106),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨(R u127 Z3253 127),Z6626,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u79 Z543 79),(R (R Z4330 u87 87) u100 100),(R Z7708 u94 94),(R u79 Z543 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5052,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2597 49),Z5803,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3465,(R Z6828 u92 92),Z3465,Z3465⟩⟩,⟨⟨Z715,Z4484,Z715,Z715⟩,⟨Z1919,(R (R Z5423 u26 26) u87 87),Z1919,Z1919⟩,⟨(R u63 Z2814 63),Z6080,(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3680,Z7000,Z3680,Z3680⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3733,(R Z7049 u82 82),(R u1 Z12 1)⟩,⟨(R u79 Z746 79),(R Z4532 u96 96),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1960,(R (R (R Z5454 u87 87) u96 96) u100 100),Z1960,Z1960⟩,⟨(R u49 Z2927 49),(R (R Z6144 u40 40) u104 104),(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R Z167 u20 20),Z3899,(R Z7268 u82 82),(R Z167 u20 20)⟩,⟨(R u86 Z1059 86),(R Z4760 u72 72),(R u86 Z1059 86),(R u86 Z1059 86)⟩,⟨(R u108 Z2274 108),(R Z5555 u26 26),(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨(R u108 Z3109 108),(R Z6486 u92 92),(R u108 Z3109 108),(R u108 Z3109 108)⟩⟩,⟨⟨(R u1 Z424 1),Z4114,(R (R Z7634 u92 92) u94 94),(R u1 Z424 1)⟩,⟨Z1401,(R Z4964 u87 87),Z1401,Z1401⟩,⟨(R u108 Z2492 108),(R Z5691 u106 106),(R u108 Z2492 108),(R u108 Z2492 108)⟩,⟨Z3317,Z6666,Z3317,Z3317⟩⟩,⟨⟨(R u108 Z595 108),(R Z4374 u26 26),Z7744,(R u108 Z595 108)⟩,⟨(R (R Z1760 u100 100) u106 106),(R Z5110 u26 26),(R (R Z1760 u100 100) u106 106),(R (R Z1760 u100 100) u106 106)⟩,⟨Z2659,(R (R Z5927 u40 40) u104 104),Z2659,Z2659⟩,⟨Z3536,(R (R Z6866 u40 40) u104 104),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3764,Z7133,(R u65 Z31 65)⟩,⟨(R u15 Z764 15),(R Z4595 u106 106),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z2019,(R Z5486 u87 87),Z2019,Z2019⟩,⟨Z2979,(R Z6202 u82 82),Z2979,Z2979⟩⟩,⟨⟨(R u65 Z226 65),(R (R Z3992 u72 72) u87 87),(R (R Z7332 u92 92) u94 94),(R u65 Z226 65)⟩,⟨Z1248,(R (R Z4818 u26 26) u72 72),Z1248,Z1248⟩,⟨Z2328,(R Z5579 u26 26),Z2328,Z2328⟩,⟨(R u127 Z3165 127),(R (R Z6544 u40 40) u104 104),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z474,Z4153,(R Z7659 u92 92),Z474⟩,⟨Z1467,Z4983,Z1467,Z1467⟩,⟨(R u113 Z2530 113),(R Z5728 u96 96),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3370,Z6727,Z3370,Z3370⟩⟩,⟨⟨(R u79 Z647 79),(R (R Z4412 u26 26) u120 120),(R (R Z7778 u40 40) u104 104),(R u79 Z647 79)⟩,⟨(R Z1813 u100 100),(R Z5146 u96 96),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u113 Z2727 113),(R (R Z6003 u40 40) u104 104),(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3598,(R (R Z6905 u82 82) u92 92),Z3598,Z3598⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3823,(R (R Z7191 u82 82) u94 94),(R u65 Z65 65)⟩,⟨(R u113 (R u65 Z857 65) 113),(R Z4660 u106 106),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z2108,(R (R Z5518 u26 26) u120 120),Z2108,Z2108⟩,⟨(R u63 Z3024 63),(R (R Z6268 u40 40) u104 104),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R Z271 u22 22),(R Z4028 u72 72),Z7387,(R Z271 u22 22)⟩,⟨Z1285,(R Z4840 u72 72),Z1285,Z1285⟩,⟨Z2361,(R (R Z5610 u100 100) u106 106),Z2361,Z2361⟩,⟨(R u63 Z3233 63),Z6586,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R Z508 u106 106),Z4182,(R Z7688 u94 94),(R Z508 u106 106)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R Z5018 u100 100) u120 120),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2548 49),(R (R Z5769 u100 100) u106 106),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3432,(R Z6755 u82 82),Z3432,Z3432⟩⟩,⟨⟨Z692,Z4452,(R (R Z7827 u40 40) u104 104),Z692⟩,⟨Z1894,Z5170,Z1894,Z1894⟩,⟨(R (R Z2778 u22 22) u62 62),Z6050,(R (R Z2778 u22 22) u62 62),(R (R Z2778 u22 22) u62 62)⟩,⟨Z3641,(R Z6979 u92 92),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3861,(R (R Z7238 u82 82) u94 94),(R u65 Z127 65)⟩,⟨(R u84 Z953 84),Z4716,(R u84 Z953 84),(R u84 Z953 84)⟩,⟨Z2155,(R (R Z5536 u26 26) u96 96),Z2155,Z2155⟩,⟨Z3071,(R (R Z6424 u40 40) u104 104),Z3071,Z3071⟩⟩,⟨⟨(R u15 Z314 15),Z4076,(R (R Z7471 u40 40) u104 104),(R u15 Z314 15)⟩,⟨Z1351,(R Z4881 u72 72),Z1351,Z1351⟩,⟨(R Z2396 u106 106),(R (R Z5653 u96 96) u100 100),(R Z2396 u106 106),(R Z2396 u106 106)⟩,⟨(R u127 Z3257 127),(R (R Z6638 u40 40) u104 104),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u79 Z551 79),(R Z4337 u87 87),(R (R (R Z7715 u40 40) u94 94) u104 104),(R u79 Z551 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5091 u87 87) u96 96),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2610 49),(R (R Z5820 u106 106) u120 120),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3491,(R Z6836 u94 94),Z3491,Z3491⟩⟩,⟨⟨(R Z721 u94 94),Z4494,(R Z721 u94 94),(R Z721 u94 94)⟩,⟨Z1924,(R (R (R Z5428 u26 26) u87 87) u120 120),Z1924,Z1924⟩,⟨(R u63 Z2826 63),Z6092,(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3686,Z7012,Z3686,Z3686⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3739,(R (R Z7107 u92 92) u94 94),(R u65 Z19 65)⟩,⟨(R u79 Z750 79),(R Z4540 u96 96),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1970,(R (R (R Z5461 u87 87) u96 96) u120 120),Z1970,Z1970⟩,⟨(R u113 Z2940 113),Z6162,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨Z194,(R Z3931 u96 96),(R (R (R Z7275 u40 40) u82 82) u104 104),Z194⟩,⟨(R u86 Z1112 86),(R (R Z4801 u72 72) u87 87),(R u86 Z1112 86),(R u86 Z1112 86)⟩,⟨(R u108 (R (R Z2289 u100 100) u106 106) 108),(R Z5561 u26 26),(R u108 (R (R Z2289 u100 100) u106 106) 108),(R u108 (R (R Z2289 u100 100) u106 106) 108)⟩,⟨Z3124,(R Z6498 u94 94),Z3124,Z3124⟩⟩,⟨⟨(R u65 Z437 65),(R Z4133 u26 26),(R (R Z7641 u92 92) u94 94),(R u65 Z437 65)⟩,⟨(R (R Z1416 u20 20) u26 26),(R (R Z4969 u26 26) u100 100),(R (R Z1416 u20 20) u26 26),(R (R Z1416 u20 20) u26 26)⟩,⟨(R u49 Z2510 49),(R (R (R Z5710 u96 96) u100 100) u106 106),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3321,Z6690,Z3321,Z3321⟩⟩,⟨⟨(R u108 Z606 108),(R Z4385 u26 26),(R (R Z7751 u40 40) u104 104),(R u108 Z606 108)⟩,⟨Z1765,(R Z5116 u96 96),Z1765,Z1765⟩,⟨(R Z2671 u20 20),(R Z5962 u82 82),(R Z2671 u20 20),(R Z2671 u20 20)⟩,⟨Z3543,Z6871,Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3771,(R (R Z7145 u40 40) u104 104),(R u1 Z36 1)⟩,⟨(R u15 Z768 15),Z4606,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R Z2027 u104 104),(R (R Z5492 u87 87) u106 106),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R (R Z2990 u26 26) u62 62),(R (R (R Z6208 u40 40) u82 82) u104 104),(R (R Z2990 u26 26) u62 62),(R (R Z2990 u26 26) u62 62)⟩⟩,⟨⟨(R u65 Z237 65),(R Z4000 u72 72),(R Z7349 u94 94),(R u65 Z237 65)⟩,⟨(R Z1260 u26 26),(R (R Z4822 u26 26) u72 72),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2343,(R Z5587 u96 96),Z2343,Z2343⟩,⟨(R u126 Z3211 126),Z6556,(R u126 Z3211 126),(R u126 Z3211 126)⟩⟩,⟨⟨(R Z483 u26 26),Z4158,(R Z7665 u92 92),(R Z483 u26 26)⟩,⟨Z1491,(R Z4991 u96 96),Z1491,Z1491⟩,⟨(R u113 Z2534 113),(R (R Z5736 u96 96) u106 106),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3380,Z6738,Z3380,Z3380⟩⟩,⟨⟨(R u79 Z658 79),(R Z4416 u26 26),Z7791,(R u79 Z658 79)⟩,⟨Z1821,(R Z5152 u100 100),Z1821,Z1821⟩,⟨(R u113 Z2738 113),Z6014,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3614,(R (R (R Z6910 u40 40) u82 82) u104 104),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3830,(R (R (R Z7195 u40 40) u82 82) u104 104),(R Z87 u82 82)⟩,⟨(R (R Z888 u20 20) u26 26),Z4676,(R (R Z888 u20 20) u26 26),(R (R Z888 u20 20) u26 26)⟩,⟨(R Z2131 u106 106),(R Z5523 u26 26),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u63 Z3036 63),Z6310,(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨Z282,(R Z4036 u72 72),(R (R (R Z7437 u40 40) u94 94) u104 104),Z282⟩,⟨(R (R (R Z1335 u82 82) u92 92) u94 94),(R (R Z4851 u72 72) u96 96),(R (R (R Z1335 u82 82) u92 92) u94 94),(R (R (R Z1335 u82 82) u92 92) u94 94)⟩,⟨Z2370,(R Z5618 u106 106),Z2370,Z2370⟩,⟨(R u63 Z3238 63),(R (R Z6602 u40 40) u104 104),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z512,(R (R Z4315 u26 26) u87 87),(R Z7693 u94 94),Z512⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5024,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2568 113),(R (R Z5780 u100 100) u120 120),(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3451,(R Z6763 u82 82),Z3451,Z3451⟩⟩,⟨⟨Z696,Z4462,(R (R Z7831 u40 40) u104 104),Z696⟩,⟨Z1900,(R Z5176 u106 106),Z1900,Z1900⟩,⟨(R u86 Z2789 86),Z6066,(R u86 Z2789 86),(R u86 Z2789 86)⟩,⟨Z3649,(R Z6986 u94 94),Z3649,Z3649⟩⟩⟩,⟨⟨⟨Z139,Z3866,(R (R Z7246 u82 82) u94 94),Z139⟩,⟨(R u84 Z1006 84),(R (R Z4737 u26 26) u72 72),(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨Z2189,(R (R Z5540 u26 26) u96 96),Z2189,Z2189⟩,⟨Z3084,Z6438,Z3084,Z3084⟩⟩,⟨⟨(R u79 Z341 79),Z4085,(R (R (R Z7571 u40 40) u92 92) u104 104),(R u79 Z341 79)⟩,⟨Z1361,(R Z4907 u26 26),Z1361,Z1361⟩,⟨(R u63 (R u15 Z2420 15) 63),(R (R Z5660 u96 96) u120 120),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3261 127),(R (R Z6643 u40 40) u104 104),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨Z562,(R (R Z4343 u87 87) u106 106),(R Z7722 u94 94),Z562⟩,⟨Z1712,(R (R Z5095 u87 87) u106 106),Z1712,Z1712⟩,⟨(R u113 Z2624 113),(R (R Z5840 u106 106) u120 120),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3498,(R (R Z6841 u40 40) u104 104),Z3498,Z3498⟩⟩,⟨⟨(R u15 Z727 15),(R Z4502 u120 120),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1932,(R Z5434 u87 87),Z1932,Z1932⟩,⟨Z2860,Z6100,Z2860,Z2860⟩,⟨Z3701,(R (R Z7019 u40 40) u104 104),Z3701,Z3701⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3708,Z7031,(R u1 Z4 1)⟩,⟨(R u15 Z735 15),(R Z4517 u96 96),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1943,(R (R Z5443 u87 87) u96 96),Z1943,Z1943⟩,⟨(R (R Z2883 u24 24) u40 40),(R Z6128 u94 94),(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩⟩,⟨⟨Z152,Z3882,(R Z7253 u82 82),Z152⟩,⟨Z1038,(R Z4747 u72 72),Z1038,Z1038⟩,⟨(R u108 Z2217 108),(R (R Z5546 u26 26) u100 100),(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R Z3095 u44 44),(R Z6462 u92 92),(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),(R Z4096 u106 106),(R (R Z7598 u40 40) u104 104),(R (R Z376 u24 24) u40 40)⟩,⟨Z1382,Z4919,Z1382,Z1382⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z5673 u106 106),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u63 Z3271 63),(R (R Z6648 u40 40) u104 104),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨Z586,(R (R Z4358 u87 87) u120 120),(R (R Z7734 u40 40) u104 104),Z586⟩,⟨Z1730,(R Z5103 u26 26),Z1730,Z1730⟩,⟨(R u113 Z2636 113),(R Z5848 u106 106),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3506,(R (R Z6849 u40 40) u104 104),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3756,(R Z7117 u92 92),(R u65 Z24 65)⟩,⟨(R u79 Z757 79),(R Z4556 u100 100),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1975,(R (R (R Z5470 u87 87) u100 100) u120 120),Z1975,Z1975⟩,⟨(R u113 Z2953 113),(R Z6184 u82 82),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u1 Z206 1),Z3950,(R Z7290 u82 82),(R u1 Z206 1)⟩,⟨Z1145,(R (R (R Z4810 u72 72) u87 87) u120 120),Z1145,Z1145⟩,⟨(R u108 (R (R Z2294 u100 100) u106 106) 108),(R (R Z5568 u26 26) u106 106),(R u108 (R (R Z2294 u100 100) u106 106) 108),(R u108 (R (R Z2294 u100 100) u106 106) 108)⟩,⟨(R u127 (R u126 Z3151 126) 127),(R Z6527 u94 94),(R u127 (R u126 Z3151 126) 127),(R u127 (R u126 Z3151 126) 127)⟩⟩,⟨⟨(R u65 Z449 65),Z4140,(R Z7646 u92 92),(R u65 Z449 65)⟩,⟨Z1453,(R Z4975 u26 26),Z1453,Z1453⟩,⟨(R u49 Z2519 49),(R (R Z5715 u96 96) u100 100),(R u49 Z2519 49),(R u49 Z2519 49)⟩,⟨Z3335,Z6713,Z3335,Z3335⟩⟩,⟨⟨(R u15 Z621 15),(R (R Z4396 u26 26) u106 106),Z7763,(R u15 Z621 15)⟩,⟨Z1788,Z5125,Z1788,Z1788⟩,⟨(R u49 Z2701 49),Z5980,(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3575,(R Z6889 u92 92),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3799,(R (R Z7157 u40 40) u104 104),(R u1 Z41 1)⟩,⟨Z811,(R Z4624 u106 106),Z811,Z811⟩,⟨Z2086,(R Z5509 u26 26),Z2086,Z2086⟩,⟨(R u126 Z3002 126),(R Z6222 u82 82),(R u126 Z3002 126),(R u126 Z3002 126)⟩⟩,⟨⟨Z249,(R (R Z4012 u72 72) u100 100),Z7361,Z249⟩,⟨Z1268,(R Z4829 u72 72),Z1268,Z1268⟩,⟨Z2349,(R (R Z5598 u96 96) u100 100),Z2349,Z2349⟩,⟨(R u126 Z3224 126),Z6568,(R u126 Z3224 126),(R u126 Z3224 126)⟩⟩,⟨⟨Z491,Z4168,(R (R (R Z7672 u40 40) u92 92) u104 104),Z491⟩,⟨(R Z1497 u94 94),(R Z5004 u96 96),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨Z2541,(R (R Z5754 u100 100) u106 106),Z2541,Z2541⟩,⟨Z3397,Z6745,Z3397,Z3397⟩⟩,⟨⟨Z676,(R Z4432 u100 100),(R (R Z7802 u40 40) u104 104),Z676⟩,⟨(R (R Z1844 u40 40) u44 44),Z5159,(R (R Z1844 u40 40) u44 44),(R (R Z1844 u40 40) u44 44)⟩,⟨Z2750,Z6026,Z2750,Z2750⟩,⟨Z3619,(R Z6960 u94 94),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3843,(R (R Z7229 u82 82) u92 92),(R u1 Z102 1)⟩,⟨(R Z938 u20 20),Z4696,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z2142,(R Z5528 u26 26),Z2142,Z2142⟩,⟨(R u127 Z3051 127),Z6338,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u86 Z293 86),Z4052,Z7452,(R u86 Z293 86)⟩,⟨(R (R (R Z1340 u82 82) u92 92) u94 94),(R (R (R Z4861 u72 72) u100 100) u106 106),(R (R (R Z1340 u82 82) u92 92) u94 94),(R (R (R Z1340 u82 82) u92 92) u94 94)⟩,⟨(R u126 Z2382 126),Z5630,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨(R u127 Z3250 127),Z6616,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u15 Z524 15),(R Z4324 u87 87),(R Z7701 u94 94),(R u15 Z524 15)⟩,⟨(R Z1630 u24 24),(R Z5037 u106 106),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u113 Z2575 113),(R Z5798 u106 106),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3460,(R (R (R Z6822 u40 40) u92 92) u104 104),Z3460,Z3460⟩⟩,⟨⟨Z708,Z4478,Z7850,Z708⟩,⟨Z1911,(R (R (R Z5420 u26 26) u87 87) u96 96),Z1911,Z1911⟩,⟨Z2806,(R (R Z6075 u40 40) u104 104),Z2806,Z2806⟩,⟨Z3665,Z6995,Z3665,Z3665⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3719,(R Z7043 u82 82),(R u1 Z8 1)⟩,⟨(R u79 Z743 79),(R (R Z4526 u96 96) u106 106),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1957,(R Z5450 u87 87),Z1957,Z1957⟩,⟨(R u49 Z2917 49),Z6140,(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨(R Z162 u20 20),Z3886,(R Z7262 u82 82),(R Z162 u20 20)⟩,⟨(R Z1048 u22 22),(R (R Z4757 u72 72) u96 96),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨(R u108 Z2224 108),(R (R Z5552 u26 26) u106 106),(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R u108 Z3100 108),(R Z6470 u92 92),(R u108 Z3100 108),(R u108 Z3100 108)⟩⟩,⟨⟨Z406,Z4108,(R (R Z7615 u40 40) u104 104),Z406⟩,⟨(R Z1392 u92 92),(R (R Z4956 u87 87) u100 100),(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨(R Z2477 u44 44),(R Z5688 u106 106),(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨(R u127 (R u126 Z3291 126) 127),Z6658,(R u127 (R u126 Z3291 126) 127),(R u127 (R u126 Z3291 126) 127)⟩⟩,⟨⟨(R Z590 u44 44),(R Z4363 u87 87),Z7740,(R Z590 u44 44)⟩,⟨Z1737,(R Z5107 u26 26),Z1737,Z1737⟩,⟨Z2653,(R Z5907 u92 92),Z2653,Z2653⟩,⟨Z3522,(R (R Z6856 u40 40) u104 104),Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3761,(R Z7127 u94 94),(R u65 Z28 65)⟩,⟨(R u15 Z761 15),(R Z4576 u100 100),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R Z2002 u40 40),(R Z5479 u87 87),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨Z2961,(R Z6194 u82 82),Z2961,Z2961⟩⟩,⟨⟨Z218,(R Z3978 u72 72),Z7297,Z218⟩,⟨(R Z1154 u24 24),(R (R (R Z4815 u26 26) u72 72) u96 96),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2319,(R Z5573 u26 26),Z2319,Z2319⟩,⟨(R u127 Z3162 127),(R (R Z6541 u40 40) u104 104),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z459,(R Z4148 u96 96),(R (R (R Z7653 u40 40) u92 92) u104 104),Z459⟩,⟨Z1464,(R Z4980 u96 96),Z1464,Z1464⟩,⟨(R u113 Z2527 113),(R Z5721 u96 96),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3353,Z6722,Z3353,Z3353⟩⟩,⟨⟨(R u15 Z634 15),(R Z4406 u26 26),(R (R Z7769 u40 40) u104 104),(R u15 Z634 15)⟩,⟨Z1809,(R (R Z5141 u96 96) u106 106),Z1809,Z1809⟩,⟨(R u49 Z2718 49),Z5998,(R u49 Z2718 49),(R u49 Z2718 49)⟩,⟨Z3585,Z6895,Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3813,(R Z7179 u82 82),(R u1 Z45 1)⟩,⟨(R u49 (R u1 Z831 1) 49),(R Z4640 u120 120),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z2104,(R (R Z5514 u26 26) u106 106),Z2104,Z2104⟩,⟨(R Z3015 u106 106),(R Z6232 u82 82),(R Z3015 u106 106),(R Z3015 u106 106)⟩⟩,⟨⟨Z260,(R (R Z4022 u72 72) u106 106),(R (R Z7380 u40 40) u104 104),Z260⟩,⟨Z1280,(R (R Z4835 u72 72) u120 120),Z1280,Z1280⟩,⟨Z2355,(R Z5604 u96 96),Z2355,Z2355⟩,⟨(R u126 (R Z3228 u94 94) 126),(R (R Z6576 u40 40) u104 104),(R u126 (R Z3228 u94 94) 126),(R u126 (R Z3228 u94 94) 126)⟩⟩,⟨⟨Z502,Z4176,(R Z7683 u92 92),Z502⟩,⟨(R (R (R Z1525 u22 22) u26 26) u62 62),(R Z5012 u100 100),(R (R (R Z1525 u22 22) u26 26) u62 62),(R (R (R Z1525 u22 22) u26 26) u62 62)⟩,⟨(R u49 Z2545 49),(R (R Z5758 u100 100) u120 120),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3417,(R (R Z6752 u82 82) u92 92),Z3417,Z3417⟩⟩,⟨⟨Z689,(R Z4444 u106 106),(R (R Z7820 u40 40) u104 104),Z689⟩,⟨Z1887,Z5163,Z1887,Z1887⟩,⟨(R (R Z2775 u22 22) u62 62),(R Z6034 u82 82),(R (R Z2775 u22 22) u62 62),(R (R Z2775 u22 22) u62 62)⟩,⟨Z3635,(R Z6974 u92 92),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3854,(R (R Z7234 u82 82) u92 92),(R u65 Z117 65)⟩,⟨Z943,(R Z4710 u120 120),Z943,Z943⟩,⟨Z2146,(R (R Z5533 u26 26) u96 96),Z2146,Z2146⟩,⟨(R u127 Z3062 127),Z6414,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u15 Z305 15),Z4070,Z7460,(R u15 Z305 15)⟩,⟨Z1345,(R (R Z4869 u72 72) u106 106),Z1345,Z1345⟩,⟨Z2389,(R Z5647 u120 120),Z2389,Z2389⟩,⟨(R u127 Z3254 127),(R (R Z6630 u40 40) u104 104),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u79 Z544 79),(R (R Z4332 u87 87) u100 100),(R Z7710 u94 94),(R u79 Z544 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5054 u120 120),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2598 49),Z5807,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3467,(R Z6829 u94 94),Z3467,Z3467⟩⟩,⟨⟨(R Z718 u94 94),(R Z4486 u106 106),(R Z718 u94 94),(R Z718 u94 94)⟩,⟨Z1920,(R (R (R Z5424 u26 26) u87 87) u106 106),Z1920,Z1920⟩,⟨(R u63 Z2815 63),Z6086,(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3682,(R (R Z7002 u40 40) u104 104),Z3682,Z3682⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3735,Z7058,(R u1 Z14 1)⟩,⟨(R u79 Z747 79),(R Z4534 u96 96),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1967,(R (R Z5455 u87 87) u96 96),Z1967,Z1967⟩,⟨(R u49 Z2930 49),Z6148,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u84 Z175 84),Z3903,(R Z7270 u82 82),(R u84 Z175 84)⟩,⟨(R Z1075 u87 87),(R Z4764 u72 72),(R Z1075 u87 87),(R Z1075 u87 87)⟩,⟨(R u108 Z2275 108),(R (R Z5556 u26 26) u120 120),(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨(R u108 Z3111 108),(R Z6490 u92 92),(R u108 Z3111 108),(R u108 Z3111 108)⟩⟩,⟨⟨(R u1 Z426 1),Z4116,(R (R (R (R Z7636 u40 40) u92 92) u94 94) u104 104),(R u1 Z426 1)⟩,⟨Z1404,(R Z4966 u26 26),Z1404,Z1404⟩,⟨(R u108 Z2493 108),Z5700,(R u108 Z2493 108),(R u108 Z2493 108)⟩,⟨Z3318,Z6668,Z3318,Z3318⟩⟩,⟨⟨(R u108 Z600 108),(R Z4375 u26 26),Z7746,(R u108 Z600 108)⟩,⟨(R Z1761 u100 100),(R Z5111 u26 26),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨Z2664,Z5954,Z2664,Z2664⟩,⟨Z3539,(R (R Z6867 u40 40) u104 104),Z3539,Z3539⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3765,Z7134,(R u65 Z32 65)⟩,⟨(R u15 Z765 15),(R Z4596 u106 106),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z2022,(R (R Z5488 u87 87) u106 106),Z2022,Z2022⟩,⟨(R (R Z2987 u26 26) u62 62),(R Z6204 u82 82),(R (R Z2987 u26 26) u62 62),(R (R Z2987 u26 26) u62 62)⟩⟩,⟨⟨(R u65 Z227 65),(R (R Z3994 u26 26) u72 72),(R Z7343 u94 94),(R u65 Z227 65)⟩,⟨(R Z1256 u26 26),(R (R (R Z4819 u26 26) u72 72) u106 106),(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨Z2329,(R (R Z5581 u26 26) u120 120),Z2329,Z2329⟩,⟨(R u127 Z3166 127),Z6546,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R Z480 u26 26),Z4154,(R (R (R Z7660 u40 40) u92 92) u104 104),(R Z480 u26 26)⟩,⟨Z1470,(R Z4984 u106 106),Z1470,Z1470⟩,⟨(R u113 Z2531 113),(R Z5730 u96 96),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3372,Z6729,Z3372,Z3372⟩⟩,⟨⟨(R u79 Z648 79),(R Z4413 u26 26),(R (R Z7779 u40 40) u104 104),(R u79 Z648 79)⟩,⟨(R Z1814 u100 100),(R Z5148 u100 100),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u113 Z2731 113),(R (R Z6004 u40 40) u104 104),(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3601,(R (R Z6906 u82 82) u94 94),Z3601,Z3601⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3826,(R Z7192 u82 82),(R u65 Z66 65)⟩,⟨(R (R (R Z885 u20 20) u22 22) u26 26),(R (R Z4662 u106 106) u120 120),(R (R (R Z885 u20 20) u22 22) u26 26),(R (R (R Z885 u20 20) u22 22) u26 26)⟩,⟨Z2109,(R Z5519 u26 26),Z2109,Z2109⟩,⟨(R u63 Z3025 63),Z6272,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R Z272 u22 22),(R Z4030 u72 72),(R Z7412 u94 94),(R Z272 u22 22)⟩,⟨Z1286,(R Z4845 u72 72),Z1286,Z1286⟩,⟨Z2363,(R Z5613 u100 100),Z2363,Z2363⟩,⟨(R u63 Z3234 63),Z6590,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R Z509 u106 106),Z4184,(R Z7689 u94 94),(R Z509 u106 106)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5019 u100 100),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2549 49),(R (R Z5770 u100 100) u106 106),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3434,(R (R (R Z6757 u40 40) u82 82) u104 104),Z3434,Z3434⟩⟩,⟨⟨Z693,Z4456,(R (R Z7828 u40 40) u104 104),Z693⟩,⟨Z1896,(R Z5173 u106 106),Z1896,Z1896⟩,⟨(R (R Z2779 u22 22) u62 62),(R Z6054 u92 92),(R (R Z2779 u22 22) u62 62),(R (R Z2779 u22 22) u62 62)⟩,⟨Z3642,(R Z6980 u92 92),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3862,(R (R (R (R Z7241 u40 40) u82 82) u94 94) u104 104),(R u65 Z128 65)⟩,⟨(R Z969 u87 87),(R Z4722 u120 120),(R Z969 u87 87),(R Z969 u87 87)⟩,⟨Z2156,(R (R Z5537 u26 26) u96 96),Z2156,Z2156⟩,⟨Z3073,Z6426,Z3073,Z3073⟩⟩,⟨⟨(R u15 Z315 15),(R Z4078 u96 96),(R (R Z7472 u40 40) u104 104),(R u15 Z315 15)⟩,⟨Z1355,(R (R Z4885 u72 72) u106 106),Z1355,Z1355⟩,⟨Z2401,(R Z5654 u96 96),Z2401,Z2401⟩,⟨(R u127 Z3258 127),(R (R Z6639 u40 40) u104 104),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u79 Z555 79),(R Z4339 u87 87),(R (R (R Z7716 u40 40) u94 94) u104 104),(R u79 Z555 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5092 u87 87) u100 100),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2621 113),Z5833,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3493,(R Z6837 u94 94),Z3493,Z3493⟩⟩,⟨⟨(R Z722 u94 94),Z4496,(R Z722 u94 94),(R Z722 u94 94)⟩,⟨Z1929,(R (R Z5429 u26 26) u87 87),Z1929,Z1929⟩,⟨(R u127 Z2846 127),Z6094,(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3688,Z7014,Z3688,Z3688⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3742,(R Z7108 u92 92),(R u65 Z20 65)⟩,⟨(R u79 Z751 79),(R (R Z4542 u96 96) u120 120),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R Z1971 u104 104),(R (R Z5462 u87 87) u96 96),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u113 Z2943 113),Z6164,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u1 Z195 1),(R Z3934 u100 100),(R (R (R Z7276 u40 40) u82 82) u104 104),(R u1 Z195 1)⟩,⟨(R u88 (R u86 Z1118 86) 88),(R (R (R Z4802 u72 72) u87 87) u96 96),(R u88 (R u86 Z1118 86) 88),(R u88 (R u86 Z1118 86) 88)⟩,⟨(R u108 (R (R Z2290 u100 100) u106 106) 108),(R Z5562 u26 26),(R u108 (R (R Z2290 u100 100) u106 106) 108),(R u108 (R (R Z2290 u100 100) u106 106) 108)⟩,⟨(R u63 Z3136 63),(R (R (R Z6506 u40 40) u94 94) u104 104),(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4134 u26 26),(R (R Z7642 u92 92) u94 94),(R u65 Z440 65)⟩,⟨(R (R Z1418 u20 20) u26 26),(R Z4970 u26 26),(R (R Z1418 u20 20) u26 26),(R (R Z1418 u20 20) u26 26)⟩,⟨(R u49 Z2511 49),(R (R Z5711 u96 96) u100 100),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3324,Z6698,Z3324,Z3324⟩⟩,⟨⟨(R u108 Z609 108),(R Z4387 u26 26),(R (R Z7752 u40 40) u104 104),(R u108 Z609 108)⟩,⟨Z1770,(R Z5117 u100 100),Z1770,Z1770⟩,⟨(R u84 Z2682 84),(R Z5964 u82 82),(R u84 Z2682 84),(R u84 Z2682 84)⟩,⟨Z3553,Z6873,Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3773,(R (R Z7152 u40 40) u104 104),(R u1 Z37 1)⟩,⟨(R u79 Z785 79),Z4608,(R u79 Z785 79),(R u79 Z785 79)⟩,⟨(R Z2028 u104 104),(R Z5499 u87 87),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R (R Z2991 u26 26) u62 62),(R Z6210 u82 82),(R (R Z2991 u26 26) u62 62),(R (R Z2991 u26 26) u62 62)⟩⟩,⟨⟨(R u65 Z238 65),(R Z4002 u72 72),(R Z7351 u94 94),(R u65 Z238 65)⟩,⟨Z1262,(R (R (R Z4823 u26 26) u72 72) u120 120),Z1262,Z1262⟩,⟨Z2344,(R Z5588 u100 100),Z2344,Z2344⟩,⟨(R u126 Z3214 126),Z6558,(R u126 Z3214 126),(R u126 Z3214 126)⟩⟩,⟨⟨(R Z484 u26 26),Z4159,(R (R (R Z7667 u40 40) u92 92) u104 104),(R Z484 u26 26)⟩,⟨Z1492,Z4993,Z1492,Z1492⟩,⟨(R u113 Z2535 113),(R (R Z5747 u96 96) u120 120),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3392,Z6739,Z3392,Z3392⟩⟩,⟨⟨(R u79 Z659 79),Z4422,(R (R Z7797 u40 40) u104 104),(R u79 Z659 79)⟩,⟨Z1822,(R Z5153 u100 100),Z1822,Z1822⟩,⟨(R u113 Z2739 113),Z6018,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3615,(R Z6913 u82 82),Z3615,Z3615⟩⟩⟩,⟨⟨⟨Z88,Z3831,(R (R Z7216 u82 82) u94 94),Z88⟩,⟨(R (R Z889 u22 22) u26 26),Z4678,(R (R Z889 u22 22) u26 26),(R (R Z889 u22 22) u26 26)⟩,⟨(R Z2133 u106 106),(R Z5524 u26 26),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u63 Z3037 63),Z6314,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u86 Z283 86),(R (R Z4038 u72 72) u120 120),(R Z7442 u94 94),(R u86 Z283 86)⟩,⟨(R (R (R Z1336 u82 82) u92 92) u94 94),(R (R (R Z4852 u72 72) u96 96) u106 106),(R (R (R Z1336 u82 82) u92 92) u94 94),(R (R (R Z1336 u82 82) u92 92) u94 94)⟩,⟨(R Z2372 u62 62),Z5621,(R Z2372 u62 62),(R Z2372 u62 62)⟩,⟨(R u63 Z3241 63),(R (R Z6603 u40 40) u104 104),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u15 Z513 15),(R (R Z4316 u26 26) u87 87),(R Z7694 u94 94),(R u15 Z513 15)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5025,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2569 113),(R (R Z5783 u100 100) u120 120),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3452,Z6769,Z3452,Z3452⟩⟩,⟨⟨Z697,Z4464,(R (R Z7832 u40 40) u104 104),Z697⟩,⟨Z1901,Z5183,Z1901,Z1901⟩,⟨(R u126 Z2796 126),Z6068,(R u126 Z2796 126),(R u126 Z2796 126)⟩,⟨Z3651,(R Z6988 u94 94),Z3651,Z3651⟩⟩⟩,⟨⟨⟨Z141,Z3868,(R Z7248 u82 82),Z141⟩,⟨(R u88 (R u84 Z1015 84) 88),(R Z4738 u72 72),(R u88 (R u84 Z1015 84) 88),(R u88 (R u84 Z1015 84) 88)⟩,⟨Z2204,(R (R Z5542 u26 26) u100 100),Z2204,Z2204⟩,⟨Z3086,Z6442,Z3086,Z3086⟩⟩,⟨⟨(R u79 Z344 79),Z4086,(R (R (R Z7581 u40 40) u94 94) u104 104),(R u79 Z344 79)⟩,⟨Z1363,Z4908,Z1363,Z1363⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z5661 u96 96),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3263 127),(R (R Z6644 u40 40) u104 104),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨Z565,(R (R Z4344 u87 87) u106 106),(R Z7727 u94 94),Z565⟩,⟨Z1723,(R Z5098 u87 87),Z1723,Z1723⟩,⟨(R u113 Z2632 113),(R Z5843 u106 106),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3500,Z6842,Z3500,Z3500⟩⟩,⟨⟨(R u15 Z728 15),(R Z4504 u120 120),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1933,(R (R Z5436 u87 87) u106 106),Z1933,Z1933⟩,⟨Z2870,(R Z6102 u82 82),Z2870,Z2870⟩,⟨Z3703,(R (R Z7020 u40 40) u104 104),Z3703,Z3703⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3710,Z7032,(R u1 Z5 1)⟩,⟨(R u15 Z737 15),(R Z4518 u96 96),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨Z1944,(R (R Z5444 u87 87) u100 100),Z1944,Z1944⟩,⟨(R (R Z2884 u24 24) u40 40),Z6130,(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩⟩,⟨⟨Z154,Z3883,(R Z7254 u82 82),Z154⟩,⟨Z1043,(R Z4749 u72 72),Z1043,Z1043⟩,⟨(R u108 Z2218 108),(R (R Z5547 u26 26) u100 100),(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨(R Z3096 u44 44),(R (R (R Z6466 u40 40) u92 92) u104 104),(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z4098,(R (R Z7605 u40 40) u104 104),(R (R Z377 u24 24) u40 40)⟩,⟨(R Z1388 u92 92),(R (R Z4952 u26 26) u87 87),(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨Z2454,Z5676,Z2454,Z2454⟩,⟨(R u63 Z3272 63),(R (R Z6650 u40 40) u104 104),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R Z587 u44 44),(R (R Z4360 u87 87) u120 120),Z7735,(R Z587 u44 44)⟩,⟨Z1733,(R (R Z5104 u26 26) u96 96),Z1733,Z1733⟩,⟨Z2645,(R (R Z5850 u106 106) u120 120),Z2645,Z2645⟩,⟨Z3517,Z6850,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3758,(R Z7118 u94 94),(R u65 Z25 65)⟩,⟨Z758,(R (R Z4564 u100 100) u106 106),Z758,Z758⟩,⟨(R Z1976 u104 104),(R (R Z5471 u87 87) u100 100),(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R u113 Z2955 113),(R (R Z6186 u82 82) u92 92),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u1 Z211 1),Z3954,(R Z7291 u82 82),(R u1 Z211 1)⟩,⟨(R Z1150 u24 24),(R (R Z4811 u72 72) u87 87),(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨Z2295,(R (R (R Z5569 u26 26) u106 106) u120 120),Z2295,Z2295⟩,⟨(R u127 (R u126 Z3152 126) 127),Z6534,(R u127 (R u126 Z3152 126) 127),(R u127 (R u126 Z3152 126) 127)⟩⟩,⟨⟨(R u65 Z450 65),Z4142,(R Z7648 u92 92),(R u65 Z450 65)⟩,⟨Z1455,(R (R Z4976 u26 26) u120 120),Z1455,Z1455⟩,⟨(R u49 Z2524 49),(R (R Z5718 u96 96) u106 106),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3341,(R Z6714 u82 82),Z3341,Z3341⟩⟩,⟨⟨(R u15 Z622 15),(R Z4400 u26 26),Z7764,(R u15 Z622 15)⟩,⟨Z1789,Z5129,Z1789,Z1789⟩,⟨(R u49 Z2705 49),(R Z5982 u92 92),(R u49 Z2705 49),(R u49 Z2705 49)⟩,⟨Z3578,(R Z6890 u94 94),Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3800,Z7168,(R u1 Z42 1)⟩,⟨(R u49 (R u1 Z821 1) 49),Z4628,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z2087,(R (R Z5510 u26 26) u96 96),Z2087,Z2087⟩,⟨(R u126 Z3004 126),(R Z6226 u82 82),(R u126 Z3004 126),(R u126 Z3004 126)⟩⟩,⟨⟨Z251,(R Z4014 u72 72),(R (R Z7363 u40 40) u104 104),Z251⟩,⟨Z1273,(R Z4830 u72 72),Z1273,Z1273⟩,⟨Z2350,(R Z5599 u96 96),Z2350,Z2350⟩,⟨(R u126 (R Z3225 u94 94) 126),Z6570,(R u126 (R Z3225 u94 94) 126),(R u126 (R Z3225 u94 94) 126)⟩⟩,⟨⟨Z496,Z4170,(R Z7674 u92 92),Z496⟩,⟨Z1503,(R (R Z5005 u96 96) u106 106),Z1503,Z1503⟩,⟨(R u49 Z2542 49),(R Z5755 u100 100),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3399,Z6746,Z3399,Z3399⟩⟩,⟨⟨Z677,Z4434,Z7804,Z677⟩,⟨Z1871,Z5160,Z1871,Z1871⟩,⟨Z2753,Z6028,Z2753,Z2753⟩,⟨Z3620,(R (R Z6964 u40 40) u104 104),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3847,(R (R Z7230 u82 82) u92 92),(R u1 Z104 1)⟩,⟨(R Z939 u20 20),(R Z4698 u120 120),(R Z939 u20 20),(R Z939 u20 20)⟩,⟨Z2143,(R (R Z5529 u26 26) u120 120),Z2143,Z2143⟩,⟨(R u127 Z3056 127),(R Z6406 u94 94),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R Z295 u72 72),(R Z4062 u87 87),(R (R Z7454 u40 40) u104 104),(R Z295 u72 72)⟩,⟨Z1341,(R (R Z4864 u72 72) u100 100),Z1341,Z1341⟩,⟨Z2383,(R Z5634 u106 106),Z2383,Z2383⟩,⟨(R u127 Z3251 127),Z6618,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u15 Z531 15),(R (R Z4326 u87 87) u96 96),(R Z7702 u94 94),(R u15 Z531 15)⟩,⟨(R Z1631 u24 24),(R (R Z5039 u106 106) u120 120),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R Z2593 u82 82),(R (R Z5799 u106 106) u120 120),(R Z2593 u82 82),(R Z2593 u82 82)⟩,⟨Z3462,(R Z6823 u92 92),Z3462,Z3462⟩⟩,⟨⟨Z710,Z4480,Z710,Z710⟩,⟨Z1917,(R (R (R Z5421 u26 26) u87 87) u100 100),Z1917,Z1917⟩,⟨(R u63 Z2808 63),(R (R Z6076 u40 40) u104 104),(R u63 Z2808 63),(R u63 Z2808 63)⟩,⟨Z3668,Z6997,Z3668,Z3668⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3722,(R (R (R Z7046 u40 40) u82 82) u104 104),(R u1 Z9 1)⟩,⟨(R u79 Z744 79),(R (R Z4528 u96 96) u106 106),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1958,(R (R Z5451 u87 87) u120 120),Z1958,Z1958⟩,⟨(R u49 Z2920 49),(R (R Z6142 u40 40) u104 104),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R Z164 u20 20),(R Z3894 u72 72),(R Z7264 u82 82),(R Z164 u20 20)⟩,⟨(R u86 Z1057 86),(R (R Z4758 u72 72) u100 100),(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨Z2230,(R Z5553 u26 26),Z2230,Z2230⟩,⟨(R u108 Z3105 108),(R Z6478 u92 92),(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4110 u120 120),(R (R Z7616 u40 40) u104 104),(R u1 Z414 1)⟩,⟨Z1393,(R Z4957 u87 87),Z1393,Z1393⟩,⟨(R Z2478 u40 40),(R Z5689 u106 106),(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨(R u127 (R u126 Z3293 126) 127),Z6660,(R u127 (R u126 Z3293 126) 127),(R u127 (R u126 Z3293 126) 127)⟩⟩,⟨⟨(R Z591 u44 44),(R Z4364 u87 87),(R (R Z7741 u40 40) u104 104),(R Z591 u44 44)⟩,⟨Z1757,(R (R Z5108 u26 26) u106 106),Z1757,Z1757⟩,⟨Z2655,Z5915,Z2655,Z2655⟩,⟨Z3524,(R (R Z6863 u40 40) u104 104),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3762,Z7128,(R u65 Z29 65)⟩,⟨(R u15 Z762 15),(R (R Z4580 u100 100) u120 120),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z2015,(R (R Z5481 u87 87) u106 106),Z2015,Z2015⟩,⟨Z2965,(R Z6196 u82 82),Z2965,Z2965⟩⟩,⟨⟨(R u65 Z221 65),(R Z3980 u72 72),Z7298,(R u65 Z221 65)⟩,⟨Z1235,(R (R (R Z4816 u26 26) u72 72) u100 100),Z1235,Z1235⟩,⟨Z2326,(R Z5577 u26 26),Z2326,Z2326⟩,⟨(R u127 Z3163 127),(R (R Z6542 u40 40) u104 104),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z466,(R Z4149 u100 100),(R Z7654 u92 92),Z466⟩,⟨Z1465,(R Z4981 u100 100),Z1465,Z1465⟩,⟨(R u113 Z2528 113),(R (R Z5722 u96 96) u120 120),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3357,Z6723,Z3357,Z3357⟩⟩,⟨⟨(R u79 Z645 79),(R Z4408 u26 26),Z7770,(R u79 Z645 79)⟩,⟨Z1810,(R Z5144 u96 96),Z1810,Z1810⟩,⟨(R u49 Z2719 49),Z6000,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3589,Z6899,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3814,(R (R (R Z7181 u40 40) u82 82) u104 104),(R u65 Z62 65)⟩,⟨(R u113 (R u65 Z853 65) 113),(R Z4652 u106 106),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z2105,(R Z5516 u26 26),Z2105,Z2105⟩,⟨Z3018,(R (R Z6266 u40 40) u104 104),Z3018,Z3018⟩⟩,⟨⟨Z262,(R (R Z4024 u72 72) u106 106),(R (R Z7381 u40 40) u104 104),Z262⟩,⟨Z1282,(R Z4836 u72 72),Z1282,Z1282⟩,⟨Z2357,(R (R Z5605 u96 96) u120 120),Z2357,Z2357⟩,⟨(R u126 (R Z3229 u94 94) 126),Z6578,(R u126 (R Z3229 u94 94) 126),(R u126 (R Z3229 u94 94) 126)⟩⟩,⟨⟨Z506,(R Z4178 u120 120),(R Z7684 u92 92),Z506⟩,⟨(R (R (R Z1526 u22 22) u26 26) u62 62),(R (R Z5014 u100 100) u106 106),(R (R (R Z1526 u22 22) u26 26) u62 62),(R (R (R Z1526 u22 22) u26 26) u62 62)⟩,⟨(R u49 Z2546 49),(R Z5759 u100 100),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3418,(R (R Z6753 u82 82) u94 94),Z3418,Z3418⟩⟩,⟨⟨Z690,Z4446,(R (R Z7821 u40 40) u104 104),Z690⟩,⟨Z1892,Z5168,Z1892,Z1892⟩,⟨(R Z2776 u22 22),(R Z6036 u82 82),(R Z2776 u22 22),(R Z2776 u22 22)⟩,⟨Z3637,(R (R (R Z6975 u40 40) u92 92) u104 104),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3858,(R (R Z7236 u82 82) u92 92),(R u65 Z118 65)⟩,⟨(R u84 Z951 84),(R Z4712 u120 120),(R u84 Z951 84),(R u84 Z951 84)⟩,⟨Z2153,(R (R Z5534 u26 26) u96 96),Z2153,Z2153⟩,⟨(R u127 Z3063 127),(R (R Z6422 u40 40) u104 104),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u15 Z308 15),Z4072,(R (R Z7468 u40 40) u104 104),(R u15 Z308 15)⟩,⟨Z1349,(R Z4870 u72 72),Z1349,Z1349⟩,⟨(R u126 Z2390 126),Z5648,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨(R u127 Z3255 127),(R (R Z6631 u40 40) u104 104),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u79 Z545 79),(R Z4334 u87 87),(R (R (R Z7712 u40 40) u94 94) u104 104),(R u79 Z545 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5088 u26 26) u87 87),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2607 49),Z5812,(R u49 Z2607 49),(R u49 Z2607 49)⟩,⟨Z3488,(R Z6830 u94 94),Z3488,Z3488⟩⟩,⟨⟨Z719,(R Z4488 u106 106),Z719,Z719⟩,⟨Z1922,(R (R Z5426 u26 26) u87 87),Z1922,Z1922⟩,⟨(R u63 Z2820 63),Z6088,(R u63 Z2820 63),(R u63 Z2820 63)⟩,⟨Z3683,Z7005,Z3683,Z3683⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3737,Z7062,(R u1 Z16 1)⟩,⟨(R u79 Z748 79),(R Z4536 u96 96),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1968,(R (R (R Z5457 u87 87) u96 96) u106 106),Z1968,Z1968⟩,⟨(R u49 Z2932 49),Z6156,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u84 Z181 84),(R Z3915 u87 87),(R (R (R Z7272 u40 40) u82 82) u104 104),(R u84 Z181 84)⟩,⟨(R u88 (R u86 Z1105 86) 88),(R (R (R Z4799 u26 26) u72 72) u87 87),(R u88 (R u86 Z1105 86) 88),(R u88 (R u86 Z1105 86) 88)⟩,⟨(R u108 Z2278 108),(R Z5557 u26 26),(R u108 Z2278 108),(R u108 Z2278 108)⟩,⟨(R u108 Z3114 108),(R Z6494 u94 94),(R u108 Z3114 108),(R u108 Z3114 108)⟩⟩,⟨⟨Z429,(R Z4130 u87 87),(R (R Z7637 u92 92) u94 94),Z429⟩,⟨Z1413,(R Z4967 u26 26),Z1413,Z1413⟩,⟨(R Z2504 u104 104),(R Z5705 u120 120),(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨Z3319,Z6670,Z3319,Z3319⟩⟩,⟨⟨Z602,(R (R Z4378 u26 26) u96 96),(R (R Z7748 u40 40) u104 104),Z602⟩,⟨(R (R Z1762 u100 100) u106 106),(R (R Z5112 u26 26) u120 120),(R (R Z1762 u100 100) u106 106),(R (R Z1762 u100 100) u106 106)⟩,⟨(R Z2669 u20 20),Z5956,(R Z2669 u20 20),(R Z2669 u20 20)⟩,⟨Z3540,(R (R Z6868 u40 40) u104 104),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3767,(R (R Z7138 u40 40) u104 104),(R u65 Z34 65)⟩,⟨(R u15 Z766 15),Z4600,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R Z2024 u104 104),(R (R Z5490 u87 87) u106 106),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R (R Z2988 u26 26) u62 62),(R (R (R Z6206 u40 40) u82 82) u104 104),(R (R Z2988 u26 26) u62 62),(R (R Z2988 u26 26) u62 62)⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z3996 u26 26) u72 72),(R Z7345 u94 94),(R u65 Z232 65)⟩,⟨(R Z1257 u26 26),(R (R Z4820 u26 26) u72 72),(R Z1257 u26 26),(R Z1257 u26 26)⟩,⟨Z2330,(R Z5582 u26 26),Z2330,Z2330⟩,⟨(R u126 Z3208 126),Z6548,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨Z481,Z4155,(R Z7661 u92 92),Z481⟩,⟨Z1471,Z4987,Z1471,Z1471⟩,⟨(R u113 Z2532 113),(R (R Z5734 u96 96) u106 106),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3375,(R Z6731 u82 82),Z3375,Z3375⟩⟩,⟨⟨(R u79 Z656 79),(R Z4414 u26 26),(R (R Z7780 u40 40) u104 104),(R u79 Z656 79)⟩,⟨(R Z1815 u100 100),(R Z5149 u100 100),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u113 Z2732 113),Z6006,(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3602,(R Z6907 u82 82),Z3602,Z3602⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3828,(R Z7193 u82 82),(R u65 Z68 65)⟩,⟨(R (R (R Z886 u20 20) u22 22) u26 26),(R (R Z4664 u106 106) u120 120),(R (R (R Z886 u20 20) u22 22) u26 26),(R (R (R Z886 u20 20) u22 22) u26 26)⟩,⟨Z2121,(R (R Z5521 u26 26) u96 96),Z2121,Z2121⟩,⟨(R u63 Z3031 63),Z6292,(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R Z273 u22 22),(R Z4032 u72 72),(R (R Z7423 u92 92) u94 94),(R Z273 u22 22)⟩,⟨Z1287,(R (R (R Z4849 u72 72) u96 96) u100 100),Z1287,Z1287⟩,⟨Z2366,(R (R Z5614 u100 100) u120 120),Z2366,Z2366⟩,⟨(R u63 Z3235 63),Z6598,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R Z510 u106 106),(R (R Z4313 u26 26) u87 87),(R (R (R Z7690 u40 40) u94 94) u104 104),(R Z510 u106 106)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5021,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2550 49),(R (R Z5772 u100 100) u106 106),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3437,(R Z6758 u82 82),Z3437,Z3437⟩⟩,⟨⟨Z694,(R Z4458 u120 120),(R (R Z7829 u40 40) u104 104),Z694⟩,⟨Z1897,(R Z5174 u106 106),Z1897,Z1897⟩,⟨(R u126 Z2787 126),Z6062,(R u126 Z2787 126),(R u126 Z2787 126)⟩,⟨Z3644,(R Z6982 u94 94),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3863,(R (R Z7244 u82 82) u94 94),(R u65 Z129 65)⟩,⟨(R u88 (R u84 Z1002 84) 88),(R Z4724 u120 120),(R u88 (R u84 Z1002 84) 88),(R u88 (R u84 Z1002 84) 88)⟩,⟨(R Z2159 u44 44),(R (R Z5538 u26 26) u96 96),(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨Z3075,Z6428,Z3075,Z3075⟩⟩,⟨⟨(R u15 Z317 15),(R Z4080 u96 96),(R (R Z7473 u40 40) u104 104),(R u15 Z317 15)⟩,⟨Z1356,(R (R (R Z4886 u72 72) u106 106) u120 120),Z1356,Z1356⟩,⟨(R u63 (R u15 Z2411 15) 63),(R (R Z5656 u96 96) u106 106),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3259 127),(R (R Z6640 u40 40) u104 104),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u79 Z556 79),(R Z4340 u87 87),(R (R (R Z7717 u40 40) u94 94) u104 104),(R u79 Z556 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5093 u87 87),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2622 113),(R Z5835 u120 120),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3495,Z6839,Z3495,Z3495⟩⟩,⟨⟨(R Z723 u94 94),Z4498,(R Z723 u94 94),(R Z723 u94 94)⟩,⟨Z1930,(R (R Z5432 u87 87) u96 96),Z1930,Z1930⟩,⟨(R u127 Z2849 127),Z6096,(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3697,(R (R Z7016 u40 40) u104 104),Z3697,Z3697⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3745,(R (R (R Z7111 u40 40) u92 92) u104 104),(R u65 Z21 65)⟩,⟨(R u79 Z752 79),(R (R Z4544 u96 96) u120 120),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R Z1972 u104 104),(R (R Z5464 u87 87) u100 100),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u113 Z2946 113),(R Z6174 u82 82),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u1 Z199 1),Z3938,(R (R (R Z7277 u40 40) u82 82) u104 104),(R u1 Z199 1)⟩,⟨(R (R u86 (R Z1127 u82 82) 86) u94 94),(R (R (R Z4803 u72 72) u87 87) u100 100),(R (R u86 (R Z1127 u82 82) 86) u94 94),(R (R u86 (R Z1127 u82 82) 86) u94 94)⟩,⟨(R u108 (R Z2291 u106 106) 108),(R (R Z5563 u26 26) u120 120),(R u108 (R Z2291 u106 106) 108),(R u108 (R Z2291 u106 106) 108)⟩,⟨(R u63 Z3137 63),(R (R (R Z6507 u40 40) u94 94) u104 104),(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4135 u26 26),(R Z7643 u92 92),(R u65 Z441 65)⟩,⟨(R (R Z1420 u20 20) u26 26),(R Z4971 u26 26),(R (R Z1420 u20 20) u26 26),(R (R Z1420 u20 20) u26 26)⟩,⟨(R u49 Z2514 49),(R (R Z5712 u96 96) u100 100),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3325,Z6702,Z3325,Z3325⟩⟩,⟨⟨(R Z612 u92 92),(R Z4392 u26 26),(R (R Z7753 u40 40) u104 104),(R Z612 u92 92)⟩,⟨Z1773,Z5118,Z1773,Z1773⟩,⟨(R u84 Z2688 84),Z5970,(R u84 Z2688 84),(R u84 Z2688 84)⟩,⟨Z3557,Z6878,Z3557,Z3557⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3774,(R (R Z7154 u40 40) u104 104),(R u1 Z38 1)⟩,⟨(R u79 Z788 79),(R Z4610 u120 120),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z2029,(R (R Z5503 u87 87) u120 120),Z2029,Z2029⟩,⟨(R u126 Z2992 126),(R Z6212 u82 82),(R u126 Z2992 126),(R u126 Z2992 126)⟩⟩,⟨⟨(R u65 Z239 65),(R Z4004 u72 72),Z7353,(R u65 Z239 65)⟩,⟨Z1264,(R (R Z4824 u26 26) u72 72),Z1264,Z1264⟩,⟨Z2345,Z5589,Z2345,Z2345⟩,⟨(R u126 Z3215 126),Z6562,(R u126 Z3215 126),(R u126 Z3215 126)⟩⟩,⟨⟨(R Z485 u26 26),Z4160,(R (R (R Z7669 u40 40) u92 92) u104 104),(R Z485 u26 26)⟩,⟨(R Z1494 u94 94),Z5000,(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨(R u113 Z2537 113),(R Z5748 u96 96),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3393,(R (R Z6741 u40 40) u104 104),Z3393,Z3393⟩⟩,⟨⟨(R u79 Z660 79),Z4424,(R (R Z7799 u40 40) u104 104),(R u79 Z660 79)⟩,⟨Z1828,(R (R Z5154 u100 100) u120 120),Z1828,Z1828⟩,⟨(R u113 Z2743 113),Z6019,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3616,(R Z6921 u94 94),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3832,(R (R (R Z7220 u40 40) u82 82) u104 104),(R u1 Z89 1)⟩,⟨Z917,Z4680,Z917,Z917⟩,⟨(R Z2134 u106 106),(R (R Z5525 u26 26) u106 106),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u127 Z3045 127),(R (R Z6322 u40 40) u104 104),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u86 Z290 86),(R (R Z4040 u72 72) u120 120),Z7444,(R u86 Z290 86)⟩,⟨(R (R Z1337 u92 92) u94 94),(R (R Z4855 u72 72) u96 96),(R (R Z1337 u92 92) u94 94),(R (R Z1337 u92 92) u94 94)⟩,⟨Z2376,(R Z5622 u120 120),Z2376,Z2376⟩,⟨(R u63 Z3247 63),(R (R Z6604 u40 40) u104 104),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u15 Z517 15),(R Z4318 u87 87),(R Z7695 u94 94),(R u15 Z517 15)⟩,⟨Z1619,(R Z5026 u120 120),Z1619,Z1619⟩,⟨(R u113 Z2570 113),(R Z5784 u100 100),(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3455,Z6773,Z3455,Z3455⟩⟩,⟨⟨Z702,(R Z4470 u96 96),Z7837,Z702⟩,⟨Z1905,(R Z5190 u120 120),Z1905,Z1905⟩,⟨(R u126 (R u86 Z2797 86) 126),Z6070,(R u126 (R u86 Z2797 86) 126),(R u126 (R u86 Z2797 86) 126)⟩,⟨Z3654,(R Z6990 u94 94),Z3654,Z3654⟩⟩⟩,⟨⟨⟨Z146,Z3875,(R Z7249 u82 82),Z146⟩,⟨(R (R u84 (R Z1020 u82 82) 84) u92 92),(R (R Z4740 u72 72) u96 96),(R (R u84 (R Z1020 u82 82) 84) u92 92),(R (R u84 (R Z1020 u82 82) 84) u92 92)⟩,⟨(R Z2211 u44 44),(R (R Z5543 u26 26) u100 100),(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨Z3089,Z6446,Z3089,Z3089⟩⟩,⟨⟨(R (R Z349 u72 72) u87 87),Z4087,(R Z7584 u94 94),(R (R Z349 u72 72) u87 87)⟩,⟨Z1364,(R Z4910 u96 96),Z1364,Z1364⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z5663 u100 100),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3264,(R (R Z6645 u40 40) u104 104),Z3264,Z3264⟩⟩,⟨⟨Z573,(R Z4348 u87 87),(R Z7728 u94 94),Z573⟩,⟨Z1726,(R (R Z5099 u87 87) u120 120),Z1726,Z1726⟩,⟨(R u113 Z2633 113),(R (R Z5844 u106 106) u120 120),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3501,Z6844,Z3501,Z3501⟩⟩,⟨⟨(R u15 Z730 15),Z4506,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1934,(R Z5439 u87 87),Z1934,Z1934⟩,⟨(R Z2880 u40 40),(R Z6104 u82 82),(R Z2880 u40 40),(R Z2880 u40 40)⟩,⟨Z3704,(R (R Z7021 u40 40) u104 104),Z3704,Z3704⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3716,(R (R Z7041 u82 82) u92 92),(R u1 Z6 1)⟩,⟨(R u15 Z741 15),(R Z4519 u96 96),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1955,(R Z5445 u87 87),Z1955,Z1955⟩,⟨(R (R Z2885 u24 24) u40 40),Z6134,(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩⟩,⟨⟨Z156,Z3884,(R Z7255 u82 82),Z156⟩,⟨(R Z1045 u22 22),(R (R Z4753 u72 72) u87 87),(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨(R u108 Z2219 108),(R (R (R Z5548 u26 26) u100 100) u120 120),(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨(R Z3097 u44 44),(R (R (R Z6467 u40 40) u92 92) u104 104),(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z4100,Z7608,(R (R Z378 u24 24) u40 40)⟩,⟨(R Z1389 u92 92),(R Z4953 u87 87),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨(R (R Z2475 u40 40) u44 44),(R Z5677 u120 120),(R (R Z2475 u40 40) u44 44),(R (R Z2475 u40 40) u44 44)⟩,⟨(R u63 Z3273 63),(R (R Z6651 u40 40) u104 104),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R Z588 u44 44),(R Z4361 u87 87),Z7737,(R Z588 u44 44)⟩,⟨Z1735,(R (R Z5105 u26 26) u100 100),Z1735,Z1735⟩,⟨Z2647,(R Z5869 u120 120),Z2647,Z2647⟩,⟨Z3519,Z6852,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3759,(R (R (R Z7121 u40 40) u94 94) u104 104),(R u65 Z26 65)⟩,⟨(R u15 Z759 15),(R Z4568 u100 100),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1977,(R Z5477 u87 87),Z1977,Z1977⟩,⟨(R u113 Z2956 113),(R (R Z6190 u82 82) u94 94),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u1 Z212 1),(R Z3974 u72 72),(R Z7292 u82 82),(R u1 Z212 1)⟩,⟨(R Z1151 u24 24),(R (R Z4813 u26 26) u72 72),(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨Z2300,(R (R Z5570 u26 26) u106 106),Z2300,Z2300⟩,⟨(R u127 (R u126 Z3153 126) 127),Z6536,(R u127 (R u126 Z3153 126) 127),(R u127 (R u126 Z3153 126) 127)⟩⟩,⟨⟨(R u65 Z452 65),Z4144,(R Z7649 u92 92),(R u65 Z452 65)⟩,⟨Z1456,(R Z4977 u26 26),Z1456,Z1456⟩,⟨(R u113 Z2525 113),(R Z5719 u96 96),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3351,(R Z6719 u92 92),Z3351,Z3351⟩⟩,⟨⟨(R u15 Z630 15),(R Z4401 u26 26),Z7766,(R u15 Z630 15)⟩,⟨Z1791,(R (R Z5138 u96 96) u100 100),Z1791,Z1791⟩,⟨(R u49 Z2706 49),Z5990,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3581,Z6891,Z3581,Z3581⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3809,(R (R Z7177 u82 82) u94 94),(R u1 Z43 1)⟩,⟨(R u49 (R u1 Z827 1) 49),Z4632,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z2089,(R (R Z5511 u26 26) u100 100),Z2089,Z2089⟩,⟨Z3006,(R Z6228 u82 82),Z3006,Z3006⟩⟩,⟨⟨Z256,(R Z4016 u72 72),Z7364,Z256⟩,⟨Z1274,(R (R Z4831 u72 72) u106 106),Z1274,Z1274⟩,⟨Z2352,(R Z5600 u96 96),Z2352,Z2352⟩,⟨(R u126 (R Z3226 u94 94) 126),(R (R Z6574 u40 40) u104 104),(R u126 (R Z3226 u94 94) 126),(R u126 (R Z3226 u94 94) 126)⟩⟩,⟨⟨Z497,Z4172,(R Z7677 u92 92),Z497⟩,⟨(R (R Z1521 u22 22) u26 26),(R Z5008 u96 96),(R (R Z1521 u22 22) u26 26),(R (R Z1521 u22 22) u26 26)⟩,⟨(R u49 Z2543 49),(R Z5756 u100 100),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3403,Z6747,Z3403,Z3403⟩⟩,⟨⟨Z679,Z4436,Z7813,Z679⟩,⟨Z1873,Z5161,Z1873,Z1873⟩,⟨Z2756,Z6030,Z2756,Z2756⟩,⟨Z3632,(R (R Z6971 u92 92) u94 94),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3848,(R (R (R (R Z7231 u40 40) u82 82) u92 92) u104 104),(R u65 Z115 65)⟩,⟨(R Z940 u20 20),(R Z4700 u120 120),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z2144,(R Z5530 u26 26),Z2144,Z2144⟩,⟨(R u127 Z3057 127),Z6410,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z300,(R Z4064 u87 87),Z7455,Z300⟩,⟨Z1343,(R (R (R Z4865 u72 72) u100 100) u120 120),Z1343,Z1343⟩,⟨(R u126 Z2384 126),(R (R Z5635 u106 106) u120 120),(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨(R u127 Z3252 127),Z6622,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u79 Z539 79),(R (R Z4328 u87 87) u96 96),(R (R (R Z7705 u40 40) u94 94) u104 104),(R u79 Z539 79)⟩,⟨Z1659,(R Z5040 u106 106),Z1659,Z1659⟩,⟨Z2594,(R Z5800 u106 106),Z2594,Z2594⟩,⟨Z3464,(R Z6825 u92 92),Z3464,Z3464⟩⟩,⟨⟨Z712,Z4482,Z712,Z712⟩,⟨Z1918,(R (R Z5422 u26 26) u87 87),Z1918,Z1918⟩,⟨(R u63 Z2811 63),Z6078,(R u63 Z2811 63),(R u63 Z2811 63)⟩,⟨Z3670,Z6999,Z3670,Z3670⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3724,(R Z7047 u82 82),(R u1 Z10 1)⟩,⟨(R u79 Z745 79),(R Z4530 u96 96),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1959,(R Z5452 u87 87),Z1959,Z1959⟩,⟨(R u49 Z2921 49),(R (R Z6143 u40 40) u104 104),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R Z165 u20 20),(R Z3895 u72 72),(R (R (R Z7265 u40 40) u82 82) u104 104),(R Z165 u20 20)⟩,⟨(R u86 Z1058 86),(R Z4759 u72 72),(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨Z2241,(R Z5554 u26 26),Z2241,Z2241⟩,⟨Z3108,(R Z6482 u92 92),Z3108,Z3108⟩⟩,⟨⟨(R u1 Z415 1),(R Z4112 u120 120),(R (R Z7633 u92 92) u94 94),(R u1 Z415 1)⟩,⟨Z1400,(R (R Z4959 u87 87) u106 106),Z1400,Z1400⟩,⟨(R (R Z2479 u40 40) u44 44),(R (R Z5690 u106 106) u120 120),(R (R Z2479 u40 40) u44 44),(R (R Z2479 u40 40) u44 44)⟩,⟨(R u127 Z3296 127),Z6662,(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨Z593,(R Z4372 u26 26),Z7742,Z593⟩,⟨(R (R Z1759 u100 100) u106 106),(R Z5109 u26 26),(R (R Z1759 u100 100) u106 106),(R (R Z1759 u100 100) u106 106)⟩,⟨Z2658,(R (R Z5926 u40 40) u104 104),Z2658,Z2658⟩,⟨Z3525,(R (R Z6865 u40 40) u104 104),Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3763,(R (R Z7130 u40 40) u104 104),(R u65 Z30 65)⟩,⟨(R u15 Z763 15),(R Z4593 u106 106),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z2016,(R Z5484 u87 87),Z2016,Z2016⟩,⟨Z2968,(R Z6198 u82 82),Z2968,Z2968⟩⟩,⟨⟨(R u65 Z225 65),(R (R Z3990 u72 72) u87 87),(R Z7321 u94 94),(R u65 Z225 65)⟩,⟨Z1247,(R (R Z4817 u26 26) u72 72),Z1247,Z1247⟩,⟨Z2327,(R (R Z5578 u26 26) u120 120),Z2327,Z2327⟩,⟨(R u127 Z3164 127),(R (R Z6543 u40 40) u104 104),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z472,(R Z4152 u100 100),(R Z7657 u92 92),Z472⟩,⟨Z1466,Z4982,Z1466,Z1466⟩,⟨(R u113 Z2529 113),(R Z5723 u96 96),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3359,(R (R Z6724 u40 40) u104 104),Z3359,Z3359⟩⟩,⟨⟨(R u79 Z646 79),(R (R Z4410 u26 26) u120 120),(R (R Z7776 u40 40) u104 104),(R u79 Z646 79)⟩,⟨(R Z1812 u100 100),(R (R Z5145 u96 96) u120 120),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨Z2724,(R (R Z6002 u40 40) u104 104),Z2724,Z2724⟩,⟨Z3591,Z6900,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3817,(R (R Z7190 u82 82) u92 92),(R u65 Z63 65)⟩,⟨(R u113 (R u65 Z856 65) 113),(R Z4656 u106 106),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z2107,(R Z5517 u26 26),Z2107,Z2107⟩,⟨(R u63 Z3023 63),(R (R Z6267 u40 40) u104 104),(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R Z270 u22 22),(R Z4026 u72 72),(R (R Z7382 u40 40) u104 104),(R Z270 u22 22)⟩,⟨Z1283,(R (R Z4838 u72 72) u96 96),Z1283,Z1283⟩,⟨Z2359,(R Z5608 u100 100),Z2359,Z2359⟩,⟨(R u63 Z3232 63),Z6580,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R Z507 u106 106),(R Z4180 u120 120),(R Z7685 u92 92),(R Z507 u106 106)⟩,⟨Z1553,(R Z5017 u100 100),Z1553,Z1553⟩,⟨(R u49 Z2547 49),(R (R Z5768 u100 100) u106 106),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3420,(R Z6754 u82 82),Z3420,Z3420⟩⟩,⟨⟨Z691,Z4448,(R (R Z7822 u40 40) u104 104),Z691⟩,⟨Z1893,(R Z5169 u120 120),Z1893,Z1893⟩,⟨(R (R Z2777 u22 22) u62 62),Z6040,(R (R Z2777 u22 22) u62 62),(R (R Z2777 u22 22) u62 62)⟩,⟨Z3639,(R Z6978 u92 92),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3860,(R (R Z7237 u82 82) u92 92),(R u65 Z126 65)⟩,⟨(R u84 Z952 84),Z4714,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z2154,(R (R (R Z5535 u26 26) u96 96) u106 106),Z2154,Z2154⟩,⟨Z3068,(R (R Z6423 u40 40) u104 104),Z3068,Z3068⟩⟩,⟨⟨(R u15 Z309 15),Z4074,(R (R Z7470 u40 40) u104 104),(R u15 Z309 15)⟩,⟨Z1350,(R Z4874 u72 72),Z1350,Z1350⟩,⟨(R u126 Z2394 126),(R Z5650 u120 120),(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨(R u127 Z3256 127),(R (R Z6632 u40 40) u104 104),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u79 Z550 79),(R Z4336 u87 87),(R (R (R Z7714 u40 40) u94 94) u104 104),(R u79 Z550 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5089 u87 87),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2609 49),(R Z5814 u120 120),(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3489,(R (R (R Z6832 u40 40) u94 94) u104 104),Z3489,Z3489⟩⟩,⟨⟨(R Z720 u94 94),Z4492,(R Z720 u94 94),(R Z720 u94 94)⟩,⟨Z1923,(R (R Z5427 u26 26) u87 87),Z1923,Z1923⟩,⟨(R u63 Z2824 63),Z6090,(R u63 Z2824 63),(R u63 Z2824 63)⟩,⟨Z3684,(R (R Z7009 u40 40) u104 104),Z3684,Z3684⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3738,Z7067,(R u1 Z18 1)⟩,⟨(R u79 Z749 79),(R Z4538 u96 96),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1969,(R (R Z5460 u87 87) u96 96),Z1969,Z1969⟩,⟨Z2935,Z6158,Z2935,Z2935⟩⟩,⟨⟨(R (R Z189 u72 72) u100 100),(R Z3930 u96 96),(R (R (R Z7274 u40 40) u82 82) u104 104),(R (R Z189 u72 72) u100 100)⟩,⟨(R u88 (R u86 Z1106 86) 88),(R (R Z4800 u72 72) u87 87),(R u88 (R u86 Z1106 86) 88),(R u88 (R u86 Z1106 86) 88)⟩,⟨(R u108 Z2287 108),(R (R Z5559 u26 26) u106 106),(R u108 Z2287 108),(R u108 Z2287 108)⟩,⟨(R Z3119 u92 92),(R Z6496 u94 94),(R Z3119 u92 92),(R Z3119 u92 92)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4132 u87 87),(R (R Z7639 u92 92) u94 94),(R u65 Z434 65)⟩,⟨(R (R Z1415 u20 20) u26 26),(R (R Z4968 u26 26) u96 96),(R (R Z1415 u20 20) u26 26),(R (R Z1415 u20 20) u26 26)⟩,⟨(R u49 Z2509 49),(R (R Z5708 u96 96) u100 100),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3320,Z6672,Z3320,Z3320⟩⟩,⟨⟨(R u108 Z604 108),(R (R Z4380 u26 26) u96 96),(R (R Z7750 u40 40) u104 104),(R u108 Z604 108)⟩,⟨(R Z1763 u106 106),(R Z5113 u26 26),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R Z2670 u20 20),Z5959,(R Z2670 u20 20),(R Z2670 u20 20)⟩,⟨Z3542,Z6870,Z3542,Z3542⟩⟩⟩,⟨⟨⟨Z35,Z3769,Z7142,Z35⟩,⟨(R u15 Z767 15),Z4604,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R Z2025 u104 104),(R (R (R Z5491 u87 87) u106 106) u120 120),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R Z2989 u26 26),(R (R (R Z6207 u40 40) u82 82) u104 104),(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨(R u65 Z233 65),(R Z3998 u72 72),(R (R (R Z7346 u40 40) u94 94) u104 104),(R u65 Z233 65)⟩,⟨(R Z1259 u26 26),(R (R Z4821 u26 26) u72 72),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2342,(R (R Z5584 u26 26) u120 120),Z2342,Z2342⟩,⟨(R u126 Z3209 126),Z6554,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R Z482 u26 26),Z4156,(R Z7663 u92 92),(R Z482 u26 26)⟩,⟨Z1490,(R Z4988 u120 120),Z1490,Z1490⟩,⟨(R u113 Z2533 113),(R (R (R Z5735 u96 96) u106 106) u120 120),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3378,(R Z6736 u92 92),Z3378,Z3378⟩⟩,⟨⟨(R u79 Z657 79),(R Z4415 u26 26),(R (R Z7781 u40 40) u104 104),(R u79 Z657 79)⟩,⟨Z1817,(R (R Z5150 u100 100) u106 106),Z1817,Z1817⟩,⟨(R u113 Z2733 113),Z6008,(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3613,(R Z6909 u82 82),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3829,(R Z7194 u82 82),(R u65 Z70 65)⟩,⟨(R (R Z887 u20 20) u22 22),(R Z4668 u106 106),(R (R Z887 u20 20) u22 22),(R (R Z887 u20 20) u22 22)⟩,⟨(R Z2130 u106 106),(R (R Z5522 u26 26) u100 100),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u63 Z3035 63),(R Z6302 u92 92),(R u63 Z3035 63),(R u63 Z3035 63)⟩⟩,⟨⟨(R u86 Z281 86),(R Z4034 u72 72),(R Z7431 u92 92),(R u86 Z281 86)⟩,⟨Z1324,(R (R Z4850 u72 72) u96 96),Z1324,Z1324⟩,⟨(R Z2369 u62 62),(R Z5615 u100 100),(R Z2369 u62 62),(R Z2369 u62 62)⟩,⟨(R u63 Z3237 63),Z6600,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R Z511 u106 106),(R (R Z4314 u26 26) u87 87),(R Z7691 u94 94),(R Z511 u106 106)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5022 u106 106),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2551 49),(R (R Z5776 u100 100) u120 120),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3439,(R Z6761 u82 82),Z3439,Z3439⟩⟩,⟨⟨Z695,(R Z4460 u120 120),(R (R Z7830 u40 40) u104 104),Z695⟩,⟨Z1899,(R (R Z5175 u106 106) u120 120),Z1899,Z1899⟩,⟨(R u126 (R u86 Z2788 86) 126),Z6064,(R u126 (R u86 Z2788 86) 126),(R u126 (R u86 Z2788 86) 126)⟩,⟨Z3645,(R (R (R Z6985 u40 40) u94 94) u104 104),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3864,(R (R Z7245 u82 82) u94 94),(R u65 Z130 65)⟩,⟨(R u88 (R u84 Z1003 84) 88),(R Z4733 u72 72),(R u88 (R u84 Z1003 84) 88),(R u88 (R u84 Z1003 84) 88)⟩,⟨(R Z2162 u44 44),(R (R (R Z5539 u26 26) u96 96) u120 120),(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨Z3080,Z6434,Z3080,Z3080⟩⟩,⟨⟨(R u15 Z320 15),(R Z4084 u100 100),(R (R Z7567 u92 92) u94 94),(R u15 Z320 15)⟩,⟨Z1357,(R (R Z4887 u72 72) u106 106),Z1357,Z1357⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z5659 u96 96),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3260 127),(R (R Z6642 u40 40) u104 104),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u79 Z557 79),(R (R Z4342 u87 87) u106 106),(R Z7719 u94 94),(R u79 Z557 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5094 u87 87),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2623 113),(R Z5838 u106 106),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3496,Z6840,Z3496,Z3496⟩⟩,⟨⟨(R u15 Z726 15),Z4500,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1931,(R (R Z5433 u87 87) u100 100),Z1931,Z1931⟩,⟨(R (R Z2855 u87 87) u120 120),Z6098,(R (R Z2855 u87 87) u120 120),(R (R Z2855 u87 87) u120 120)⟩,⟨Z3699,(R (R Z7018 u40 40) u104 104),Z3699,Z3699⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3746,(R Z7112 u92 92),(R u65 Z22 65)⟩,⟨(R u79 Z753 79),(R Z4546 u96 96),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R Z1973 u104 104),(R (R (R Z5466 u87 87) u100 100) u106 106),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u113 Z2947 113),(R Z6182 u82 82),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3939,(R Z7279 u82 82),(R u1 Z200 1)⟩,⟨Z1141,(R (R (R Z4806 u72 72) u87 87) u106 106),Z1141,Z1141⟩,⟨(R u108 (R (R Z2292 u100 100) u106 106) 108),(R (R Z5566 u26 26) u106 106),(R u108 (R (R Z2292 u100 100) u106 106) 108),(R u108 (R (R Z2292 u100 100) u106 106) 108)⟩,⟨(R u63 Z3139 63),(R Z6510 u94 94),(R u63 Z3139 63),(R u63 Z3139 63)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4136 u26 26),(R Z7644 u92 92),(R u65 Z446 65)⟩,⟨Z1447,(R (R Z4972 u26 26) u106 106),Z1447,Z1447⟩,⟨(R u49 Z2515 49),(R (R Z5713 u96 96) u100 100),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3326,Z6706,Z3326,Z3326⟩⟩,⟨⟨Z618,(R (R Z4393 u26 26) u106 106),Z7755,Z618⟩,⟨Z1786,(R Z5120 u106 106),Z1786,Z1786⟩,⟨(R (R Z2694 u100 100) u120 120),Z5978,(R (R Z2694 u100 100) u120 120),(R (R Z2694 u100 100) u120 120)⟩,⟨Z3559,Z6880,Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3793,(R (R Z7155 u40 40) u104 104),(R u1 Z39 1)⟩,⟨(R u79 Z791 79),(R Z4612 u120 120),(R u79 Z791 79),(R u79 Z791 79)⟩,⟨Z2083,(R Z5504 u87 87),Z2083,Z2083⟩,⟨Z2995,(R Z6218 u82 82),Z2995,Z2995⟩⟩,⟨⟨Z244,(R (R Z4006 u72 72) u96 96),(R (R Z7355 u40 40) u104 104),Z244⟩,⟨Z1265,(R (R Z4827 u72 72) u96 96),Z1265,Z1265⟩,⟨Z2347,(R Z5591 u106 106),Z2347,Z2347⟩,⟨(R u126 Z3217 126),Z6564,(R u126 Z3217 126),(R u126 Z3217 126)⟩⟩,⟨⟨Z486,(R Z4164 u106 106),(R (R (R Z7670 u40 40) u92 92) u104 104),Z486⟩,⟨(R Z1495 u94 94),(R (R Z5002 u96 96) u100 100),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u113 Z2538 113),(R (R Z5750 u96 96) u120 120),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3394,Z6742,Z3394,Z3394⟩⟩,⟨⟨Z669,(R Z4426 u96 96),(R (R Z7800 u40 40) u104 104),Z669⟩,⟨Z1834,(R Z5155 u100 100),Z1834,Z1834⟩,⟨(R u113 Z2744 113),Z6022,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3617,(R (R Z6925 u40 40) u104 104),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3837,(R (R (R Z7227 u82 82) u92 92) u94 94),(R u1 Z91 1)⟩,⟨Z934,(R Z4682 u120 120),Z934,Z934⟩,⟨Z2135,(R Z5526 u26 26),Z2135,Z2135⟩,⟨(R u127 Z3049 127),(R (R Z6323 u40 40) u104 104),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z291,(R Z4042 u72 72),(R (R Z7446 u40 40) u104 104),Z291⟩,⟨(R (R Z1338 u82 82) u92 92),(R (R Z4857 u72 72) u96 96),(R (R Z1338 u82 82) u92 92),(R (R Z1338 u82 82) u92 92)⟩,⟨(R u126 Z2377 126),Z5623,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨(R u127 Z3248 127),Z6608,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u15 Z518 15),(R Z4320 u87 87),(R Z7696 u94 94),(R u15 Z518 15)⟩,⟨(R Z1627 u24 24),Z5027,(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u113 Z2572 113),(R (R Z5786 u100 100) u120 120),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3456,Z6778,Z3456,Z3456⟩⟩,⟨⟨Z704,(R Z4472 u96 96),Z7838,Z704⟩,⟨Z1906,(R (R Z5418 u26 26) u87 87),Z1906,Z1906⟩,⟨(R u86 Z2798 86),(R (R Z6073 u40 40) u104 104),(R u86 Z2798 86),(R u86 Z2798 86)⟩,⟨Z3658,Z6993,Z3658,Z3658⟩⟩⟩,⟨⟨⟨Z148,Z3880,(R (R (R Z7250 u40 40) u82 82) u104 104),Z148⟩,⟨Z1023,(R (R Z4741 u72 72) u100 100),Z1023,Z1023⟩,⟨(R Z2212 u44 44),(R (R (R Z5544 u26 26) u100 100) u106 106),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R Z3092 u44 44),(R Z6454 u92 92),(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨(R Z374 u24 24),Z4088,(R Z7586 u94 94),(R Z374 u24 24)⟩,⟨Z1366,(R Z4911 u100 100),Z1366,Z1366⟩,⟨(R u127 (R u79 Z2443 79) 127),(R (R Z5669 u100 100) u120 120),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u63 Z3269 63),(R (R Z6646 u40 40) u104 104),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨Z579,(R Z4352 u87 87),(R Z7730 u94 94),Z579⟩,⟨Z1727,(R Z5100 u87 87),Z1727,Z1727⟩,⟨(R u113 Z2634 113),(R Z5845 u106 106),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3503,Z6845,Z3503,Z3503⟩⟩,⟨⟨(R u15 Z731 15),(R (R Z4513 u96 96) u100 100),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1941,(R (R Z5440 u87 87) u120 120),Z1941,Z1941⟩,⟨(R Z2881 u24 24),Z6110,(R Z2881 u24 24),(R Z2881 u24 24)⟩,⟨Z3706,Z7023,Z3706,Z3706⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36481 ok36481)
