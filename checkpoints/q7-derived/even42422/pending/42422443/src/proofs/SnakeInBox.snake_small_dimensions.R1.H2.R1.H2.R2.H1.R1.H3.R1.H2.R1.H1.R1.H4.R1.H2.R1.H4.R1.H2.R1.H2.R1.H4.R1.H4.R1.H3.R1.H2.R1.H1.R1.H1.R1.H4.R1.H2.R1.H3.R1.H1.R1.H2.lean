import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1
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
private def s34263 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3408159) (lf 1004418179583852624) (lf 57349)) (node (lf 88859811084653856798556166) (lf 1080983768276009050) (lf 909828285704781880) (lf 88859811084653856798556166)) (node (lf 58829979639883) (lf 981877083783921704) (lf 58829979639883) (lf 58829979639883)) (node (lf 1990851) (lf 8855419050058031251528) (lf 1990851) (lf 1990851))) (node (node (lf 9597722763) (lf 3162451) (lf 8560090967907697573900) (lf 9597722763)) (node (lf 33538124849165) (lf 14362001424) (lf 1044950569250914386) (lf 33538124849165)) (node (lf 101553310987325458780586000) (lf 8265042159511796252716) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 1958123) (lf 1004384090159480844) (lf 1958123) (lf 1958123))) (node (node (lf 10182981046450943836164) (lf 1597456) (lf 846758099712180244) (lf 10182981046450943836164)) (node (lf 93696104730989123407757334) (lf 756690503600504860) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 48934106488855) (lf 136351656640566) (lf 48934106488855) (lf 48934106488855)) (node (lf 13724936101522781798484) (lf 860280998322323492) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 121508719763613) (lf 1597516) (lf 909817290588504100) (lf 121508719763613)) (node (lf 138551150084252) (lf 94569274638376) (lf 138551150084252) (lf 138551150084252)) (node (lf 51132995575837) (lf 102259682181178) (lf 51132995575837) (lf 51132995575837)) (node (lf 1007679) (lf 1004411580500721714) (lf 1007679) (lf 1007679)))) (node (node (node (lf 1597575) (lf 3260715) (lf 115461539659858) (lf 1597575)) (node (lf 2751782949) (lf 954848888546885648) (lf 7674737350748855124028) (lf 2751782949)) (node (lf 5167996941) (lf 8265105207707556298792) (lf 5167996941) (lf 5167996941)) (node (lf 6912794663) (lf 981902372551442508) (lf 6912794663) (lf 6912794663))) (node (node (lf 81000834017446539126980612) (lf 3490139) (lf 7453376395475658784780) (lf 81000834017446539126980612)) (node (lf 131403384971407) (lf 119852807749648) (lf 131403384971407) (lf 131403384971407)) (node (lf 50033483997203) (lf 8265123224305089069100) (lf 50033483997203) (lf 50033483997203)) (node (lf 138554573144292) (lf 1004411577950584844) (lf 138554573144292) (lf 138554573144292))) (node (node (lf 1761431) (lf 138551552344080) (lf 945837293393559572) (lf 1761431)) (node (lf 66524816023607) (lf 783712101364776988) (lf 66524816023607) (lf 66524816023607)) (node (lf 66526963769431) (lf 15033172032) (lf 66526963769431) (lf 66526963769431)) (node (lf 2039929) (lf 945846088077295652) (lf 2039929) (lf 2039929))) (node (node (lf 1319067) (lf 1116999922454822970) (lf 6936804525309719674918) (lf 1319067)) (node (lf 6778626121) (lf 7822203205952626606120) (lf 6778626121) (lf 6778626121)) (node (lf 1135030266232520860) (lf 981894675969933376) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 1827007) (lf 1004413779926663224) (lf 1827007) (lf 1827007)))) (node (node (node (lf 1351813) (lf 3244349) (lf 122610311397468) (lf 1351813)) (node (lf 15637749925) (lf 1080956277062172688) (lf 1044938474623008828) (lf 15637749925)) (node (lf 114912858300559) (lf 783720898263105580) (lf 114912858300559) (lf 114912858300559)) (node (lf 66528037642313) (lf 8265105228598277226574) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 11745222795) (lf 3309929) (lf 945832895347048460) (lf 11745222795)) (node (lf 7583686673) (lf 117653516156944) (lf 7583686673) (lf 7583686673)) (node (lf 8043744303020015894674) (lf 136351119769646) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 16040943823) (lf 105012756643852) (lf 16040943823) (lf 16040943823))) (node (node (lf 6107144219) (lf 92369916002344) (lf 6936741473815424745508) (lf 6107144219)) (node (lf 138001394393267) (lf 8264979100320919928860) (lf 138001394393267) (lf 138001394393267)) (node (lf 104576584825608357357895706) (lf 16107044940) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 2056315) (lf 1004396186532397094) (lf 2056315) (lf 2056315))) (node (node (lf 6509830173) (lf 113262784528460) (lf 6936804527508742930474) (lf 6509830173)) (node (lf 127007486189767) (lf 131952670539816) (lf 127007486189767) (lf 127007486189767)) (node (lf 106389051217826615441096736) (lf 981901273039798336) (lf 106389051217826615441096736) (lf 106389051217826615441096736)) (node (lf 17249018097) (lf 105015977639996) (lf 17249018097) (lf 17249018097)))) (node (node (node (lf 11208417415) (lf 3490121) (lf 6936714439023520940044) (lf 11208417415)) (node (lf 129205167055019) (lf 11677319184) (lf 8117504252211544850506) (lf 129205167055019)) (node (lf 62127843434569) (lf 819749695282135084) (lf 62127843434569) (lf 62127843434569)) (node (lf 136904835899593) (lf 9150593983432754987092) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 5570256915) (lf 3375485) (lf 747678909788897300) (lf 5570256915)) (node (lf 11289920813158002606098) (lf 981902372551442448) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 64327403610133) (lf 927837185985052718) (lf 64327403610133) (lf 64327403610133)) (node (lf 7852679251) (lf 909808494965243924) (lf 7852679251) (lf 7852679251))) (node (node (lf 51129237020685) (lf 1116999921515298860) (lf 7305757420083579682852) (lf 51129237020685)) (node (lf 33539064438813) (lf 981870486714155036) (lf 33539064438813) (lf 33539064438813)) (node (lf 53332555817037) (lf 136354072559706) (lf 53332555817037) (lf 53332555817037)) (node (lf 68727329235005) (lf 860285396771553322) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 10773348923201055662114) (lf 1135020368882270286) (lf 7748461271151486107698) (lf 10773348923201055662114)) (node (lf 7047028807) (lf 963862685005905960) (lf 7047028807) (lf 7047028807)) (node (lf 942187) (lf 1008916274136842312) (lf 942187) (lf 942187)) (node (lf 3260685) (lf 108859436556358) (lf 3260685) (lf 3260685))))) (node (node (node (node (lf 90119) (lf 3178789) (lf 1044949475577888848) (lf 90119)) (node (lf 127005338443943) (lf 1080987068958376032) (lf 8560226100085774745656) (lf 127005338443943)) (node (lf 12175328519691929477130) (lf 1134999473396219944) (lf 12175328519691929477130) (lf 12175328519691929477130)) (node (lf 7852597349) (lf 9298276015816687157320) (lf 7852597349) (lf 7852597349))) (node (node (lf 11476787339) (lf 3342675) (lf 828739303156154380) (lf 11476787339)) (node (lf 12684992683) (lf 16912449552) (lf 120954064437336) (lf 12684992683)) (node (lf 123709085573321) (lf 927836086473424940) (lf 123709085573321) (lf 123709085573321)) (node (lf 16040943819) (lf 860278797688422412) (lf 16040943819) (lf 16040943819))) (node (node (lf 1243039678521843716) (lf 13086851088) (lf 891794095985967124) (lf 1243039678521843716)) (node (lf 101717107859607) (lf 7895963154052764991516) (lf 101717107859607) (lf 101717107859607)) (node (lf 135804116164807) (lf 12482871354) (lf 135804116164807) (lf 135804116164807)) (node (lf 8121147447) (lf 860288694903832612) (lf 8121147447) (lf 8121147447))) (node (node (lf 121508719730829) (lf 14631329882) (lf 936838890231824420) (lf 121508719730829)) (node (lf 516143) (lf 7379472340983537303592) (lf 516143) (lf 516143)) (node (lf 139103322218715) (lf 1116994970222854202) (lf 139103322218715) (lf 139103322218715)) (node (lf 2105583) (lf 105015306551346) (lf 2105583) (lf 2105583)))) (node (node (node (lf 1335443) (lf 3244337) (lf 120952655151192) (lf 1335443)) (node (lf 7046766631) (lf 774711497837576208) (lf 891816088097570876) (lf 7046766631)) (node (lf 6241755149) (lf 9298140890235679752232) (lf 6241755149) (lf 6241755149)) (node (lf 15638257831) (lf 1008926169741606988) (lf 15638257831) (lf 15638257831))) (node (node (lf 95118293049483) (lf 3408225) (lf 8560181039900245147660) (lf 95118293049483)) (node (lf 1071961176664260750) (lf 138546787123216) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 12470512451469814947858) (lf 9298167914032467279916) (lf 12470512451469814947858) (lf 12470512451469814947858)) (node (lf 138554170441900) (lf 945860934504169484) (lf 138554170441900) (lf 138554170441900))) (node (node (lf 14429642887) (lf 900827138327379996) (lf 990873289667346452) (lf 14429642887)) (node (lf 1405189058262908968) (lf 109961632350236) (lf 1405189058262908968) (lf 1405189058262908968)) (node (lf 66526426865737) (lf 13422395464) (lf 66526426865737) (lf 66526426865737)) (node (lf 66527500640313) (lf 122606553071652) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 1826977) (lf 131954482479168) (lf 846767995316830246) (lf 1826977)) (node (lf 1459221259950292996) (lf 9150368779262130241576) (lf 1459221259950292996) (lf 1459221259950292996)) (node (lf 794719) (lf 1135017065582231616) (lf 794719) (lf 794719)) (node (lf 8658067569) (lf 122607895248952) (lf 8658067569) (lf 8658067569)))) (node (node (node (lf 1105927) (lf 3506497) (lf 6051198665889813790732) (lf 1105927)) (node (lf 32438747504683) (lf 11543085072) (lf 1044938475428446268) (lf 32438747504683)) (node (lf 113813078204559) (lf 100067101294636) (lf 113813078204559) (lf 113813078204559)) (node (lf 108807751488355205487820872) (lf 8265123242996786741326) (lf 108807751488355205487820872) (lf 108807751488355205487820872))) (node (node (lf 13892968591) (lf 3457393) (lf 8560280119092047478796) (lf 13892968591)) (node (lf 4362444817) (lf 136347495530512) (lf 4362444817) (lf 4362444817)) (node (lf 1744981) (lf 900815587818078254) (lf 1744981) (lf 1744981)) (node (lf 16040714415) (lf 738671709124853780) (lf 16040714415) (lf 16040714415))) (node (node (lf 12550643867) (lf 954870334661230632) (lf 8560054952304818077732) (lf 12550643867)) (node (lf 102816351084699) (lf 85767007764508) (lf 102816351084699) (lf 102816351084699)) (node (lf 138003542139083) (lf 119860592590926) (lf 138003542139083) (lf 138003542139083)) (node (lf 8255135803) (lf 1004403883113906214) (lf 8255135803) (lf 8255135803))) (node (node (lf 1319069) (lf 119859854393420) (lf 7674692304856976687146) (lf 1319069)) (node (lf 127008023109831) (lf 819747496258879528) (lf 127008023109831) (lf 127008023109831)) (node (lf 141302345474257) (lf 981902372551442496) (lf 141302345474257) (lf 141302345474257)) (node (lf 3162371) (lf 1044957721713770556) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1646727) (lf 3293515) (lf 7748371178268217606156) (lf 1646727)) (node (lf 8633859947400709554314) (lf 954858784151683088) (lf 945866980207509578) (lf 8633859947400709554314)) (node (lf 62127843434513) (lf 8264979109117012951084) (lf 62127843434513) (lf 62127843434513)) (node (lf 132506789159081) (lf 8855419057754612645974) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 10403094675) (lf 3506557) (lf 7305739396888977145876) (lf 10403094675)) (node (lf 133603213631667) (lf 1135024762163740688) (lf 133603213631667) (lf 133603213631667)) (node (lf 7852433429) (lf 8855401021365870575662) (lf 7852433429) (lf 7852433429)) (node (lf 7718199347) (lf 945837291984273428) (lf 7718199347) (lf 7718199347))) (node (node (lf 85837127663781805736280076) (lf 900827139535339566) (lf 846766895805202468) (lf 85837127663781805736280076)) (node (lf 68723839311917) (lf 9150512887853136592924) (lf 68723839311917) (lf 68723839311917)) (node (lf 68725718605909) (lf 138555109113976) (lf 68725718605909) (lf 68725718605909)) (node (lf 14020088513050675216444) (lf 1004411579963850794) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 95119098552453) (lf 1008922877850550356) (lf 891810588660383794) (lf 95119098552453)) (node (lf 7047094345) (lf 1134999473396121640) (lf 7047094345) (lf 7047094345)) (node (lf 1892581) (lf 8265069196502723313736) (lf 1892581) (lf 1892581)) (node (lf 3457297) (lf 1004418179181199434) (lf 3457297) (lf 3457297))))) (node (node (node (node (lf 1106053) (lf 3309861) (lf 115461539430482) (lf 1106053)) (node (lf 127005875364007) (lf 1135039058432458864) (lf 945857084602859576) (lf 127005875364007)) (node (lf 129206509461643) (lf 8855364989270316662824) (lf 129206509461643) (lf 129206509461643)) (node (lf 7852564517) (lf 1008919572671742028) (lf 7852564517) (lf 7852564517))) (node (node (lf 13624500363) (lf 3473751) (lf 7305757406889440149516) (lf 13624500363)) (node (lf 11611185293) (lf 1116992771199516688) (lf 11611185293) (lf 11611185293)) (node (lf 123159329751240) (lf 1008900880974053420) (lf 123159329751240) (lf 123159329751240)) (node (lf 15772246187) (lf 860285394758287372) (lf 15772246187) (lf 15772246187))) (node (node (lf 14295474325) (lf 117660831105040) (lf 909808494495481876) (lf 14295474325)) (node (lf 135801968320663) (lf 9150341751067296202780) (lf 135801968320663) (lf 135801968320663)) (node (lf 999917328870719638) (lf 136351925076026) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 16712130775) (lf 891817740586237988) (lf 16712130775) (lf 16712130775))) (node (node (lf 8117414157133615939724) (lf 16913031292) (lf 990882084149723172) (lf 8117414157133615939724)) (node (lf 4362575929) (lf 8855211866882985787432) (lf 4362575929) (lf 4362575929)) (node (lf 139103053766813) (lf 8265105217603160948794) (lf 139103053766813) (lf 139103053766813)) (node (lf 2056431) (lf 1044940128856637490) (lf 2056431) (lf 2056431)))) (node (node (node (lf 1409392645) (lf 3309875) (lf 127558314950744) (lf 1409392645)) (node (lf 57728185999397) (lf 92363272028176) (lf 8117477222917199183932) (lf 57728185999397)) (node (lf 44535523139599) (lf 9150666016837537234984) (lf 44535523139599) (lf 44535523139599)) (node (lf 16577781927) (lf 1080987063388209228) (lf 16577781927) (lf 16577781927))) (node (node (lf 94567463469188) (lf 3514795) (lf 8117477196528920117260) (lf 94567463469188)) (node (lf 4362461229) (lf 963880277192015888) (lf 4362461229) (lf 4362461229)) (node (lf 133605092925651) (lf 11677466670) (lf 133605092925651) (lf 133605092925651)) (node (lf 7584210991) (lf 76972190007308) (lf 7584210991) (lf 7584210991))) (node (node (lf 1515671) (lf 981891931620196380) (lf 7305658340891777351716) (lf 1515671)) (node (lf 16711622825) (lf 131951865233436) (lf 16711622825) (lf 16711622825)) (node (lf 12691900407449987481672) (lf 131954818023496) (lf 12691900407449987481672) (lf 12691900407449987481672)) (node (lf 136905775456441) (lf 1044925280483270692) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 1826971) (lf 963880284506996808) (lf 8560199068592405823526) (lf 1826971)) (node (lf 47834058006599) (lf 11274813480) (lf 47834058006599) (lf 47834058006599)) (node (lf 1843423) (lf 131948912148544) (lf 1843423) (lf 1843423)) (node (lf 8658034785) (lf 105015709433912) (lf 8658034785) (lf 8658034785)))) (node (node (node (lf 4765048839) (lf 3195205) (lf 7748299120674179547148) (lf 4765048839)) (node (lf 90068884478223274941366282) (lf 900814488306286608) (lf 936857580050448454) (lf 90068884478223274941366282)) (node (lf 8781650092566125265038) (lf 11543347244) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 108807751488355205487591464) (lf 9150666037728258162766) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 5435957261) (lf 3277173) (lf 7674584206371291693076) (lf 5435957261)) (node (lf 7583834153) (lf 1008919572671741968) (lf 7583834153) (lf 7583834153)) (node (lf 51132995624981) (lf 1008901980485582894) (lf 51132995624981) (lf 51132995624981)) (node (lf 13577380161132323209296) (lf 860280997248581652) (lf 13577380161132323209296) (lf 13577380161132323209296))) (node (node (lf 12550627467) (lf 1134999476013858856) (lf 801730899531415588) (lf 12550627467)) (node (lf 9224227824150620029098) (lf 900805692481929244) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 138003407790235) (lf 123159530176596) (lf 138003407790235) (lf 138003407790235)) (node (lf 16980598971) (lf 1004418176765280294) (lf 16980598971) (lf 16980598971))) (node (node (lf 319523) (lf 131954482479180) (lf 909820589123387434) (lf 319523)) (node (lf 8486466157489772093634) (lf 837761894768394280) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 1153045214564941984) (lf 1117015860944044096) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3227907) (lf 936857586962661446) (lf 3227907) (lf 3227907)))) (node (node (node (lf 13490266245) (lf 3440975) (lf 738667312487628812) (lf 13490266245)) (node (lf 3020251173) (lf 1116988373152940048) (lf 8560280153176907939914) (lf 3020251173)) (node (lf 62128917192781) (lf 954857684640202796) (lf 62128917192781) (lf 62128917192781)) (node (lf 8855486620552901755048) (lf 9150666042126304673878) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 14161207443) (lf 3408255) (lf 828743701202665492) (lf 14161207443)) (node (lf 1089973376620322978) (lf 1080987063388209168) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 120960574963860) (lf 9150666020136072118318) (lf 120960574963860) (lf 120960574963860)) (node (lf 16846315699) (lf 1004423673115541524) (lf 16846315699) (lf 16846315699))) (node (node (lf 103914386186381) (lf 1008901984982138926) (lf 7453376408669798318116) (lf 103914386186381)) (node (lf 103916399599773) (lf 9298113862040845713436) (lf 103916399599773) (lf 103916399599773)) (node (lf 68725718605853) (lf 1080963973643763766) (lf 68725718605853) (lf 68725718605853)) (node (lf 17249050845) (lf 990885382885965866) (lf 17249050845) (lf 17249050845))) (node (node (lf 8412490009117514285188) (lf 981902379597906006) (lf 990889780731117618) (lf 8412490009117514285188)) (node (lf 14027399367) (lf 7896107275837910876200) (lf 14027399367) (lf 14027399367)) (node (lf 1876131) (lf 8855392028460266979400) (lf 1876131) (lf 1876131)) (node (lf 3277077) (lf 990902981514461258) (lf 3277077) (lf 3277077))))) (node (node (node (node (lf 1597573) (lf 3309863) (lf 1004423677276291154) (lf 1597573)) (node (lf 8486285992611741450374) (lf 10469212176) (lf 8560280143281303289912) (lf 8486285992611741450374)) (node (lf 1053962173196812426) (lf 8855392010868080934952) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 1876133) (lf 963886874261880908) (lf 1876133) (lf 1876133))) (node (node (lf 42333143965709) (lf 3293529) (lf 846753701665669132) (lf 42333143965709)) (node (lf 3154468903) (lf 5100797968) (lf 3154468903) (lf 3154468903)) (node (lf 131956429430984) (lf 8043735273822407524396) (lf 131956429430984) (lf 131956429430984)) (node (lf 16980517093) (lf 1004403881369075724) (lf 16980517093) (lf 16980517093))) (node (node (lf 5838921751) (lf 123158389325840) (lf 8560226080294565445652) (lf 5838921751)) (node (lf 9076653869361651826838) (lf 7379472334386467536924) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 53332287348821) (lf 13825065024) (lf 53332287348821) (lf 53332287348821)) (node (lf 16577781975) (lf 1004413778584485924) (lf 16577781975) (lf 16577781975))) (node (node (lf 778273) (lf 954870335869190202) (lf 990882085760368676) (lf 778273)) (node (lf 1630403) (lf 783718698434543656) (lf 1630403) (lf 1630403)) (node (lf 139103053717661) (lf 109956263641152) (lf 139103053717661) (lf 139103053717661)) (node (lf 2023647) (lf 122607492825138) (lf 2023647) (lf 2023647)))) (node (node (node (lf 172037) (lf 3277113) (lf 1044956072647655516) (lf 172037)) (node (lf 12416524455) (lf 954855485616750608) (lf 8560226102284798001212) (lf 12416524455)) (node (lf 100949364644900102929465358) (lf 6715398563727063498796) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 66527500755017) (lf 7896161339924160348238) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 1171471) (lf 3309923) (lf 8117504218126684389388) (lf 1171471)) (node (lf 3154452497) (lf 1117002666804314128) (lf 3154452497) (lf 3154452497)) (node (lf 133605361377491) (lf 116559910174766) (lf 133605361377491) (lf 133605361377491)) (node (lf 16175194347) (lf 1004423672578670604) (lf 16175194347) (lf 16175194347))) (node (node (lf 1515681) (lf 1116999920441557020) (lf 8117315080136474017828) (lf 1515681)) (node (lf 33539064487963) (lf 7379517370382741323804) (lf 33539064487963) (lf 33539064487963)) (node (lf 51133398212635) (lf 14227767372) (lf 51133398212635) (lf 51133398212635)) (node (lf 140754200477880) (lf 105014367256612) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 1826959) (lf 1080973872671359048) (lf 990883183661350950) (lf 1826959)) (node (lf 12027736550504854519879) (lf 116559507521576) (lf 12027736550504854519879) (lf 12027736550504854519879)) (node (lf 1843297) (lf 963883575726948416) (lf 1843297) (lf 1843297)) (node (lf 8657838145) (lf 909832140706365500) (lf 8657838145) (lf 8657838145)))) (node (node (node (lf 1368199) (lf 3342661) (lf 6125057699778824273932) (lf 1368199)) (node (lf 129204361732267) (lf 1008900880973791248) (lf 990900775847395398) (lf 129204361732267)) (node (lf 53331750412365) (lf 131952938975276) (lf 53331750412365) (lf 53331750412365)) (node (lf 132506789404841) (lf 8855401042256591503444) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 3422724115) (lf 3424633) (lf 738671710534139924) (lf 3422724115)) (node (lf 11216124825265393434640) (lf 963886874261880848) (lf 11216124825265393434640) (lf 11216124825265393434640)) (node (lf 6241853525) (lf 7822320302841473335342) (lf 6241853525) (lf 6241853525)) (node (lf 16175145169) (lf 860288693830090772) (lf 16175145169) (lf 16175145169))) (node (node (lf 1286173) (lf 1008900885470511148) (lf 7748461263454904713252) (lf 1286173)) (node (lf 1548349) (lf 9298059818845317169180) (lf 1548349) (lf 1548349)) (node (lf 9224371956933029609626) (lf 119861129461846) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 16846250171) (lf 1044940128051331110) (lf 16846250171) (lf 16846250171))) (node (node (lf 1368227) (lf 963883583041880142) (lf 990885382684606506) (lf 1368227)) (node (lf 8486466157489704943750) (lf 900812289283194920) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 876645) (lf 927851479636213832) (lf 876645) (lf 876645)) (node (lf 3318163) (lf 122608834773062) (lf 3318163) (lf 3318163)))) (node (node (node (lf 2885787659) (lf 3178833) (lf 7305676342096147333132) (lf 2885787659)) (node (lf 24741897609229) (lf 13422362640) (lf 114356994637904) (lf 24741897609229)) (node (lf 53331750363153) (lf 1116987273641459756) (lf 53331750363153) (lf 53331750363153)) (node (lf 1925227) (lf 122606552866852) (lf 1925227) (lf 1925227))) (node (node (lf 7748434236364146507923) (lf 107212852920336) (lf 7305757411287486660628) (lf 7748434236364146507923)) (node (lf 1499191) (lf 6346436651858344083484) (lf 1499191) (lf 1499191)) (node (lf 1761367) (lf 12214435894) (lf 1761367) (lf 1761367)) (node (lf 68727597867093) (lf 81371645861908) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 103914654638229) (lf 13087752250) (lf 8560181053094384680996) (lf 103914654638229)) (node (lf 103916332482716) (lf 9298167905236374257692) (lf 103916332482716) (lf 103916332482716)) (node (lf 68725987057741) (lf 1008906378532192310) (lf 68725987057741) (lf 68725987057741)) (node (lf 1056891) (lf 105014769909802) (lf 1056891) (lf 1056891))) (node (node (lf 30239724216359) (lf 1080981571400237142) (lf 846777892800528440) (lf 30239724216359)) (node (lf 1663051) (lf 9298059825442386935848) (lf 1663051) (lf 1663051)) (node (lf 1892515) (lf 8265105225299742343240) (lf 1892515) (lf 1892515)) (node (lf 3391773) (lf 1044957722653294666) (lf 3391773) (lf 3391773)))))) (node (node (node (node (node (lf 90117) (lf 3440927) (lf 122609505861712) (lf 90117)) (node (lf 88859811120682653817520134) (lf 1080983770423492698) (lf 8117477220718175928376) (lf 88859811120682653817520134)) (node (lf 12175328519692063703115) (lf 1008898681950797864) (lf 12175328519692063703115) (lf 12175328519692063703115)) (node (lf 1990819) (lf 8855446071655795523656) (lf 1990819) (lf 1990819))) (node (node (lf 10403029131) (lf 3195219) (lf 6936804511016068513804) (lf 10403029131)) (node (lf 95119232770189) (lf 15033171984) (lf 115456506265682) (lf 95119232770189)) (node (lf 101553901283135817486237712) (lf 8855337969871575646252) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 2056427) (lf 860277698176778252) (lf 2056427) (lf 2056427))) (node (node (lf 1243039678521843730) (lf 10939269136) (lf 8117414150532183326740) (lf 1243039678521843730)) (node (lf 93696104730988573316399126) (lf 7379454319987958022172) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 103367511432038939215151174) (lf 138550679928886) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 13724936103172250566740) (lf 1004396186398179364) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 103914386137229) (lf 13826023502) (lf 8560199067492894195748) (lf 103914386137229)) (node (lf 532543) (lf 6715389554328785485864) (lf 532543) (lf 532543)) (node (lf 68725718556701) (lf 954865381221597242) (lf 68725718556701) (lf 68725718556701)) (node (lf 115457138689183988937637950) (lf 1004413779524010034) (lf 115457138689183988937637950) (lf 115457138689183988937637950)))) (node (node (node (lf 1204363) (lf 3309867) (lf 115456506323026) (lf 1204363)) (node (lf 31338833174565) (lf 1080949679992307728) (lf 7748524327043827548220) (lf 31338833174565)) (node (lf 51132458688525) (lf 9150548923247225389096) (lf 51132458688525) (lf 51132458688525)) (node (lf 16040927463) (lf 1008923970718318668) (lf 16040927463) (lf 16040927463))) (node (node (lf 81000834017453136398098442) (lf 3539291) (lf 7674737324360576057356) (lf 81000834017453136398098442)) (node (lf 131403384938639) (lf 123151745286160) (lf 131403384938639) (lf 131403384938639)) (node (lf 50033618214931) (lf 9298140892434703007788) (lf 50033618214931) (lf 50033618214931)) (node (lf 1135039063198040236) (lf 909804096918732812) (lf 1135039063198040236) (lf 1135039063198040236))) (node (node (lf 12282159251) (lf 878294296783290396) (lf 990873288056700948) (lf 12282159251)) (node (lf 66524279136297) (lf 100066027552796) (lf 66524279136297) (lf 66524279136297)) (node (lf 66526426882121) (lf 16107044928) (lf 66526426882121) (lf 66526426882121)) (node (lf 66528306077785) (lf 1004418176631062564) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 1319063) (lf 109964249595968) (lf 828753596807315494) (lf 1319063)) (node (lf 5167980549) (lf 7895990182247599030312) (lf 5167980549) (lf 5167980549)) (node (lf 1135028616763703452) (lf 1008916274136809536) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 9445859000902036996286) (lf 936853738202202168) (lf 9445859000902036996286) (lf 9445859000902036996286)))) (node (node (node (lf 10000375941) (lf 3350935) (lf 127556167565416) (lf 10000375941)) (node (lf 15637881001) (lf 1116985074618007568) (lf 103361878360124) (lf 15637881001)) (node (lf 131405666967751) (lf 8264925065921484406828) (lf 131405666967751) (lf 131405666967751)) (node (lf 66528037642281) (lf 8855401038958056620110) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 13892706443) (lf 3342697) (lf 990868890010189836) (lf 13892706443)) (node (lf 4362444841) (lf 119852807847952) (lf 4362444841) (lf 4362444841)) (node (lf 8929188018558074372242) (lf 138550143057966) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16040943791) (lf 76973599350796) (lf 16040943791) (lf 16040943791))) (node (node (lf 6107389979) (lf 92369916100648) (lf 7305676355290286866468) (lf 6107389979)) (node (lf 103916399583387) (lf 9150422815860589019164) (lf 103916399583387) (lf 103916399583387)) (node (lf 121510733439179) (lf 16643981388) (lf 121510733439179) (lf 121510733439179)) (node (lf 8389615707) (lf 860285396503117862) (lf 8389615707) (lf 8389615707))) (node (node (lf 4362346513) (lf 116561319460940) (lf 828755795830571050) (lf 4362346513)) (node (lf 113812943986823) (lf 136350717116456) (lf 113812943986823) (lf 113812943986823)) (node (lf 106390194929471084095537184) (lf 1008922871206674496) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 17249018081) (lf 122608163684412) (lf 17249018081) (lf 17249018081)))) (node (node (node (lf 13355901063) (lf 3162443) (lf 7305649320498383061004) (lf 13355901063)) (node (lf 129205167022219) (lf 95661806960656) (lf 8560226109981379395658) (lf 129205167022219)) (node (lf 44535523123217) (lf 8855256905078282829868) (lf 44535523123217) (lf 44535523123217)) (node (lf 136904835899561) (lf 9298167936022699835476) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 5570453523) (lf 3391869) (lf 6936741465019331723284) (lf 5570453523)) (node (lf 11289920815357025861650) (lf 1008923970718318608) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 7852499029) (lf 1080959575597350958) (lf 7852499029) (lf 7852499029)) (node (lf 7852679219) (lf 1004413777510744084) (lf 7852679219) (lf 7852679219))) (node (node (lf 51131384569877) (lf 11678277678) (lf 7453331372673524531236) (lf 51131384569877)) (node (lf 68723570860077) (lf 1008892084881031196) (lf 68723570860077) (lf 68723570860077)) (node (lf 68725987057755) (lf 136354475212896) (lf 68725987057755) (lf 68725987057755)) (node (lf 14020102025499227619420) (lf 1004400584847409194) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 88255274378863047984037892) (lf 963886881576763476) (lf 828760193877082162) (lf 88255274378863047984037892)) (node (lf 57729796874311) (lf 1008898681950699560) (lf 57729796874311) (lf 57729796874311)) (node (lf 876579) (lf 1080973869248512072) (lf 876579) (lf 876579)) (node (lf 3293453) (lf 122608835002438) (lf 3293453) (lf 3293453))))) (node (node (node (node (lf 155655) (lf 3195173) (lf 1044957723055947856) (lf 155655)) (node (lf 100616656707719) (lf 1117015865977405536) (lf 936849885348102200) (lf 100616656707719)) (node (lf 12175328519692063694858) (lf 7822347321140702724136) (lf 12175328519692063694858) (lf 12175328519692063694858)) (node (lf 860261) (lf 954876376337989708) (lf 860261) (lf 860261))) (node (node (lf 13624270987) (lf 3424597) (lf 8117396131735627300876) (lf 13624270987)) (node (lf 11611234445) (lf 100059853537296) (lf 127551134302296) (lf 11611234445)) (node (lf 132505178595529) (lf 954857684640301100) (lf 132505178595529) (lf 132505178595529)) (node (lf 16040943787) (lf 1004393985764278284) (lf 16040943787) (lf 16040943787))) (node (node (lf 10537312403) (lf 113260637044752) (lf 891794097865015316) (lf 10537312403)) (node (lf 135802102669479) (lf 8043537106642709839900) (lf 135802102669479) (lf 135802102669479)) (node (lf 118211661586583) (lf 116560715481146) (lf 118211661586583) (lf 118211661586583)) (node (lf 7986667575) (lf 1004403882979688484) (lf 7986667575) (lf 7986667575))) (node (node (lf 6936696433977169445004) (lf 15033983072) (lf 945846087607533604) (lf 6936696433977169445004)) (node (lf 1564859) (lf 774711499985092648) (lf 1564859) (lf 1564859)) (node (lf 123709890977949) (lf 7822320309438543102010) (lf 123709890977949) (lf 123709890977949)) (node (lf 2105567) (lf 122607492595762) (lf 2105567) (lf 2105567)))) (node (node (node (lf 1597587) (lf 3162419) (lf 122610311200856) (lf 1597587)) (node (lf 57728185999399) (lf 783718697226534928) (lf 7674755365147364638780) (lf 57728185999399)) (node (lf 1695823) (lf 8855446054063609479208) (lf 1695823) (lf 1695823)) (node (lf 16040911047) (lf 1080983764853276748) (lf 16040911047) (lf 16040911047))) (node (node (lf 95118293049477) (lf 3440993) (lf 7674755338759085572108) (lf 95118293049477)) (node (lf 1071961176664227982) (lf 109956263641104) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 12470512453668838203410) (lf 9150666019036560490540) (lf 12470512453668838203410) (lf 12470512453668838203410)) (node (lf 138554573095084) (lf 945832893937762316) (lf 138554573095084) (lf 138554573095084))) (node (node (lf 14429905047) (lf 107212853313564) (lf 1044916485195890708) (lf 14429905047)) (node (lf 12416639145) (lf 10469605404) (lf 12416639145) (lf 12416639145)) (node (lf 66526963769417) (lf 116561655005256) (lf 66526963769417) (lf 66526963769417)) (node (lf 113643749955258445950943320) (lf 990896932388569124) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 1269911) (lf 109964249628744) (lf 8560136018197622521894) (lf 1269911)) (node (lf 1459221260487163908) (lf 9297942731852075089960) (lf 1459221260487163908) (lf 1459221260487163908)) (node (lf 778331) (lf 113254932774976) (lf 778331) (lf 778331)) (node (lf 8658067553) (lf 1004423675531460664) (lf 8658067553) (lf 8658067553)))) (node (node (node (lf 4764852231) (lf 3522881) (lf 6789068428839538032652) (lf 4764852231)) (node (lf 32438747488267) (lf 819749693805658128) (lf 7674755370644922777670) (lf 32438747488267)) (node (lf 8781650092566125297862) (lf 102266124582956) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 108807751488355205487820840) (lf 8855419053356566134862) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 927837190347636870) (lf 3482023) (lf 6125057704176870785044) (lf 927837190347636870)) (node (lf 7583834157) (lf 954876376337989648) (lf 7583834157) (lf 7583834157)) (node (lf 5973385299) (lf 95662612414510) (lf 5973385299) (lf 5973385299)) (node (lf 8855513644349823500462) (lf 1004392886789505044) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 14698127515) (lf 1008898686447255592) (lf 6936777502612443775012) (lf 14698127515)) (node (lf 138001260109995) (lf 954848888547180572) (lf 138001260109995) (lf 138001260109995)) (node (lf 121510733373595) (lf 123159127523406) (lf 121510733373595) (lf 121510733373595)) (node (lf 16980599027) (lf 860290894061338662) (lf 16980599027) (lf 16980599027))) (node (node (lf 15100813469) (lf 123156241842252) (lf 846770194340085802) (lf 15100813469)) (node (lf 118211393151111) (lf 8855256902879259574312) (lf 118211393151111) (lf 118211393151111)) (node (lf 123709890896033) (lf 1080981565829988416) (lf 123709890896033) (lf 123709890896033)) (node (lf 3187075) (lf 105015977869372) (lf 3187075) (lf 3187075)))) (node (node (node (lf 13490266247) (lf 3342667) (lf 738667310608580620) (lf 13490266247)) (node (lf 8633913990596238000266) (lf 963865983540641808) (lf 990902974870650954) (lf 8633913990596238000266)) (node (lf 53331750395977) (lf 900814488306450476) (lf 53331750395977) (lf 53331750395977)) (node (lf 136904835670185) (lf 8855446079352376918102) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 12013707411) (lf 3539325) (lf 7453313349478921994260) (lf 12013707411)) (node (lf 133602945163411) (lf 1008926169741606928) (lf 133602945163411) (lf 133602945163411)) (node (lf 102762974726248130400632852) (lf 9298140893534214635566) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16577880275) (lf 1004418175557320724) (lf 16577880275) (lf 16577880275))) (node (node (lf 86322065875085) (lf 107214061273134) (lf 8117414159328276348964) (lf 86322065875085)) (node (lf 68723839311901) (lf 8043735265026314502172) (lf 68723839311901) (lf 68723839311901)) (node (lf 51133398294557) (lf 837769591349788726) (lf 51133398294557) (lf 51133398294557)) (node (lf 14020102025498824769596) (lf 1004413778987139114) (lf 14020102025498824769596) (lf 14020102025498824769596))) (node (node (lf 125905692598437) (lf 1080980471888609364) (lf 891810590539431986) (lf 125905692598437)) (node (lf 7047159881) (lf 900812289551695912) (lf 7047159881) (lf 7047159881)) (node (lf 1925349) (lf 7896161336625625464904) (lf 1925349) (lf 1925349)) (node (lf 3490065) (lf 111063492919370) (lf 3490065) (lf 3490065))))) (node (node (node (node (lf 1138821) (lf 3326245) (lf 115455096979538) (lf 1138821)) (node (lf 127005338427527) (lf 1135043458626453624) (lf 990893079266000952) (lf 127005338427527)) (node (lf 1053962173398212802) (lf 7896161319033439420456) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 827429) (lf 1080977167783411788) (lf 827429) (lf 827429))) (node (node (lf 7453250302387237781643) (lf 3539287) (lf 7453331359479384997900) (lf 7453250302387237781643)) (node (lf 12684992653) (lf 102258876825616) (lf 12684992653) (lf 12684992653)) (node (lf 131955422773448) (lf 1116987273641558060) (lf 131955422773448) (lf 131955422773448)) (node (lf 16980517099) (lf 801717705861644300) (lf 16980517099) (lf 16980517099))) (node (node (lf 14295408773) (lf 119857706909712) (lf 8560199058696801173524) (lf 14295408773)) (node (lf 7010591510958326464662) (lf 9297915703657241051164) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1108007568553951382) (lf 138550948364346) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 16712130743) (lf 1004411579561197604) (lf 16712130743) (lf 16712130743))) (node (node (lf 8117414155484147122316) (lf 107214598144054) (lf 1044925280483475492) (lf 8117414155484147122316)) (node (lf 4362543137) (lf 9150359772062875484200) (lf 4362543137) (lf 4362543137)) (node (lf 139103322218709) (lf 9298140900131284402234) (lf 139103322218709) (lf 139103322218709)) (node (lf 2056415) (lf 1044957721042681906) (lf 2056415) (lf 2056415)))) (node (node (node (lf 2483134469) (lf 3326259) (lf 12818743384) (lf 2483134469)) (node (lf 7046897705) (lf 900812289282998288) (lf 909830486607085628) (lf 7046897705)) (node (lf 43435743043599) (lf 9298239969427482083368) (lf 43435743043599) (lf 43435743043599)) (node (lf 15503777959) (lf 1117015860944044108) (lf 15503777959) (lf 15503777959))) (node (node (lf 94568470126730) (lf 3539297) (lf 8560199054298754662412) (lf 94568470126730)) (node (lf 3154485265) (lf 981894675969933328) (lf 3154485265) (lf 3154485265)) (node (lf 118211795902611) (lf 109962840309806) (lf 118211795902611) (lf 118211795902611)) (node (lf 7449960527) (lf 122604942458892) (lf 7449960527) (lf 7449960527))) (node (node (lf 1319061) (lf 1008913529384468508) (lf 7453232293481722200100) (lf 1319061)) (node (lf 136351858475176) (lf 136349911810076) (lf 136351858475176) (lf 136351858475176)) (node (lf 1794139) (lf 136352864600136) (lf 1794139) (lf 1794139)) (node (lf 141303956185273) (lf 1044940127917113380) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 1237135) (lf 981894683016511560) (lf 936839987864404006) (lf 1237135)) (node (lf 56630151028807) (lf 109962437656616) (lf 56630151028807) (lf 56630151028807)) (node (lf 1827035) (lf 136347495530560) (lf 1827035) (lf 1827035)) (node (lf 8658034753) (lf 122607895478328) (lf 8658034753) (lf 8658034753)))) (node (node (node (lf 9666409167489918418951) (lf 3227973) (lf 666609716570521612) (lf 9666409167489918418951)) (node (lf 90068884532266470469812234) (lf 94563100622864) (lf 8117504250012521594950) (lf 90068884532266470469812234)) (node (lf 8781650092016033906830) (lf 116559775957036) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 108807751488355205353373736) (lf 9298239990318203011150) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 10035389081661512728588) (lf 3309941) (lf 738671708655091732) (lf 10035389081661512728588)) (node (lf 7583637521) (lf 1080977167783411728) (lf 7583637521) (lf 7583637521)) (node (lf 7852433491) (lf 1080959575597252654) (lf 7852433491) (lf 7852433491)) (node (lf 16175194345) (lf 1004396185324437524) (lf 16175194345) (lf 16175194345))) (node (node (lf 14698111115) (lf 13087637548) (lf 8560090981101837107236) (lf 14698111115)) (node (lf 9224227824150620029082) (lf 7822320292945868685340) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 9224371956933029675210) (lf 131955623329876) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 16846315739) (lf 105014501244966) (lf 16846315739) (lf 16846315739))) (node (node (lf 352291) (lf 136352529055820) (lf 8117477213021594533930) (lf 352291)) (node (lf 7896134315035445444742) (lf 7896044225443127574568) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 9445746397716005126304) (lf 1135030259721961536) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 3252619) (lf 1004417079401119814) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1646761) (lf 3457359) (lf 6936723446222775697420) (lf 1646761)) (node (lf 4094009387) (lf 12214255632) (lf 945870276863344720) (lf 4094009387)) (node (lf 53331750395921) (lf 981879282807078956) (lf 53331750395921) (lf 53331750395921)) (node (lf 9150634525732254580904) (lf 9298239994716249522262) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 12013756563) (lf 3441023) (lf 8117396136133673811988) (lf 12013756563)) (node (lf 1089971177395601554) (lf 1117015860944044048) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 14295908500) (lf 102266795671606) (lf 14295908500) (lf 14295908500)) (node (lf 16309182643) (lf 1044940126843371540) (lf 16309182643) (lf 16309182643))) (node (node (lf 121506572230797) (lf 1008913530592428078) (lf 7674737337554715590692) (lf 121506572230797)) (node (lf 139100906021037) (lf 8265105201110486532124) (lf 139100906021037) (lf 139100906021037)) (node (lf 53332555767885) (lf 900819986133090358) (lf 53332555767885) (lf 53332555767885)) (node (lf 17249050813) (lf 1004423674591936554) (lf 17249050813) (lf 17249050813))) (node (node (lf 1026913085091496068) (lf 1008923975214694486) (lf 7674692312553558081592) (lf 1026913085091496068)) (node (lf 15638012103) (lf 8265042157312772997160) (lf 15638012103) (lf 15638012103)) (node (lf 1925351) (lf 9150539933640156676168) (lf 1925351) (lf 1925351)) (node (lf 3293461) (lf 1004423676739420234) (lf 3293461) (lf 3293461))))) (node (node (node (node (lf 1138823) (lf 3162411) (lf 1044950569250971730) (lf 1138823)) (node (lf 8486322021408760414342) (lf 837755296490422288) (lf 990893080876646456) (lf 8486322021408760414342)) (node (lf 8634058124478159274122) (lf 9150539916047970631720) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1892455) (lf 981901273039798348) (lf 1892455) (lf 1892455))) (node (node (lf 42334217707533) (lf 3359067) (lf 8117414146134136815628) (lf 42334217707533)) (node (lf 3154436111) (lf 113254932676624) (lf 3154436111) (lf 3154436111)) (node (lf 1728595) (lf 8265105209906579554348) (lf 1728595) (lf 1728595)) (node (lf 16175112365) (lf 860290892316508172) (lf 16175112365) (lf 16175112365))) (node (node (lf 1237139) (lf 131952334995472) (lf 936830094138802196) (lf 1237139)) (node (lf 9076653868811560468630) (lf 7822194192156302082076) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 48934106603593) (lf 14227767360) (lf 48934106603593) (lf 48934106603593)) (node (lf 16577781943) (lf 936853736860024868) (lf 16577781943) (lf 16577781943))) (node (node (lf 221207) (lf 963877535123947578) (lf 1044925281288912932) (lf 221207)) (node (lf 1663171) (lf 7379481348182792060968) (lf 1663171) (lf 1663171)) (node (lf 1135030266232520916) (lf 927851479636181056) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 2023615) (lf 860290895269298232) (lf 2023615) (lf 2023615)))) (node (node (node (lf 303109) (lf 3359035) (lf 1044956066809110620) (lf 303109)) (node (lf 128105521160359) (lf 963862685005709328) (lf 945859281747066940) (lf 128105521160359)) (node (lf 100949364644900102929432590) (lf 6862972516317008347180) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 66527500754985) (lf 8043735292514105196622) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 3154255887) (lf 3342691) (lf 8560226075896518934540) (lf 3154255887)) (node (lf 7583686697) (lf 1135017065582231568) (lf 7583686697) (lf 7583686697)) (node (lf 120410953375891) (lf 117659421818926) (lf 120410953375891) (lf 120410953375891)) (node (lf 16175194343) (lf 1044940126306500620) (lf 16175194343) (lf 16175194343))) (node (node (lf 101165808402580) (lf 1135014318951071772) (lf 8560036937906308562980) (lf 101165808402580)) (node (lf 94905178124558541550665754) (lf 819740899189112860) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 104576584825608357357961290) (lf 14362001484) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 136905708339384) (lf 90167738884132) (lf 136905708339384) (lf 136905708339384))) (node (node (lf 8191210140627507527822) (lf 1080973874818842696) (lf 1044926379995103270) (lf 8191210140627507527822)) (node (lf 12027736546106405347334) (lf 117659019165736) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 53332555800657) (lf 981897974504865856) (lf 53332555800657) (lf 53332555800657)) (node (lf 17249050873) (lf 1004413780195098684) (lf 17249050873) (lf 17249050873)))) (node (node (node (lf 1630343) (lf 3162439) (lf 6272631652368769122316) (lf 1630343)) (node (lf 102815948431499) (lf 1080958476085461008) (lf 1044943972181147718) (lf 102815948431499)) (node (lf 62127843434573) (lf 136350985551916) (lf 62127843434573) (lf 62127843434573)) (node (lf 136904835915977) (lf 9150548947436481200212) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 5570207763) (lf 3449251) (lf 6936723450620822208532) (lf 5570207763)) (node (lf 1466419) (lf 1008922871206674448) (lf 1466419) (lf 1466419)) (node (lf 51133264076821) (lf 7896107279136445759534) (lf 51133264076821) (lf 51133264076821)) (node (lf 17248952529) (lf 860290892853379092) (lf 17248952529) (lf 17248952529))) (node (node (lf 15944730714125) (lf 1008913530458210348) (lf 828752497295687716) (lf 15944730714125)) (node (lf 35738222026797) (lf 927827290380402716) (lf 35738222026797) (lf 35738222026797)) (node (lf 9224371956382669815962) (lf 123159664394326) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 16846119099) (lf 1044957720237375526) (lf 16846119099) (lf 16846119099))) (node (node (lf 1400995) (lf 1008919577168183374) (lf 1044928579018358826) (lf 1400995)) (node (lf 1646665) (lf 92364077531176) (lf 1646665) (lf 1646665)) (node (lf 942181) (lf 954873077803089992) (lf 942181) (lf 942181)) (node (lf 3326211) (lf 990900776048754758) (lf 3326211) (lf 3326211)))) (node (node (node (lf 5033271307) (lf 3211601) (lf 7674611223571009454092) (lf 5033271307)) (node (lf 4094009381) (lf 622608) (lf 8560280156475442823248) (lf 4094009381)) (node (lf 62127843385361) (lf 900814488574951468) (lf 62127843385361) (lf 62127843385361)) (node (lf 7449960523) (lf 12818571352) (lf 7449960523) (lf 7449960523))) (node (node (lf 1220629) (lf 92369915805712) (lf 7453331363877431509012) (lf 1220629)) (node (lf 31339772796967) (lf 6420223628153316507676) (lf 31339772796967) (lf 31339772796967)) (node (lf 48934106587207) (lf 116560447045686) (lf 48934106587207) (lf 48934106587207)) (node (lf 112434676557187077582389332) (lf 122605479559188) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 121506840682645) (lf 1335360) (lf 891802893958037540) (lf 121506840682645)) (node (lf 138551150198956) (lf 9150666010240467468316) (lf 138551150198956) (lf 138551150198956)) (node (lf 53332555702301) (lf 1116992771199696950) (lf 53332555702301) (lf 53332555702301)) (node (lf 1056879) (lf 93466273767466) (lf 1056879) (lf 1056879))) (node (node (lf 30239321546759) (lf 1117010368419266646) (lf 7674737348549831868472) (lf 30239321546759)) (node (lf 50033081294923) (lf 927833887450169384) (lf 50033081294923) (lf 50033081294923)) (node (lf 1990891) (lf 9150548940839411433544) (lf 1990891) (lf 1990891)) (node (lf 3490077) (lf 111063493148746) (lf 3490077) (lf 3490077)))))) (node (node (node (node (node (lf 155653) (lf 3490079) (lf 990906280049344592) (lf 155653)) (node (lf 100617059377319) (lf 1117012567442522202) (lf 8560199078488010473528) (lf 100617059377319)) (node (lf 12175256455500821782538) (lf 1080956277062467624) (lf 12175256455500821782538) (lf 12175256455500821782538)) (node (lf 8929278100447367282850) (lf 9150593976835685220424) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 11476770955) (lf 3277139) (lf 7453313345080875483148) (lf 11476770955)) (node (lf 11611234469) (lf 16107044880) (lf 990907374527807570) (lf 11611234469)) (node (lf 101553901350691461298454544) (lf 9150485875051465343020) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 1925323) (lf 738667311078342668) (lf 1925323) (lf 1925323))) (node (node (lf 1243039678052057092) (lf 13086752784) (lf 8560136008302017871892) (lf 1243039678052057092)) (node (lf 101717107957927) (lf 756690504405811228) (lf 101717107957927) (lf 101717107957927)) (node (lf 103367511432038939215151126) (lf 12482773050) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2023543) (lf 860285396368900132) (lf 2023543) (lf 2023543))) (node (node (lf 121506572181645) (lf 14228676692) (lf 936838888352776228) (lf 121506572181645)) (node (lf 516155) (lf 6862963506918730334248) (lf 516155) (lf 516155)) (node (lf 68725718491165) (lf 1008908577555349562) (lf 68725718491165) (lf 68725718491165)) (node (lf 2105595) (lf 1004417078058942514) (lf 2105595) (lf 2105595)))) (node (node (node (lf 1335435) (lf 3326251) (lf 122609640308818) (lf 1335435)) (node (lf 57727112241189) (lf 1116978477548142608) (lf 891816086218522684) (lf 57727112241189)) (node (lf 6241787981) (lf 9298122875837170237480) (lf 6241787981) (lf 6241787981)) (node (lf 16577798375) (lf 1117010363385823308) (lf 16577798375) (lf 16577798375))) (node (node (lf 81000834017453136196747268) (lf 3318163) (lf 7748524300655548481548) (lf 81000834017453136196747268)) (node (lf 855780147877691534) (lf 131948912050192) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 12470512453668972429395) (lf 8855446056262632734764) (lf 12470512453668972429395) (lf 12470512453668972429395)) (node (lf 131957100675244) (lf 1004413776973873164) (lf 131957100675244) (lf 131957100675244))) (node (node (lf 14429642899) (lf 13087506460) (lf 1044916484390453268) (lf 14429642899)) (node (lf 66524816023593) (lf 102265050841116) (lf 66524816023593) (lf 66524816023593)) (node (lf 53332287332425) (lf 16643981376) (lf 53332287332425) (lf 53332287332425)) (node (lf 66528306077753) (lf 105014367027236) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 1319055) (lf 123156241842240) (lf 8560118003799113007142) (lf 1319055)) (node (lf 1459221260487196744) (lf 8264925063722461151272) (lf 1459221260487196744) (lf 1459221260487196744)) (node (lf 1135030266232471708) (lf 1080973869248479296) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 2105473) (lf 1004418177973239864) (lf 2105473) (lf 2105473)))) (node (node (node (lf 11074117765) (lf 3408193) (lf 127551134302303) (lf 11074117765)) (node (lf 1044936279962468516) (lf 1134999473395925008) (lf 8560280145480326545468) (lf 1044936279962468516)) (node (lf 114912858267791) (lf 8855220876281263800364) (lf 114912858267791) (lf 114912858267791)) (node (lf 62129453998121) (lf 9150548944137946316878) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 11745222791) (lf 3285391) (lf 1044912086343942156) (lf 11745222791)) (node (lf 3020234769) (lf 123151745384464) (lf 3020234769) (lf 3020234769)) (node (lf 8929206032956583854226) (lf 837765192497971246) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 16040911055) (lf 122604942688268) (lf 16040911055) (lf 16040911055))) (node (node (lf 10537361555) (lf 107213658619944) (lf 7674611236765148987428) (lf 10537361555)) (node (lf 138001394393259) (lf 9297996768450533867548) (lf 138001394393259) (lf 138001394393259)) (node (lf 138003542139091) (lf 16912449612) (lf 138003542139091) (lf 138003542139091)) (node (lf 8389615675) (lf 1004400584578973734) (lf 8389615675) (lf 8389615675))) (node (node (lf 6509830161) (lf 117660831105100) (lf 7305757423382114566186) (lf 6509830161)) (node (lf 127008023060679) (lf 138549740404776) (lf 127008023060679) (lf 127008023060679)) (node (lf 106390194929471084095471648) (lf 1080980466318344256) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 17248952545) (lf 1004423675799896124) (lf 17248952545) (lf 17248952545)))) (node (node (node (lf 13356032135) (lf 3195211) (lf 7453223273088327909388) (lf 13356032135)) (node (lf 6862972516324592599178) (lf 900815587817930768) (lf 945866978328461386) (lf 6862972516324592599178)) (node (lf 62128917192783) (lf 837764092986343468) (lf 62128917192783) (lf 62128917192783)) (node (lf 136905372803273) (lf 9298276022413756923988) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 82814444134824463330082835) (lf 3416479) (lf 765693308298412052) (lf 82814444134824463330082835)) (node (lf 92487031319406406267060242) (lf 1080981565829988368) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 6241820693) (lf 8043735274921919152174) (lf 6241820693) (lf 6241820693)) (node (lf 7986896947) (lf 1004417076045676564) (lf 7986896947) (lf 7986896947))) (node (node (lf 51131384569869) (lf 13087653934) (lf 7674692301558441803812) (lf 51131384569869)) (node (lf 68723570860061) (lf 1116978477548535836) (lf 68723570860061) (lf 68723570860061)) (node (lf 53332555816989) (lf 138553498501216) (lf 53332555816989) (lf 53332555816989)) (node (lf 114852675792889672658288700) (lf 860288695306485802) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 10773348921001831055364) (lf 981901280086278228) (lf 7453376416366379712562) (lf 10773348921001831055364)) (node (lf 57730333745223) (lf 1080956277062369320) (lf 57730333745223) (lf 57730333745223)) (node (lf 942115) (lf 1117002666804346952) (lf 942115) (lf 942115)) (node (lf 3326221) (lf 1004417079669555274) (lf 3326221) (lf 3326221))))) (node (node (node (node (lf 155659) (lf 3227941) (lf 114362028032080) (lf 155659)) (node (lf 127005875314855) (lf 1135030264486920288) (lf 945857082723811384) (lf 127005875314855)) (node (lf 129207314800843) (lf 7896134297435675148328) (lf 129207314800843) (lf 129207314800843)) (node (lf 7047258149) (lf 963883575726948428) (lf 7047258149) (lf 7047258149))) (node (node (lf 11476885643) (lf 3359063) (lf 8560117989505461846028) (lf 11476885643)) (node (lf 103915460010125) (lf 900819985864507408) (lf 103915460010125) (lf 103915460010125)) (node (lf 132506252353743) (lf 963864884029259820) (lf 132506252353743) (lf 132506252353743)) (node (lf 16846250187) (lf 860280996711710732) (lf 16846250187) (lf 16846250187))) (node (node (lf 14295408787) (lf 113262784528400) (lf 7674755343157132083220) (lf 14295408787)) (node (lf 100617327796375) (lf 8264898035527627112476) (lf 100617327796375) (lf 100617327796375)) (node (lf 135804116066455) (lf 123157785346106) (lf 135804116066455) (lf 135804116066455)) (node (lf 16712130803) (lf 860290893927120932) (lf 16712130803) (lf 16712130803))) (node (node (lf 8117288054694580748428) (lf 16644333688) (lf 8560235096289913225252) (lf 8117288054694580748428)) (node (lf 1564855) (lf 7600833269868454576168) (lf 1564855) (lf 1564855)) (node (lf 139103053766869) (lf 1116994970222952506) (lf 139103053766869) (lf 139103053766869)) (node (lf 2105535) (lf 990896933328093234) (lf 2105535) (lf 2105535)))) (node (node (node (lf 7158066364012550996100) (lf 3227955) (lf 127556167467096) (lf 7158066364012550996100)) (node (lf 3825541157) (lf 11274616848) (lf 7748542341442337062972) (lf 3825541157)) (node (lf 44535523139655) (lf 9150593959243499175976) (lf 44535523139655) (lf 44535523139655)) (node (lf 16040911015) (lf 1117012562409111628) (lf 16040911015) (lf 16040911015))) (node (node (lf 774704907278172292) (lf 3473761) (lf 7748542315054057996300) (lf 774704907278172292)) (node (lf 8781505959233624260750) (lf 927851479636181008) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 12470512453668972421138) (lf 100067235512366) (lf 12470512453668972421138) (lf 12470512453668972421138)) (node (lf 1957999) (lf 1004418175020449804) (lf 1957999) (lf 1957999))) (node (node (lf 1237141) (lf 927848736091652124) (lf 6789149506826970382372) (lf 1237141)) (node (lf 136901614297257) (lf 116558702215196) (lf 136901614297257) (lf 136901614297257)) (node (lf 103972048137830297584173128) (lf 117661166649416) (lf 103972048137830297584173128) (lf 103972048137830297584173128)) (node (lf 113643749955258445950812216) (lf 990882084351082532) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 1269903) (lf 927851487487967304) (lf 8560181054193896308774) (lf 1269903)) (node (lf 1459221260487196676) (lf 100066832859176) (lf 1459221260487196676) (lf 1459221260487196676)) (node (lf 778327) (lf 117653516156992) (lf 778327) (lf 778327)) (node (lf 8658067521) (lf 1044940129259290680) (lf 8658067521) (lf 8658067521)))) (node (node (node (lf 2617434119) (lf 3547567) (lf 6936642381429482881036) (lf 2617434119)) (node (lf 58827831894059) (lf 837764092583575568) (lf 909835982286176326) (lf 58827831894059)) (node (lf 8191291231262545068174) (lf 11543248940) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 108807456308923179341512744) (lf 8855446074954330406990) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 1140973581) (lf 3506545) (lf 6789140490831622602772) (lf 1140973581)) (node (lf 7583670289) (lf 963883575726948368) (lf 7583670289) (lf 7583670289)) (node (lf 6241820755) (lf 954858784151830574) (lf 6241820755) (lf 6241820755)) (node (lf 1974385) (lf 860278798225293332) (lf 1974385) (lf 1974385))) (node (node (lf 12550627475) (lf 1008913530189774888) (lf 7305712384087305895972) (lf 12550627475)) (node (lf 138001260044443) (lf 1008892084880932892) (lf 138001260044443) (lf 138001260044443)) (node (lf 138003542139035) (lf 136353267253326) (lf 138003542139035) (lf 138003542139035)) (node (lf 16980599019) (lf 1004411579695415334) (lf 16980599019) (lf 16980599019))) (node (node (lf 1843361) (lf 123158389325900) (lf 8560136020396645777450) (lf 1843361)) (node (lf 127007486173319) (lf 837761893963087912) (lf 127007486173319) (lf 127007486173319)) (node (lf 1153045214564942032) (lf 1117010363385823296) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3195139) (lf 122608163913788) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1384581) (lf 3359055) (lf 8117306059743079727116) (lf 1384581)) (node (lf 8633913991695749628042) (lf 1008901980485435408) (lf 1044946171204403274) (lf 8633913991695749628042)) (node (lf 62127843418185) (lf 94563100786732) (lf 62127843418185) (lf 62127843418185)) (node (lf 9150666052579048063176) (lf 9150593984532266614870) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 14161191059) (lf 3359103) (lf 7674674278363839266836) (lf 14161191059)) (node (lf 133603213598867) (lf 1080983764853276688) (lf 133603213598867) (lf 133603213598867)) (node (lf 121510330785941) (lf 8855446057362144362542) (lf 121510330785941) (lf 121510330785941)) (node (lf 16577880243) (lf 105013293285396) (lf 16577880243) (lf 16577880243))) (node (node (lf 103914386186389) (lf 954870335063883822) (lf 8560136017098110894116) (lf 103914386186389)) (node (lf 68723570745373) (lf 8265096193911231774748) (lf 68723570745373) (lf 68723570745373)) (node (lf 68725718605901) (lf 900819985864589366) (lf 68725718605901) (lf 68725718605901)) (node (lf 16980599005) (lf 1004418177033715754) (lf 16980599005) (lf 16980599005))) (node (node (lf 774711505958748292) (lf 1117009268907638868) (lf 8117477217419641045042) (lf 774711505958748292)) (node (lf 57730333810761) (lf 7600959370658021179432) (lf 57730333810761) (lf 57730333810761)) (node (lf 1990885) (lf 8043735289215570313288) (lf 1990885) (lf 1990885)) (node (lf 3391763) (lf 111057050468426) (lf 3391763) (lf 3391763))))) (node (node (node (node (lf 1204357) (lf 3162407) (lf 122609640079442) (lf 1204357)) (node (lf 6715398561535624495238) (lf 756690501989793808) (lf 1044936275599753272) (lf 6715398561535624495238)) (node (lf 981897982089117834) (lf 8043735271623384268840) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 1908965) (lf 1117005965339246668) (lf 1908965) (lf 1908965))) (node (node (lf 1155085) (lf 3211609) (lf 7674692288364302270476) (lf 1155085)) (node (lf 846771849111306380) (lf 1080966172666970128) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 131956429430990) (lf 1135001672419475500) (lf 131956429430990) (lf 131956429430990)) (node (lf 16175161517) (lf 1004400582834143244) (lf 16175161517) (lf 16175161517))) (node (node (lf 954848892909928580) (lf 119859854393360) (lf 909808496374530068) (lf 954848892909928580)) (node (lf 9076653869361651925158) (lf 94568469331996) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1108007568553853078) (lf 13422362688) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 16577880279) (lf 909832139095752740) (lf 16577880279) (lf 16577880279))) (node (node (lf 8117414157133615890572) (lf 1080963977066709046) (lf 90167738826788) (lf 8117414157133615890572)) (node (lf 8657575993) (lf 9297933724652820332584) (lf 8657575993) (lf 8657575993)) (node (lf 123709890928797) (lf 9298167921729048674362) (lf 123709890928797) (lf 123709890928797)) (node (lf 2056383) (lf 105015306780722) (lf 2056383) (lf 2056383)))) (node (node (node (lf 106501) (lf 3424567) (lf 7785406552) (lf 106501)) (node (lf 101716168335525) (lf 92364077334544) (lf 936852082492309564) (lf 101716168335525)) (node (lf 100949364644900102929465414) (lf 9298275998224501112872) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 9076870068535266164902) (lf 1135030259721961548) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 774704907278172292) (lf 3162467) (lf 7748569336651822268428) (lf 774704907278172292)) (node (lf 7583686701) (lf 1008916274136809488) (lf 7583686701) (lf 7583686701)) (node (lf 133605361361107) (lf 11677564974) (lf 133605361361107) (lf 133605361361107)) (node (lf 7449927759) (lf 990896930777956364) (lf 7449927759) (lf 7449927759))) (node (node (lf 12416458901) (lf 1080953531236483100) (lf 7674593222366639472676) (lf 12416458901)) (node (lf 1531963) (lf 138548935098396) (lf 1531963) (lf 1531963)) (node (lf 51133398278219) (lf 138551887888456) (lf 51133398278219) (lf 51133398278219)) (node (lf 140754200477928) (lf 1044925280483532836) (lf 140754200477928) (lf 140754200477928))) (node (node (lf 1564823) (lf 1008916278633300040) (lf 8560226090190170095654) (lf 1564823)) (node (lf 43435608825863) (lf 11274911784) (lf 43435608825863) (lf 43435608825863)) (node (lf 1827031) (lf 138546787221568) (lf 1827031) (lf 1827031)) (node (lf 8657969249) (lf 891816085010505788) (lf 8657969249) (lf 8657969249)))) (node (node (node (lf 1171591) (lf 3260741) (lf 8559955859918876213260) (lf 1171591)) (node (lf 102816082665643) (lf 927836086473162768) (lf 8560226107782356140102) (lf 102816082665643)) (node (lf 1712209) (lf 117659287601196) (lf 1712209) (lf 1712209)) (node (lf 136905372803303) (lf 8043744303011894837332) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 1204243) (lf 3252619) (lf 8117306064141126238228) (lf 1204243)) (node (lf 7583834129) (lf 1117005965339246608) (lf 7583834129) (lf 7583834129)) (node (lf 5704933397) (lf 1116988373153087534) (lf 5704933397) (lf 5704933397)) (node (lf 16175194321) (lf 860285395295158292) (lf 16175194321) (lf 16175194321))) (node (node (lf 14698373275) (lf 94563100622883) (lf 6936804524210208047140) (lf 14698373275)) (node (lf 9224227824150619963546) (lf 7896107269240841109532) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 8191345281055680184474) (lf 136353669906516) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 16846315707) (lf 122606687289382) (lf 16846315707) (lf 16846315707))) (node (node (lf 417827) (lf 138551552344140) (lf 936842186887659562) (lf 417827)) (node (lf 8486430125394151096454) (lf 8264979106917989695528) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1153045214564843680) (lf 1117024657037197376) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 3260675) (lf 1004418178912763974) (lf 3260675) (lf 3260675)))) (node (node (node (lf 109962438164612) (lf 3490127) (lf 8560036924712169029644) (lf 109962438164612)) (node (lf 3020251149) (lf 12482723856) (lf 990906273405534288) (lf 3020251149)) (node (lf 62127843418129) (lf 1008900880973955116) (lf 62127843418129) (lf 62127843418129)) (node (lf 9150666052579047833768) (lf 9298167939321234718810) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 14161240211) (lf 3506559) (lf 8560117993903508357140) (lf 14161240211)) (node (lf 1089973376418857106) (lf 1117024657037197328) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 120960574963860) (lf 12214337590) (lf 120960574963860) (lf 120960574963860)) (node (lf 1126035163082014898) (lf 1044957719029415956) (lf 1126035163082014898) (lf 1126035163082014898))) (node (node (lf 121508719730843) (lf 1080971124630487086) (lf 7748524313849688014884) (lf 121508719730843)) (node (lf 139100906021021) (lf 8265123215508996046876) (lf 139100906021021) (lf 139100906021021)) (node (lf 68725987057749) (lf 8265042165009354391606) (lf 68725987057749) (lf 68725987057749)) (node (lf 16980353213) (lf 1044940128319766570) (lf 16980353213) (lf 16980353213))) (node (node (lf 1026915284114751620) (lf 1008923977362178134) (lf 846777890921480248) (lf 1026915284114751620)) (node (lf 15638077641) (lf 8855337967672552390696) (lf 15638077641) (lf 15638077641)) (node (lf 1990887) (lf 9298113886230101524552) (lf 1990887) (lf 1990887)) (node (lf 3326229) (lf 1044946177043005514) (lf 3326229) (lf 3326229))))) (node (node (node (node (lf 1204359) (lf 3195179) (lf 1044957723190165586) (lf 1204359)) (node (lf 8486322024707295297670) (lf 85766202163216) (lf 1044936276405190712) (lf 8486322024707295297670)) (node (lf 5436448843) (lf 9298113868637915480104) (lf 5436448843) (lf 5436448843)) (node (lf 7047274567) (lf 1008922871206674508) (lf 7047274567) (lf 7047274567))) (node (node (lf 42334217805837) (lf 3391835) (lf 8560136003903971360780) (lf 42334217805837)) (node (lf 96218744414351) (lf 116553870213136) (lf 96218744414351) (lf 96218744414351)) (node (lf 50033618231379) (lf 8855401020266358947884) (lf 50033618231379) (lf 50033618231379)) (node (lf 16980517037) (lf 846753702135431180) (lf 16980517037) (lf 16980517037))) (node (node (lf 1237127) (lf 131954482479120) (lf 945837291514511380) (lf 1237127)) (node (lf 1515577) (lf 8264916049926136627228) (lf 1515577) (lf 1515577)) (node (lf 66526426882133) (lf 14362001472) (lf 66526426882133) (lf 66526426882133)) (node (lf 16577650871) (lf 1004417077119418404) (lf 16577650871) (lf 16577650871))) (node (node (lf 221199) (lf 1008913531397734458) (lf 8560054953404329705510) (lf 221199)) (node (lf 1728707) (lf 783718699239850024) (lf 1728707) (lf 1728707)) (node (lf 1008927827197329564) (lf 954873077803057216) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 1958111) (lf 891817741928415288) (lf 1958111) (lf 1958111)))) (node (node (node (lf 1155205) (lf 3506491) (lf 1044957723861254236) (lf 1155205)) (node (lf 15637749927) (lf 981877083783626768) (lf 945859283626115132) (lf 15637749927)) (node (lf 114912858300615) (lf 783720897457799212) (lf 114912858300615) (lf 114912858300615)) (node (lf 57731273269289) (lf 8855392031758801862734) (lf 57731273269289) (lf 57731273269289))) (node (node (lf 5301739535) (lf 3178857) (lf 936825696092291084) (lf 5301739535)) (node (lf 4362461201) (lf 113254932774928) (lf 4362461201) (lf 4362461201)) (node (lf 133605092909203) (lf 123156980039726) (lf 133605092909203) (lf 133605092909203)) (node (lf 16175194319) (lf 1044912086343999500) (lf 16175194319) (lf 16175194319))) (node (node (lf 1269787) (lf 774711505823563816) (lf 747687705881919524) (lf 1269787)) (node (lf 94905178124558541550600218) (lf 9150404801462079504412) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 104575551798932480008470554) (lf 14630469708) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 1153058410315186360) (lf 122606553301028) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 2214830097) (lf 1117002671837872200) (lf 8560280133385698639910) (lf 2214830097)) (node (lf 12027736550504451858438) (lf 119858042454056) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 70925010280529) (lf 1080977167783411776) (lf 70925010280529) (lf 70925010280529)) (node (lf 17249050865) (lf 936853738470637628) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 11208351879) (lf 3293511) (lf 6567779557548658819084) (lf 11208351879)) (node (lf 129205167038635) (lf 1116987273641295888) (lf 108859436499014) (lf 129205167038635)) (node (lf 44535523155985) (lf 138550008840236) (lf 44535523155985) (lf 44535523155985)) (node (lf 136904835915945) (lf 8265123246295321624660) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 5570224147) (lf 3187075) (lf 7674593213570546450452) (lf 5570224147)) (node (lf 63225878470707) (lf 1080980466318344208) (lf 63225878470707) (lf 63225878470707)) (node (lf 7852466261) (lf 8043681231726390607918) (lf 7852466261) (lf 7852466261)) (node (lf 1153054011731804368) (lf 1004406080929234964) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 33537051025421) (lf 1080958479508570156) (lf 8117396144929766834212) (lf 33537051025421)) (node (lf 35738222026781) (lf 954848888547278876) (lf 35738222026781) (lf 35738222026781)) (node (lf 1810525) (lf 131955757547606) (lf 1810525) (lf 1810525)) (node (lf 9298289549712696230074) (lf 105014501474342) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 1466531) (lf 1080977171206242382) (lf 93466273710122) (lf 1466531)) (node (lf 5436416071) (lf 927833887450071080) (lf 5436416071) (lf 5436416071)) (node (lf 876647) (lf 963880277192048712) (lf 876647) (lf 876647)) (node (lf 3457287) (lf 1004423676470984774) (lf 3457287) (lf 3457287)))) (node (node (node (lf 5033385995) (lf 3244369) (lf 765688908372852748) (lf 5033385995)) (node (lf 3020201997) (lf 13825064976) (lf 1044949470544724048) (lf 3020201997)) (node (lf 62128917192721) (lf 7600959372857044434988) (lf 62128917192721) (lf 62128917192721)) (node (lf 8255266891) (lf 860268902083624972) (lf 8255266891) (lf 8255266891))) (node (node (lf 46731190509587) (lf 107214061027344) (lf 7674692292762348781588) (lf 46731190509587)) (node (lf 31339772796951) (lf 92369446043676) (lf 31339772796951) (lf 31339772796951)) (node (lf 65426915254355) (lf 117659958689846) (lf 65426915254355) (lf 65426915254355)) (node (lf 13724936103172250681444) (lf 860278799299035172) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 103914654638221) (lf 1597504) (lf 7674755351953225105444) (lf 103914654638221)) (node (lf 138551150198940) (lf 9298275991627431346204) (lf 138551150198940) (lf 138551150198940)) (node (lf 68725987057693) (lf 1135007169977614390) (lf 68725987057693) (lf 68725987057693)) (node (lf 1007735) (lf 122606955954218) (lf 1007735) (lf 1007735))) (node (node (lf 30239724199943) (lf 1135024766928781398) (lf 891813887195267128) (lf 30239724199943)) (node (lf 58829174317131) (lf 954855485617045544) (lf 58829174317131) (lf 58829174317131)) (node (lf 1925315) (lf 9298122893429356281928) (lf 1925315) (lf 1925315)) (node (lf 3522845) (lf 111058459811914) (lf 3522845) (lf 3522845)))))) (node (node (node (node (node (lf 286725) (lf 3522847) (lf 1004423677142073424) (lf 286725)) (node (lf 96218610196615) (lf 1080987066810892384) (lf 936849883469054008) (lf 96218610196615)) (node (lf 12175328513094859710474) (lf 1116985074618302504) (lf 12175328513094859710474) (lf 12175328513094859710474)) (node (lf 1876069) (lf 9298167929425630068808) (lf 1876069) (lf 1876069))) (node (node (lf 13624254603) (lf 3293523) (lf 7674674273965792755724) (lf 13624254603)) (node (lf 103915460059277) (lf 16643981328) (lf 1044956066809086040) (lf 103915460059277)) (node (lf 101553901350691461164236816) (lf 9298059827641410191404) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 1925291) (lf 1004392886252634124) (lf 1925291) (lf 1925291))) (node (node (lf 10182981046450943836164) (lf 109964249595920) (lf 846758101591228436) (lf 10182981046450943836164)) (node (lf 135802102669491) (lf 7822176177757792567324) (lf 135802102669491) (lf 135802102669491)) (node (lf 103367511432038939215052822) (lf 109963645616186) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 8121147479) (lf 1004400584444756004) (lf 8121147479) (lf 8121147479))) (node (node (lf 121508719730837) (lf 14362894422) (lf 8560226089090658467876) (lf 121508719730837)) (node (lf 516151) (lf 774711499179786280) (lf 516151) (lf 516151)) (node (lf 123709890978005) (lf 1080966172667019322) (lf 123709890978005) (lf 123709890978005)) (node (lf 2105591) (lf 1004418177570586674) (lf 2105591) (lf 2105591)))) (node (node (node (lf 1597579) (lf 3211569) (lf 120959097602136) (lf 1597579)) (node (lf 3825541159) (lf 1134992876326060048) (lf 8560181066288524214332) (lf 3825541159)) (node (lf 5436448781) (lf 8265123222106065813544) (lf 5436448781) (lf 5436448781)) (node (lf 15638257863) (lf 1135024762163740748) (lf 15638257863) (lf 15638257863))) (node (node (lf 81000834017453136398098436) (lf 3375457) (lf 891789697939456012) (lf 81000834017453136398098436)) (node (lf 1071961176664260774) (lf 136347495432208) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 12470404365078758055954) (lf 9150593961442522431532) (lf 12470404365078758055954) (lf 12470404365078758055954)) (node (lf 138554573144236) (lf 936853735249412108) (lf 138554573144236) (lf 138554573144236))) (node (node (lf 12282159239) (lf 878304192388087836) (lf 81371645804564) (lf 12282159239)) (node (lf 1405158271937331240) (lf 10469507100) (lf 1405158271937331240) (lf 1405158271937331240)) (node (lf 66526963769429) (lf 16912449600) (lf 66526963769429) (lf 66526963769429)) (node (lf 66528305946681) (lf 90166329540644) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 1564833) (lf 131952334995520) (lf 7674692302657953431590) (lf 1564833)) (node (lf 1459212463857270788) (lf 8855220874082240544808) (lf 1459212463857270788) (lf 1459212463857270788)) (node (lf 1826911) (lf 1117002666804314176) (lf 1826911) (lf 1826911)) (node (lf 8658067577) (lf 105015709204536) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 11074183301) (lf 3440961) (lf 127558315049064) (lf 11074183301)) (node (lf 1400875) (lf 783720896249823248) (lf 990895279899902012) (lf 1400875)) (node (lf 131405532717255) (lf 9150368781461153497132) (lf 131405532717255) (lf 131405532717255)) (node (lf 66527500509225) (lf 9298122896727891165262) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 13892706439) (lf 3441009) (lf 76973599293452) (lf 13892706439)) (node (lf 7583670313) (lf 131948912148496) (lf 7583670313) (lf 7583670313)) (node (lf 8929206034056095482002) (lf 837765193303277614) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16040911023) (lf 860277698713649172) (lf 16040911023) (lf 16040911023))) (node (node (lf 10537361547) (lf 927833893154439208) (lf 765702102512386084) (lf 10537361547)) (node (lf 138001394393243) (lf 900805692213428252) (lf 138001394393243) (lf 138001394393243)) (node (lf 121510733439131) (lf 117661569302606) (lf 121510733439131) (lf 121510733439131)) (node (lf 8255332443) (lf 860288695038050342) (lf 8255332443) (lf 8255332443))) (node (node (lf 6510092321) (lf 119857706909772) (lf 7453331375972059414570) (lf 6510092321)) (node (lf 118210990497927) (lf 7379517376979811090472) (lf 118210990497927) (lf 118210990497927)) (node (lf 106390194929471083827036192) (lf 1117009263874179136) (lf 106390194929471083827036192) (lf 106390194929471083827036192)) (node (lf 1157563659344281824) (lf 1044940129527726140) (lf 1157563659344281824) (lf 1157563659344281824)))) (node (node (node (lf 1384583) (lf 3244363) (lf 7674584201973245181964) (lf 1384583)) (node (lf 8633913991695816810658) (lf 95662612267024) (lf 8560235117180634153034) (lf 8633913991695816810658)) (node (lf 53331750412305) (lf 7822257251347178405932) (lf 53331750412305) (lf 53331750412305)) (node (lf 136905372803241) (lf 8265123247394833252438) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 10134659219) (lf 3441021) (lf 6936804515414115024916) (lf 10134659219)) (node (lf 102816619585683) (lf 1117010363385823248) (lf 102816619585683) (lf 102816619585683)) (node (lf 64327672045589) (lf 8855392014166615818286) (lf 64327672045589) (lf 64327672045589)) (node (lf 8255332403) (lf 945860935041040404) (lf 8255332403) (lf 8255332403))) (node (node (lf 85837127663781805736280084) (lf 107214061174830) (lf 7748479277853414228004) (lf 85837127663781805736280084)) (node (lf 35738221912093) (lf 1134992876326453276) (lf 35738221912093) (lf 35738221912093)) (node (lf 51133398294605) (lf 136355548954736) (lf 51133398294605) (lf 51133398294605)) (node (lf 14020102025499227422780) (lf 860290894329774122) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 10773348923200854310916) (lf 1008922875703066708) (lf 7748524321546269409330) (lf 10773348923200854310916)) (node (lf 5973352521) (lf 1116985074618204200) (lf 5973352521) (lf 5973352521)) (node (lf 13060808272824844976162) (lf 8043708267617806041160) (lf 13060808272824844976162) (lf 13060808272824844976162)) (node (lf 3375377) (lf 945866978798223434) (lf 3375377) (lf 3375377))))) (node (node (node (node (lf 9518673074317735018500) (lf 3260709) (lf 122609506091088) (lf 9518673074317735018500)) (node (lf 100617059360903) (lf 1117024659922944112) (lf 8560235107285029503032) (lf 100617059360903)) (node (lf 120410416439435) (lf 8265069178910537269288) (lf 120410416439435) (lf 120410416439435)) (node (lf 958565) (lf 981897974504865868) (lf 958565) (lf 958565))) (node (node (lf 13624369291) (lf 3424599) (lf 828739305035202572) (lf 13624369291)) (node (lf 12684992677) (lf 1080963973643681808) (lf 12684992677) (lf 12684992677)) (node (lf 132506252353737) (lf 981879282807177260) (lf 132506252353737) (lf 132506252353737)) (node (lf 16846250155) (lf 765688908842614796) (lf 16846250155) (lf 16846250155))) (node (node (lf 10537312389) (lf 116561319460880) (lf 7748542319452104507412) (lf 10537312389)) (node (lf 135801968418983) (lf 8855193845887406506012) (lf 135801968418983) (lf 135801968418983)) (node (lf 1108007568553951430) (lf 131953878499386) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 16712130791) (lf 1004406082002976804) (lf 16712130791) (lf 16712130791))) (node (node (lf 8117414157133615939732) (lf 16644595832) (lf 945846089486581796) (lf 8117414157133615939732)) (node (lf 1564847) (lf 8264916056523206393896) (lf 1564847) (lf 1564847)) (node (lf 121510733455517) (lf 8043735281518988918842) (lf 121510733455517) (lf 121510733455517)) (node (lf 2056439) (lf 1004423675128807474) (lf 2056439) (lf 2056439)))) (node (node (node (lf 1089541) (lf 3277107) (lf 127550328922200) (lf 1089541)) (node (lf 7046766629) (lf 819747494782369808) (lf 909830484728037436) (lf 7046766629)) (node (lf 61028331806795) (lf 9298167911833444024360) (lf 61028331806795) (lf 61028331806795)) (node (lf 16577781959) (lf 1135026961187029068) (lf 16577781959) (lf 16577781959))) (node (node (lf 85771370446980) (lf 3490145) (lf 909804096448970764) (lf 85771370446980)) (node (lf 3154485289) (lf 954873077803057168) (lf 3154485289) (lf 3154485289)) (node (lf 120410953392339) (lf 102266258800686) (lf 120410953392339) (lf 120410953392339)) (node (lf 7584211023) (lf 105012756414476) (lf 7584211023) (lf 7584211023))) (node (node (lf 12416376981) (lf 954870333855924252) (lf 6936723459416915230756) (lf 12416376981)) (node (lf 16711622839) (lf 123155772080156) (lf 16711622839) (lf 16711622839)) (node (lf 12691792317210438565960) (lf 123158724870216) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 113643749955258445145505848) (lf 1004423674189283364) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 1564827) (lf 954873085252239432) (lf 909818390100131878) (lf 1564827)) (node (lf 1630279) (lf 102265856147496) (lf 1630279) (lf 1630279)) (node (lf 778319) (lf 123151745384512) (lf 778319) (lf 778319)) (node (lf 8658034801) (lf 1044957721445335096) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 4764917767) (lf 3178821) (lf 7674512144379207122956) (lf 4764917767)) (node (lf 90067113590792198824411146) (lf 94562295316496) (lf 8560199086184591867974) (lf 90067113590792198824411146)) (node (lf 8781650092566125297806) (lf 109962706092076) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 108807751456828358694338600) (lf 9150593980134220103758) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 2214731789) (lf 3178869) (lf 6936714443421567451156) (lf 2214731789)) (node (lf 4362412049) (lf 981897974504865808) (lf 4362412049) (lf 4362412049)) (node (lf 64327672045651) (lf 963865983540789294) (lf 64327672045651) (lf 64327672045651)) (node (lf 7584161873) (lf 1004393986301149204) (lf 7584161873) (lf 7584161873))) (node (node (lf 14698111123) (lf 1080956280485314600) (lf 7748434241857140441124) (lf 14698111123)) (node (lf 7010609527555859234970) (lf 1116978477548437532) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 120410684874907) (lf 117661971955796) (lf 120410684874907) (lf 120410684874907)) (node (lf 16980599003) (lf 1004413778718703654) (lf 16980599003) (lf 16980599003))) (node (node (lf 303139) (lf 131952334995532) (lf 891806190613872682) (lf 303139)) (node (lf 127008023044231) (lf 7379535391378320605224) (lf 127008023044231) (lf 127008023044231)) (node (lf 1013431976714698912) (lf 1080987063388209216) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3219847) (lf 1004413780866187334) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1646725) (lf 3408207) (lf 8560027917512914272268) (lf 1646725)) (node (lf 1417261) (lf 1080959575597105168) (lf 111058459754570) (lf 1417261)) (node (lf 44535388905489) (lf 927836086473326636) (lf 44535388905489) (lf 44535388905489)) (node (lf 9150666052579048063144) (lf 9298167937122211463254) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 12013723795) (lf 3383707) (lf 7748461254658811691028) (lf 12013723795)) (node (lf 837769598262853778) (lf 1135026961187029008) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 14765695186) (lf 9150593962542034059310) (lf 14765695186) (lf 14765695186)) (node (lf 16846315731) (lf 122605479329812) (lf 16846315731) (lf 16846315731))) (node (node (lf 121506572230805) (lf 963877534318641198) (lf 846766897684250660) (lf 121506572230805)) (node (lf 11658900734477227884572) (lf 9150539909450900865052) (lf 11658900734477227884572) (lf 11658900734477227884572)) (node (lf 51133398229021) (lf 100060658925622) (lf 51133398229021) (lf 51133398229021)) (node (lf 16980598973) (lf 105014769680426) (lf 16980598973) (lf 16980598973))) (node (node (lf 1026915284316102818) (lf 1135023667417153620) (lf 936846584934170674) (lf 1026915284316102818)) (node (lf 12101532535098593321030) (lf 7822320299542938452008) (lf 12101532535098593321030) (lf 12101532535098593321030)) (node (lf 1876163) (lf 8265096218100487585864) (lf 1876163) (lf 1876163)) (node (lf 3227925) (lf 122609103208522) (lf 3227925) (lf 3227925))))) (node (node (node (node (lf 1335429) (lf 3211559) (lf 990907373118521426) (lf 1335429)) (node (lf 8486322024707362447522) (lf 774704900767711248) (lf 101162855104568) (lf 8486322024707362447522)) (node (lf 1053955576127045770) (lf 8265096200508301541416) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 15638241445) (lf 1135020364117164108) (lf 15638241445) (lf 15638241445))) (node (node (lf 24740957921293) (lf 3277145) (lf 7748479264659274694668) (lf 24740957921293)) (node (lf 1433647) (lf 109955995140112) (lf 1433647) (lf 1433647)) (node (lf 1080987069898670280) (lf 8855364991469339918380) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 16980467885) (lf 860288693293219852) (lf 16980467885) (lf 16980467885))) (node (node (lf 1237015) (lf 123156241842192) (lf 936830092259754004) (lf 1237015)) (node (lf 9076653869361651925142) (lf 774704902110019612) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 9076798001593970114710) (lf 622656) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16577880247) (lf 909817291058266148) (lf 16577880247) (lf 16577880247))) (node (node (lf 270351) (lf 900827140340645946) (lf 8560280132286187012132) (lf 270351)) (node (lf 96718788228421268288241696) (lf 95668786282536) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 139103322218653) (lf 9298276008120105762874) (lf 139103322218653) (lf 139103322218653)) (node (lf 2023663) (lf 97864320278578) (lf 2023663) (lf 2023663)))) (node (node (node (lf 2483200005) (lf 3522871) (lf 14966227032) (lf 2483200005)) (node (lf 11342766245) (lf 927833887449874448) (lf 8117504244514963456060) (lf 11342766245)) (node (lf 100948774286038799349235726) (lf 95669054717996) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 1908841) (lf 1135043453861691468) (lf 1908841) (lf 1908841))) (node (node (lf 94568470126724) (lf 3195235) (lf 936825694213242892) (lf 94568470126724)) (node (lf 4362461225) (lf 1080973869248479248) (lf 4362461225) (lf 4362461225)) (node (lf 120410819158163) (lf 113261375242286) (lf 120410819158163) (lf 120410819158163)) (node (lf 7449731119) (lf 990868890211549196) (lf 7449731119) (lf 7449731119))) (node (node (lf 1515669) (lf 1080971123422527516) (lf 747687704002871332) (lf 1515669)) (node (lf 33539064487979) (lf 819740898383806492) (lf 33539064487979) (lf 33539064487979)) (node (lf 67626206978123) (lf 13825065036) (lf 67626206978123) (lf 67626206978123)) (node (lf 1153058410315186360) (lf 1044957720103157796) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 1564815) (lf 1008916280780783688) (lf 8560235097389424853030) (lf 1564815)) (node (lf 47834057990151) (lf 113260972589096) (lf 47834057990151) (lf 47834057990151)) (node (lf 1827023) (lf 954876376337989696) (lf 1827023) (lf 1827023)) (node (lf 8657969217) (lf 1004411581171810364) (lf 8657969217) (lf 8657969217)))) (node (node (node (lf 1237127) (lf 3293509) (lf 666609718449569804) (lf 1237127)) (node (lf 96218878664843) (lf 963864884028997648) (lf 945864779305205830) (lf 96218878664843)) (node (lf 44535523156041) (lf 123156845821996) (lf 44535523156041) (lf 44535523156041)) (node (lf 132506789404873) (lf 8265105231896812109908) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 1812111379) (lf 3375481) (lf 8560027921910960783380) (lf 1812111379)) (node (lf 11216124835161132335144) (lf 1135020364117164048) (lf 11216124835161132335144) (lf 11216124835161132335144)) (node (lf 64327135158293) (lf 900815588086579246) (lf 64327135158293) (lf 64327135158293)) (node (lf 17248952553) (lf 1004400583371014164) (lf 17248952553) (lf 17248952553))) (node (node (lf 8043618171440365453450) (lf 107213927055404) (lf 7674674287159932289060) (lf 8043618171440365453450)) (node (lf 9224227823600260169882) (lf 8265042150715703230492) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 9224371956933029675162) (lf 138552693194836) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 16846250203) (lf 1004423674323501094) (lf 16846250203) (lf 16846250203))) (node (node (lf 1351843) (lf 954876383787122766) (lf 945849386142416938) (lf 1351843)) (node (lf 8486466154191170060422) (lf 9150422822457658785832) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 843877) (lf 1135043453861691456) (lf 843877) (lf 843877)) (node (lf 3285391) (lf 108858027212870) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1138699) (lf 3539279) (lf 6936741460621285212172) (lf 1138699)) (node (lf 33538124898341) (lf 524304) (lf 1044949469739286608) (lf 33538124898341)) (node (lf 62128917192777) (lf 1080958476085624876) (lf 62128917192777) (lf 62128917192777)) (node (lf 9150666052578913616040) (lf 105012756471820) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 14161436819) (lf 3539327) (lf 828743703081713684) (lf 14161436819)) (node (lf 8929061901273685835922) (lf 1135039055815114768) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 14765695124) (lf 109963377180726) (lf 14765695124) (lf 14765695124)) (node (lf 68727597867109) (lf 105013293514772) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 88521223348365) (lf 1135014320159031342) (lf 891802892078989348) (lf 88521223348365)) (node (lf 139100905906333) (lf 9298140883638609985564) (lf 139100905906333) (lf 139100905906333)) (node (lf 53332555767837) (lf 9150485880549023481910) (lf 53332555767837) (lf 53332555767837)) (node (lf 1153060609606779068) (lf 1044957720505810986) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 1368103) (lf 1080981569252753494) (lf 8560136028093227171896) (lf 1368103)) (node (lf 127557309112518) (lf 9150485872852442087464) (lf 127557309112518) (lf 127557309112518)) (node (lf 1892547) (lf 8043744296414825070664) (lf 1892547) (lf 1892547)) (node (lf 3375389) (lf 1044946171204460618) (lf 3375389) (lf 3375389))))) (node (node (node (node (lf 1335431) (lf 3244331) (lf 115456506216511) (lf 1335431)) (node (lf 1384489) (lf 900805692213133328) (lf 7453376421863937851452) (lf 1384489)) (node (lf 6241755211) (lf 8043744278822639026216) (lf 6241755211) (lf 6241755211)) (node (lf 7047274535) (lf 1135023662652096588) (lf 7047274535) (lf 7047274535))) (node (node (lf 81000833945388945089052676) (lf 3473755) (lf 846753703544717324) (lf 81000833945388945089052676)) (node (lf 131403384971431) (lf 117653516058640) (lf 131403384971431) (lf 131403384971431)) (node (lf 47834460741651) (lf 9150548925446248644652) (lf 47834460741651) (lf 47834460741651)) (node (lf 16980418733) (lf 891789696731439116) (lf 16980418733) (lf 16980418733))) (node (node (lf 1499287) (lf 136352529055760) (lf 8117513229723985657876) (lf 1499287)) (node (lf 35737953558569) (lf 95667980976156) (lf 35737953558569) (lf 35737953558569)) (node (lf 53332287348809) (lf 14630469696) (lf 53332287348809) (lf 53332287348809)) (node (lf 9150697582724241866934) (lf 945860936114782244) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 86441664369572614215221262) (lf 1080966176089964602) (lf 8560090982201348735014) (lf 86441664369572614215221262)) (node (lf 5704884297) (lf 7600842277067709333544) (lf 5704884297) (lf 5704884297)) (node (lf 9298167940976811344028) (lf 963880277192015936) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 1958079) (lf 1004411580903374904) (lf 1958079) (lf 1958079)))) (node (node (node (lf 1220741) (lf 3522875) (lf 120954064461916) (lf 1220741)) (node (lf 12416524453) (lf 1008898681950502928) (lf 990895278289256508) (lf 12416524453)) (node (lf 131405666967755) (lf 7379481350381815316524) (lf 131405666967755) (lf 131405666967755)) (node (lf 66527500738633) (lf 8043744299713359953998) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 5301985295) (lf 3211625) (lf 945832893468000268) (lf 5301985295)) (node (lf 7583834159) (lf 116553870311440) (lf 7583834159) (lf 7583834159)) (node (lf 8929206034056162730178) (lf 131953073193006) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 16175194287) (lf 1044957718492545036) (lf 16175194287) (lf 16175194287))) (node (node (lf 3959660571) (lf 783718705078321192) (lf 6789167521225479897124) (lf 3959660571)) (node (lf 103916399648939) (lf 7822257242551085383708) (lf 103916399648939) (lf 103916399648939)) (node (lf 104576584825608357357961242) (lf 15033172044) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 140754200363192) (lf 860280998456541222) (lf 140754200363192) (lf 140754200363192))) (node (node (lf 4362346525) (lf 1135017070347386952) (lf 1044926380800540710) (lf 4362346525)) (node (lf 118211393167559) (lf 123156577386536) (lf 118211393167559) (lf 118211393167559)) (node (lf 53332287299617) (lf 963886874261880896) (lf 53332287299617) (lf 53332287299617)) (node (lf 17249050849) (lf 1004417078730031164) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 13355835527) (lf 3342663) (lf 6789140486433576091660) (lf 13355835527)) (node (lf 102816082649227) (lf 1135001672419213328) (lf 936859779073704010) (lf 102816082649227)) (node (lf 53331750412361) (lf 819749694476828716) (lf 53331750412361) (lf 53331750412361)) (node (lf 136905372803301) (lf 9150566961834990714964) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 3422773267) (lf 3219847) (lf 8560036929110215540756) (lf 3422773267)) (node (lf 11289668611578869858322) (lf 1117009263874179088) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 5973385237) (lf 8855337970971087274030) (lf 5973385237) (lf 5973385237)) (node (lf 1990771) (lf 1004411578487455764) (lf 1990771) (lf 1990771))) (node (node (lf 33537050976269) (lf 1116987276527599660) (lf 8560118002699601379364) (lf 33537050976269)) (node (lf 68723839311931) (lf 963856087936237596) (lf 68723839311931) (lf 68723839311931)) (node (lf 53332555817045) (lf 123159932829786) (lf 53332555817045) (lf 53332555817045)) (node (lf 2072701) (lf 122606687518758) (lf 2072701) (lf 2072701))) (node (node (lf 1351717) (lf 1117005970372755534) (lf 7305739413381651562546) (lf 1351717)) (node (lf 5973286983) (lf 954855485616947240) (lf 5973286983) (lf 5973286983)) (node (lf 942183) (lf 981894675969966152) (lf 942183) (lf 942183)) (node (lf 3244301) (lf 1044957722384859206) (lf 3244301) (lf 3244301)))) (node (node (node (lf 5033517067) (lf 3342673) (lf 7305712370893166362636) (lf 5033517067)) (node (lf 4094009357) (lf 14227767312) (lf 990907372917162066) (lf 4094009357)) (node (lf 101553901350691461298487368) (lf 7896107278036934131756) (lf 101553901350691461298487368) (lf 101553901350691461298487368)) (node (lf 7181262891) (lf 666609717040283660) (lf 7181262891) (lf 7181262891))) (node (node (lf 1243008891726479364) (lf 1335312) (lf 7748479269057321205780) (lf 1243008891726479364)) (node (lf 93696104730989123407855638) (lf 6715371533333206204444) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 48934106587159) (lf 123157516910646) (lf 48934106587159) (lf 48934106587159)) (node (lf 13724918087124272316500) (lf 1004393987374891044) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 121506840682637) (lf 13423370312) (lf 7748542328248197529636) (lf 121506840682637)) (node (lf 1135011022429847708) (lf 6420241649148895789096) (lf 1135011022429847708) (lf 1135011022429847708)) (node (lf 68725718556749) (lf 900822184887844922) (lf 68725718556749) (lf 68725718556749)) (node (lf 1007727) (lf 860290894866645042) (lf 1007727) (lf 1007727))) (node (node (lf 56628540203047) (lf 1008926176385433690) (lf 8560181064089500958776) (lf 56628540203047)) (node (lf 58829979623499) (lf 963862685006004264) (lf 58829979623499) (lf 58829979623499)) (node (lf 1925283) (lf 8265123239698251857992) (lf 1925283) (lf 1925283)) (node (lf 3359007) (lf 122609103437898) (lf 3359007) (lf 3359007)))))))
set_option maxRecDepth 524288 in
private def p34263 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2124457c8b1115d4c3e1c5875926171ae43d153098b6216542e853078b660e2c3ad87a2832b1bcc07b82f28327064c0d08194a5ff13a406c810690c718340f247d98c4201441de47d787ea01d20f1c1e3260d1f2e01e80ae8e7f126c277473b8ea21e8a205c73f0f0e1cea0f1c40b24261f5c3ec81e28817485c20586e1241a1f5c01185ef0bda1f2c900808725fe150c84484c7006a13e44319207084e078a431d2170dc248342a185df0c0e17bc2f58413085610f48fe83e107560ee440dd2c5109d1f2e90b840b0dc6478c2f285e10fae01dc01180130c0e17c42f69309211202148e186192616456c987931323ea4c8c40487cb1036218a989c189052602da987c26f04ee02dc0c491f4a61310840f1486384a60cd417a440b8fae078c3ec92130816470c042809126551f66214841f2625102e303930b0c32456c97488110fb2215c0f187d70046006c90b85ef0bd2102c900808725fe42241d5842707b60f8498492068817181c985861922b64ba440487cb116a218c40d827103c6073c3eb8077003617c42f785e91f4e3ea4210841d0cfe422490385e704a2020c040861d0c3e0a5c8fe91a3043a0fc41eb83d5025610ac0dd840b0b96072429984990d32168297fc5ef0bda1324269930ea5d308bc138896683c7181c90b87d703c64ba442b87d9102218648ad81cf26164c92974c3a9006a422404192fe90b717bc2f483f107a91fc6117915a8faf4c8490b85ef0bd64c9c40487cb11021f5c01e803f211243c4210842909d2480490992e908311f5e993880f0fae1fc430c915b0076216c90b85f10bde00b406a931f21e213a4082532ba1124ca62109200a63f035440887d910ae20243e58881242e181c07580ed23c6483437184d309520eac27c931ea64f18648ad803b039e181c99253218c32456c01d81cf242e181c990803f21e24c9c97b53218c32456c01d81cf10b6485c30385f10bde00b4990932790ae1f644089325845e0792991c1cf04ee079a990d2f7075a43c426980ed24194c7e2f785e907b60f841eb91fca63b072409d531b90aa1f5c3f8810090b74c2c42d5319830602b2985c6190076456a42dc85b26324c2a0b8c17101594c6602c91a303a2181c11281e490b7016c8fe8049003a216a98bc2992385216e40887d910ae20243e5885b0c3a485c30385ef0bda0f841de83ab09f2132426984c324194c36986881a83c70f6c0f15315845e259a989d201010e4222988c185008602ba97dc1c9037521a63eb88d10e011f4e38e812b062d078e43492010122021c8e1908903c609e498541e390d2480498888570fb2204442987d30fbe021c84492fb0c0e01dc0f180a090d321a4983c615242921a697d8869109e1f2c43185e900ee009c00d83e123fa0f5421584070cfe470c04286192112456c13e8607260d4bee7d38fa9006a00e484492fb21e14bf61f4921490d3485c30383ad099217b401380231f4e3ea497b84d321e24834262815310d24bf2988c6070bda009c0118087211200d41d684c9242e138c2699213261f48342a184c4a61b2374427530790ae1f644089307261718648ad53078036004c982896683c7021c84480350122470c0e985e9004e006c0689207260e078c8ad8617242a0f84984d1fd087a0f52983c01b00264c1610f8074a5f7020c97d530381b60412980c161014921a60a985330036004c03a80771f4e3ea4099812d0376022c0449201238619fc0e9821f0842102443188690f961f6440488232602456c11b91a304ea0a641285301806a074c13c861303c54bfe97b90f11f4e3ea41d4803525fb422497dc08125f304cc09681baa5ef183c01c84e907594bd636b86d30f454bce26b92f181b6041a977c61103cd4bb638e812b0a254bae0e0819f0b861ffc47788a6a5d314cc2a1920d25cf1b8406d84aaa5cb041c971c80f25c323143f852df901e1f5c3f88104a5bb067c44e88e510014b6e35f82aaa5b31d3c2ab52d7810a02b296ac5b10ba904d61cd92d4825f04d409781baa5ab1a44048841681cf03a407381baa5a720ac46e88cea5a31b2422752cf871e1b2415552cd871e0aa294bc5b70d92114a0bbc16b02ee02a40dd80e703b202bc016816b02ee4a5a965c5b7089d4b2695881ba90bb229442e52c791ba218a962c7cb10b54b0e0eb81f2a583001c000861f04014afe46e881aa57b04840dd48858fae221245fc0010c3a0eea3e7c7cf117d4aee36c8670905f1f5c417481791be205a152c38f05494ae63ec8868903b205c46f881c902b237440a482d905a207e46a881ea56f075c0fa52b5915a1fa646587e88d570494094802c8d4f1aac2f586a6a567049c091802ca563047408d802ca55f1d3c0a58556a55b185436e52ab80ca086a954c83b11de2382953c0eb05e54a8e3c6878904ae0aa2950c1d9053a0992901c4290842480a4d4c147029610624bac1a5035a06424b3c1cf03c524764e4849d138924163c6878502920d4a47ec8fd13522414160896691fb23f44ba82bd12394a76950929d25464a966f0847d15554a8e23b84611c214a869508e31158e11e46f152a188ae4a7e7018473156d115e235846f08ae2b4294ec46d08e2116c6f448fd857e0b5447e529b8f1a1e2c94cc05d252f01840dd5295857e0b5453852938f161e140aa8556a523010c08a528f89be0e9a946c1c7072d) (ReplayFast.packedGroup 6 0x4a321cbc383072d213601c928e8a7b16ac29e45418b56150221cc5af087114ee2d5853a8fdb21343f6484b909a212a41fc84d107d20de4268836833f22c40cf47fb91621fea43ac8b110e9218645888a08fd722c43f5484391622182007c843001d204e42188128fcb210c3f24833908620ca44cc8a511311f8e45287e2910f229444340539196014a464c8cb119121ce46588729117236c445488f91b6223a072c8e501c9231647288e2913b239444e480791de201a3edc8ef0fb5226e477889a911b23bc446486d91de21b241dc8ef107522ee46288d0912f231444b4839918a20e243ec8d510f9219e46a886690832354420482991aa20a23efc8d50fbd225646f889490f7237c43d482791be209a402c8dd10091f2646e87c891032374440478391ee1e0a45cc8f10f0522de47a8782916b23cc3c1480791da1e0a2f3c8b70bcd201645a85e6900722ec2f347ff9172179a0cfc805033d1fb6403819e8fbb200c0cf47db8ffe067a072c7ed01c9014e3ee8052801f1f6c00747d58faa003a3e8c7d1001d1f363e6800e8f931f24007433b870a0cea19ec385067914fe2d5853e8a0716b428145058b5a1412283c5ad0a0d10de2d78436886b16bc21a443b8b5e10ea2e1c5a90b8517062d485c0a787071c9e152d98b664b622eac5b10ba94e4e2d89392a71707649c553678b6a4d9a9ccc1db27314dfe1c5937ea71f0e749c7533d8c664cf20fac1d703e94d4e0e29352a6cb19fc9b2533787364cda9a1c6f326854c9e1cd9326a613072c984485b80b6216a997c39b265d4b6e1c792daa55f164495742a7871e0a9a156c38f055907b60eb81ec83df075c0f744538b6e114a132c1db04c909a60ed826884cf076c13345538b66154a20dc39b083510561cd841488270e6c20952a783ba4a9a226c5b70899112e2db844a88a316dc2284315871a0c5218cc38d06310c6e1c6831a897f0e7425f435787160d5a1a8c38b06a10d3e1c5834e8437076410d421783b2085a10ec1d9043909ae0ed826aa543022495042ef83ba0bba179c1dd05e5131e1ce84c689830e74260421583b208521ebc39907ad145e2da85168a2b16d428a45138b6a144a189c38d06250c5e1c68316a547030495142f783ba0bda178c1dd05e10bd60ee82f484db076c13643d987320f621eac39907a90f461cc83d087a70e641e944178736105a20cc39b083113161ce84c48a1f16d428745118b6a14422e8c5b10ba1156e2d9855a8aaf16cc2ab45558b6615522acc5b30ab126a61cd89a88b9f16c42e745cd8b6217322e9c5b10ba54f2e1cc93caa78b0cbc9e253978c324e5a9c4c39d27114dce0ed9372a5db16d4976419583ba06523e9c38d0fa54f9635f86dc8553085410d862d05512006400819ea7c703b40739367267d4f8601c83aa906b236c41a52d3a5a60b829ebd3d70dfd4f7e12a834ea7bb34949e98bc2a7b705240c541f3842a085c00885e903e54f6637f83ab27af215c46953d581b24e929e9c2cf150d4f463f988d2a79f01749e48218a79b1a4c34c860485471e8c15181baa797019431983d8a7930314060802ca78f17dc0108218a78b0e34389811f062d4f0e2d487b90b854f062c985d0a66b11c499a53bf858a0b1c552511d89ba134c274911ca77b1d3c2c8877689870e74261539d82424e729ddc6150ce54ee60e088b3276f059c3fec84d0ff9171e2d485c6a76b149c28e8c20a76718a433953b1a24a139494353af8d761ae430253ad871a047c18953ab9156236646d88d8a75318a433753a7a252135494253a5807204149d1d35d0755130e37984c2a7430e74279539f828e02a40c5539d8b6a1c641e28514a737073409d44c381ee130a9ccc39b0d2218129cbc045052202da9cac5b1039a1efc2e8435387160d4a9c9c1cd0ba120964218824a72307240d5818ea71f03b4262538da70e4e2e02c821aa71316cc2da84bea70f18c431687a2a70b09541a842e183aa0b829c1c2c119a94e061ce80ed09854dfe3a88352a6171ef4985537d873a130a9bdc11f06314de60ec8629042d0d561c58354a6ef0e2c3a88354a6eb05240c853738d22024413553718b2e1262155c38f05554dbe305864e849f074c03c824ea6db0a9c9b5c6c70d8618122eac48f0f8a17525a8caab16a2025c63d53698f1e1e1439e53678242144a9b2c1d300fe094a9b1c1d7051a07d242bc8a510ad4d8606d803709ae4b7c97747f3914a1fca0fac04503e94d7e214816125ee4bfc9aec8590feb210c3fa535b8be617d43ae52ab8c664aaa9acc6150c524cc29abc7950f221e3c108831b03660ab28f6c5270b85474e8f6833723a54d563d68396a6a716a43da847d0b894d46054817700ba00b29a7d2bf10114d3699887bb0f454d2e1cc85b70b6a0f62399c7310e661e8a9a4c07f04a120ae46e882aa68f075c02381f2a68b0aec1688a62a68703dc26342ff870e0bfa9a0c617016d4cfe1cc805f01920f6299ec30525554cee01692b305d60c5a99cc6170506011405b5337810e105299ac47d08ca2af2999c8a90ff323943fc53318e9a1d2c30241f18aca323a05bc1d703e102ce0598013016d08660ec8218a65f021c20b52ab83b24aaa996c68d082e104c01287530c094cae0a08540a5a316dc06492d0a64f021c20c444f87320aac227806507b14c963468604a643185434286a4a63f)) (q (ReplayFast.packedGroup 6 0x359c66086bf0d3a35a46aa94691a220d7ca338d6303961f142e986dd0cd24deaa34c6bf0292511c12a83550dba4ab43aa87590cb21812a33cd2502ee1a746b487ad1a86519c9aa923702e60a2ca3687410e8a0d546884d5582ee0b546b382bd19821a746b487ad0d7e4f4c5e1944d26aa263c4c694691a220d7c3a28d4328da358c0e587c50ba61b742ca86691aaa0e7c699546da8ce502aa03c7bf280d512e3e292d49ac307240c54b3384de3494543944d02ee2ccc16a82bd1ace330435f869d1ad2512c04a8d611ac61f1414592cd034a4b526b0d4490afa3582a25c1770d3a35a49aa836b1a86026484a54458f22505aa1fc8a70b8d4fde3df93f691ef04fc47b5415828a051c0165377829a06ea964c1210a2923de1b2943e867b227443742a382924dda0bbc2a3150e05dc0e58d2505aa359c3e2848f26f617420bbca87282a34941648c5b2896358c9aa82a3282a34943dc8a87289a0b2462d82cf17860af46608d4328ce171445488c5131e2634a3680ab259205dc6889445034a23da0bbc2a3282a2a1c9aa8d25059e2f0c1648c5b057a33046b187b9289a350ca3385c511522314453883b28da4b2405586bf071e263c3a2835f1f8a51bc06492db259a05dc12381c9031e04f419e546f9ac60a8ca0a8d250f722a1ca2682c918b60af46608d4328ce171445488c528da025445687e91a9a02f406952c9815202ac4c7898d02e605fc1c78073092216dc06492c8a8db358c6a1946726aa34944c7898d28d251b46885469a88a0694a34546d8f7251ae3a2835f0ecd23de0a488f7288a063c07593c8a8d3052447b8255288a062c0758295008e4f22a33c5792895519638a87a2a8c70fec35b8438a8c31d541a9945f8dda1e8aa2ec1c9031d516e02392b6a8b31f3c40554579352114aa2ac849115e171aa22c1492889514601a80a4a89b070c6924d018eb20d5217ec4af0aae1e3c28942a39a862ccc5438d25286a359c1648c5b0d3a35a42c28a871666350ca2694351ace34942468d4d057a330435f82c918b60b3c5e180bd0b5e1f142d88099037a263c4c682fd0546344217ec36b070604fc3a294510fee1fe441d87db108a0cec19e88e505fa091c6808205054d514e12a9417035a4ddaa28c13f06ba05a2a27c1bd2892507e1b2941ea89b350c5998d630af62a1c04c81bd282a34943dc85c5057a33041648c5b1ac2512e34e8d689ac3316c45487f9037a4d541b5941f02d2344409e814104aa35843ad8354a89315f43d585c4a88f09543c2878906aa06b4a0b544584aa505ca20c79106a950fe3a2833ca83706541a9540d8f8a174a9eec68704cd4dee699943f1a8541ee13e907aa57b16d495e5355a82a4f74543940d08aa4dec6b187c526a94dee9bd940da82a506ca0687c50396510496a5443918a2112a20d41b282a072c3e285d1282a123c6998d43283650fe2ca839f1aa950365438d63283634941648c5b06ee35a41b88d110e8a1ee40e28359281a350aa1ec10f021600b2a1dc073092150e6102831903664b6aa1bc88f0a0d50d616a8d24a78312bc9b353538f6a4f049a95355a6aa350aa0dca872836316c1648d24a8670794a18c81310b1506ea0d869d282950be2c485d0a85b1d241fd8540a85702fc21d54298eb6156aa13c69b0c0950962ad8559095e1692a0dcb331ad2506c6b1857d0f5607041ac8a871a8611cc04c85c5115222b43fc87e902d2067406954238a3e50861d8870b0232141aa0fc7450afa1eac9e0541d823e0c5aa0dc381282a1f142d893dd131e2634692837d150e0af466086bf0547505c0d286bf282e06cc0d68255054e082434a869b0c0a1d5415186ed06ad50663aa814d05da0d5aa0bc255259950566b38d2505aa2a1aa09c7f9100150463b387fd8ffa23aa9aac46f08ba34cc6a6866926a9503e02c8218a81b15e4a05d3c10b8950263148218a80f072c2cb85d2a80b072c96a540382961562a00c63307ad4ffe43088e8a7fb0724088818ca7f71e5c28a53f9867a091c96647eb8fd621229fbc59727dd4fd698f85c4a7e7047c09d53f1810e02d2999c1692666171230bc0410c2d4fbe0e585d087df0ec41f753ed80ae01d23f3c86d0fcd4fae35f92cca7d31b2496653e780b601d29f1c7450ecd4f7e4428854a79f1d0c29f53c18ece4efe46288a88fff215c3ff538d904a200a30bc61725854e16086813aa6f74d24543536d900e229a02bc05500ae06ea9b0c19f116d4d7e30793d8a6b30efc28a48db8e86236a9aac6bd0db94d4602081eca69311cc6a153458d7e0a9a41fc83f11654cee07b86f305e94cb602092c2a657004400e8114a6470e3c9f1531980864d42227c38f089d0a8e1c782a2a6170e3499d52eb8b524baa97fc04326310aa60ec82a8a5df0e349bd52e9871e4db2947c1d927194a360ec93cea3db1ec48f648f787164f7a47ac5b1278123ce16193be8e9b1d3498548f1871e4e12477c2d3268923b60ec935891cb0e0c9aa48e3839e4d8246fc03926bd237633f934891b716ac99548d5806e4bba468c6112645218e0e7886291970e6c99648b180724bfa3ebc03d0fad229630692e885bf075416f425383a6094a128c1d304a117162d485c486030e1c180420383a2080a100c1d104010c0e1c3830283cb073c0f241e1839e07820f3c1cf03cd0b960ea82e485c7075417148a18706) (ReplayFast.packedGroup 6 0xe3406d84d505e21b7c6aa81d11012220440284ab0cfe14cca878ffaaabf0e2c1c786872a45557629a8408aab718741f195598d9e1932aabc2b30592334aaaac321151d554e30e864caaa31b7436780d115a5552e1c5838f2a9954a60f29431075135566aa954b2a51553e0c280aeaa9b0a54343826caa970e341c7823d26f1552636c866caa8f292461b82bd1899551639294f2aa8717cc3545541850a3a22a9fc60b0c263ccaa94d5291aa954f65bf82bd170d54ee2f986a0aa7317ec350553789b23c92a9ac2d505823332a99c6cd0c9954c6342932eaa5f13a49ea5529aa521e343cd87371f4e05daa96c7372a571c940bb55298472537aa70c38d29c1549e0c480aeaa4b26340f25523810a09b2a90c0790141547e1c5838f2a3b1a44048826caa3719fc203551985aa0b0466555178f9220240f255159532299c15f8ac6aa271824a8954f581b253d2a89c6e31ea54dfe9bf84571bd2117455a502d871a0e3c7d8c63300ca08727d3cfa71f6240cc392902c9f631ca439390429f4f3e9c7d687231f6154463328734aa1f1a14993550d803602baa85c07b10221f8c0525509887a04d2a83c98d03cd540630e83b8a9ff150c99354f780b60f5aa71c77503120dfa9eed2df03cd3d4e39184e10dfd3d2e0ac875f06fd1bf640788bb0df90bde1c5838d01ee1bcc17b4f438d0a1a8277ecaa705663352766c38b071e53da744c38b071e4f726aacd551d1132fe69182bd197d3a267a98efd07163d0c744828f06f53a267a18f531dfa07d47448ecd0716069c0d794ff1e953d0e7a98efd03ea3a247668f471e96057c0d381af03163d0c5934f4783ea0e2c0d381af051e1dd4a804f439ea63bf40fa8ecd0716069c0d7838f1e963d0c0c58b1f164a0d6c58a869d057e2cc20fac619052207d27a1cf531dfa0e2c0af835d06ce3a241488c4a9e7f0d746894d559ea63bf40238d55071a0e2ca3a8f431ea63bf4a7195071e7e0a3c7a583371a0a0e4411f8f46aa0f3d4c1428efcaa0b0cc439e54f1830a53ae04380ae9ebb0a3c95b4f53a9e2538c1218f529eb353ac0f24f53a9c6087c7ac860d0076218c40888571eba0fac7a94f5d87563d4c26e8f5caa0706149485501831a0de2a7fc18b02be53f65938b2506be2cd2a7dc72302ed53e63ba837ca9ef021413254f5820a4b8c43154ef806e53baa79c3e10c3a4dbaa78cf470f1a1e6c7a98f5d0e721c9c0bb54efa5be0792a76c1e729d71bfca72c8bb101d538e1c694e319ea2eb41c794e4a9d30e2c1c682f105de17b400a92c2a9c3538419954e5856e32b2a71d4e51dfa53a47a981371d9a53aca7186111eb953ae2708f5ca9c753a409b8ecd29d6539477e803729c61c8408287f311a653b47a18f5d0dc61bfaa76c38b071a0bc436f86ff1eb953ae1c5838d01aa03641778f42a9d3538c3c6879b0e71539e0da81a702755396a71878d0f36185c39a54e3871a05dc1998f4706420c8c5d854e18f1a1e6c39a54df871a0e3ca6ec0590429512e246944aa9b70e143a28806a9b334541af8d06a9af50c44b354d583b6076415354d3897a145aa2fc6f128bd534668b8a7708e63482949c02d27924a4aa67c099037a05a2a66c1cd024217443c38514a997069496554c98d0e1a82a63c1ab0ab551e60e280bd28f2171aa62c0bd1122223443988a708761deca5854c387d64dbaa60c1550eb6155aa5fc7bb0e71170e3d585c2a97b1f0c39c54bb8b2a52e63e193ee867704fc3a2833aa96f15841fd845924c152d63e1849325a952ce3dc94b0a5371e2494d82aaa963071423c85c686031c2c08c8300a95f184c1d553d386ca4f4aa56c745281552ae3558514a95304ac28b54a78e0e1cb2a52c145031503c607a80f10375528e25b85a0a94315e42bd856116ed527e0c89375028e09aa5b8c5790af615cc5b8549d839616542e7549ba9362bcc22c8ad4a93711cc22e8e4ea9330e2c0a481baa92f05241aa52ad8f0a1d543ac92ad0c09525610282aca9271b240648450a86b0464a1a5491810a523e343826885470dd4151537f88b211cc2358aac8cef05249bf46758cea17a433b420f818a083c1554113821a044c0164d438f0a350aa46c03d0159522e2578512a913021c4c7548785121a9aa42c493286f1b24a1b5483854a06cc18d54818d1e09aaa3fc111031d51f63a18766a8f71fec0b35479887251de43988aca8eb03ac1774765825614522e1c5c3277e1d92a05c7ab281551ce9e482aaa8e30e741cd8554a86f032415554358e160bfaa0dd2d126e634929c2c06700da4ac49c2802c90e350dc43854118fda21da9f4c14f037520f63c287890ab206b496547fb8ff620f29e9c13f0e8a50440b453498c160ea2949c2572599359e10282a7054a1e5c6b1c1b30631350e0aa941b252534ce12a8d2581924fa2660c0a117871f9442c4a878f9e21420bbca87286a359c0bb84551a4a4f4c15e9349178633046b186bf0f8a1b743348d4308de34caa37c1450216063aa06c1cb281951b60488268a8c30e2ca305469807e015c0165467877e112aa26d24309d244029bdc62f07ad4d5643081410e86067c27f853ea6934d240bb4d698082355630c92b69a230efc1fb4c5b913a22a20bbc17718b634941648a86966702144c7c03d01612636a1883aa82ef3494543944d02ee4d544c7898d16664f4c16a82bd1786))) (q (q (ReplayFast.packedGroup 6 0x1dd42cd557387b655c602d83d2991f32546488563191d55be3ad815506a955b614980b2aad707640eb8244a8030194a0053ab891611428f6c5a90aea1be48f693ab0e5955a63e0873c8e771ef439d556786560c62ab1ca870c9955761f5860b2a971ca4115864eaa6f18247a95517866a09aaa74c0510401539e3148816a95301ec211955ca7bb189c1ea4f6185023d82435c00b0779209633f807904f2102443588250fca204c12880a10572259a7cac49b0aba3e520f3c28103cd4b7e3ba8f8ca5231c8c2964ffb82be4bca7e5c74f0aa53e562a985350846386a471c27911c53e3634382890d513dfe34386a49ef31c643024f6182be4b940f34f4b8d0a105a7a3c7230c913cae2f982189db71a4420c4ed9a8b2259a76ac59b0b4a052c2ad4817860a086a3e6c8170f9939f618282f291132c8c4444d93824214426c7c71d2951340e2f585e9087a0f5400d841699e7016c1ec48218076079a381c25b02a20d3a26bc0e305c60b740f34253806e0cdc06c825310424afc417880905c6176c0f340b5804602d20ffc22112cd07f62a1938e82c70dfc12481fd03fe058a125c0d90209058e309803b09920e2c0d381af071a364c73e8f7f1f2a3b646c78f911022203c3f9885711760eac0b184d719e633d40c7859906be340a0b1cedb1efe3b54264824b02c60d941ae8f8d0e06349c2c98f890a563482125c24b1da93b6e6aa838b071e32bc0fc8baf036a069c768c243027539f62648d5507160e3c73e8edb2abe2c7c7684e7d8c2600ec06c92df1b1d364e309803b1d2239f474d8d931d8203640f386e310122044407882b0fe622ec17188b11e2b0d94380424b899204220ffc37f03fa13241248f151d2239f476086e301b2184c01d81ff04de092a0ffc1ff1aa93c560fe84f705260e2ca71424b8496079a0ffc22103fd3c1601180b09007184437181e505c20b76415880883ff00dc3088f4b03c907f6401837f04923c5473e8f0504923a440fe8e8d01b2184c01d8d5507160e341c78cfb1a1632e416e81f903ca202440981fe83fb03647828d5507160e341c78cfb1a1607f465c4f159e2a3cac27484df20653cae77b84dd1dd93c5678f8f151da23cac7a34f4b8716204440787f31176041c7a587009e8f0e3c79ccd1b19720ac46294f2b9e3e3d8406c8613007609bc9ee4f1f850e3b3278acd55071e0a6465c4ed98c2600ec6aa822503ca204442b83ab07d63e22125c0d925bd07f61258613007607440fc81fd2a2d339607186e90955200e1bf824910063a6c01d86131efe3b6c6c788092abe3d9c12684e91f9509366aa81d107160e341c78cfb1a1632e416e824c90070dfc12481a7035e33947488e7d031600ec3098d9303ce2024409880283ff35540e8838b071e07fa401c0d909ae3b6478a8f1f066e200c7464f1f9aaa07441c5838f195e07f43e480772a95200e6aa81d107160e3c16e835d196207fe0ff81fd10061f2433c807704d93c565968f0589be3aba76cc38b189631341ae8b149b2709bc13b8e891d1933961bf824919c9363eab18d5499cb0e2c6728d931daa342c19b8d8e9b27184c01d838b1a16346c1ad835d03ce20443f9810899cb339476a84df1f1133966728d8f09d2364a6cac35f1899364eaaf8f789b1f557c7684ce59aaa0e2c1c78b1e86ff09247828e8306fe3c346aa838b071e557c7808b1f866e2c7a5a2cd931b2a15945a24b1f853232ba419c2e31066200a1bfc2491e0a3a0c1c5837f1d8e1e860c1829306f10dfe74187a101b22c7c4698f390dc633941bf4b1f8fe63ce41c588b119ca05641bc437f8c1e00e41c587010ebe0dfc0ac8189020e3cac970885507560eb4212841f0d4e3c6c78a86d9010e1a14799841707c22c7a672c2931d052c8e3fa8104963f10f478847a18f423c7c26495371e56062479c84e91d8e03b494847a189963c9226bc38b071a33cc67a835d1645092626b8ed91d060bdc1c5838d071e0bbca3a82f1004617ec1368f01163e0924149837a84933c7c76384d507161e841c7829306f206249578f2b09ea543c78a85351b1e33941248c98963f0e2c2fd838f04da3c0478f8ec709aa3554786829907160e3c65c8caf196213d41af835d1986166458f4ed9aaca07d476c8e97047e53a2773c81504013b661c58ed9051e3d1c1bd4ed9aa823a346aa838f1d360a64754c3911961135e3098ffb2aca3b6476095651ff63b6473e82f71d5200ec77384d69db33b6417b956700763b9c0f288110fe6539c0ac8108aa47006c05854e787160e3481082ee9dcf08846aa4ed987160e3477982f105ee3b9ca738ef709a635541c785fb2a463b4476c84f304420a645d08ccd14d2199c16a8ce69db317eca918ed10bda17d476c803b1aaa088413889671022215c1d583db048619caa73c31d29cd559e26f84d52021135e26b81e4aa931854aa444d789ae036c96f556587160e34a3a424d83fe0934402556384420792a91c38b071e548a7fdc38b071a51d47fd53038e4a1bfa7fdc2f71ff63b9c98184cb1dd94c0e01d838b071a0e3c17782f1004617ec1368ed126060eac42c956190262292981c3eb1dd93fee01d8d55044a0bdc43188110fe6215c7fd84e907560fac98190109ff73b047fd8f7907160e341c7808504da17ec1785021802a008c0574ffb80763554112886305ee40846aa861f0716) (ReplayFast.packedGroup 6 0xea2716cfef206e40542698b769b5b2f0c1d444239dc6108c6d68ee5085a3b9424f879d0f1616dcaa84dad9dde127c21083e11b5a1c8c77d4dad806a127c30583a910a21f3c5b785b10b6e36b4324481f8b6216dc24844238802207c24f8edf2ae63b8c21080350c1616dc2da93cb1d9e2dbc26483ad10a21f3c1148efb0c9e1c8c7774401812a06a40d884011de23b8c0c6842296df16d42db861f0c3a3b3c9e58ede8847108c77d849f0f1616c43cc8eef0e6a1c8c5b78b650aca38ca5b7c5b31c592da65b487250e463ea25b4d0370e523eca3eac5b50b6e187c30e8f4f27963f3a29cd411087114de75f80e30fa9128e29c853726c110063cc878b0e6a128c24f8b6f08021c9439181371f5110065b484009a9b16d42db8f5527963f625b7c49f16de187c30e873e96df127c81b87990f161cd42008729026e3eca5b4c0350c1616c42d985df0c3e187439f8b6909c613bc6e48e5f1cc221542b1959a96d300d4ac484c927ae372239fc5b50b6e3d7c9e58fe2880310a401a860b0b6a16cc39f8fff206e13646e4884f258e2dbc6a6839d268656247cc81d5100a38b42d885b70802393c2b2811116d135362d984ef204a14d472f4b6f8b6a16cc2f086df29525644812473f806a182c3c9878b0b6216cc2718dc910aa22ec39f84ef1cbe39842b185650df639945b786df0dc61b843bb837519323e1a39fc4e30c1616d42d980ed098e1b7c37f44a3893e16d42d990410c12128c26480350e7e40641ce93431f1e40ac37183eb0e464f6239fc73f094700d4820958920321b8424f86091fe601ec77a84d3084216d42d985b71c32386c70583ad094610046a6884e9deb073c0e98f2f1ee61864142945a809301242da85b707e20f4a6a6d2c7080e1f244028049076e353275fc53519c936e63e786489a9b186c9a58fdc993303ac17a4b4587d640aa591c23f2659208630988209583010495b48b18b6616dc99b472b8e56236445a48698bc21022433c0510c420eea3eac8850fa91f7644787dc8fbf08dcab344cf80b64d2a24fc4cf0992127c75f85b10b66411c3ef903d0c1e219c0c284ed0b4207d480e90310ebe3cdc37088b10076565c434885490cf411c30784cf099216d42d98ef510ce0e749a18f93206203649d288b1aae60f7c7ef486789e6133a412c5e92a851f7e2ae84cf2af23fe42d885b3083e1f7c08887e19a7e2cac2b28d3c8fbf411c26485b50b663bd427a803910cd133e2da85b3099e40741ce93432b1213049c48f931dea035400e85f50dbe411c9a58fdf0fbe40f427395791ff22b042db860f083e4e941d88e0a8fbf16c42d984e90b3616743af81590c1e1c049e888b0899f127c75f85b10b66411c37084cf207a166c2ce875f02b2061430784d31dea00e46dc8108899f411cabc8ff9158214d42678b44893f55e47fc807b0f161e6482387df207a1f845919589203a127c26980350c1e2ddc42790310e6a20925bbc4210759127eac4901d1582127c2518b458b6216cc72e878b0f3240c439a85211cbd2c8e3f090472af23fe403d8ac10f161e642d984c909da40748188735084200d430783ad109e20942518e2d0b6216cc2908e28904b16dc2da8ac109f63f7c9e58f5b03a2220437095791ff212ac3e480492696186c09b88051f5e10043938d4c8fc3411c2da85b31dea00c43f084e9104a219e1ce93431f26036459192f6904b13cc40fc0950b6206a40d885b30b3a55d40c547e1aaf210847fc47dfa08e55e47fc807b08461f7c7bb8035104a219c77a8161014a1f84970881e90cf00d441295791ff2108c2ae904700f616cc30784e31b9221643f280a502ca3f2414495a1203a14d42778c98904b09bc82385b50b6620945a2901d01da131c2f6945b10cd2d162ae849b09de55e47fc904709c61e4c7ca4825904a3bd2433c27d1e6d209627381612af23fe421188df25ee3e4c42c95990fea4bc480e47dfaaf23fe4823886704ea55e47fc87df0fde207c77a957d104a00cc79b4867848e157482380950f261e2c2d881a9036216cc7e4835503221ddc0b28761168a2ddc19b85351f26566480e482588465684abe901d1e6e14d43088824903f00c40b084e702111f7e33f842300f616d42d9881f0fbe219c9b294a9203a0e749a18f93066e3f24ad08ef500624c02ad0d5892afa132479b80350c1e567e1d6943110412c8e5918858ab3b16cc2db80910d22106aab9c5b50b6e55caacdc8bb0df556662da85b32b05402e01d94d70759372621483ac9b734f443804dad8d9a125260fc52f181b22544284ac1958216dc2d89599201612442da8c1f00e630341678db8983f16d460f8ac10b6e16c4acc900b092201cc5ff82cf1b59307e56085b70b62566480584910b6a16cc03995791ff20fec60f82cf1b912b062db85b50b662b045668ae107f655e47fc55998b6216d42db959915c62b0422c8accab3316d42db959908ce11cc70655998b6216d42db8e4108ba388aacbc4c90756183c82347d18fbe1f42acac2990401564e26484cb2b123ab2ac8c0ed098d563e30c9346ab1b3acc75f878b0f323b1439a94faab17087cac055898b6a16ccac2558789d23b12ac2c0ed0981560e1ce9342ab031864996557f8eea061c2cf41ef8c3208fc0f74e8b9d424f2c745557d851e55ee30c945aaaf316cc2db95778d0a104aabac5b10b66)) (q (ReplayFast.packedGroup 6 0x4d1e3119346a07b184c81e4b77806a2dda7d4c60b1f511cee1c5873aaa67187caae4ffb80623fea6e4c0351b914a6e062929aa8c702fca31542d828650b20f9c1d703e54c063099532824f049c9805567823e559a9d5c6bd2755534e38a94d286770d9419d544983825122aa8c7bf11e923760e988dc91431ee4450534180824d02a48c28b2921550e07d8ecea55f16cc957553380760ea2a96c27b04e247328e4c27b04e247223f5c45d017a070c47287eb01a554961f683e322ed545e1bd838102920d5aa72cbfb08ce300aa54c543083150ce0239411830e04521e3c6030c021aac01683c70a294fe60738114a7d3030c22647658e3a1d929f0c6230c4a1e8a8f6c52723d94f66042808125994f462e2947708754e269c48dff1566119c6f3534184824d029c4d38908f2118c724538995d6117c567536180c60f4a9a7c1ab0346063223bc477269e118c23d8e4ca69f11dc568846115e14d1e34086150c0911de23c847708be2b4a9a1c62b07a92af602f81ba88af115c55e8ac508c6384255ec47908be2af298ad31508f211dc2358ac6a62b4c54578846d15894c5623d846f1c614c061058318a5e30b3416a8c6aa2e70f841f491728c2f090430b42239aaa08941118faca5cb517c17a52e186ba2cba969c6c10c09411e047854b083140f601d959ea0630214135501d8f761cd27fcc5b327d13f3609e81ad27f13ede16582d514b13df67ff959d1ef93ea61f093e09ed30a2c0584f53a66e3fba3c0c53f0f021f6a609cc130a42305a745c03725ca079272fc23700e9353606c86e325a6544a46ac1cf11aa4d3c46e479388b6303a39fc4e909be40da31ec5b50b6e397a31dc3750eed106e0758114850f18ec2fb85b50b6e18dc39f860908360a1c9e58b6f1a9a0f6c39184dd0c7a03ec7678eff00764f6231ec73f1a9a137420d842300724f6220dc5b50b661b843718fa9268618f2143c7931e26073c7a680590e7e182431d85f90bee17cc7cf86371f6e3d4c2008423045e3a2c01f841b1f9e201433f8f69010a00b406a80eb050e18f27a9c7931e261cfc01b8609045e079440788bb1ea53efe32386fe9f6f2024304822f1e9300ec0f247939e9a18ec2f48237265918ee31d863d1f7e1e4a775c4d516ed18ee31d87939dd61cfa143c2db03aa02143c982871056075440282e30cf2545a3c9c0850f2606c47db835304f6078440488050cf20a2c1354eeb9e921e2c3cc86372a5918ee2678f4d1e6e3bac39f86091e9a1b8c31d882b119e3d4e7a98d4c9dd718dc7754fbf899e3f327acc35706f518f62da85b71f7d18ee17c83051f02036417046398bae177c31c93d9075618eca1946398bae177c31c863d1eb13f7ea7281e49f9b3d3411c8059102d3e7e30f861d1f3e1cfa7e4c1850b393efe7c093cb1e893ea62da85b71ea24f2c7ea4f9f8c3a187c3c587990c6e3ea27a4c5b50b6e3e7c9e58f489f531cd4a7d8d4c9d1716d42db8e8a9f2b0a2c15594909e6f08e49c54eeb826e108a76ec5fb0bda1aa276bc03b2a493b4e0e9827305322372435d2c510d52dbe2da85b72ae1179e117849e8847127c2118efb08023a0424f8ecf1d96183401d85e70bda2dbc7ca83aa96df132426993891dd5179e765803b1df63cdc2d9950f1dc618340e78b6f0b6a3ea41d483ab083e13242698ef11dd655d41ce934309823b7476b80d51f7e179c41987cf066e3b4a7dfc5b30b6e0ffc1fe8d489f5316cca878ee30c1a073c5b7884f10a220143e7867f1da73ea47694faf8c1a08bcaac4fa98c1a2dbc343828b045e54cc3524f9590b2204c11781e4883716cc2db808708353cde2da85b30dc21b8c77595831dad3c56200958c9e1f0bcc1ab4ecf880207d4ac64e4f87d6530c54383a88fab08fc9a3464b8dc21bfa211d57307c23b7a200d5790802108c3ea864a9c5b16c42d9957e8fab127c5e1880f1176204442b87d50066183473285b10b66166c3af8e4f1fd23ffc37084d30e011f5624f84c90066183473287d51b0f2164660c813178700cc306827d26291f561d583eb1c59192e01a8401084616c42d9864b0faa09fc78781870eea16823eac26f2af5192e20084231d9e192c2d885b70faa109c21084951fc91f565e187d52af52f0e24f86091cca3c8c78c84d300f63ddc1d68cc11e391f5624f86090f3a1e4c0dc81b12afa0a1496683551786361c1d687d510b21f947bb80a101a23efa6c3ce6509a6137480a4cc5885a219a3eac49f0c1239941d6885910aa1f9445d80a10faa03443708f7720012f0e03d80791ed51f5605080a51e2a1c041b58d8705823312325c4010d9a3b3c211849f1786108478c8619008e39947f484d30faa18247f792c30e460fac10f864b150e0eaa5e1c401093e3b3c30484231e6e3c64abd82850d3a3dac03c8bc29e6f10043c5849f1d9e18243cc807b17861a747ca8f370e6a324a7cad57b08453b3e2118401093e3b3c7ff8f3d00f63e54305842117861a74abd4bc38b6216cc2cd85a1099205641d68bc301493b3e2118f951d9e3ffa7cac27f1e7a55f47e64ecf884201ec24f860b1eee403c7678cc181a233027c9cdb910a13e1e0ac875f0b3d3dde2d885b709293d6e30689669eab182c7674f378e463ca277ac68704d53b3e1d48ebf87d60fa48014e6589da5622727ce4f093d397e77f93cb1e25393e716842107d6) (q (ReplayFast.packedGroup 6 0x1ee419085210b8e329c455472d8f4e1be4396543592c21812361c6bf0d86029c35241298a26143c09483d492c30e741cc850e92bf07741ce86f30c09256e4af89610c0925664ac895b0c09329e38581190f221e5c447883528691fc63f89214993f1d240a1853e9937326c653851f193d326e29585231935437e86f822121ad46eeae2822f237550d628294350936583616d86f4a37708848dd560b89624d9ab04c4b125d9581e0e685d4ac0b33241598a96988f297415e8c46ac0730fc15e8a509887310c52c4dc38a52370a8b9d17305663342b00c3312ad157fe36a92d4abeb148c42140a7abfe57d415882c9014e1afc53055ffabea029c35f8cb1056629daafac0a7189a57d415e8a48abeb1afc61b55f3a5922f825c8c121172157a606581baabcf0484aba8514abbf126c2ad55bd811209a2adbd1b305324752ad7d27707c24942ad1d42d067b0cf4a315555817e210e08c88428ffb1ff40b3553d8df22ee2a2ac6f91971500e138918490870ec43858842a7731c9493b51fba4120f848fd51b5a772461c11091b4a77308bc1149134a63f1e9c37c95f2a31302641b587eaa2e72a8c6b8c2b114d932ae2c89402994b31b415e8c40988731d415e8c42993b0cfc1334b19a56a1712531c09916311f9e3f380d2948f008c00e80ca855f32746528a4705860abc5314a47949e0adc5234ca5993a28a451582b11461327664e82c5059e0ae461e4c9daa7a0b241598b98992f04ac18d4c778b7211cca724c63a4fa08bc8c44a5782321412525d3b90b89217610282448f5f2174a7440a791e601cc05344778342155a053c6150f121e5c39a87af056a029c23b86c910e31e24ae0484390e210ea23bc5e9056a1b24aba86190c2a1e5cae495a3092e11dc421827b04fa292c1648af12ace071c295955528a9292e23b8dcf1b7a2a943d880bd2bd1231e13d827f20d5210e8b991868f5f01cc0538c770c2a17a43c487971906296c15e8c450d9255d43d78735195614acae08ca48f5f1b243c495c10f2e559c6318a5b19061b2464b8ca5296622ac4479423193911862be836b263d029e05388f287df11843d786410a461b4442183ee814f18543c487971ae20b2cadb8d712b5e01cc05347b7a7ee1a9a053c7b705aa0b2c36485e90d5a1e5caba95bd2bce190436888c711b2577c5258321014e148c9648a56abbf1e5cab34d718c2a1e243cb873500e635c2ad8c27d216d35c66b895c92b7935c6ad786c91ae218543538493280e02ccad882cd2bbe2a6c54c8a1d0c82118404e90baab6302ccaf38c6d149e56c458b8641013242eaad7c2b52b5d541688483e1224935c630a87890f2e35c4a8287352bbd541616682cb15460ad43648a9b08ca01ccae484971f6f190429592769ae3185403995af0d921e2435687972b7a4a74a828fb71ae256daa82d5bd0f121ab43cb8c75149e0714aff95052b6135c632081c72be92a3e54782c91ae14fd63dc93f5114157fe32095f4abfb2394a21947cab370ad4ad78a5b2b3631daafdc52b08be211aafac52b2be957e601d83acabef0d240dd55f58f6a23242e355f38afe1daaaf8c0f3037557be0aa814d098957b645e881529d157ae09583189dcf3b9c404484390862332af3d5e718fa11a452855a18076568264ed2c9193957a60e2852b0b8e4ad695a80d2a9d31884a7455e788f6118452a4a4b98be0b545254827904e202c4b355e5837e0dac47255c381e21312ad0d4d72601565e042948c97230ebc28a4b7fab2e2dfc5c88a5b05723112479c8f32b42570aaf1d3cb267e0a92af0c3d5018a0a92aefc2cb059a2a9a5e5cbe506422f2aaabc233044e44ea15ad55705960b3415a8a62abaf3044aeb8c2aabbb018410d55db826206eaa92d1852a4a464aae4d5c905960b3454b55cd810e02c2ad1caf505923752acbd5cd059a0ad41638a2a91e7568c47982cb2b2d57660aa8356abaf116460255d580ca0862ae9c0b12b730304adc55d195a62bc422c8ac6ab9f1c248f655cdab9a29041578a6eab9b0acc1628ba6ab970b2454255c9956e0b246d25557aaae2a941588a6eab47568c4798a40ab8f1e243cb873cab8b464c1149136ab872e4463b82cf14b52dfe5bf82bb05a6291a40ec81d0401217640c885d0fb12dfe51482c116fd211e0e3945482e3020c0b84301908e20d418055c1892656fe0e692d4ab7b4bc452855bb868609aaadcc085054956de39a95b0ab6b071c2959454ab67292416a8c4ca63f4f0c98f88a0a8ab1ee4a2a88a0ab6331e416a8a5cab5f56bc16082bf149d56be61e82d5148d56b60c480b2ab5703c426355a98f12569e3cb8734aacf0814ab340a78e121cba051c0a70006028aad2c3f300b64f72ad1c2c9058a2f92ad0d5a1149e0b4451455a185a60b545c3559f859a29da464c8ad11921b42acdc2bd1889565e1668a30ab230214058558987c24242abfc43f265d55d602d83d4a583187c1f4864d117a230440a885725820ea2ab9c0f305e55576ab183a894bf2fa41b68b00949b006c1344a17942e29341b28a5ea9eb051407c531983b24c62227d33f089d14de0ea85369c9f182c72744d78dd2135a949d4d525254ab63c892aca617180498543c78e2a0f1a981c609260518e601d86389dd700e47754f6180663d828f6c7a723d9531623194c4a9bf00dca7a547988ce51e2947d4df251d) (ReplayFast.packedGroup 6 0x1ae61aa957306a1171e53e8a7314c22a0453c80bf2be90e163d881c50b521af435d86b90d5a1e5c9548d0519ea3464658813d275e0e143848467024232dc68d85270b8e229c436880728561d241d7962d1a3d37363d885a91a3a3734290943e99771ec42d48cbb19864db46574cb7ac1650d2656d65b057a07143cb92a9195a330c9d795cf2c1632e25c8c1c50f621ab43cb8d19017a32dc5c88b26996f1e44356879703920dc49ba814906a615740ca962527a104f60e287b10b521af43c886ad1a3a33d468c94790a421c1c08c8387017a0fe4b0b8d171156229c1fd888f0fb6347c282813d2bbd329e35e92a9194e32da5c8c57d17224f429b6c5210e0e4db2b1ac797151229cc48095cf14fe582c65bc69b275d329e15e8cbb196e32b42338ca6aa6b33b450d8aa8a8f332f468c8d1d0a4251e2a6dc1ab0366024c95854ab8d1210fc209468b8f3e1e74345826d2c8202240dd5333838a4cca2e1c6f90a4e15d42e153ff8f5a0d7ca1693ff27c5503646293e2a66702642bd9332a5532594549c2bd12f928760ed81d70529286e50d8a1d06ca2a4a6e9d2a911ed22b6361879d0f2e5984b3686bd1ba602ac05481c9115a0cac08f956b024e599406585ef293252aa456c8ad1ba6072436180a92cda598436a8291281a59ccb334dd39ba6047c45681cd2a6922b64568cbd1505374eb3086c30522536cb334971922e269415e8970997b348415e8cbc99df1ecc6e94af399de2bca50dc35f06d6286aa9ad6352a69393622e8e4caceb0b541608475199554d603680ae99cf54d46e282bd19cd36ae6d58a9ca4174824391920aace3481c9dcd3b924f136ae56e82bf14d1336634086a0915b1b0cb36967102ee3364b3686bd2ce233840e281770f6202542e388ad0fd2034c35e80bd017632da670c47308ce338415e8daa99b301cc34d8cd8ace705cc35e879f0f3a019c09895e8a9b700f409c81312ce537364368dcd1a4e34141d794db1b1e1c1c68e5673ac6a02bab38d66d0d7a16e4b3880732c3559c6b3681772ce214ac29080730d7a1aec3cb95e7156159c6b3696610d7a1aec03985b9092229e4aba95aeacdf126493b566d997e338ab35c6812cd31a7c3025667848a0164b1756658f2e049ca0e80cb2be357c40165663848a019c10e566180e658e2b2fc0f709892a3e0bb8a8314ee29e45308a7d15021ec4547565b857a59661908caca56b4ad42e056398da658e2b1eca7702ee0c84539561ba6fe115c55552958f564f426e5cd271a42573c68d4ced95120dac50c4ce98032009c05749a392d20af44d14ce399c6298265fccbf05aa0b046584ce3950a0afc53b4cdf99c60af46d848d585322352667c4892b7d2b96b2c8cde953f2a5c94a8ab694d72b9454f8a6a9547333c5514ae595ca0b0415e8dca999f33b416a965e95cb333c16a8ce895472a8c5784a9f953e0afc5724cd98a56149c66c82bd2c76586c6ce4cd98a4e14acb1e961b19b14e0e9c18ab50a52148c56d961b15c54e0e290852b0a4e2ac4b0d8aae99df33bc15e8dd099db373c15e8ceca52b0afc5324cf1acb64a546ea82bd19e14a5694a9382acb7596c57a565f85823342b2ec45f15ad2a8e53682bf1545596e94a8aa6acb30b541608cc8acaf03b4277564b802e009405754ab8f2e52ac18b964b275d56de8c295b723aa497c88b88d524f15436008950c99bf337c15e8da483c351640f0565587c2554a6e9c7a71ba5594e8fe83e1242957c63cf879d01de57c2b28c31704720c6ab20c08d2c810e5e3d98396ac9f2d346c283651ba5593684c8421245d592e01582f4ac9318ac1ec5647ac8e156a598cb311a45591e2ac84b70b4959160a88092ac8712cc28951d9a3b20a648dc56418d1609b2b1fc62b07a152ae093930aa5c32584a554d0da5c234326e6cd19285632c26dfcdbf1b9a148c28e8d9cac7b14ac2908cdaac7714ac2908d9eac731854b074d0f8b0a15c47144cfd8e0e33f2598cb3106ba343ab17c79f0f221e743c4962ea8ef1a2420b4a8f838e51da361c6c3151d58d63cf879d0107020c04081ba951f2a3c1574c7798ee58d451b5637a18e09d48ee563588b228d2b19c05f07a958ae2bd8bfcab9730b428f8c22aacf02340dd4a8fac5658645478dbd8596572a547d6192b3e5864b1582b50f2e559c6ea8a8f00e62a9415a86c91b7a02f435695c92c66118cafa8dcaac671e5cb1892c89b9b369c28d8dc69b7f37346cf85291b7d58c63159574ac5f4e1c10e562d8972145ab15d6192c561afcb1682c914c158b635f8cb0ac57586415982b114ed47268e4916504e64512b14c1ad06ad4aa695493e2ac4f589c53882c919a9589e15982b1154d58961d78516a6db1d149b685c6a5d715940a092eaa8db1a2ca36562384fa420aa41c1db03b20774a414cf399e60fdab10c797024e1f4c095934312be145ab0fc57927a151de22f83b128ee171ab0ec6230ce151dea3b942aac371aec35e87972c1604844b08515275e007c1ea4ca5994a294ab01d60318d558663619546ac2f071423385c6ac2b029cae24c7385323102365c5f50bf61b2a637cc6f18da0fec6395613962a0d7462556118442438263cc5990981311e6238c78896312c4289547b8d021a8a18ac1d903ba0c5219dc33b06ca04fca3d560f8c4619b2ae2c6810d491fe63fc8166a5a71b149694ca7838e))))) (q (q (q (ReplayFast.packedGroup 6 0x3f847fe839900b6021c01680ed01d6408c7cb86e909595aee43f8ec326930a449a0487f90fe3dee1f3903490ff00d421380470b5e16a4068848110fe21ec12088512692411243fc035084e16bc2d4848110fe1f940f6826f050a54847bd53f1808e109420e903f1ffa0a440c293f0ad731ba4170424f84fe0cdc14c824e83ff184c0ff561b8f864e4a5fdc1d317f54fd60e393f49cbf010402c8e5e9bb3586c9bf8de108ce3762a13c695284d5ade35f95f09db7024476d56a980ca5aa2a65d4cb0b9d5ad60e685cead67197c32a8604ad631c4439b4f05802a3c1294cd29904395a161ea96a90bd25a12b57d0a707c24312b56c09901362c52531c09b14c55aae3ba85d0ad5318cc1ea56a78e321452b52c39d09664f22a40c34529015a4635f92db2d220a9aa67c5f30bd619ca47bd45f05e11fee09f88f70ff6533ab51cd352d3e34aaa76c61129d95a864c889852d3f1be40bb569d826a2f0c20b569b8dde1bac3d156998e2a1e8c3778516a1ab138c27490d4ad2f1d341355695852656b2b49cf4b026a2f0e06092cc85af09f45e1822f101a20a416b5691818209aab47d30110a611fab46cddb1c160ec470c568ba7ba189cb19806525b5209e41382d6ad131afcb43d3d9131d21f6314821a90a721f44295685a5be0a9ab41c23b27655a0630a866cacff1c3c3868604acd31a5cb344d67840a359c1428244a42f48342699216acfb1c4c19794bcacf70cbc97756798b261732b3bc7110e6959ce24686bd0f8a1b72b33c40f08a5599604a818aacc31dd40c64dab8f7a1d343d1874f264d2f960c6809502c52e9e3888514857f0afc5d38a41057a2f92673cce71b552e661e8963f15cb18bc3d14a9fa7c219b2515cae5153d0afe5cc82d5057e28aa5cccb99058228c2b2fd40105561b24b1f565b8f8617420a3c10f02160e3c9e481bb028e50f2b27d4d5005a4f2402c82aa98632f9c52182d51861591e3208bc0a34b088411691a4a5c70764156401f802e007c03a405f80be0f4a2b4c569093a4a1207fc03703ca4b8c07f55b3ab663162b20cd9508954bc6ae48a5125e2320ab1acd1b18a60d6c685559f8a3627b21f7c6af07dd36f66de959f1a4558b62fa96329b2b0f5c02f92ca9897312c6ca8c5cac4b1a3420956218f0a1e3c39a56178cbe1954998560b823e0c6aaffc1cd2beb1f0c96a55f18cce57ae3e086dc8213184c26a80db29dd040e08480050205575631383f30ce1233630a85f30d061ccc33746d187f61abc3d4856d0e861b44466886110ea15040ce8438aaff0e64afa54d3979e2c0c1ae8bd8979b2c045f4836517994d569aa8c1d0ac63052686cd0d2c9d4e0e14f9478a6ab15dc9c151fb89d22632653d1fb194e0f748ff4cef8f6233ba258c715096123d60e688f499571d3c6554dfb8e2a582a6d9c71d2bd535ee31995d49aef1a24abf4d6f824a534a33bc3750ced128e2d584a2906716ac9aa45398b5e14e20eac1d51065338eaf88ce31c0a14646fd4bc9979235dc6b78db29aef0c7c1928d7a9adf0c8c6b748c9919235dc19183251ad932fe6108cbe9aef35dc18f8da68887110c9a146238da6188aafac62b0c0949ae861842124d5338eaf8852719c557c66f78df30a4237aaaefcb0517a20d745ed55d78d12104aae7c429216d572e1f49240a4ab0f7c1f583e724a955ce85b842124bd54a688e84df09964482a8dc6150d49541e31584472ae951e602c911ea87f06ac2ab50ab883e42aa72ec56f0af639728b3d16709a645baa1ac613007654a29c6d067083a41925a6d3d120c11e4e01d95068c5b575c5a684710f25085e316821697f719fc9c688dc97ef2c045ed858117bd23265ec8bf706422f1a3dac7b5119217125c1cb8717260c845c14bc9980e2f6c1908bc8969b300c2328bfa96832d045a64c7180fe546a633d43110412c6e6388b1b06ba319aa15c33709ad4f462109162a707157c585498d9042184c01d898ca6db183c8cd50efa1ee134c87752a981b613549d25231904250c4980511f8c5a086270dc6e126bd373627484d5242102d600a80b49b971b843804d978a4614a44f14bed97da11645f946238c46361630a867099c714746fc4bcb979630c2670cbe3161a0d745ea4cbf97ee2fcc2908bf09843572c291852b184132f65fb8bef0a4e2fca65dc1dd2be132ce01c84e926bd31d6379965e969b2d346c2836118e932b62b28e1a994f0fa48fd4c698f3e1e74260c0f109812e46269911e96fb184cad04b4196fa2d041ad8b1c96fb0d9c1ae8c689687109420e9230951f03dc27945718e8605042b8853e8ffb1ff43b34a7d81da1bd241fd449107e23da539d48b0b4122b60a796468b8f171c1af836b1685171e5be835d1b2d0e1668a82bd19650c5615e8dc6827b04f40e687892bfe32fc09e81cd0f1257fc671413d8b8e32f4361966d027a0cac0bb87970d7a1a6c34086bb283a257c97683150b8e1a7467081c50d7a1ab495493af05d237341c182bd197504f62e3966d115a1b0c0bb8cbd0d3a1b4c539965b1a4e0c74ab5869b0d7a338435e813d070a04845c84a73997a1a6c34e8681038a1aec3cb8a73027a33d46e5897b196d29ce15e8963195a329a2e3c0730d8659b434d86bd0d761a0435681772706171c1959621151d171e0bb86c32cda58f454186bd2c361a7435e86ad11fe29dc2e381c72c69) (ReplayFast.packedGroup 6 0x16bc2d5847b077e3522469c7bf2cf111ee2d785ab039a175496a87870f1214540d984511b762b3c16a8e4a88db220c2d5847b0f8a11b223dc88311a611541ce81fd0b56169c2d692d508da069c559847b0d7a5a6c9658451122611bc71089c715c5244e2d3969b073a16ac2d6891315c22b8e28483c9264a1e8a559c5af0b56379c6d08ab30d7a4b2c76d82bd1a4a3372561c6bd2c2e1e8a23dc5af0b56383c2378ace88db11b45748e0088db11ec576846d158511ee237847b1c55234e22a81a525aa1f142d588d315c62ba66ef847515652b8e2d5846d08f62b0a469c5ab1c0238ac2378aec912b114404588878d0a1062441c5ab0b52357a43fcaeb08de38a243cc5ad0b5239ac2d685a915c611d4711486582aa50a242fc91708de272a296c5af0b5a14b2429c41d1fed1d5e56c84751cb11d4e7128e270df2386231cc7530eae1812304c6bd259514be57184751cd514b671c8e450df2391a242c5ad0b52388c6fc846f15c5120657486f915cd100e0478418808b189438a8604804b385c37c8e14802f0354a77400387d200143048017000600940228427084a100c14880870902121427486090006009414880870902121426e868520524c4472a4485852209bc24287931e591216148868504de53fc3c98f20890318247df802f007600e4796954f1d91100e001802508aa3adc2018eab09a63dec4418895181a3ac2201c6090c6e150c75884dd0a5a37b401c84ed1cfd01160028003004a1a14304887f008a00ec01a840305223ac2201c6090b5e16a474286cf08fe21ec42883a50c72134ca7f8f20808b001430485af0b520112001c6090b5e16a420e8003008b0ea40228850800710742d785ab0b52000c2028865008b1b3c43d847e804b18240128ea3084e00d424288530751009630482911e2e00ec2404017800a18240fe84550806109c212841d004a005c3048045090314b47f64045807600e478b945b1dc1005e30485a707361a14a87932f0d4a1aa435e87bd2b9a005c017804500863efc0b18dab1c761204a7f969b1e5a1814317885e890316b42d490171dd216242c684e91cad00962d38ea31cee3adc34286a50d521ef43af87750eda3a7424080250a5e1e8c35f946d1d1e09ccb0c452f8dbe1bac75584d31ef61c0444388d289031ef473b85a70b5a16a435d87a30c5e1c64240845101161064a5485890b1a3aac2698e56890316bc2d685a908261624720402587364e643028e8f004a075c0ee94a91d0a3a4c755803b04ee50aa201c63703fa00142d785ad0b521154297840310f2120423f86cd0d4a57143428f3501663c9c04b8b5116b6519c5af4f358b5616a4a038cab1c513c9e304887f1d6121e6304887f0b5e16ac43c887b258e21441d4802f000600d42028fed2b9a3ac2201c0050c1221fc0fe85af0b5616a435486a70cf21a14366847f10f24b1c2018fec890b16bc2d486cf01a2121275ec5af0b5616b42d48e67077e392271dc6a50d521af43de874f0f461c547bc4db98be61a92688c7c12ced30362d685a92521221622496328a5f16bc2d68c8d18f6344464444ad846207920fec0050a5e07f479d86070c3212b42128f2d007640a4296c5ad0b521374391852d0755217e01d8fdb29264fc4a48885f2ac23dc231cd301074a138c79644ad8c0e3cec43f8619095a3c9a0fec52f000a3cec30381fd0c72109c43f86191e4d18e60fe80051e76181c31c8c0d09a63efc7bd8039110a21541d2841d0c323b2478b8185183d30360028f3b0a5e07f431c85eb0c0e186479094ff1e2e1074793887f8b5a16a426e8723074a14b6606852c8c73186474241fd8a5e001479d887f0c7209bc256841d0c0e00ec7df85ed0bd61e4c26e84e91d6207f472a4639895a1074303803b1f7e17ac75e86a70d9a18e40598159030a395401d84e9075621643fa8e3a8c73181c01d8fbf0bda17ac7558ea32952150c01184c509920eac31c8eb110a21c8c6dc4ebd895a10743ba860700763efc2f68ebd1d463f9c0598f050b2216642624ebd8c0e00ec7df85ed0bd63af47558e9d0a86225c76d8e7f1d1e09dc27487929d7b53fc99392af016512b636784ac90ff3cec21380d110fd395677094ff1dd138ee27481028a5f001479d852e9bdb16bc2d585ad1bda38ec6888e54912f13b49c741fd899213742719029202607f47f6452f8c0e3cd401d8fbf1d7a185479a902f2602215444b85ad0b5213742974ebd884a3af27dfc4d31f7d3cd630a86191e693af6213841d1d793efe1d593df1ef53af62f586151d7a40ec7fb94ff20353dee2d585ad0dc2129279dc6151df30fa41f3902e9d873efc4314c1f807a53aa253c087005900167bd8c1f000a3be42d585ad0072109c212841d1d8640fc7fe868529fe408c06d84d5094e221442a83ab0c2607d479d54f18102021c96553f18b5e16b4a805035848601d260fd0351ef6001477c85ad0b52137c60f884ca08b03b40164fe18f8a17327cbc71126cd21fe2d785a91f2d00160028f3b0b5e16a443f8ec3084e03447bd8f97a602214c240487f9ef6001479d86130b5e16a443f9301095a214443d8481059a0b4cad0487f807e109420e903f29e23ff2256c5af0b525a3a002c5af0b5616b42d481d7008e21fc76193f11ef65aec822860b0d9e11fc43c887b258a4b1c44088510752000c00288bf080a)) (q (ReplayFast.packedGroup 6 0x8d635b955483db2d7470f857d1c390126024881d093e1b3c3ce878b08aa1b7411a85e71e5e01040dc81ed046e3d5c155828329223dcc14c82b518890a0e3c585e71e5e06e43ce82370556012440e849f0d9e115436e82351d72034415a8a5a846b179c797881d2a863b3c24f804908aa1e743c581a903621b743678291051e3ae40c68fc501a2057c5114049903a127c5a290071062179c797881d1d9e00e424f860b07560a0c4278855117601247ab90410eae4c0c7d58235107a179c7978421272e3ae2024c79d037216cc2db81f7009201dc20a8ff3084201fc75c8f951ee50a0e803881d093e182c2f38f2f1d9e00e41d488551176213cabc8ff310f23ae4141885f1ee50a0e2f38f2f093e0a0c0f7882e90f3207424f860b0bce3cbc76780390752213cabc8ff3008201ec42f8f7300923d5c11b8753850a07b2024c5e71e5e207476780390ea607443e4804900a23f7242fc81d093e3e7c30581d30cfe20143ab9040905f41047d58757260520762f386171e5d179e309803b10be20742d985b7105e127c2f38f9f12ce204440588570f9e2d141d4864d0d9a3ddc99b9007083a3fca417c5b10b6e20bc1fa8490905f16dc42f85b3105e4cdc7f9482f905e401c309803b103a107463383a890bf3ae4019881d10be179c43c83f5200e109c309883107b60eac42c87e501a20284a90807b1ee656747f94879903e16c42db9007105e376242fceb90066207430989671022215c4188b77107b55e47f94831a0821374815482f8b6e401c75f83dd093e56947ee481d903a09c47b9481d903a09f475c481d810a2074137882f1f1e0cfc77a482f907a41043a9875704de13a401b86111dea0cd41718831105e20ac42b880f119e0eac0f287010dfe0f6c761821f0ebe1c8441293bb093d20f640e826f1de209f441e48538c223f7c6e5483d9d72021497f481d84f63f123a9c0db01b21d4a3abc6e30dc21d4e7c7959920311cb692e84d324ad169e03c85a70bb2175c2d4c81d04a1169e4b3852f1012177495f82508a5f3b9c4b3452d9af60324b5444a78296072c2c5818e890b4ebc36e44818c4e0f4223dc03f0229053e0a9814e88db00f42534447829607240c6440d847a19d21e5c5ed2a710f0e47388d90e5907f60aa875b06a5066651f8475185500960e6944a800b12e4289400383321154adf845508da06641e1878703fa000c3e285af000a38f47058475159500162d7800503321f0c3df8003004a1f1420684750795103672986f91ca10f2e56b86f915a907f62c3948b0346173a001c1fd03321f143df8f4308aa00140fe800308da0f0c3c481990f861f141e594cb0896161c1df83c90cda3be44298dda8797217c22583bf079219b424243c3833216b41e183cb0f861f147388e2508ea2b9a1e5c4552b7e06621e1c19908da00142d785ad08aa0f2c20686f90786173496a8589034a391c42f92ca8787001420686f9033216b43e287bf0786389a206c455033211b42d785ad081a38e42c385cd0f8a390c56684751c1910360cc846d03fa1154206858711a6173441e87c51e8510360cc84550b5a3864adf87c50ead0f2e390819908da00142d684550f1217342c485870ea614b435e875707871c8437c848108ea39ca0ccc3cb03320f0c002800307e612121e1c455088e0014236819910be0f2c225844d0f2e1af40d9935910f1066622383cb08da07f42d685a908aa10342978399077e0f0c1e089f31cae18e427784f308f615742c6858f01f639bc5b98199081e16a42d689f3022506662d685a913e6066443292cb1b221e5c969960d067514be206844708da16b42d484551106395c297840f27d114be22a83cb088e16a42d6888309e6388c2d393ab0a5d169e2d685a913e627d40638112881b111c23681fd0b4e16b42d48455073a103448989f31cae12dc25a92d308961144207854f0a8606940db946909ed10361ce8447079611b400181fd0b5a16a41df83c113e6395c25a8605081a388c1f98852922712e425789e712e1053e0a7802c90bf137426984e32026150c814474d9bf61812242c4dd205d111e2d485af1a950f2e2d785a9079637a448985a90b5e0f2c6f4885f2aea0f2e23681fd000a169c2d48455088e0e7424284af09720f2c4da8def25a625c428483c90c72181420692cb036e1e8c55a874d1c0611d46f0474d8b4e16a43a687c11c0e1be47024971a5a6112c228840d03665a9c30243cb8796244e1f383dd1fad0f2e223846d090a12e4257839d03fa16a41e483cb081a18144e5839f13cd0f2e1f38ef908aa4b4424283cb0792111c284846d09760e740fe85a70b5239ec48992cb0186271c559867312e201b40164ab38f82199c3d1801f0c71271e2d48aa292271e2435e961d2c1e090c39c487f8c4e53da223c4470909217e3138ef8888f11b422a888310be1e5c3c88447298e144a42fc12108aa220c1e4839908da07f42d485130f1e1c5423d92cb081a18144da8ef908aa220c0fe851308da10341cc85a910be011223dc1ad0892156a236c5af0b5616b42d4845508da11ec7338e4911063af443f8dfe9107144428781b30f2e114223dc47b138e16ac2d6891315c237dc2378e2088f711b49b384550f0e56fa236c47b110611b448989c78b5a16ac3e28e691c4211d457049138b5a16ac2d78ccf1c7d11ee22a888308da) (q (ReplayFast.packedGroup 6 0x214443d8e49057646740ed8e0304de0b1c162827d04f6121c83a91ab0b7600f404291bd005a062405a4e0387b62632468c6871c050aee980885110f6216440987e5109e4afc110822f007609c472990752a6236c446e936505760ae419a84870b7646f446891ab0526538a468c8d1237d392655283db07e64c0442c87e5109e4b1c110822f00760fc48da8e49259e39448ce82711319394e06895209ca30fcc1ed949120ea09f44c64e498856032422480c31c91392e144948e9c9336c4638919d2922523c83a8e4784de034403d80a0954b0fcc1f891b507b6016c1cc8427084a10747238db10b6e11243428aa50c2600ec11782211c2e0eac8de8d5520ea213ca7f803d010e4c9c44091b70a66152c672919f03ba00b4077813903752a961f983f1236a10746d886851c8e11242128427154a0dfc04393271c9644ec89c82330a9638e401e8e49015d392e1f983f1236a10746d88685154a4c9c7238449084e0dfc2128227045238e48cb854b183e39262db817f2bb5391e8da8427083a36c4a988aa5045e088483a4db19b6208bc11091b09b63460c11491329a9317ec6a44aa5a36a109c82c8a6f845241ba477c8ef154a29ba3a6c399078a1d32481c9a705a6240a669c2d31b61299e16782b714cd2a9615c82b7154929be53782cf19a5391622e8c0e9c874c5c8d14e3b87320f140928e3a816f08dc05b4e418dc60b8a71fc60b258138f635f839925b60a9c0d9933f0d0e38ee28984bd0c0938e670b912d0452457a715c6c30d52389e3de86dc9c4b2e2c63682cf14a5385e11791a49c1f385c7074e23884a573a710c6bf0279387e5188321145d386693b882f2365385e20e8e15884242da707d25f084e42ba706c27f10bd382e3c387970db9380e77a826701120aaa208c4112595319ea1a9301058e319a700c22d1bff184c76b4dbb9af64aac69287d32795318e6dd89b518c64ee436794350c2600ec212841d03ca4a1c93688110d0a53fc42b9281075637e6269928a98c726d46dd8c63277137de90386cf242936ee8c286cf2325318e36790c5084e50d24dac233045a464a281c5031a4601cc37bcdbb1761140e0398df707e20fcc5d88a770a060f043198d1908ce46d2281ca77038a1ec42dc8721176237dc1f883f307b6016c1d7897d12f60ae41628cb1189a1a7435f94271a4e345ca688579236a318c2e292ab0dee5a7c4558d1b111e582468e83d9267e1c1c2908d25282e140c6e6849b136937de03995809bdb1af4b244de9805a0724a1e94a49bcf1c4428946d188b61b426efd219045e45726e6c687051640c26e4c32319e92b0e3dd8ac29b770b4c53b4dab823e57726c8d3a30205325e38e8c969abf1e143b98f589a9709743ac83569a93096497448d391a64f2a531ca6314a133760dd8139062d330620c8c0d1e55316e34685490831311621e96a8986f197cb3f4c0d9db6349420a4b738a9258925afc21b26f2017496640e581ca2002573ccc11185238e274924691bf1c4cb3d4169827e0d940b4489f80e628b243cd2770486481a3d0c2d514fd0bde17b84d7948a0b545f442f785a20b4c55442f186d60d9468241e789ae3bb4178809503ce069c0d788791f82062c3d0815f1f120bdc81984f3223a2cb23d0c1e705e2025426b88791f8255047b783370f4121e61c581a7035e0a3c1bc966106f51e8626b8eed05e202541c581a7035e3f040c5887889af079caa08f6f1aaa0e2c1c7957d2aca3f0458f8f8885e3079c0fa8eae83cf079c819424f8c2a1b64350424d89c637220f3cf2505e23e246aa838b071e227c0f38eaf29223dbc1268b1f1f8109361c587a083cf0e2c12684e3204e079c46f8fc083cf0934269901101da13241788f8900760e2c1c7828103ce202440892bf0fc6093c7b7951d0d0e09b47f5801300ee108408a81590149093e1278d54849b0bc47c4803b0c26238c7e0828103ce40f4404842108523fac813951f1ede0cdc12684d709da4042471c38b0eae3dbc13c903d0852409c46fc18729f1227e79282f11f12184c6aa838b1dda058c27480d911be3d848138fc10eea0df40ac82211d150bc617b9011206609241c5838d071e51d417882ef1dda17ec011826d11c63dba3a4c5f50bda19ca0cbc5b528c9050e1fd8749028650b4573889f032e21cc21c4b5b89ee52a427941e78c22079a575c4cd15d52d1611e963905552bae3098dc895d300fc82244e78046006c17a82ef267617d497683d707b20fc496844db95d2139c26d919495d34664270919095cf171462d854095c711cc9994ae181925a6cae1426584ca0224ab34ad78a8a12fa56acdcd21dd2b3ea9e8bc4959b038cb5c4acb884e10848be4a5b8bfe17c435445178f1e145a511c60b26d927ce02d94150a1606ea4f3c52902ed272e26584dd218126d64e5842724e649e44da91849397431c83589b5217d25c630a89710d41271e305860f251526d6269879292e317cc2f5866e922717fc2f886a091cf17f42f786a091b3076c97148d3a5da4aaa39ec38f0f8a1afc3d1432d8cce1f04196873c919f1c4c18b48838e264bba3e6d415031508063e682008dcb1b9445b487982be2c9242fc03102be029241ecc6118da0c846494831acca0922417c61f0c99105e21e8416903b0e3c61b475785123a222f3c03f27f205bc97c4283834a06b40c68293031d) (ReplayFast.packedGroup 6 0x140e5e28bb5175e2ef45db93ff1761113e1f882eb0272016c319934b0732139c0ec806f005a40b446980f11af64f2cb5284bb05e212f42d196b525560cbca1386e70a06113c54282d11459140e2818d20889f0b5453442f1a5560bac1978139026e4cf41cc805b09ce0764037802d0c6636ac9a58d7b205a0fc41f988f30d861b7417893eb035a357c22780b10f99113e17592ab065e05dc1f884e7291a35ec816805b0c664d2c6d5839903b201bc01682eb02720bc469288d3279612ec955832f0d860fcc47986dd0f7a581c9f596a50b3e1e1499e838106a2105409b831d1caa58d4a7e89f31a1a286c293850308c22f12178c29d26ee3bd2175c6331b5601bc273805b26964aac6bd902d03b20fc41f983db07321bfc1758dbb0fa60c5c467829d27064f2c22787870dba333c47986872b0209541448c0d0dce053c97c8b5b05ee327463142eb8732016c0ec8633269635ec6d586ff09ce01bc01692ab205a0fc41f9830f01d60bac07b82e7273604ec46981a50d923494a0d8e6f0512509c34f840b09e61f1c3d1874105e20bde59885bf0b790bc617b8e49144e0bc4a7e4a278b7e29fc16a82d317ee4d4a50dcb41058a0b3c6478c6518de474a50bcb8b05922f6a4f9ca1b142e2aa41b38a268da30b4c168864315362a843688a98913f0b3c54a8ad315da2bdc9ff8ac689cf18cc02d8dab1af60304011934b255640b41f8889f259a097c048808d09ce0bd422781bb02721f4a44fc39900b607646bd92ab2b0218cc6d580c1269640b41f883f30f2e1e243c886bf053e1b2470c88d32796227c9b5966b0e6a27cc0a886e703760d5409c81cd0526024c6fb8af103c626d431693b8953b2ee416982d11539392669082d505a228fa4f9c01307324ceca0e813913e6020c6e7c37d0529227e6bd86c92796234c1cc83f303b218cc3cb8e19053e1afc3c4805b2556004cac08dab01824d2c81683f10de612c4ad4941d026e04e437392d513e606ec0418151052a0df43ba889f15e332742de8bc10a4e2bc41678dce993b327416982d114ed32765df85271771227e7388e49193a227a724c2d305a2392454e4e718b7a39245e044e78e2e030412f8091011a139c66e4e6fa6d6181434392cc9cd71a145ad4e69858a0b245f34e67a132034491a430d861a57da72ccb0d181e46246174df7a91655da631cc631bed395672985bf1a71394e5a1923708524252728c76d09ed39269d8822f1c83136c8694c8fa942323a70cc7890e6a1b0a6e9c7ab0afa374a701d16904fa42626f3cff901e2330496888d2984750dca3b8c2299cb37546f3927719ca44626f3c03b14da259c40587cf1c32193426f861f21b937568c290d1226a461c26f80390c3e558c1d54dc585a20b3c5634cd39532334c5ed4ce589be29b266fc0f725d9327616a8bb0984704d41534c198f86501257ad18b09aa434a092c4b3024a379a56ecd7b00060afa552c7112c851046061841094db00eca6b83aa94d30b3c5e046e78dce30c237fc1c9028e04ea373c6e705a60b4455346e795ea0b3c6ea46e5834a04ea2decadd0b7a30622dfd44d09be137488345bd859e37122ddc4b309e5121e2938519184510c666f8ac6885f272c85f84d3218d0b96317871107b10b7e21380350751000e1f980032b1646ec26e82df045208848cd42dfa27a08bc8df4003843e560400141fb87320a9c69282a51a921e5cb248e3b279106263e0848482cb059415c82b71539059666682cf14d102d62d285a10147150c279409fa9461692026c8ad0b41000e10f83f107e646ec8da8aa5016a1bfc11480031c06452414c809f0526013416280a3007a4c4c8cb96b50b7629b2051c2a70d7e23ca04fc6ff016a08a41f991bb044e38e40018e0322920a6455283db22da027c69281372a62435c6d8884d261a3b4a04fca6719950136b0c82a71881000e37f8229016a2a941f983f1236a46ec1ed906f006a03441d3884f10b2214444087e510f6028c8b6800f22920a2400191970b76121c16882c7149d000e37f822907e602d41f891b5154a41bc1ed8035074e213c44088590fca028c8b6800f22920a240ed882b0006004c01f8ef521ae0cd419f915301b239048cd400f84ea0622001c6ff04520fcc05a83f1236a2a9483783db006a0e9c427888110b21f94051916d0eea214443d80d1044e38e400191bb00b60e64007802d00ee028404f826f058e09d42418487229216f42df8687012202246d88431085e029c026813721ad013664e915310563cc40e8815b01b21f2402681fb033e0592053c2ab25b6029ca3d41659e6232741339153066a0b9437386e4801f1bfc11483f3016a0fc48da8aa520de0f6c01a83a7109e220442c87e5014645b4428887b105603441138e3901aa008c09b800f0142062403d91491b621a1c14494a909e6322a007d1b501a208a40e8826f058e09d4241914908563bd419a833f22a60b7c0fd800f00f63922051c0d1006a016c1cc827f01420624051807700f645240b2815f1b62076c343919721ae52a401f8edb231a00b429980eb19ca454a37fc0b5154a0fcc1f891b523760f6c89d860b0d9e0e9442a885111761f3c89e87230c92177c37f4e49826a36c2701c1db00b60e6401e808505163c1401642bb8046032a0c4c0351ca502d655283f307e246d48dd83db00b60e6411782212602)))) (q (q (ReplayFast.packedGroup 6 0x2cc613f8ad29643000c57b93bb000a4d44837909d04f62b4a57bc03d27cd2b7619f834319b92b4e0028a49059e3132554c36b29f91f1e3e3918d046645623e3c22f045a483a0c9cf3f29f900161788003003e1f1c29693eb0c6602e4a6a8399284e2bc412c92ab12a22bb409594172d520e3c02d819325960014660419380b601d401f80150516123436d819294d3160c5b1419392a22dbc34d869d051229a465b859b15ba064c0ab4a17997a285c6168529182d285e295852518351f1e178800316de007c05c8af115a650dcad2805b07aa2aa40d281b3268a095450b8075008200fc01e862f018206b43e34a3d8a5614946e348a99b8637423e3c7bd0f8a1e149a28255048e50dc36d82891846062ca128a73147a22a43e38af71642394ca698ce10a5655ca590cbd118122c1460195df1ba52bde9bf94e4947b0b9451e91ba942f18bc1c78a170f461a74248935b0ba215142894af1a80250dcab84ad381721e943e08ad30192569439a4ad3a5b6505c56992aa95db004c9f34add8256337499d85128b3f167c6024ad39f2e4cec9e24ac3975e0d7c5e24ab380824f9a554d43726860aaa552c7710eda1e8a539ca730b492a862a68156950b45b4114912e803f23ec00f88ee94cf14ac6a84417887a3d2a00fc003003e105c3d287c10e69105e0018d7b00b601d401e804111f6007c8dd82af05ca00540098417147b2a148da4417878a04e48dd86950db628f420b8db10842299c54c4a3d85720b3c66a8ccb199214ac04c8cd1164228f42e84a9594ce332c15c8a98950b0f9c06884271555007e54a80032b4a189c05c801f16de0e649dd86d90c2a1b5c3d28ac325ea2acc07b92ad15092a5647d805b000601d4020803f003e0e646aa82af11de08a41108f331d8e189c0f394f709be05946fd9426950b4d6c3ae94f70dde3e5a537d69b098929b65ec82bd1735251e4a38a3494d31a6c05c839929ee509c31c8196942f285c36e4a5b8f8a4fba51ec1c9017216542c587c5144e17d431384c50dba1234ab8862f26cd289ea25957494370dc49ed49f393e6062a50bc627277527ce0a4954c92a318bc38e94f692974be40c6494383821594525493fa6ce53da3d8c5610af615cc5b547a58c5e1c44a7b46d187d6079a1e2ce172aae38e21dfc5450eb90bde6d8842105cb0b941108a6e85cb41d41179058850710a42108ff083f715e42b98c1c81731af4b18400380060fc405c83f3022f1f04ad386dc80070a0c00182bf022e0fcc05c805b050650dc172901c822f0a0c00180b915ba0bdc47983f300b60e64037811705120a2c12b8de903f5045ea1b82e5022e0a9a17bc6d1129d07ee14180b915ba01bc02d943711e60fcc1cc81db04ae4ac401681fb05d704dc20541fb91e60954144868703f60f6455282eb05ed07ee2f486a0822f1e2439a40f78d021a0c3d140b980de0a0c00182eb178207ec141800307e20fccb0388a9017228b434d869d0506000c1f883f301ee071408b94370d7e53549a2969318ee3e3412a83c5077e30245ff8bdb17a214841af8e66877f55cc2908be1184a2f4c2bc874506be502a08bc6950d3a0a0c00183f107e6016c1d783bf1bda1b743c5878d127e251c23985790f4a250c5cb87b1038a11cc2e288ab111e0ebc15e80bb17c22c643838521013255cc2838b011352112408b92fa928f2f6c15e8b9c92872e7c15e8bdc8f4b071405e87a4927f2eac15e8be88f4b1ec42bc85c5252a229c35b886d174610dc2908e14877f1ec40e2869d075e0efc63b83c5128e250c49f8951017a1adcb0f43c5877e0f1434a869b0d3a581c1cc874d284e1c549b384b92aee166c3d28bfd181652dc60a47a58a4e55cc93a8575181103deb0380f705af2e9415e8be281ef300c4a5869d185e1a5434d826f07b60e64a1b86bf28e64d14b498c0f17c61b743a98f8d04aa11743c38bd52ae638ec1af93b522ca48e43058a6c8173581c0fd82eb0506000c1f883f307b60e649a886c30dba1e943c387850f161ef4157882514b60a5ca1b92db28e64d1499f8e3d2d2602e40d681a50366030477a93670976181c99196a501ee04ec2cd8353063a06341ac87c7142e0b5c72c8be285af071463b93551baa2c649fa82d724f51f1e51f8a370f8e28d2454cc2d180e290c0e2847313e6139c9a28be71cd230d43dc8b930af209542e28bd711520d7ca0649f3948625065d482bd17cd234e04195e883f707ec14188d305164d1400188fb976228b415e8b9691a700f414195d3055d07ee01e82eb0506000c1cc894f03f61b0c5bf8f0528e507ee141800305d60fc402d803d11a630ac520939707e60a2c15f826f129e0f6c1cc94372b720a9415381fb182200b40d281b90f2e18ac303846726463392469c1cd057e23cc96a828b0f120a9a44fc5e92a751f1ea5b8a3c8def184c53646d192820b5447d459f8d9a334c16a8a348a0750dc6d9964907b20aac3178d6289cf1afc713444f989a29241678b8085e30bac6918a6915090bae37b82d105aa28b2141c4e700b618cc9a58d7b205a07641f8839900de36ac01682eb02720a0c14e8de685070e640ec863305e2016c273806f005a35ec69288d3279612f4b3492ab05d60cbca1386e7097603d409c934b205a03c4b528137267a0fc422782830aba166c96a878506ae140c2cf8d270da2348a2cfc2d1113d) (ReplayFast.packedGroup 6 0x6843c285d1126522ce12883db0732464492c83e1250e00ec309839924b2008401385fd003201d410f8243047a259c90991b910120144310852f102a0a5c8ec820304da0bec8f8833f173e48fa128c251130223f44a988b292f3044427848b3861a2624459856d0ac226449fb898a916722cc4c6495392a6025447e89810aba0614480882312f2262c2ca8bc092f311cc0e292b4904702f44118965930625b44b2495391fa26042f785fd07362e8c5e9855d08aa254c5548775030e060435486a1143625f44cb848f131626444bc81c72959265e2ae89bf132e1eb49f188e9115e4f0c4db8595172d254e2f785fd06b2254c354829512fa26441af890112f2095415e896492a7254c34e897f17a301cc17848fd93020e745e884ef19d22f4c5eb8aa917b6164c4a9869d092a25b447e4bdb8bde17f41cd839d0d4225f40c9897f10ca581c2d04bd7873a13cc09984ef0bde17f41cd87750d420df443285a10baa25fa5e9c39b1c1d2f460158019022a2f065c1898495530e6cb2641939552064a5d2d60711cd255e4ab85a097472e8c93549a3826e2e0a4abc86506f9217e3d592ea904702ec48042519782255c5e08823174a45a4128906b17a2217c4d14bd18fca21645e883a890bf0e6c8c0807b10be04dc869425184a20a2c8a34ba5a2d200e4869813713472e7c8ad482384a2451c1448ba484a32f041cd918100fe19fc5e98823134609425eac02b003250424d1c297053244dc9e380731346241a5e9c39b230219fc03f839d231600ac42b92b9081214d48c88bd107520e9401a84c915ea540c8354bd18c1e46525e0c39d23160e6c8c080270032107c210919120d6263c14580af176e451c0ac90d315ea00e406d8bc126ca208c3f9810697830e6c8c0842120d6009c4c7828b228e0a4c8b4860100560cd419b82f522a12ede01380192a9d2e961cd9181004e255c4c78ba4975f108486245a78066169a5d4c9ad09220fec50b89b2974b10848354ba3883e10a48574b9f872225f25cdc6d90d492e5e5c189ae865b1c4c1964b938bde00649614b8d8c26259a5c5c7050e0e25844e24b8987360e742699264970b1e3c3c2873897070e7488e8b7fa24e13549414b6b830e13ca5a0c4fd0a7d2cc61cc839b0a052be608893a095db0e641cd86bd091a112a56ec58915a50c2e185821a95a70e6c1ce8fca9587507ca2449339266160c2be89e8926724bc2ba893282d302640b44a5f84aa0a520a1c561028528a604c8b18942f162c186496d8d9225b24f5c3b12846147ca62496d87320e6c064845291670e7441dd27f09a64a22406c399073a364a296c39d0a4a14a428d8a0b1f2e27d2281c6bd08950c360a5947085b325b416089ea805f032494b401f8842270a002c32f27e5000e02d800316de007c1c782f1017200145988503005e1f043d1868f15ba50dcb4883d50e760c32017c02f0006007c2818ad305e202e4598800515e20e3c5b7805b00ea004c01e803f00820b640d28139039a072496d96a925562b743e987a30f7a14b477a8261067e1b6c9658b5b142e1d1646391688a5b091c5c48b9314522e1c5c78af9172a14ac23c836b107e45a419f8b848a0718bc4a8957508c34aaca1b42d980b6000c03a801315a6007c17880b9166200141c78b6f08c20b6439d969685b328a45b780b91662016c03a803f007a2bc45ca82d9171e1cf4513868f061b17a435442d9970e2e4c5c48b310a5652cc18681ad0a5a03245c682d9063a140c5c1430d9166212c453883b02420e3c96d92bd25561d145c2830d29320c5c57c831d2bc91d161af874488c3000c5b7801f071e0bc405c80051662016c03a8013005e2b4c230880d286e032456e944b0f461ef45618bd917c614ac52f8ef48e8b1d147e64a5f871e2bc495e805b00ea010409080b916622dbca4c834314be45a2561cad310530b24516480d80062dbc00f82f10172001402d83d52d5217a42f9880c805f000c00f82f1017200145b7805b005e50dc1ea85e90be618bc406d6910e761aa2230ce6914850b6629595fb08c20d640c58af8805f000c406861305b200bc9f3480d800a2b4c5c08003003e2bc495582f1017200145988aed15ee18cc13d827d1dea0c743e9833f2776427ca95909c85b30bc400180b9003e0e3c5b792ab12a2001456e87a30f7a1cf4578852d16622bb409596a915ee2b4c3668297168204dc16c827d04f61b6c9658ef502562c841c090991cd6285a16ccb89171e2e1c5ca8b9312ce14ac406846110522be416c84792b6a2c845614b4185e2000c05c801f071e2dbc9558951000a2b743d196a915ee2b4c5988af10db61f4ca0d833f170209ecb114b218392526256ed2ab12a202e4598868f16412b4e001801f05e202e45988005071e2dbc02d8ad30d0e1e943e087a3164250dc4688add07a92c8605c8b3115e20e3c5b78b2096634d1429692cc964314b4955812b15da09ac1a5834d19b92b4e0028003003e0bc405c8b6f15a617cc31786332d222b7639d882495a70014001801f15e20e3c5b79575286e032469292ab0d0e25440958aed04d62b74001801f2aea2bdc002943725560be49a88ad3045e08cc5908b3120be04dc99e904920ba41ac6a69070964355d4a1b92ab05f2455409b933d219e452c8b48d4d22dd2b4e001800527764d445908ad3166245b2569c27d15a5)) (q (ReplayFast.packedGroup 6 0x13ec84b43b581f64e821c4c36b1321067e2d5819f100222dc44e8b40817f14cc0ac880d012e15742d0838913ea27344be83fb0766050430085ef0bfa17dc0df836706ba25644ce869d1412116c05f8a5f12e50ece1cc839b073a487c27d922c871326044be845907f607040a087b90b8a229c44d82f510da150429e877f09f610d205fc3fb0712518c35b80bf10de14e444e84ff0a790eb61fd88da864f17544734097875a15741938187012e0bd64068986812f0d64300802b07360e741d9892505e60bd44328989012e148c28f81772cfa262a04bc3ff028216b407d8901037a208c0b387f7076a1f6c27f809687ff0e0c4be409787320e74852809722e90ed644d85ad09f614043c043b3826e0ecc1cc83b509f645348ef91eb00761c9c70d43b5873a453c70091e0812f025c4c643b387320e6c1ce852307be47948a691e720fe47ac30986e127ae2dda193c327075b13240158019073a5044a94439584e209f483e439383621e8a193d3a113090b8e1168227226d03f63098f488143102c0bb4021804217bc00c92c301fa0e6c050922f004218042f785fd0bee090411f926d24020a3c937840b0e4a256a050c0fd073649bc1cc839b01fa49340508035012a00842f785f71712183c17183ad0756383c1ed83e124da090495d42e381fa2e241ce839b24ca1b8405080210bde216442a87f511763fec88887d524024c0c30b926c81fb0b8c01080a10bde00641cc92c3256e185c10f823f046e0a3c142832701fa213c42892bf0f9e0e4c46e8b9f1c850e4e8e791db238655148ee40fd884200d45bb80fd07510c9e1cc839d248648ec91292412352472c370861d05322fea171c021064e09044e340e381c60cdc171882d26c90c9e5c9802084a305241a740a1804217bc00c92c3014201cc4bf40a1804208fc12083992d5e594c5cf80a1014b48941f09240814300842f7936280430e741288535014a0084193821f01420f841c9920d22b642245db810907290e4e10f8399073a090c09b81cf2502042489240a187320e7492b917723fa04dc0849108804302941cd839d004246048ad8421026e2bd49d089c2804309441c983e1014a0f6c01080190736028493690352401028612883db00420064982807b0842184c1c98035171a202440888150fc6215c0508b771346006412883db004201d405283992ca608f48d18a9329d10e56878824322490e4e052825107b61804015802100320e641ce925722ee47f403a8137043e0cac121910905e6496c26a94df23d10ca6ad783dd07d2496a193c3db0042006403a41cfa2ee0f848c940fd87320e7439683e11bf24a0206ec03b039d02961ce8b9f06520374052918b0dc24652052c5db065214d41ce803b045a259c40488110fc6215c052877524761b8492140a584a217f41cc80a5244a0f741f09235049e4902052c5db0a6a094405283ad16ee0eca052d2c70bca178429a855d04a2009c00c8399073a0e7c19392572a4e42fc03d84070812029405083b502821d1c29f81bd0f92228c07e93b6864f1b84193432984a20e641cd839d24ca49348c083dd07c208b492f926d065217f4127432980761d7c93781cf89a6214a06ecb9f0a6a03741948395039e1dd48b441cf806a073c309822d12ce202440892c7100a1f8c42b8392872b14d41ff861300760e521ffc027003245a4a93906a872b14d43ba825100420e648b492252132073c11683dd07c2259c91a924110121f5c402823d0c4246a2194c0dd173e14d4128802107320ca40e78613007608b44b3880910224b1c40287e310ae0e4c1ca922521320f741f08621246a49048d4823d0fad0e561ca83b3804e17f400c83990766549c12796ae8767009c00c839b2a4e383a1cac02700320eb4a93839d085d0e4e29a855d04a20e641ce842100f602940508409080e06f423180cd02820ecc35a843b24ae21bc77587f8865309442fe839922ee0f741f09185049e464a14dc2d512f903765cf85350bde19fc06e916925be451a06ec535173e19fc06e829a864f13245c18bd524850a6e2f7839d24764b7c8eb40dd845a00ec2ec8967101e20e419388bb1012220433d867d0bba0e545cf85350aba09442a9800b01c6038406e84a1073e0ffc25285ad12fa0e4c29b88b511721e0c4478835118a1fb4283876707c2372c395832906060a6c29745378e161c1c19444a1801a08b401d85d912ce203c41c832710124b1c1ca8b9f0a6a40f425084050b5e25f438285368aa7094401d85d9045a259c40488810aa62602382c70512c227145c5870b065114de33d867d0aba22e445b88c5115e1d9c9e18537139a2b74406891c8aa70e7c1ff84aa8a6f248415e897712da27841fe89d4872b0e544be4327870e0e0c193453591660e7429a84cd09c64a0a29ac01904a20f6c0108075043e22cc1cd839d0a6a49948c5841f0a6d14d600c825107b6008403a821f1166009c1cc839b0a6a49348c083e10c2600ec9368967047a20448d7885700a218842978aeb053242bc8e8828b131d14d600c825107b6008403a821f1166107c29a85378c26402a29ac3db0042006429a8553073a13c409b80750c0200ac2fb839922ee0f741f09185232608f489b805111fa41ac01a807b0a6e454417988832a9123f629a8553073a13c40888ce88aa70e6c1ce89e515a651c4186855313de) (q (ReplayFast.packedGroup 6 0x12ac4be836b13c102ee05d80e5130904fe14786a881cb039400f813f02ba05640afc02b003202fe1ce80be827f00ac1ce94332a51039640689e301ca26c41cf89c481cb203420440bb817620344fa40bb93d21474505852d136e0e74a9482eb12fa19943358a0905a2253200fc0bb003e262a05dc2f50a3e25fc17a8519003e17bc2fe80bb0d42039414d892481cb04fc17a85ef0bfa02ec350877508c6147c28c89010132039205dc13f0aba057c05d839907ee1154480897d013207043dc8823163102ee480819f00e602ec491429b8b320e220cfc2f50a3225f40398af9064d057e17a85210a3204fc00f855d0c0217bc2fe85f70cca1b644f68b31123e526c4ef815f0132026c49c895b0b32163c08881c91426281450d897d27fe26820afc399073a42d427d90a2827f007c17a89cd0a3e26ac0398909128a02ee167897c803f007cb0388e705ea007cb0387bf15ba164c66780bb027e067c4878915121a0fec22e413f827e057c4eb419f8b264fdc1ce809902ba10cc497413f85ea13f41fd815f13c902ee4e8829b1211007e17a801f027e26ac28d80bb0b26270a05dc2db1356148c2ae84a10b2a161c49589d3139227549e295ff132611544848119070e1d0c0a081bd09fe27044b68aed12d6274435880bb0f52067a27fc1bd02320e1c3a181410b5a02f41d888330fda23a443b843b0ef625f41b58766894326ac16cc51b138504fe16c82f5027e243c28d890688bb0e6c1ce849d09ba49a216cc2f5027e05a42c988e682d307342fe839907362bb43e292d5120e243428d83b1121e164c2c3891507f60fac127924e827f0bd409f816905b2146c1ff8aed11ce4fdc2c9845c87ff275c2ca892c85b324a44d693f715da239a0b4c13f05ea17f41cc809902d2164c16c846f07fe13ec85183eb049e42a21ffc399073a0f7c85242d9935a25b45768969058226ea0b4c2f5013204fc0b4851b13ae25b457682d8827f0bd42ae839b073a0ffc432858715ba285c22e8099027e05a60af89ae827f02640de80bd0b5a0e641ce851b076226644f790a51d3e04fc0b484ff28251176494851b125d0ffe22e82f5039a0e74255815d07660fec2508501135e0ffc49445018a362612250c42b07320e6c26484590a460ec4250924b296a0fac36c924e876724c42ca83b2895711741cc809909fa0fec4d983b10956428c1f586d9215113f61cc839b073a428427d90ac89570a6c50144a588ca1abc3da44a193da165449c4459935e16544944435a7ee239a219cbd52a511026b0389f9053624421ffc1872a51025e2109232803f20344c38097003e05741ff840915f224aa204c9cd0a32270a1ffc097003e05741cd839d08c60ffc21984c90a32166c506886508122672219c985003e2be4492440986be25f21ffc097003e05744928599076f0e242968519136e25f41dac07312320b3c4a6438993d2147c4d7897d067701cc4878327859e25220aec15d064e4fdc497851b039a24a42ea88f9053624da193c15d067624ec4f781cb0a360c9c4df433b82ba0cec28e8523125e0e244d7433b82ba0cec0e689c30a360c9c4d5433b82ba0ed44f6815f09965a7c19d43b588c605742ae839b073a0ed42d1886512fa0d7c49343b5942e30641c483b30e86239c57689850a3612745d4853b113613744be88e10f5a1d8a1d9c9e50a3626ca1c4c1cb064d05762ca8924803f007c17a851d012e0e2423189c305ea025c23180e102b90e2600f82f50a4614740728981013224020aec01f05ea148c290851d012e057423180e5013224620aec5211399007e406898702b200ac00c839d003e057219dc39b073a059e210926882bf0e744e5415d930a02fe08a9528803f007c05f8593071225f200fc0bf012e0ecc1ff8421003e03862c38593073a13cc07d897d139205044ea87430aba06fc3d687fc803f0564070801f076503860158019073a13240af40bf82b2203404b802b00320e7405f80e102ba0ecc1ff84211386057e26f84cb022a43fa0aec15907360e740af897d06ba05744cc415f82b20e6c1ce851912fa0d740ae899c81c305642ae839b073a278c4fd89f50a5a26c44be80e106ba266c0aec8650b3903864be87b9073210d44ec84df01c227c40a0894308aa11941fb866513f103860e0839b073a21944cd813f149611644e240bf901a15741cd839d017e03844fa89f1038221942c6899b13fa0ed419d40e1817e132404b84a10a3e03841ff80e5873a057427d80e520d105761cc906301cb26341b3897c81c3147c26480e101ca05741cc839b073a45c427d917e81cb147c07284fb099201ec1cc803508420e9c42792c7081217642f0935f22f60a043c940e58a3e13241cc839d01ca45d40aec2811319039603d815f02ba147c0e0839d0a0203941b68035084226341d3918f109e4d7c963886881cb01ec2d6839d006a10841d3884f10aa4b1c45d8409080a17642f085e3076e10cc37d87c9203e0392070c51f038213242ae8399073a0ecc03d803508420e9c4278855258e220445d8409080a17642f0867b0cfa0384911842d28161bec91e40e1838216b4264855d09f613f42558fb501b603840b387f7100e48a43d586fa89430e6c1ce89ff10ca16344ce89cd141a0d94231c3b308420ffa21ac91112da0af44b740bf817e25f44b282bd12010ffe1cc839d2122) (ReplayFast.packedGroup 6 0x1c3435745ab898a1d2c3bb4485871616c43df875103110eb636485b7071e2b82115c69b090a19643574223844608aa0a0c1410b5602f496e83ac8fcf1c2c52b47db80d201bc09c813126ee00b23ebc08d0272576a3eac57927e91f366bd87648f93030c06381128953036c26a84a88f6b1c4439c47ad83924ff408880ba8f530f7c854433d867a0eb23c9c1af034e2f923c1c06315791e06330865b0aa51dfe25a84ee8ef71b040c6469181221a441344779818e00b22e1c1c50b851dae1648a32875f163c1d747698f5a0da4afe4763815602a42aa4747a97e407433d87328e8702147b441058002002c0824347868e0df211accb11a2a346467a82351a3913b627693808ca7161c2e881a329151946314823d07ea19c22ebc6530bae19420c4c62b15c9006600c81888dff006437f473d803251ca396c019186d1cae00c8d4888db00642364705803259a231cc0190c71011600c8044829f00640a746fb80321f32242c01909091ba600c964e8d830064a0a46b7803259fa0a3c019028d1ac600c96b28d5f0064a1346ad803232ea355c01929b519f600c92d28cf700649a3460580324a4a301c0192879044e00c81128c0300649b545fd80324ab22fbc01928d117be00c93848bcb006494645e380324f322edc019275d176600c92e88bab006498c45c5803223b22dec0192699167e00c93308b2f0064959456980324ac22aac0190d5500b600c802c8aa70064302454186d65794a2184348a7f14fc138907a8a7f451413a90668a7b04d460695d7178514ee3778545098d14e696c837c84573554799822b1e1114de38895688a6b1e4436e4393835e0e4a015c7ad00550eb62b683ac86e70dcca29400f884e003a256c60d095907fe01d81fe8a5b115c6ec44ff8c0613fa173c14d05cd14663778ad6849b183c12645078c26288a282c5b10e791406386901c88231b04208427780320a5c0a193c884a709dc12944ff8e2e4c2a27ec5811cb912ae333960089473494af144a189ba53b2232c7c52b7d10ee4bd8143057a23fa21cc7c526110fe60a5858f27f90ebe0a581c928fd0cd60908ba68287258c250814308ca141423385011235050e47f897b094213fc4b1850705aa0cd43dc84ab0a0a14044a783af06b20d7c1ae84fd142224d450e94d52a62273c3568cab028628021d7c0bd038a12ac0ec81db29aa0a943cb86ad0f2206b40d99483132a0ebc18e83212ad6283c03995a5174e26e44f589f6875f1ee41c188a127ea21242ae8875087610e41d783f90a2a15644fb8a010e160464251450792c60b540ee81d903b653549a282a50f2258a44cf4505895607640ed934513b9128625089630a02281c48b82d5134914060ec81db268913fe4b181d903b64d1427f891b059e269a27fc2d1120511962508963095613fc232891689ff12844b184ab08fa11a44ed446588ca242a27ec95d134e0d6c4cf44ab81921b2446c44a183b607644b182a529aa06943c493450ba212842c989128943258c0ec81db268a53543c482a5034a17442508589122512864b181d903b64d14a6a8789054a069425085d12c96168c0eb85f10bfe076c3528775052912863c493ef0b2e244a24ed06104ea4502231c27104fa41da22ec47127e911663e18734886b1dac3bc876885cf0b9c1ab4433948628ec2908a3e881318a411e938a87ff4ed460943c38072036c98d83aa876f4474a948b7e876b06940d6818d031e02ac1bd43b39b3211e454c439d80321d543ac96b287370d946934399838215ec2398a28857f23bc15f43898ab615543a785a4867700640d980c3018e2ba409d43279aae0dac596430d953a16f217accd31b8a167a175c6150d410b663e0951083371f04333873682d31e443bb415f8a0a066c9e7415da406422a070c78f0eed02fe1e1931e805751ac9df93c2804f1eac1b493c3277e51f2010c60b1f5218743ff401992020064164897c803f1efc47a40198042203400f839d09de0b6400f80192c3605744f440198032007c1ce84ef02be147416c801f004e0e6a00cc0e1005600640b480bf13d90b660af8519003e0e74277898482bf007c1ce815f09de278a0b4c39d003e13ba0afc4c902bb057c070c0e1130e007ca5c8169076d03860b480e102d205741cd801f061a0e74013851d141628149ca8a132d4215a2013c02713d105a600f839d12f103864fd801f01c2365c4fa89b1004f4e545d2401f85b2009c00f8169136e14b44f482eb05e905a64068169004f009c00f8019015e0bac4be833b12fa0b6440689870a320ed216cc3892c0e007c1c48aed101a261c0138019176e02bc0ac8a1707660b644d58459064e26b216cc01f07320ffc16c4399804e00641cc42d9901a0b644c343ff901a261c28d83890f8a2bb400f8095004e006405781590b2a285ca0283b307fe243c22a897d07f602f41d881c30fce10da1cdc39b137a14744d7439b8a46567a1ccc595015d0e2600f8027003210d4057432787360e7424e83fb09be443a17acce9003d0bae0c293a085371374265921081c71ba4071419f8392062c05dc1ab0275007e00f85ef00324b0c40680bb00e605a64bf851f130d057628c852113d903864f1852713f502ee05d898b01c20bd2072c6670815038600f85ef00323d742c3859302ba039423180e081cb26040ae85ef0bfa1a84576960702d2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x154c36f8cb30e424ea430b86cd1e0e120c162882084774b142db800f2b4a0f643c5824b0b6a16cc16d95831faa55dc4008cc51ea2016411d8fa5045a185c7914225849611542da85b3100231c42af842d104500262038009077504163c58838809f183c3c592a8809720d47b6400faaf2092c22a8039093e0fec7aa88590fca0f6410f800f00964e5c9a88e472b19012e082849f07b208a473c824b08aa00e424f83fb1eaa214443d88551176213c96392c50c163e7c1ec878b050e1cfc2168f3d07761b84004800b009e012ca9b8cb30e021014403864310be11fa082c24b08aa00e424f83fb1eaa21643fa884f258a3e7c1ec878b044a0a1c39f842d020a0eea007c24b08aa00e424f83fb1eaa21643f283d9043e003c2678f18801f092c02093970ea656340078f6a899f127c125845500720fec7aa88510f9e3e7c3c58fae87f7127c3058f9f07b2087c3c580390496109c20e83fb075621443e795791d4a4e5c7d7880c886716cc2db95771ffd0fee26f84ce87b31e2c01c824b08aa0f641fd849f0c163d5416f83ab083a561c27488b11ffd0fee1ec83fb0f1610cc42692f7206d10ce12585b10b6e2034120862d0f321994219480d849610742d985b72aee3c62219c4cf049616c42da85b7086631dc7224799849616c42db8bec899f092c213886c87b30f643cc8617099d1e6642887cf0f16092c24f8f9f0c165562267c3fb1e790f661ec86170f160fec3078855117621643fa881f1e46566443b43d98f1621443e783d90f32183c125955b093d0f66307824b099e016c1ec861b2ab2127a3ccc60f10aa22ec42c87f50f16207c7ea959910723e023c5c24b0b6a16dc3c543fb849616d42db83fb0f170f6c1ee83e72ae23f621fdc5b70b6655dc1258dff286a13a420e8ffe8497092c3c583db07f51e2e125878b20060fd424f860b101a4054954802100923bbc2008ecf1d663ca40c28798901b092c01080491cca2034777481f89d200e407d8021009216c42d9849b25e6372c2798f86901b566481b88391f151e2e12583fb903e400a125c24b10d620341fd84fb200220341ef802100923994acc900f1f0a20e4772424b901a0f7c0108049093e1e2c1258e65084621d445288830d3a3dda43ac0210092092c7328423093e182c40683df10e9220e01080490b6a16cc45280b31e0a31e2125c78b0496127c305880d07f613ec1ef802100923c8c01d879902b2061421184df1b211e6601080490b6216cc2ce80b3099209bc4c6478b901a0fec27d802100921e2c21184011cca3ab23c5c80d07be0fec27d824b1092127c7d48855117622cc3c58f3d0e46220a3c5c80d1b0e3ea2125c49f101a0fec27d8ecf09be3ea442c87f51d9e137c01c849f0f161e6439a94fb204a56641258f9891673ab4acc8ec52a263a52452c4df0072182c01080490b6216cc2d081591b212036452849f07d6182c14388b51fa621244598f131eee3b3c3668039075621443e7880d1fc522d6452849f050e182c1f58b6f07e221244598f1d10ea3b3a459c2251bfd22962db95a51fa621ae2db83f50b6212421fdc8b3114a0fec43588b507ea55e47f248b587be16d4696486b893e21ac2118401026e22d43948176916b3e844588e9890d7182c7cf83df09be3ea49d2886b109d22ce1ef85b50f3234b40398a8117760b4c16c8d5c915f016411e9408914b16d42db8d4691470dac9fa43fb87f616d469d43fb8b6a16cc1fd8d58914334bc2908d2c913b147c72d48838dc232ca43bc8391e0d21d695490012b32403c41c8f8490df319c162848290db3acc2d985b7083a3d4a434c5270a3a356a432cd510a42353a337c5ed0cdd214e01080491e46399476548498042012426f84dd1df6132c73290249073183ca974835ab323d8a11dc23b29cd20ce30b8ece890f121c616463d9e4613ec31e482d85f62b321ecc5b50b6e189c1ec4823ab063f52407d3d9005920367cf8f46900f00e4083935d074d1f6627d87d88fff14ac2908dfc8dc31b8437187ff1e4520062da85b31f06560c7f440fdabf250c407e47ffab323c1a3fec023098d191639094c28c8319043228b108fc303f430994312bf1157e7c18f85085a3e02165c5231cad008601085b11a7e16cc010855f0fc20b2a3fcc03d2a4601d23f0c55d022213da3b0cc090ac630022ffc01b00e9157e69e855f1a7107be0f7813a8acb13445b3856316c113462b2857d1c5d0b2e01085b10b661f82159cd4118a20b2c68b41b1836215dc65641b196c2157c5ae41a98bf617b43524021aaf2107c01084251eee3f92010c1a90f3a1e2c36e841f0b6e16cc0108413035216c42148ea50922127c30585b70b66104c7cf86cd07b607d478c822f0076193446088c310ae204c1d588a509c63df20d4c41f0b6e16cc0108413084a1b647f24021883e1a1401084251fc9008634386850be617ec2ff86af0bc606e42d886d927d6107c7b581a9036213447e782b30042550c0c18f191f763ffc138876119510ace2d985790ac233ac65182b315dd13462da85b707b2074e008952280431b6421185f30bfe17ec2f186af0d0a107c3438f6b0352127c33c85b50b663c142638fe909a2074c01086e11ffd06c62f985ff0bf6178c35786850db2107c3438f6b016606a62ae85b1035206c42d98ea5080209d407d8161031a528458e47f78e1e) (ReplayFast.packedGroup 6 0x1b6433491452c0a0f748a18855807a5694a7880b090a7207c1c88efd04e609ec42491490e52451a426c0830161212641a82b501ca20d415a826f0d0e099ca47808d292209fc40f839104f61b0c77e884320de1c9483848438876196430a86d710730a042a9483584de0aba40fc81f04f609cc13f913f2922417a419c8c71c0520ae36080fc904703ac016481fa2aa09c413e91c12922420a40dc1ad036603e2056c43b015a204e2b4931c901f2a3455c8321152d20366248c4d064205da403d2c90dc5200615c82cf19611f963ca85588fbb2ac415e8d9e8fb7368c1908d748df31be40bb47d9811e022c1dd47d7a2b608848d147a394ca2a5c15b8a328f3b0b8417940e38df249cc8f791d5246a038c92f479988f259723c5c6390ab11cfeb0d86748e5f0e2c1ce81048df3228429585231ab51b8e64d8c8518fe148464046b582a2053401646b38e721c34179450d8a1a4dea31fc043025a04cc041873f015e05ac02b43398c2a3d0a091c12301f10bfe390969f0a4e15d494441d58e0e1ecc42186f928420c8408c86b50d66224c44688371096235c17f8397294e1cbc37180df067218fc0ea4783871a047c07e475384be0544a2092cc8e8f1b6430a95d48e7f10ec04180430c0602ba39dc58729161e1c2e847338f7e50ba380c5090a8a151c082800908851be62d783870a4604643ee9420886b1be42c184348dff0734370c1210275192613b82ac80c3018402e80fc858f182c30e94f3058e1922325c03d04de564231ec61327a918b654394ae8c1f183c26684e32241183e5c891288bfb19ac9ee45f78c52102436b85fd0aa61c5c08245e7811a03f22f0cbad02ee0c845d8400980121e0a2efc0090fb5062600481888bab00243eb45bd80121d1a2dbc00911ed16d600488d28b6700244a540f7801203da2d8c00914dd15960048b208abf002455244cf80121bfa132c00904c9130600485e689530024260449f80125a62243c00925c911fe0048a9e828f00240a340838012020a219c0092d35108e0048b98880b002494c440180124fb21fdc00911990f6600493f88777002497c43b980124f821d3c0090e750b86004945e85b70024a4c40f1801203c2143c0090bed0a06004946080af002402b424b80124e1a11dc009251d08c600485d4844b002439941bb801216f20dcc00925e9056e004930e825f002409740e78012039a082c0090f4503f600481ba81b3121c60d40d783924d3c09d404f80125a6cad5404b8d6e1ce2024d4a10ac9008606b815b020d003e2fa86eb06365944a0740098f1600842db8009001e1004ad2824b084e00d42d995770092012c7898f2910a63c641d384fb00f610b442792c5258e0ee42ee84068093002441940218b6e002400784012b4a092c21380350c26008476f83dd07522164409827d10410086125800f084e008413e903c8043184c125800f084e00d43c583a910b2204c41082810992008402488491c5a3f0a007c009001e013c74095931d65013e004824b0b6e22c402795a501b23b8c76f841d07ba10b407e943526022164428881310f621bc41040fd801203f206cc021009216cc2d884c91f91013e2648009004201242d885b31f92108a025c00910a6132c794400f849611540108049009622c402786130076003c73280d9093e3afc6ff94af0462215445d81371f4a3ecc5b4864a81b3092c2db95a501b20f741f38fd881b316dcad28021009222c4027800f1cca00ec01e879d1bfe52bc427882b01b23f541108f4d03b2016420488af05f22b340828f8081b3013c01d94af109e20ac9628021009222c40078e6501b23fa40dc8f4f0fb23fba0dcc021009239944588fe9007a1e740ec8059081222bc17c8acd1f060416075880e81b3013c01d94af109e4b1c962898d04de008402488b1001e061401e824b083a10b46628c7101b24b5c7a040d9809e263413788b1001e1e740dc88af259a008402481852b2d003e3098009049616dc2118ee32b4a10740078ede809f013c305860f01b2127a07ed3491d9503669a48f3c809f22c4004824b08aa0084024804f093e108c7678f9f1d7e39944068f19074a213c96280d9050e10b41dc863d1e5103661258455009e127c75f80091d9e20341d288510f9e3e7c2118f292a9604dc785404f849616dcad2804f07ba03f2027c5b72b4a22c401e800904961e740278409115e0be406c880d1e263c647658853074a10b4427882b258e2b346388f071e0603ac04286e881b322bc11e879d03724ce4966404f8b6e569406c804f01fb4d2478940d9a6923bfa027c8b10c2e092c4068f19074a206c662404b80123a040258e870c2e550a025c009049616cc2db86132aee3c5475295a5083a3a84007c0fd207a57e41ee842d10a221ec4374009aaf2012c2db800f2b4a092c7ff8fe3083a40dc02784d500721e2c1d3884f11024b1c962824b09f610b400484a8809f012c219804b009e1e2c81295991f320364427884d206d036606c824b009616dc00795a51fc610b43c592c510564b1c66280091ebe041417040098bc2177c004410585f21022027c24b083a10ca025c24b009e012c20e9579020a2002025c60f0f1600e427483ab10a221ec42c8813109e4b1c96285b7001e56941ec821f049611542d9823b020a3e04abb8615100208942af8cc500963d140ed86870c52)) (q (ReplayFast.packedGroup 6 0x39413f906f059a0fc4831906b0002182c215907109ba1c8c16388bd11824b1442b88bf0755000602180e504fe41bc16683f120c61874305906b04e604d4832907109ba1c8c16388bd11824b1442b83a507563ea420f8007000222fc824906d077a0ff427c84fb100a41a436f84ec859b010c072827f20de419c1f6804301ca09fc833806b04de0b34a49840707ee0b36035843b04de230c16694372aea006497842cd80d6010c13980e504fe230c0019067053e08e482f83912b921b743e28a971b4611cc1d940e5808609cc343826f059a18545cd849d00860b3403580e5286e4594ad2886e893b0b3403580e5008609cc343826f093a4bc496d9691035a0ad42e2449d80860b3430a82730d0e09bc03580e50d4a120e30a843b0d7e4b6c36b96910cae06b441c42cd859a010c40f916c859b010c072912f22da187c542806b286e4184139826f059a1272203d2f10d7e1b743e2852c859b45b414b82cd07e24584a7487af1032205442b88bd22d2182c01a94f30a3a0eaa166d16d0c3e4594367887681cb010c139806b071e10ec137829f059a0f6c07284ad05bf185434386a281cb010c8b680e5059b0b3430a82df0db2194216fc2cd047a000c021906122ca0344035949304e604d442a8a3705862a6a166c04322da09cc035829f053a4184343826f006a0b7c8b284830bbe101c8b0861d093a114c0488edb059a2aac04e8429143e45ac2c794a922ce2aba24ec03525e21b3424e813527a1101e01a860b2a125aa48b193d1085601ec1d4884f258e101c2ee849d0d9a4bc22efc04322da120c139906105be459401a83f122c218742ef82cd859a026c24e45dfa2da0fc48b0861d22d200d413785df013a4f4421481351db645ac24586a722de16442c684dd1441177e7278a350e5208e48aa448385860b1454b826f008609cc035829d071e08cc8aa85d51dea10ec2ef42df8c161b3c068842705be21443e7887b090610ac325955322c2000c03996a88c9710ac10f8003026a21522e2c76b04f70b0c1628a968087010c325827a88c7072495e442d9686231a13dc06b08c61afc021868704fa09ec21d826f085a5a4496d943720e6097c0d682210b8a185436b86d910860a042a986250c4e4c1c20a8875146e0b245ee45c584f609f42169073044201ac23192db035a50dc021868704de5a4435f8297213a18342e286db050221b41ed84910876220c2f184852b11220e354885b2b1121b630f86cd0c9a22f440a94e921220fc4aba862f1149171613d827d213a10b4839822108c601ac021868704de5a4412f86cd052e42546118883212510b6035846300861a1c1c7843b04de10b430a86290aa61aa42e281b90e2e1022256c6d70c2a1a1c314855305c2102411e93c50ce510b613d827d213a10b4231827b04fa21b411c908301ca00ec11786cd213e1c9425694590bad21b6117827d04f6000c84883e10ed71dac5ec442d84f609f484e822f00860f6c2169095213e21b4a1a8dff212610942698edb2136150c84b442d84fa09ec21646a38d460e3c14f8629117523361768552918f48dc20f922a885b10b484f4463808609bc5998462917719b4419c6b7037518b62b4856488c7010c343826f2a3609ec13e909d117609bc07292f0885b00ec1ed827d04f60fc441990910e46137431682c6808709c413d806b04de34942319531238e231c46686bf268a4f64b5491c5008654b436c91c907ba10b455682c91b35010e366803b0c2608bc1f095531182215c05894af008616fa466c27b04e2231c0358d2504de124c8e488cd2a5a4bc41ee95a5238923361f492f0918f09ec231806b04de5a2445d48c380e6000a45dc26f00e623ca45cc61504de3dfc13948a1855e19a4acd40198bd217cc2fa80191c5521568b1842d22c11276305955c84e71274139827f20b501ae42a806b04de228404a837f116f263c45ac1390262020a450c85500d609bc45a827304fe416c74188a0916b2154035826f1e1a418413a88a1228122ce09c813101f90fb61f68744916301cc1574883883a38fa43bc60b2ac60b7a42ac87710aa01aa43bc8b1110609c413d949110ee4732458c27b04fa220c84e80e5056122961d388249143523c446c0890ba9220e039883490ab09bc12182ae90931b2c33d481f87d61d1215ac6d3108503961f5883280d709bc0358b3304de566c42482b5106a01ac40f948f0d0e023413380e50d86589c421885522d90ad6137806b16660ad2440c4791a410ad6137884900d609f4acd8835103e523c343808d04ce0394361962710860ad484e4875a1264244216909490ab1ca43a242b58e5220ca035c06b10ea21248a0827520c20ad4137959b05621b4c36c916510aa21be1ee9160856b21d4424883522da091402c886e80d720d415a8875109220d48b6824500d621be137959b109221d47868835103e217c437916890eb220443a884904e2118c137959b05621b4c36c91c910aa0f748e2488190ea20d415ac669056921de13882b107d6472a158d60505920ac4532487584de20d4acd82711092091402c91cd1ece207c42f8271239621be394962690db1074a1a486b8f82571c36e48539b7219b2424c27304f621247808835056a214c333824500b2217e33387c126d20cb4125821c90a720d415a827f04e609ec424905b103e0e4413786c310a6) (ReplayFast.packedGroup 6 0x1b6400096951fc20f8ca4886d304de02b49a094f10a5a120a402c65f0f82195439881bb0e5e0dea161c2c310511e6601e80748f030234add40ad807a02b23acced100da15a218dc68d06350b26b1e82c91b7d0f1e1e38e3b1add1d563ac87550f010c1e38d815b060e0d5a38bc71b06ad1b0e26f91288bab10cc2794483a80647521f6c61510a50d0e3cb87890e710b1666f87d284cf189cb53415b871604140ad834284cb1e6c0da851482fb1c6c0cb4171900a0f7429f4027804e0b1441a40b189060992013c26f0002099c01e817110da0b14b4a80270f7a1dbc6b4956d016205f40c180810f261e0c07e840502620912013c26f04ce000416280272d2a00f40b8956d016220940be818301021e0c3c988b72cc5009e1378001058a1e64436826707da1b0c01e95cd2d2a05c411f957d0c320ac4b138fa7015a02042ea85351fc253c42ac88550a56009cb3845d5ad2a00f40b886db2ada20949f7846329ee22921f6c87b0e2d099e43682670f7a10ec3cc82c5000209bc34c876f0d260fb444188b10d86217c2ea82b091631adc39a485f80b6158e3de856302090f8e15896270a562152133c26f10be0f8c133886d0f320b1415896270a5621540e6944b104a55d42ea485f87c621b416287178662091402c885e87c709bc000804104ce21ec30c957d047e10ec3cc82c50562589c2958855039a04ec7c686a90d0a1aaa133c1e70f320b14000826f0e2e0e543488267291e121404482b10e4a1b0c45883e3259655c4b5492bd02720912458c2c50f3221b415886db020a17544a8818900c6598c09c80fc8e4b0cc42054717800221ec30c823f058a589c7c696370e4a1c5a452c6a909221a14229488384de220a44cd5b12309220e744827490bf0914ab4879b10bd21ee11f840a84fb1074858427584fa09c413a837e84fb3c0413e8e8c84cf1a3c133487581de1e72437c75b2bb121b613782c52b351c9639291db04ea4312402c80504e209f483c42d98d6e0b6242dcd1b059229fa3ccc26f058a22c22b1c18907ae1c542f14267868a099a22fc43326f9009e3cc84792712117c2b18027153521568b982c91ae114d63c2853487ff00241eb40d987fe0362428c061042910161258404909f1a340824819871e0a9c966805d1031210e02e821a820f006c083433f809a00b2162c33f05870b0c1628a76867f0cfc414c8291761050e35f829702860e3c3e086b7020920e600183f69033092c10d4805a0c609d48a1433f9b7a0cfc9f581a51a4a0004039881909ce1ef43ba88048c1f1394307481f8c1e13a49d348199b7a0cfc9a2820504124fac02e81b3052e050c000826f1e6e133c1c0471b8d060d0e3aa8552867f0a5c0a18dbd06861ef434c86870d7e0e3c000876f020a1a343ba826f090a0cfcb4892a11b9a082479b83bb01ae0de219fc001068636f43de87750d3209bc24284e70d7e0a5c0a1838f067e097c0398ac100da15a43748819048a082414e85e307761c6a40cc239027250dc402c5d10921041e00881068bbb0edc69c4399832e1c642a9419d833a0e621a1c26f1ad201cc14b8dbd0d7e01b4033826f00020dec12f81430702180c2ee9437100a07241a1818d2d0a17543b5480584de01b4ac845d58baa1df413e87a987d61ea23bec3eb07be45e22e1c1c50b861df48f647af868a0dea3b5ca79059234523a2cd1b1aae35443ea8d38891f1f1424786dc8e6f4224391908c8e3710cc07c4717a38609d484446a383120f52346c71b0e2e154a135c29702860e3c12f834304d519360a785588c5b4cd4316464b8d1a0412316c4732ba117de843827d22ad177e0ca8d928b6707242d945dd852e050c14e825f0c590f8ea92827d218a429c1f190b68bab5abc13e81ce8a6300f43a1450d91a20a9a27cc6870aa50e561ca906b04ea451a256c77507011276082835705c21c7a242c343011a3bd2241c34301f9101e3b7877302090ff6a1b8490800300041f6c26f1ad1018e031850c877b0224065430b86160ef4924872724810ef6392872924850ece1ef83eb244d0e96354874b0aa50e2635b87368137027404d8a1e861747e48fb872323e90b7e07b855f0d510b3638f855e858f072437d427f8c620c2a13dc1f71aaa0b8418780f70aa509ce1c4859c84d715a407e4107803a1ba2035c1ad034a063a000c00100d609bcb44800100d609bcb0a968681cb2f9c2908be0808705fc0b980fc800f002c0834001808609cc343826f000218545cd80070086039413f9067000209cc343806b071e10ec137826b0d7e12b415588d1286e06b4ad2884320c60f742e2426b88760b7ca1b92f12b4a0f7483140078086000430a82730d0e01ac1c7843b04de001c35f86d70cd2195c24185f70aa64e2c14e826b05c21c5c2ea941c800f010c45c80018086039413f906f103e0b3402180e504fe41bc139868700d60a5c13780010c16001ca1b905905ca4bc430f86cd2d22193445e881529d2418c42d95750922121435440078086039413f906f0002182c137800720c64bc4366827b2aa622f446092c510ae41c4163842b117e0eac26e8744858f010c072827f04de0b34000800725e241c4366906f0c16418c13d95531182226424885b90e8a13743918530800f0004166804301ca09fc837806b00062bc411c905f0722572436d90712d621c946d340018086))) (q (q (ReplayFast.packedGroup 6 0x3da24fd3fb093d25deb2983eb07be47fa1c4c69f071125ce2bd8b5892df25a4175496d84ca0e62427c38d109d15663dd804a867f108485d414f829e1564049833e92931a7c460446188c2524a2a7d37d076d13d62a784f484b309644a4496b9a4a4dcc01749698be617ac3384965a24a13a49454469958a38442348e3092c7102495583f692c33b6c0fe951c8cdf17d433744cd899a4a0a26dd23121aa136c86c495d834e062a1fdc3fb2a35256e94383e124b1256691891908c8319045bd8647161d1fc64da87f088fb301451a847d1805254e3c787910c69253e1078604929b4d6c125494b8bd236e24a4c2110aa5251e27b84f30b0e131a4a2d2311c81250e6bd86330945130e26484c291ab2ebc93648cf89be132c8288421221d21de18282e10bb521d60008e248757182c1d547fb8c1a08bc3fd43ab9f260eaa436c1a303151da61f48876803317e400c472f8f821cba26ac56d0ed10f0e26a83c28677069419d45a7ac0e289a13cc2790b4d1bee21d86fa828f07240a3484990da584a3ebc787119d1dfe0da88748de71b4c424402180620082007c6f3001d13462bd84d08ea716343bf473da9aa1cf2395c5eb0e551a062c286808bb310ec2ec4227844e1f5a060c0c10ea507fe00081fe90ff0fcc43f48278d321a4c21d8552849707dc1254201a6865a120e8c1d104011fee000882684e309c446a468186ca1fea1fdc68107f524ee0009618927331dc6014937a402107490345db8d3610ec35785db0c69240646c890116d924d654a894692671f4c108895e9263032c07e48cd805a05360a688cc8d871364361492f83924e7c409492daade560a3d1c089011a0eea361c4dd0d8505960b287a2925713cc27b858f098d1e8e5ef8a39057a2e8215cc7a305720b3c66445ff802617fa494c52b189d249e1678d98924b18e40dc49239aca34841b58b2e923f064c48f47ab99de1eac6eb49218876180c6b0491fa9b236a2013c02703b20c4a48ec27d24c2108485c427d884a09f20a1c7c103ba1b4c0a1491b8dee455a3c5c22f241113b62ad84ed0f1524662198512922f594c4c6915a922b1fdcab4491392022de42bf8b6c919b10ec46683549223216c07e40f381e603f2450c8a117e64fd45ec4227844e3552165c2cb1cc11f5e3eb8d54921f2c0c5fc836b17b1243601181511e1d242e5a78323166d24261648907977e211c5d8490382424b243cd849e920316042c28e6291ff388c861842724e923f651e8da70a4e3672466c25d119a0d4a47cc54d0b410e6e1cd8d048e8b1d14193c3271a3523de2aa851291eb023413648ed805238ea46cc5b916e2236244ec5250a562272161c2c309ed239e5948d1506d634d2470c1931799236e07885b091b307b42ba857716cd0a0e1418eb484fb109c13e45e38d321ef42f1859f032d235e333956b0f7a1a64349838891a735a412242b18f7a07dc6aa81d905610e661cc810484eb0e343de82749173317445c8c4c919f07643c7868d0475231e37188070f1e0e62460c6b720391f5e1108f0885c70b8c3eb48bf8972166a280c501203a1c3c2f148b986d62c52125cd55049522de0c483fe8f9b1f3464b43619b060d845a548a590664eea450cbf917e615f458147e5835e1f922cbc1ab0126165a44ccb2706d22cd2441c5610af62c2a43dc361164d20a62bc88288987130c1db486d86b60d9c592485f82a605443ae485b829e100a42ac41d21651ec617995168ad706c47148e1d0ad62d8a0d8c7b10361214e4298b050ae62c1a429c5772c5520d6613856f161920a62c28b0c8653495419448058852109c80245e19bba17846f247af87ce0fac804449f893e5a9c2a9476b87ce4bf23acc7190c691b962d08b6b0b351ac6565938c8bef1afca3c45e18a4237822e2c6b70e5d14fe5888aff06422c02242c569005a039c09d44838d1e0412211c7c10e6a1e6c211445780360852211c7c10e6a34443c7842287c7325cb548764859317840bb83251b910b0e29d84f28563083413ac6930d32167c427417d965215ec697417182ee299c6954001800236f20a1c2e10d6104a609481b32595009e34683168003009c1618000815b1a34a0e400180020ac4abe8275015a009c36c817d0b8a050c692968b02e1050e30a868702861dbc7c6417d84ea009c1f180270486009c36c827504de10ec32c86150d0e154c0be94930dae0e3c369843305c2199c00082b12afa02b46c995bf047a2d1409993ad011217bc3b584570bee0b2444c439583661b92158c02705620b0e33482c2856309d41c780270da61b5c30a843b000209bc1ca82b127d64d140d980c50c524ecc43e827b100a233a1cac275004e0e541f1c23d26890e56013843b0cb218543438553004e1b5c13a838f0da60f8a158c68702861dbc3d74143871e1b5c30a814307724eea0bec38f0da61b5c36c86152d160324a0d817d2cbd09d60568027000209bc45082b104ea55f444180012afa009c05686d904de0e5424286872b7a0eea13ac0ad004e09bc2418e89268209d2241c26f004e4d0445082b1015a1b642418395872a0f9c29f4483804e09bc15786590da61b5c30a843b0d0e154c1f1c4330baa0edc42d40ad804e1b4c13780ad2d0e0aba056c0270da610ec000826f07c64f6497f8759027202b21f1c00107c6060cab643e3804e090c01386690cce) (ReplayFast.packedGroup 6 0x1de40a6954c8887016c1f8844314df1db43b8839914db0624a7b4a6988ce3ec2520c70919f925662778959098d119e692846691db1764a0c847488cf119cb5485e92bc1128e153847509461e5c4764a1d8f7e1ccc3a781a70771174e0d285d2808b01149644a0184ce2e9cb4049459c6a15bc73a468baa3a1a2a2abcba3128a155a466c43b2a3a02444664959acae13da2bbca0112b105f6520817c89b315dc26c447584ee0a92238ca1d253e11d42388ab494cf023414a4a65a09e10848864a63826a0a5252fcafb01322e724c6c1cd0f7e5aaa15dd32b07b20aec08a451d99e229ac28e8ce6832306449ba88f48c5b26348b4445d8b7e34aa0b3c1672c990b4622e862d156e0b4454b4a599a4a3b6c01747a19aa61e8468d4a57818e0872527cd4114f60b5468b4a4d8152292e055802c88bb28cc5ec82d517e905f66948d311a2a34bc0be845c9483341c68a835d1651238e2bb88e28acf56a409e44fda8024bb47d841b18362159c27e49d98d1a276251ec44d0896031c88f4a0f9a36211c6a8493180c20c24498462d85a60b3c6d244679a4a5aa42ec962d0549116e233862d08b50c9e1938193141e183a37ac7050b3e1bd251dc1ad034a062a2abc5a51402155a51bcaaf1be20b546ce4a35854e176415287970f2209dc0758a7c933f07dc10a8d55133e4caa514c2772599289e9b3879b1425288e0458f4a923b0e2c0c9439b94f2345416a8d30842f35ec10a821700ba114a0c9c193073653f222dc91d15a2116cae8477981861de2510c05d08a119f633e8758943b4c549528de282d31e240b44835910620d2070c78701c12766b058332933714a428d8e6c8eb30f243ac494da08e2762217ca070a25059e21784cb09ba059a04bc097213d05ee0bd816f01f90efe3b686ef077d2406312855e907737046668d832b4636da2c1d475254e1bc4a4b4219929a08622c0c901133515ae2b585830b0230222b5cb130afe2c12266c4cd107513666a88b2d0af634e2266c4e309b2133227ec1b109fa15aa50bcf9725da0cca509c1210a2628363c38a0c942307dc9558d550a2a1e1c24f4a0faade31d4507483b9076137426592848aef28442b985771655284659785811a7d283e1a8834f0dde57ba471c8e322052406864842124e1159e2b585670b022dd20f6c90103d928363c7879707310b2e1658ce29417413421090fa941300d48334a078f1e1e5c3cd83988f5f1ebc0f344038d0a100a165c89d0595281683584212301136e26d8d3894070e3c24a8911005d28064c6906b08524642488c685088224422cec8870b3a09f24ffc17f02e616d24fec5e90be617d464c80ac93f70e7c49a49f997e62f3c5fc883f1605156e31c855a92172b3c0bb47db8fb6381229fc90b0a7d27de58080991461228648788a093eb28d44e884791805242e4858325063e2cf24f8ca5901322c724f7c8d914d238d24f6c30b02ed269e0bb8d21064233fa140c1771a360c8467d425d850209744d349eb9ae636641908de493d30004b0149e5987a0c8461c49e38d1a4bba2f3c0890bcd27860bb8cf7064234524d3c281134d02c6ade80b093bf03ac243409b96a2026c531448189020f5c00d80c7110e4b2a4eec0011949276e5558d99057a335a440c88114ed276622080fc937f26fc5c04993a596264c06383d68d1f0d2c34749d783fa166a4eacced14ed274e5188a1506d62912241cecd090640c24e8c46f08d628fa2cbc1b30b2d273e04580fc937f26fc5e249cd962e026452749cba92e55bcb1249bf86d22ec249cc9bf1271271e3ba84f6934b13cc28589a48107020c05742b98572271a4e4c78305910a6e14d92169233099c2a98045123112fe21984be929f1afc4a7425d84ba154a4e3ca6d1465271643785a093871afc39e49c19b2a1202434c17710d221924dfcc771c8a28fa2e3cb7d22b50d962e38364937b4e6414093728d1f1a3c3ae49bb830a02ca1e8d6a907a1018e0318452937304843b296a7043526de1eb965f149911f631384528333066423e49b59c3e290a4d9cbbb02ee14845df43ff8c4e0ffa432c86502ed0c66346831887a336cc1e893610c5e0c624d5c6c9135526c65f589af946611cc5f949ad8d1a056a4d5c0c90559269e6808552934b13cc27b850914e5268e3148b5e934300bc24843498692055a39bc737211d267e0b68060933b4bb4955850f0a2218c4aee49938cfa112a1b2c9931b120d946eb499ba07a465a4c8c99107ad26661f395ca932f0fac8c34989a9b234d248ec4751c9909f613e8989123913f627e8b6c932b345c595836b1a89252634b894890ab109c42a49938b8e2d3a4c8d35b0311262e3649648931310a4855486d835621b20c0c18102ea03f2344c4f70d1213ca40fc685208d155e2d281ed12b103ce31c855681df03bc07946bb8d7618d23bec8f325b60aba307c60f103d073e3be81ce930f1c4c39a4985844246b20aed20302ba107c8424647800208bc37b464382ee191c5d986431a61191e32396468d13151c263446988d21062325cb7d2309028e05184f688d31a24325446788d24cd456384671c2506660cc847308e229024c1c0d105c92606119822d230d25fe49d855e92fb183476c433f867e498a1b6c36d06ce349a3c5c78b22ad25ee0758a8e861b130c186468b889a112ca4981a503661a2a4bcc38d0e26)) (q (ReplayFast.packedGroup 6 0x17549ab871b0eb90b1e0fe843b00de01a408882c689b329f40bb44c38af630ba193c80111f50ade5168a77056e298212ecd17057a32d20fecbd100e6581c34a869b12da10ec0378069265a09740fe84c3012a058c1938333026204e434680830d82063c2cd88390cae2492193c4c3051607f412e8bd100e601bcb03843b150220e43698326898707f412e8bd10d3601cc996806900de581c34a896d04de0f6c21d829509860ccc09c838d0d1a1bec44685a500060fdc32b81b90c72167426d44c38d364cb414a96070d2a09bc1ed8a81107216941f98395008a4eac43481350aad07f612e8bd10d3601cc996806900de581c34a896d08761b6c36a848b03fa02541458163064e2a040e486c1066604c42da818f109e4d141088aa4864f16944c5832683fb1a5434d86d50db60fc448186d908aa4cb4034806f2c0e130c18e83330272538434686fb10ee07f2261c26f07b62a042d284d910d2299c261857684bb2f4434d8073265a01a403796070d2a25b421d8137145620e432b86d707e61b4c357804504ba180c05489b284bb169408a802301d213fc12e82c910d2197a4d9c06f0876042c25189b2945704dc5e8869b00e64cb4034806f2c0e1a544b6843b0db61b5436c848b07e2240c5158603015226ca515c5a5153d26ce14a812d026e01a4037843b0216133c1de8a2b03ce089c4d94327864e16fc0b24aad837a02b2471c10b046107f62d2874511c6183c0c981fd097d2aa666182bd1a4d2a9631c859a953f045407584d892db10ec16c896c8f471e8c089496d92da01c42054a9d8d3a01c216cc69b0d2a0b62015ca6700552a6e37786ae94cf299c6a88d650afe34fa533ca671a7215d46a24a678ae615e46ab402b805635424eac29d0779272e34d86950cca1adcab4404f871655bc1a781ad009d20ce34b8832928b3434239953489b302b40bb84d90592299a40dc2ad10361922491c30b14fa27544ca84731245197e8fa921311b23432327d213085242220f0c60d03c2193a0aec15d16fa45721c4c6970ee20e22015cd571a1600ac68d427b8cbe09ea452ca07196d13462688944904704d44e545a7839a169a3acc6c50eb10efe34183be8e5710ec39541dd83ba208a27cc1db09f1075629181d48b8b188c452449d87161272276c63909d909ee3e085c4837b077413d4141837a0502499c43b0e09165e4998db28a0310ec28043198b2e0c6254cc35b167d05160c781450296131a54ac56f16392a4e52c81fd12d521ee49d82a72b3521264248d0510f63132547c0012b652a2e0008c52939f100c4e788868c0318049664a8784ee0afa118c1f71aaa08c24f9d39f13e52a166a28d1706be3422503c787140d2a06037892e94fb59c453e920a8cdf4ea433785d894fb1c9c394927c8aab1c6c1aa437391ee15541b94a6f8aba09f2533d21b24261c8c90c4a3d9e861aaa515c43b00d218fc1dd8a6700590c9619283231515280e9cd806f0d552516687894493b306dc3cf92ca87830f04362844a931b4b2c22686c507ad262e9ec92cd00d602ba4b6c66b05e112de01180f9096e10624a4c0830529085e955802f042d23369688d7b147900de4668031006e419a466d0d10066413a238d31508e1230ea0c837c8f5f1f242284795840e181237ac605043901c6038824305e10ece4ec8332814b0ecc05246c79cfa17d440b407180e20bc2356c9530aa501c6038966c8c570edc673407197a201c43158329073518ae11c943717a2124a2b3caab1b320b546f1451d854e0aac1458a3a89471de42284443854e0afa177c38b05dd10be12b847486e71e1c2174071918601c402d889f07aa000c11c94372cd904f6a87829480e301c434b869f08760dcc22188c10279110e3c483db2b7e124c2b386c9057d04f61ed8499065258c400186c902790dce21d8949027204dc21d807107b61a5c34f84430652126424987bf003e1ccc52c890306e614746734443827204dc21d80710d2e1a7c25187bf003e56fc2e88443071e079c1f58ef32086138467344a380061a7c34b807107b612643d784a3047259b424c8467286e5a4c145827d149d174e31594f68acf0f6c24986c90acd0f1e260818a80e310ec4a48071073505f636495c080e3174c9fb817d0f3e04c409c806f010601cc15f85d3272a26340be81390e6601c43cb92c900d201bc00f807307ee0f1c363843b0f3e223415087970d3e172c63486ad0de9174e0be807107ee12543648073057d05f62e9817d00e21efcadf849302721ccc52c8a2a8ba710ec0be87bf0d2e1a7c03993950eda213c199451d897e0eda1b9c43b071e1e540f3896d0a3905f62e9831d026e0b44515823906e60a9c1558289051628ec0be45d380e20fdc21d8073026204e4037806914060afa038c07108762522251c43b14dd0f1eac0829480e31a5c34f8003047e08e44c58071150e1efc21d8a81145629bca4285d3055501c63df800300b61a5c34f807127ee0fc496a85cd087606940d388cd078e128a466c77507e2016c34b869f14fa233460f92ca9317230c4c5828915092a1e0019631286e04f24c5c98b05162a162338a2a95030e3c515498b800608fc14a805b063a04dc09c806d0df628ac12a817c894718ac251813c878f1e5c09e957f04ae0f1c4c54a7d8eda1dc41cc818919e5233614a83c1286e167c46692cb0186) (q (ReplayFast.packedGroup 6 0x2fe2202c02f08a606b40d281b30a2e10123d6c387070635b222bca5908ae10623d1c7590c711e761e488a48f1702cc3db84988ee71a1c21d8491104a1dcc3bc89b68ee712443b98a932b791dce248876988a62a4c4b0474d895e0122138d22f2352490c8b4910104e2472a074c4f709e6065407447378af60d22347c2e10d1e0412356c0a31db516a614c80510b51074614c805103a119de284862f0dd61c7a25dc4bb005919c6301813a8cdf19d44b4866f0c2a188c4b786b70abd0b3633b89d6835306a44a582cc89db13b42d1418983120f5a2efc4530727023c2ef83928cdf17e42f8867083af07640eb83c51279197e44492e68caf0764032802c8aab10ec2aa46318c321a922efc5510831152e5788a5889eb3b6c2a584f486db000c194431786da22e2189c313062e18c4a0740efa8020ab44d5963e811b0e343c180ef011914e6a6085388693328454a8c90811b02341a445db86a621222bbc43b06a6352c35645578aae08bc1149138864f000437140f9836603e43bc42b7864e0ada0fcca9114e207e452144ff807a020a24ec11b1255125601184b311ed12263b285de88b70004623444380e60b9a20dc7c105d105fe059817f1099104e4bd82ee86db0db444c43bf900a3ad42128ea685df0bbc3ce43418002551a19fc9bf000221d45c38b950faa2e3a186c97f0c1d0c169f58843054d0ba66f686dc85cf02b416cc001089d0b5e4238c56855300045c0425d815a1a9a075c0eb2a29071e52b84528333097453d412390aa0cfa075d675086103a64e2837c81cb0dc42d040d994262a6c1cc40ad80e601160fe82890876048c0728615008a1a7434b87730096185433782be808b039409181fd00d201bc02286650c2a0a4c144843b05d63d0c66c86830d5602b439582be815b03ac457404581ca0114b038970808b03941f983f503fa01a430a812305120a3c13783db087625c434a86570dae1b4c2a98045015a054420482c901d24d1406c81c705ae481a0a8caad13c503a6264843b059203a448d81b708a224e2056c43b008a154c11382e1086602b4204934505920a6c0b280e98866175408887af09de044c4ab837d02a2232c24e40e5824607f4144843b01ca03a434b87750d3e4e5446082bf1a4a125422d8a7d0dcd03a6091840b01d103ae2678a2906fa0b9c16c40e981d207f40cc95bf0f121e1c09180e50512227c075844283330aa407480e50246066453e8c30855303a40fe812305120a3c21d8227078a0aa4adf87870f1203ac2f485f305d103ae0378069281e086c6d58a29283a03ac9cd42a983fa0a3c09180e9033a0f14072828905510ba61fb89631af6250c2cb8a128553227c22d8d25281d06764c0878a81d307f403480e502460a2421d889f01d20afc26781b31b560a92074c1fd024603940ce8489039a01bc149828908760df415f82a905d221bc2d195770ba2280c3c2811501d20d5a174c41b0dfe0c32154c38b00de01a415486851446104c42d83bb01450aa6501810d022609dcb22419d83fa039414484951a4a0afa0aec19d15c5039634d869502ba07f421d812313960d64147828905260dc441c81c92c0e01a422a86db0daa0fc448182a901ca0e3417440e5859224245df80d901ca15743d642a98392089c1e282a905d302b408f89df02750aa6a6e82a90366133a0aec15d10710b661c582a9043606b40d281b30bea0d5c953813a82bb1a740fe81232c0e1a5434d829305120a3c13783db08761b6c36a848b13960b64516815d0f1e1a341648819126a250439b89f7057a297a0aec37d0716041498383412c4a168402480ad0592057216cc37d07160f143eb8105260e0d042d08049015a0b246ef412380e207f416c81230c2a2a74149843b0d2a581c32b86650dae1b4c3578333071a213c2198639026e072421d806900de1b943bd42d980e2048c36986d70d2a18540fe8a9d0cca195c21d837d135a0cca091c071024620e216bc93508e60b5a091c13708761a6c34a81fd153a0ba416c83330d1a1b6c1c686d5020a07241b88293051201a403783f10d821dec43b83bf09e60edc0918a2902c90ba603881fd051210ec16c84ff1c1614d41be833305ce01a4037802d02a20d5c18282e90006176a2abd197044246f227fc48b0daa1b6cb0386950d3607f4149828f04de10ec1be83330d1a213c0ad9307273a589409b85a107b613dc2ab85a50d86219226dc24b04391346011814d04d9130e8fb91f32106468430f8768876720a42618b12809313440248b6316f215b45ba42c7a65e298a0fec1fd0d3a2f42072d3f501c9071e5178a39147e28c45228a43136a1c240e391ec83fb07f45e8869b12da01cc163806f00d24cb4b0383b3026204e4199838d12920ccc1c6869b265a15dc21d888d005a13dc2798e6b0b42151402643b392da2f440fe8073058e01a434d932d0aee1a5421d84db09fe4cb40bb84db2c0e0ecc491830b078a1b6c36a81930fae041427b875b0b4115de21d813709b618fc3d1829489b70e3448e82c91f350ece0bb8afd17622f141b5830a858f01cc0fe8bd112da10ec163828b015602a40348111075e2a040e485690d8200b4199818f071a136c1d984ff8cae1b5c36985d50d5d0ece21d869b0d2a0fdc4bd874d12860eca26dc43b0d361a54346838d05161b6c36a86d909160fc4082887713fe) (ReplayFast.packedGroup 6 0xc4c0a181650db211942ff88430d3a185415c86e9020e524c020852d0726099c9a282470512095428e891f0a2e469c110916487271b5c3698393072a4b6a1c9c6150c5222ec9d941658bfe210c01f86e90571050e0db83130d2a0efc3c7869d0db21b5c369843b0286210c2ff803f0c7e11940968133050e1ba40d68393126a09f40bd88f88287000c0db83130d2a0efc34e86d90dae1b4c30a843b108617fc23289030ce6117c0a187cb0b4a05943a484a1018223fc0f681a924e905962d286d90f961e3c0db86d70c2a10ec32a863908d2167402483b70a065a340d4925282871b6423285ff108606dc1898695077e1a74369861508761bf432a839d028616b431c859b076e059437483b525b51bf630a93b30e920edc0b285d90d030a2428e46738dae10ec30a86d306261a544818843036e0b0c1df45c595722ac42908ab48943119416543138db2185418986a9036e0efc3b686d308761714313874b0f1e1d3c36b843b108617fc3fc890308d209f400089590182322a189c1b70db21b5c3698615087617cc2fd86850d0e03dca6787130e22268c18989930bfe20143be43bf8dae185421d81b907721cb433942678c52205c43e93c52d0506de25080ad077e1b6436b81a725aa079c0db838f0da6099c228852d1fa20f7c15c426790fe128405683bf036a10ec13386af09621a02250c38f055e0efe36c86d7034e4b540f3838f0cd2199c1df845b800227a422d852b18850efe32c86d9087609bc35783bf0dbe079c12182411f463c6c01d900d0e4e12821dfc69d0876196435786690db21b5c0d392d503ce06d40db879b0da614b422889d907ce21fc02d8513096212f425c846d0b360efc69441298c4e270409489188c2300044be8fae8be308f42edc0590f3116b69e284088b1b02b46c2450188ce332224ec9e508b5123e00086cf1905100e57e836b17610f1e1cc8188862717cc3438304807300e401a9056862310ec3b1886c85ff042ca7a42c98ad2010a102c38f2cd907f60d7895c83cb07f433741a9957e11e470e417992622142097c1c9257a159447a40cfa062033a07ac03d0801033e3c0818c806700cca858874814f184437e81e4813f126436c85010d261a74248843b013e1e6c0f380010dc61e74403409f8932124435e843b0d261b64280869d073229b43bb858d0732213c264809f2af61f2400084530dc62034201812f122d027e1cc884f08261ddc2c684c909e6131c00a80f5256e176c00083270c59018e0d98062811b029c0468443013e1a9c24c8493039a007c3df8733075a04dc47b40a7813e566a046c09f2b360e3c10280cf02f2185420580a7013e073435384930f7e007c39986c901921744164808d03510b260e684c10dfd08160bc809f0931072e01f813a82f301cc067c09f11e50306264937d0999029e04f88f3013e1edc04f80730931027e30a8021013e1a6436d86d50be2029c0e580cf018205e40b6837b0716015c2f8860307760774061943b055d07760968146818300fc2058177061600041a08c5318ba315c625810701820bfc0ee82cc8397033c0e593ef137605bc0c3840b02ee3e9c1e38057068206cc0a340cf8816033a053c09f02221854010840b0d32033434c8380813f1854010840b02ee029c01086990db6185404f930907020c5c185409f8c2a008400080a708161a642f68455013e314462e8c57101a313444c81c902761b8424e409f8042027c3b28db3000608141a0409f8042029c2f885ed013e24ac00a814f8046204a04fc61500423e9c30c8001014e13cc27b86990db61b542f885a1016a027c2a281050592016418788b906220c4c05986d500e601b409d83810ee606940a74313862616b44d042c9878a09145c040a78c2a186401086990daa11542f480a705920004629833f989e0e7c62842c98816123c034807304360b241e2833e8b5b102c0348073023e0c4c26780cf8702033618b89ec814f047c09d81c907020c5c00085bf18a5008616c832b026e1a6416c82390bd6033401080010682314c9a29691014e16fc12f898f10c9008630c86150daa110c16c82390bd6181c2f48341268a5a4412f898f0041033630a86190daa110c16c86070bd21c2427b95ad00430004279849b099208e410f8c4f189229244848c5529ee073c01d81e510221fcc0108523066205da010c1190b5a0e1c3f395052d5e224c06680cf00421fb2484c5bb11f701b439e83408e130d6434c844305b20c741988a8b000205dc6248709189e05dc6288c5d0a5202fa47bc3b71515232e020824127cd230636492d11db64b3245dc1d9271625e40a848b987e250022e7c5cf0ba21f14249489d892210e4249408d840a525404693ac8b3f0e3c3de8105074e167c104969091330c5c3ea471b806a36b4a2845a98c4216a2268c6870046392ca4781db0e361342444c6151175194e49d8a29055d11de2c384af0ca617443c7847690ef19a433382cb0db21192165c2cb19c622744cd48758066259a434d2d1005e122c57844c788660e64263486594760c5a10ecfb11442087242ac5892aed192e707864a8d030e3c34082b88c5b489492083e10c59210e00a801d00e9206636a85e2900b01540654801a0a6108488847dd9b7e0b3c56c8aaf0a462b7a3ebc3c90a291ebe3ee8cda8d0327ec0b2451797d62f3c5818a330d02))))) (q (q (q (ReplayFast.packedGroup 6 0x24320a6c8f306e2053210ec1c902920e2c200803d143623ca0e2c43b0cca1cbc35e86bf0bfe032a0a2c1b9010206ec08d81b3039200140988409170a0d0c0e28375043a0ab43d8870d0289087604081310686072400281b9081206ec0d9843b043a004c037806d045609ec13082ae845725a41558268843b02040988b85038a06ec1a181b90366072421d856904d6098c13d959a838b04c40dd819f1666525a0dcc1b9081506ee0e4843b06e2286c9cf80ab0ad106e60a48331037206ecb10835711e656a43e087350e1e1c34af5802109f106ee0dc814906e258841a941b9839202040a4838b00ae0cc421d81b90bf617b417688b10f8223cc1b88a1b273e292a0dcc3310392020400282f30886210a0b2c165185e15b460141658ac21d82040c137021605241c581c9087605940cb801b07760774040897506e206e446f8713115e55a4acd41b9871605241dd81650392042c0cb808112ea0dc421d801b03ba06e4151840b170a2434a8b86ed028906e60e4838b0292042c0cb8165010a02242d9419788760a1a0b2c187032e05920dbc1490b060d3a0cbc10f021605241c581c90876237c3c1806104ee1de41de88af26d2525a0b2c1870222043c08581490716072421d81970ef20b6c231856902ca0b341a98251120a1c0c667879126d20ffc3b44165830e0e2c1798583068617d42f686ed012205920cbc43b0292061c0db838b1046065c1798583068617d42f686ed02cb06ec0b241b78f8206dc3598352836f0e749b44197829210ec166835318324da43aa849282cb0654179834b0dda52f476a415f95e2524a0a2c43b12761cbcacd4143870e0e0c62f40f5976a03d45df81b7037103d65da8a2d08de07240b2815907b616e40e2821d045617042648111028622ac4538103111e226c3f7884104ea03d45e2859924fe49d444e84990d7a1ef40a284af0dc22ef418e8c9f120e00041b741458b3204442dc81c917761f9c5d6838d023e04ec18e890708660d640a240f587b62ed40b281c9145a11bc1158111038a08742e088ab111e09d40cb8177114e226c0f382a917761c1c0af8bbd0296163c07a844685532ed40b281c9145a11bc1158111038a08742e088ab111e09d40cb86e10666000c3b24197800a2eb43f3819684eb08ac088849b09e5050e0db811102ca0f6c5da8a2d08de445c13a95050286126213ac5ff27ce105c01e8800845706e45da421d8af215842b98bc5177a2ee41d78377055106de98487c505e105965da83db036e05dc29485230a562ee45dd8bbf176207240b281110242007ca4e8595145a19d432186ff0e762f1444e94cd03864f9c18e8bbd087a00f4020856d09aa16020dbcbb5036e06e61cf8bb8836f52ec5df851f032f2eec001833482cb14a42958bb908722efa094d44511e1043668b8b2b06ba342207cc1a50366072a079c1b3007a2132071c38f0d261a6421d86d50b3e283457886db1a4a50dc2a5886912d608240aa89bd06ea209c3ba86eb0a710376aba832880ff2abc6ed84731bdd00ae0b2824302ca06dc36c86d70da6185421d80dd0d2a08ac2198a130dae1b640b2843b01ba08ac369802b00fe038c0db843305c23f84334852d048210242778877240e461493991ef236607fc16e882c81c700ac0db86d30dae1b640b2843b01ba08ac21986950cb219a430a887f00da019c281885b01e609d2015c6d3036e1b5c36c81650876037411582e108661a5434e86590cd2038c823812904ea1194015840f10fe01b422884a30ad203e417f810d0b4900ae0b286d908ca196421d86150da619a407180dd025209d431c8695208e1b5c0db822b05c210cc34e81351e960d5c3ec83b70baa21dc0154153a802524c10e412981ba1a5436986d7036e1b640b2843b045610cc30a8a1281c706dc36986d70db2059421d80dd045610cc34a86690c2a04a436c81650cb219a436989c10a06185406e869d036e1b5c21d822b08660b84137866702a60a2c149817708ca14b40714153887611940cb86390ab63b540d081530bdd065e2d0859b0dca04440cf40dd8db211940b2824100fe059432c86670cd2087c0db86d90dae1b4c30a843b056a099c0dc81970e3e27042fd84331dba140c3af852d0002231c8c2927301ba49e20cbc1b7087618540b2865904ce06e415a807f0cce19a436c86d70da628340cb8687061e140c296863708121764000845b10f247548d9829909390c3e0db843b0c2a059432c82670372283434386d30bc60ad403f86670cd21b6433b84672b4a4b2c20881a5061e13bc2668f38861f10ec2f78ed482532834094850e856b18540b28669036e1b4c36b843b0cb21a142a984330db2099c354839904ea1d4c95780b3056a21dc00084cd11fe322a15ac6150d0a1aa40db86d30dae10ec0b286590aa610cc36c866904ce0e6413a92af00fe199c3ba9047056a1be44248001101a47d213ac481112a55da03fc3a5072610ec36981650cb209d433481b70db2185413386a91dba06e433c86850d0e1c744c989c108ca1c743338669043e14b41da830f00021b8c928925f23aa46cc03f85a8876b08f49d643a58726059432c86d70da6185421d869502a10e4e195816588860592189c2670eee1aa2133c683074905960db86d90dae1b4c30a843b06261a541df878f02ca189c357863908664d9c24041658da6) (ReplayFast.packedGroup 6 0x76c12c42c98b0e4e4a15cc43b056b1fdc25542ad870a29e2143c6bd09210a0e2398a7884eb04444094271848a0ada135c50507f9098609084fe83f3100c5e240b18d0e0a243ab80b083d300ac36e41e58a26144431783d483c307243bd41d187d24412080c03d066201d203cc4c90a9d013601e824500e90066968804d2b361b14225862700320136362844b00061b1496580c3035a112c1e483cd0c4e18cc1e092d10bf201e4174869d0a6a1f14080824503d20a141478291005a0d544908193115a01342168049248a34a41f49236820306b4313841b05d21f1429a80010c6608fc09b8101052652441aa86f9049609c4adb94d903f22202080c1010942383c0cc4101843e000430d84f7006e276c69787af0d62383c091852103c101e6968966c808b50dc3199492801b00c41d488590fea1c6c00681008073011489580790072436401d8613000209d44b3844303a2446c022912b04c2079403890f710161f3c893872926de53cc30d910b04d653da0e8c045225609840f2807121ee00e486c803b0c26000413a896710161f3c0e886cf050e175a0f2c04504c2110c0f2911b055a1e2c1419056855b01e489542a9887a55d2141c6a709324fdc04d42618886098413a803921b20114895912707d650d213ac045225600e411790d884c30a0c154910b043e016c05c93e704c209d2154c045225600e486c860d0506442c02d80b904c2415c01e93e700f20aa2130c43b084e446c36d8260855300e486c803b008a44ac366886310161f3c41785d721c208e487b82878e52449a141c03921b2011489586cd04f700ec3068001045e3d6ca2c9654810f021c21d803d0592307a130cef70852108489491151a061a140f8c43d16e60f1a0f2c1d103e207942388427083a109482b911522520a4c145950f220e55bc2c484a7123d07c60e88045091e44aa0f2c26f03a200e486c8045225608bc5be41d187d201148954039808a44ac01c807987d6449a01ccd692b0208fc87b821f046e4384147910707220a1487282990522415c03c80452256187c02080ad0a0200e488581d101aa11d466441358572270c1684045808a185c86c404583e2446c77b813504c2109c212841d20ae44a488a86852a1e5224b4a8549008a0efc0f242618002098409a81f12236000c885949307ba22bcb088b7c84eb00f482b426183e2446cad2910b07ba098488a841d000248c2130c1f12236569488583dd026a098411090e10c52110c0158d8484c300045be84272a62415a09ac1f12236087c11e90e103fe2024962881504c2569488583dd00a218846629595222a04d48724261847a43840ff8809102a4afc000821f08763bdca1b802b04ea415ca4890e5053253a446e910b222a0fcca8386270d0a098213ac1f1223603442138a7a84c3185444486a083e3098412186d907ea449c0f8910b10fe09ae37f849883e3098412090d9047a43840ff8809258a1b641ef81f084d313ec6f542618db20fd4001910b05a20f7c89341f187ea1264249842b10ce4384204967d0819071e3428543295252ac01184c50b6217b43b886db1e8504be09785850af22d5a097c9731c0d040e4128edd0d5213e43428a691a4a071a074c7a30731020630a96390cda240444f4037813e00ac19480b9026e08e401b882511f616eca7b403780560ca405c86dd0f8a57c411c81f11c16027c34d8695025e4d1401b819908de11ac5414037865204dc279805b000208fc11c843b006e53fcadb81310df229cc3ce89fe806f08fc2838137000208e410f8295006e0204adb899712ce20443f984c9043e0cac074815902060982040cb5b016a022c040412f847204dc356802b06520a2414587c50f121a540f88535013e09a4ab889a50a3a28ec436812e84d31f1421d860914760134036877884c3434453287e083f30d7c0fc424b95522a220fcccaf057a29d20f8c78d03e1066e122824b2cc5027e34e893b033616642c9876d0eea01cc34c87bd0056027c36e41f18f3e1b720cdc19b03e204dc4e341f18f7a1a74015807304d224ec36e801f09221a6434982610bea1d644ac826900561ef434e81f900e624ec36e801f0922066c21d874f075e07c4098813900da019c488864c83e31ef436e84910d3a1e6c135843d00021f9462881f1050509ae34c86930f7a1a741d383790c6a0982134c23903371a64349869d0876066c36a82690f1e167c1a042698d3a35a40cd86d50f7a00ac12281f704963554413843309dd066e349869903361a740158e2a833710ec35b819a83f31a7413481f9016616640fa879284d31a7449d869d0166166478286990d261ef421d82691ca2271c27883af098d09a634e8111016507c658a83490e6e07c2131c1ad034a0632130c43b062504f676d813c837b1f4c0de8db281df313440682d680bf50044d5805f01dd08aeb07847d0cd9089e111863e844b5454a8c8430844707e4102421d826e089a0fcc02b03f204dc6aa81f7048a0a44abd41f980564e5ca7082230f1a35541c6879b071e1cd47d3894103f1071604384168373154c0c0c20d13c505363e293e4828b0724a5a408182620602037c06f1a4e31741ad8d1280df1d7c625836306d23412002c1c908760e2c0a48081000a06e40a2856502763b4402b8731038a087433087550cb601bc112814d04ee00b43bc888d0d96)) (q (ReplayFast.packedGroup 6 0x24ba018c0071099003609a8137006200344b284dd09be00e2006c21f026a04dc018800d2b02437a006c00d007a00c410f8003272e110c8dd816107be01a2006c007026a05fc10f8131027200c400180012b1646ec0b082e507be00342ab84430bfe06bc8da81b505ee1a140e2c94d1e9506d64938aaa835f109c4c18aaa82ff181c591850682c326148bc4031806204d6ac583c480d3210c09a4031800e087c1148031045e562c82c88b5007a04e40b083eb0886210c20080691b9a0a2c0a4948c80d310ec016847500d20ab20b0d58b237503ae0e486fa8063562c114822f046644b409b90cb006244f41178229043e08cc89681372196000c898861d23760f9400084e10e46110c1d586cd05a601c452840d18d6e0cca006c42902c20032053c4e30071021e07590fd014e24ec043800114a60344826803d1e0a564451489dc81d7110c0538087000231ec0bf82b2814f021c05390fd036a0f6c07591050c2a1b643288493286e0892075c1af0369029e05681b501d6029a0dac0ad010e0ab42b386bf010e000455582ad1b320b3c5be90cf050a397c15341a7850a397c9a2417f8db206bc88240eb80560742053c08701d60bd42b381d107ba08f487c94372b49021e221817f010e440c214841f084a413487d90fd2a1e307c2538498810f001c0bf81b50ebe110c3b687710072021c34f81a703ce0ee423f866f219e24cc390821f00761b7c05341a7887606d40438a9d0712439c01c952b2209021e0bf84431296021c88281c521fa1e2c0d38a0b219e1a1431841c5a20a0744247408782fe4d0499090cf010e282a0bfc02b000e06d434e893b0d261ef421d869908860714881876d07320b7c00086dd00c6282c0bf967310a905fe21d86b70dc64402031c007007a05fc059948900c607c69fb8490838b10a420f904d291243ea0dac443036a440c214841f084a413487d90fd007a1d0c34281c51aee262c12790f9220a07be1f082ac836b06d486781f5000e06d486781e7220a1864221843b209a282c21386851e8643f435486cd0daa1b6c1428e5f21c6436c114829903de43e402d81f083df57b417941e7800e0104221843b04824d24170866f0c4617fc4218a0b0db2128c7a541b5836a021c8268a0b084e1a1412790fc810f001c2218001007a17c43a190db21c608840ff829910124afc40a88dd29d243ec87c95310892021a0d3c22f0002282c15490f900720f840d341b5a20a44041f585bf0c8d06be1f59100834f001c5be86f71416132426981c721fd058e6278d1506ce2ca2094c25511d902c633d95c6812b09541a781ad025101ee033806d0d6901260248995246d00ce162865680170a1c24c4007800e025411181f502c5001e0039541000e35540fb81b507161e7c0d3838f01622344221954d006617fa003c07b000e355411481e71e020a6400588bd102a53a478880330005002e6aa800b000e08a40d741e78016001c6aa822903fe202c3e781af80663554003861f071a0ccc32281e68017002c03d80071aaa08a431b81f7048a3d9474b8f0900060a640d7400b80f6001c6aa82290c6e07dc1c7831d001609141578003015a0ab41f082fb15ce3c420d7c27900a23e7203dd58100670e3c0198073055900ce368800787160e3c003803300f606bc0f781fd1d7610847fa951d052a3dd430c8b231aaa0a641c78ea91f5907f60f781af1aaa0e2c1c780952abe09247ba8b1f1f2106be0038fc7051a001c7e3807b00660e2c1c78e9b0842109c7dc8fbd2a3a1b641ad829480f7001c03d81af1f8d01ee03d81af871e081203dc38b0f3e35540fb88d1000e069c0d7838f1eea000414c8c3d18760cdc1ae8f91162a55944184033800e07f41388f752abe3aec1c7838b2a3a3fd47e3800100f60d4c10e8f332a7e0d2c019435383fa09c4aa08f7486970564086407b800e07f4138838f07163dd4a8e8ff52abe3aec03d8fc71aaa3bcc70687e3102207fcaa08f32851b0254111861702c507f66aa838f00020a64620834b06a60a341c5829103f90d2e1a9800706950d6e12082be86a70a3412380071aaa0e3c0b18001012a0a54639428d848e001c111828d00020a546aa838f18e50a36003828d0697185c7e3428d9aaa0a64ab2838b071e09c47c88337198d09c61c7802b04490936033806d00590816015959a800f001c0f7c02b0409001e00381ef2afa3cca0f7c0071aaa07dc1c781df026e09c2003c28d1aaa0e2c0f78f3303fe204442b80072086093481c877506f5001e8218d5503de3ccc0ff88110fe60884779828d006a07dc0da838b034e0e3c27482b7048a02c454e8f7506fa0a640ac800704f107be14781b5034e07ba146c0011aaa3aec1118f1f02c63dd4146829910390bee6aa953303cd002e6aa861f04920dfc0b1803b10c6088c4048ec11d22205417d800a83fb0d640fe810c86931de422640db81b6197a19ac4c90a320eda189cd9d17de0b3c557430f89d21b0c272928884070f6c9f380a4820f041c03a400b9006002c101426987be09a217fc02b0815008634d802085e7182cb2a41d7aad6075a00ac01509290aa61f882a880c71e5c03142ed8e321f5a174c0c32ccd017602e89d485c30fcc46542dd8d3601c210dc21b0bea07642f4860104290b6e0ec8a1084cb099424f42d780562802166c5f913f9096631389c083b7) (q (ReplayFast.packedGroup 6 0x1de40f288970bea1c54af341cb824207240e5821c85f738840f442f78242144419d845285eb2c6c1b38a9884c324ec966959a800f001c13042f3800e22ca0e3c007038d03a600380e8832f001c0cb4081800e0202172c0070fb10b8600385e681e7001c07942df800e0f1a0bcc00702f10b4e00388188593001c4444189800e0622162c00708090b06003866e8577001c1fd42b9800e1a3a159c00706190abe00388328533001c4e7417b800e05ea146c00705750a1e003894c84ff001c25f4043800e010a13cc007132109c600388da84db001c2f1426b800e101a134c0070731093e00388b68493001c2424237800e1752119c0070ac508a600386a2844b001c428421b800e118a10cc0070e01018600380608403001c16f4009800e00220fec0070b7907c600385b683bb001c2da40f7800e03da0eac0070b610716003855e8333001c2604157800e12a20a9c007090d053e00384328287001c2004105800e0f6207ec007257903c600383ba80af001c02b40e7800e041206fc00701f9036ea4584af287d029e27280a681b3000461f8a510582320a069c0070bce09b204ac0ad113e124c06e82d0806b000401a8c5080a7004c01181e6806b00d40cc805301a64b6c0629345017a1afc04a843b0c061a02069c239038902f600981fc812b0124029c071006901260cc81c5006a012412a82392689012605680530f7a0df46948199038a00d40298095017a2bc409081c50332014c95187c50f7a1e143c380350d7e01b411c81e7286e09ac6118a73115a14b402440bd8f0a1e1c35f8239286e09ac31a80dc812b090c0e240838d2a1a6c35f843b04aa505c9a281ad0412154c0ad86ed0e2d014e003819908761afc34e8083006a1a5434d80ad132a07a422a831d00a605dc68b8a7b19f235145958d29037e055caf28d3f108a12340e688c51a6e10d405e81d51a7234ec0728399140e37ec96488a50826173c3ae83cf04020252041c2b9038901f621d80da80a707141958035949e07140cc80730056020c01a869d09ce038c0f84035838a01b403381990876020c0ee8a4f0d7e00d40a781e6806b06640e280670876020c0ee81590432293c015824503ee2174039800112aa294c6368c7b028631840e180d9029a59cc21c86ff08aa32246458c8d0b5e02f428d870b0762508408c889111261fa44398053106e1fb40698437060601f406f80350fa2514206cc001038a01cc63d8a530332019c21d808303ba0864527802b10ba01b4648847901b20bfc10d40d9800207140398c7b04320664527802b10ba349423384912d6e20f46534083949e0004041869d18a1020e00381990876071406c8a4f005606cc03681a501060864122820900e60324b198277053a00040738c6d18f6325458a836b07020292073c6af11860a5206cc007038a066410c8a4f00560914104806d0d7e10ec9f580d9039a05342d381530446079c12b80f101ce07d42ee42238d0e088604686a882a706645278219038a00ac42e807300021a7446b8c7b107a25da06cca4f038a00ac039819901b21a74273813581c6124206cc199038a293c9f582ff00da1d0c10c802b10ba091435f80d91c1607140cc820900e601b4033843b026a048428a93672aea2304968840f097504d60e281990412087c0008af102a60ca4b49852d0bc2192a06cca4f038a00ac10c819910ba4fac17f813500e6087c00084550db6036457889770bc2171a06cc007033210ec0e28a4f27d61a1c17f821900560914104885d00da01cc03386bf00020484110813304361a6c06c4221800e179c2424135848e07140398199000220f44f58255051204344cc813504420c846c08b491b5e20fc6da42219ad62cec6bc883f1af904d656481351c65087600381c91055086e6368c9318f6564441e8c91192a56d40ab835901d62c5210cca4f038a066411b9345040b0a146b441fd804610ba0fac1cd0bdd079e3ca873c83a300ac9f241c5976a345c1678a7a836b047c26741578afa228a09acb651b1a513c71b40e58f8a0b2206dc667122901a634d86950f8200ac21d88b0805f003410f802f00d2001c49d805904fe023409a4069805e000410f81c501ca00d421081b502ae08b403490f5243a13a48fd80db07b617fa0e2c03d0a623c1432941b59276087c01a8421230601a486b919b09d2036c0098023012228a415b40db8d0a221ca54853301b61f1a017c00d043e02b4017805900ea17fc3cc8003007e039421081570d0a221ca5487c70fe2267426581b522f2073c13484fb1562163c04c8b54836b08b430990f523fe25dc27d83c301322ac20abd205045a460a072d06f045a4232017c00d00b2001c10f80710daa1b6c00680ad153a0b7434a81af01ca000c2ff8799005e06d43ad854d052a09b414e88b2805f001c056807105ba087c00686d50d2a1b6c0d78a9d01ca06d43c781370bfe210c3cc92c911aa0a5415b829d005e505c459849126b6055c9848f372cfa0cd43ee41b58f1e003410f9695026e210c96488d50d8e14ec0da9183249e444c933861307be4aa20dac8d5119e108483790810f5218f482a40e58db61b546228c5b0a92006c072813c835f001c0ec884f01a20412072c00704fe04142a48b7314b259cc072821882c31e0c10d413585be157c36d86a680d3001c342812d02661f640e240398876) (ReplayFast.packedGroup 6 0x9e4af802683330f9c878418f80e60b620c5c49908e243b20c3c7c1060a1a1c4584103804a1242046c08d020506160d685de82f7115c10b41759b6608340de40bb834202ea0b9d5ff08ca19d20b4c4610429059e2bc8c2682af12442ff80250f9504d6277814f12b1047e4f38170822f009405940e1862a2b7a044c9e12c7a11e44d340638d82077201cca3b067100c601c869d006259b201cc341006300c40e48039022e0ddc036816928de079a018c031039200e421d814905460dd412f8063031e4a6c3014031811224ec0e48039022e10ec28692cd040e06b40d98147031a01b40184089839200e43438dcd0112527c3c080f10319018e3a8863a8073038401c87bd03a100e65478591022e07240368039030a05bc085819703ce09dc01786c90a7a024a01cc11700c601b43ba803881c3045c070869d023d038608b807327ee04d49b8406381c20ddc0318a8e823f01cc9b840cfa69e07240c681ad0671018e070837506ee018c09b81170f7a027c3ba86990d26033c49d826a819f10ec3cb8a070392111c0c680cf04fe06b49f5860f1e7103860318137147621b419c811680c7018c035c071151d018e08f8137063a045c21d93f70f7a1a7434c8693013e110c031806b06b21dbc49d81e904d2115419380a7141d01ae08b809f0d3a3c143de80e100d605a49de85ab074e120c15993eb1e71018e221869d0d321ef449d81e900c608020a2c02b07d9047e19881168113022477a41178002045c227411d815a126208bc69d05e1029e361830f014e448a03fc07f035211ac2378ada8203072c1c040e983ca0f4a054c0a901d103f603480fd0db2074c2218101081503f6015811681d310ec1f8803d0ad21f2c01283350921036e23b87870f0a036a065c43d00b6032a042c26901d2152431c85450c66021207ac7c30f6903ce11386fe81af0a2c3c540cb89222dcc2e482288163189c36c806f0e8e5a0412187a5297902166c782c480df0fd424c405f844e02ac01c405787ae112407e4055ad46262404b402f887609dc12b830c804b0094b0393f704b90096012805f026e015c2ca93f7087620943538edd0b4e11943e286d50db20084100826709f200bc0a48357060e1224002871e805f01bc1bd80a508b9009602f813700ae162c2ca93f703920094421808514360154008804100e211943e286d50db2075450b83b704f200d418981cf01ea08bc0174055804a560402b81c9004a050c0ba807500aa0164042805f026e01c496d89f2810b00f40b98142804b017c042802500e1021602b859500be04c419c823900ce04dc2c580b106e20214065802300e211943e286d503aa0edc0798d38810b021415086808163017c0988067087601b43608239026e07240c581dd0e8602169a2807080bf015c2c5859527ee072421d819900be06cc02a83370276133c1de810f030a061c301958500ea0b9404280b101ae0474156811f073e2a1208fc075292e06dc3c787df0529047669595710f4210ec14a802b0d2a1a6c72f897706320a0206bd571006a59340b3809701ae00ac05296a281af124c44f968124aa28da058c43b056a0512042c0850392017c0d9813b0876015430182e500ae061c2c581990b2a56140c293f7016201bc0b380348163017c02a81c9036604ec087807500ae061c21d84cf066e0ef40d69497036e340412887850de256fc04681b8810b015c02f81b300aa10ec26785951e71017e02f81c900ae035c1a5813b0b1616540cc8157010a02c40dd80350c5603ce2ae846508aa0edc65c883b057a29fa058c05701ae0d2c0e480850332162c2ca8157012b0edc79c408580ae035c04a81c9069604ec08d843b005a017c058808527b24fac43840b180be015c2c5853d0392035c1a5813b023610ec04a802d27ee1aac12b822300be015c2c5853d012a10ec0e480d7069604ec35581ab1ac24fdc2329486812b015c02f81c901ae0d2c09d811f03564fdc009806d007a358405880f31832119433a809511e503ce2e4849325b64fac11d8289290102c603682b680bf015c2c58199004a017c036854b057d017e01281c900ae035c1a5858b0b2a06640ab80b1280a26343c48edb08a2017c31540b180ae035c21d93f7004a172407980050b16066413c80b081e7015c0e480d7069604ec08d843b005a009407980a9010a0982079c0570b92072406b834b027606ac0cc858b27ee10ec6b080f3087a09e412783450d5503ce02b80d70696162c2ca81990392055c1db80250276047c14080f3081a25dc52c82ac81e7015c06b834b039204ec0d58d61004a4fdc21d80f3290e1aaa079c02500ae035c1a5858b0b2a06640e48157076e04ec08f85c929563b6c3bf881b19cd035e21d8011003604740bd881280af07242e885cf0f1203cc19b80d700b6047402b845302960a6206bc1c90b9e03cc19b85d10f121e149fb843b03960d2c09d80d7023e046c9c8803d08da00b422980a9010a53dc2fa87b0869710ec087812d04390cde0e4843b03660154061867081e7072452d8137066e06b40c6807101e50cde09881c905e6052c14c8336867310ec036806704390cde09896b5039217443c485cf08a60cd40368002866b10ec222805b04390c362b480de8607124ca1b8ce681630f2c058840b0672114a0ccc58b0b2a10ec0e481210dfe042c087819900aa)))) (q (q (ReplayFast.packedGroup 6 0x1a1c0c8414781f6038408781c902de02b40a1412d81c2563a02fc137029203ec070810b0392563c09680fb06e2042c14a81b70462017a096c25b032d03ee16c80e1826e060c39280e080bf042c9d6805f25dd038608880310306042c0878025087601cc033812d0696051c3bc80e101f610ec3bc83d108761de4248832881f701cc033843b025a051c15640e1825a03ec0d581e509360ab40e9804d03b2077465c81df0a5603820efc2bd15b50776294852515e5076647e88a883a758f414089a702a614940e982bd296222ac4458d272d3e15d427541ab85960134044963d02a60af411a418383b210ec085818300ce29320c1c1ab021607240cb81dd030607240d981d905c2090414a41dd835603c20c1c1d9006206ac087802b0216072421d81830c2a0a240ee8a3d01bd077613b966c83b300c401586a6835706b40d5833883af1afc32441d38f721eaa0dec46b050500a62fc81bc802b00a400a4181865606020e8c40b09b103761ed80dc837f1a7c15741bd8bd219f20d3c9b1034e27d20ddc78503d10276b568a5d013a28920d0ca7d06c9062e4f781ec82eb0ca415641638f525aba0a9ccb12cb205da08ec1bf0386286208dcf4304f90426155830901bd03e62ba93f481e7347c6938571164d031e13e8034807700ec504408f8e1e195435d402d8ef200b404792ca8033031c224801907ad023e04780de806736cc01992e081df000462740d982ee315c49480ee81af1f5401a405180a20ab2050c30b0141032e21d819f007a204a05bc7c9072902c60d08b1a811b18540c5405f8f0e1e3c3cb949702a5014616c805100be1afc038405f80a204dc16c80ad00060a9c340824704aa0a240388a9d0056003428b88e10149014616c80ad01f20b6405686232b8e1afc16c80ad05a2188c006879725de000ca1b86e700a2058c5e582d517ba0fbcaf940518d7e0b6405682d10c46000c65386bf05b202b4a42404d80be2f44028805f009a1e2c844805f009a078c35280350d0a4ca202fc1e3009a017c03b915b03b20144366802b0db61b5490a82d904f647f41f8863311725aa41698175011901de02080b680bf017c8ad91a3009a0b8c16c8245005607fc4048815037a566a02fc04d03c62b02028c04d00a235a48ad4051809a077c16c80510236087c00085c680a3481c0268937084e5224844404d806a02c48ad804d2112193c21084272402481c09d91fd00a21b34015827b2429013602f829323ea0a2c8e180b122b6078c02880ad0f96543460f86cd0d2a00ac1138077009a480490a87f101b219fc13d810904a647f490691e30c66257a02fc29300bd02c6028802b015a0a441428e5f21124d1401a82ad0c9e10844bb811b01964802028c11d03760f6c08d8493006a01444bb805b087a4804210908905220134079940080a304740f181bb07b600d41d183a1073e046c249826f0ca202c48d191fd00a21884a1b830311de0afc120915b0a5e390c06b94c90b26193a08dd20702361daa0ddc035023a078c05681bb2112193c2138421240e480424985cb0b923d0c21f881f08821ccc3b693f70b261dd476d827105360d546c58b5323ea0d746ce41bb815a09bc148828b22b6470c41082ad10120a5c69292bf11ba54c4900411d823a481c05684708237481c015811b234606ec10f824122b607fc4048815037a566c015811b240e06ec10f91a30482456c0ff8809102a06f405681d123fa189c43f8471005603d4b4041d187ba0ab20ded1a3052e50dca7495a523f906ee16c8003015a0afca4986752bfe4a7208dc23d0c52046a06dc58701b506e62f985eb0315059e09082fc81d31114074416582ca30040b38c28835307ec617857f182d069e4e889ae83430bd41b04199ac0e2f420b1c9b5064a058a0c5c02b0cd9061ea49868a824b112c9658259024a1de2010c02b004103e608380f905550086205818b0d7e57ac3e0843b0042261c198818683171f0421d85f30bd222c20bec43b2bd61f0417f8021116105ce3b292ed043231d43e683ad07c5058e5218aa7063e2a4209dc3f10195046e2c682d881b3110c08d893b05b2058c30a823d027600ac7bf82a701b1058e01a811b02c605cc8764163823635a487a81630d9a046c00081d7006a110c16c90cd048a09ec02c90e92d5222e4622844521d6108482581cb0165058e01a84430236252c353878b0062412c210842921d643cc154877521d2439c1f0816282e7109c20e904b291243aa08dc11b015a05cc10f862302fa1b6409d90ed006a0ab42138107007a412a0bec18b05821cfa0b9c17d21da02b40cc8173047a00d420e82ad21d602f605e8c2282e702b40be90ed03322fac0b989ae82fb02b430a86d9092619440569437055a04ee0cc90ed016243a41ef90f0823743d40d090e907c202b40d3818b039a0ab409d82d1023610ec033806d0ad21814951817c834f068487490f5015a1b3413d82ad034e43320d0c1a1015a10ec02d957529ee000c09086ff00da06a40c580b90d3a0ab423380c9282e0a2410e891f21cd06a60d490f4834343d405681a121d218cc0018245050a119c15681a987d643c20d0c61b0bea17a487a80ad0342433411783e104f600ec30886470d9a43b4264889f0316124c56a86ff039a1efc39986c504fd068687a80ad1cbe0a142ec81ee830310ec2f485f30301) (ReplayFast.packedGroup 6 0x1ac03886d500ae1a54015817d00d601c436d806b00ae1a7401a800b063a05dc68d8d5714fe2cb43d9811d0b0a026415e854127a651540418d0a80e3015c056806b0d3a0c7423285a5014e01fc3a2405780e2000403580570016027c62940718886000419f405780d6110c01580712ce6209418b8381063a000401a8057013629446438c7d0fd631aa038c00b088601c403a831708aa000419880d880eb0cac0054071888601ac18b8381005603bc4cc923907d648d202ec2390015015eaba80a4805317d410680288017002c54e82d88017002c03886a70017015c02e800b0f8a0094256939280af023c21d82dd00ba00ac00286d500161f1434a80570f1e59cc34e8075039a00941a3837d0bfe056c0bc802104220cca047c43b05ba017401580050daa002c3e2869500ae59cc144869d00ea4d1401283470bfe2014179405d80560b64047800b0f8a0b7434a80050daa123406881af00ea002cac085db0bfe210c0988139052a4e4c02e80df069a2a82047c2d9000a0b6434e807500161234068800d03f2055c005848d0d2a5604163800d0daa1a7414a808f02fa00d44858096811f01d409881370d2a1a7416e800b0f8a10ec0728237019e1abc199808f0f4a1162068c0250015033e34682b9063501d60cc800b8016043a028c05b0311002e16c8051015a0b7434a80750016124436d80cf001a06bc3c780d1066604e400182b70192061408440d185ba1a540d7878f026e1a7407e832f2556085c0bd80d105d2316c223930706f9033e09b8069019e01d436d82dd08761a54056800b0666213c34684910bfe210c09c8c5b02220b0c3ce92c882231b6c0b98869056d033e09b80a709ee2ee203ac00500a300ac03882ba800b01d418e869d015a382c232836d019e069c5f5801f17b22fcc02888a1000a4fd2067c0ad0bfe01d434d8b230d2a10ec00685db00b2033c7a580350d6208bc09140cf86da23340b48cc1055a524c6928af103b612e451340758d361a540568e0b10d611941b68051001a17dc72f8059019e067403a852d007e0e54228405188ca2fac156805100061afca4996930bb64b2465f8e0e821748e48b2827b2441034635e869b0d2a10ec19780fd0d6e00846bd81f302f60ba4983954c80af213c06880e68013072496886851352002402b4105835a515a07ad32b020a045407680e8819f35ec95594010b2e4bb2063c02b009502f601780ce810300bc063406f832a4cec6d9892c809700f40cc810b048601bc0258615047a0442037c6150686583a025c03d0332042c12182410c2a10ec03786970f7e0b240258a1d0c4a020413585d10b9a04f40d2822b092501be05e803d0332042c121861505d6227c1e58f4303720734a5e87a501ea10ecb2d95f50926114c0d68395016e13b201ec06f007a042c11e80bd015e56e4b3640bd821608f401882eb0d4e1cacb36406f821602f4331823d00de04467bf887a80df042c05e8663048608f421d806f0e561564175406f8876042c12180bd0cd6198c088811b00de00d455182ad023e3364a648e0f0a4a147c6738a6b00da019c35582d7024a17f208fc65d0cc619ac121824108761eec3ba81bf00da1ed414a85d30de60d24268818682371a142ac8f428223042c05e866300de090c01a843b023609f43dd8685009502f6037810b047a00d4040827d264202b405e8cf115460ab429588fe81032f44040410b85ce042c087c07111e5042e33a896905d636143dd870f0e7100160028988820f0d644c49447010503ee1aa89530aa9018646c89130315007e00f803100c1036e017945c80c3007c0308025035101860308579177e009400f4061803e009400f855d02ca2914617847309ae30cc6178be9148a10ec1fc83af06b20af45d586bf00c2211c16c831d27b202ac13a406180c230941fc852101fa05da00fc107003e0ecc06d8b130ada03ec58540db820e007c2c2856f01b630a2083c01f0ad62c1c2c28c1c81b7007c1d980db01f7285458080e505aa2c3a06dc01f076616145228be901ca0b54619401f85b2036c00f8be3147e1a7416a8c2a81b715749ca401f90a6220c2bd85b90aba285423980db02ee0384173801f1605038634e82d8803f007c32086752cdd036e27784b508761d3c0fe87970e1e06fc16c401f803e10ec390852b184237ec06d883510524f0461787190e0a0b6206dc01f0e4230842ae80610062059200fc55d2c36007c01281770a46036c01a856f0ada2c4a06dc0e101f6161460080db17fd03ee58480db1615038661480db1849032e2f685fb0bea577416d40638876018a063c1c9273e032a030c14b02cd017e0bb811f02e2149c697402f81f602b40e4810f01c2051c07d8111005e031c35f8106805f03ec0e4810f0216038402f802f026e01840d682770bca0b34112411181c2042c0878a87021e00bc0708111025a0a7c083412d805e03ec030c8e3025a0a5407081c902da01840b0411181f600bc4718147025a038408881c9018e0a540b68783133d031e144816e805f038408781c9018e00bc0b68142805f00bc070810b021e05ac23a82be82d700bc063810f0216075c096805f01f6038408781c9028617fc0b5954c818f02b407d402f828e03ec085810f004a07240c1802f04ae05ac0a580ad138650dc20a8497018d060e07d8289028e03ec0e4816f8516)) (q (ReplayFast.packedGroup 6 0xee003828f048a0012009c007005600ec9a88012807700ac01d404f800e00ac12240278a12142c015843b000e18cc03296a90d7a09ac013833b0201009e003869b008a1a5401340498d7a10ec36d814f01ee1abc1104045800e09141448a6880431e440dd401d8d6a03ea00ac25d08e10026003839b055a005416c843b00124b6c9a281b3018a091c12a801d004200342678516804300ac1cd401d873600540704009873600540048843003900261cd82ad0d7e005416c802b0d3a00840fb843b0f8a59cc01286950d3600d4b548903008a1eb44648009009a2a5c6d48d9b168e367c6b68dbf023203940a08da0808b0844556400987360054464804f008a2aec50f80091561011616781c302ee243c5f88301072d0076156839b0042005416c843b008a0124464804d003a32fc16785c4803b4aac00e404f873600545e382cf151901261cd801505b200ac00284550d7e1a74010843b129e083c01f8041036a0e549f594170006091c3b289f9059e17143f840458056001422a86bf0d3a008421d8bd91b4e36a46d180451ada253c107803f036a0e545a39417158635fa022c2f906464aac026963b003b26e406582130d5d005607782ad0d7e00ac00a96732d2610ec34e800700fa359c4f08057006a014c012806d03ea0df40578054802b0ab4003807d005610ec35f869d1ace278402b8a79006a1a6c34a8053009e01b42b481e7003a34bc00a80450f0e281c089804903e221a469284f5096d015e01a82ad0106511c36d837100f1013e53c84731a5d00564f0843b131229e40228015009e035c68a404f9b5238243ff8846808b26244f080451b5238246fa8527108d005600a824c808b27840228df301f2369a022c5c31a55010e021880f02ba1f6a021cb471672287c1908074807b1d34030403b800e234a008c40b0022068201cc193025259b201bc37d03260292016c4930037124436d9392803304cc01f813708760b942208248802f04cc421802f08f6554409b8471007a12640e84013848a0b62008c9450219002e06084cd01da029a004c3012bc9001e00380110681001e008800700622094004844300d61afc015805d268a0aac343963304420ca407740099a4a1a1c008800700620884005804f08860024003401180160cc40088007015a040c005823f002201ac056800b000e005c3e2852d003200d43c4802b00261a5401886cd063a0ca401d82ad052e5a7408381230d6229bc3fd93f51a5d0066009806b000e02b4018800b00561b3414882930652042c08382ac802f50140244013802201ac056802b084602b400880070016004c14582892ae204dc1888038802700440358007015a10ec0058467004a00bc0e48067092201b409886c100c60ce40c68035055a2014045803700be383a008c007005e004c0038019002202a400c801300221114003800b10da0ce2009c0ad0526006a008c0070876004400b81a3273e15a2008c06b0d2a001c35e81050022004c0558920802f01ac34a80070d7a04146b082dd015a01ac34a843b00321b6c13280070d7a0414005802b2ce6087c148828b01fa036c2838d2502b210ec0218779005a132415686f9039e005ca82402d81aa141c16582ad039e03fca82401980d600ac056802d051634940ba8007015a00b4055829300d6002c0158e0b2ce600c421d805b0d82036c00c813105da0114357401b805a001c018806b0036002c36d82dd0d2a0a24692835908aa00acb3986bd08760c74034832b017a166c04282cb02ee283c01a8a41017e092a00dc06b0992002c003801b005a1a54147802f005659cc018843b043e0cc40e483f900da04c40f0821d0dca0a1c283877909661be401a8801002e2812022c4b1117e144a016c06b005a002c01585352ce6001c02280570792006600c813106710116003806b008a00ac0ba405780d610ec3578007005e1a5416e801b0062002c1eb88a502420ce413188850b3612e476a4045808a00260049492805b001c016941b02be03240a4821a805b01ac35e800b005614d400d8007006210ec02b81370656072403680eb026200b4a8b819512f6025202bc6870d2256f4304401b803a006c21d824d0015001e09b80068093124417d4007800e01c403580570d3a02b4005831d009200dc27b4049809201e601588e7055a05340978d2f1a2a06f49fa4075968e2d5c23993f4800f001c198800a800f01c400384f6809f0824a1b40078016015c038806b0db61a7436a813900ce01b4015817f047208fc003855d0992087c024804f0106014c611860506fa064c06a808729de2d32027c05700e201ac36d869d0daa08dc098800b00ce08e411f800709e6126c19584130d2a0b7421d802b063a05dc12587a7009e0bcc03a835905120df443783570e821d9c47488eb10c2212c079811d11c901d614a83bd01a611142bb404f80f623d46e7400780160cac03586db0d3a1b5420980ad04de00ac14882930516408409c84f3046e1324003804f128e0b0c344824f03261be4316407180d6015c34e80710db61b5403a80a70b4a01fc1db81cd2042001c0a7807880ff002c02b807100ea01fc195806b0d3a1b5436d80ad0d2a0b7421d802b0b4a168c1db96730a8e1514024814f038e039c13482f30cee01e4523808306fa064c052805480ff01ac02b80710daa1a54015817c80eb) (q (ReplayFast.packedGroup 6 0xd40008c59001e1ed458a89f12d5a59040e0857b094a295200ac2d90027004c00380c70815004e0568003002619d4001849906da0022009c015015a000c00380130bd2185430c869f0016598c24c805900120ca406e940114d234cc00c828903260282009c0ad000e006c00a80ad0006126400480c700da0ca4b54940100ca18cc7d88a69002e1bd4029868709f212f400940178d9258ba00ac0ad0012007c0568003002a12641b64015815a000c24c8015000e02b400f800b041606040368d67015a001c19483d712a21f4c00e8016802b001c056801f1ace000c34f8015093229f4678401f815a000c04681810ce9007605680032d5213f44af84990821006e063800b8016091200cc43b0041004621d8010802f10ec019401388760dca005c00b001b000cb36400b800e002c1ca8e5f040a0a92005d57d2af6003472f869d002e07ac34e800a801b04dc017800d2682102c066400d826e185c0508e5f0c2e0034017804103f207ac0018038802301b40e680670491003e00190b7001e419c02590bb07d6191c26e90bc801f185c85d800f07d642da007c0110c2e003c41c8008801f185c1ed8ab30651002e0238a8f050a28d4b3640058d4e000e005800508aa000c01583f68017001422a800e800b006c002848b002600c421d800705fe1a743498699091a1b6c35e800312060064073820104d60e9c3a5874f001604d40d880b1059648fa00cc0130d3a0b6400986930d3210ec346878f00361b6c002848b0db2001c34e80e31ad2066a009c0050d7a000c0098453018606b400d848b091a1b6421d800705ee0cdc19d80b70f9609cc205803505962e8a009c00500361b6c35e80030876001c3428013003e088417f869b003a00d4014890300ce00641cf82811cd6028c27982370ff9007e002801b000e122c36c8003003d004e002801b09161b6400180070026007e4bb80088027001c002801b002602ec17f8441003e07244e4401f80261a1400d86db000610ec002848b0d7a088434d8903000e0bfc24686d9003a00d40118cbf003e02d44ad4023801a08b472f81ce803b001400d848b0011004e342801b0db6000c21d800509161af4110869b120617fc20c800705fe110424686d901e20064017881f0aa2055402c884f001a05dc65f801311c233bc026803512b6010a00dc02b00060fdc007401180e60022002c01105b201cc004801b0006001200dc3db0022000c36c801b0922045c0b18025000600d4000800712ee27341c884ad0149006e1ed801a8027007c01a40118006001c00886d90046004c4bb8013015a397c03480070d361a5402080270db200341488285051e124434e8003087600940168067003a00da016c69d0006080c4e98bc90a7e02640b140278876278a011c0ad001200d400886d90006001c4bb800705fe05dc00886d900461a7400382450e42009c02c80ad0922000c0168025006d00b605684910db61b5434a869b0d3a10ec041824b004a00a426d81530eb60af468f8d19067a2c9a013c721000e1b6c36a86950d3610ec013963c8053001c013c18102a1008e00380ad0022124436c800302ae00940098977039e058c1168a2d006a026457e4013815a0022008c0ad001f000c004800580560ca2001c0050006063a002c003000a00ac003800f27ce2bdc01f819f002214dc0668011001e4f9c01f88430172016c21d86990f7a1a4c119874f1ca207545134011800a001c001800f15ee4f9c01f819f0172016c015843b29ee17d43178825038a08cc1d38e51001602c4050400f8056001c00883d10d7a003c6d9871d00524bb400982b10091003ea00800e8027001c00883d10006001400386bd03d21ef40158e0b024e0cb421d80210199004600280030876003c319806528025aa47d88a690d7a0324343826d04421824a0d80910d7a10ec136822103d200ac7059673000e04840108a731a861062007c02b000e234c001c005005610ec003869d0d3602b434a82ff0006087c00985351c16003c12289e308ca0204142829100b6008c1eb85f50d7200444f640238102119421d89e30d9a04845138a73007a01bc1a88193246e0224261400f8056000c0098e0b0d2a02b434d843b000e18cc03294012d521abc35e806d001e289c25e86f4801f50e4095800f25d9004e36d86d50d2a02b434d843b002618cc03294010d5e0b7c3778a2680271b6c36a8695015a1a6c21d805b05be1e3c00985f50dde24fa009c007000600ac122828508760a4403680ad004e1aac34a86d50d361b6c02d82df08ce278c34e800501020bfc3578023002604cc08980f4804710ec355805b0046217c1778093069e069422280e9072a1d74ab884af0519009e21e813b0059004e003839505220a1404080ad082e09240e684910eb227b40c989950df255bc2d08ba2800b00ac01d8013000a0b64009c073007600ac00980452802009c7059366808b004c0274021866e072a009c03b0172016c015843b0c320a3c03b80211c1608cc009882529ed00ee015803b00061b6c00383f1117253dc02882450ede0a3c412403b80061b6c36a802b007609ac07b83f10026397c01392ed008a0882009c01326cd00ee38c843b0e2a1abc16982210d0e001c015871d07e229a446940138026142436d80f700aa001c01582450c3204fa009c02b0076004a02ac0b904d5) (ReplayFast.packedGroup 2 0x31c00684430002001c0018005151e0bc412b800b053a0042002c4430012110c0018d2508ce124c19440018026063c00980050026000c018801508e212640a280b3006a0004004800f18b227c47db809c802b001c20587bb002a00c40098003000e18dc30a865d08e21264ae293210166)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34263 : (runProg 6 (evenMask 217) (s34263,get4 s34263 0) p34263).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1.H2 := by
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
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
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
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
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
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
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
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
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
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
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1261 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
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
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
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
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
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
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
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
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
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
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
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
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2471 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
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
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2520 := (m.upC 48 0 [52, 16] (by decide))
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
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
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
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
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
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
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
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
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
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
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
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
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
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3345 := (m.bitC 2 3 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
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
  have Z3463 := (m.bitC 14 2 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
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
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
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
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4277 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4280 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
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
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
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
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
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
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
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
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [22, 35, 44] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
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
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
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
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [30, 46] 1 0 (by decide))
  have Z5886 := (m.poolC false [17] [30, 46] 0 1 (by decide))
  have Z5935 := (m.poolC false [43] [30, 46] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6065 := (m.poolC false [5, 34] [30] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 39] [30] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6221 := (m.poolC false [17, 51] [30] 0 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6447 := (m.poolC false [24, 57] [46] 0 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6497 := (m.poolC false [29, 34] [30] 0 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6502 := (m.poolC false [29, 36] [30] 1 0 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6506 := (m.poolC false [29, 39] [30] 1 0 (by decide))
  have Z6508 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 45] [30] 1 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [39, 45] [30] 1 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6650 := (m.poolC false [39, 57] [30] 1 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6669 := (m.poolC false [40, 57] [30] 0 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [20, 36, 45] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [20, 40, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [24, 27, 40] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [24, 34, 43] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [24, 36, 45] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 40] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 40, 43] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  intro h24 h26 h34 h68 h72 h76 h88 h90 h96 h102 h108 h118 h122
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u34 := posOk (f:=f) (i:=34) ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mpr h34)
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u98 := (R u34 Z1712 34)
  have u49 := Z2507
  have u113 := Z2508
  have u54 := (R u118 Z2753 118)
  have u63 := Z3230
  have u127 := Z3231
  have u33 := (R u49 (R u34 (R u1 Z1669 1) 34) 49)
  have good : Claims4 f s34263 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3462,Z6632,(R u1 Z3 1)⟩,⟨Z940,Z4698,(R Z7662 u108 108),Z940⟩,⟨Z1885,(R Z5280 u102 102),Z1885,Z1885⟩,⟨(R u113 Z2537 113),Z5780,(R u113 Z2537 113),(R u113 Z2537 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3697,Z6968,(R u65 Z221 65)⟩,⟨Z1093,(R (R (R Z4820 u26 26) u72 72) u90 90),(R Z7834 u108 108),Z1093⟩,⟨Z2052,Z5378,Z2052,Z2052⟩,⟨(R u118 (R u113 Z2727 113) 118),Z6032,(R u118 (R u113 Z2727 113) 118),(R u118 (R u113 Z2727 113) 118)⟩⟩,⟨⟨(R Z481 u12 12),(R (R (R Z3996 u26 26) u72 72) u90 90),(R Z7123 u108 108),(R Z481 u12 12)⟩,⟨Z1366,(R Z5062 u96 96),Z1366,Z1366⟩,⟨Z2198,(R (R Z5519 u26 26) u90 90),Z2198,Z2198⟩,⟨(R Z2990 u26 26),Z6174,(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨Z713,(R (R (R Z4388 u26 26) u90 90) u102 102),(R Z7267 u108 108),Z713⟩,⟨(R (R Z1552 u90 90) u96 96),(R (R Z5194 u26 26) u90 90),(R (R Z1552 u90 90) u96 96),(R (R Z1552 u90 90) u96 96)⟩,⟨Z2366,(R (R Z5654 u96 96) u102 102),Z2366,Z2366⟩,⟨(R u63 Z3240 63),Z6416,(R u63 Z3240 63),(R u63 Z3240 63)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3522,(R Z6670 u122 122),(R u65 Z27 65)⟩,⟨(R u24 Z971 24),(R Z4761 u72 72),Z7698,(R u24 Z971 24)⟩,⟨(R u34 Z1931 34),Z5299,(R u34 Z1931 34),(R u34 Z1931 34)⟩,⟨(R u49 Z2610 49),(R Z5802 u102 102),(R u49 Z2610 49),(R u49 Z2610 49)⟩⟩,⟨⟨Z270,Z3739,Z7001,Z270⟩,⟨Z1171,(R (R Z4854 u72 72) u96 96),Z1171,Z1171⟩,⟨Z2090,Z5408,Z2090,Z2090⟩,⟨(R u118 (R Z2800 u102 102) 118),Z6068,(R u118 (R Z2800 u102 102) 118),(R u118 (R Z2800 u102 102) 118)⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),(R Z4048 u72 72),(R Z7162 u122 122),(R u79 (R u76 Z545 76) 79)⟩,⟨Z1401,(R Z5091 u96 96),Z1401,Z1401⟩,⟨Z2248,(R (R (R Z5538 u26 26) u90 90) u96 96),Z2248,Z2248⟩,⟨Z3071,Z6211,Z3071,Z3071⟩⟩,⟨⟨(R u79 Z742 79),Z4508,Z7332,(R u79 Z742 79)⟩,⟨(R u34 Z1724 34),Z5215,(R u34 Z1724 34),(R u34 Z1724 34)⟩,⟨(R Z2398 u102 102),(R Z5712 u96 96),(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨(R u127 Z3262 127),Z6464,(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3601,(R Z6700 u122 122),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u68 Z1012 68),(R Z4781 u72 72),(R Z7724 u108 108),(R u68 Z1012 68)⟩,⟨Z2007,(R Z5318 u102 102),Z2007,Z2007⟩,⟨Z2664,Z5824,Z2664,Z2664⟩⟩,⟨⟨(R u79 Z340 79),Z3799,(R Z7026 u122 122),(R u79 Z340 79)⟩,⟨(R u24 Z1192 24),(R (R Z4870 u72 72) u102 102),(R u24 Z1192 24),(R u24 Z1192 24)⟩,⟨Z2131,(R (R Z5429 u26 26) u90 90),Z2131,Z2131⟩,⟨(R u127 Z2846 127),(R Z6098 u122 122),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u15 Z622 15),(R Z4210 u96 96),Z7191,(R u15 Z622 15)⟩,⟨Z1480,Z5134,Z1480,Z1480⟩,⟨Z2319,(R (R (R Z5556 u26 26) u90 90) u102 102),Z2319,Z2319⟩,⟨Z3124,Z6236,Z3124,Z3124⟩⟩,⟨⟨(R u15 Z762 15),(R Z4592 u102 102),Z7423,(R u15 Z762 15)⟩,⟨Z1797,(R (R Z5232 u26 26) u90 90),Z1797,Z1797⟩,⟨Z2476,(R Z5733 u96 96),Z2476,Z2476⟩,⟨(R u127 Z3295 127),(R Z6514 u108 108),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3658,Z6906,(R u65 Z128 65)⟩,⟨Z1064,(R (R (R Z4799 u26 26) u72 72) u90 90),Z7799,Z1064⟩,⟨Z2036,(R Z5343 u102 102),Z2036,Z2036⟩,⟨Z2687,Z5848,Z2687,Z2687⟩⟩,⟨⟨(R u1 Z424 1),Z3873,(R Z7067 u122 122),(R u1 Z424 1)⟩,⟨(R Z1259 u26 26),(R Z4889 u72 72),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2152,(R Z5473 u102 102),Z2152,Z2152⟩,⟨(R u49 Z2920 49),Z6139,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨Z689,Z4308,Z7239,Z689⟩,⟨Z1508,(R Z5160 u102 102),Z1508,Z1508⟩,⟨Z2350,(R (R Z5579 u26 26) u90 90),Z2350,Z2350⟩,⟨Z3196,Z6298,Z3196,Z3196⟩⟩,⟨⟨(R Z886 u26 26),Z4648,Z7572,(R Z886 u26 26)⟩,⟨(R u34 Z1821 34),(R Z5262 u96 96),(R u34 Z1821 34),(R u34 Z1821 34)⟩,⟨(R u49 Z2518 49),(R Z5757 u102 102),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3376,(R Z6599 u122 122),Z3376,Z3376⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3488,Z6642,(R u1 Z8 1)⟩,⟨Z950,Z4712,Z7670,Z950⟩,⟨(R Z1896 u33 33),(R Z5284 u102 102),(R Z1896 u33 33),(R Z1896 u33 33)⟩,⟨(R u49 Z2543 49),Z5788,(R u49 Z2543 49),(R u49 Z2543 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3706,(R Z6977 u108 108),(R u65 Z232 65)⟩,⟨(R u118 Z1111 118),(R (R (R Z4825 u26 26) u72 72) u90 90),(R (R Z7845 u108 108) u122 122),(R u118 Z1111 118)⟩,⟨Z2061,(R Z5382 u102 102),Z2061,Z2061⟩,⟨(R u113 Z2738 113),Z6038,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R (R Z485 u12 12) u26 26),(R (R Z4016 u72 72) u102 102),(R Z7140 u108 108),(R (R Z485 u12 12) u26 26)⟩,⟨Z1375,Z5067,Z1375,Z1375⟩,⟨Z2229,(R (R (R Z5523 u26 26) u90 90) u102 102),Z2229,Z2229⟩,⟨(R u63 Z3025 63),Z6186,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z717,(R (R Z4404 u26 26) u90 90),(R Z7277 u122 122),Z717⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5198,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2377,(R Z5661 u96 96),Z2377,Z2377⟩,⟨(R u127 Z3250 127),(R Z6430 u108 108),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3547,(R Z6675 u108 108),(R u65 Z31 65)⟩,⟨(R u24 Z977 24),(R Z4768 u72 72),(R Z7704 u122 122),(R u24 Z977 24)⟩,⟨(R u34 Z1942 34),Z5306,(R u34 Z1942 34),(R u34 Z1942 34)⟩,⟨(R u113 Z2624 113),(R Z5807 u102 102),(R u113 Z2624 113),(R u113 Z2624 113)⟩⟩,⟨⟨Z281,Z3759,Z7006,Z281⟩,⟨(R Z1179 u88 88),(R (R Z4858 u72 72) u96 96),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R Z2107 u33 33),Z5414,(R Z2107 u33 33),(R Z2107 u33 33)⟩,⟨(R u118 (R Z2804 u102 102) 118),Z6078,(R u118 (R Z2804 u102 102) 118),(R u118 (R Z2804 u102 102) 118)⟩⟩,⟨⟨(R u79 Z556 79),Z4152,(R Z7169 u122 122),(R u79 Z556 79)⟩,⟨(R (R Z1418 u12 12) u26 26),(R (R Z5105 u26 26) u90 90),(R (R Z1418 u12 12) u26 26),(R (R Z1418 u12 12) u26 26)⟩,⟨Z2256,(R (R (R Z5542 u26 26) u90 90) u102 102),Z2256,Z2256⟩,⟨Z3091,(R Z6216 u108 108),Z3091,Z3091⟩⟩,⟨⟨(R u79 Z746 79),(R Z4544 u96 96),(R Z7348 u108 108),(R u79 Z746 79)⟩,⟨(R u34 (R Z1735 u33 33) 34),Z5220,(R u34 (R Z1735 u33 33) 34),(R u34 (R Z1735 u33 33) 34)⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z5716 u96 96),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u63 Z3266 63),(R Z6476 u108 108),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩,⟨⟨⟨Z88,Z3618,Z6884,Z88⟩,⟨Z1025,(R (R (R Z4785 u26 26) u72 72) u90 90),(R Z7731 u122 122),Z1025⟩,⟨Z2016,(R (R Z5327 u26 26) u90 90),Z2016,Z2016⟩,⟨Z2668,Z5828,Z2668,Z2668⟩⟩,⟨⟨(R u79 Z346 79),Z3829,Z7031,(R u79 Z346 79)⟩,⟨(R u24 Z1196 24),(R (R Z4874 u72 72) u102 102),(R u24 Z1196 24),(R u24 Z1196 24)⟩,⟨Z2136,(R Z5454 u96 96),Z2136,Z2136⟩,⟨(R u127 Z2852 127),Z6103,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u79 Z647 79),Z4228,Z7199,(R u79 Z647 79)⟩,⟨Z1490,(R (R Z5139 u96 96) u102 102),Z1490,Z1490⟩,⟨Z2329,(R (R Z5561 u26 26) u90 90),Z2329,Z2329⟩,⟨(R u63 Z3140 63),Z6248,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u79 (R u76 Z785 76) 79),(R Z4604 u102 102),Z7437,(R u79 (R u76 Z785 76) 79)⟩,⟨Z1808,(R Z5238 u102 102),Z1808,Z1808⟩,⟨Z2494,(R Z5738 u96 96),Z2494,Z2494⟩,⟨Z3317,Z6524,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u76 (R u68 Z176 68) 76),Z3668,Z6911,(R u76 (R u68 Z176 68) 76)⟩,⟨Z1072,(R Z4806 u72 72),(R Z7807 u122 122),Z1072⟩,⟨Z2040,Z5359,Z2040,Z2040⟩,⟨Z2692,Z5854,Z2692,Z2692⟩⟩,⟨⟨(R u65 Z437 65),Z3878,Z7109,(R u65 Z437 65)⟩,⟨Z1274,(R Z4893 u72 72),Z1274,Z1274⟩,⟨(R u34 Z2156 34),Z5496,(R u34 Z2156 34),(R u34 Z2156 34)⟩,⟨(R u49 Z2932 49),Z6147,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z695,Z4332,(R Z7243 u108 108),Z695⟩,⟨Z1515,Z5170,Z1515,Z1515⟩,⟨Z2354,(R (R Z5586 u26 26) u90 90),Z2354,Z2354⟩,⟨(R Z3202 u54 54),Z6316,(R Z3202 u54 54),(R Z3202 u54 54)⟩⟩,⟨⟨Z902,Z4660,(R Z7600 u108 108),Z902⟩,⟨(R u34 Z1830 34),(R Z5267 u96 96),(R u34 Z1830 34),(R u34 Z1830 34)⟩,⟨(R u113 Z2525 113),Z5764,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3395,Z6608,Z3395,Z3395⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3495,(R Z6654 u108 108),(R u65 Z19 65)⟩,⟨Z961,Z4726,(R Z7677 u122 122),Z961⟩,⟨Z1913,Z5289,Z1913,Z1913⟩,⟨(R u49 Z2550 49),(R Z5792 u102 102),(R u49 Z2550 49),(R u49 Z2550 49)⟩⟩,⟨⟨(R u65 Z239 65),Z3721,Z6983,(R u65 Z239 65)⟩,⟨(R u118 Z1121 118),(R Z4836 u72 72),(R u118 Z1121 118),(R u118 Z1121 118)⟩,⟨(R (R Z2078 u72 72) u102 102),(R Z5386 u102 102),(R (R Z2078 u72 72) u102 102),(R (R Z2078 u72 72) u102 102)⟩,⟨(R u113 Z2745 113),Z6050,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u76 Z498 76),(R Z4028 u72 72),(R Z7147 u108 108),(R u76 Z498 76)⟩,⟨Z1387,Z5071,Z1387,Z1387⟩,⟨(R Z2237 u108 108),(R (R Z5530 u26 26) u90 90),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u127 Z3050 127),Z6198,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z721,(R (R Z4420 u26 26) u90 90),(R Z7283 u108 108),Z721⟩,⟨(R u24 Z1617 24),Z5205,(R u24 Z1617 24),(R u24 Z1617 24)⟩,⟨Z2384,Z5694,Z2384,Z2384⟩,⟨(R u127 Z3254 127),Z6438,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3560,(R Z6680 u108 108),(R u1 Z40 1)⟩,⟨Z985,(R (R Z4773 u72 72) u96 96),Z7708,Z985⟩,⟨Z1981,Z5310,Z1981,Z1981⟩,⟨(R u113 Z2635 113),(R Z5811 u102 102),(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨(R (R Z296 u72 72) u102 102),Z3763,Z7012,(R (R Z296 u72 72) u102 102)⟩,⟨(R u24 Z1184 24),(R Z4862 u72 72),(R u24 Z1184 24),(R u24 Z1184 24)⟩,⟨Z2112,(R (R (R Z5420 u26 26) u90 90) u96 96),Z2112,Z2112⟩,⟨(R u63 Z2815 63),(R Z6083 u108 108),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u76 (R u68 Z599 68) 76),Z4172,Z7179,(R u76 (R u68 Z599 68) 76)⟩,⟨(R u76 Z1440 76),(R (R Z5112 u26 26) u90 90),(R u76 Z1440 76),(R u76 Z1440 76)⟩,⟨(R Z2268 u12 12),(R (R Z5548 u26 26) u90 90),(R Z2268 u12 12),(R Z2268 u12 12)⟩,⟨Z3106,Z6221,Z3106,Z3106⟩⟩,⟨⟨(R u79 Z750 79),Z4568,Z7374,(R u79 Z750 79)⟩,⟨Z1770,(R (R (R Z5224 u26 26) u90 90) u96 96),Z1770,Z1770⟩,⟨(R u127 (R u79 Z2437 79) 127),(R (R Z5722 u96 96) u102 102),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u63 Z3270 63),(R Z6490 u122 122),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3633,Z6895,(R u1 Z104 1)⟩,⟨Z1046,(R Z4789 u72 72),(R Z7777 u108 108),Z1046⟩,⟨Z2028,(R (R (R Z5331 u26 26) u90 90) u102 102),Z2028,Z2028⟩,⟨Z2672,Z5835,Z2672,Z2672⟩⟩,⟨⟨(R u24 Z369 24),Z3847,Z7046,(R u24 Z369 24)⟩,⟨(R u24 Z1200 24),(R Z4879 u72 72),(R u24 Z1200 24),(R u24 Z1200 24)⟩,⟨Z2143,(R Z5460 u96 96),Z2143,Z2143⟩,⟨(R Z2880 u54 54),Z6110,(R Z2880 u54 54),(R Z2880 u54 54)⟩⟩,⟨⟨(R u79 Z658 79),Z4250,(R Z7222 u108 108),(R u79 Z658 79)⟩,⟨Z1495,(R Z5148 u102 102),Z1495,Z1495⟩,⟨Z2341,(R (R Z5568 u26 26) u90 90),Z2341,Z2341⟩,⟨(R u127 Z3154 127),Z6272,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z4612 u102 102),(R Z7463 u108 108),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1812,(R Z5249 u102 102),Z1812,Z1812⟩,⟨(R Z2503 u108 108),(R Z5748 u96 96),(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨Z3321,Z6574,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u68 Z183 68),Z3683,(R Z6916 u122 122),(R u68 Z183 68)⟩,⟨(R u24 Z1077 24),(R Z4811 u72 72),Z7812,(R u24 Z1077 24)⟩,⟨Z2044,(R Z5366 u96 96),Z2044,Z2044⟩,⟨Z2696,Z5860,Z2696,Z2696⟩⟩,⟨⟨(R u65 Z447 65),Z3882,(R Z7113 u108 108),(R u65 Z447 65)⟩,⟨(R Z1283 u90 90),(R Z4898 u72 72),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨(R (R Z2184 u98 98) u108 108),Z5506,(R (R Z2184 u98 98) u108 108),(R (R Z2184 u98 98) u108 108)⟩,⟨(R u113 Z2956 113),Z6156,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z705,Z4354,Z7257,Z705⟩,⟨Z1534,Z5177,Z1534,Z1534⟩,⟨Z2358,(R Z5605 u96 96),Z2358,Z2358⟩,⟨(R u118 Z3217 118),Z6335,(R u118 Z3217 118),(R u118 Z3217 118)⟩⟩,⟨⟨Z913,Z4676,(R Z7623 u108 108),Z913⟩,⟨(R u68 Z1851 68),Z5271,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u113 Z2529 113),Z5771,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3417,Z6614,Z3417,Z3417⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3505,Z6660,(R u65 Z23 65)⟩,⟨Z966,(R (R (R Z4754 u26 26) u72 72) u90 90),Z7682,Z966⟩,⟨(R Z1922 u102 102),Z5295,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u118 (R u113 Z2574 113) 118),(R Z5796 u102 102),(R u118 (R u113 Z2574 113) 118),(R u118 (R u113 Z2574 113) 118)⟩⟩,⟨⟨Z262,Z3730,(R Z6987 u108 108),Z262⟩,⟨(R u24 Z1130 24),(R (R (R Z4850 u72 72) u96 96) u102 102),(R u24 Z1130 24),(R u24 Z1130 24)⟩,⟨(R (R Z2082 u72 72) u102 102),Z5398,(R (R Z2082 u72 72) u102 102),(R (R Z2082 u72 72) u102 102)⟩,⟨(R u118 Z2790 118),Z6056,(R u118 Z2790 118),(R u118 Z2790 118)⟩⟩,⟨⟨(R u15 Z531 15),(R Z4036 u72 72),Z7155,(R u15 Z531 15)⟩,⟨Z1392,Z5078,Z1392,Z1392⟩,⟨Z2243,(R (R (R Z5534 u26 26) u90 90) u96 96),Z2243,Z2243⟩,⟨(R u127 Z3061 127),Z6204,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u15 Z730 15),Z4488,(R Z7289 u122 122),(R u15 Z730 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5211 u96 96),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2393,(R (R Z5708 u96 96) u102 102),Z2393,Z2393⟩,⟨(R u127 Z3258 127),(R Z6448 u122 122),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z44 1) 34),Z3585,Z6690,(R u34 (R u1 Z44 1) 34)⟩,⟨(R u68 Z1004 68),(R Z4777 u72 72),Z7715,(R u68 Z1004 68)⟩,⟨Z2001,Z5314,Z2001,Z2001⟩,⟨Z2655,Z5817,Z2655,Z2655⟩⟩,⟨⟨Z300,Z3773,Z7018,Z300⟩,⟨(R u24 Z1188 24),(R Z4866 u72 72),(R u24 Z1188 24),(R u24 Z1188 24)⟩,⟨Z2121,(R (R Z5424 u26 26) u90 90),Z2121,Z2121⟩,⟨(R u127 Z2834 127),Z6088,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u76 (R u68 Z608 68) 76),Z4184,Z7184,(R u76 (R u68 Z608 68) 76)⟩,⟨Z1453,Z5117,Z1453,Z1453⟩,⟨Z2304,(R (R (R Z5552 u26 26) u90 90) u102 102),Z2304,Z2304⟩,⟨(R (R Z3120 u108 108) u122 122),(R Z6230 u122 122),(R (R Z3120 u108 108) u122 122),(R (R Z3120 u108 108) u122 122)⟩⟩,⟨⟨(R u79 Z755 79),Z4578,(R Z7388 u108 108),(R u79 Z755 79)⟩,⟨(R Z1786 u33 33),(R (R Z5228 u26 26) u90 90),(R Z1786 u33 33),(R Z1786 u33 33)⟩,⟨Z2454,(R Z5726 u96 96),Z2454,Z2454⟩,⟨(R u63 Z3274 63),Z6502,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3641,Z6901,(R u68 (R u65 Z117 65) 68)⟩,⟨Z1053,(R Z4795 u72 72),(R Z7787 u108 108),Z1053⟩,⟨Z2032,(R (R Z5337 u26 26) u90 90),Z2032,Z2032⟩,⟨Z2680,Z5840,Z2680,Z2680⟩⟩,⟨⟨(R u1 Z414 1),Z3860,(R Z7052 u122 122),(R u1 Z414 1)⟩,⟨(R u24 Z1205 24),(R Z4883 u72 72),(R u24 Z1205 24),(R u24 Z1205 24)⟩,⟨(R u34 Z2147 34),Z5466,(R u34 Z2147 34),(R u34 Z2147 34)⟩,⟨(R u118 Z2897 118),Z6122,(R u118 Z2897 118),(R u118 Z2897 118)⟩⟩,⟨⟨Z671,Z4298,Z7232,Z671⟩,⟨Z1500,Z5156,Z1500,Z1500⟩,⟨Z2345,(R (R Z5572 u26 26) u90 90),Z2345,Z2345⟩,⟨(R u127 Z3165 127),Z6282,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z4628,(R Z7479 u108 108),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1817,(R Z5258 u96 96),Z1817,Z1817⟩,⟨(R u49 Z2510 49),(R Z5753 u102 102),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3326,(R Z6584 u108 108),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3689,Z6937,(R u1 Z200 1)⟩,⟨Z1082,(R (R (R Z4816 u26 26) u72 72) u90 90),(R (R Z7826 u108 108) u122 122),Z1082⟩,⟨Z2048,(R Z5371 u96 96),Z2048,Z2048⟩,⟨Z2700,Z5886,Z2700,Z2700⟩⟩,⟨⟨Z455,(R Z3980 u72 72),Z7119,Z455⟩,⟨Z1341,Z5057,Z1341,Z1341⟩,⟨Z2189,(R (R (R Z5512 u26 26) u90 90) u102 102),Z2189,Z2189⟩,⟨Z2977,(R Z6167 u122 122),Z2977,Z2977⟩⟩,⟨⟨Z709,(R (R Z4376 u26 26) u90 90),Z7262,Z709⟩,⟨(R (R Z1547 u90 90) u96 96),Z5189,(R (R Z1547 u90 90) u96 96),(R (R Z1547 u90 90) u96 96)⟩,⟨Z2362,(R Z5621 u102 102),Z2362,Z2362⟩,⟨(R u63 Z3232 63),(R Z6346 u122 122),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z922,Z4684,(R Z7642 u122 122),Z922⟩,⟨Z1871,Z5276,Z1871,Z1871⟩,⟨(R u113 Z2533 113),Z5775,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3452,Z6620,Z3452,Z3452⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3463,(R Z6636 u108 108),(R u1 Z4 1)⟩,⟨Z941,Z4700,Z7663,Z941⟩,⟨(R Z1892 u33 33),(R Z5281 u102 102),(R Z1892 u33 33),(R Z1892 u33 33)⟩,⟨(R u113 Z2538 113),Z5783,(R u113 Z2538 113),(R u113 Z2538 113)⟩⟩,⟨⟨(R u65 Z225 65),Z3699,Z6971,(R u65 Z225 65)⟩,⟨Z1108,(R (R (R Z4822 u26 26) u72 72) u90 90),(R (R Z7836 u108 108) u122 122),Z1108⟩,⟨Z2053,Z5379,Z2053,Z2053⟩,⟨(R u118 (R u113 Z2731 113) 118),Z6034,(R u118 (R u113 Z2731 113) 118),(R u118 (R u113 Z2731 113) 118)⟩⟩,⟨⟨(R (R Z482 u12 12) u26 26),(R (R Z4006 u72 72) u96 96),Z7124,(R (R Z482 u12 12) u26 26)⟩,⟨Z1367,Z5063,Z1367,Z1367⟩,⟨Z2210,(R (R Z5520 u26 26) u90 90),Z2210,Z2210⟩,⟨(R Z2991 u26 26),Z6176,(R Z2991 u26 26),(R Z2991 u26 26)⟩⟩,⟨⟨Z714,(R (R Z4392 u26 26) u90 90),Z7269,Z714⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5195,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨Z2367,(R Z5656 u96 96),Z2367,Z2367⟩,⟨(R u63 Z3247 63),Z6420,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3524,(R Z6671 u122 122),(R u65 Z28 65)⟩,⟨Z972,(R Z4765 u72 72),Z7699,Z972⟩,⟨Z1933,Z5301,Z1933,Z1933⟩,⟨(R u113 Z2621 113),(R Z5803 u102 102),(R u113 Z2621 113),(R u113 Z2621 113)⟩⟩,⟨⟨Z271,Z3741,Z7002,Z271⟩,⟨Z1174,(R (R Z4855 u72 72) u96 96),Z1174,Z1174⟩,⟨Z2096,Z5411,Z2096,Z2096⟩,⟨(R u118 Z2801 118),Z6071,(R u118 Z2801 118),(R u118 Z2801 118)⟩⟩,⟨⟨(R u79 Z550 79),Z4124,(R Z7163 u108 108),(R u79 Z550 79)⟩,⟨Z1403,(R (R Z5102 u26 26) u90 90),Z1403,Z1403⟩,⟨Z2250,(R (R (R Z5539 u26 26) u90 90) u96 96),Z2250,Z2250⟩,⟨Z3085,Z6212,Z3085,Z3085⟩⟩,⟨⟨(R u79 Z743 79),(R Z4516 u96 96),(R Z7338 u108 108),(R u79 Z743 79)⟩,⟨(R u34 Z1725 34),Z5216,(R u34 Z1725 34),(R u34 Z1725 34)⟩,⟨(R Z2399 u102 102),(R Z5713 u96 96),(R Z2399 u102 102),(R Z2399 u102 102)⟩,⟨(R u127 Z3263 127),Z6466,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3613,(R Z6706 u122 122),(R u65 Z66 65)⟩,⟨(R u68 Z1016 68),(R Z4782 u72 72),(R (R Z7726 u108 108) u122 122),(R u68 Z1016 68)⟩,⟨Z2009,Z5323,Z2009,Z2009⟩,⟨Z2665,Z5825,Z2665,Z2665⟩⟩,⟨⟨(R u79 Z341 79),Z3800,(R Z7027 u108 108),(R u79 Z341 79)⟩,⟨(R u24 Z1193 24),(R (R Z4871 u72 72) u102 102),(R u24 Z1193 24),(R u24 Z1193 24)⟩,⟨Z2133,(R (R Z5430 u26 26) u90 90),Z2133,Z2133⟩,⟨(R u127 Z2847 127),(R Z6099 u122 122),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u15 Z634 15),(R Z4218 u102 102),Z7193,(R u15 Z634 15)⟩,⟨Z1481,Z5136,Z1481,Z1481⟩,⟨Z2326,(R (R (R Z5557 u26 26) u90 90) u102 102),Z2326,Z2326⟩,⟨(R u63 Z3127 63),Z6242,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u15 Z766 15),(R Z4596 u102 102),(R Z7429 u108 108),(R u15 Z766 15)⟩,⟨Z1798,(R (R Z5233 u26 26) u90 90),Z1798,Z1798⟩,⟨Z2477,(R Z5734 u96 96),Z2477,Z2477⟩,⟨(R u127 Z3296 127),(R Z6516 u108 108),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3661,Z6908,(R u65 Z129 65)⟩,⟨Z1069,(R (R Z4802 u72 72) u96 96),Z7800,Z1069⟩,⟨Z2037,Z5349,Z2037,Z2037⟩,⟨Z2688,Z5849,Z2688,Z2688⟩⟩,⟨⟨(R u1 Z426 1),Z3874,Z7071,(R u1 Z426 1)⟩,⟨(R Z1260 u26 26),(R Z4890 u72 72),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨(R u34 Z2153 34),(R Z5478 u102 102),(R u34 Z2153 34),(R u34 Z2153 34)⟩,⟨(R u49 Z2921 49),Z6140,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨Z690,(R (R Z4314 u26 26) u90 90),Z7240,Z690⟩,⟨Z1509,(R Z5161 u102 102),Z1509,Z1509⟩,⟨Z2351,(R (R Z5582 u26 26) u90 90),Z2351,Z2351⟩,⟨(R Z3198 u54 54),Z6300,(R Z3198 u54 54),(R Z3198 u54 54)⟩⟩,⟨⟨Z887,Z4652,(R Z7573 u108 108),Z887⟩,⟨Z1824,(R Z5264 u96 96),Z1824,Z1824⟩,⟨(R u49 Z2520 49),(R Z5758 u102 102),(R u49 Z2520 49),(R u49 Z2520 49)⟩,⟨Z3378,(R Z6600 u122 122),Z3378,Z3378⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3489,Z6644,(R u1 Z9 1)⟩,⟨Z951,Z4716,(R Z7672 u122 122),Z951⟩,⟨(R Z1897 u33 33),Z5285,(R Z1897 u33 33),(R Z1897 u33 33)⟩,⟨(R u49 (R u34 Z2544 34) 49),(R Z5789 u102 102),(R u49 (R u34 Z2544 34) 49),(R u49 (R u34 Z2544 34) 49)⟩⟩,⟨⟨(R u65 Z233 65),Z3710,Z6978,(R u65 Z233 65)⟩,⟨(R u118 Z1112 118),(R (R Z4827 u72 72) u96 96),(R (R Z7847 u108 108) u122 122),(R u118 Z1112 118)⟩,⟨Z2062,(R Z5383 u102 102),Z2062,Z2062⟩,⟨(R u113 Z2739 113),Z6040,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u76 Z486 76),(R Z4018 u72 72),(R Z7144 u122 122),(R u76 Z486 76)⟩,⟨Z1376,Z5068,Z1376,Z1376⟩,⟨Z2230,(R (R Z5525 u26 26) u90 90),Z2230,Z2230⟩,⟨(R u63 Z3037 63),Z6188,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z718,(R (R Z4408 u26 26) u90 90),(R Z7278 u108 108),Z718⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5199 u102 102),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2378,Z5665,Z2378,Z2378⟩,⟨(R u127 Z3251 127),(R Z6432 u108 108),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3553,(R Z6676 u108 108),(R u65 Z32 65)⟩,⟨Z979,(R Z4769 u72 72),Z7705,Z979⟩,⟨Z1977,Z5307,Z1977,Z1977⟩,⟨(R u113 Z2632 113),(R Z5808 u102 102),(R u113 Z2632 113),(R u113 Z2632 113)⟩⟩,⟨⟨Z290,Z3760,Z7009,Z290⟩,⟨(R Z1180 u88 88),(R (R Z4859 u72 72) u102 102),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R Z2108 u33 33),Z5415,(R Z2108 u33 33),(R Z2108 u33 33)⟩,⟨(R u118 (R Z2805 u102 102) 118),Z6079,(R u118 (R Z2805 u102 102) 118),(R u118 (R Z2805 u102 102) 118)⟩⟩,⟨⟨(R u79 Z557 79),(R Z4156 u102 102),(R Z7171 u122 122),(R u79 Z557 79)⟩,⟨(R u76 Z1428 76),(R (R (R Z5106 u26 26) u90 90) u102 102),(R u76 Z1428 76),(R u76 Z1428 76)⟩,⟨Z2259,(R (R Z5544 u26 26) u90 90),Z2259,Z2259⟩,⟨Z3092,Z6218,Z3092,Z3092⟩⟩,⟨⟨(R u79 Z747 79),(R Z4556 u102 102),Z7350,(R u79 Z747 79)⟩,⟨(R u34 (R Z1736 u33 33) 34),Z5221,(R u34 (R Z1736 u33 33) 34),(R u34 (R Z1736 u33 33) 34)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R (R Z5717 u96 96) u102 102),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 Z3267 63),Z6480,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3619,Z6889,(R u1 Z101 1)⟩,⟨Z1037,(R Z4786 u72 72),Z7769,Z1037⟩,⟨Z2024,(R (R Z5328 u26 26) u90 90),Z2024,Z2024⟩,⟨Z2669,Z5829,Z2669,Z2669⟩⟩,⟨⟨(R Z349 u72 72),Z3830,Z7037,(R Z349 u72 72)⟩,⟨(R u24 Z1197 24),(R Z4876 u72 72),(R u24 Z1197 24),(R u24 Z1197 24)⟩,⟨(R u34 Z2138 34),(R (R Z5455 u96 96) u102 102),(R u34 Z2138 34),(R u34 Z2138 34)⟩,⟨Z2855,Z6104,Z2855,Z2855⟩⟩,⟨⟨(R u79 Z648 79),Z4238,Z7216,(R u79 Z648 79)⟩,⟨Z1491,(R Z5141 u96 96),Z1491,Z1491⟩,⟨Z2330,(R (R Z5562 u26 26) u90 90),Z2330,Z2330⟩,⟨(R u127 Z3151 127),Z6250,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u79 Z788 79),(R Z4606 u102 102),(R Z7439 u108 108),(R u79 Z788 79)⟩,⟨Z1809,Z5244,Z1809,Z1809⟩,⟨Z2495,(R Z5740 u96 96),Z2495,Z2495⟩,⟨Z3318,(R Z6530 u122 122),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u68 Z177 68),Z3670,(R Z6912 u108 108),(R u68 Z177 68)⟩,⟨Z1074,(R Z4807 u72 72),(R Z7808 u108 108),Z1074⟩,⟨Z2041,(R Z5363 u96 96),Z2041,Z2041⟩,⟨Z2693,Z5857,Z2693,Z2693⟩⟩,⟨⟨(R u65 Z440 65),Z3879,Z7110,(R u65 Z440 65)⟩,⟨Z1277,(R Z4894 u72 72),Z1277,Z1277⟩,⟨Z2159,Z5502,Z2159,Z2159⟩,⟨(R u113 Z2952 113),Z6148,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z702,(R Z4336 u102 102),Z7244,Z702⟩,⟨Z1516,Z5173,Z1516,Z1516⟩,⟨Z2355,(R Z5589 u102 102),Z2355,Z2355⟩,⟨(R Z3203 u54 54),Z6320,(R Z3203 u54 54),(R Z3203 u54 54)⟩⟩,⟨⟨Z903,Z4664,(R Z7604 u122 122),Z903⟩,⟨(R u34 Z1832 34),(R Z5268 u102 102),(R u34 Z1832 34),(R u34 Z1832 34)⟩,⟨(R u113 Z2526 113),Z5768,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3397,(R Z6610 u108 108),Z3397,Z3397⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3496,(R Z6655 u108 108),(R u65 Z20 65)⟩,⟨Z962,Z4732,(R Z7678 u108 108),Z962⟩,⟨(R Z1918 u102 102),Z5292,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u49 (R u34 Z2551 34) 49),(R Z5793 u102 102),(R u49 (R u34 Z2551 34) 49),(R u49 (R u34 Z2551 34) 49)⟩⟩,⟨⟨Z244,Z3724,Z6984,Z244⟩,⟨(R u118 Z1122 118),(R (R Z4838 u72 72) u96 96),(R u118 Z1122 118),(R u118 Z1122 118)⟩,⟨(R (R Z2079 u72 72) u102 102),(R Z5388 u102 102),(R (R Z2079 u72 72) u102 102),(R (R Z2079 u72 72) u102 102)⟩,⟨(R u118 Z2781 118),Z6051,(R u118 Z2781 118),(R u118 Z2781 118)⟩⟩,⟨⟨(R u76 Z500 76),(R Z4030 u72 72),Z7149,(R u76 Z500 76)⟩,⟨Z1388,Z5072,Z1388,Z1388⟩,⟨(R Z2238 u108 108),(R (R Z5531 u26 26) u90 90),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u127 Z3051 127),Z6200,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z722,(R Z4436 u102 102),(R Z7284 u108 108),Z722⟩,⟨(R u24 Z1623 24),Z5206,(R u24 Z1623 24),(R u24 Z1623 24)⟩,⟨Z2386,Z5701,Z2386,Z2386⟩,⟨(R u127 Z3255 127),Z6440,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3561,(R (R Z6686 u108 108) u122 122),(R u1 Z41 1)⟩,⟨(R u24 Z988 24),(R Z4774 u72 72),(R Z7711 u122 122),(R u24 Z988 24)⟩,⟨Z1990,Z5311,Z1990,Z1990⟩,⟨(R u113 Z2636 113),(R Z5812 u102 102),(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨(R (R Z297 u72 72) u102 102),Z3764,Z7013,(R (R Z297 u72 72) u102 102)⟩,⟨(R u24 Z1185 24),(R Z4863 u72 72),(R u24 Z1185 24),(R u24 Z1185 24)⟩,⟨Z2113,(R (R Z5421 u26 26) u90 90),Z2113,Z2113⟩,⟨(R u63 Z2820 63),(R Z6084 u108 108),(R u63 Z2820 63),(R u63 Z2820 63)⟩⟩,⟨⟨(R u76 (R u68 Z602 68) 76),Z4176,Z7180,(R u76 (R u68 Z602 68) 76)⟩,⟨(R (R Z1442 u90 90) u96 96),(R (R Z5113 u26 26) u90 90),(R (R Z1442 u90 90) u96 96),(R (R Z1442 u90 90) u96 96)⟩,⟨Z2295,(R (R Z5549 u26 26) u90 90),Z2295,Z2295⟩,⟨Z3115,Z6222,Z3115,Z3115⟩⟩,⟨⟨(R u79 Z751 79),Z4572,(R Z7378 u108 108),(R u79 Z751 79)⟩,⟨Z1771,(R (R Z5225 u26 26) u90 90),Z1771,Z1771⟩,⟨(R u127 (R u79 Z2443 79) 127),(R (R Z5723 u96 96) u102 102),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u63 Z3271 63),(R Z6492 u122 122),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩⟩,⟨⟨⟨(R Z113 u4 4),Z3635,(R Z6896 u108 108),(R Z113 u4 4)⟩,⟨Z1048,(R (R Z4790 u72 72) u102 102),Z7778,Z1048⟩,⟨Z2029,(R (R Z5333 u26 26) u90 90),Z2029,Z2029⟩,⟨Z2673,Z5836,Z2673,Z2673⟩⟩,⟨⟨(R Z375 u4 4),Z3848,(R Z7048 u108 108),(R Z375 u4 4)⟩,⟨(R u24 Z1201 24),(R Z4880 u72 72),(R u24 Z1201 24),(R u24 Z1201 24)⟩,⟨(R u34 Z2144 34),(R Z5461 u96 96),(R u34 Z2144 34),(R u34 Z2144 34)⟩,⟨(R u118 Z2886 118),Z6112,(R u118 Z2886 118),(R u118 Z2886 118)⟩⟩,⟨⟨(R u79 Z659 79),(R (R Z4260 u26 26) u90 90),Z7224,(R u79 Z659 79)⟩,⟨Z1496,Z5150,Z1496,Z1496⟩,⟨Z2342,(R (R Z5569 u26 26) u90 90),Z2342,Z2342⟩,⟨(R u127 Z3162 127),(R Z6274 u108 108),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z4616 u102 102),Z7464,(R u49 (R u1 Z830 1) 49)⟩,⟨Z1813,Z5252,Z1813,Z1813⟩,⟨Z2504,(R Z5749 u96 96),Z2504,Z2504⟩,⟨Z3322,Z6576,Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u76 (R u68 Z187 68) 76),Z3684,Z6921,(R u76 (R u68 Z187 68) 76)⟩,⟨(R u24 Z1078 24),(R (R (R Z4813 u26 26) u72 72) u90 90),(R Z7818 u108 108),(R u24 Z1078 24)⟩,⟨Z2045,(R Z5368 u96 96),Z2045,Z2045⟩,⟨Z2697,Z5861,Z2697,Z2697⟩⟩,⟨⟨(R u65 Z449 65),Z3883,Z7114,(R u65 Z449 65)⟩,⟨(R Z1285 u90 90),(R Z4899 u72 72),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨(R (R (R Z2186 u98 98) u108 108) u122 122),(R (R Z5509 u26 26) u90 90),(R (R (R Z2186 u98 98) u108 108) u122 122),(R (R (R Z2186 u98 98) u108 108) u122 122)⟩,⟨(R u113 Z2958 113),Z6158,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z706,Z4356,Z7258,Z706⟩,⟨Z1535,Z5179,Z1535,Z1535⟩,⟨Z2359,(R Z5608 u102 102),Z2359,Z2359⟩,⟨(R u118 Z3218 118),Z6336,(R u118 Z3218 118),(R u118 Z3218 118)⟩⟩,⟨⟨(R Z914 u90 90),Z4678,Z7636,(R Z914 u90 90)⟩,⟨(R u68 Z1854 68),Z5273,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u113 Z2530 113),Z5772,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3418,Z6616,Z3418,Z3418⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3517,Z6663,(R u65 Z24 65)⟩,⟨Z967,(R Z4756 u72 72),(R Z7684 u122 122),Z967⟩,⟨Z1923,Z5296,Z1923,Z1923⟩,⟨Z2594,(R Z5797 u102 102),Z2594,Z2594⟩⟩,⟨⟨Z263,Z3733,Z6988,Z263⟩,⟨(R u24 Z1135 24),(R (R Z4851 u72 72) u96 96),(R u24 Z1135 24),(R u24 Z1135 24)⟩,⟨Z2083,Z5404,Z2083,Z2083⟩,⟨(R u118 Z2792 118),Z6058,(R u118 Z2792 118),(R u118 Z2792 118)⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),(R Z4038 u72 72),(R Z7157 u122 122),(R u79 (R u76 Z539 76) 79)⟩,⟨Z1393,Z5081,Z1393,Z1393⟩,⟨Z2244,(R (R (R Z5535 u26 26) u90 90) u96 96),Z2244,Z2244⟩,⟨(R u127 Z3062 127),Z6206,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u15 Z731 15),Z4492,(R Z7291 u122 122),(R u15 Z731 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5212,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R Z2395 u102 102),(R Z5709 u96 96),(R Z2395 u102 102),(R Z2395 u102 102)⟩,⟨(R u127 Z3259 127),Z6450,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z45 1) 34),Z3589,Z6691,(R u34 (R u1 Z45 1) 34)⟩,⟨Z1005,(R Z4778 u72 72),(R Z7718 u108 108),Z1005⟩,⟨Z2002,Z5315,Z2002,Z2002⟩,⟨Z2656,Z5818,Z2656,Z2656⟩⟩,⟨⟨(R u15 Z308 15),Z3774,Z7019,(R u15 Z308 15)⟩,⟨(R u24 Z1189 24),(R Z4867 u72 72),(R u24 Z1189 24),(R u24 Z1189 24)⟩,⟨Z2122,(R (R Z5425 u26 26) u90 90),Z2122,Z2122⟩,⟨(R u127 Z2837 127),Z6090,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R (R u76 Z614 76) u108 108),Z4188,Z7185,(R (R u76 Z614 76) u108 108)⟩,⟨Z1470,(R Z5118 u102 102),Z1470,Z1470⟩,⟨Z2316,(R (R (R Z5553 u26 26) u90 90) u102 102),Z2316,Z2316⟩,⟨(R (R Z3121 u108 108) u122 122),(R Z6231 u122 122),(R (R Z3121 u108 108) u122 122),(R (R Z3121 u108 108) u122 122)⟩⟩,⟨⟨(R u79 Z757 79),Z4580,(R Z7389 u108 108),(R u79 Z757 79)⟩,⟨(R Z1788 u33 33),(R (R Z5229 u26 26) u90 90),(R Z1788 u33 33),(R Z1788 u33 33)⟩,⟨Z2465,(R Z5727 u96 96),Z2465,Z2465⟩,⟨(R u127 Z3291 127),Z6504,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3642,Z6902,(R u68 (R u65 Z118 65) 68)⟩,⟨Z1057,(R Z4796 u72 72),(R Z7788 u108 108),Z1057⟩,⟨Z2033,(R (R Z5338 u26 26) u90 90),Z2033,Z2033⟩,⟨Z2681,Z5841,Z2681,Z2681⟩⟩,⟨⟨(R u1 Z415 1),Z3861,Z7057,(R u1 Z415 1)⟩,⟨Z1235,(R Z4885 u72 72),Z1235,Z1235⟩,⟨Z2149,Z5467,Z2149,Z2149⟩,⟨(R u118 Z2899 118),Z6126,(R u118 Z2899 118),(R u118 Z2899 118)⟩⟩,⟨⟨Z676,Z4300,(R Z7233 u108 108),Z676⟩,⟨Z1502,(R Z5157 u102 102),Z1502,Z1502⟩,⟨Z2347,(R (R Z5573 u26 26) u90 90),Z2347,Z2347⟩,⟨(R u127 Z3166 127),Z6284,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z4634,(R Z7480 u108 108),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1818,(R (R Z5259 u96 96) u102 102),Z1818,Z1818⟩,⟨(R u49 Z2511 49),(R Z5754 u102 102),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3327,Z6587,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3690,Z6939,(R u1 Z201 1)⟩,⟨(R u24 Z1087 24),(R (R (R (R Z4817 u26 26) u72 72) u90 90) u102 102),Z7827,(R u24 Z1087 24)⟩,⟨Z2049,(R Z5373 u102 102),Z2049,Z2049⟩,⟨(R u49 Z2712 49),(R Z5935 u108 108),(R u49 Z2712 49),(R u49 Z2712 49)⟩⟩,⟨⟨Z459,(R Z3982 u72 72),Z7120,Z459⟩,⟨Z1343,Z5058,Z1343,Z1343⟩,⟨Z2191,(R (R Z5514 u26 26) u90 90),Z2191,Z2191⟩,⟨Z2986,(R Z6168 u122 122),Z2986,Z2986⟩⟩,⟨⟨Z710,(R (R (R Z4378 u26 26) u90 90) u96 96),(R Z7264 u122 122),Z710⟩,⟨(R (R Z1548 u90 90) u96 96),Z5190,(R (R Z1548 u90 90) u96 96),(R (R Z1548 u90 90) u96 96)⟩,⟨Z2363,(R Z5623 u102 102),Z2363,Z2363⟩,⟨(R u63 Z3234 63),(R Z6347 u122 122),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z925,Z4688,Z7653,Z925⟩,⟨Z1873,(R Z5277 u102 102),Z1873,Z1873⟩,⟨(R u113 Z2534 113),Z5777,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3456,(R Z6626 u122 122),Z3456,Z3456⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3465,Z6638,(R u1 Z5 1)⟩,⟨Z948,Z4704,Z7664,Z948⟩,⟨(R Z1893 u33 33),(R Z5282 u102 102),(R Z1893 u33 33),(R Z1893 u33 33)⟩,⟨(R u113 Z2540 113),Z5784,(R u113 Z2540 113),(R u113 Z2540 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3703,Z6974,(R u65 Z226 65)⟩,⟨(R u118 Z1109 118),(R (R (R Z4823 u26 26) u72 72) u90 90),(R Z7839 u122 122),(R u118 Z1109 118)⟩,⟨Z2055,Z5380,Z2055,Z2055⟩,⟨(R u118 (R u113 Z2732 113) 118),Z6035,(R u118 (R u113 Z2732 113) 118),(R u118 (R u113 Z2732 113) 118)⟩⟩,⟨⟨(R (R Z483 u12 12) u26 26),(R (R Z4008 u72 72) u96 96),Z7125,(R (R Z483 u12 12) u26 26)⟩,⟨Z1369,(R Z5064 u102 102),Z1369,Z1369⟩,⟨Z2212,(R (R (R Z5521 u26 26) u90 90) u96 96),Z2212,Z2212⟩,⟨Z3018,Z6182,Z3018,Z3018⟩⟩,⟨⟨Z715,(R (R Z4396 u26 26) u90 90),(R Z7273 u108 108),Z715⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5196,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2368,(R Z5659 u96 96),Z2368,Z2368⟩,⟨(R u127 Z3248 127),Z6424,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3525,(R Z6672 u122 122),(R u65 Z29 65)⟩,⟨Z974,(R Z4766 u72 72),(R Z7700 u108 108),Z974⟩,⟨(R u34 Z1935 34),Z5302,(R u34 Z1935 34),(R u34 Z1935 34)⟩,⟨(R u113 Z2622 113),(R Z5805 u102 102),(R u113 Z2622 113),(R u113 Z2622 113)⟩⟩,⟨⟨Z272,Z3756,Z7003,Z272⟩,⟨(R Z1176 u88 88),(R (R Z4856 u72 72) u96 96),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R Z2104 u33 33),Z5412,(R Z2104 u33 33),(R Z2104 u33 33)⟩,⟨(R u118 (R Z2802 u102 102) 118),Z6072,(R u118 (R Z2802 u102 102) 118),(R u118 (R Z2802 u102 102) 118)⟩⟩,⟨⟨(R u79 Z551 79),(R (R Z4136 u26 26) u90 90),(R Z7164 u108 108),(R u79 Z551 79)⟩,⟨Z1412,(R (R Z5103 u26 26) u90 90),Z1412,Z1412⟩,⟨Z2253,(R (R (R Z5540 u26 26) u90 90) u96 96),Z2253,Z2253⟩,⟨Z3086,(R Z6214 u108 108),Z3086,Z3086⟩⟩,⟨⟨(R u79 Z744 79),(R Z4538 u96 96),Z7340,(R u79 Z744 79)⟩,⟨(R u34 (R Z1733 u33 33) 34),Z5218,(R u34 (R Z1733 u33 33) 34),(R u34 (R Z1733 u33 33) 34)⟩,⟨(R Z2400 u102 102),(R Z5714 u96 96),(R Z2400 u102 102),(R Z2400 u102 102)⟩,⟨Z3264,Z6472,Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3615,(R Z6707 u122 122),(R u65 Z67 65)⟩,⟨(R Z1018 u88 88),(R Z4783 u72 72),Z7727,(R Z1018 u88 88)⟩,⟨Z2010,Z5324,Z2010,Z2010⟩,⟨Z2666,Z5826,Z2666,Z2666⟩⟩,⟨⟨(R u79 Z343 79),Z3823,(R Z7028 u108 108),(R u79 Z343 79)⟩,⟨(R u24 Z1194 24),(R (R Z4872 u72 72) u102 102),(R u24 Z1194 24),(R u24 Z1194 24)⟩,⟨Z2134,(R Z5443 u96 96),Z2134,Z2134⟩,⟨(R u127 Z2849 127),(R Z6100 u122 122),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u79 Z645 79),(R Z4220 u102 102),Z7195,(R u79 Z645 79)⟩,⟨Z1482,Z5137,Z1482,Z1482⟩,⟨Z2327,(R (R (R Z5558 u26 26) u90 90) u102 102),Z2327,Z2327⟩,⟨(R u63 Z3128 63),Z6244,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u15 Z767 15),(R Z4600 u102 102),Z7435,(R u15 Z767 15)⟩,⟨Z1799,(R (R Z5234 u26 26) u90 90),Z1799,Z1799⟩,⟨Z2478,(R Z5735 u96 96),Z2478,Z2478⟩,⟨(R u127 Z3298 127),Z6520,(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3663,Z6909,(R u65 Z130 65)⟩,⟨Z1070,(R Z4803 u72 72),(R Z7803 u108 108),Z1070⟩,⟨Z2038,(R Z5352 u96 96),Z2038,Z2038⟩,⟨Z2690,Z5852,Z2690,Z2690⟩⟩,⟨⟨Z429,Z3875,(R Z7081 u122 122),Z429⟩,⟨Z1261,(R Z4891 u72 72),Z1261,Z1261⟩,⟨(R u34 Z2154 34),Z5489,(R u34 Z2154 34),(R u34 Z2154 34)⟩,⟨(R u49 Z2927 49),Z6144,(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨Z691,(R (R Z4316 u26 26) u90 90),Z7241,Z691⟩,⟨Z1510,(R Z5163 u102 102),Z1510,Z1510⟩,⟨Z2352,(R (R Z5583 u26 26) u90 90),Z2352,Z2352⟩,⟨Z3200,Z6302,Z3200,Z3200⟩⟩,⟨⟨(R Z888 u26 26),Z4656,Z7597,(R Z888 u26 26)⟩,⟨Z1826,(R Z5265 u96 96),Z1826,Z1826⟩,⟨(R u49 Z2522 49),(R Z5759 u102 102),(R u49 Z2522 49),(R u49 Z2522 49)⟩,⟨Z3380,Z6604,Z3380,Z3380⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3491,(R Z6650 u122 122),(R u1 Z12 1)⟩,⟨Z952,Z4720,(R Z7673 u108 108),Z952⟩,⟨Z1911,Z5286,Z1911,Z1911⟩,⟨(R u49 Z2545 49),(R Z5790 u102 102),(R u49 Z2545 49),(R u49 Z2545 49)⟩⟩,⟨⟨(R u65 Z237 65),Z3716,Z6979,(R u65 Z237 65)⟩,⟨Z1119,(R Z4828 u72 72),Z1119,Z1119⟩,⟨Z2064,(R Z5384 u102 102),Z2064,Z2064⟩,⟨(R u113 Z2743 113),Z6042,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u76 Z489 76),(R Z4020 u72 72),Z7145,(R u76 Z489 76)⟩,⟨Z1381,Z5069,Z1381,Z1381⟩,⟨Z2235,(R (R Z5528 u26 26) u90 90),Z2235,Z2235⟩,⟨(R u127 Z3045 127),Z6190,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z719,(R (R Z4414 u26 26) u90 90),Z7280,Z719⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5200,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2380,(R Z5678 u102 102),Z2380,Z2380⟩,⟨(R u127 Z3252 127),Z6434,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3557,(R Z6678 u108 108),(R u65 Z34 65)⟩,⟨(R u24 Z981 24),(R (R (R Z4770 u26 26) u72 72) u90 90),Z7706,(R u24 Z981 24)⟩,⟨Z1978,Z5308,Z1978,Z1978⟩,⟨(R u113 Z2633 113),(R Z5809 u102 102),(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨(R Z294 u72 72),Z3761,Z7010,(R Z294 u72 72)⟩,⟨Z1181,(R Z4860 u72 72),Z1181,Z1181⟩,⟨(R Z2109 u33 33),(R (R Z5418 u26 26) u90 90),(R Z2109 u33 33),(R Z2109 u33 33)⟩,⟨Z2806,Z6080,Z2806,Z2806⟩⟩,⟨⟨(R u76 (R u68 Z593 68) 76),Z4160,Z7176,(R u76 (R u68 Z593 68) 76)⟩,⟨Z1429,(R (R Z5108 u26 26) u90 90),Z1429,Z1429⟩,⟨Z2263,(R (R Z5545 u26 26) u90 90),Z2263,Z2263⟩,⟨Z3094,Z6219,Z3094,Z3094⟩⟩,⟨⟨(R u79 Z748 79),Z4560,Z7367,(R u79 Z748 79)⟩,⟨(R u34 (R Z1737 u33 33) 34),(R (R Z5222 u26 26) u90 90),(R u34 (R Z1737 u33 33) 34),(R u34 (R Z1737 u33 33) 34)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R (R Z5719 u96 96) u102 102),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u63 Z3268 63),Z6482,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3620,Z6890,(R u1 Z102 1)⟩,⟨Z1038,(R Z4787 u72 72),(R Z7771 u108 108),Z1038⟩,⟨Z2025,(R (R (R Z5329 u26 26) u90 90) u96 96),Z2025,Z2025⟩,⟨Z2670,Z5832,Z2670,Z2670⟩⟩,⟨⟨(R u24 Z356 24),Z3831,Z7041,(R u24 Z356 24)⟩,⟨(R u24 Z1198 24),(R Z4877 u72 72),(R u24 Z1198 24),(R u24 Z1198 24)⟩,⟨(R u34 Z2141 34),(R Z5457 u96 96),(R u34 Z2141 34),(R u34 Z2141 34)⟩,⟨Z2859,Z6106,Z2859,Z2859⟩⟩,⟨⟨(R u79 Z656 79),Z4240,Z7218,(R u79 Z656 79)⟩,⟨Z1493,(R Z5144 u96 96),Z1493,Z1493⟩,⟨Z2331,(R (R Z5564 u26 26) u90 90),Z2331,Z2331⟩,⟨(R u127 Z3152 127),Z6260,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u79 (R u76 Z791 76) 79),(R Z4608 u102 102),Z7441,(R u79 (R u76 Z791 76) 79)⟩,⟨Z1810,(R Z5247 u96 96),Z1810,Z1810⟩,⟨(R Z2501 u108 108),(R Z5741 u96 96),(R Z2501 u108 108),(R Z2501 u108 108)⟩,⟨Z3319,(R Z6532 u122 122),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u76 (R u68 Z181 68) 76),Z3680,Z6913,(R u76 (R u68 Z181 68) 76)⟩,⟨Z1075,(R Z4809 u72 72),(R Z7809 u108 108),Z1075⟩,⟨Z2042,(R (R Z5364 u96 96) u102 102),Z2042,Z2042⟩,⟨Z2694,Z5858,Z2694,Z2694⟩⟩,⟨⟨(R u65 Z441 65),Z3880,Z7111,(R u65 Z441 65)⟩,⟨Z1280,(R Z4895 u72 72),Z1280,Z1280⟩,⟨Z2169,Z5503,Z2169,Z2169⟩,⟨(R u113 Z2953 113),(R Z6150 u108 108),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z703,Z4344,Z7245,Z703⟩,⟨Z1520,Z5174,Z1520,Z1520⟩,⟨Z2356,(R Z5598 u96 96),Z2356,Z2356⟩,⟨(R u118 Z3211 118),Z6328,(R u118 Z3211 118),(R u118 Z3211 118)⟩⟩,⟨⟨(R Z911 u90 90),Z4668,Z7608,(R Z911 u90 90)⟩,⟨Z1835,Z5269,Z1835,Z1835⟩,⟨(R u113 Z2527 113),Z5769,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3403,(R Z6611 u108 108),Z3403,Z3403⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3498,(R Z6656 u108 108),(R u65 Z21 65)⟩,⟨Z964,(R Z4751 u72 72),(R Z7679 u108 108),Z964⟩,⟨(R Z1919 u102 102),Z5293,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u118 (R u113 Z2568 113) 118),(R Z5794 u102 102),(R u118 (R u113 Z2568 113) 118),(R u118 (R u113 Z2568 113) 118)⟩⟩,⟨⟨Z247,Z3726,Z6985,Z247⟩,⟨(R Z1123 u88 88),(R Z4846 u72 72),(R Z1123 u88 88),(R Z1123 u88 88)⟩,⟨(R (R Z2080 u72 72) u102 102),(R Z5389 u102 102),(R (R Z2080 u72 72) u102 102),(R (R Z2080 u72 72) u102 102)⟩,⟨(R u118 Z2783 118),Z6052,(R u118 Z2783 118),(R u118 Z2783 118)⟩⟩,⟨⟨(R Z510 u90 90),(R Z4032 u72 72),(R Z7151 u122 122),(R Z510 u90 90)⟩,⟨Z1389,(R (R Z5074 u26 26) u90 90),Z1389,Z1389⟩,⟨(R Z2240 u108 108),(R (R (R Z5532 u26 26) u90 90) u96 96),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u127 Z3056 127),Z6202,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z723,Z4458,(R (R Z7286 u108 108) u122 122),Z723⟩,⟨(R u24 Z1624 24),Z5207,(R u24 Z1624 24),(R u24 Z1624 24)⟩,⟨Z2387,Z5704,Z2387,Z2387⟩,⟨(R u127 Z3256 127),(R Z6446 u122 122),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z42 1) 34),Z3575,(R (R Z6687 u108 108) u122 122),(R u34 (R u1 Z42 1) 34)⟩,⟨Z998,(R (R Z4775 u72 72) u102 102),(R Z7713 u108 108),Z998⟩,⟨Z1998,Z5312,Z1998,Z1998⟩,⟨Z2645,(R Z5813 u102 102),Z2645,Z2645⟩⟩,⟨⟨(R Z298 u102 102),Z3765,Z7016,(R Z298 u102 102)⟩,⟨(R u24 Z1186 24),(R Z4864 u72 72),(R u24 Z1186 24),(R u24 Z1186 24)⟩,⟨Z2115,(R (R (R Z5422 u26 26) u90 90) u102 102),Z2115,Z2115⟩,⟨(R u63 Z2823 63),Z6086,(R u63 Z2823 63),(R u63 Z2823 63)⟩⟩,⟨⟨(R u76 Z603 76),Z4178,Z7181,(R u76 Z603 76)⟩,⟨Z1447,(R (R Z5114 u26 26) u90 90),Z1447,Z1447⟩,⟨Z2300,(R (R Z5550 u26 26) u90 90),Z2300,Z2300⟩,⟨(R (R Z3118 u108 108) u122 122),Z6223,(R (R Z3118 u108 108) u122 122),(R (R Z3118 u108 108) u122 122)⟩⟩,⟨⟨(R u79 Z752 79),Z4574,Z7380,(R u79 Z752 79)⟩,⟨Z1772,(R (R (R Z5226 u26 26) u90 90) u102 102),Z1772,Z1772⟩,⟨(R u127 (R u79 Z2446 79) 127),(R (R Z5724 u96 96) u102 102),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u63 Z3272 63),Z6497,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3637,Z6898,(R u68 (R u65 Z115 65) 68)⟩,⟨Z1051,(R Z4791 u72 72),Z7779,Z1051⟩,⟨Z2030,(R (R Z5334 u26 26) u90 90),Z2030,Z2030⟩,⟨Z2678,Z5838,Z2678,Z2678⟩⟩,⟨⟨Z406,Z3854,Z7049,Z406⟩,⟨(R u24 Z1202 24),(R Z4881 u72 72),(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨(R u34 Z2145 34),(R Z5462 u96 96),(R u34 Z2145 34),(R u34 Z2145 34)⟩,⟨(R u118 Z2888 118),Z6118,(R u118 Z2888 118),(R u118 Z2888 118)⟩⟩,⟨⟨(R u79 Z660 79),(R Z4277 u102 102),Z7227,(R u79 Z660 79)⟩,⟨Z1497,Z5151,Z1497,Z1497⟩,⟨Z2343,(R (R Z5570 u26 26) u90 90),Z2343,Z2343⟩,⟨(R u127 Z3163 127),(R Z6276 u108 108),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z4620 u102 102),(R Z7469 u108 108),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1814,Z5254,Z1814,Z1814⟩,⟨(R Z2505 u108 108),(R Z5750 u96 96),(R Z2505 u108 108),(R Z2505 u108 108)⟩,⟨Z3323,Z6580,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R (R u68 Z190 68) u72 72),Z3686,Z6929,(R (R u68 Z190 68) u72 72)⟩,⟨(R u24 Z1079 24),(R (R (R Z4814 u26 26) u72 72) u90 90),(R Z7823 u108 108),(R u24 Z1079 24)⟩,⟨Z2046,(R Z5369 u96 96),Z2046,Z2046⟩,⟨Z2698,Z5865,Z2698,Z2698⟩⟩,⟨⟨(R u65 Z450 65),Z3885,Z7115,(R u65 Z450 65)⟩,⟨(R Z1286 u90 90),(R Z4901 u72 72),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨(R (R Z2187 u98 98) u122 122),(R (R (R Z5510 u26 26) u90 90) u96 96),(R (R Z2187 u98 98) u122 122),(R (R Z2187 u98 98) u122 122)⟩,⟨(R Z2961 u122 122),Z6160,(R Z2961 u122 122),(R Z2961 u122 122)⟩⟩,⟨⟨Z707,Z4360,Z7259,Z707⟩,⟨Z1536,Z5183,Z1536,Z1536⟩,⟨Z2360,Z5613,Z2360,Z2360⟩,⟨(R u118 Z3223 118),Z6338,(R u118 Z3223 118),(R u118 Z3223 118)⟩⟩,⟨⟨(R Z915 u90 90),Z4680,(R Z7638 u108 108),(R Z915 u90 90)⟩,⟨(R u68 Z1863 68),Z5274,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u113 Z2531 113),Z5773,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3420,Z6618,Z3420,Z3420⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3519,Z6664,(R u65 Z25 65)⟩,⟨Z969,(R (R Z4757 u72 72) u96 96),(R Z7686 u122 122),Z969⟩,⟨(R u34 Z1925 34),Z5297,(R u34 Z1925 34),(R u34 Z1925 34)⟩,⟨(R u49 Z2597 49),(R Z5798 u102 102),(R u49 Z2597 49),(R u49 Z2597 49)⟩⟩,⟨⟨Z267,Z3735,Z6989,Z267⟩,⟨Z1167,(R (R Z4852 u72 72) u96 96),Z1167,Z1167⟩,⟨Z2084,Z5405,Z2084,Z2084⟩,⟨(R u118 Z2794 118),Z6059,(R u118 Z2794 118),(R u118 Z2794 118)⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),(R Z4040 u72 72),(R Z7158 u108 108),(R u79 (R u76 Z543 76) 79)⟩,⟨Z1394,Z5084,Z1394,Z1394⟩,⟨Z2245,(R (R (R Z5536 u26 26) u90 90) u96 96),Z2245,Z2245⟩,⟨(R u127 Z3063 127),Z6208,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u15 Z732 15),Z4500,Z7304,(R u15 Z732 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5213 u102 102),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R Z2396 u102 102),(R Z5710 u96 96),(R Z2396 u102 102),(R Z2396 u102 102)⟩,⟨(R u127 Z3260 127),Z6458,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3595,Z6692,(R u68 (R u65 Z62 65) 68)⟩,⟨(R u68 Z1006 68),(R Z4779 u72 72),(R Z7722 u122 122),(R u68 Z1006 68)⟩,⟨Z2004,(R Z5316 u96 96),Z2004,Z2004⟩,⟨Z2657,Z5820,Z2657,Z2657⟩⟩,⟨⟨(R u15 Z309 15),Z3793,(R Z7021 u122 122),(R u15 Z309 15)⟩,⟨(R u24 Z1190 24),(R (R Z4868 u72 72) u102 102),(R u24 Z1190 24),(R u24 Z1190 24)⟩,⟨Z2125,(R (R Z5427 u26 26) u90 90),Z2125,Z2125⟩,⟨(R u127 Z2840 127),Z6091,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨Z618,Z4190,(R Z7187 u122 122),Z618⟩,⟨Z1471,Z5125,Z1471,Z1471⟩,⟨Z2317,(R (R (R Z5554 u26 26) u90 90) u102 102),Z2317,Z2317⟩,⟨(R Z3122 u108 108),(R Z6232 u122 122),(R Z3122 u108 108),(R Z3122 u108 108)⟩⟩,⟨⟨(R u15 Z760 15),Z4584,Z7392,(R u15 Z760 15)⟩,⟨(R Z1789 u33 33),(R (R Z5230 u26 26) u90 90),(R Z1789 u33 33),(R Z1789 u33 33)⟩,⟨Z2471,(R Z5729 u96 96),Z2471,Z2471⟩,⟨(R u127 Z3292 127),Z6506,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3649,Z6904,(R u65 Z126 65)⟩,⟨Z1058,(R Z4797 u72 72),(R (R Z7790 u108 108) u122 122),Z1058⟩,⟨Z2034,(R (R Z5339 u26 26) u90 90),Z2034,Z2034⟩,⟨Z2682,Z5843,Z2682,Z2682⟩⟩,⟨⟨(R u1 Z421 1),Z3866,Z7061,(R u1 Z421 1)⟩,⟨Z1248,(R Z4886 u72 72),Z1248,Z1248⟩,⟨(R u34 Z2150 34),Z5468,(R u34 Z2150 34),(R u34 Z2150 34)⟩,⟨(R Z2910 u88 88),Z6128,(R Z2910 u88 88),(R Z2910 u88 88)⟩⟩,⟨⟨Z679,Z4302,Z7234,Z679⟩,⟨Z1503,(R Z5158 u102 102),Z1503,Z1503⟩,⟨Z2348,(R (R Z5574 u26 26) u90 90),Z2348,Z2348⟩,⟨Z3175,(R Z6290 u122 122),Z3175,Z3175⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z4638,(R (R Z7482 u108 108) u122 122),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u34 Z1819 34),(R Z5260 u96 96),(R u34 Z1819 34),(R u34 Z1819 34)⟩,⟨(R u49 Z2514 49),(R Z5755 u102 102),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3345,Z6588,Z3345,Z3345⟩⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3691,(R Z6941 u108 108),(R u1 Z212 1)⟩,⟨(R u24 Z1088 24),(R (R (R Z4818 u26 26) u72 72) u90 90),(R Z7831 u122 122),(R u24 Z1088 24)⟩,⟨Z2050,Z5374,Z2050,Z2050⟩,⟨(R u49 Z2717 49),Z6030,(R u49 Z2717 49),(R u49 Z2717 49)⟩⟩,⟨⟨Z466,(R Z3992 u72 72),Z7121,Z466⟩,⟨Z1344,(R (R Z5059 u26 26) u90 90),Z1344,Z1344⟩,⟨Z2192,(R (R Z5515 u26 26) u90 90),Z2192,Z2192⟩,⟨(R Z2987 u26 26),Z6170,(R Z2987 u26 26),(R Z2987 u26 26)⟩⟩,⟨⟨Z711,(R (R (R Z4380 u26 26) u90 90) u96 96),Z7265,Z711⟩,⟨(R (R Z1549 u90 90) u96 96),Z5192,(R (R Z1549 u90 90) u96 96),(R (R Z1549 u90 90) u96 96)⟩,⟨Z2364,(R Z5624 u102 102),Z2364,Z2364⟩,⟨(R u63 Z3237 63),(R Z6348 u122 122),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z934,Z4692,(R Z7655 u108 108),Z934⟩,⟨Z1874,(R Z5278 u102 102),Z1874,Z1874⟩,⟨(R u113 Z2535 113),Z5778,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3458,(R Z6627 u122 122),Z3458,Z3458⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3467,Z6640,(R u1 Z6 1)⟩,⟨Z949,Z4710,(R Z7668 u108 108),Z949⟩,⟨(R Z1894 u33 33),(R Z5283 u102 102),(R Z1894 u33 33),(R Z1894 u33 33)⟩,⟨Z2541,Z5785,Z2541,Z2541⟩⟩,⟨⟨(R u65 Z227 65),Z3704,Z6975,(R u65 Z227 65)⟩,⟨Z1110,(R (R (R Z4824 u26 26) u72 72) u90 90),(R Z7843 u108 108),Z1110⟩,⟨Z2056,Z5381,Z2056,Z2056⟩,⟨(R u118 (R u113 Z2733 113) 118),Z6036,(R u118 (R u113 Z2733 113) 118),(R u118 (R u113 Z2733 113) 118)⟩⟩,⟨⟨(R Z484 u26 26),(R Z4012 u72 72),(R Z7127 u122 122),(R Z484 u26 26)⟩,⟨Z1371,Z5066,Z1371,Z1371⟩,⟨Z2214,(R (R Z5522 u26 26) u90 90),Z2214,Z2214⟩,⟨(R u63 Z3024 63),Z6184,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z716,(R (R Z4400 u26 26) u90 90),Z7275,Z716⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5197 u96 96),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2375,(R Z5660 u96 96),Z2375,Z2375⟩,⟨(R u127 Z3249 127),Z6428,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3546,(R Z6674 u108 108),(R u65 Z30 65)⟩,⟨(R u24 Z975 24),(R Z4767 u72 72),Z7702,(R u24 Z975 24)⟩,⟨(R u34 Z1937 34),Z5303,(R u34 Z1937 34),(R u34 Z1937 34)⟩,⟨(R u113 Z2623 113),(R Z5806 u102 102),(R u113 Z2623 113),(R u113 Z2623 113)⟩⟩,⟨⟨Z273,Z3758,(R Z7004 u108 108),Z273⟩,⟨(R Z1177 u88 88),(R (R Z4857 u72 72) u96 96),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R Z2105 u33 33),Z5413,(R Z2105 u33 33),(R Z2105 u33 33)⟩,⟨(R u118 (R Z2803 u102 102) 118),Z6074,(R u118 (R Z2803 u102 102) 118),(R u118 (R Z2803 u102 102) 118)⟩⟩,⟨⟨(R u79 Z555 79),Z4144,(R (R Z7166 u108 108) u122 122),(R u79 Z555 79)⟩,⟨(R (R Z1415 u12 12) u26 26),(R (R (R Z5104 u26 26) u90 90) u96 96),(R (R Z1415 u12 12) u26 26),(R (R Z1415 u12 12) u26 26)⟩,⟨Z2254,(R (R (R Z5541 u26 26) u90 90) u96 96),Z2254,Z2254⟩,⟨Z3087,(R Z6215 u108 108),Z3087,Z3087⟩⟩,⟨⟨(R u79 Z745 79),(R Z4542 u96 96),Z7346,(R u79 Z745 79)⟩,⟨(R u34 (R Z1734 u33 33) 34),Z5219,(R u34 (R Z1734 u33 33) 34),(R u34 (R Z1734 u33 33) 34)⟩,⟨Z2401,(R Z5715 u96 96),Z2401,Z2401⟩,⟨(R u63 Z3265 63),(R Z6474 u108 108),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3616,(R Z6708 u122 122),(R u65 Z69 65)⟩,⟨Z1023,(R Z4784 u72 72),(R Z7729 u122 122),Z1023⟩,⟨Z2015,Z5325,Z2015,Z2015⟩,⟨Z2667,Z5827,Z2667,Z2667⟩⟩,⟨⟨(R u79 Z344 79),Z3828,(R (R Z7030 u108 108) u122 122),(R u79 Z344 79)⟩,⟨(R u24 Z1195 24),(R (R Z4873 u72 72) u102 102),(R u24 Z1195 24),(R u24 Z1195 24)⟩,⟨Z2135,(R Z5445 u102 102),Z2135,Z2135⟩,⟨(R u127 Z2850 127),Z6102,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u79 Z646 79),Z4222,(R Z7197 u108 108),(R u79 Z646 79)⟩,⟨Z1483,(R Z5138 u96 96),Z1483,Z1483⟩,⟨Z2328,(R (R Z5560 u26 26) u90 90),Z2328,Z2328⟩,⟨(R u63 Z3136 63),Z6246,(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨(R u15 Z768 15),(R Z4602 u102 102),Z7436,(R u15 Z768 15)⟩,⟨Z1800,Z5237,Z1800,Z1800⟩,⟨Z2479,(R Z5736 u96 96),Z2479,Z2479⟩,⟨(R Z3316 u96 96),Z6522,(R Z3316 u96 96),(R Z3316 u96 96)⟩⟩⟩,⟨⟨⟨(R u76 (R u68 Z175 68) 76),Z3665,Z6910,(R u76 (R u68 Z175 68) 76)⟩,⟨Z1071,(R (R Z4804 u72 72) u102 102),Z7805,Z1071⟩,⟨Z2039,Z5356,Z2039,Z2039⟩,⟨Z2691,Z5853,Z2691,Z2691⟩⟩,⟨⟨(R u65 Z434 65),Z3876,Z7107,(R u65 Z434 65)⟩,⟨Z1273,(R Z4892 u72 72),Z1273,Z1273⟩,⟨Z2155,Z5491,Z2155,Z2155⟩,⟨(R u49 Z2930 49),Z6146,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨Z694,(R Z4328 u96 96),Z7242,Z694⟩,⟨Z1514,(R Z5164 u102 102),Z1514,Z1514⟩,⟨Z2353,(R (R Z5584 u26 26) u90 90),Z2353,Z2353⟩,⟨(R Z3201 u54 54),Z6306,(R Z3201 u54 54),(R Z3201 u54 54)⟩⟩,⟨⟨(R Z889 u26 26),Z4658,Z7599,(R Z889 u26 26)⟩,⟨(R u34 Z1829 34),(R Z5266 u96 96),(R u34 Z1829 34),(R u34 Z1829 34)⟩,⟨(R u49 (R Z2524 u33 33) 49),Z5763,(R u49 (R Z2524 u33 33) 49),(R u49 (R Z2524 u33 33) 49)⟩,⟨Z3392,Z6607,Z3392,Z3392⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u33 33),Z3493,(R Z6652 u122 122),(R (R u1 Z18 1) u33 33)⟩,⟨Z960,Z4722,Z7675,Z960⟩,⟨Z1912,Z5288,Z1912,Z1912⟩,⟨(R u49 (R u34 Z2549 34) 49),(R Z5791 u102 102),(R u49 (R u34 Z2549 34) 49),(R u49 (R u34 Z2549 34) 49)⟩⟩,⟨⟨(R u65 Z238 65),Z3719,(R Z6981 u122 122),(R u65 Z238 65)⟩,⟨(R u118 Z1120 118),(R Z4835 u72 72),(R u118 Z1120 118),(R u118 Z1120 118)⟩,⟨Z2073,(R Z5385 u102 102),Z2073,Z2073⟩,⟨(R u113 Z2744 113),Z6043,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u76 Z496 76),(R Z4024 u72 72),Z7146,(R u76 Z496 76)⟩,⟨Z1382,Z5070,Z1382,Z1382⟩,⟨(R Z2236 u108 108),(R (R Z5529 u26 26) u90 90),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u127 Z3049 127),Z6192,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z720,(R (R Z4416 u26 26) u90 90),(R Z7282 u122 122),Z720⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5204,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z2381,Z5688,Z2381,Z2381⟩,⟨(R u127 Z3253 127),Z6436,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩⟩,⟨⟨⟨Z35,Z3559,(R Z6679 u108 108),Z35⟩,⟨(R u24 Z983 24),(R Z4771 u72 72),(R Z7707 u108 108),(R u24 Z983 24)⟩,⟨Z1980,Z5309,Z1980,Z1980⟩,⟨(R u113 Z2634 113),(R Z5810 u102 102),(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨(R (R Z295 u72 72) u102 102),Z3762,(R Z7011 u108 108),(R (R Z295 u72 72) u102 102)⟩,⟨(R u24 Z1183 24),(R Z4861 u72 72),(R u24 Z1183 24),(R u24 Z1183 24)⟩,⟨Z2110,(R (R Z5419 u26 26) u90 90),Z2110,Z2110⟩,⟨(R u63 Z2814 63),(R Z6082 u108 108),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u76 Z594 76),Z4164,Z7177,(R u76 Z594 76)⟩,⟨(R u76 Z1430 76),(R (R Z5111 u26 26) u90 90),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R Z2264 u12 12),(R (R Z5547 u26 26) u90 90),(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨Z3096,Z6220,Z3096,Z3096⟩⟩,⟨⟨(R u79 Z749 79),Z4564,(R Z7372 u108 108),(R u79 Z749 79)⟩,⟨Z1765,(R (R Z5223 u26 26) u90 90),Z1765,Z1765⟩,⟨(R u63 (R u15 Z2421 15) 63),(R (R Z5721 u96 96) u102 102),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u63 Z3269 63),Z6484,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3632,Z6894,(R u1 Z103 1)⟩,⟨Z1044,(R (R Z4788 u72 72) u96 96),Z7773,Z1044⟩,⟨Z2027,(R (R Z5330 u26 26) u90 90),Z2027,Z2027⟩,⟨Z2671,Z5833,Z2671,Z2671⟩⟩,⟨⟨(R u24 Z367 24),Z3842,Z7042,(R u24 Z367 24)⟩,⟨(R u24 Z1199 24),(R Z4878 u72 72),(R u24 Z1199 24),(R u24 Z1199 24)⟩,⟨Z2142,(R Z5458 u96 96),Z2142,Z2142⟩,⟨(R u24 Z2878 24),Z6108,(R u24 Z2878 24),(R u24 Z2878 24)⟩⟩,⟨⟨(R u79 Z657 79),Z4242,Z7221,(R u79 Z657 79)⟩,⟨Z1494,(R Z5146 u96 96),Z1494,Z1494⟩,⟨Z2339,(R (R Z5566 u26 26) u90 90),Z2339,Z2339⟩,⟨(R u127 Z3153 127),Z6264,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z4610 u102 102),(R Z7456 u108 108),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1811,Z5248,Z1811,Z1811⟩,⟨(R Z2502 u108 108),(R Z5747 u96 96),(R Z2502 u108 108),(R Z2502 u108 108)⟩,⟨Z3320,Z6572,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u76 (R u68 Z182 68) 76),Z3682,Z6914,(R u76 (R u68 Z182 68) 76)⟩,⟨Z1076,(R Z4810 u72 72),(R (R Z7811 u108 108) u122 122),Z1076⟩,⟨Z2043,(R Z5365 u96 96),Z2043,Z2043⟩,⟨Z2695,Z5859,Z2695,Z2695⟩⟩,⟨⟨(R u65 Z446 65),Z3881,Z7112,(R u65 Z446 65)⟩,⟨(R Z1282 u90 90),(R Z4897 u72 72),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R (R (R Z2183 u98 98) u108 108) u122 122),Z5504,(R (R (R Z2183 u98 98) u108 108) u122 122),(R (R (R Z2183 u98 98) u108 108) u122 122)⟩,⟨(R u113 Z2955 113),(R Z6152 u108 108),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z704,Z4348,(R Z7247 u122 122),Z704⟩,⟨(R Z1525 u26 26),Z5176,(R Z1525 u26 26),(R Z1525 u26 26)⟩,⟨Z2357,(R (R Z5599 u96 96) u102 102),Z2357,Z2357⟩,⟨(R u118 Z3212 118),(R Z6330 u108 108),(R u118 Z3212 118),(R u118 Z3212 118)⟩⟩,⟨⟨(R Z912 u90 90),Z4672,(R Z7613 u108 108),(R Z912 u90 90)⟩,⟨(R Z1843 u4 4),Z5270,(R Z1843 u4 4),(R Z1843 u4 4)⟩,⟨(R u113 Z2528 113),Z5770,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3415,(R Z6612 u108 108),Z3415,Z3415⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3500,Z6659,(R u65 Z22 65)⟩,⟨Z965,(R Z4752 u72 72),(R (R Z7681 u108 108) u122 122),Z965⟩,⟨(R Z1920 u102 102),Z5294,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u113 Z2571 113),(R Z5795 u102 102),(R u113 Z2571 113),(R u113 Z2571 113)⟩⟩,⟨⟨Z261,Z3729,Z6986,Z261⟩,⟨Z1129,(R (R Z4849 u72 72) u96 96),Z1129,Z1129⟩,⟨(R Z2081 u72 72),Z5394,(R Z2081 u72 72),(R Z2081 u72 72)⟩,⟨(R u118 Z2788 118),Z6054,(R u118 Z2788 118),(R u118 Z2788 118)⟩⟩,⟨⟨Z512,(R Z4034 u72 72),(R Z7153 u108 108),Z512⟩,⟨Z1390,(R Z5077 u96 96),Z1390,Z1390⟩,⟨Z2241,(R (R (R (R Z5533 u26 26) u90 90) u96 96) u102 102),Z2241,Z2241⟩,⟨(R u127 Z3057 127),Z6203,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u15 Z728 15),Z4476,Z7287,(R u15 Z728 15)⟩,⟨Z1629,(R (R Z5208 u26 26) u90 90),Z1629,Z1629⟩,⟨Z2390,Z5707,Z2390,Z2390⟩,⟨(R u127 Z3257 127),(R Z6447 u122 122),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3579,(R (R Z6688 u108 108) u122 122),(R u1 Z43 1)⟩,⟨(R u68 Z999 68),(R Z4776 u72 72),Z7714,(R u68 Z999 68)⟩,⟨Z1999,(R (R Z5313 u26 26) u90 90),Z1999,Z1999⟩,⟨Z2647,(R Z5816 u102 102),Z2647,Z2647⟩⟩,⟨⟨(R (R Z299 u72 72) u102 102),Z3767,(R Z7017 u108 108),(R (R Z299 u72 72) u102 102)⟩,⟨(R u24 Z1187 24),(R Z4865 u72 72),(R u24 Z1187 24),(R u24 Z1187 24)⟩,⟨Z2116,(R (R Z5423 u26 26) u90 90),Z2116,Z2116⟩,⟨(R u63 Z2826 63),Z6087,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u76 (R u68 Z605 68) 76),Z4180,(R Z7183 u108 108),(R u76 (R u68 Z605 68) 76)⟩,⟨Z1452,(R Z5116 u96 96),Z1452,Z1452⟩,⟨Z2303,(R (R (R Z5551 u26 26) u90 90) u102 102),Z2303,Z2303⟩,⟨(R Z3119 u122 122),Z6224,(R Z3119 u122 122),(R Z3119 u122 122)⟩⟩,⟨⟨(R u79 Z754 79),Z4576,Z7385,(R u79 Z754 79)⟩,⟨Z1783,(R (R Z5227 u26 26) u90 90),Z1783,Z1783⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z5725 u96 96),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u63 Z3273 63),Z6500,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3639,(R Z6900 u122 122),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1052,(R Z4793 u72 72),(R Z7782 u108 108),Z1052⟩,⟨Z2031,(R (R Z5336 u26 26) u90 90),Z2031,Z2031⟩,⟨Z2679,Z5839,Z2679,Z2679⟩⟩,⟨⟨(R u1 Z411 1),Z3858,Z7050,(R u1 Z411 1)⟩,⟨(R u24 Z1204 24),(R Z4882 u72 72),(R u24 Z1204 24),(R u24 Z1204 24)⟩,⟨Z2146,(R Z5464 u102 102),Z2146,Z2146⟩,⟨(R u118 Z2896 118),Z6120,(R u118 Z2896 118),(R u118 Z2896 118)⟩⟩,⟨⟨Z669,(R Z4280 u102 102),Z7231,Z669⟩,⟨Z1499,Z5153,Z1499,Z1499⟩,⟨Z2344,(R (R Z5571 u26 26) u90 90),Z2344,Z2344⟩,⟨(R u127 Z3164 127),Z6280,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u113 (R u65 Z847 65) 113),Z4624,(R Z7474 u108 108),(R u113 (R u65 Z847 65) 113)⟩,⟨Z1815,Z5256,Z1815,Z1815⟩,⟨(R u49 Z2509 49),(R Z5752 u96 96),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3324,(R Z6583 u108 108),Z3324,Z3324⟩⟩⟩,⟨⟨⟨Z194,Z3688,Z6935,Z194⟩,⟨Z1081,(R (R (R (R Z4815 u26 26) u72 72) u90 90) u96 96),(R Z7824 u108 108),Z1081⟩,⟨Z2047,(R Z5370 u96 96),Z2047,Z2047⟩,⟨Z2699,Z5879,Z2699,Z2699⟩⟩,⟨⟨(R u65 Z452 65),Z3886,(R Z7117 u122 122),(R u65 Z452 65)⟩,⟨Z1287,(R Z4902 u72 72),Z1287,Z1287⟩,⟨(R (R (R Z2188 u98 98) u108 108) u122 122),(R (R Z5511 u26 26) u90 90),(R (R (R Z2188 u98 98) u108 108) u122 122),(R (R (R Z2188 u98 98) u108 108) u122 122)⟩,⟨Z2976,(R Z6166 u122 122),Z2976,Z2976⟩⟩,⟨⟨Z708,Z4368,(R Z7260 u108 108),Z708⟩,⟨Z1546,Z5186,Z1546,Z1546⟩,⟨Z2361,Z5615,Z2361,Z2361⟩,⟨(R Z3226 u122 122),Z6340,(R Z3226 u122 122),(R Z3226 u122 122)⟩⟩,⟨⟨Z917,Z4682,Z7640,Z917⟩,⟨(R (R Z1865 u98 98) u108 108),Z5275,(R (R Z1865 u98 98) u108 108),(R (R Z1865 u98 98) u108 108)⟩,⟨(R u113 Z2532 113),Z5774,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3451,Z6619,Z3451,Z3451⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3521,(R Z6669 u122 122),(R u65 Z26 65)⟩,⟨Z970,(R Z4758 u72 72),Z7697,Z970⟩,⟨(R u34 Z1929 34),Z5298,(R u34 Z1929 34),(R u34 Z1929 34)⟩,⟨(R u49 Z2598 49),(R Z5801 u102 102),(R u49 Z2598 49),(R u49 Z2598 49)⟩⟩,⟨⟨Z269,Z3738,(R Z6991 u122 122),Z269⟩,⟨Z1168,(R (R Z4853 u72 72) u96 96),Z1168,Z1168⟩,⟨Z2087,Z5406,Z2087,Z2087⟩,⟨(R u118 Z2797 118),Z6065,(R u118 Z2797 118),(R u118 Z2797 118)⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),(R Z4044 u72 72),Z7159,(R u79 (R u76 Z544 76) 79)⟩,⟨Z1399,(R (R Z5088 u26 26) u90 90),Z1399,Z1399⟩,⟨Z2247,(R (R (R Z5537 u26 26) u90 90) u96 96),Z2247,Z2247⟩,⟨Z3068,Z6210,Z3068,Z3068⟩⟩,⟨⟨(R u15 Z741 15),Z4502,Z7329,(R u15 Z741 15)⟩,⟨(R u34 Z1723 34),Z5214,(R u34 Z1723 34),(R u34 Z1723 34)⟩,⟨Z2397,(R Z5711 u96 96),Z2397,Z2397⟩,⟨(R u127 Z3261 127),Z6460,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3596,(R Z6699 u122 122),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u68 Z1010 68),(R Z4780 u72 72),(R Z7723 u108 108),(R u68 Z1010 68)⟩,⟨Z2006,Z5317,Z2006,Z2006⟩,⟨Z2661,Z5823,Z2661,Z2661⟩⟩,⟨⟨(R u15 Z320 15),Z3794,(R Z7022 u108 108),(R u15 Z320 15)⟩,⟨(R u24 Z1191 24),(R (R Z4869 u72 72) u102 102),(R u24 Z1191 24),(R u24 Z1191 24)⟩,⟨Z2130,(R (R Z5428 u26 26) u90 90),Z2130,Z2130⟩,⟨(R u127 Z2841 127),Z6092,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u15 Z621 15),Z4194,Z7190,(R u15 Z621 15)⟩,⟨Z1478,Z5131,Z1478,Z1478⟩,⟨Z2318,(R (R (R Z5555 u26 26) u90 90) u102 102),Z2318,Z2318⟩,⟨(R (R Z3123 u108 108) u122 122),Z6234,(R (R Z3123 u108 108) u122 122),(R (R Z3123 u108 108) u122 122)⟩⟩,⟨⟨(R u15 Z761 15),Z4588,(R Z7396 u122 122),(R u15 Z761 15)⟩,⟨Z1796,(R (R Z5231 u26 26) u90 90),Z1796,Z1796⟩,⟨Z2472,(R Z5732 u96 96),Z2472,Z2472⟩,⟨(R u127 Z3293 127),Z6508,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3651,Z6905,(R u65 Z127 65)⟩,⟨Z1063,(R Z4798 u72 72),(R Z7798 u108 108),Z1063⟩,⟨Z2035,(R Z5341 u96 96),Z2035,Z2035⟩,⟨Z2684,Z5845,Z2684,Z2684⟩⟩,⟨⟨(R u1 Z423 1),Z3868,Z7065,(R u1 Z423 1)⟩,⟨(R Z1256 u26 26),(R Z4887 u72 72),(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨(R u34 Z2151 34),Z5470,(R u34 Z2151 34),(R u34 Z2151 34)⟩,⟨Z2912,Z6136,Z2912,Z2912⟩⟩,⟨⟨Z688,Z4306,Z7235,Z688⟩,⟨Z1504,(R Z5159 u102 102),Z1504,Z1504⟩,⟨Z2349,(R (R Z5577 u26 26) u90 90),Z2349,Z2349⟩,⟨Z3177,(R Z6292 u122 122),Z3177,Z3177⟩⟩,⟨⟨Z864,Z4644,Z7569,Z864⟩,⟨(R u34 Z1820 34),(R Z5261 u96 96),(R u34 Z1820 34),(R u34 Z1820 34)⟩,⟨(R u49 Z2515 49),(R Z5756 u102 102),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3375,Z6592,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3696,Z6962,(R u1 Z213 1)⟩,⟨(R u24 Z1090 24),(R (R (R Z4819 u26 26) u72 72) u90 90),(R Z7833 u108 108),(R u24 Z1090 24)⟩,⟨Z2051,Z5376,Z2051,Z2051⟩,⟨(R u49 Z2719 49),Z6031,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R (R Z480 u12 12) u26 26),(R (R (R Z3994 u26 26) u72 72) u90 90),Z7122,(R (R Z480 u12 12) u26 26)⟩,⟨Z1364,Z5060,Z1364,Z1364⟩,⟨Z2193,(R (R Z5517 u26 26) u90 90),Z2193,Z2193⟩,⟨(R Z2989 u26 26),Z6172,(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨Z712,(R (R Z4384 u26 26) u90 90),Z7266,Z712⟩,⟨(R Z1550 u96 96),Z5193,(R Z1550 u96 96),(R Z1550 u96 96)⟩,⟨Z2365,(R Z5653 u96 96),Z2365,Z2365⟩,⟨(R u63 Z3238 63),Z6406,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z935,Z4696,Z7657,Z935⟩,⟨Z1879,(R Z5279 u102 102),Z1879,Z1879⟩,⟨(R u113 Z2536 113),Z5779,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3460,(R Z6628 u122 122),Z3460,Z3460⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34263 ok34263)
