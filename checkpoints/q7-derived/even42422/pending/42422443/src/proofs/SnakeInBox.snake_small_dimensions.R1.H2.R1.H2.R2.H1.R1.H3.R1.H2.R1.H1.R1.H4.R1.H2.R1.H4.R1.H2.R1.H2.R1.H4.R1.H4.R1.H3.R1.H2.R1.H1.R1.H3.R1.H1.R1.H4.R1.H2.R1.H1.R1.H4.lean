import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H4_R1_H2_R1_H1_R1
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
private def s35014 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3244337) (lf 8117459186528457113620) (lf 57349)) (node (lf 303139) (lf 1117024659922944112) (lf 303139) (lf 303139)) (node (lf 12175328519691929477130) (lf 136351656640566) (lf 12175328519691929477130) (lf 12175328519691929477130)) (node (lf 15503777959) (lf 1004417077253636134) (lf 15503777959) (lf 15503777959))) (node (node (lf 11342520455) (lf 3195235) (lf 7674755355251759988778) (lf 11342520455)) (node (lf 128105521160357) (lf 116553870278672) (lf 128105521160357) (lf 128105521160357)) (node (lf 15034097870) (lf 1008906378532192310) (lf 15034097870) (lf 15034097870)) (node (lf 16175194345) (lf 936857586962661446) (lf 16175194345) (lf 16175194345))) (node (node (lf 12013723795) (lf 107212853313564) (lf 8560226109981379395658) (lf 12013723795)) (node (lf 11289920815357227327522) (lf 1008892084880998428) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 16711950549) (lf 1080987063388209228) (lf 16711950549) (lf 16711950549)) (node (lf 16712130805) (lf 7305658325498614562824) (lf 16712130805) (lf 16712130805))) (node (node (lf 8043618171440365453450) (lf 107214866481210) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 139100906021021) (lf 963862685005971496) (lf 139100906021021) (lf 139100906021021)) (node (lf 1135028616763703452) (lf 990896930777956364) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 9445859000902036996286) (lf 6936804511016068513804) (lf 9445859000902036996286) (lf 9445859000902036996286)))) (node (node (node (lf 1204363) (lf 3440961) (lf 6789149506826970382372) (lf 1204363)) (node (lf 1368103) (lf 92363808899088) (lf 1368103) (lf 1368103)) (node (lf 12249052440094493458444) (lf 15033172032) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 136905372803303) (lf 990896932791222314) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 1155085) (lf 3408249) (lf 7674692312553558081592) (lf 1155085)) (node (lf 11745452171) (lf 1008919572671741968) (lf 11745452171) (lf 11745452171)) (node (lf 120410953375891) (lf 116553870311488) (lf 120410953375891) (lf 120410953375891)) (node (lf 16577880275) (lf 1098989372571549770) (lf 16577880275) (lf 16577880275))) (node (node (lf 10537312389) (lf 927848736896958504) (lf 9003056064037875679324) (lf 10537312389)) (node (lf 93696104730989123407855638) (lf 8265123215508996046876) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 138003542139083) (lf 122609103093823) (lf 138003542139083) (lf 138003542139083)) (node (lf 16980599019) (lf 7674674271766769500168) (lf 16980599019) (lf 16980599019))) (node (node (lf 103914386186381) (lf 136352529055808) (lf 103914386186381) (lf 103914386186381)) (node (lf 1630403) (lf 7896161319033439420456) (lf 1630403) (lf 1630403)) (node (lf 12987084341976450695200) (lf 860290892853379092) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 1157563659344281824) (lf 8560181039900245147660) (lf 1157563659344281824) (lf 1157563659344281824)))) (node (node (node (lf 9463472261) (lf 3162443) (lf 7674755351953225105444) (lf 9463472261)) (node (lf 8486322024707362447522) (lf 12482723856) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 131405532717255) (lf 16107044940) (lf 131405532717255) (lf 131405532717255)) (node (lf 1925323) (lf 1044957721042681906) (lf 1925323) (lf 1925323))) (node (node (lf 1140973575) (lf 3441023) (lf 9002956965054864048184) (lf 1140973575)) (node (lf 1433647) (lf 756690504137375772) (lf 1433647) (lf 1433647)) (node (lf 6241820693) (lf 113254932774984) (lf 6241820693) (lf 6241820693)) (node (lf 13724936103172250566740) (lf 1099000919389798492) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 14429642887) (lf 954870335063883822) (lf 14429642887) (lf 14429642887)) (node (lf 66524279136297) (lf 11274911784) (lf 66524279136297) (lf 66524279136297)) (node (lf 53332555816989) (lf 1004406080123928584) (lf 53332555816989) (lf 53332555816989)) (node (lf 16980599029) (lf 7674755336560062316552) (lf 16980599029) (lf 16980599029))) (node (node (lf 8117414157133615890572) (lf 119859854393420) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 47834057990151) (lf 113261375242286) (lf 47834057990151) (lf 47834057990151)) (node (lf 13060808272824844976162) (lf 1004393987374891044) (lf 13060808272824844976162) (lf 13060808272824844976162)) (node (lf 3326221) (lf 6936714443421567451156) (lf 3326221) (lf 3326221)))) (node (node (node (lf 10134560903) (lf 3539287) (lf 7674692302657953431590) (lf 10134560903)) (node (lf 2751766537) (lf 1080963973643681808) (lf 2751766537) (lf 2751766537)) (node (lf 62128917192783) (lf 138553095848026) (lf 62128917192783) (lf 62128917192783)) (node (lf 7449927759) (lf 1098983324787834936) (lf 7449927759) (lf 7449927759))) (node (node (lf 44531361882121) (lf 113260637044752) (lf 9003002003250161090620) (lf 44531361882121)) (node (lf 4362461201) (lf 116558702215196) (lf 4362461201) (lf 4362461201)) (node (lf 47834326425623) (lf 981897974504865868) (lf 47834326425623) (lf 47834326425623)) (node (lf 16712130775) (lf 7305577260705321746440) (lf 16712130775) (lf 16712130775))) (node (node (lf 828750302433935496) (lf 14631329882) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 138001394393243) (lf 837761894768394280) (lf 138001394393243) (lf 138001394393243)) (node (lf 68725718491165) (lf 860277698176778252) (lf 68725718491165) (lf 68725718491165)) (node (lf 974959) (lf 7674512144379207122956) (lf 974959) (lf 974959))) (node (node (lf 1826971) (lf 1008922877850550356) (lf 1826971) (lf 1826971)) (node (lf 57729796874311) (lf 1008901980485648430) (lf 57729796874311) (lf 57729796874311)) (node (lf 827429) (lf 1004418176631062564) (lf 827429) (lf 827429)) (node (lf 3195173) (lf 7305739396888977145876) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 155655) (lf 3309875) (lf 7748542319452104507412) (lf 155655)) (node (lf 1351843) (lf 756690501989793808) (lf 1351843) (lf 1351843)) (node (lf 981897982089117834) (lf 12482871354) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 66527500755017) (lf 1004423674323501094) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 2885787659) (lf 3342691) (lf 9002839868166017318962) (lf 2885787659)) (node (lf 1044936279962468516) (lf 136347495497744) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 16107962577) (lf 102259682181178) (lf 16107962577) (lf 16107962577)) (node (lf 17248952529) (lf 1004423676470984774) (lf 17248952529) (lf 17248952529))) (node (node (lf 14161436819) (lf 1080953531236483100) (lf 9002956974950468698186) (lf 14161436819)) (node (lf 133602945163411) (lf 954848888547278876) (lf 133602945163411) (lf 133602945163411)) (node (lf 136354475983060) (lf 8855392031758801862734) (lf 136354475983060) (lf 136354475983060)) (node (lf 16712114409) (lf 8117315064743311228936) (lf 16712114409) (lf 16712114409))) (node (node (lf 51129505521677) (lf 1008913531397734458) (lf 51129505521677) (lf 51129505521677)) (node (lf 532543) (lf 1116985074618269736) (lf 532543) (lf 532543)) (node (lf 778331) (lf 1098983321835044876) (lf 778331) (lf 778331)) (node (lf 8658067521) (lf 7748461250260765179916) (lf 8658067521) (lf 8658067521)))) (node (node (node (lf 7158066364012550996100) (lf 3178821) (lf 7674647265562168016932) (lf 7158066364012550996100)) (node (lf 88858040197222780681601030) (lf 1080956277062172688) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 61028197556295) (lf 622664) (lf 61028197556295) (lf 61028197556295)) (node (lf 136355549880550) (lf 1099000916034355242) (lf 136355549880550) (lf 136355549880550))) (node (node (lf 42333143965709) (lf 3187075) (lf 7748524324844804292664) (lf 42333143965709)) (node (lf 102816082649227) (lf 1135023662652096528) (lf 102816082649227) (lf 102816082649227)) (node (lf 8043744303020015894674) (lf 131948912148544) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 16309182643) (lf 1004423677142073424) (lf 16309182643) (lf 16309182643))) (node (node (lf 954848892909928580) (lf 981891932425502760) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 101717107859607) (lf 6715398561528040243240) (lf 101717107859607) (lf 101717107859607)) (node (lf 120410684874907) (lf 860268901815189512) (lf 120410684874907) (lf 120410684874907)) (node (lf 16846315707) (lf 9002839845076273135624) (lf 16846315707) (lf 16846315707))) (node (node (lf 121506840682645) (lf 116561319460936) (lf 121506840682645) (lf 121506840682645)) (node (lf 5167980549) (lf 8265123222106065813544) (lf 5167980549) (lf 5167980549)) (node (lf 17248821469) (lf 909832138022010900) (lf 17248821469) (lf 17248821469)) (node (lf 3219847) (lf 8117477196528920117260) (lf 3219847) (lf 3219847)))) (node (node (node (lf 11074117765) (lf 3408207) (lf 8117504231320823922724) (lf 11074117765)) (node (lf 1384489) (lf 13825064976) (lf 1384489) (lf 1384489)) (node (lf 8191291231262545068174) (lf 119860592590926) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 16846250187) (lf 860290895269298232) (lf 16846250187) (lf 16846250187))) (node (node (lf 5301985295) (lf 117660831105059) (lf 8117459208518689669180) (lf 5301985295)) (node (lf 96218744414351) (lf 8264898035527627112476) (lf 96218744414351) (lf 96218744414351)) (node (lf 16443416787) (lf 131948912148552) (lf 16443416787) (lf 16443416787)) (node (lf 138555110105330) (lf 6051162634893771505672) (lf 138555110105330) (lf 138555110105330))) (node (node (lf 12416376969) (lf 1008913530592428078) (lf 12416376969) (lf 12416376969)) (node (lf 1405189058732695592) (lf 119858042454056) (lf 1405189058732695592) (lf 1405189058732695592)) (node (lf 68725718605901) (lf 1004413776705437704) (lf 68725718605901) (lf 68725718605901)) (node (lf 17249050869) (lf 8560226073697495678984) (lf 17249050869) (lf 17249050869))) (node (node (lf 221207) (lf 136352529055820) (lf 221207) (lf 221207)) (node (lf 12027736550504854511622) (lf 131953073193006) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 1892515) (lf 1004400584444756004) (lf 1892515) (lf 1892515)) (node (lf 3277077) (lf 9002749779680795328532) (lf 3277077) (lf 3277077)))) (node (node (node (lf 13355835527) (lf 3490139) (lf 8117504232420335550502) (lf 13355835527)) (node (lf 57727112224777) (lf 102259682131984) (lf 57727112224777) (lf 57727112224777)) (node (lf 62127843418185) (lf 136355548954736) (lf 62127843418185) (lf 62127843418185)) (node (lf 16175194319) (lf 1004413780195098684) (lf 16175194319) (lf 16175194319))) (node (node (lf 82209907356971112272592904) (lf 119859854393360) (lf 7748569368537659473990) (lf 82209907356971112272592904)) (node (lf 7583834153) (lf 138548935098396) (lf 7583834153) (lf 7583834153)) (node (lf 14430134471) (lf 963886874261880908) (lf 14430134471) (lf 14430134471)) (node (lf 16577781975) (lf 8559955857719852957704) (lf 16577781975) (lf 16577781975))) (node (node (lf 6107127827) (lf 16644595832) (lf 6107127827) (lf 6107127827)) (node (lf 9224227824150620029098) (lf 92364077531176) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 123709890977949) (lf 860280996711710732) (lf 123709890977949) (lf 123709890977949)) (node (lf 2105583) (lf 6789140486433576091660) (lf 2105583) (lf 2105583))) (node (node (lf 1564815) (lf 981902379597906006) (lf 1564815) (lf 1564815)) (node (lf 7047028745) (lf 1008901980485681198) (lf 7047028745) (lf 7047028745)) (node (lf 7047274567) (lf 1044957720103157796) (lf 7047274567) (lf 7047274567)) (node (lf 3326245) (lf 8117396136133673811988) (lf 3326245) (lf 3326245))))) (node (node (node (node (lf 1138821) (lf 3277113) (lf 8117504222524730900500) (lf 1138821)) (node (lf 1351717) (lf 85766202163216) (lf 1351717) (lf 1351717)) (node (lf 5436448843) (lf 136351925076026) (lf 5436448843) (lf 5436448843)) (node (lf 66528037642313) (lf 1099000915765919782) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 10403029131) (lf 3342697) (lf 9002920932959310135346) (lf 10403029131)) (node (lf 1044936279962452104) (lf 117653516156944) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 63228026216531) (lf 1116994970222952506) (lf 63228026216531) (lf 63228026216531)) (node (lf 7852679219) (lf 1099000917913403462) (lf 7852679219) (lf 7852679219))) (node (node (lf 10182981046450943836164) (lf 11274616867) (lf 8560235120479169036368) (lf 10182981046450943836164)) (node (lf 1089971177395601554) (lf 1116978477548535836) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 51133398278171) (lf 9298167936022699835476) (lf 51133398278171) (lf 51133398278171)) (node (lf 9445854497302812360888) (lf 7674611221371986198536) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 51131384569869) (lf 13086851136) (lf 51131384569869) (lf 51131384569869)) (node (lf 1564859) (lf 981877083783921704) (lf 1564859) (lf 1564859)) (node (lf 1827035) (lf 860278798225293332) (lf 1827035) (lf 1827035)) (node (lf 8657969249) (lf 7453331359479384997900) (lf 8657969249) (lf 8657969249)))) (node (node (node (lf 2483101701) (lf 3342661) (lf 7674674287159932289060) (lf 2483101701)) (node (lf 100617059377319) (lf 819750793317302288) (lf 100617059377319) (lf 100617059377319)) (node (lf 100949364644900102929432590) (lf 16107044936) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 136355549880488) (lf 1004411580500721714) (lf 136355549880488) (lf 136355549880488))) (node (node (lf 9887797112474236461066) (lf 3391869) (lf 7674755362948341383224) (lf 9887797112474236461066)) (node (lf 12684976269) (lf 1080987063388209168) (lf 12684976269) (lf 12684976269)) (node (lf 1744981) (lf 1080980466318344256) (lf 1744981) (lf 1744981)) (node (lf 68727329415253) (lf 1099000918584492112) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 5838921751) (lf 11678277678) (lf 5838921751) (lf 5838921751)) (node (lf 7010591510958326464662) (lf 7822203205952626606120) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 8191345281055680184474) (lf 860278797419986952) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 9298289549712696230074) (lf 8117414143935113560072) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 103914386137229) (lf 131952334995528) (lf 103914386137229) (lf 103914386137229)) (node (lf 1459212463857270788) (lf 9298167911833444024360) (lf 1459212463857270788) (lf 1459212463857270788)) (node (lf 9445746397716005126304) (lf 945860935041040404) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 3178761) (lf 8117504218126684389388) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1543577607) (lf 3539279) (lf 9002956954059747770404) (lf 1543577607)) (node (lf 57727112241189) (lf 15033171984) (lf 57727112241189) (lf 57727112241189)) (node (lf 1712209) (lf 123159530176596) (lf 1712209) (lf 1712209)) (node (lf 1974507) (lf 1004413779926663224) (lf 1974507) (lf 1974507))) (node (node (lf 13892706439) (lf 286736) (lf 9002920938456868274236) (lf 13892706439)) (node (lf 855780147877691534) (lf 95667980976156) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 134704470319253) (lf 1008919572671742024) (lf 134704470319253) (lf 134704470319253)) (node (lf 2023543) (lf 7305541231908302716936) (lf 2023543) (lf 2023543))) (node (node (lf 1319061) (lf 13087752250) (lf 1319061) (lf 1319061)) (node (lf 136351858475176) (lf 138549740404776) (lf 136351858475176) (lf 136351858475176)) (node (lf 68725987057749) (lf 1004418174752014344) (lf 68725987057749) (lf 68725987057749)) (node (lf 16980549853) (lf 9002956938666584981512) (lf 16980549853) (lf 16980549853))) (node (node (lf 1319067) (lf 981897981551394894) (lf 1319067) (lf 1319067)) (node (lf 1035945575865442498) (lf 8855256906177794457646) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 1990851) (lf 1004406082002976804) (lf 1990851) (lf 1990851)) (node (lf 3391773) (lf 8560036929110215540756) (lf 3391773) (lf 3391773)))) (node (node (node (lf 7305658333200028598407) (lf 3375457) (lf 8560280133385698639910) (lf 7305658333200028598407)) (node (lf 57728185999369) (lf 113254932676624) (lf 57728185999369) (lf 57728185999369)) (node (lf 62127843418129) (lf 100060390490166) (lf 62127843418129) (lf 62127843418129)) (node (lf 16040911055) (lf 990896933999181884) (lf 16040911055) (lf 16040911055))) (node (node (lf 5570224147) (lf 131954482479120) (lf 8117513257211776352326) (lf 5570224147)) (node (lf 1369155863667130408) (lf 85766739329052) (lf 1369155863667130408) (lf 1369155863667130408)) (node (lf 14430036119) (lf 1135023662652096588) (lf 14430036119) (lf 14430036119)) (node (lf 2039929) (lf 7305649318299359805448) (lf 2039929) (lf 2039929))) (node (node (lf 10537361547) (lf 927848737836482614) (lf 10537361547) (lf 10537361547)) (node (lf 1548349) (lf 981877083783823400) (lf 1548349) (lf 1548349)) (node (lf 139103322218709) (lf 1004403881369075724) (lf 139103322218709) (lf 139103322218709)) (node (lf 2056431) (lf 8560027917512914272268) (lf 2056431) (lf 2056431))) (node (node (lf 4362346525) (lf 1135024766928781398) (lf 4362346525) (lf 4362346525)) (node (lf 50033081294923) (lf 9150593962542034059310) (lf 50033081294923) (lf 50033081294923)) (node (lf 16040927463) (lf 860285396503117862) (lf 16040927463) (lf 16040927463)) (node (lf 3309863) (lf 7453331363877431509012) (lf 3309863) (lf 3309863))))) (node (node (node (node (lf 1138823) (lf 3277117) (lf 9002956945263654748180) (lf 1138823)) (node (lf 10773348921001831055364) (lf 11274616848) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 51132458688525) (lf 13825065024) (lf 51132458688525) (lf 51132458688525)) (node (lf 108807751488355205487820840) (lf 891817740988891178) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 13624270987) (lf 3506545) (lf 9002956961756329164850) (lf 13624270987)) (node (lf 10994520702000933650442) (lf 136347495530512) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 12470512453668838203410) (lf 131948912115776) (lf 12470512453668838203410) (lf 12470512453668838203410)) (node (lf 16577896691) (lf 990902981514461258) (lf 16577896691) (lf 16577896691))) (node (node (lf 1243039678521843716) (lf 878304193193394216) (lf 9003056057440805912656) (lf 1243039678521843716)) (node (lf 31339772796967) (lf 8043735265026314502172) (lf 31339772796967) (lf 31339772796967)) (node (lf 104576584825608357357961242) (lf 105013293342740) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 8255266907) (lf 9002812823478508863496) (lf 8255266907) (lf 8255266907))) (node (node (lf 85837127663781805736230924) (lf 119859854393408) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 4362575905) (lf 1134999473396219944) (lf 4362575905) (lf 4362575905)) (node (lf 53332555735073) (lf 860285395295158292) (lf 53332555735073) (lf 53332555735073)) (node (lf 17249050849) (lf 9002857861673805905932) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 106501) (lf 3375433) (lf 7674692301558441803812) (lf 106501)) (node (lf 127005875314855) (lf 954858784151683088) (lf 127005875314855) (lf 127005875314855)) (node (lf 114912858300559) (lf 14227767372) (lf 114912858300559) (lf 114912858300559)) (node (lf 8255266891) (lf 945860937054306354) (lf 8255266891) (lf 8255266891))) (node (node (lf 10537246853) (lf 3539325) (lf 8560226100085774745656) (lf 10537246853)) (node (lf 1548453) (lf 6420223628153316507676) (lf 1548453) (lf 1548453)) (node (lf 7852433491) (lf 1135026961187029056) (lf 7852433491) (lf 7852433491)) (node (lf 13724936103172250681444) (lf 1099000918718709842) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 1761431) (lf 107214061174830) (lf 1761431) (lf 1761431)) (node (lf 9076653868811560468630) (lf 100066832859176) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1810525) (lf 860285394489851912) (lf 1810525) (lf 1810525)) (node (lf 114852675792889672658288700) (lf 7748524298456525225992) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 8117288054694580748428) (lf 113262784528460) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 1630279) (lf 102266258800686) (lf 1630279) (lf 1630279)) (node (lf 876647) (lf 1044957719029415956) (lf 876647) (lf 876647)) (node (lf 3326217) (lf 9002956940865608237068) (lf 3326217) (lf 3326217)))) (node (node (node (lf 4764917767) (lf 3408215) (lf 6936804525309719674918) (lf 4764917767)) (node (lf 31338833174537) (lf 100059853537296) (lf 31338833174537) (lf 31338833174537)) (node (lf 44535523155985) (lf 131955757547606) (lf 44535523155985) (lf 44535523155985)) (node (lf 1957999) (lf 1004418177973239864) (lf 1957999) (lf 1957999))) (node (node (lf 1140973581) (lf 107214866432016) (lf 9002947960054632546364) (lf 1140973581)) (node (lf 8781505959233624260750) (lf 102265050841116) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 134705007206549) (lf 1080987063388209224) (lf 134705007206549) (lf 134705007206549)) (node (lf 8121147447) (lf 6051198663690790535176) (lf 8121147447) (lf 8121147447))) (node (node (lf 12416458889) (lf 1597516) (lf 12416458889) (lf 12416458889)) (node (lf 33539064422427) (lf 8264961092519480180776) (lf 33539064422427) (lf 33539064422427)) (node (lf 68725987057693) (lf 1098983321566609416) (lf 68725987057693) (lf 68725987057693)) (node (lf 9445872513900345000124) (lf 6051198665889813790732) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 1826977) (lf 1080977173353726030) (lf 1826977) (lf 1826977)) (node (lf 8486466157489704943750) (lf 1008901980485582894) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 860261) (lf 1004413778584485924) (lf 860261) (lf 860261)) (node (lf 3473695) (lf 9002776801278559600660) (lf 3473695) (lf 3473695)))) (node (node (node (lf 79791760605864921497911300) (lf 3490145) (lf 7674692304856976687146) (lf 79791760605864921497911300)) (node (lf 101716168335497) (lf 131948912050192) (lf 101716168335497) (lf 101716168335497)) (node (lf 62128917192721) (lf 1008906378532094006) (lf 62128917192721) (lf 62128917192721)) (node (lf 1974385) (lf 1098983325056270396) (lf 1974385) (lf 1974385))) (node (node (lf 10134659219) (lf 878301993364799516) (lf 9003002008747719229510) (lf 10134659219)) (node (lf 32439284424723) (lf 1080949679992602652) (lf 32439284424723) (lf 32439284424723)) (node (lf 1761493) (lf 1135024762163740748) (lf 1761493) (lf 1761493)) (node (lf 13872528070710259515496) (lf 6272640657369000624136) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 14698111123) (lf 1008913531129298998) (lf 14698111123) (lf 14698111123)) (node (lf 68723839311901) (lf 1134999473396121640) (lf 68723839311901) (lf 68723839311901)) (node (lf 1135030266232520916) (lf 909832137485139980) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 2023647) (lf 8560036924712169029644) (lf 2023647) (lf 2023647))) (node (node (lf 6510092321) (lf 1135026965952036954) (lf 6510092321) (lf 6510092321)) (node (lf 58829979639883) (lf 12214435894) (lf 58829979639883) (lf 58829979639883)) (node (lf 16040911047) (lf 860290894061338662) (lf 16040911047) (lf 16040911047)) (node (lf 3326251) (lf 8560136008302017871892) (lf 3326251) (lf 3326251)))))) (node (node (node (node (node (lf 90117) (lf 3162419) (lf 8560181044298291658772) (lf 90117)) (node (lf 319523) (lf 1117024662070427760) (lf 319523) (lf 319523)) (node (lf 12175328519692063694858) (lf 138550679928886) (lf 12175328519692063694858) (lf 12175328519692063694858)) (node (lf 9076870068535266164902) (lf 945860936248999974) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 11342520453) (lf 3228003) (lf 8117504234619358806058) (lf 11342520453)) (node (lf 128104447385737) (lf 119852807815184) (lf 128104447385737) (lf 128104447385737)) (node (lf 16107839694) (lf 1116992771199696950) (lf 16107839694) (lf 16107839694)) (node (lf 16175194321) (lf 1004417079401119814) (lf 16175194321) (lf 16175194321))) (node (node (lf 14161207443) (lf 927848736091652124) (lf 9002947967751213940810) (lf 14161207443)) (node (lf 11289920813158002606098) (lf 1080949679992668188) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 1843413) (lf 1117015860944044108) (lf 1843413) (lf 1843413)) (node (lf 16712130793) (lf 7453232278088559411208) (lf 16712130793) (lf 16712130793))) (node (node (lf 1286173) (lf 107214866546746) (lf 1286173) (lf 1286173)) (node (lf 16980091037) (lf 981877083783888936) (lf 16980091037) (lf 16980091037)) (node (lf 1135030266232471708) (lf 1004423672578670604) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 2105473) (lf 7305739392490930634764) (lf 2105473) (lf 2105473)))) (node (node (node (lf 1335435) (lf 3506497) (lf 7674593222366639472676) (lf 1335435)) (node (lf 30239724216359) (lf 92364077334544) (lf 30239724216359) (lf 30239724216359)) (node (lf 1695823) (lf 16107044928) (lf 1695823) (lf 1695823)) (node (lf 132506789404841) (lf 1004423674591936554) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 15944059559947) (lf 3424633) (lf 8117414170323392626744) (lf 15944059559947)) (node (lf 15772016811) (lf 981901273039798288) (lf 15772016811) (lf 15772016811)) (node (lf 133605092909203) (lf 117653516156992) (lf 133605092909203) (lf 133605092909203)) (node (lf 16577880243) (lf 1099000918181838922) (lf 16577880243) (lf 16577880243))) (node (node (lf 14295474325) (lf 954855485616750627) (lf 14295474325) (lf 14295474325)) (node (lf 93696104730989123407757334) (lf 9298140883638609985564) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 121510733373595) (lf 122609640030271) (lf 121510733373595) (lf 121510733373595)) (node (lf 16980599003) (lf 7748461248061741924360) (lf 16980599003) (lf 16980599003))) (node (node (lf 121506572230797) (lf 138551552344128) (lf 121506572230797) (lf 121506572230797)) (node (lf 1663171) (lf 8265096200508301541416) (lf 1663171) (lf 1663171)) (node (lf 106390194929471084095471648) (lf 1004406080929234964) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 3162371) (lf 9002902897670079692812) (lf 3162371) (lf 3162371)))) (node (node (node (lf 10000343173) (lf 3375437) (lf 8117477209723059650596) (lf 10000343173)) (node (lf 8486285992611741450374) (lf 524304) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 113813078204559) (lf 16643981388) (lf 113813078204559) (lf 113813078204559)) (node (lf 1925291) (lf 1098976173398417458) (lf 1925291) (lf 1925291))) (node (node (lf 3154255887) (lf 3506559) (lf 8560280143281303289912) (lf 3154255887)) (node (lf 3154468903) (lf 756690504405811228) (lf 3154468903) (lf 3154468903)) (node (lf 64327672045589) (lf 116553870311496) (lf 64327672045589) (lf 64327672045589)) (node (lf 139104933028083) (lf 1099005865245966440) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 14429905047) (lf 963877534318641198) (lf 14429905047) (lf 14429905047)) (node (lf 66524816023593) (lf 113260972589096) (lf 66524816023593) (lf 66524816023593)) (node (lf 51133398294605) (lf 891817738707189768) (lf 51133398294605) (lf 51133398294605)) (node (lf 139105067245789) (lf 8560199052099731406856) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 270363) (lf 123158389325900) (lf 270363) (lf 270363)) (node (lf 12027736550504854519879) (lf 116559910174766) (lf 12027736550504854519879) (lf 12027736550504854519879)) (node (lf 1925351) (lf 860280998322323492) (lf 1925351) (lf 1925351)) (node (lf 3457297) (lf 7748371182666264117268) (lf 3457297) (lf 3457297)))) (node (node (node (lf 11208302727) (lf 3359067) (lf 8117414160427787976742) (lf 11208302727)) (node (lf 7046766629) (lf 1116992771199516688) (lf 7046766629) (lf 7046766629)) (node (lf 53331750412305) (lf 131956428636256) (lf 53331750412305) (lf 53331750412305)) (node (lf 7449731119) (lf 1099000916973879352) (lf 7449731119) (lf 7449731119))) (node (node (lf 2214731789) (lf 113262784528400) (lf 7674755370644922777670) (lf 2214731789)) (node (lf 7583834159) (lf 123155772080156) (lf 7583834159) (lf 7583834159)) (node (lf 12618104422856248672326) (lf 1008919572671742028) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 16712130743) (lf 7674512142180183867400) (lf 16712130743) (lf 16712130743))) (node (node (lf 1269787) (lf 15033983072) (lf 1269787) (lf 1269787)) (node (lf 102816351084699) (lf 7822257249148155150376) (lf 102816351084699) (lf 102816351084699)) (node (lf 105180088500219139439820828) (lf 1004392886252634124) (lf 105180088500219139439820828) (lf 105180088500219139439820828)) (node (lf 115457138689183988937637950) (lf 7748299120674179547148) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 1237135) (lf 1080980471888609364) (lf 1237135) (lf 1237135)) (node (lf 57729259986953) (lf 1080959575597318190) (lf 57729259986953) (lf 57729259986953)) (node (lf 1892455) (lf 990896932388569124) (lf 1892455) (lf 1892455)) (node (lf 3227941) (lf 7453313349478921994260) (lf 3227941) (lf 3227941))))) (node (node (node (node (lf 155659) (lf 3424567) (lf 8117477200926966628372) (lf 155659)) (node (lf 1368227) (lf 783712100156669968) (lf 1368227) (lf 1368227)) (node (lf 1053955576127045770) (lf 116560715481146) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 66527500754985) (lf 1044940128051331110) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 5033271307) (lf 3178857) (lf 9002857882564526833714) (lf 5033271307)) (node (lf 1044928033423917192) (lf 138546787188752) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 1728595) (lf 1008908577555349562) (lf 1728595) (lf 1728595)) (node (lf 1153054011731804368) (lf 1044943978019749958) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 7748434236364146507923) (lf 1080971123422527516) (lf 8560280153176907939914) (lf 7748434236364146507923)) (node (lf 133603213598867) (lf 981870486714155036) (lf 133603213598867) (lf 133603213598867)) (node (lf 1794139) (lf 8265105228598277226574) (lf 1794139) (lf 1794139)) (node (lf 16712114361) (lf 8560036922513145774088) (lf 16712114361) (lf 16712114361))) (node (node (lf 33537050976269) (lf 1080966176089964602) (lf 33537050976269) (lf 33537050976269)) (node (lf 516155) (lf 1134999473396187176) (lf 516155) (lf 516155)) (node (lf 778327) (lf 1099000914021089292) (lf 778327) (lf 778327)) (node (lf 8658034801) (lf 8117396131735627300876) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 1089541) (lf 3195205) (lf 9002812838871671652388) (lf 1089541)) (node (lf 88859811120685952419553314) (lf 1116985074618007568) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 43435743043599) (lf 14227767368) (lf 43435743043599) (lf 43435743043599)) (node (lf 1117024664621465768) (lf 860288695843356722) (lf 1117024664621465768) (lf 1117024664621465768))) (node (node (lf 9887580933094851559428) (lf 3219847) (lf 8117459206319666413624) (lf 9887580933094851559428)) (node (lf 8633913991695749628042) (lf 1008923970718318608) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 8929188018558074372242) (lf 136347495530560) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 9224480056519836713138) (lf 1044949475577888848) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1237015) (lf 1008913530189774888) (lf 1237015) (lf 1237015)) (node (lf 135802102669479) (lf 783718698434543656) (lf 135802102669479) (lf 135802102669479)) (node (lf 138003407855771) (lf 1004384089891045384) (lf 138003407855771) (lf 138003407855771)) (node (lf 16846250203) (lf 7305757404690416893960) (lf 16846250203) (lf 16846250203))) (node (node (lf 103914654638221) (lf 117660831105096) (lf 103914654638221) (lf 103914654638221)) (node (lf 6778691661) (lf 9298140890235679752232) (lf 6778691661) (lf 6778691661)) (node (lf 15101304993) (lf 1004413777510744084) (lf 15101304993) (lf 15101304993)) (node (lf 3285391) (lf 8560199054298754662412) (lf 3285391) (lf 3285391)))) (node (node (node (lf 11074183301) (lf 3440975) (lf 8560226089090658467876) (lf 11074183301)) (node (lf 2751782949) (lf 14227767312) (lf 2751782949) (lf 2751782949)) (node (lf 8781650092566125297806) (lf 131955220676686) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 16846250155) (lf 891817741928415288) (lf 16846250155) (lf 16846250155))) (node (node (lf 11745222795) (lf 119859854393379) (lf 8560181066288524214332) (lf 11745222795)) (node (lf 131403384971431) (lf 8855193845887406506012) (lf 131403384971431) (lf 131403384971431)) (node (lf 14295916693) (lf 136347495530568) (lf 14295916693) (lf 14295916693)) (node (lf 136355885498580) (lf 6124949611188743929864) (lf 136355885498580) (lf 136355885498580))) (node (node (lf 1237129) (lf 1080971124630487086) (lf 1237129) (lf 1237129)) (node (lf 12416639145) (lf 123156577386536) (lf 12416639145) (lf 12416639145)) (node (lf 51133398229021) (lf 936853734980976648) (lf 51133398229021) (lf 51133398229021)) (node (lf 141304224719069) (lf 9002947931467330224136) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 221199) (lf 138551552344140) (lf 221199) (lf 221199)) (node (lf 127008023109831) (lf 136351119769646) (lf 127008023109831) (lf 127008023109831)) (node (lf 1990891) (lf 860288694903832612) (lf 1990891) (lf 1990891)) (node (lf 3293461) (lf 6789149498030877360148) (lf 3293461) (lf 3293461)))) (node (node (node (lf 11208417415) (lf 3539291) (lf 8560226090190170095654) (lf 11208417415)) (node (lf 3825541129) (lf 1008908577555300368) (lf 3825541129) (lf 3825541129)) (node (lf 44535388905489) (lf 138554572243056) (lf 44535388905489) (lf 44535388905489)) (node (lf 16175194287) (lf 936853738470637628) (lf 16175194287) (lf 16175194287))) (node (node (lf 1204243) (lf 123156241842192) (lf 8117504250012521594950) (lf 1204243)) (node (lf 7583637521) (lf 819740898383806492) (lf 7583637521) (lf 7583637521)) (node (lf 16577650899) (lf 981901273039798348) (lf 16577650899) (lf 16577650899)) (node (lf 16577781943) (lf 9002677715489687502856) (lf 16577781943) (lf 16577781943))) (node (node (lf 6107127819) (lf 16913031292) (lf 6107127819) (lf 6107127819)) (node (lf 9224227824150620029082) (lf 927833887450071080) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 139103053766869) (lf 860285394758287372) (lf 139103053766869) (lf 139103053766869)) (node (lf 2105567) (lf 7453223273088327909388) (lf 2105567) (lf 2105567))) (node (node (lf 1826959) (lf 1008923977362178134) (lf 1826959) (lf 1826959)) (node (lf 57729796874249) (lf 1080959575597350958) (lf 57729796874249) (lf 57729796874249)) (node (lf 7047274535) (lf 1098983323445657636) (lf 7047274535) (lf 7047274535)) (node (lf 3162407) (lf 8560117993903508357140) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 1204357) (lf 3359035) (lf 8560226080294565445652) (lf 1204357)) (node (lf 1315073083908046852) (lf 85766739034128) (lf 1315073083908046852) (lf 1315073083908046852)) (node (lf 44535388921869) (lf 138550948364346) (lf 44535388921869) (lf 44535388921869)) (node (lf 66528037642281) (lf 860285396771553322) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 11476770955) (lf 3285391) (lf 7748569357542543196210) (lf 11476770955)) (node (lf 1400875) (lf 119852807847952) (lf 1400875) (lf 1400875)) (node (lf 50033618214931) (lf 9150539925943575281722) (lf 50033618214931) (lf 50033618214931)) (node (lf 7986896979) (lf 936859785985917002) (lf 7986896979) (lf 7986896979))) (node (node (lf 1243039678521843730) (lf 11275624488) (lf 9002956978249003581520) (lf 1243039678521843730)) (node (lf 1089973376418857106) (lf 1134992876326453276) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 67626206978123) (lf 9298167939321234718810) (lf 67626206978123) (lf 67626206978123)) (node (lf 2056315) (lf 8560054936911655288840) (lf 2056315) (lf 2056315))) (node (node (lf 85837127663781805736280084) (lf 113262784528448) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1564855) (lf 1008898681950797864) (lf 1564855) (lf 1564855)) (node (lf 1827031) (lf 1004393986301149204) (lf 1827031) (lf 1827031)) (node (lf 8657838145) (lf 7674692288364302270476) (lf 8657838145) (lf 8657838145)))) (node (node (node (lf 73733) (lf 3162439) (lf 8117396144929766834212) (lf 73733)) (node (lf 96218610196615) (lf 95661806960656) (lf 96218610196615) (lf 96218610196615)) (node (lf 100949364644899552838074382) (lf 16643981384) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 1925227) (lf 1004413779524010034) (lf 1925227) (lf 1925227))) (node (node (lf 9887797112474035109892) (lf 3416479) (lf 8117477220718175928376) (lf 9887797112474035109892)) (node (lf 1548459) (lf 1117015860944044048) (lf 1548459) (lf 1548459)) (node (lf 6241820755) (lf 1117009263874179136) (lf 6241820755) (lf 6241820755)) (node (lf 68727597867109) (lf 1004423677276291154) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 1237139) (lf 13087653934) (lf 1237139) (lf 1237139)) (node (lf 9076653869361651925158) (lf 8264925063722461151272) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 9224371956933029675162) (lf 1004393985495842824) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 2072701) (lf 8560136001704948105224) (lf 2072701) (lf 2072701))) (node (node (lf 121506572181645) (lf 131954482479176) (lf 121506572181645) (lf 121506572181645)) (node (lf 1459221259950292996) (lf 9150666016837537234984) (lf 1459221259950292996) (lf 1459221259950292996)) (node (lf 843877) (lf 1004418175557320724) (lf 843877) (lf 843877)) (node (lf 3211529) (lf 8560226075896518934540) (lf 3211529) (lf 3211529)))) (node (node (node (lf 2617319431) (lf 3211601) (lf 9003001990056021557284) (lf 2617319431)) (node (lf 3825541159) (lf 16107044880) (lf 3825541159) (lf 3825541159)) (node (lf 44535523156041) (lf 131955623329876) (lf 44535523156041) (lf 44535523156041)) (node (lf 2072811) (lf 936853738202202168) (lf 2072811) (lf 2072811))) (node (node (lf 13892968591) (lf 1335312) (lf 7748569363040101335100) (lf 13892968591)) (node (lf 1071961176664260774) (lf 783712101364776988) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 16443482325) (lf 1080977167783411784) (lf 16443482325) (lf 16443482325)) (node (lf 8121147507) (lf 7674476113383164837896) (lf 8121147507) (lf 8121147507))) (node (node (lf 12416360585) (lf 1335360) (lf 12416360585) (lf 12416360585)) (node (lf 1531963) (lf 819747495453573160) (lf 1531963) (lf 1531963)) (node (lf 53332555767837) (lf 990896930509520904) (lf 53332555767837) (lf 53332555767837)) (node (lf 16980549821) (lf 8560280116893024223240) (lf 16980549821) (lf 16980549821))) (node (node (lf 1319063) (lf 1008919577168183374) (lf 1319063) (lf 1319063)) (node (lf 963883583311200390) (lf 95662343979054) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 1990819) (lf 891817740586237988) (lf 1990819) (lf 1990819)) (node (lf 3490077) (lf 9002758786880050085908) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1122313) (lf 3408225) (lf 9003056034351061729318) (lf 1122313)) (node (lf 101716168335525) (lf 116553870213136) (lf 101716168335525) (lf 101716168335525)) (node (lf 62128917192777) (lf 100060658925622) (lf 62128917192777) (lf 62128917192777)) (node (lf 16040911023) (lf 1004423675799896124) (lf 16040911023) (lf 16040911023))) (node (node (lf 3422773267) (lf 136352529055760) (lf 8560235114981610897478) (lf 3422773267)) (node (lf 1369155862459121680) (lf 85767007764508) (lf 1369155862459121680) (lf 1369155862459121680)) (node (lf 118211661586583) (lf 1008923970718318668) (lf 118211661586583) (lf 118211661586583)) (node (lf 66528440393833) (lf 7674584199774221926408) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 12550643867) (lf 954870335600754742) (lf 12550643867) (lf 12550643867)) (node (lf 35738222026781) (lf 1008898681950699560) (lf 35738222026781) (lf 35738222026781)) (node (lf 123709890928797) (lf 860290892316508172) (lf 123709890928797) (lf 123709890928797)) (node (lf 2056415) (lf 9002749775282748817420) (lf 2056415) (lf 2056415))) (node (node (lf 6509830173) (lf 1008926176385433690) (lf 6509830173) (lf 6509830173)) (node (lf 58829174317131) (lf 102266795671606) (lf 58829174317131) (lf 58829174317131)) (node (lf 16577798375) (lf 1004400584578973734) (lf 16577798375) (lf 16577798375)) (node (lf 3162411) (lf 7674692292762348781588) (lf 3162411) (lf 3162411))))) (node (node (node (node (lf 1204359) (lf 3326269) (lf 8560280123490093989908) (lf 1204359)) (node (lf 1315106069256880132) (lf 819747494782369808) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 6241787981) (lf 14227767360) (lf 6241787981) (lf 6241787981)) (node (lf 108807456308923179341512744) (lf 1004413778987139114) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 11476885643) (lf 3277173) (lf 9003001997752602951730) (lf 11476885643)) (node (lf 10994736874783047434250) (lf 138546787221520) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 133605361361107) (lf 136347495497792) (lf 133605361361107) (lf 133605361361107)) (node (lf 16846332147) (lf 1004423676739420234) (lf 16846332147) (lf 16846332147))) (node (node (lf 10537312403) (lf 107213658521640) (lf 8560280157574954451026) (lf 10537312403)) (node (lf 31339772796951) (lf 8265096193911231774748) (lf 31339772796951) (lf 31339772796951)) (node (lf 104576584825608357357895706) (lf 122606552866852) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 8255135803) (lf 6936804508817045258248) (lf 8255135803) (lf 8255135803))) (node (node (lf 86322065875085) (lf 123156241842240) (lf 86322065875085) (lf 86322065875085)) (node (lf 4362543137) (lf 7822347321140702724136) (lf 4362543137) (lf 4362543137)) (node (lf 70925010313249) (lf 1004400583371014164) (lf 70925010313249) (lf 70925010313249)) (node (lf 17249018097) (lf 7453376395475658784780) (lf 17249018097) (lf 17249018097)))) (node (node (node (lf 2483200005) (lf 3424585) (lf 7674737337554715590692) (lf 2483200005)) (node (lf 100617059360903) (lf 1008901980485435408) (lf 100617059360903) (lf 100617059360903)) (node (lf 131405666967751) (lf 14362001484) (lf 131405666967751) (lf 131405666967751)) (node (lf 7181262891) (lf 1004418177570586674) (lf 7181262891) (lf 7181262891))) (node (node (lf 85771370446980) (lf 3359103) (lf 9002947957855609290808) (lf 85771370446980)) (node (lf 1351821) (lf 92369446043676) (lf 1351821) (lf 1351821)) (node (lf 5704933397) (lf 1117015860944044096) (lf 5704933397) (lf 5704933397)) (node (lf 13724936103172250681428) (lf 1044956072647655516) (lf 13724936103172250681428) (lf 13724936103172250681428))) (node (node (lf 12282159251) (lf 107214061240366) (lf 12282159251) (lf 12282159251)) (node (lf 1515577) (lf 102265856147496) (lf 1515577) (lf 1515577)) (node (lf 53332555817045) (lf 860288693024784392) (lf 53332555817045) (lf 53332555817045)) (node (lf 14020102025499227422780) (lf 8117459179931387346952) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 8117414157133615939732) (lf 116553870311459) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 47834058006599) (lf 11677466670) (lf 47834058006599) (lf 47834058006599)) (node (lf 942183) (lf 1098983322371915796) (lf 942183) (lf 942183)) (node (lf 3178765) (lf 8560280119092047478796) (lf 3178765) (lf 3178765)))) (node (node (node (lf 4765048839) (lf 3424599) (lf 7305739406784581795878) (lf 4765048839)) (node (lf 57728185999399) (lf 100060390408208) (lf 57728185999399) (lf 57728185999399)) (node (lf 53331750412361) (lf 123159932829786) (lf 53331750412361) (lf 53331750412361)) (node (lf 7584211023) (lf 990896933730746424) (lf 7584211023) (lf 7584211023))) (node (node (lf 1140973577) (lf 13086752784) (lf 8117513251714218213436) (lf 1140973577)) (node (lf 4362461225) (lf 10469507100) (lf 4362461225) (lf 4362461225)) (node (lf 1098999269653364884) (lf 1135030259721961544) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 7986667575) (lf 6124985639985762959368) (lf 7986667575) (lf 7986667575))) (node (node (lf 1319049) (lf 13826023502) (lf 1319049) (lf 1319049)) (node (lf 94905178124558541550665754) (lf 8855256902879259574312) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 68725718556749) (lf 1099000913752653832) (lf 68725718556749) (lf 68725718556749)) (node (lf 1056891) (lf 6789068428839538032652) (lf 1056891) (lf 1056891))) (node (node (lf 1269911) (lf 1135020368882270286) (lf 1269911) (lf 1269911)) (node (lf 5436416071) (lf 1080959575597252654) (lf 5436416071) (lf 5436416071)) (node (lf 7047258149) (lf 936853736860024868) (lf 7047258149) (lf 7047258149)) (node (lf 3490079) (lf 7748434233061047418900) (lf 3490079) (lf 3490079)))) (node (node (node (lf 9740205152082650513412) (lf 3514795) (lf 8117414162626811232298) (lf 9740205152082650513412)) (node (lf 128105521160359) (lf 136347495432208) (lf 128105521160359) (lf 128105521160359)) (node (lf 101553901350691461298487368) (lf 1080963973643763766) (lf 101553901350691461298487368) (lf 101553901350691461298487368)) (node (lf 7584211049) (lf 1099000917242314812) (lf 7584211049) (lf 7584211049))) (node (node (lf 10403094675) (lf 878304192388087836) (lf 9003056051943247773766) (lf 10403094675)) (node (lf 63225878470707) (lf 1116978477548437532) (lf 63225878470707) (lf 63225878470707)) (node (lf 16711950551) (lf 1008926169741606988) (lf 16711950551) (lf 16711950551)) (node (lf 13872528070710259515448) (lf 6567788562548890320904) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 12550627467) (lf 1080963977066709046) (lf 12550627467) (lf 12550627467)) (node (lf 1423205656265465884) (lf 92364077596712) (lf 1423205656265465884) (lf 1423205656265465884)) (node (lf 1008927827197329564) (lf 1004413776973873164) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 2023615) (lf 7674611223571009454092) (lf 2023615) (lf 2023615))) (node (node (lf 1319069) (lf 1080987066810892384) (lf 1319069) (lf 1319069)) (node (lf 12175328519692063703115) (lf 116560447045686) (lf 12175328519692063703115) (lf 12175328519692063703115)) (node (lf 16040911015) (lf 891817740720455718) (lf 16040911015) (lf 16040911015)) (node (lf 3359023) (lf 9002857866071852417044) (lf 3359023) (lf 3359023)))))) (node (node (node (node (node (lf 155653) (lf 3227955) (lf 9002902902068126203924) (lf 155653)) (node (lf 352291) (lf 1135039058432458864) (lf 352291) (lf 352291)) (node (lf 120410416439435) (lf 12482773050) (lf 120410416439435) (lf 120410416439435)) (node (lf 1908841) (lf 1004418176765280294) (lf 1908841) (lf 1908841))) (node (node (lf 92368171745412) (lf 3260771) (lf 8560226092389193351210) (lf 92368171745412)) (node (lf 128105521160329) (lf 123151745351696) (lf 128105521160329) (lf 128105521160329)) (node (lf 131956429430990) (lf 1135007169977614390) (lf 131956429430990) (lf 131956429430990)) (node (lf 17248952553) (lf 1004418178912763974) (lf 17248952553) (lf 17248952553))) (node (node (lf 12013756563) (lf 963877533110681628) (lf 8117513259410799607882) (lf 12013756563)) (node (lf 11289920815357025861650) (lf 1116978477548503068) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 2040021) (lf 1135030259721961548) (lf 2040021) (lf 2040021)) (node (lf 141303956283625) (lf 7674593206973476683784) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 51129237069837) (lf 927848738104918074) (lf 51129237069837) (lf 51129237069837)) (node (lf 138551150198940) (lf 1008898681950765096) (lf 138551150198940) (lf 138551150198940)) (node (lf 1826911) (lf 1044940126306500620) (lf 1826911) (lf 1826911)) (node (lf 8658067577) (lf 7453313345080875483148) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 1597579) (lf 3522881) (lf 8560036937906308562980) (lf 1597579)) (node (lf 30239724199943) (lf 954855485616750608) (lf 30239724199943) (lf 30239724199943)) (node (lf 44535523139655) (lf 16643981376) (lf 44535523139655) (lf 44535523139655)) (node (lf 136904835915945) (lf 1044940128319766570) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 42332338626571) (lf 3449251) (lf 8560136028093227171896) (lf 42332338626571)) (node (lf 12550758539) (lf 1008922871206674448) (lf 12550758539) (lf 12550758539)) (node (lf 133605361344659) (lf 119852807848000) (lf 133605361344659) (lf 133605361344659)) (node (lf 16846315731) (lf 1004418179583852624) (lf 16846315731) (lf 16846315731))) (node (node (lf 14295408773) (lf 954870334661230632) (lf 14295408773) (lf 14295408773)) (node (lf 101717107957927) (lf 9298167905236374257692) (lf 101717107957927) (lf 101717107957927)) (node (lf 138003542139035) (lf 860264503768612872) (lf 138003542139035) (lf 138003542139035)) (node (lf 16980598971) (lf 8117396129536604045320) (lf 16980598971) (lf 16980598971))) (node (node (lf 121508719730843) (lf 13086851144) (lf 121508719730843) (lf 121508719730843)) (node (lf 1728707) (lf 8855392010868080934952) (lf 1728707) (lf 1728707)) (node (lf 12987084341976450596896) (lf 891817739512496148) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 3187075) (lf 7674755338759085572108) (lf 3187075) (lf 3187075)))) (node (node (node (lf 11074084997) (lf 3457357) (lf 8560199067492894195748) (lf 11074084997)) (node (lf 8486322021408760414342) (lf 589840) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 131405532717199) (lf 16912449612) (lf 131405532717199) (lf 131405532717199)) (node (lf 16040943819) (lf 1098983324385181746) (lf 16040943819) (lf 16040943819))) (node (node (lf 5301739535) (lf 1597475) (lf 9003002001051137835064) (lf 5301739535)) (node (lf 7449468971) (lf 7600815248872875294748) (lf 7449468971) (lf 7449468971)) (node (lf 7852433429) (lf 119852807848008) (lf 7852433429) (lf 7852433429)) (node (lf 139104664576213) (lf 1099005867393450088) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 10134659209) (lf 981891932828155950) (lf 10134659209) (lf 10134659209)) (node (lf 1405158271937331240) (lf 116559507521576) (lf 1405158271937331240) (lf 1405158271937331240)) (node (lf 68725718605909) (lf 1004411577682149384) (lf 68725718605909) (lf 68725718605909)) (node (lf 16980599005) (lf 7748569334452799012872) (lf 16980599005) (lf 16980599005))) (node (node (lf 270359) (lf 131952334995532) (lf 270359) (lf 270359)) (node (lf 12027736546106405347334) (lf 117659421818926) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 1990887) (lf 1004396186398179364) (lf 1990887) (lf 1990887)) (node (lf 3178773) (lf 8117306064141126238228) (lf 3178773) (lf 3178773)))) (node (node (node (lf 13355786375) (lf 3391835) (lf 8560136018197622521894) (lf 13355786375)) (node (lf 31338833158153) (lf 102258876825616) (lf 31338833158153) (lf 31338833158153)) (node (lf 62127843434513) (lf 136354475212896) (lf 62127843434513) (lf 62127843434513)) (node (lf 16175194347) (lf 891817742196850748) (lf 16175194347) (lf 16175194347))) (node (node (lf 5435957261) (lf 116561319460880) (lf 7748542346939895201862) (lf 5435957261)) (node (lf 7583686673) (lf 131951865233436) (lf 7583686673) (lf 7583686673)) (node (lf 12618104422856248672278) (lf 1080977167783411788) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 16577880279) (lf 7748299118475156291592) (lf 16577880279) (lf 16577880279))) (node (node (lf 3959660571) (lf 16107724912) (lf 3959660571) (lf 3959660571)) (node (lf 138001260109995) (lf 8264979106917989695528) (lf 138001260109995) (lf 138001260109995)) (node (lf 123709890978005) (lf 860278797688422412) (lf 123709890978005) (lf 123709890978005)) (node (lf 2105595) (lf 9002677717688710758412) (lf 2105595) (lf 2105595))) (node (node (lf 1564823) (lf 1117009268907638868) (lf 1564823) (lf 1564823)) (node (lf 7047094345) (lf 1135002771931070510) (lf 7047094345) (lf 7047094345)) (node (lf 7449944167) (lf 1004423674189283364) (lf 7449944167) (lf 7449944167)) (node (lf 3260709) (lf 7674674278363839266836) (lf 3260709) (lf 3260709))))) (node (node (node (node (lf 9518673074317735018500) (lf 3506487) (lf 9002920916466635718676) (lf 9518673074317735018500)) (node (lf 1400995) (lf 10469212176) (lf 1400995) (lf 1400995)) (node (lf 1053962173196812426) (lf 123157785346106) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 57731273269289) (lf 1044957720237375526) (lf 57731273269289) (lf 57731273269289))) (node (node (lf 5033517067) (lf 3211625) (lf 8560181060790966075442) (lf 5033517067)) (node (lf 8560118005452542083208) (lf 113254932774928) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 50033618231379) (lf 1008908577555447866) (lf 50033618231379) (lf 50033618231379)) (node (lf 1990771) (lf 1044957722384859206) (lf 1990771) (lf 1990771))) (node (node (lf 1220629) (lf 1135014318951071772) (lf 9003002010946742485066) (lf 1220629)) (node (lf 837769598262853778) (lf 1008892084881031196) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 51133398278219) (lf 9298140914424935563348) (lf 51133398278219) (lf 51133398278219)) (node (lf 17249018089) (lf 9002758780282980319240) (lf 17249018089) (lf 17249018089))) (node (node (lf 51129237020685) (lf 1135014320964337722) (lf 51129237020685) (lf 51129237020685)) (node (lf 516151) (lf 927833887450169384) (lf 516151) (lf 516151)) (node (lf 778319) (lf 860277698713649172) (lf 778319) (lf 778319)) (node (lf 8658034785) (lf 8560117989505461846028) (lf 8658034785) (lf 8658034785)))) (node (node (node (lf 872488965) (lf 3260741) (lf 6936804524210208047140) (lf 872488965)) (node (lf 88859811084653856798556166) (lf 1134999473395925008) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 100948774286038799349235726) (lf 14362001480) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 131957033582760) (lf 860290894866645042) (lf 131957033582760) (lf 131957033582760))) (node (node (lf 81000833945388945089052676) (lf 3244411) (lf 8560181064089500958776) (lf 81000833945388945089052676)) (node (lf 11476967565) (lf 1008926169741606928) (lf 11476967565) (lf 11476967565)) (node (lf 8929206032956583854226) (lf 138546787221568) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 2007157) (lf 1044957723055947856) (lf 2007157) (lf 2007157))) (node (node (lf 5838659603) (lf 1080971124227833896) (lf 5838659603) (lf 5838659603)) (node (lf 100617327796375) (lf 783718698971414568) (lf 100617327796375) (lf 100617327796375)) (node (lf 138003407790235) (lf 860277697908342792) (lf 138003407790235) (lf 138003407790235)) (node (lf 16846250171) (lf 7453331357280361742344) (lf 16846250171) (lf 16846250171))) (node (node (lf 121506840682637) (lf 119859854393416) (lf 121506840682637) (lf 121506840682637)) (node (lf 5704884229) (lf 8855446054063609479208) (lf 5704884229) (lf 5704884229)) (node (lf 17248821457) (lf 936853735786283028) (lf 17248821457) (lf 17248821457)) (node (lf 3293443) (lf 9002920912068589207564) (lf 3293443) (lf 3293443)))) (node (node (node (lf 738671712145571973) (lf 3457359) (lf 9002947946860493013028) (lf 738671712145571973)) (node (lf 31338833174565) (lf 14362001424) (lf 31338833174565) (lf 31338833174565)) (node (lf 8781650092566125265038) (lf 136353267253326) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 15772246187) (lf 1004411580903374904) (lf 15772246187) (lf 15772246187))) (node (node (lf 13892706443) (lf 107213658325008) (lf 7674755365147364638780) (lf 13892706443)) (node (lf 131403384971407) (lf 9150341751067296202780) (lf 131403384971407) (lf 131403384971407)) (node (lf 134705007206611) (lf 138546787221576) (lf 134705007206611) (lf 134705007206611)) (node (lf 138554908754132) (lf 6789032397843495747592) (lf 138554908754132) (lf 138554908754132))) (node (node (lf 1515671) (lf 1135014320159031342) (lf 1515671) (lf 1515671)) (node (lf 16711622839) (lf 131952670539816) (lf 16711622839) (lf 16711622839)) (node (lf 68725718605853) (lf 1004417075240370184) (lf 68725718605853) (lf 68725718605853)) (node (lf 17249050845) (lf 8117513223126915891208) (lf 17249050845) (lf 17249050845))) (node (node (lf 188431) (lf 954876383787122766) (lf 188431) (lf 188431)) (node (lf 118211393151111) (lf 138550143057966) (lf 118211393151111) (lf 118211393151111)) (node (lf 1925315) (lf 1004403882979688484) (lf 1925315) (lf 1925315)) (node (lf 3326229) (lf 6936723450620822208532) (lf 3326229) (lf 3326229)))) (node (node (node (lf 13355901063) (lf 3277149) (lf 8560235097389424853030) (lf 13355901063)) (node (lf 7046897705) (lf 4832362512) (lf 7046897705) (lf 7046897705)) (node (lf 62128917192781) (lf 138555109113976) (lf 62128917192781) (lf 62128917192781)) (node (lf 16040943823) (lf 945860937725395004) (lf 16040943823) (lf 16040943823))) (node (node (lf 3422724115) (lf 123158389325840) (lf 8560226107782356140102) (lf 3422724115)) (node (lf 7583834129) (lf 819740899189112860) (lf 7583834129) (lf 7583834129)) (node (lf 14430134423) (lf 1008922871206674508) (lf 14430134423) (lf 14430134423)) (node (lf 16577650871) (lf 6125057697579801018376) (lf 16577650871) (lf 16577650871))) (node (node (lf 6107389979) (lf 107214598045750) (lf 6107389979) (lf 6107389979)) (node (lf 9224227824150619963546) (lf 954855485616947240) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 121510733455517) (lf 1004400582834143244) (lf 121510733455517) (lf 121510733455517)) (node (lf 2105535) (lf 7674584201973245181964) (lf 2105535) (lf 2105535))) (node (node (lf 8191210140627507527822) (lf 1080981569252753494) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 12101532530700077023240) (lf 1135002771931103278) (lf 12101532530700077023240) (lf 12101532530700077023240)) (node (lf 7449927751) (lf 1099000915631702052) (lf 7449927751) (lf 7449927751)) (node (lf 3211559) (lf 9002839851673342902292) (lf 3211559) (lf 3211559))))) (node (node (node (node (lf 1335429) (lf 3506491) (lf 9002947938064399990804) (lf 1335429)) (node (lf 1315106069458231330) (lf 1080949679992307728) (lf 1315106069458231330) (lf 1315106069458231330)) (node (lf 6241755211) (lf 589888) (lf 6241755211) (lf 6241755211)) (node (lf 66527500509225) (lf 860288695306485802) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 13624254603) (lf 3457393) (lf 8117504239017405317170) (lf 13624254603)) (node (lf 32438747488267) (lf 123151745384464) (lf 32438747488267) (lf 32438747488267)) (node (lf 12470512453668972429395) (lf 5100863552) (lf 12470512453668972429395) (lf 12470512453668972429395)) (node (lf 8255332435) (lf 1004417079669555274) (lf 8255332435) (lf 8255332435))) (node (node (lf 1243039678052057092) (lf 13087604776) (lf 8560280156475442823248) (lf 1243039678052057092)) (node (lf 8929061901273685835922) (lf 7896134290838605381660) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 67626072694859) (lf 122604673818632) (lf 67626072694859) (lf 67626072694859)) (node (lf 8389615707) (lf 7305712368694143107080) (lf 8389615707) (lf 8389615707))) (node (node (lf 85837127663781805736280076) (lf 116561319460928) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1564847) (lf 1080956277062467624) (lf 1564847) (lf 1564847)) (node (lf 1827023) (lf 860280997248581652) (lf 1827023) (lf 1827023)) (node (lf 17249050873) (lf 8117414146134136815628) (lf 17249050873) (lf 17249050873)))) (node (node (node (lf 1409392645) (lf 3293511) (lf 8560118002699601379364) (lf 1409392645)) (node (lf 127005338443943) (lf 95662343831568) (lf 127005338443943) (lf 127005338443943)) (node (lf 114912858300615) (lf 16912449608) (lf 114912858300615) (lf 114912858300615)) (node (lf 7449960523) (lf 936853737799548978) (lf 7449960523) (lf 7449960523))) (node (node (lf 9887797112474236461060) (lf 3441021) (lf 7748569360841078079544) (lf 9887797112474236461060)) (node (lf 1400973) (lf 1135030259721961488) (lf 1400973) (lf 1400973)) (node (lf 64327672045651) (lf 1135023662652096576) (lf 64327672045651) (lf 64327672045651)) (node (lf 68727597867093) (lf 1044957723190165586) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 1237127) (lf 878301994572759086) (lf 1237127) (lf 1237127)) (node (lf 9076653869361651925142) (lf 8855220874082240544808) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 9224371956933029609626) (lf 860280996443275272) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 68727329235005) (lf 9002857859474782650376) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 121508719730837) (lf 136352529055816) (lf 121508719730837) (lf 121508719730837)) (node (lf 1459221260487163908) (lf 9298239969427482083368) (lf 1459221260487163908) (lf 1459221260487163908)) (node (lf 876645) (lf 1004423673115541524) (lf 876645) (lf 876645)) (node (lf 3227913) (lf 9002947933666353479692) (lf 3227913) (lf 3227913)))) (node (node (node (lf 4764803079) (lf 3162451) (lf 9003056033251550101540) (lf 4764803079)) (node (lf 2751782921) (lf 16643981328) (lf 2751782921) (lf 2751782921)) (node (lf 53331750412365) (lf 136353669906516) (lf 53331750412365) (lf 53331750412365)) (node (lf 2072817) (lf 1004417078461595704) (lf 2072817) (lf 2072817))) (node (node (lf 927837190347636870) (lf 1597456) (lf 8117504244514963456060) (lf 927837190347636870)) (node (lf 1071961176664260750) (lf 8855220867485170778140) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 14832803989) (lf 1008922871206674504) (lf 14832803989) (lf 14832803989)) (node (lf 8121147495) (lf 8117197971152999383048) (lf 8121147495) (lf 8121147495))) (node (node (lf 1220745) (lf 1597504) (lf 1220745) (lf 1220745)) (node (lf 33539064487979) (lf 819747495990444072) (lf 33539064487979) (lf 33539064487979)) (node (lf 68725987057741) (lf 1004423672310235144) (lf 68725987057741) (lf 68725987057741)) (node (lf 139104664395965) (lf 9003001974662858768392) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 1319055) (lf 1008919579315667022) (lf 1319055) (lf 1319055)) (node (lf 1035941177349128326) (lf 95662612414510) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1089999768120737954) (lf 1004411579561197604) (lf 1089999768120737954) (lf 1089999768120737954)) (node (lf 3522845) (lf 6789167512429386874900) (lf 3522845) (lf 3522845)))) (node (node (node (lf 40134926016521) (lf 3440993) (lf 9002812842170206535722) (lf 40134926016521)) (node (lf 92919941079177) (lf 117653516058640) (lf 92919941079177) (lf 92919941079177)) (node (lf 53331750363153) (lf 927841584031465526) (lf 53331750363153) (lf 53331750363153)) (node (lf 16040714415) (lf 1044940129527726140) (lf 16040714415) (lf 16040714415))) (node (node (lf 5570256915) (lf 138551552344080) (lf 9002956972751445442630) (lf 5570256915)) (node (lf 1369155863667081232) (lf 981870486714056732) (lf 1369155863667081232) (lf 1369155863667081232)) (node (lf 9076798001593970114710) (lf 1080981565829988428) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 70926621122665) (lf 8117306057544056471560) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 14698127515) (lf 963877534855512118) (lf 14698127515) (lf 14698127515)) (node (lf 68723839311931) (lf 1080956277062369320) (lf 68723839311931) (lf 68723839311931)) (node (lf 139103322218653) (lf 891817738975625228) (lf 139103322218653) (lf 139103322218653)) (node (lf 2056383) (lf 6789149493632830849036) (lf 2056383) (lf 2056383))) (node (node (lf 4362346513) (lf 1080983768276009050) (lf 4362346513) (lf 4362346513)) (node (lf 58829979623499) (lf 12214337590) (lf 58829979623499) (lf 58829979623499)) (node (lf 15638257863) (lf 860288695038050342) (lf 15638257863) (lf 15638257863)) (node (lf 3195179) (lf 7748479269057321205780) (lf 3195179) (lf 3195179))))) (node (node (node (node (lf 1335431) (lf 3350935) (lf 9003001981259928535060) (lf 1335431)) (node (lf 11342749829) (lf 837761893560287248) (lf 11342749829) (lf 11342749829)) (node (lf 5436448781) (lf 14362001472) (lf 5436448781) (lf 5436448781)) (node (lf 108807751456828358694338600) (lf 936853737262678058) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 13624369291) (lf 3309941) (lf 9003056040948131495986) (lf 13624369291)) (node (lf 10994736881380117200906) (lf 954876376337989648) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 120410819158163) (lf 138546787188800) (lf 120410819158163) (lf 120410819158163)) (node (lf 16443662547) (lf 1044946177043005514) (lf 16443662547) (lf 16443662547))) (node (node (lf 14295408787) (lf 107213658587176) (lf 9003002015344788996178) (lf 14295408787)) (node (lf 65424767508531) (lf 9150539909450900865052) (lf 65424767508531) (lf 65424767508531)) (node (lf 121510733439179) (lf 122606687084582) (lf 121510733439179) (lf 121510733439179)) (node (lf 114248065300118170422165562) (lf 7305739390291907379208) (lf 114248065300118170422165562) (lf 114248065300118170422165562))) (node (node (lf 103914386186389) (lf 123158389325888) (lf 103914386186389) (lf 103914386186389)) (node (lf 8657575993) (lf 8855364989270316662824) (lf 8657575993) (lf 8657575993)) (node (lf 12987084341976450695248) (lf 860288693830090772) (lf 12987084341976450695248) (lf 12987084341976450695248)) (node (lf 17249018081) (lf 7674737324360576057356) (lf 17249018081) (lf 17249018081)))) (node (node (node (lf 172037) (lf 3457353) (lf 8117459195324550135844) (lf 172037)) (node (lf 127005875364007) (lf 1080959575597105168) (lf 127005875364007) (lf 127005875364007)) (node (lf 114912858267791) (lf 14630469708) (lf 114912858267791) (lf 114912858267791)) (node (lf 1958123) (lf 990896933328093234) (lf 1958123) (lf 1958123))) (node (node (lf 1171471) (lf 3383707) (lf 8117513249515194957880) (lf 1171471)) (node (lf 1548429) (lf 6715371533333206204444) (lf 1548429) (lf 1548429)) (node (lf 64327135158293) (lf 1135030259721961536) (lf 64327135158293) (lf 64327135158293)) (node (lf 13724918087124272316500) (lf 1044957723861254236) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 14429642899) (lf 107214061273134) (lf 14429642899) (lf 14429642899)) (node (lf 35737953558569) (lf 11274813480) (lf 35737953558569) (lf 35737953558569)) (node (lf 53332555817037) (lf 1004403881100640264) (lf 53332555817037) (lf 53332555817037)) (node (lf 14020088513050675216444) (lf 8560181037701221892104) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 8117414157133615939724) (lf 116561319460940) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 43435608825863) (lf 11677532206) (lf 43435608825863) (lf 43435608825863)) (node (lf 942187) (lf 1099000914557960212) (lf 942187) (lf 942187)) (node (lf 3244301) (lf 9003001976861882023948) (lf 3244301) (lf 3244301)))) (node (node (node (lf 79187223900077411688054791) (lf 3473751) (lf 7674674288259443916838) (lf 79187223900077411688054791)) (node (lf 57727112241161) (lf 100060658843664) (lf 57727112241161) (lf 57727112241161)) (node (lf 62127843434569) (lf 131956025983066) (lf 62127843434569) (lf 62127843434569)) (node (lf 7584210991) (lf 1004423675531460664) (lf 7584210991) (lf 7584210991))) (node (node (lf 18143082815497) (lf 13086818320) (lf 9002956967253887303740) (lf 18143082815497)) (node (lf 3154452497) (lf 10469572636) (lf 3154452497) (lf 3154452497)) (node (lf 1761367) (lf 954876376337989708) (lf 1761367) (lf 1761367)) (node (lf 16712130803) (lf 6789068426640514777096) (lf 16712130803) (lf 16712130803))) (node (node (lf 1515681) (lf 14228676692) (lf 1515681) (lf 1515681)) (node (lf 94905178124558541550600218) (lf 837761893963087912) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 51132995575837) (lf 860268902083624972) (lf 51132995575837) (lf 51132995575837)) (node (lf 1056879) (lf 6936642381429482881036) (lf 1056879) (lf 1056879))) (node (node (lf 1269903) (lf 963886881576763476) (lf 1269903) (lf 1269903)) (node (lf 7047028807) (lf 1135002771931004974) (lf 7047028807) (lf 7047028807)) (node (lf 958565) (lf 1004417077119418404) (lf 958565) (lf 958565)) (node (lf 3522847) (lf 9002812830075578630164) (lf 3522847) (lf 3522847)))) (node (node (node (lf 9740205152083120300038) (lf 3539297) (lf 7674737340853250474026) (lf 9740205152083120300038)) (node (lf 128104447402121) (lf 5100863504) (lf 128104447402121) (lf 128104447402121)) (node (lf 132506252353743) (lf 1135007169977516086) (lf 132506252353743) (lf 132506252353743)) (node (lf 7584161873) (lf 909835989198389318) (lf 7584161873) (lf 7584161873))) (node (node (lf 12013707411) (lf 107212853215260) (lf 7748569370736682729546) (lf 12013707411)) (node (lf 63225878437907) (lf 1134992876326354972) (lf 63225878437907) (lf 63225878437907)) (node (lf 1843415) (lf 1080983764853276748) (lf 1843415) (lf 1843415)) (node (lf 13872528070710259417144) (lf 6789149491433807593480) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 14698111115) (lf 1080971125167358006) (lf 14698111115) (lf 14698111115)) (node (lf 12685107357) (lf 927833887450136616) (lf 12685107357) (lf 12685107357)) (node (lf 9298167940976811344028) (lf 945860934504169484) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 1958111) (lf 7674647252368028483596) (lf 1958111) (lf 1958111))) (node (node (lf 15100813469) (lf 1080987068958376032) (lf 15100813469) (lf 15100813469)) (node (lf 12175256455500821782538) (lf 123157516910646) (lf 12175256455500821782538) (lf 12175256455500821782538)) (node (lf 16577781959) (lf 1004411579695415334) (lf 16577781959) (lf 16577781959)) (node (lf 3178801) (lf 7674737328758622568468) (lf 3178801) (lf 3178801)))))) (node (node (node (node (node (lf 90119) (lf 3277107) (lf 7674755343157132083220) (lf 90119)) (node (lf 417827) (lf 1135043458626453624) (lf 417827) (lf 417827)) (node (lf 1053962173398212802) (lf 12482838586) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 66528037642343) (lf 990896932522786854) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 1138699) (lf 3309923) (lf 9003001993354556440618) (lf 1138699)) (node (lf 828755251310133384) (lf 131948912115728) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 131956429430990) (lf 9150593966940080570422) (lf 131956429430990) (lf 131956429430990)) (node (lf 16175145169) (lf 990900782491205702) (lf 16175145169) (lf 16175145169))) (node (node (lf 14161240211) (lf 981870486713819164) (lf 8560235117180634153034) (lf 14161240211)) (node (lf 133603213631667) (lf 1134992876326420508) (lf 133603213631667) (lf 133603213631667)) (node (lf 2040033) (lf 1135043453861691468) (lf 2040033) (lf 2040033)) (node (lf 17249018101) (lf 7748380183268449107976) (lf 17249018101) (lf 17249018101))) (node (node (lf 18143888187405) (lf 981891933633462330) (lf 18143888187405) (lf 18143888187405)) (node (lf 1564735) (lf 1080956277062434856) (lf 1564735) (lf 1564735)) (node (lf 794719) (lf 1044957718492545036) (lf 794719) (lf 794719)) (node (lf 8658067553) (lf 7674674273965792755724) (lf 8658067553) (lf 8658067553)))) (node (node (node (lf 1597587) (lf 3547567) (lf 7674611236765148987428) (lf 1597587)) (node (lf 56628540203047) (lf 1008898681950502928) (lf 56628540203047) (lf 56628540203047)) (node (lf 61028331806791) (lf 16912449600) (lf 61028331806791) (lf 61028331806791)) (node (lf 136905372803241) (lf 1098983323848310826) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 42332338626565) (lf 3506553) (lf 7674737348549831868472) (lf 42332338626565)) (node (lf 15772115115) (lf 1080980466318344208) (lf 15772115115) (lf 15772115115)) (node (lf 8929206034056162730178) (lf 123151745384512) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 16846315699) (lf 990906280049344592) (lf 16846315699) (lf 16846315699))) (node (node (lf 117108525670533) (lf 963877533915988008) (lf 117108525670533) (lf 117108525670533)) (node (lf 135802102669491) (lf 95668786282536) (lf 135802102669491) (lf 135802102669491)) (node (lf 138003407855819) (lf 1004379691844468744) (lf 138003407855819) (lf 138003407855819)) (node (lf 16846315739) (lf 8560117987306438590472) (lf 16846315739) (lf 16846315739))) (node (node (lf 88521223348365) (lf 113262784528456) (lf 88521223348365) (lf 88521223348365)) (node (lf 5704884297) (lf 9298113868637915480104) (lf 5704884297) (lf 5704884297)) (node (lf 15101305041) (lf 1004411578487455764) (lf 15101305041) (lf 15101305041)) (node (lf 3195139) (lf 7748542315054057996300) (lf 3195139) (lf 3195139)))) (node (node (node (lf 10000375941) (lf 3359055) (lf 7748569349845961801764) (lf 10000375941)) (node (lf 8486322024707295297670) (lf 622608) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 8781650092566125297862) (lf 116562057658446) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16040943787) (lf 1099000916571226162) (lf 16040943787) (lf 16040943787))) (node (node (lf 5301723147) (lf 13086752803) (lf 7674737350748855124028) (lf 5301723147)) (node (lf 91277957943849737030778894) (lf 7822176177757792567324) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 14832804051) (lf 123151745384520) (lf 14832804051) (lf 14832804051)) (node (lf 1135043461982863572) (lf 5460866824533992112136) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 1237141) (lf 1008901984982138926) (lf 1237141) (lf 1237141)) (node (lf 1405189058262908968) (lf 117659019165736) (lf 1405189058262908968) (lf 1405189058262908968)) (node (lf 51133398294557) (lf 909832137216704520) (lf 51133398294557) (lf 51133398294557)) (node (lf 16980598973) (lf 8117504215927661133832) (lf 16980598973) (lf 16980598973))) (node (node (lf 270351) (lf 131954482479180) (lf 270351) (lf 270351)) (node (lf 12027736550504451858438) (lf 123156980039726) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 1892547) (lf 860285396368900132) (lf 1892547) (lf 1892547)) (node (lf 3195157) (lf 8560027921910960783380) (lf 3195157) (lf 3195157)))) (node (node (node (lf 11208351879) (lf 3473755) (lf 7674755353052736733222) (lf 11208351879)) (node (lf 57728185999397) (lf 102259413696528) (lf 57728185999397) (lf 57728185999397)) (node (lf 53331750395977) (lf 138553498501216) (lf 53331750395977) (lf 53331750395977)) (node (lf 16175194343) (lf 1004411581171810364) (lf 16175194343) (lf 16175194343))) (node (node (lf 5435957257) (lf 117660831105040) (lf 8117477228414757322822) (lf 5435957257)) (node (lf 4362412049) (lf 136349911810076) (lf 4362412049) (lf 4362412049)) (node (lf 12618104422856248573974) (lf 1117005965339246668) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 16577880247) (lf 8117233999950018412552) (lf 16577880247) (lf 16577880247))) (node (node (lf 6107144219) (lf 16644333688) (lf 6107144219) (lf 6107144219)) (node (lf 7010609527555859234970) (lf 92363809095720) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 139103322218715) (lf 1004393985764278284) (lf 139103322218715) (lf 139103322218715)) (node (lf 2105591) (lf 6567779557548658819084) (lf 2105591) (lf 2105591))) (node (node (lf 1826967) (lf 1135023667417153620) (lf 1826967) (lf 1826967)) (node (lf 5436416009) (lf 927837185985052718) (lf 5436416009) (lf 5436416009)) (node (lf 7986815079) (lf 1044940127917113380) (lf 7986815079) (lf 7986815079)) (node (lf 3309861) (lf 7748461254658811691028) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 1106053) (lf 3211577) (lf 7748569341049868779540) (lf 1106053)) (node (lf 1466531) (lf 837755296490422288) (lf 1466531) (lf 1466531)) (node (lf 8634058124478159274122) (lf 131953878499386) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 66528037642341) (lf 1098983323579875366) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 9597722763) (lf 3309929) (lf 9002902918560800620594) (lf 9597722763)) (node (lf 1044936279962468488) (lf 116553870311440) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 47834460741651) (lf 1080966172667117626) (lf 47834460741651) (lf 47834460741651)) (node (lf 7852679251) (lf 1098987173548294214) (lf 7852679251) (lf 7852679251))) (node (node (lf 1243008891726479364) (lf 878297596123529256) (lf 8117513262709334491216) (lf 1243008891726479364)) (node (lf 1089973376620322978) (lf 1080949679992700956) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 67626206978131) (lf 8855446078252865290324) (lf 67626206978131) (lf 67626206978131)) (node (lf 16712016057) (lf 7305676339897124077576) (lf 16712016057) (lf 16712016057))) (node (node (lf 51131384569877) (lf 13086818368) (lf 51131384569877) (lf 51131384569877)) (node (lf 516143) (lf 954855485617045544) (lf 516143) (lf 516143)) (node (lf 1843423) (lf 1004392886789505044) (lf 1843423) (lf 1843423)) (node (lf 8658034753) (lf 9002839847275296391180) (lf 8658034753) (lf 8658034753)))) (node (node (node (lf 1409359877) (lf 3293509) (lf 7305739405685070168100) (lf 1409359877)) (node (lf 88859811120682653817520134) (lf 11677319184) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 100949364644900102929465358) (lf 15033172040) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 136355080093864) (lf 891817741525762098) (lf 136355080093864) (lf 136355080093864))) (node (node (lf 9887797105876965343236) (lf 3375485) (lf 9002902921859335503928) (lf 9887797105876965343236)) (node (lf 1400997) (lf 1135026961187029008) (lf 1400997) (lf 1400997)) (node (lf 8929206034056095482002) (lf 1008922871206674496) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 68727597867123) (lf 1098992671106433104) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 5838659591) (lf 1135014319756378152) (lf 5838659591) (lf 5838659591)) (node (lf 135801968418983) (lf 783718699239850024) (lf 135801968418983) (lf 135801968418983)) (node (lf 9224371956933029675210) (lf 1004392885984198664) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 16846119099) (lf 7674692286165279014920) (lf 16846119099) (lf 16846119099))) (node (node (lf 121508719763613) (lf 123158389325896) (lf 121508719763613) (lf 121508719763613)) (node (lf 1459221260487196744) (lf 9150593959243499175976) (lf 1459221260487196744) (lf 1459221260487196744)) (node (lf 15101206689) (lf 1004417076045676564) (lf 15101206689) (lf 15101206689)) (node (lf 3457287) (lf 7748569336651822268428) (lf 3457287) (lf 3457287)))) (node (node (node (lf 1105927) (lf 3490127) (lf 8117513238520078680100) (lf 1105927)) (node (lf 22542605918217) (lf 14630469648) (lf 22542605918217) (lf 22542605918217)) (node (lf 8781650092016033906830) (lf 119860995244116) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16980517099) (lf 909832140437930040) (lf 16980517099) (lf 16980517099))) (node (node (lf 11745222791) (lf 107214061027344) (lf 8117477222917199183932) (lf 11745222791)) (node (lf 131403384938639) (lf 9297915703657241051164) (lf 131403384938639) (lf 131403384938639)) (node (lf 121510330785941) (lf 954876376337989704) (lf 121510330785941) (lf 121510330785941)) (node (lf 138555110105300) (lf 6936606350433440595976) (lf 138555110105300) (lf 138555110105300))) (node (node (lf 10805747849) (lf 13087719478) (lf 10805747849) (lf 10805747849)) (node (lf 16711622825) (lf 136350717116456) (lf 16711622825) (lf 16711622825)) (node (lf 53332555767885) (lf 945860934235734024) (lf 53332555767885) (lf 53332555767885)) (node (lf 17249050813) (lf 8560235080896750436360) (lf 17249050813) (lf 17249050813))) (node (node (lf 86441664369572614215221262) (lf 963883583041880142) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 127007486173319) (lf 819750793988456494) (lf 127007486173319) (lf 127007486173319)) (node (lf 1925283) (lf 860290893927120932) (lf 1925283) (lf 1925283)) (node (lf 3375389) (lf 7748380189865518874644) (lf 3375389) (lf 3375389)))) (node (node (node (lf 13356032135) (lf 3318163) (lf 9002956955159259398182) (lf 13356032135)) (node (lf 7046766601) (lf 5100797968) (lf 7046766601) (lf 7046766601)) (node (lf 53331750395921) (lf 837769591349788726) (lf 53331750395921) (lf 53331750395921)) (node (lf 16040943791) (lf 1004418178241675324) (lf 16040943791) (lf 16040943791))) (node (node (lf 5570207763) (lf 131952334995472) (lf 9002947965552190685254) (lf 5570207763)) (node (lf 1369129474180055056) (lf 9150404801462079504412) (lf 1369129474180055056) (lf 1369129474180055056)) (node (lf 16577650887) (lf 1080980466318344268) (lf 16577650887) (lf 16577650887)) (node (lf 9150697582724241866934) (lf 6789140484234552836104) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 10537361555) (lf 107214598144054) (lf 10537361555) (lf 10537361555)) (node (lf 9224227823600260169882) (lf 963862685005905960) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 139103053766813) (lf 860288693293219852) (lf 139103053766813) (lf 139103053766813)) (node (lf 2056439) (lf 8117306059743079727116) (lf 2056439) (lf 2056439))) (node (node (lf 2214830097) (lf 1080981571400237142) (lf 2214830097) (lf 2214830097)) (node (lf 1663051) (lf 8855392014166615818286) (lf 1663051) (lf 1663051)) (node (lf 6912794663) (lf 860280998456541222) (lf 6912794663) (lf 6912794663)) (node (lf 3227943) (lf 7305757411287486660628) (lf 3227943) (lf 3227943))))) (node (node (node (node (lf 1597573) (lf 3522875) (lf 8117513229723985657876) (lf 1597573)) (node (lf 10773348921001831055364) (lf 783718697226534928) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 5167996941) (lf 622656) (lf 5167996941) (lf 5167996941)) (node (lf 108807751488355205487820872) (lf 860290894329774122) (lf 108807751488355205487820872) (lf 108807751488355205487820872))) (node (node (lf 11476787339) (lf 3482023) (lf 9002947954557074407474) (lf 11476787339)) (node (lf 58827831894059) (lf 131948912148496) (lf 58827831894059) (lf 58827831894059)) (node (lf 12470512451469814947858) (lf 123151745351744) (lf 12470512451469814947858) (lf 12470512451469814947858)) (node (lf 7718199347) (lf 1004418179181199434) (lf 7718199347) (lf 7718199347))) (node (node (lf 10182981046450943836164) (lf 878301994170105896) (lf 9003002014245277368400) (lf 10182981046450943836164)) (node (lf 1499191) (lf 8043708243428550230044) (lf 1499191) (lf 1499191)) (node (lf 104576584825608357357961290) (lf 122605479125012) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 8389615675) (lf 8560090965708674318344) (lf 8389615675) (lf 8389615675))) (node (node (lf 85837127663780156267462668) (lf 117660831105088) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 4362575929) (lf 1116985074618302504) (lf 4362575929) (lf 4362575929)) (node (lf 1843297) (lf 1004396185324437524) (lf 1843297) (lf 1843297)) (node (lf 17249050865) (lf 8560136003903971360780) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 2483134469) (lf 3342663) (lf 7453331372673524531236) (lf 2483134469)) (node (lf 100616656707719) (lf 95662612267024) (lf 100616656707719) (lf 100616656707719)) (node (lf 131405666967755) (lf 13825065036) (lf 131405666967755) (lf 131405666967755)) (node (lf 7449960491) (lf 1004417078058942514) (lf 7449960491) (lf 7449960491))) (node (node (lf 10537246859) (lf 3506557) (lf 8117504242315940200504) (lf 10537246859)) (node (lf 12684927117) (lf 1117024657037197328) (lf 12684927117) (lf 12684927117)) (node (lf 51132995624981) (lf 1135024762163740736) (lf 51132995624981) (lf 51132995624981)) (node (lf 112434676557187077582389332) (lf 1098993770618060882) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 1499287) (lf 878304193596047406) (lf 1499287) (lf 1499287)) (node (lf 9076653869361651826838) (lf 9297942731852075089960) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 9224371956382669815962) (lf 1004396184519131144) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 14020102025499227619420) (lf 7674737322161552801800) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 6936696433977169445004) (lf 138551552344136) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 1459221260487196676) (lf 100067235512366) (lf 1459221260487196676) (lf 1459221260487196676)) (node (lf 942181) (lf 1044940126843371540) (lf 942181) (lf 942181)) (node (lf 3293449) (lf 8117513225325939146764) (lf 3293449) (lf 3293449)))) (node (node (node (lf 4764852231) (lf 3359063) (lf 9002812839971183280166) (lf 4764852231)) (node (lf 7046766631) (lf 16912449552) (lf 7046766631) (lf 7046766631)) (node (lf 62127843434573) (lf 138552693194836) (lf 62127843434573) (lf 62127843434573)) (node (lf 16913400042) (lf 945860937456959544) (lf 16913400042) (lf 16913400042))) (node (node (lf 9346855575561) (lf 107214597963792) (lf 8560226102284798001212) (lf 9346855575561)) (node (lf 1071961176664227982) (lf 100066027552796) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 16443416725) (lf 981902372551442504) (lf 16443416725) (lf 16443416725)) (node (lf 8121147479) (lf 8559919828922833928200) (lf 8121147479) (lf 8121147479))) (node (node (lf 1515669) (lf 1597512) (lf 1515669) (lf 1515669)) (node (lf 33539064487963) (lf 819747496258879528) (lf 33539064487963) (lf 33539064487963)) (node (lf 53332555702301) (lf 1044940126038065160) (lf 53332555702301) (lf 53332555702301)) (node (lf 16980353213) (lf 9003056017858387312648) (lf 16980353213) (lf 16980353213))) (node (node (lf 1564833) (lf 1080977171206242382) (lf 1564833) (lf 1564833)) (node (lf 1035945575395639430) (lf 954858784151830574) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7852597349) (lf 909832139095752740) (lf 7852597349) (lf 7852597349)) (node (lf 3359007) (lf 6936741465019331723284) (lf 3359007) (lf 3359007)))) (node (node (node (lf 9740061023700435124228) (lf 3473761) (lf 7305739408983605051434) (lf 9740061023700435124228)) (node (lf 128104447402149) (lf 123151745286160) (lf 128104447402149) (lf 128104447402149)) (node (lf 62127843385361) (lf 981884780365217846) (lf 62127843385361) (lf 62127843385361)) (node (lf 8855513644349823500462) (lf 1044957721713770556) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 5570453523) (lf 13087506460) (lf 8560280150977884684358) (lf 5570453523)) (node (lf 1466419) (lf 1008892084880932892) (lf 1466419) (lf 1466419)) (node (lf 16711868629) (lf 1117010363385823308) (lf 16711868629) (lf 16711868629)) (node (lf 66528306077753) (lf 8560027915313891016712) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 12550627475) (lf 981891933365026870) (lf 12550627475) (lf 12550627475)) (node (lf 68723570860061) (lf 1116985074618204200) (lf 68723570860061) (lf 68723570860061)) (node (lf 139103053717661) (lf 1004411577950584844) (lf 139103053717661) (lf 139103053717661)) (node (lf 2023663) (lf 7674593209172499939340) (lf 2023663) (lf 2023663))) (node (node (lf 6509830161) (lf 1080983770423492698) (lf 6509830161) (lf 6509830161)) (node (lf 50032947060747) (lf 12214403126) (lf 50032947060747) (lf 50032947060747)) (node (lf 15638257831) (lf 1004403883113906214) (lf 15638257831) (lf 15638257831)) (node (lf 3244331) (lf 8117414150532183326740) (lf 3244331) (lf 3244331))))) (node (node (node (node (lf 1597575) (lf 3408193) (lf 9003056024455457079316) (lf 1597575)) (node (lf 92370051022980) (lf 92363272028176) (lf 92370051022980) (lf 92370051022980)) (node (lf 6241755149) (lf 14630469696) (lf 6241755149) (lf 6241755149)) (node (lf 108807751488355205353373736) (lf 945860936517435434) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 13624500363) (lf 3252619) (lf 7305757431078695960632) (lf 13624500363)) (node (lf 12550791339) (lf 963883575726948368) (lf 12550791339) (lf 12550791339)) (node (lf 133605361377491) (lf 113254932774976) (lf 133605361377491) (lf 133605361377491)) (node (lf 16443662515) (lf 1044957722653294666) (lf 16443662515) (lf 16443662515))) (node (node (lf 117108525670547) (lf 107213658619944) (lf 9003056058540317540434) (lf 117108525670547)) (node (lf 93696104730989123407855654) (lf 9298113862040845713436) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 138003542139091) (lf 122608834625599) (lf 138003542139091) (lf 138003542139091)) (node (lf 16980599027) (lf 7453313342881852227592) (lf 16980599027) (lf 16980599027))) (node (node (lf 121506572230805) (lf 131954482479168) (lf 121506572230805) (lf 121506572230805)) (node (lf 96718788228421268288241696) (lf 9298086847040151207976) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 12986944728738600452128) (lf 1004403881905946644) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 17248952545) (lf 8117459182130410602508) (lf 17248952545) (lf 17248952545)))) (node (node (node (lf 303109) (lf 3490121) (lf 8560181053094384680996) (lf 303109)) (node (lf 6715398561535624495238) (lf 12214255632) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 131405666967695) (lf 15033172044) (lf 131405666967695) (lf 131405666967695)) (node (lf 2056427) (lf 1044940128856637490) (lf 2056427) (lf 2056427))) (node (node (lf 1140973579) (lf 3408255) (lf 8560235107285029503032) (lf 1140973579)) (node (lf 103365502861452) (lf 756690503600504860) (lf 103365502861452) (lf 103365502861452)) (node (lf 7852499029) (lf 1117024657037197376) (lf 7852499029) (lf 7852499029)) (node (lf 13724936101522781798484) (lf 1098999268176199772) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 12282159239) (lf 927848737299611694) (lf 12282159239) (lf 12282159239)) (node (lf 66524816023607) (lf 11274879016) (lf 66524816023607) (lf 66524816023607)) (node (lf 68725987057755) (lf 860290892048072712) (lf 68725987057755) (lf 68725987057755)) (node (lf 14020102025498824769596) (lf 9002902895471056437256) (lf 14020102025498824769596) (lf 14020102025498824769596))) (node (node (lf 8117414155484147122316) (lf 117660831105100) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 47833655336967) (lf 11677564974) (lf 47833655336967) (lf 47833655336967)) (node (lf 876579) (lf 860278799299035172) (lf 876579) (lf 876579)) (node (lf 3293453) (lf 6789140490831622602772) (lf 3293453) (lf 3293453)))) (node (node (node (lf 9597689991) (lf 3490135) (lf 8560118003799113007142) (lf 9597689991)) (node (lf 3825541157) (lf 1008906378532012048) (lf 3825541157) (lf 3825541157)) (node (lf 44535523123217) (lf 136354072559706) (lf 44535523123217) (lf 44535523123217)) (node (lf 7449960527) (lf 1044940129259290680) (lf 7449960527) (lf 7449960527))) (node (node (lf 1140957193) (lf 13086851088) (lf 8560280145480326545468) (lf 1140957193)) (node (lf 7583686697) (lf 10469605404) (lf 7583686697) (lf 7583686697)) (node (lf 65426781003847) (lf 963883575726948428) (lf 65426781003847) (lf 65426781003847)) (node (lf 16712130791) (lf 6936642379230459625480) (lf 16712130791) (lf 16712130791))) (node (node (lf 1515657) (lf 14362894422) (lf 1515657) (lf 1515657)) (node (lf 138001394393267) (lf 837761894499958824) (lf 138001394393267) (lf 138001394393267)) (node (lf 68725718556701) (lf 1004384090159480844) (lf 68725718556701) (lf 68725718556701)) (node (lf 1007727) (lf 7453151215494289850380) (lf 1007727) (lf 1007727))) (node (node (lf 1564827) (lf 981901280086278228) (lf 1564827) (lf 1564827)) (node (lf 4899528713) (lf 95662612480046) (lf 4899528713) (lf 4899528713)) (node (lf 7852564517) (lf 945860936114782244) (lf 7852564517) (lf 7852564517)) (node (lf 3178789) (lf 6936804515414115024916) (lf 3178789) (lf 3178789)))) (node (node (node (lf 9740205152083120300036) (lf 3162467) (lf 8560181056392919564330) (lf 9740205152083120300036)) (node (lf 101716168319113) (lf 113254932742160) (lf 101716168319113) (lf 101716168319113)) (node (lf 131956429430990) (lf 1116992771199664182) (lf 131956429430990) (lf 131956429430990)) (node (lf 13577380161132323209296) (lf 1004413780866187334) (lf 13577380161132323209296) (lf 13577380161132323209296))) (node (node (lf 14161191059) (lf 107212853280796) (lf 8117504252211544850506) (lf 14161191059)) (node (lf 11289668611578869858322) (lf 981870486714122268) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 2040023) (lf 1135026961187029068) (lf 2040023) (lf 2040023)) (node (lf 136905775554793) (lf 6936723444023752441864) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 14698373275) (lf 1135014320695902262) (lf 14698373275) (lf 14698373275)) (node (lf 16980091067) (lf 954855485617012776) (lf 16980091067) (lf 16980091067)) (node (lf 1135030266232520860) (lf 1004418175020449804) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 1958079) (lf 9002812825677532119052) (lf 1958079) (lf 1958079))) (node (node (lf 1843361) (lf 1117015865977405536) (lf 1843361) (lf 1843361)) (node (lf 12175328513094859710474) (lf 131953610063926) (lf 12175328513094859710474) (lf 12175328513094859710474)) (node (lf 16577781927) (lf 1004413778718703654) (lf 16577781927) (lf 16577781927)) (node (lf 3211569) (lf 7748524305053594992660) (lf 3211569) (lf 3211569)))))))
set_option maxRecDepth 524288 in
private def p35014 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xe8c203513b841e44ea224c5950891111e2ca8446889b1654226433387260cca19bc393066d0ce61c98338894f0e94253436f87220dba1b4c39106d10d9e1c88366848b082c122424184160902123c20b048d0c36107830c8623083c18844af874a12ba254c3a5095108fe105823e87af0e841eb44f58b2613d2198c39306610cd61c98334862b083c18a430f841e0c3a189c20f06250aae10682aa87b30e841ec43d587420f521e8c3a107a10f4e1d083d288170e8c205440d87461032256c3a5095914de2c885368a67164429945318b2214c229ac5910a6944d61d191348b63163c2d85229874248a2911c34d244547be1d291eea30b083c8c2516d872645b2194c20b0651492e335868aa49306740f65247807a0ed2922d207022d490e26b86cea48303bc904523f901a217e43d885e90172294405523d80ce07b291dc29f06cd48e60b981b6a46f08fc007821ea46b1af4919c3b5113b20bc44e506f81da48227e7cfcf20dd48c63e5889ca45f019c9138242a45b193c2ea522b8f020b3c0f6522980de18041ec5227819e032c01452258b8e007c121522387261b8c09b8334a443161c3c985a0a43f1c8c2b7875889570e942554fcf897213147e7419383e20dcc0b28192a43b1e342c5921b091a218c43288bd116621c442c85a1038a13923eac8270fa9486e0b6871b091a14622d2c5870b4948662c9858f0a11485e2fb862e8ccb199c33285d4a42b0e4c09b8330a42705bc01452118b0e1e342d086f9241f21d4451c8a5114548367998ed703163ba2905d01d09764472904c03d022a481e8df83b489571aa4255520582e202dc0db506f9fa612ec83752039b7a12ec75c52019ff612ec86e44ab821212aa1b5c39106d547fe0e881db02c11fe640e87f8a3fb3bfc76d818b1d9547ee0ec81e702c147e664991f783f6076c0dd51f581fe12b28f9d1ed23e3018c12251ef8b22164c25351ed8bfe17ec3c04cb3853e0da2181c2070605324e0fd8160963b2c746498373196547ae1d280ff095547a625d90daa09f1c941b54fc5a09e3f0c2598fc4a09f130425d904ea3cf32ac5888373192147961d284aaa3c717a402a861d00f6478644787b790de1eda8efc137066d47761d085f507a93e8e7d18fad084a3ed28edc20b0bee09021b6c39106d947661c8872506d9475e0b981bc85af0e5416b51d58bb218728e9c2d30cdf19cc33785d4a3a30fa42ec83b4a39f03940738ecc9ef309bc12a8f78a39b0e4434d869f06d1472e102808d053920be437882ea39303bc01d84bd22c6471e3e481148f9721bc3e551c58ea61b228e1c7552383134c36751bf90621f3640e87cc9e9b3d3425c8f54a37b170c2e28730a27f180489f51bb8bee1c7a8dcc789073d46de2c3879108f2168a8dac0b7034e019c01451b38fe61f7a8d8c71f0f2a1e028d7c3a10b2a164c1ec51ad811a0a6a8d5c2a105461032401c8a9100546a6104804b043d0b7e16f82e91465469e2ea86c30cad469608484ae86430e3419051a38f6620aa8d0c0330765467e192913ea33b00a48a283090669466e04a8408a33305d40b88408a32f164c8a3802902de07b23fdc8bd0ff51f46439872191661f4238fc7210e3e17528cac6450ced090e1058242a3270254205513f841644fa8c8c1670a35112e2ca80d30895463e04a840ca31b1c9c24d8532a317208c43cc87b10f146261c8872d0cca1e028c3c59107221cbc3c051858d52042418841c18d32175436f86ca837f06fc0e881c0a307131407681168433176c10c51818bde016c1e3517f849e45f610b917b80f245e63f087b391561eca8bbc05500f545d63928780a2e709a410b51718f4a20a28b7c263042d45b637681430669210642088a9105145ae2ee803d098a0eda8b4c6850d021e028b3c6a70e5e0c4a8b2c4bd01de045a8b1c5df043545860f981cf0b421f5c45e8870a2bf1a3c8aec0ef0931456e08b87c98fca1c1644987c88dff1bfc3828780a2b319ac16b51578c52453e381870d0f0103ee1d180fa865317dc13d832900d6091207dc64d013e102a07cc0fb01f207b23f5d14f0fd5112e33a844a85ab0e5416a4ed98b2a19d422741a78336069c05b81ed01f2082c05d80290336069c76c5139841e44e28aac5950895454e8a181ec906b21bc41a4833915221023d2c7a510654546419914f9152222a422c89710891fce45487f2911b04e40f648078bd20f123d4c7a911191eae3d588068fdb22ac3f642d1872a0b423fac7ed11561fd28a6c8a90fd5201640287f7913e1fda8a5c0ff099604a28a4c8770f87225c3e15147827a05040145145827e04ec0145143826a04cc01451418e4605d4299513f80de091289ec813117a22ba89dc0fd062144e607e869f062144de0e981db037942ce20f8417216544d60b88175081944ce105801f0b8e091a898c1d503ba06f2897c4bf0966430210bc201042d44b610585c5060e091a49cd127133e236c1728938a24f449c4a582e111e144a61d283a321a2437487084150a1a270266cccd9225244b4663847914f944b6239845d19c5336666c8d01152e11d46644cd9a25633642378a86a257119c2358453154144a6234846d08ae3342893c2e305da233a892c0671db301ac0f64ec9808e04a2763cec91d8e00b40188f589d8f3b2476c80371d8d3b26017803500763b22891c1f9073d) (ReplayFast.packedGroup 6 0x204c96e9153017219ac1ca89690e2e0dd4739848101a6456416a81a7052607ec0dd816306b9454e05b80b912d2259c0d181ad072a12042ca80d322a54b766328c4325aa48ec612896912ce4b5c96e8c10a5af4a7c0ea92d6a5bb1e4c96dc71706ea1cea96cc17311764a7c0dd80fd244d4b5e0b988bb053e4a7c0db80fd057e012c91352d58aaa4af2969c27723514b463728780a59f048c0db52cd87e2198c21752cb8e520dac964c6a30f014b1e30e92bf8f521f82959d135089d4a7e0b992b2a50f07d46124c018e5a0db23e7cc4315ce295494f8c690caa31b42b08a5515ce310c95f929f18d2309423e8c4d05c22f2c33582e7169e03142c6879f0b1e02a40f7896912ce1f3c9438c108f9f0de41c481650e2e4b0c3e7872110261eb440f835b06ba22a418d8293180208c416952c5853e4a040ee91d8a58705941b98194a3bf07bc95b837723bd4b063e188770b3d4afe6218ae718ca155c52a80a903de122461287930b460b845e592bb257b195463652bb90e61c840f7923b06f2477c0ca8c1102c6059c14f8c5f0e5e0db295cc8710b3d4ade2ac87870b454ad614f87650ed20db40ee9280a5670a7c958d2810ee20db2957c71706b94ab63cf85b0a55330cc9548c42a4eb07e43c985a4911b164c446523b94aa49dc93a923aa557224c40f52759866310c2819274a55315cc93ac3a718a948ee52a923b18c920f641e8876a47748ec612838318da0df460887170f2607dc1b8927518854a9e090811b00514a9613e8ed2a54715b428452a190b6139a94fc2ed184949de93b8c42a53b05940ca872110e6167a94dc21725331fa4418523ba476195493f529783c6058294ac71b07e2146a949d145066d4a460648430a51f07fc2d8527d8e5e14da91dd27d18d22b9c636923b18ca15643c381f306e229546128385188611bc05485a305c221cc43b887d17961c843e188250cd606540cc88a92502072c086833b03aa078c074807302c14a361dd928b8db604c427351df8e2e15643c391dea51304dc19a523ba4fe1e7c2c7923b12d2259c612838514aa0b845e5866b250f4a040ea866b2502078c0ee829f05a608d432885d50e5245fc351836ea50b011c05d52838e5205dc185836ea5030a7c16a527f98d249f661282ed14a949ee43187cea4f31cec45cc7d5117149de2358c32a4eb1554939d1df0b4547468e8881ea4e317dc121526f83fa15d42d8526d82ea14d2935c65b085d49a630083d6a4cf1c5428d5265907e22da931c1fb024606e2930c17f0e5e14d292fc82310f216923e8c7d1032949768c585a2a4b706543e885a2a4b31c8c29a5257808a087a92ac7170e75494e1dd83eca4a30184042523ba4763092927c1670e2a123428c523ba43a2d3a917c66b05a948ae33a82d4a43b0b9c52a521b8e2a14628f9c87510b613928f1d24d23bf1cec8e9c89310e54746449873a8ff31fe43ed51c9910621c2030c05f00c207b28ddc1cf110d46e6334844ca36b177491a48978e2a225a8d6c66b05a546ae40b887ca33b04243548312a323003c00d8128a307011c8da517f872a48aa8b7c393233945862c39160a2c71b5c90e51238726477a659c39523a5230e1f191e29183082c8f948bf806245fa45ec20b245d16863c685a091770e4491d48b38b12486a458c03323a122b61ca8cb285bf0bac16f48ab841646ea454c3892371229610091c8913f18ec8d6489b874646aa44bc589232121ee01d91628433080410c486f807a460a434c5db22dd0bfe10382fe84270804109429d840a0a7214dc2050535168e2c385a286470e34191422f840608ba115c203045508b6101822c8453080c114431f871a0c7a163c38f058d085610082148533081414c421b8402086a182c20706090c061038300904f0e24891439f87120e7a28dc5890a3510be2c6842e8a2f162428b47af904e1eba412c8271049205e4138816839f21ec0e747d390f61f4a427c87b109d20fe43d8868903b21ec41f481b903a206a3f4c81d0fd11f0640e87c08f7320743dc400d90de00323dfc86f0f7d017644b805c912b225c44a484d912e213241ec8971079216e452885a9077229441d4893916622c2432c8b310c9220e45e88828f5b22f43d64863917a218a42bc8bd10ad211e45e8846902722f440948899126226a436c89310d9206644988189023224c408471d913e1c72400c89f10011ef644f87bc90a722ac429480f9156203a3ffc8ab0ffd1f7645487dc8f4722a43d14855915221523b1c8bf0ec5221e4618762910b23043b1488391761d8a38ec8ad0e39170644285c09103220c2e0487f910217023eec87f0b811f6e44485c08fb3221c2e041cf8fb6073a3ebc7d9039d1ebe3ee81ce8f5b1f5c0e7405d8f5e0172006c7ad00191e9e3d3800c8f471e8c006435b87160d6a1aec38b06b914662c4851889c7162c27144e58b161392273c58b09cd10b62c6842c8867163421944318b1a10c2926c5870b4116762c3859c8b3f161c2cf522183f248828f8c20b23e1413e1c8904ea3eb0e948fa519f8c02467a8dbc1f7236d472e31d91caa3330e8c8cc519b8746466a8d2c6a92349463e1d1918ea2cf083c8b351938746464a8c6c591231945661ca9158a28315bc8a042d3872a0b4a16cc39505b1087e104821e889f1654227452f8b2214ba207c3a3081d10261d18408880f)) (q (ReplayFast.packedGroup 6 0x169c2c1461f8f7a1f8a191d349042d0be630f832305f20a1469880310492178410b87e70f961c3c0ab935f1b210be630f934f1be20c8c1248e0b0bb600fc10c87e70f961edc41782f907d2057c69842f987220e4c1da83b3182a2fdc60382f9114e383c26281571b21229e19d832304921ab438581a70f1e1b640af81570df634c46c888a700fe043c26087d303ea02a49614ec983663b229aec7510d9d381e34e8ae98ea21b3256ccadb15b20dd45744e03822a1f2410c4dfb87c617a402a83c69beb00ec9a6461f864609240f2877f03d2075c2f0803f042e1f9c3f087cb0f524d746c881611bea020408a84b1098a130425d8e0f1c0e380c34e93610de2141c27f8709094e382c28e861f0cf24d8c6fd83d3091245529b1c3dd0bd2475230fc61f0c320f742f183d71bf54d869ae8d91007e0c8c12485e1042e1f9c3e5935f9bea04542628e0f0976380c34e84b10d954d76191821126b70554143535989d247aa9abc4e926ab17d41eb53538d2e03dc24b5351977a0b8c618534f864609241c88393061e0c348c292d70d3e03ac7018d911c1e12f401d85df269b471c10b534b84364d2635e923f91121f92191c32307260e5491f5347860620243e58114a6830e441c9830d267b004c10f533ba6720d4291fcbf516720b6c5db51f38d221af26fac391072603ac076830d1be10c8e6fa833b267a36fc99d86f102ae1c3c0af84ff1b22382c698803b0bb609a44618b470db604c4191923f09cd37d66fa933b268214149a2850709fe383c99e8dbf07220e4c26284b9097e364496b81551be234c418d831d04ca2cf45a391f316954d165a2833d183547d634e91f4a68337d499e8dbf26761c24705826726814d0e26084bb23e747cc9105341967a0e5499fcb2705c2286299ed33b03ca075c99e91a9043e01143858160a67b4cec70791a91b22131499e870f1c16057c2828d3107d230aa99ed1a903ca075c10f804502c14cee1c981a706a237d419f834116794ce63b6877b02ae1c4299bc70b06a14cd61c9839500c608fa999c38b0e2e220a998cc1506ea301a997c5c507aa128a996c20d04160b4a251c4a309e94b2635392c8a657169c24048138052489c40953298076084a993c0a903de0652992c2d505ae0a8c11a85d4a6471b5c37c53218c86195a96fc1f7018a4b7c2d2485d818a217442b884d10e210c43ae9310a63f00c413285df263b01ec98dd179042d4c66029803300f6468c1d8531782fe1cbc29952d58f0e4b5298ac7870a7e168a989c53d07e2115487f531183ee11d42d243238db604c4191530f8fd21f6a986c5e1076949de1bb9276a6174c2c137826120694c2e79382631ddd4c2643a88771146225437e87610cfd1f460f981670a821f449265307828613d2982c71524e54c0e36b86faa603041c08181eca5ff12742bf52fd8aaa155c29e8b22a5f715542ab854f163d4be61c8817303d94bde2b485b0a5eb05cc1b652f38e521cb42ea52f18cea034c22652a182624a823e7c3810f9d4bbe22a846f08ce29fa827c173209d454e0b99152913719d490e80d305ae226c119823507ae113a406c1310db6073c4068320a5db033c11d82d6823b04740928028a5d7048c0dd52e989064aa633a92a8a5cf487424152e585a2078c19c52e3856a4872970c4830b614b7e21792dd909a21da96bc0fd06194b5692691d30e7149ce3c39272a597489c16b52bd874a0e8c29852a981a60b5a950c6db06414a1e950884a90a31ebc428527982f207b245cc8b9032949de0b2871724f20652409c2a105a90d6e1c588130f5a0d6c09582f7066914660b38518a47708c416982d10eee078c19b522b853e4876069922a98db02bc634c7c1106131963d4882a94ab19ac15a82d4834f069c52a4c5583fa4ab2621c391259530ce8e9924c834f49dc0d34c2582ea15a40de4c118b961b2a5e5c2b506d92d3e42d887495cf07ec0de496990ca21ca4b3d2990769069e6128a55250e069c91d896912ce2b9c90e82ed05c22d3c6348bcb0caa31b46198c5518220dd46218c6503fa1e7c95485b098ab19ac0b992b5053e0db434587290e5a188c2ea4c43984a069c32a8c6d0f12310c96a923b21aa068c15a92bd0e261c5c1b68c109867069c1768c6905c22f2c32a8c6d0f124a1c91d896912ce4b5c60883750e2e310c95e8c6503fa1e7c2d8857318aa0e9c61952bda5aa49ca937c79924dd4aee0fd81b695cf309452a9287034e48ec57382ed05ce0b846348b4f179619ac32a8c6d06f24af405092bb18ca1e7c34582b505aa0b4c61980d3019e09f48ee92d99e5e0f7c86352bba56e156495d52bd834e1954636923b06f2310c0548f92a55f1dc4940527fa51a215c909c8710b49466609c84f4a2a70a7c8ec4c4d82ca3132739c16f02e200a2626c377255d212643288488f9f05cc8ec41a78f9e295491d896912ce39cc2c781fd184a0b9c17682e1169e31a45e5865508fa31b42d38c4d0172069c0ee922718bf046c0dd41a7816e02e41ca9159034e08cc90981ba989b3134621923b12d2259c96b81bd182205d48cc837518be15241f890ce9ce749fc95e8c6524761f3c93f8c250f26295494382e11796310c96a85a310e6224c4b4896725ba02e48a98e7318224a7c0ea92d89ce71f3c93f8a55247630941708bcb18ca1e4c9438c4325aa168c439889310e2) (q (ReplayFast.packedGroup 6 0x9ac9ba8e5f1c7e4df41aa8db7036e062c50753c18bb24f049e4c2af1c494f062ec93731d164efc6ab83df274638fc9dd82b91ce94efe13a9334863b0c749dec5d90bc2379a18ec31d05f14ece2e18656a757169c242534381ee1e8a99cc6c7266f172c32b4ebb85da0b945eb4eab8c82464a6d2c7510d8d0c769b98393274636946f38dd31b8e0f747558ebb0de24cdc6e5850709fe141460a8bf7185230ac6168c2f06360cf418e83ad2686230c6c681551a594cde3858ebba6e6374c6f383dd2746371c1c88393072a3aec6c684d70d961b3c2e285cb0ea6091c6e7801927760aac6e14ebb81da482425884bb0d961a746ef4eaba6e6374c6f383dd2746371c6f58ebb034e1bdc6e581571d553aee9d18dc71bd64dcc6e98de707ba4ce4755d3b51b1936969b9876d0ef64cdc7558e8b1d1e00fc75d87112756350c13482170fce20bc45884c502ae369275dd373274638bc0d386f71c964eac0ab8d431b4a0fa49da4eaba7460e4c1ca93b31d8638fc7558ebb049208fc99a8351009e355c72f93b787be4c7a75dc03f042e1f9c3e587b7105e3aec1ef8d5702aa36dc262933b81da045275dc3b5098a36dc0aa91771aad3aae9d98ec3274638fc348803f0eda1dec37887112756355c02a83df2676092410b87e70fca1edc417888900f20ed435c80e701be12c425f84c50e663aac6c28ebb1b6e06cc453533b9d864cec6db93b5898a41ba9d9c3dd27664eac9da86f1275209a49db53a9807e4ea410b53b78726141c27f850502ae30545fb8c2f185a30ac69486db02624d0a9dac3dd007e0e4c1a88249042e1f9c3db882f076a45dc6ac84c5276d4ece1ee85e9007e1db43bd8711034e4ecc9da93b980aa4f029dacd590dee34ea9d9c03f266a092410b87e10f52186c33c839526a34d4460a539f8e224e4e37b81a6a66f4ecc01d86ad26e64e7c99b8e8b272601cc13483e9042e1f9c41783b311624ee425884c11c323a1c9e493bca72700ec9b98393072a350c9c9933500c64eac12482471c96085c2e185c50fca1f8440c87a9276a195c36486790de218629dac7330ea61d4473293bf1d0d4cde356939f01da00ec1c98395266e0f741ef8d57266a018c9d58249048e397c10b85c50fce1f943e5882f10324ed439987530ea239d475d93bf831e0e5c1bd53b58eea077c36684b109a613241db81171d7614cc2b0854b18c14cde356939f07264efc9e593b50492099c99a93371a754f2e01d8393072a355c99a80630492091c10b85c50fce20bc1da84b109821b343a88ebaa77f03b402a93c3277e397c90484c11d764f2638593c78ea247029dfc03b04ca4c729d9c6ad007e4e7c9d993bf00aa0f7c9e18db702ae397c13293c9042e38943f382b5278d4f2613293bb042e39d43f382bd278f1edc6c293c581be01e29e1c3df00aa00fc9e0c26926394efe03986ad273e00fc9b98e8b1b4a09a41f482170fce20bc1d988b109624ee470c8157277b4dcc1c98395277639943a986cd0522171412053bb87220d5460353b9856a4e246ba84171cf94ece356939f26e60e449dd93b91b4a350c9d593b31c961d4c3a88e651d0e0e5c6028c1706aa107c70c82b51ae94eee1c88db71aae4eac9d98e5f0ea61d4473a8ebb072e301460b8355083e389415a8d84a7734ed41248267266a34ec9dbc1571a514ed61ee9393007e08043ba81df07260e5410b87df0fce1f843d2882f0f520ed41d9936309621bc436786cb0ea2171434685cb0d3a091c3ee8533009e006403183c5081a0fcc6a353b387260e5403182470b8a4ec626b86cca75f195c2e586c8a75b03fc26891e4a75709e499a539fa7464dcc722939f1c7e4eac1248269266a34e29d5c03f042e0f743f387e1105e1ea41da936309621bc436586cf0d3a1d4471c84b31c794cee1c9933aa7531f843d49362a74f259c10b537587220e4c1ca823f0482006c9ba53a5a71a085a9d1c39107260e549d0c30f061a171400d8246a73f0e441c98e2f1c1e3a3a9cec09305554e6e2e185e32326108c1e25399811202ba9cbc5a709114e563d4861aa7274dcc1c983950bc617a412380631a854e169c283b2a70701549c1538d80664e329c8c05527094e3e9c288b0a71b0f8c9c5c05522f14e261c88395270f193404f82aaa70b20c43dc807aa7071edc03d53818c760ffa9bfc2ed05ca2f529bec27323514dee3d187df042d4de65378a3705c62a5a9bbc42515194dd62e28314a58f176c9638218a2f345e403d52ef81da380a668d2ef2256334422c8a84a6e70e4c1ca93718c0201bc123536f8c82463a9b6c01901754dae04587e70f7e02ca9b4c43501f54d9e28e918ea6cb13a49b0c06507ad4d7e3468498a69f1f9444486b8a6931a743634df987220e4c08486a9062937c632086569bdf084c30f80ae9b7f1a4407693470682364608a92310d790be66f782f89793308c1708bc89acb07940eb816085f30be46df82b91be20be46df82bb1aca36441c881d703be37e40db818b15b1383e34f830e9be30be46df82bb1aca364415c8df90316075c0ef81b715b60be46df82bb1b22075c0ef83951bf237c40db8ad10caa0b8c5724df185f236fc0c582bb1ac9304e1b98c129bdf0e4c1c892d71be20be46df83951c1e37bc15c8df906aa3014961cbb905c22902707c2f9055e36fa705c089016534c61cb8c04914f) (ReplayFast.packedGroup 6 0x2034114437b9bf236c401f81b107220e4c12682bd1b42085c3f287e3111220041bd8dbb09721a3c18786bd0b8a172c3788e8f0c52365433c913286f706c4126803f042e1f9440c839107261a7c18a801300421c246d083970176075c0ef818303760dec26987330d8d4e0e7078d88a6eb4dd410b537d87ce3a2a707c3910726383a9bac4bd01de471a9b9c39107264b5a14bc227052e1f7291bc2c3072e0bba8eac24b042d44ce1cb8ebf85860bc2747c391072a4e726a7c39107264b5c6a74e578dee1af26a7cdf907220e4c6a78db11cae12e47474e57807e06c41288e571a52014c1f4938e9caf0e441c98e571d1f383c6dd4e579bf236c4347803f0362094410c87e511121af437b815f1b39353e01f81b104a237e41c8839304321f9c3f287cb105e222474784c511621cd46a7815f022a395c07586f7062a1a3435e4e8f87220e4c7478e0f1b113a3e01f81b104a208643f387cb1d1e3afc1c88393072a024c15585cb061d3afe6fc83910726387c71380ef09761a7c08b831503063a86009802101753a3e01f81b104a208646fc839107263a3c7078eb69d1f06c42f58391072603bc25d830f0d1a1a7c0d882030fbe21543ee84990c76142c9b78ea09d0f0e441ca864327393a0628684009cfb0fac2f480550c3601e423283c49baf17a46eb4e4f80f2478430d4e198f4a0f126ebc3e11ab319f430d4d539ad24e246bc4d398bd2186a468c69d23c91cd60778114863b0e441ca8e6085fb085c94c83b285f30f7c1f38e8083630be41c9839505fa476c13b827d1a721cd418e81b1007e00cc69641b187260e542fb82470036006400791db04fa09dc9b988d11ba634b46f583df0362373c1cb8d53017606cc64a8393072a44cc105877503be378c20a8dd726de1904299869d0ba9354e1cb8d2d1cfa29b20d8cd2d1aa606c40da8e7d1ac2378c20f8a469aa7135c09448d18bc20e4c1ca91db0492085c3f387b707260e542fb8247009e476c12493731aa601ec1ef83e71d1e23447404d538fca20641c983950bee091c00d800f23b609f49b98d431ab2354c69f839709ae1c2409486cf03061ccc1bd4d538fce20bc70c83b5076612c409481b1036a349420f8d529c330f6c4688d4a8e6b0e4c1ca91db04f609f439a8d649a8f45dc40dd1a307691cd669c8393072a17dc1238019009e003c8ed824904fa09dc9b98e190e6a12fc6f18d53276e3a1a39ac5dd1a8e00cc72783b51d1620c43f4881b0e6a085c73ec0df1ac11cd605d81830362085c6e78de3072e1cd41bd4e4f8066177435687750eda0f7c1f38dd31d0e3a0410b87e7105e0edc20f84151aea393c73e4d478bba1ab43ba876d1a5a350c6a9803f042e1f9c41783b5076e0f6c20f84151a9634946a38e4f8c821a1c32b82bd0eb138661c983950bee091c00d8019009e003c8ed824904fa09dc9b98e191c9e06cc26a81289d1700cc7454e4f8bba393c6e98d2d1ac200cc1ef80df1d170ed48d180789c9f177401f82170fce1edc41783b51c9e350c1ed8d4b1ccb169c34384889c330e441ca84b11c3204a40da8e61857e190c1554e4f9c9e01ea72dc3971485393e03b83df01be35d270cc4b1036604a269cc393072a17dc1238019001e476c124827b04fa09dc9b98dcb1a76392c2f0803f07be085c3f387b7105e4df41da80bb1a72398426284bf1b3a06cc72d4d3987260e548ed827b04fa34ec13b8dcb007e09249b98e4b07be17dc123804f0bc2085c3f387b700f2039c72988d18e12223e3438628863b0e4c1ca91db04f609f46b242fd85f24dcc1c98395063a4efc9e08e8b111e4f1412482731a76392c9d193750bd2015471582071c321e941e384dd05fa18cc2e185cb0fba091c34886970036398472b84c923c90bf69b98e4b1a7601543d283c709ba081c0198393072a34e473082fd010e00643d1824701ee171472b93ad01da367217ece4b0f4a0f1421187f3040e0e441ca82ab11a2102c70a87dd1c9e02348e582fd0f4534e69b98e4b1a7601543d283c7040e00cc3488d391b3a1f7446884dd040e34ec9b98e4b00aa00cc1c98395010e006401082470b8a1e8c07b8e570996479270cc0330f620aec9be4d398d22081c07684c5076a20a43d287dd0f46021c468c391072a0aac7258e15078a18ec211840b1c9d230e41a87d88ff318ec3fc91ca911f082c1c98395246e4dcc9df8e8b26ea4e8c4478d39055e0ae469a93bb1a7d223e9d19373277e3a2c9ba888f1c5e0abc15c8e1927763992447d3a304924efc74593c111860aec6b5888f01be2342461d3c1277e3a2c12482070576223e019937326ea47541d983b5111e230c75f51d580664e42461c0550bd200cc25888c30de21b2c346869d00f635f43d884b30f4a1f741e283f308464e0a461c03311853afe6c486f71185223e02a85e900664dcc9ba888f23aa186c37886f70cf201ec3d887b90f4a20c41e283b50766108c2588457083e105c9c18eaf27563afa9c1c393072a1b2c36785c50b96091c00c840b0ea23a62447c0332706223a9e2c20b07260e5491b537d9c9635bc02a93c4a6eb0f741f48d429d174f041578e25040a4dcc74593bf1aae0f7c02a803305720aec73a8d850112037c9ba80790f621ed43dc87a30f7a20c407580ab076a060c0c584b11b6e012c09453759b0a4efc6ab80df1cea0e440eb81df0492)))) (q (q (ReplayFast.packedGroup 6 0x12ec6c58d7f246f1a748f751f581fe12a28e3c24904c609bc6b192571a4d45d61d291a49b9f186c6e780789aef20c43dc91329acf359c6bb51338b2616540aa8d2722ee01ec6bb80531acf48a46b34ebf8b22165475bc641080d3a3e2c785910eae15e2740c5930b2a0fa41ee8d271aee39b603283d29c7b17642c9859526c635dc9148d670bd618741f483d300ca349a71cc72f02fe0db2713c20b04120a22710c06f24d116862c385510d6a168490786fa9c3f1e5c8ba4e0f86960cda632cc650c3537e602d822c9bd71c3c3174dc38bee1f6a6d8c0e5015d36a698b853302ea0e126d0c08b08323a023ebc5bd0931017602e87d6878f125c00483c69b1b122c29c8d8c9b33062c8b24d958e4614ba6c6c52f0a1a10646754d818c82102a6bec5c3048535e6326840c9aeb4afc10b4d6982ba05340f64d5d8af205d42c14d538af2160c56bc1750a6d1fb62f483e300aa0f123edc3250489100e3f687a686031bb498342ff8032102a14bc03f043508ae11682f310021fba112cd6b09ae08ac6b982971b02178401f81b105fe354c1128d7d0d3a055c9ac8d6f1aea0c6412685ef00b6085c11787ed0fc1089625980f704490bfe6c0877503be0fbc29a91f51afa0bee2598d8c852f0e440da8ad68457055c01f85e104361f7c3f988030fce20bc11582971ad245340d88d6f0632093417d83030b761a3434b822f1afa016c9ac8d7485f708340d8800901ee08bc6be85e3074a1a7432185d4852f06c41aa82970632055c6b7429786020bfc2de800b053908ae25884d109b20edc6be8d810d2e03dc20a830506aa354a111cd4f01b6088c258803f0bc208ac14b82fb1ad635746b980ed04361f7c3f387e910061f2c08b818f0fb6360418284cd0d2e35f217dc4030bc200fc2588d791b4236c407687df0fce21543e5882f022e0edc25884c909a639b417d8e709af3100c2f0803f096236c43f387cb267606c41c883951b29100e2f0803f1b3238b46d887e70f96100c0c78d78852f178401f84b11b52370c6d887e70f9638b46cc84b1022a04646cc80ef1c72063c14b4dc3896206c41c883951b8636846cace871b3a36526e1c5e1007e03b48e38db09b53178401f8d6b1aba35cc6c480ed04361a443ef87e70fca200c3e58889060a21bc1bb86be9af3134c71e44038962045c07784c91c710bee2a586328457353c2f0803f0446036c15e8d6b1aba03b411587c904350a5e2638e3c845712c408a42278bbe1a4410b830310061f7a111c2971a9e036c0d8803f0bc20af46b58d5d01da08ac6b482231ade0c6412682170fbe453440183030b761a3434b822f1afa013c02d8d7507220e5427483d723ca170c01082aa8447088c26084c51b0236243aa8dc28447036c6b5822b1ad203b42f0803f03620e441c9839517f6302c5e182fb0446085c3ef87e9044d08ae076822b044b06c41c88393072a2fec6058225178508ae07685e1007e12ec26084c51afa36046c4869d045635bc14ac70b238508ae0d88319049a085c3ef914d100620cc18182ff0b7a16ec115822f052a013c02d8d7509d20f4c25384230a1614742018d7898fb1c243654bdd81da471a112c2950bc200fc1018223044a4dea319c0f70c652b5e3aa83848c671a5c24c42979a9e036c3198d73007e17847168da11b621f7c7438e17052e12ec26084c51cda39c47038e78852f06c4101839107260e545fd8c0b17860bec14b46339a9e036c0eb81df1b5235ac6ae81b7007e178410d87df0fce1fa43e586328fb70d546b480ed07260e540c7837706e636043a88c7d17ba0bec113c1b104060e441ca82268c6703b456b8deb0fb60d543198d688fb706c41018391072a2ee411287a3010e0c72319c1b104060e441ca82fb06e62eec113c227044a1f6c3d18633010e0aaa6f5c0ed021d36a66a780db1b51373e172822c9b6347540d84da9872236a46e78d9918160d546d84dcf8bc200fc1c88c0b18360dcc10d87e70f9604626d4cda91b32131472284bb1c721a742608ae91c7936a66d48db1097613142608dce9bbf1f9c3e5810e9b9f3a1c7138e1f1c0e38826e3c70b0d95370e38586ce9b633a1c6ca4da986aa0e4460483a7180d353e06d8dc71ac2353c6e781b107220e547438dc31b3b0d541618bb89b1b14346274d4f857a3582694c7cd02292fce2e586c695af0e441c98bf317ea0dcc56b481981da00f49a3437b8bea4d9206dc0db06f620646b04d25886a4caa68cc253246d20666fc839107260c3496b830f00421a7c15e83910b960e541558dc31bbe363425d81b11b9e0b0c1c8839517862ee45dd84db06ea0dcc5e6857715a112561ca838686f7383c06d837b1bf206c415782bb1afa35a425c84951ade4d04124827f050234946c28053116217ac1618829101b4534116449585720abc6b481b1072a35cc1618387872e2eea1bdcdeb0576362206dc5e11a9e4dcc06d938326e6353c06d8d5d1bf235f401f822926e9036e06d8df906f612ec2628e0f1d6d0dee01f8229042e1f9c3e5837b030604621bdc39107263a841864229849606c206dc391072636dc1878df91b620dec6ce8e0f1b761a3c25c82f70e1e172c7478d950b8a367468c803f0362080c1c3824b0586085c3ef87e30fe6453442a8801113e36a48c786290c5e142c33c82850932125475f82f31a52002407a81f501b6) (ReplayFast.packedGroup 6 0x37fc12e9318818f0fa4690841f0b0a33cc32f85110e32107c01c85d909660edc416888910621f0441488550f4a16f429f86b70de61bd4441888710e2213c0638433039e13841e340c7838e031c67485a4839f213c0e78599085d33ce2c78cc6878f16f42dc83c699d3107c01c854108c602b266fc3ff1376107c01c886f0bb212cc1db882910aa16f431d850d0932002466f8e29055e37b467481551ab533a641887b9007233a266fc5bd07fe12cc20f803910de17641db882910aa143424c8009105a222466f815519e61af267ac5d907d209a430e4cf38bb20edc41887b90dee055c69e8ce987d209a403d4cdf82aa0ffc20f886f0a1a18ec2c88cdf07d2331266fcd37055e34ba249c5930b2a38449148e9087ff26ec1ff8e9b10de3b0401c84170bae12c41db882b0f52124c37b81571cb933762c785950c3619e4242449390de124c67085d70c3a05541378d5489270fa466f43ff80723b048fa8eb30d1e21bc2eb8e9b011633cc25c84170b2616442ca8ce919d633741db849307f20ffc4144a9f8ed61de454f4cf3840208146f282af1c4533862c985950bd617a470492291d1126ee4378da327224edc6c689ba99bf05546aa43ff906633841ff49bb882e00e443785d9246e3acc04585930b22165466f8ce919d633744dd83b70922124c1fc882919c31e8c3ee804f078246ba66fc417246e3acc356859119be30f42c785930a2a12346798cf90f0e1cdc45b88792442328a66fd2371d66163c2c885950caa337c2468cfb19c24dcc67e4cdf8b1e164c2ca8cf319be33d49b9c461090a3aa26c6d3b70ee636349ce92370072176420c808b0b1e16440aa8d5107d20ecc41887c1277e4dcc059539d883202849ce4d8d896636329dfc419011648dc28685470bb200e405987c110620ecc1f493bb82aa35429dbd23701423a5c74d841f09664e762c781d903c216446758ced0a7e15046788b090ea606f29c8d237014207640f085911b6a36ac0dc8db30a1a4e442598b18a72336ac6da92371b66143420c87731b1a163c2c893738aa633ea6d1c86f0962135c6da8dab0832022c2ec8039226620c43e087e9016606446d182b910d2363a99dc50d0c6546be2f191af1d1148c634f916581fa0c4a762c27f24ad0a5e2f082969d7b16442ca919a9d6b16442ca8ce09d5b228c4424e9f8b1e16443a8857e9a630d546984e8d80b617bc1e24e818d1e3a048b24e778b1e16542404e41895247bc00d85c5235d38f690786fc9b73060c9b94d8b899647d26c3c065235d2a7e0ab87112431241e2c985951cd921be54f886f0962241c6c38ebf1d3e135c2698db91d7a00f420a8d8b076e178471e4d8b90de2a7c2648eb51d7e3a7c2698ebd0a1a135c6dc803d01de14142588829106221543e6849902221a340c791c51ced2a7e4378a9f1d7a135454f8ebd10de131c6dc8a9f1d7a3afc74f85951d6a03bc6c5841126563ab26c5c03d1d8a21bc2588d2922d52a7e29c886f1d7e3a7c2c78591082a2a7c0918aab987e2b7c2a08c3c953f3b1425885930b2236e426d803d22d60e948d288311c821f3499d486f8b2616445558eb5074a46948fa84a923de48dc7208db901d6006c2e2868d1d8a46bc746886f1d7a130c75f8e9f153e16542ee841524120eec66e486f8b1e164426285790af61ccc0c185dd0d7e48c44374aab920e361c2c785911b163b143478aab1d7a15e42bd8733030606cc2ee84b91b7200f474081189b172c5c5558ebc962f163c2c88d8a95573afc74f850d09663afc74f8591082a33aa483cebf1d3e164455593831d7a106448392371d6a14342598cea920f241c2648eb4920f4e0c26b8ebd1d7e3a7c28680a103c2498c258803901162a7c2c985910b2a36e40c680ef120e2c5c0888aff0f8a0eec3d18e8d009e0f4a9c1c75109a64e0a6f4c7510b1e164426c857895573b146f48ebd15564e449ce53ad882e0eda9ced1f51d6a1a3c75f8e9f0116163c2c884170072177425c83b7106220b43e088890d7e1ccc2be818301654e4626a8aaba75636e49ce939115554eae0508e8f8b1e07640f085910af63a3c0db539d9d7e105c74f53918b1e16440c1818b0afe1d5c73b4de980723afc74f84191d8a022c2ee84bf226620c43e087e90166064473b82b9043637a29c7c3b725320a5a9c4c5930b22165420484070042172c2574d299a5220c29c1c58f0b2215e2326c5910b2a027c326840e8eab1d542be537b8d3e0c4a9bac7550afd4dce399857e955712c426a84c709a636e475a8ec5007a45ac0778aaaa68f1d742d1534191461bf298dc5930b2245d2983c5930b2216541e883d30b86006420751c7807e4a6c1db5133883e0eda740d2310d7d38f615d8de8955746fc0884a9f8b1e165454f84811d592a7e2c785930b2a38f45558a9108aa2a7a71ec5930b2a38f4231846f19bd38f62c785930b2a342c22c8cf2838b07142d24d83805a037c6bbd31b00fd35b6161822c9123361c74085d91122357c01e9269076a20c43e681150b26164407580ef01da35fc6b686a9095d22466c393411aee4c1c8fa8d7f238e3a042ec91330f7220c444883b51c7a12cc378935d1b05362e3a885789aef4d048fa8d7f1b0e471c74085d91b164c1c25c8d76a3eb164c2c891f4a683361c8e38e810bb212c49838d779aee0ed2983c03302aa349a934c4b1098a)) (q (ReplayFast.packedGroup 6 0x124c30480ed0076085c3ef87e710061efc288886d0d2e1f741818305056a0c6c41b808b0f460fcc05980af02ca061c060805c8c13181402882b5106d179e420876b0ef21814356939e8bcb176c1318d750b7d16ee6c387da864709d492b40d78b26165406b431f80e6218203dc5e90bd6182403d84b1030b131425d8493246e21b203dc6090bd217ac2d985930b2a0c8c03d922920de37cc98d924110d901ee304803d0b6601ec2f485eb063e124c3858323076a20c43f48829100616ec2f18dfd0bca41bc718869f0622069c00d860b048a085c13981848bcb0c5c1928e3101da0c0a191c5e90bd60c8c03d431f8bd217ac03d831f06470fa40af8850863f182401e8323030a17a42f5807b0bce17942d985bb0bc6164c2ca92350dea182c18f83d11bf90c7e01e83b5105a222435f833b0c1a164c2c28595245209cc35b8885101641bc718831f064a2ce235bc2730b221c545a4460d8b26165468f92291a390c8e2d985bb0645182603d86050d6d0c8e1919235076a182c94d43238b6616ec304860d06451f6e6fe827900c61f6a45fc03b022921fe0d9857a81af38c49148df280f7035c430807a90db164c2ca8e0524523a1203dc86d0bd617a442080d710a209c403d85b30c0a144c2cc8185227200c418b82170fca20441a38609018d21b62f585e910821dac3bc8605273e124a430c10d23f5217e133821681af01ec98d85e9120e3a140aa80d70976217c07785b30b1e165408a8705105a0ed424081ce90bf217c01d818490bf181401e851280f717ac2f485e303ce1de419a807b01ae217c6fe8861007600bc0c28d4510d309d48f8485f8bc6217a430c07b01ae079c3bc83350bd217ac2f1876b0c0a47ec4838dfd1c6247c41248275030a4bbc25892190e2248dc25d8e8480f7079c3bc83350bd617a442085b30bc618140868513030a099c0aa88510062085c3f387b710be37f403d83eb109d01ee03d804f0522091242fc5930b2a0f42428c5930b2a35149148d32909f39dc74148418b26165472692291bed20de2c985951acd1d568a687b08de700fc9d346b782ae16620c2c5930b2a0612063c5990a260144437859109a2031c6f08d6326de37a46ec8de50bb2105425983af1052215499d8dc90b321a7c91880510a26358c3b981e117961d4c9d845bd8f7220da063c5bd0de21664028886f0b2222449b78263007e176c10b87e70fc220bc3d483b30c3a031c6f4841519c118d6029931c8b7b16642c7859309ae1422268c4d123e91666289805110de357c6c780dd0b32176c06e803f0b7a20c43f488688b7b16449b78dab07660ed420a84b1162e36d21f9c5910b2a0fd41f98c488b3339dc6de859910de144c6c785db0402035c6d785bd10fe1ea42dfc5db04c635622dec59100a2357c9b78dab0c760ad46cb459b8b22165404a840e8b33164c2c8868f0d2236cc8ba8d9a8ac706cc2c7859109aa15ea289c05105762242288c4c9246d1386266923689b31a3c35e40f180a622fa06ec0dd07ba369a028cebf00a203c426a8de9153d133e01b886888671094746442b876e31a4059441987d24682209c5eb00a6097411644018bb645ca1e0c5d907810ffe0da858f0b2213643aa43e18db2220a1e0c3b3039f0fa41ee83e51d06241c6a64189899e47d20c2c5eb0bd203d66e092291ba903ce63483b281e336ac0788e7710de36bc209842507c2165466040f180a24eac4378da701ba36ac20b80390bb216542c992291b26035c25883b710561ea412b89071a56014c7458cdd01c236ba06ec5930b2a0fa41e980651a5502b60fb927280a321bc2c98595137601446da8dab1b7a175c01c84bf226620c43dc80ad1b4e48a44838d931a56014c1f4825d00f502b66de8db5097e175c01c9133105220cc20c808b014207640f081b9015a100431c86350b7e16f41fe85930b220f7421580f119ae12fc2eb8039226620a41e080dd0f4503c66de8db5097e10642c8848b09b633aa06ec12d097e175c01c9133105a21b44448d170b2616142c88db3074a46946cd80f301ba1b5c35e40dd89ca218442d87af110a06242cd8562815b035c25f85d7007244cc416888910621f0441487a50832022c68b85930b0a164428685131b660e948d28d9b040e1a4405686f30dea1f7431a83f9110e217c06e84e309ca0f7402c83c481bb163c2c985951a16150458a40d78b2616542f585e91b2648a46d340ad8d221adc2a680b280a30ffc4dd886f1b16176401c841f00a202b474b8ea309661a3c1db8829018e1f7410082051bb20abc70d40c78b2616542f585e91bfe48a473f40ad883e00e443785d91b16164c2ca80c71d7202b425f83e9116220c43dc826f22ee3a1491493191c09031e20f80390966368442083b6815b362c9dd405187fe26ec4378d8b0b72031c74b8eb9011618d431c93bb1b16037c20f84bf01ae00e42ec83b710621f0406e83e910561ea46918585015a06440c28e6f057237841348cf51d161bcc37a80512375035e01c85d9076e20c43e080d6818f16f41ff89bb083e00e443785d90b0a12cc1db8829106221543e08cdf1a423a8c0aa8d4907d2031c24c800b01e203d475a865f039e03741e380d781ae02ba1e3c851085d037620f80390312037405641cf81c229f2063c3e9083e00e42ec84b3076e20a43d285930b2a031c3f68e7f2452) (q (ReplayFast.packedGroup 6 0xc7c06380f504ce04446e88d6300a200d40c5818501de4912088c27100ba0f742ec821b0c0a144c0c2803d01de044207ac0c70a1a134402e83dd0bb2086c30280f50a26061401e80ef07e604461da88310f9a0c8c6a083ff1a4d03d6063850d09a201742ec860509be014407a8d63022200fc9d244df80ba0f742ec8185007a03bc1da88310f9a1fa410b84de81eb18142dd40c789a218142c280f5018e04442dd80f50b0a1434268805d07ba17640c2803d01de0ed441887cd0fd2085c28845bb82aa1662063c05d07ba181406383f3806601741ee85d9030a351a088c05d07ba17643028d271a5e014401a83f281eb161428684d100ba0f742ec821b00f618142898323030a00f407783b5106220ac3e687b90f5245dc30e8d270de2470c07a818d02211616136831e8a2304442c7859103064dd46b1818d1bc90c7e2868605063e055c2cc80ef0b75143e2ec920889bf358c1ff8dd0863f0c7c10d84df1b9a0c8c1378d3c89bf098c18fc4d100ba0f742ec8605063e00fc26f8d7100a206141da88310fd2133a26fc31f007e01741ee85d90c0a055c2cc83f3830a4e9a18fc4d100ba0f742ec821b0c0a0c7c6b185130646061401e8d471a4d0c7e10d83f31b9a0c7c1918d3c87ff062c08b431f8c0a0c7c02843f380ba0f742ec860500a200d40c283b510621ee41ff815f07e50ffe02e83dd00f617643028051006a06141da882b0f52187430d878b10621f043dc882910aa20cc28680ef021a1344356821b0b1e07640f08595064609cc8bb8d150a1e137c2698d550372063420f83ff158a2b2405a865b08c24b7a26fc78b0b2616142ca8b9b1742196c26f8ead2605143e42a86950932143c38c8d550fba134c491450d89a201741ee85d90a22086c3028d7f00a200d40c283b510621ee43f4850d099e378419191771aa11436288850d04c63782286c32304de3542268c05d0a2213442868185007a17041ee85d9076a20ac3d4807b0b1e1654136861b1bae19e423f8ea48b830174268850d007a06142888e590b82057c6a845c187ba17641da882b0f5220c43dc88290f4a01ec1378e7d19ba3a92286c5d90c0a144c2cc8d8b02ae378472c803f04ce085c9c693ba89a301741ee8605018e01741ee82bb0a1a13449c18de489a316449b784d11bb1143615d8263007a01741ee85d9030a0ed441587a910621fa43e6882910aa01ec30e86f10b224dbc0778117042e060c6ec8e9f1bca1704286935f238917963c687d08b8337940c78dd087e745dc697421b80ba18141f985991b16381410d85c107ba031a2e0c4b91c21086e30283f30b32144c6e085db00ba055c6fb826707ba086c9d345bb8bb2061402e83dd2411166e9a28bfa87e7061402e83dd0bb20fca268c5910a1a105466243ff8a1a1f5c6d043f3a412164c2c880ef01da38148ba8df2843700f401f85131b81061e100887b2366227a0c2c187030a017410d84b1246e00ec2ed84bb07ba4ee46a8421b8962061c91b81850bb601742c785930976057c72c82670435061e0c2803b0bb60804258810d00ba01ec2c785930b22165426283dd240638441d291a5095247bc72380eb0042006c2e2868d0b96103c751818706060c5c12282490437086c9d4418790121eac41785c107e60eca0c2c185030e13146f64187896204342c98591030e13149018e1104e64cf42544187896204340f385930ef2164426292031c220e948d291ef23f60cd42e28868830b12ec25892371bc238140c2832310c10616258923709823acc385935c81eb355406bc02f22ed01762ec80d70962017206bc60501ae03d4289818500bb017442883e90c0a035c07a8513030e48221fcc5930b22390210dc6f10a1103d62c9859501e9035e1fc821b0926035c436805d10a200c413485db0c0a2a7c2cc8187097a4d321fcc05d10a200c42ed91730962017442887e7105e22c210dc05d10a209a430283f90b32086c10884d702ae0a445a243f981ae21b425d805d10a209a40c380311c05035e06b85110925035e2c98591074a469406b83f9098a0174428826900624bba1fcc6051b16166218dc0fd0251086e3028051106e16642c785930b22165425891f510da086c91484b310fe3a2210dc6050b3212c48fa886d00a220dc2c78591096621fc704418781de03b40c3886d0d52035a06ec7c9117d0176483884f120e0ffc733867d0ed61144302877d0d1637f406e805d0b8601ec1918dd50bb6086c13188370b3639fc1fc831b0b310fe610085930b221654268886d1896316462e821507f2124498743ff920e19f43b584510c0a1df434580dd00ba170c2c885bb00a2166441b84d107fe166c4368e891cfe143462e45bb920e37f41918dd50ed61144302877d0d160c6e01d867d00f6163c2ca8c4b18c6116c2f2421b80ba171430285db00a2061c01d818b1bbe086a0c3c5930b2203ac07784af10d90376249876b0ef218140af939f108101766c38dfd00ba0c8c6ea405d80ba035c2dd884104ce176c98d886d1b0e181401f82170fce20bc06e883700a2030475f8e7e81bb00fc2ed8d870b1e16442ca80dd233639fc20884811d05037602e80d7263621b41db83b30976055406e40c189764eb202ecd871bfa018c039860d00f61df40f581e70b0a1de410382f702be210419a8245048e092413a8dd505aa176c3268e7f0bce) (ReplayFast.packedGroup 6 0x4df68f68246a6eb127c27a537382b607b29afc31306714d760ee836ea27b44f492a5359877213d28e4c717239216928b0c5550a7e30f20b3c54102ce458292dc55724b532962a68ca4a69b1ad460d52ef8ada4bba71ed1c30dae38f2972c20d0416083c97253458eee1eac8b681430fb64b3427a53419e0a09848114e038bf2380a96ec45b07764b742d245f18be218b296ed2dd2521462e064845b23154cf624f86aaa67707dc23185a4a66b17142e586768ec71634671871b0ec54cbe19a8333027e090a992c24b1fa54c76123828ea633082c1078332a61f22bc39c476390ca1d8a985cfe90b4e3f92982c5f10c51170633885c0979707e43c9833f0b4a2f2c43a53038f0a1ad437d52f788be462a977c49b10d12f2e4518bcb0d5a4c0a96fc23300e14b3610783a50d5217525e5c6db02621dc43bb885b10162f2a960c3df207d3ace36d8eb2a543117c062918a97971394950848b05ee1aaa38cc71917954a1e3c39286a56f05d40dc529f86ea1c5c35a8738a53703540f6529583e62842943c5550b3949e627c8b46a4bf122c29b525d99c621264248ceaa49f03248c5c131231522863c288a0a48f48dc0d34c479872114c62352458d6a2d1291bc6b5178530ce6199254a3170eec36d918aa46b131c29b522984c6092c785520f87ea1f72901d0b907ba429a450c6b520e6228498151f584de095413090249bff18746ff828aa0e71e1435a9072a3c315bc93651c58cd212028e1c78d0b4946ee010801b01a946ce96080e8a35f155c0548fb0a34b04c42724dfb84620a222dec0551bf616f403c51a39f661bdc7da519b9da60fa47d9513988e644e2703ce071bf1462e9438430a3071adc825518187ba40128b7c55906f2374240ec45d0f16184433f881d24a502c619f80b08f6745bc13782631de51e9e03c87b30f4d45ce29a852f02f247928b7d04b04c23d22413c79324ba209a8adc3bb0dae139a450c8931141454e3c885a4a293159c29a51418282091a89cc611210944ce01f83b6910301544408d38a2570d8c0f650858f2222542d250738ab61cfa837c10503d935de0188d76a0d705fc0bb84ac9e7b222c8a68df89d83050c19b4eb582be0a22406c80d0fbd207640e88989d5b11d43c68eac85fb00fc17e4eb3826220e2756c1f70b4a3a6e8a480e89bf317bc6fc4e8d86220daa740cf2107be429a3ffd07d07be3c4230fc7ff0fc2085a0e1c1f106f222a20ccc0372732187c10b4197832e070c0cc4e7d898a1432733ce1f00de19d43ed4b5b96ea0cfc5ad4e5d84da094c81245e5834e294452785e51419395e26283190d222062723c06b048939067208f2704ae3bf2720c26f04aa417a714c26b04a63bb2711c17f06dd387e03782429c233bb412b8ef69bef032c6fb47eb8bd6104c3f5861a90af215c77945a18db21682707cf3f07ba3d5a706c06d09e20f5a326c64d203d38267b680df1de51fd63fa822c9c0f1fc441a91809c0710ec6ffc06f07a9215e1ef903a90730eec92984e710ae20e241ec83d0b4937f6073937c90430e7c9a088209bef024c1684df38776139a6f2c1f91b9d3746910918b104d373e3c9925f104d22068f08078890b19d4242471d8e3a22026ded301095d36d671e85a49b4708c419b40b58462337a058c6d90df9000e05a80030161366e0198d9a9b4301948ee4d9b80f2468c8d04d99a41e16926cbd07304aa3d5a44ac877112a19fa6c9c70f0c61363616586769b1700cc1f4805308261d5403c4d87886e464a6c1c06507a935fe63283b29acf014c4148831105645343dc87a91b9d351e172861a9a6705bc0854d238416460a690c4bd1d01204e99688129a3f19bc9924d1d8ba245ba2ebc5d71cad089606d822489a314ec26840c1807a030268bc2611b0516863c285a09a2b14fc982485d88be2172685c46325bd34062ec93a891834cd446048098be22022305c1050c1514362f0850c99fb00ec10b4cf980724eb218fc5d9063d33d61c88e1e99e700d46cc4ceb81924b32674c37d253d338e0b6929499c3151c9274c598bc23162266c4cd1c0d2c5613e8b148f5704fc3d544018062100266fc1371c1d128e37284a299bb132c9ac4cd786fe454a662c1fd25ed30960fe8c24913f07cc95b487b840a227a100c20110f5209e3c9882698d304342894c5d8b22450210dc21b1c19316601f83b298934214161906a8833176420c4bcba616097c1368ef6974314742064b9b81f204a258ac709242d2ac62f885f30f0126ee14f8e38924715a462a48bf8126023c16a48858b464b74218486982ea14ca428c5c70c51213e03683d29083076c0e981b8906f006c09e932e901318f42ea47db8bf20f523ebc06903d91f4689587d1152a117c67147d188ea116c54647c98f9211d42398467152d1f263e48ab108d22a523e4c47708d634023d5c237066d1c66135930a8deb0314231842c8c9b12fc262901a8c3b18741f3864c8d6f0f741f2903a8cdb19b41ee83db223119b687d83e521dd19361f483df21d9187630e8f4907ba3cda30ec3e507b63cf2306c28324ad182e0f081df0c134b2418945e786e62b8a2e0c66d0ba9161634f86c68a230274291840c8a1b00fc9c744df8b2249e2268c8b312d2167a1ffc78d26050fce3488302863f0f7492341118d3e1b2207ac03b22b6085a063c05d0c0a17641ee84d10a1a))))) (q (q (q (ReplayFast.packedGroup 6 0x19543348659148628fc0fc8d98a163105c858513d948a4f6c51f4a4d8cb20b849f04a3f949228fc5178a4d249e291275dc78d03ee161c33486590eee2a846028bf518322eec685866507161b6423181390b4a21c4423888325221c6c1dc9375183d17963c685870bca484a6f9c78d0b0e2f145e68df3177116869ef82e103ee2edc2d08bcc9bff07dc3c6865917ea306436c80c51bfe2b6c2ac8885182a13e460d86b507ba48422d0c5a109f22f0a6ffc7710cb21ddc0fd837d23ae05cc1b58539230a4d644424d0b83ee1e342c386690ee2196460e8bf51832342c36b8131071a03141f7933b182e21d443883f110b61eb460f84e502c6497a5e0c66915422f043324df38dae47226e7c777274e13d26ccca57147e168427c8a4a97971e346cc83fe97830b845e28bc1176e118c5e54d0b978e342c60c4d0d887e035267dc645086e101a41ec77f0efa191c155883d012e07b2559c1f7156532f635a855125a92f9e3c4837519c6499492a4bd191c6115446f4ab38152496a550c93314e30b844aa4a659f0e037c7904a5f87e23e92518c20d04120afa507d19d0601251e02d822e8f57283c508837714c90b1e89e8c4c81872f4451840498efa1ddc98293ef0cd2012405c80b703f6030c1a581371c4e1eac06a92f92771030e061804903f602dc9f793050d060aec62a93e9034629c2061c04903f602dc05c93ef0cd2199c06193050ee219645598be1128e32f434182bd056a0aec32a92f527d229c40b781750052297c0408aa080934c141638137009207fc5f34049a60a0b1c3bb834b0f56012471393ef0cd2030c5f08cbd0576056c1484cbd826e0d2c9c793e6858f4c1415d82c727d132de2b4926c928f23ac4cd82e1128d2f86476894905c22672550cdff17c1297e5f88a7715422ad454a8a5f155a29ac1c48cb6978f30841708bc697e31e3c65e4ab397e22aca675c041017532de36c85490ec532966528cac996b15842a5855d1a1931de3c2927698eb150c3b14a0f86ea0de45074be7a71e2f9a5f7c2ed05ca11c45ea4be7a6da02ec024c049010637ca5e7cebb19620b845f742f594e62a9c1718a38819318f432b40c3a60a4fbc33480c909420bd40fb81a70f1a02842d288770f86030c074807327e1030e33480c501862f023fdc1f723851286237846317ce0b8464f42f581924fbc0d393050caa07dc3c685a510e219a43fd81fb016e0d2c19d85870cb2128461382f5057629c217ac84702ea0bd436c933302e63012538c34b0cd2199c3bf877d247a0a2c0408149253512860fb87711b9e4fb42504a33996a13e465b47fb85760b1e9b68df3008205640a482c68bcb211c67d8c27180a0ee499983010dae3072250c1f705c2373c5dc837517990bd66398bcf18ea33ac63b42c7a71e02ea064d3ef0cd2165c9ec93f527de19a498280c9017202dc15d81fb1c4e1df43bb829127d2020409b92891a3a035483792f9062507160fc85a481930aec9828597034e4fbc9fa878d278a169443888470ff6389c3348679049219643bb829105124fa4040822125124e9c9f984a114660bd453881c50ffa032421783010fe60b1c8ce83532395128609b8041014219641cb88d51096179418084a102b64f8a9f9d3ef0caa4fca9fad3ef260a0aec33486670b2e1204522815f1bfd4fce9e28a43279e373a9f8c2bb05214fbe5e48c96a7db0dc49f5c2b525e94fa6148828900c64df263dc8930e6d2f4663d82ed17a14f9e3bb87ab251203548378028a75b0a441448081048d48f63bf877d275a48f41234e9b9d36168a71ec78d1c79282e1718a0a9e5304242564a7587be3ca20e2ca7b14da28cc5388a7714ea032422d878d0389212e0d38a51148629145178a49149a1e3442553e5a1de0f7c7a553e3a71e00a297bd2f717e94f865de8bc1178a4a845db53df85c24f5e19f8bb698f74f5c63d53dd9486069c19f8a3ea7b7291c2298a48a7b333443e88a7c94c30b94569483988be20e2410c6d9067e2082518ca59146229829ebc2e5179d4f563c38884a60b1a0498253d383ee4f4a97bcbbb182a306497b8c1ca7a71e3423a8db4a7a3309c61085a118354f3e52b837914194bde06492f6a79b07442d853cb92760b844c74bd185c22f42518c2e31461325e64b8a2ea7830f340384bc997920bb41728bba992f294c1718a4297d72fac1708ca8830f0b0c0c34be3a7822f8a0cbc7d3032d2f8664b82e117c12fc65f882e119754f160fc9294a7830bb41728bd28047005401180baa7731ddc68e8335277219929b6c00f26d92f8e5f182e119314efe1ee8d38997b1e1465e53bb882a107c7d54c338ab230ca837c77f0efa040483753ab84fe09d419b483d81364eaa1f6c83d07d9322e3c7839e95ef2bdc645837719794ee6013831287b317e41ec53b1a76214da9dbc69f062120863c78820a76314d424e8582a2fb01548bdc03122f9084e018917b04254eb6035937ca757191c15553a98bf20f429d3c06f0fb534763d58d1c8bcf179c6064cfb98324a445dd454d8ac2153467d53a595a20de45e6539f855e0db26f9c77f0ee21df43b48df2a6fb1dfc3b8877d0ed24df29cec64508154e461ef90f69be70a44145834b26f9071636b81c4909707e496e41c5877610c4425884710b621c40e28df2a71f1dfc3be938d8122023c0f6538380d20f525c7c557171d) (ReplayFast.packedGroup 6 0x1e6c3138781003a1caa8e8c1dd088614da1cfd1d1073d50ae33491e10f0150a622384490eee509e0f184f4a79b1c8c29b527d82fe49f270fc7990ace4f3470f5425a84a4fec68354258d6a3112395c7270e561752a11c66922a95086320941f813a1032a0ec5f30dca1752a0dc46b15491f463e893d8a83318fc320852ea82f19042ea541588864e0aa09c4c500095036020940ca823023c04a9154a81f011c0d9940d812a02ea181c697060547562f091d4a81700b403c482783f2209a9ecd3d919a2331c2318cc0a81319442ea54078cd637d26bcc09f1af150160379404a58318842ea5125a24a091a77bcef707d24b0263bcb4114322d4459d8abb034e02a42b081ef18ed501630083d49def3bdc1ee8ef0a807170c3175401a5920c3a93dcce324f64c9a9ffcc3527f630aa9a5c5df26954ff64b5895d27f71ad40d353f581f64fd420546a18d4a1a843c053f98dca1e0435284f4a7ef360407d93f581960b5217dcfad1f7a0bec7dc51dda3ba17d49c1806f22b1187e30f82f0a7e717dc12246998d361a643c053f18d92140436653ed84f6485a9f4c6df0dba17529f3c6530ba94f8e3cd922d0dba1b0c38853e1846248ec9efc2af05114f6e1a69122a7a31b8c05a4bcf88fa19a43cf868a96eb10142274b359ca610746b74a298372028411144a589e601b41eb407f894a14da03ec07f000201f250bca17166a28a41708b7485eb2f3c17a53c5874201940419196a7730f449d493b18bfa1e029accab10c5142be9ac863094eb29d48574a17a7620bb41718a16a7632cac1728a1ea74f388416b86752751447e25984bf223d3f0e090811b072a489c0f68171254d2ece9968029244e018c16b464d9f8613143264b7796ee28ac1768bb2a0bf092c12f905ea71f082c16c401d802a007404252df81024b7a9c0c13702c13b067609012a6eb00ec6ef82169fff3ffc26090f0a6b30a1c2fb8628a69b171431453458c221bf240ec65b10394cee2e29382a5ef021402f806508994a8632d92a0a5df0f5c0349154a53b019404252038c92101a8f0c6210e3d458e09b8338818f031c4374df58c4e04663cd868a8227178425d80ef1be9001608c8005022545262fa862ca09f09ec6c94ec187ba3ff257bcabf16f20ddc5ae45e78bce2bda733c4c512cd342e9018d0b07b642b25cbc53b22c5191e3238b9697e31e345f84e1f8e46452241bc6e5106d361e39392ee99371c8c8f04c7f8dda3b02638c6011c3d128e3228d86827b04f425143818702413a1e3c58d078d2d5e5ab8c7f18e232aa63fc33d0686320a638c34118e52e265c48c7f06820d0c63845fb8bf6399a63fcc7f067a326a94cc43b0fb54a4634085f0991f107c20d8f86961f32a46478373161d49b64f789f7091a278a1b1c09b06c604140c0526580ca1f6a92fc3db07ca432a92dc5f90882360a920c063247948a620a8fa4a0a33db42088f6a9f87447c25d901e9b1b36348288fc89b1b12e42628fc2990f177401e84c524661b025d7cbaf067a0d0c6434c8d86e6323265dc5fb04812e265b38b89067e2d5244ac791112a168a5cbc5fb1b192d5e5cb8b69067e2d5a63cc3e91d992ebe65d834118f12d665b98b59067e2eba768ced107ba3b5a87dc3e907be43ea8fac08d27013d4625f84b31ea13f1e7e7824f1f8d362e1618d8a9c2347d49148e1092cf0a5c2f0803f12cd484e2ee9240a41303bc2ee84b9241141562ee9054842709841094fe79fda12e47f351b581de12ec9044c59852e4a6462c5025897246d2776d02524263bdc776825b1ddd484e9098267049a3c2a909d2131e4d409692d827104b20994812525ba4b6408412e9034a4b709a4127905ea47b17ec121521384a23bf2908c0332369362e12e8d8aa183131425d90c09dcb484477284b91dd5484626284bb1ea1414625d9050a3931a3c35f4fc79f9e097482a84c51f8d470e5be8455170946ae5bd8b8708ae2df28ccd1990a112d6e5ad8bb2a27b46ac8e1913d1de5470e12c8265204546ae82e9031049e3c828cad0b920ba0974790513d849a3c1280bc45d17193e8679083e921713ca61f38ee89d773aec79983e51e5d3aee1f483e721ad389e22091949bff00f426291b49be71aa47944def811237ba6e7c1f3253936660f888209a170f949014cdf8efe1df464bd3010951313625c901697cf105c17ec5e105f92f261ef8fa095431b5c2714a4d88361044867489f8a922f9a425c0ff0d55161644f91ab189912860bc93b080931ddc02484a1149a0d2c66f92890472212c33486810d06195427e83d10a0616140d38aa10cda2f0660a82e117792a8655082e1269a309a550d2471799293625080490cb2212c33484fd149a4bda425cbc9094301243bb84a10696337c9448239192e19a434086830caa13f41e885030b0a069c2d0ca57148a292c35a866c8943012432c8c970cd213f489e404990962f1c9f780490696069c3bb8cdf0cd204dc31e866725124b346e793191096195425085a08bcb087404182908b4307dc33486591542199418385e507120b846f9404990964fbc02481a7178e195434085a127be309c19d8e270cd212843348d0b1d7604e46ff45a1978e19540fb85a11a162fd427c93d08b430b8449885a1178128fe24d858290974fbc33486670c7a196451f834b268a212a51fc1a727de4f74528866927b2)) (q (ReplayFast.packedGroup 6 0xfc4882848d09fa26aa63bc1752579304e2ad854313f12c764a082e513c527760698ed8913b177444e497392e60c044ee4a338e2a33843c286b510c64c3a376c6ed17251eae89f92a88f0707ec97c464da87a0b522f3c37915b1050e6098ad8803b2ddc00e8c77287a48bc15986550c02526499683a12812527427f862f055e52b4151913f26e64a04a0284dd072a019403983b9010a13e402186cf028652ac8aa87830f3e35f424f815b111a44d4291864d0bce2aa41738a328bcf2c742f387aa963b32bc1738aa48f571eac86a855529711eae3d58a8f08ce2a023d5c2e708ea11bc64a45e7a6622c7456c85e70f5618540f994b682870194042804300260ad423e8689028552e639994b90aa22c2295bc1fb256d52e654a82e7194d52d62af8b0ca95b00745bb8c77287a48bc89f949d29324cb49b992810c02501427f839500ca52d4a55847d010a004c02080430287241c32a82b3295a13e42bc8143037e0602a5ac01d293a13e4a5a54b788ea0fb2a5ac01d16ee526463b943d293a1e5c3cf928109fe28640d38b4b167a2cec5a88b4503ee1c5ca59c375197931de00e8b77293a13fca4c806525521f6c8d68da103ba0754042804100860114a598e5d18ee0acc0db4c778f2e46b414f8c76a96752ac27e8480a93b38849548e6ca6e7004494e414382864dcaa49d49317291f6e95487db05ad3f163a687450f010b1e1bb82c68c9b3f14131864c803b4cfc16f933f00ca02140228c71003a3972a16c4351b0128de51b8bd505ba29baa15c41d14f90076a598da10bea526400e8907074218bc370942b22d250b4979949ca9674cfc0328085008a06c4129824b02be372aa4ed1bd293952c635084aca95f2d9c1708b2c965f2cbc51154ada9320e849b094090e562132a55c68b0bea18baa54c37d24715296a5281b6a94f17f419b54a582e63982a51d16f15811bb6561916f173117f62fe86ed26c1520e80a84bb2225417e27e8e6c8dc317f437093609cbb057c82f8e5d2905528628f87309d33107c20b8e98a93f15542a78ba6a93b13fc9b0549b8a4e136aa4cc66924c9525e31e863f0f012cbe5b482e1165d52568b78a08a5374e3494d533fa67e2cf2a49c67915aa0bb451154818cd652025bbd49318462ddc5295493a926290c1758b3ca9270ba41768a1894e70ba4539512b8cde175432182d4865b0cb48954cbfa5524e7465f4bdb85d20b9c54b4ad594de2f6c5b44a15942a0b8456a4cbf81f60b4a631cc6308de294a5bbc2e716992ade5bb8ab705d60ba453d4ab7956e0b9c65f4cb1954e32c45d25491a55203ea658c2e71961523e17582ed16d92fae5f58a96a8eb107401c83b2a7334afc2675233a4661afa5ebc79b286d28e651c82dd05b629ca51ccbd705ce28e297fd2ff0b0532a6250857e94f300e40729398815f022c0574a3d8b9651d216fc2df14f228f25edc2eb195128de17382db146d29e616e82db14f128f651e82e717b5523601e83b2a91742e420e8f8ca9133da420e9030a90f00e4a42c5d90bd635faa41d05f2042095c81a54818f2e1a2a82fc26320bd51fe33580488f77287c19f8a1a8007176407280028de71d9c3bb868a8b6b1784379429b8072022405787bb0f821fcc418829b0b6a0ecaa3ec7510cad0f6633483d8a8f70d045fa542b8f2a50aa723c1371c8d481e9038004a8eb0a8c6594d7d881a51d46be54798c9214842065477886a5012a3acd79243a1022a39c521240551c612291db00ce0b52a37c2c3045951b621a83d4a8d702943d15469898a43829edc6e327b54d1636b9344a8cf1414366419582ca0ddc0ca54658cd20f342264a0f941e45b2a31c5cb0d99518627e9360a8bf0bb4525545d945a0bb45bc4e8980123a22968c6870cad219e0638698909b164c968451b8b8a18ba18ad2c90629071e1f8871b02da338c28d8867038e21342174d918d1e03bc6c8545b82f21274298524981f204a40a39248a8b309f498282d69a5b06c412a8d2c92d314f41f8851b8b4625a428d4ab388de2aca745c5d907d23a2a860c51f094d3f9e8608fe6a48b49145a85425a84a30e2181c0f70605515e20e8417208151563bb9241066d514e320840c9ac318942ea4225844a3582749c41d082e3a4aa28c3971829513e3b784f4a89b42c47c384111f0942c620e90b0a0ab1724314400387ca107400140f38bb24152001c0f30005173e2e78656a897173432b54498b8618a29c7c20d271d511e1ca879f0cd61e02a22c6e30669510e73981b6880711f462a422d880608b2059c4351b4100d601a818b01654f660c58ada97730d545dc524f8e1218ba678c663249d2c265848cf10ab233b28d0c20501121e8a754c5930b2a50ba6aace770b1e16547548d5527b131b663691a09d130b0c2d94d558b2a3aa40e783db07ce21bc7448da11aa9227625c8cf9113a4722a20c0ef097a426634784989fb742647ee84b91fb5426626284bb213116ce04494410b6a16cc3fac7f50535510610b880d0fbe50fe2dc87f3053520364068216a87b31c40699404a87705d40fe8569037521962a288b28a33151c28c485990ca2162a1cc3950ce61e02a1bc6650d1550be2fa83d082fb05f4a1748b991721ce2a13d42708992f76994803b17b91a6e34d869d10d150d60bf872f06d550ce2fa9360a8631a74a0bc3a3282d50be0bc8028a85b) (q (ReplayFast.packedGroup 6 0x19b40af8d0b23461bdc880889d22211ace3c68661262221d4451869386aa19843c6850307420e9432a8851091218740aa84db0d5a4c8c30889648cc30d542b589a511ba1fec4388847085a26b439993cb001a1984173891c8cc32374987800d11b6269c4d980c5133915ae46e846f1349116e2bb84da885b15ac210435586aa25aa1c7d22112a90d562e88027034e1e1427c850312be258c4ab8a7112664c3c006895b03f2116c2d2887510b64a344a7835506760d0c47c891486ab4c3c4ad83bb001a07e43c2845b0b4a21c4423887510b6456c0e6842d251a253c1aa858b14be0e3c4418661154221f441288a3118a0e844548bcb1b6a1a4c1ba86b30c2a25443fc8915053e0d2c83b4a7194e2235252fc3a3074a1c5c38a895124fa25821aac3a1074a1b5c36c8354940f24dc93e894493ff198c96e49f188b6494a4f4c34322dd0ef6228884507791bd61d083a50dae1b6437a49718b1616244f446af87420e944b88301139d185e1d083a50c2d1a4e34986af0df524d61d083a5126a0c044a1442f87420e9436b86d9085d27ae4f4830112ed1a5e63d887281ef1a5c07b49878e2e1c544c349b784963c024d1c2ed12a926860f98894933f210c32b489588c2196c44a499d87e249aa4ccc41721a1265e93e857e912f0fc444b429d811618ec14e49958bc233e21c7c389071e0034499480583c21e021aac94f0602257a199c5e104290c16371833281ef03dc1aa8305100a472a4c9c17306cd26461c683890689263e2f091c68bcf11bc0fb91b28287179c0a141678f0e059a4c1d3cb11b916ce01b85b293030b9c16e800d127525fe1cb895492f3249c1dd892092db197432d893d261e26e24a3c5ef128d236e46d859711fb4c3c24048f9846248ec90a829f0625236e0fb879311b6169443a88a3107623f4039896d0cd637d432a88f9140e1814058897f069608c491d82af050d25b617086551299246e1ef8f9c91fb0b8432a884507420e944a689db136e19ac6fa8a0711f21814058925312fe0c044f848f98cd637d450389b707421874345815f0ece02d4685833f12fd236e228846308de21144dc48c7871a0e3c49a488b8a7a4972442c3a3074a4f32422c3a107464be2421c3a1074619a423e84468fbb159c210458d8b0e162c2c68d7d13a91f6648c927d12511d761d183a5130649f44d646f592f20c044f546b187e2273232fd30f17a1185e46b830111cd17b61d083a521ee12cc87945178a2e27fc3c88a028a2f1e2c3c689fc885f23e4180890488530e8c1d292bd0a5e07743b882d488430e8c1d28d94877b11bc22c89d4832b0acc16a41699f7a037c7aa400d801a19ac442400d801a26744c78991074e140c4ca400d91b64c3c4c9899108b20e8c1d281f7133e14e4006899924fa26041de89a30f0e1c5c2d188730e42224c0b489a1032a23f42b689950d6a1cda0cac0a9032905a60b4930f13261084214859711b6264422c8885003e005c1d0842f0c4e263c240891b010a01d479b442f910a1e6c987859709021a2a210c99f0a72236c9878993132211640fb83bd13461e1c2d18871074a0e8c006899924fa2604062858d27aa4ccc21089970776263a210c42109fe2682210c3a1074a1b6436b896d0602265a1dec655110905a64cf853911b607dc98789931322116406281690eba10bc42392b882d3236c9878993132211644cf8539018a07dc0b485a31d3621c44238e1f0de905a6987899311b603144c8845903ee267c29c800d1332221446383a3074a02a447e8c9b0ada2b5c4d189950e261e1c2d1887110e6211c44986f5085e17b432f867907460e9439b83a7075612e435a86b10fba43f444586870c2e441a006c99f0a72236c0fb8597261e264c4c88459110a0314463850b07e2210c21080a5014e19544d185790f0e4c5438a84b110e221cc4b4884710c6224c0b486f5085e145c39b85ed0cbe1a3c2ee87d9105e00341de83b49087210c422884710ee4d1c217499f8b2e4c3c4c9848111b6264422c8025002e0e8c989899918ee23f405d91ae910b267c46d930f1326196c232899114be26743c8888528964c3c4c983a518ba335c4cc8981297314f40e348858f22236c0fb89910cb6119406288fd0aae02a474d88851c3f0f7c4c74a5f91b6264c4cf84650906512c4c888db004a005c1d1926f1c3e23f405d89990152297aa4ec56918ed49561bb9254a61f19d4987537387762174946530f87420e8c069844e921f243c17382db119d243e46682e1121d31f676c895d18fa4c3c32a949d0a120e841d294b929763d349b984b907be43c29b9c3a126e552ee00f80172976189c04254bb82aa406aa5cc5d10d99406e1d083a520360f7487884bb2001406e88d84bb2035527632a84ff293952de86183e91e4952b61d083a30cd2113aa4ed30f0ba21b1c1d2949d27fa482aa4ec5d10d8e0e841d281551e9a4ff49b9c3df21f14c3e63b930f13e6150c4e1530f98ee153c29d89c0a5f319a42234c7d98fa25727ffc76f23313b664ae840311fe31f61d389008807100c63b8c7d02aa13f476c8ce113493b661d383a1074a27044dc89bf091a0eec7ff4c7d88063b644dc89a518fa43d627e89be98fb31dc4e085d107420e9424683bb21e23ce425f83e921ea31f48794ed998ee100c1d38ce09afb13f44e74ce187460e944d389ad0a86) (ReplayFast.packedGroup 6 0x1b5437a88c902da0bec2bc838b871610a4933438b8b9a0fc44cf86ae85f70e841d1910d21f20fc41fa83ab074e230c1e1400d87420e94180897112b207bc2ad83bd0d6a1e1438b85d106aa02c4363838b0b9a0e8c006920b221a105c1d583ad08220bec39b9117056a195c15e92d1057622bc0aa90870cf244a4890905311063d341ba82c504de187a006c3a1074a0c040f783bd12b20d5405885792896210c4b0855b0d6a1e141c5842f139e338c3b1866310c6250c457929f001910be2ad871710ca10a643188af0e6d0d7638b81f92965065e1f0885910c9064e29c8c77182505961aa80b1077a071c0b281ef0e2e0ddc0cb89c1137a064c51990f4832f07bc1bb87170162060c1aa81650b02071c2e886c7077a009400b819713be0d7421480bb0746512c7d488430d6110a605488e486bb07bc1bb83bd0f0a0d544f081f31865065e3c283a3074a1ad4886911d0e72105c25d8197116d05960b2871703df02c44b541c7838e15842ae89e6838f272c2af89bc82cb0d741d183a503de071c3b781650a5d07be1d183a50eca16a429741c786ba10a495e8165830617441aa80b10d8e0ef4012801707420e8c05d81ef2896210c0b288e511ea238c35a85a71f46105c20e910282cb02c4a2588430b4e02a429c81650ba20d5405886c7077a071c99387d3116e10bc4f3878524a910be1d183a1074a41cc4ed84591f4612e47d741ef8a7205942e8835501621b1c1de83a1139626f446f878506ee1ad439c81ef116a22e445184fd137e169c07286d721de26941ee86f888530d740c185d106aa02c436383bd004a005c1d281d1038e02ec21785b10852272c4de88df0abe1ad40b48155241510a60128017030602ec2e883550d8e17341d192d10a3202a428b842905663e5420a8f908a33239446e855d0bd9145e4aa82e127960e9c4a0442f8742077c1ae85910ba20d5405886c70a4a1e042d3944b22d24ff4336947f11ba260448e435d81620d541d083a51049071e1b9895483270ef41aa89c3139626f40f98cbc816302c41d28c5d11ee25641de851912aa0dcc058888502c61f744b18ab311a902c60588517038e064c1ae842f06aa26f42a383a1074a269427e89bf091a0eec2d390f0885f0d742118193038e02c41aa89bd120215d4201848286bb064c05889b9261e210c49e89c705ca237a0c9c1c70326120c987835506ba0e9c58e88e486bb26cc49d82e511b9064e2178517038e02c4421835512aa0dcc3308193074e269a0c9c54b07e2338c43587d5032604342d3835c8cc3152c0b689cd24f62392217c65d085e255232ec35512b910be05884270aea0e9c670930f12760b8446e4427874e23fa1aec3a3074a441425d900a838f02c43cc928f038e0d7432a89c686bb071c29c80b10a2e1c6c2c4838b077a0d541d083a3074a0d74987800d0f1e19544ec84fd07e2338c4f7926d107e1b5c87290fd084e221a1aec1c706ba19544a5435d838e14e4058926f0a2e0e2c1de835d121610bc42189030cc614643b1435d8cba14e40588517077a25541b98939108613f41ae89cf24ba114c4d5435d8f1e05b438d858907161b5c459886b107e205c44382c506b919760e383550caa278a28cc78f12a9071e29c8517077a0d541d083a30f1614640e3865d0cb2196c22389cc838f0ef41aa83a1074a071a32ec9bd07161d8c4e6930f12820b944724519877a1e2c29c80b124de145c38d858907160e841d183a50a322404217865d110e1d8c41f8903116650a4482465d87420e8c32c865b088e240a28cc51912a9185e3308fae8a330ef433c85390a2e05b438d83550ba207c41b987571b4a146440a882306ba322c14982ed05d224e419d833f119a48ec46b451986e61c6c1d287d3107e064c28c810d097a480228bc35513be26b41d389c08163195405843e1891a46920e3c6d70db225ca058c51707160ef41aa83a1074a02c44de89c3138e25b44e088df172e161c29d871b236e0f844df40b1877a0d541d083a3074a071c058861713c627f44fb8b9713de1224a144617838e02c4987888b0c2e252417288ec8c2f1c6c2c4930f0a2e0e2c1de83a1074614f4236859d10f2185c44386590912111a30bc6d70db224d41728616838f145c32e800d10a2196c0e3888b928a0b94474465d8a2e19740e389f705da23a2428c9fd13ee252c22ac45511151bd61d083a50dae1b644f543e1860221c41f0896e838f1bd429e8455038d1bd61c583bd06aa1bd463a89e08cbb1d7c32d89fd13ee07e422a816d12d102c628b838b077a0d544e689d513b227444dc8587172e11b429d871b0d5e167436c887510f2221c451865d127e003433d80b0904b3ffc3fcc3a3074a14dc6ae852e8d670d541d083a51ffd1a4e2628fa703664022330c4b91f6917b61d2901b02aa3d341f483df0bd910b679d83dd1ea50ef64da835513ca0e9c4e4435592aa0d5432a83bd11e60bb450143bd89f2257c1aa8655077a140c24443bd8a0610b44fe88ed077a007c00b83a1074626bc42886110c3a43b404283bb13aa4c3c0248446877b140c1de89fd08ee26ba1dec3bd138510b6330842d08ea119c46f442d8d660d5421688e90f1a237c29e859d10ea228c34983550a0619843998025002e1fe2359c66106aa140c3998025002e1acc3fcc57709a602ec32a83a107460e9442884890c3a)))) (q (q (ReplayFast.packedGroup 6 0x52b405e81dd123e153c2cf887510e221cc42d880b0f5a224c1f08321125249f429b888512321c4c49783570f0e1cea03ac00d0a0a007c01285c7048a01d41ce800d002e0e94385870f02ae087c7e34075935201d4472439d873a260446e439d84aa03141d083df20b50e6e987890e86bb4c3c4ec432d9e3a0f7479341c587be0fa4856402787b63c82012c39b12ae0cb400693db004a489433585050dc60d349118221018a174401383a5062607147f3895c865b00341a6815506ba4f6c01292250cd61414371922304420e8406285d1004e0c4c0e28a75097225720e2c00d0ba21c240638cf50d990096006850524460d343718627075a00940aa839d055e0a42012c00d27a2260c1d0800d069a1b8c09b895527a2141c1d2830117c207e43c9802527564e040ea94ad12b624cc4ff895e804b03141d0800d0c4e0d3468584510dc6488c9ed89550a0e4f445f08793038a21cc4498de506e207e411083ad018e1ab4282879b07260a44039815b004a0afc1e180a10caa1a0c0c184810f0231f4a5687130a7202f474d873711e9009600686e30726007c01285cd05560d941968d0d0f010f0e012801701760afa1cec5d1004e005c09492310f9e1b321cdc9b3073a00341a683a1074a0c041cd80c5001a0e841d2850502aa278c9368fe721521c241ee90be8737003491185d1004e0e8c1d2839a873b0034911834d07420e9418085d1004e0e8c28289b306ba49b41cdd27d06250d7606283a1074a42a41ef8f2286b71b6c1f041638a0e1222062c9550786255c1ae8163261e16341ce839b067600344bf83a3074a0b9c49084ff0a0e141422f80c512f2249c495892510ba4dcc2d2891710e21b8c42384310ec21d7c27384e3039212341ad87d8878700344ab835d02c64c3c1ce839b119a238c27f850704da09ac47388ed0776197c1f6435d86ba0ef6283800c86bb058c987839d0736255c006835d19b20ef44d189d909fe4f441e143bda61e255c66c800d11c623b447884ff27a2454c47383bd11ad0d760b1930f06ba00320b1c39d073600344bf912702c6233c283850517c2250417d83a3074a24f432a854f129a059468a8a0682c7449c1ce839b001a25fc4ab82e109fe141c28288e711da23944ff88e3108a237c22886550a9e23d40b28d1502c50f0e4be89fd24fe27ba1decb4f25190eb63cd86270e210eae01f934a871f1dc43ac438b87d241fa1c4c68f09724d2a1aec66b090237d21aac6e3066d0bee23a856a838f1e1c926419380664e120b1c3a3074a23a493e88d8801b00344ac40b189ca072490d400d801a0e8c1d281630162114442281930a1649f44c284530eb9064e32e80b10ba20d541ae86c703260bec1d183a50b02071c20e838b22120e247d6438b87460e9425c869285f7104417d42c5883a12e47d641c7882202c20b6c4111f5102c632e8355038e0b140e3816d0cba00341de83550ba20e8c1d2835d0d8e0bec2bc927d0ff226244c687130f1a1ad40584389897606cc80642fb87460e9488284b92219071e0b6865d06aa174417d83890d96071a1c4c3a3074a0e242d384b922090e261d183a5097243f20e3c3a32206169c886416d8cba00341de83550ba2009400b83a3074a05b417d838924fa1f74a4e86c7131a1ad405d81c6871305b417d8163108619741de83550ba20d74363838b0d6a071c01280170712100c05d4389874a16042d381b32905071e1c485a7082e071a1c5c9f907e2276a17dc1630cba0d5429c855d1db105b632e835502da0b1629c838f0842064a0b6c65d001a05b428582c482db1974006816d058b0e9c3ae416d8cba05b41d389ae82db16240b182fb295a07741d0930f0cba00341de83550ba200942e68017074a1e342ce887106ba1b1c2bc91990a121b443b78301118e05b405d838b131a261c15589370d6a220c162908687171744013837d1d1905b60b684b90713105c7de435d8caa058a17dc95b07e225820b1c16312c9071e1d286168327071c2ad8193121907be8598f8a82db0e8c1d29105082e3eda0b1d44b02c60e943688355074205b48cc4163877a1e2c32e800d07460e940f7944b075611b417d854f0b3a142c93e8c5d110a21d443988fb02c6228c390835d12fe4c9c46c435d801a0ef43c586fd0c221d7217dc00d28960bec0f786b3077a1e2c0f7944b001a0eac236865d071e167443a88a312aa0b8c176838910e2161c39983a3074a0e2c37c86fb0c1e19ec303839711060d7486d90cf0a2a1a5431c88cb0e390d761aa85d107460e942bd8da506ba434486e8cd70a2a25121c5c1ef2896255417182ed06aa0eb42bd838b06b90eb635681ef28960d541d083a50eb21d9c8cc43ab92aa0bb4476438f8a9e150c4f9438b99ae24ca1aec00d11b10bee1bf895083df512c0b6c95505c60bb43ee865d06aa17441d183a511d2233c98788e307e2115c24190fd0d9612e4881400d801a19720b2d2db23a64882058c737116e21e41c7400d801a07bc1de895506ba258a006c3bd016205940f78959001a23dca4e816d05f625520b6c55b0d6a1e1438b86d70db21bd40b6838a85f7156c35a8785253e22d44519303067e25dc27e842f12e90036006895902ca0beca4e842685f70e841d2830106aa1422006c3a1074a0c0418b895903de156c1de86b50f0a1c5c2e8835501621b1c00686d70da6) (ReplayFast.packedGroup 6 0x3524157808d1a6d0306077850e811b080c046946e80170784289886f117a21ac6aa85910b2a3adc15c82bb118e224446e84b109a6131c06088b110621f343e0800b1cd239ec737841701de22d2005c5950b223adc0c58117001603bc74b8417006903066a08d5b1aa2352467991bf0181237645e82bb10d63a3c6aa47738b8a1b2a0f0c2b9043e078446d80130ee6079c3bc870f06a20ce428d939f0625236e38793ec91b32cfc60a82e71489234e12b88d291af21ac6aa8de90b31235613d8dc291a70fa46b388b08183176406048cf89a61b32466cd5b07be3a42465c86b1aaa134c45948c984fa141490b40ed81da22d2463c03d006634aa462c2551bf9230e2fb862c917b205463448bb87b60f7c6a648b7807a045c8df83b08d231a3c34888b71bc122e62c985911c6645d474b48b7a63637221dbc5d9007a0eda45ad16b007a34a2459c709243122be346868f0d2247bc71d489d95461544557488597d2329c1708a9490d721ac2c78885187d225e54d853f152522162c8886b113a221444b853903b2078409181bb06e2163c2ca88af0fa23792457c86b182d22ae5cc853f172122a600c8084912f21ac2c88897113b30f429d8c38912f0cec43581e70b1e07642ca812302c239dc48387d11d06164c2ca8c3b186e0eec614488b8a822c4c29f8b0a8a8315042ac8cfe910f210c622488590d6163c2c88aaa90d73afc20a886a9107014c02a805c90d739dc20d8e948dbb1b7c36e872090cf1484a4d48658ec6188c390485f86ea374242ec555104d216617082e71665214606680d10239212607784bb092d211e2f0803f097248ca422d18524f9210e8b08c3f0a92316a31cc8490c711f5e0ef81d7145101b603687d6907f05fc397931709560daa412c75f0371208e0fd91ff036d205e06880288a3315b428c4815850246a22ebc5df04ce175c91f821480030004004811486c30d841c248139776305460c8bf519e23072405c7770ed21c42404c383037d20162fb827d0c5912362fc93b086b712341ad400d801a2f5a3fcc00d22551f7600692ca8fb3003451e47d5801a35823e9c00d27cd1cae006872a8f5b0034a0e417d801a05f23c9c00d28851d8e00694368ec300345d9475f801a39ca3aec00d23c11d6e00693e28e7f00349f4473d801a3f0a39dc00d25251ce600692c08e430034a0445c1801a170238fc00d10111c7600688128e37003468f46fb801a4a9a08ec00d023919be006866e8df3003497946f5801a22f236dc00d2459199600686648db3003465946d5801a348a369c00d11551ace00691b08d6300348d346af801a465a0e0c00d03811a4e006871e8cf700348a24663801a450a330c00d228d00a600680288bab00342ea465f86f2070c955842e895f1a9428f84ae8cbb1dc434545a583be20120b2c78902c907ce0f985a48c73152444b437f86fe4b1230fc41d14f1183e0d888668c0f1e2c9a245fd8bb6217a2f6c03f23a9174606792de8b17174c2c545cd8d4a4302114c2291a59171e068946481e7178407941798b1e511a03fc17900fd16f600682c10046489a2d2c7871865163601b8dee8b171b9c68e458987c616f22b8c47d24dd15ae2e4862c8a8f254c01182e111a514c60ba856d24c514660ba81fb25d5118e01c8e0a88c3140c2c040239262008c28c84610a8e118c29888ee8a33234c4a98023126215ac17687930a32151c298857106e20dd41b98a05121228c49968eab138a196464d94b913e915c6996877725ca25ec6f2833f140213fc4d8937313d915ae49882ed041e082c106932d235a0b443b8935d1315151e28c820b041a46b44eb4023804624c429889fb11d60bb44cd4531841608348d64461804624c428c853108c223aa298c0231262146423c846513a5118623088e08a33034c33a938e8a2f082410585c90c5a14563878286891b216445941978db6065a011c20d041624c4168932d03aa1da48d692a925c2008c2b885ce804724c410592a9041a46b4996876905a2075497080230ace173a011c93104164aa410691ad265a1da416881d5091a4b840118581041208343ab82be891b120c93785ce88631c8c3ac442f8e7e1d6c39e44298cea4e72213c5f704fa47c2210c4e91c41100e01e85dd1b7d0fd638087070f010fc634186890d310fb671083e18bfa448a1e1c66b28a90806100803b1bbd0ef636f8602874b14142bc43a383aa077405c81b887431e6c387868a873b0034394872d25810e6e3348118871b0ddc613435d9f2643540c68ff286af07cc2ab846f01523a6a16fc2df142d0bee29b85310e46160a062cc5706f22b82012ccb1291e29cc512401f95aa2f6ca49401787be0f74799400d92aa003417688d4801b255406282fb0742255c00680170c4e1874012801f0b8e141c1a788fd26390bee4ab8025001a25f447884ff0a0e27bc4fe937306ba24e2062c965001a141c0af8957002e03141d086271a1623f446a82e1126501d67c683dd1f05009e94081dd1175005e03a82fb12aa0e6c46e8017003e021401383bd09010bee17d82e712a9009e062800d0742187438780271e390bee0128917119a247400684ff077a249c495895526e60e6c4904075804a003427f85070a0a01d44968917124e249417d892a8643198c8c542fb82621b6c2c5838d123a03141d183a5119a4dcc0fb82fb1242)) (q (ReplayFast.packedGroup 6 0xaec2df84e0842716442ca8eb71d45079e0468411083a0454005818504b6057c1094115839e00f4046845110d635542c785910436045443785d9078251d41da841124d212c426285791d7a1d447514115843604540e7803d08fe0ec48b584b103ce22cc6f6447f88fe002a10dc493043511fe270828308fd138604684110b22165475b8dd8892702342c7859519a111fe046858f0b2a470a10dc1cf0436124c0f3847e892720ac3d481cf011a21bc03d85d91ab111fe08a88cb1bd9086e0e7847f03ce086a1fcc60d0015086e23f83f9043620a40e781150f4a023400585910b2a3adc6ec84250866370413e8b8c88ff20ac3d483f9043617740468dd710dd0fe6483800a8437177441587a9022a073c0468dd503ce21bc03d8d5883cf002c1418b7a839f00f4046800b0b2616442ca83db07ca073c736886f11963a44262916b01da20c471887cd22ea1cd47424115811a002c2c9859506661f9c417811507b60f94736886f039e232c8b58e90839f16542c9800b1cda02341ed859108223adc73f41158b2a16444358d551d6e02342da82fd096213142088b171d45023608a808d10de39dc0e7411591ba07646d7886b1aaa079c2638ea501de002c4658eb10d1e13142ee803d0b22165428288a5116a04546ee87c50506215446494030c5e426470084070bc6080c9078e9483cf07646d7800b02be232c75884c50bba00f472a81e70ef248643788d911d4a4c6c71b8335115e206421383191c010236005886b1aaa163c2c9821b1cee14240aa84b109a6131c046421b8016086c0aa83f90916124c25d8e7701190fe6005821b02aa141437885930b220fe4253868d08fe124e73b8dae88ff37fc73b8eb087f321ac6aa858f0b223ae46d985dd190e00f426287330ac6481a10dc00b0e1221bc2ec81550b3239dc47142139ca23af46b841e180c609f493841d982aa002a0c4c5c50c59002e0ec81890016078469382130b6a12c427042138016097c10941e18016084c12f818908fe076400582fd0b6a105c0f093891a9107660c48213067621ac6aa858f0b260764269850923f61c24086805109c2349a0ecc18910d635542c785950436135454f8ea91a8a120445d418984260cec4358d5503ce07640c484d502c106260c4847f0426002c132803106761dac2c785930ef2142437887111d5223342ef82170fca22244088347062e002c2ef8213067647ec4358d550b1e16442bc857b0e66046c35c868d062222ba0c4c47f0426002c132803106661f9c3db818922ee124a0c4c213001609942da85910b1e21ac6aa86350af21ccc28784c506661f9c3db85e1006221ac6aa851322ee21b40c483f91b4d18d6109800b04ca12c42da4563830615f2287c68f108d11fe10d810d10d6355446b87510e12470210dc213067647ea005c2130676079c0ec863508fe1bc40058d2f1b1e22f410d886f1d521c246ea8ded0d2212e41ef921088ff002c4358d550b1e1de423f886f1d52143c6c7818909aa4662287c2130676218223fc2130676079c0ec81610437002c302810d00a2158c6b142138426002c10d8d631a5e143c23f86f10e1e1c2c43780511bda0fa434884c5242111fe90c800b043634bc287847f10de3aa46ea83df02ae363c4358d5509a6131c6f692091bc111fe0ab88e51b1d086e287847f0436055c441821b243212c44b3488390d635542c7859307d20f7c284886f09a6131c75488cd1d0a22946d3421b80621bc4387821a88ff231c1098d2708fe237c44148c78a1e055c6954883932a3afc6a44213801621ac6aa858f0b22084c69785e1007e158c695847f09c2134c2638d5b1aa203bc44187e70fca1f2c44488c7022d220e109800b052e34ba270c86b1aaa158c695847f001634bc2c785910af6060c27087e7052d13863e5800488ff21ac6aa84c50976356c2708d508427084c287800b08fe21bc4418e771bba00fc1f4826922f210022b1c86b0ac63552472c86b1aaa17641f491b51bc2138498d8ded0182372223fc58f0b2a239423f8ddc91cb1c3c0ab8ea910d635542c7859311ca0f7c2848da7098e3a14130811291cb17840ab8e771b5e238e4358d55236a3a94270931b1d62030471b48dd8b1e165423fc68708fd084e75e800b11ba35246ec83e70bc2084c437807b110609a420082fd22f61f8423893948427237475e8d49001637641f38ea91cfe0154073821291bb11443be876b0b1e165446e868b19b1237675484510016104446e8d2f1a8a178401f88bb11c30ecc46fc8310fd20a5a46ec00b01ce1044754859511ba4ddc6ea48dd87ce104413082fc91a71f843d48d38918f36e48e448bd90d635546f081891b1d124e24985e10a25143e0ec81e70a1e18d608681608a1f002c6e68d3d10d635542c785931b3e135428785088a2700c412786348a1f21ac6aa8d9f0312396401886f10a1e1c247548e631c9a1a3c1ef90248a1f00c410dc86f00f609a41f492c6818317749da408d9b5e3ac49098ea480170234005886b1aaa13548fd408d811a002c3be81eb0ef20304634804b25a6087c16b9219075a4fba0f0cd5b09723542060c00b23f5023604688cb10dd0236005860518d247ea005c00b011a0d3c90c408d80160a0443785d904e6086c1248513007a01ec25888d310d635542c98595098e354407780c107ba35141e99307009e) (q (ReplayFast.packedGroup 6 0x91244fc89f150518d62608634926b18d4262920a92671ca42ea4761801e1d821abc84d0dd217520e5c1cb06ad24c660d8c5718a2217461c489d913a14ec29f8aa8925f0fbc26d492d8b862432495c72b267924a62648dc6923f247c493c4bb098a3ee2492c3ef124307b48f2491f9eca12e47b1491d898213148624919897e3fa248bc48d07a9245648a8ee907be400a48ac3e907ba3b82487c6eb0dce1752324c649011924362e586ee921740d41ee902e9213190c2ea474f8b76042a3a3c7470e9e0232483d2d907ce0f6c795490584de2242463c8c71f2d240e27483d092033b341ef8f8291ff42841f38f1a91fb025c06a48fb9a7e0fa473a48f9a4be435c1ee90c6910300cc2ec8880871723e41c58f0e91f30f741ef8f1291ef1cfc38848cb828e054403d4017802e232a47ad1a31f0d23ce63c8f8c91df23bc7c948f1813a3602477c0e501be3cba476c1ad0d5d23ae11081b104260cbc474c5950ba9239e2bf85830e5648d217dc2fb0af51d8600d876091cb13dc71048e383ba07540dd48e189de023246fc76f0eca1c4246ec1ad034601ea10dc21b230e15e208bc009022d1f6e03294050fb5235e03284f907a5233627c8e209197432c1f48f2a919307ec44648bb949a22ea213c42704fa488c31748c787d23b3a460c395059617dc45b48bd8616175245dd0d5082a433245cc04103aa317c2de48b78c5222d639f816691671d241e048618a8e2182457c4f107a522462ec8d7e82b305640a4807a9117176463294749107004c39e487f86964dc2437c0530bd6393a436d3350e3d21ae70180c090c31be41b6485383b2091a392c79b0e4a1cfc04680f90cce1d6a424c15b029601ea423c75f00f5103e395840e90570cfc0d340dd81ba4ca240cc17d0a651fa60ef81d703711f36395852e8f8304cc085478385ba0b9c5dd478194760b6c53b40af806e02ba3bed031049641723bcc25304be408a3b5ca3514da0b6c510473d84260c4239ad12327b617cc317440f8c92103a295c52b0b491bfe2838630873b0e441ce808c82f705ec0bb80288d4319a42f8414f808e05140a783f90d4202ec0cd80608dab105420d84bf220504ee09d810a8da711cc93a46bf83aa4a5a35cc393026e01ea35ac5f51c191ace79a80e121b10aa6154817b25611a862a383f9008e1bec05d442f8d6a157c21746998bc244ca035c06b00ce01ea348c68f109119362fd864d18e118d631a84b3097e406231acc4d2039187e04d807a8c271b4c32b460982fe0db41b580fb259a49f2036cb39034e0cfc59e4001800201b2246c00109190fc600083f087eb00041fa45bb800250022ccc0012535165600094968b270004a58459180021e0a2c7c0011f89158e00092488a1f00048a744e1800235a218ac0010629124e000943888ff000464b447b80024fe2219c0010c111096000935887fb000439e43f980024e321f7c0010d410f060008698876b00049dc43b1800244921d7c00124a10c0e0008b9a85ef0004558421b800233d2109c001259107b6000930083d700046214061800201820f3c00122fd076600091ec839f0004460418580021b520b3c0010d65045600086fe81f300048b440c780024622060c00122ad024e00080f8811b00043c0407b800207b202ec33b0e3101661c181750ade2b9a02bc0010d4236f2028c00100da0f52005d2fd111500060008059001607646c7400b8016000402b860d00a101662ca800b0002015c0288da1011a107401c85e103b2369c1ed88e080af0004005805700b205546af40598002023400585951d7a01646d0805d1b56369c20883db18b20004049405d90d635542c8858f096221fa02cc4b1000221ac6aa858f0b2221fc2cc405780b23af402e81d90002023402b8daa80bb000402e85dd00f6024e15d8d8e80f721ac6aa81b3057621ac6aa8e9f1bd90176000800b0b76023400585951b4201741ed80c080bb16540058da11d7a0104000808d0efa017421381e1062e01ec2708dd51bb2363c45e83af084a20a44018833060647d46e48dc501fa024c3b0407b801607843be81eb055a0b5202ec5950016368403d805d01830aec6ea407b8576370202ecebd07f202342708dd9075e45c421940598002002c6af80591ac618346344059811a16442ca8eb71af6015e208850c8003016400083ef00ae084a000c0570b2a002c0008da1039e023402c8ea31d2210442128cc080b3232c000405780ae17740e7803d098a0ed441887e91052000402e805907f20a5c6e4405d8f4a165400580011b4204540e7808d0b26164417b91751d0a3adc45c84331c0a018c46a8e5904be18346f04059839e030202bc5dd00ad000675f800080af073c8da4001811a114401e886f03ce0f0441887c10436000415d8891011636c2000c00110de045412b8d1b011a114401e886f03ce0f044158853105a222441488330f4a176403d8115039e01740638185084a37b41e28691000e002402c80571bfe1afc1fe88b70c26059c23d4001811a114401e886f03ce0f0441887cd10521e9403d8115039e094402e8185084a00041e2421b811a114401e886f03ce0f0441887c10762086c6ec43b1811a0aec15788910c3e386a10dc86f011a114401e81e7078220ac3d4807b039e16fa0f3c86f0bb201ec0e7803d011a107420881e7076a20ac3d48ebf1af6) (ReplayFast.packedGroup 6 0x1e22535d331186928ee55a837514d505b60b68bdb14752a7622b84711539249e208841d124e3d7a619cc1715be0de462249ab883a26aa609d1bd09192fa63a4874112892f866bc844a97b7107c9144aa383b62a8a5ebc1af034a01ea5e8c6410a21281e0be8536835706ac0d0807a8203040450349358cce180a31ac63512692f2e3a081d90d610bbe40082ee97931dec3b68710972f2cec5cb8b4a9767170422741efa16607bc20a8f8493cb098c2da46a98d520c02295c52b13c9261e9db869f020a04044c3830e973b191420646498f2a1c42322c6450c912e6e28e84a8972b405c5ca4b9796a2276c55d4b8fa206105c7da4b8d971a11c422b8a48971b294c22c8c4a97070f6c8014b818bb635d2598cb3122012dfea31865696e30b0c2d94b658a8e059a41ec449088e4bc40ea81e3107911e66208a4708f230fa5afc557160d114e234845317392d7658e865696af1e5447b4b558f2a1d624a2c39312892d3e86a8fb103164042599ccbf16252cc620b8fb28f571eac9784b2f9eee105c8334b2ba73a51e4046456f8ade06fa076c4c501d914a629484da957b0a8c55e4b1d8b8618b24cdc03913352c6e0b9809a962f019494c4b139af250d49c34b0b89361f3257dc7010e0e2bde2ca865695d7075c0db4ae78b821132571c66f05ad2b5e02d880c95ab427c1ee90a4959b4bb438e4ac9a37a076255ec23d0ba92ac6487873a95532aa420a84171edd2aa67b5841f20851bae37386eb0e412a8e0e981b691170f94445488187ba22021cec79b0739231602988c4805f12f40174a05826e4d7a3fcc5470ff11e4e2a3879287fb07ec1fe49cf8ece273a436c68110d9184e31f86128a83155c2a04403898a100a001c03900051f7699687dc8e37151c38d46d98a8e1b62500ca011409273650089cc8553032c1544a9f807e4c322e8c1350ba101fe393807e83b308840ec422d83f64f12101c20304592a0e0198c6c858b104416247eb8f164c2228bc51720a9097612e87ea94f313249a44a738a8e1c84332860283e731146048c3f03e62b7a4fbc55313ee2c6a51bca37165d22f60bb88bc947328e45398b6c94eb43642628ff294e728941708b3094e33f9426290ba8ed71dac16e82e717a522a600888a894bf44d435c49d58d3e275251acb7116562d7451a8b6a947f050c51f4559995a15645794a4d8a8e1bec95d4a3fa662327251ec97304160cc251dc16d21fe105c7d8416d883605b251ac45324b928ce7908261206125d63cd820f0d0225d24bec6810d0a17dc4be47178b6a40c21cfc717073d1aa6354906b23391cee98c873a88ab2eec6028c1f1842115460c482b97f220ac60b4a31a1560f7c7924a2993ee2c942ad8b1a917b151c45e836c942f26bc03d4a07820a01ea502c1b104aa34ea501cf1b04aa4162500c253036127364e681b09107220c10f49ff8f361c424fecafb06822baa4fdcb4b1bca2cf2376cb570dd927e66108bfd034e366457149f78aba1584688478983e20e7e3c4839e93eb1cac35548bd854e22f41b549f38a4a15fa1c6c38d180924c649880c5818a306a4f7c70f06a127b629c800b28b6154a04dc09b0555154e2cb92fb0aa527ae56e8c1506f230d24f3c14315ed27960f685928aa72c242a885531625278e2aa855715f9168e3c386970b4505b620e816c93c33d1c1f491148db71e5c36d86931099277e1ee90c286af0d5c04649db86ee07ca4ecd06f061903de81490472082409c07b903893af274477782552041275634e810a93a719ac65d49d18496098412f8efc939f082c3b7890f039d27361258dca939726bc424477d813a10223bcc7790ef9272683c90cd20c240e486c81871fe5256e0ba895a938f147c2bc49c586f237924e1c343034d256e0ef85a502e6256a4e0d317095625724dfc221048207660d881d8937b12344a749b996be2d545c18b8106b62dfa4dac8b50c5d267e2aa899e93670db40bb873d06d1089611282228a6b1cbc29a49b18052360403f49af82fa507a4d6c0211b0126ae2088faa93531e1c8f149a7934a2e4c5d1855d159126964d28ac30a9e2b1a4d2c553171d268e1e086c6933f1584564499d883e1074753499b807a3d62374c6e90c0514d629a8537098e47924cad45720a1263664790b7083a3e2a4c5c66b24811bb63768b6893131cfc1ce4987872201ea4c2c4ff2751260e5668abd067e2afa4c0cfa107ce0f94793486f84ba21ba4bfc5c50d8d00be0178d9092fb0e4c2ea890f04264cba190cb4716722c9c5a58321168525ee00c823e915f0004457807a80db01b40d3834328f525e6038875e92ef2b742ab8c2e92eb084c39c4973921e0cd24b8c90f251125be1f38ee492cf05544b3496d8c7e1cc2194c1e306520b5a4b5c041010925a68ff93810e5924be1e0892e92cf055c1434965947e15fa38bcb650e2e2ec24b1c63f0a1d258637c836e8e5b17dc1d847298e521cb43ea493387220234063c0c71265257e394836e92bb1cbc711495b8b2a1cc235bc6b723060f6c81f495987e21b324abc6f7189125561e086c892a745b4710495187de479232ec7650cb9253e00083d6929b0f04365494b80d608fa4a4c1d907612516487808c9287019c122476180321d824a0ced107d22f2249fc5830afe131c93e493d8b8a479249dcb671716528c5c2493996ce37945c2493783b2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xe47b64a018ede1ddc3bd835693a3190421c8a1688f312342ea446d88f211b463148839b0205b23c3c123192508ee11d878690bf329c6468b0c8f0f04dc1fe8c928e4b1bec64946cd8b8617148b2897081c31954070419796762aec1b98b3c81c303840cb828f0d9a19a433589850d061c92366c0e1051e065c3cd85470ca223dc28286cd0f0e0f047768395167e220c5a247878f0e46a46b248239a3e208a392c61d0ed5192e3278724880743ec70740e181c2065c31393db0f361a0431085470e42100c42f933f0c9646b2441c3a7146d217e07081970c4e4f6c3cd86810c42151c39084030ca2141459f89890a0e195442f88908807274450083c10805217e65983a7158e28945d18ba723be2d8a325d15905421afc06786fa880746a4441840281c3065c3cd8547166a0a3c32a86510e7e14142838a7701c2114434184811c824aa43b58a37038a23cc21a90b310be086c3258cf281c329dc0cb8b350a0e26040704a77832e2cd4282828f056a29dc8d686ed8dda28da29bc72b0a6d2cd60cb879b27b6151c31386210d0e1a0428386550ca21cfc4c48b89166a299404684ff0a0a1cac2bc898d14b92e260cb8627056a46b451cc76b146e1414376c3a71471065e0cb828f17121bb40cb828f17f6046c090821f1dda31ec99f4cbda48a069a5fdc5470dda065c14786bf1a3e2fec411853906e2390459e8dd1169645642d389810ed527f608d8121033e16f446546ed8caa1bb24c1c9fd1305325e2889422971332f403648ff957e02a450f46ed832e0a3c65e806d1712065c65e828f11fe39044c088f3038a1bb427e847d0b4e0f4c54893a9001e006c85987dd146d1bb624086ed19c610d442f4b89832e32f41478b89192d32f62a386eb2245325e0cb828f11fe19e47208b7b15822d9c51080a91f1a3b347ba82e119792bbe5118cb308ea2e4a4fec9fd06860cf45774c018aa62ff6a5a8d0491ff065c15a828f057646b447f41978d0e065a5fdc1fb23fe347c0dc482190422fe256cc1a718420cfc5fe4a5b834e306c19f8bfa947704e423d42a783d60a9c6004a03812e232a47fc9d1267d21860ff9380832f34a450186231a5a34aca3f886114b623fc15c81fb27ba1954091854711de0e5c3428651055e1c8464b92d7147613f46628c1b17ea309c60e8c05032e307a51dc6cf0a8e14243d6892b0af206f489a816d182d23fe69482b91a5a2994501947f0caa34a44308a5b024634ac3118547148a23fc3428651055e1c8464b92d7149628ec27e8cc5074e297251dc6cf0a8e142451d87ad125615e444e898d284a431252dca0328fe19546948d2b1a5a188c3028a5b05724f7432a854711de2b641c886f90d0a0abc4d94861940634a46958d2d0c46181443082b9104521868ff865514b60ae49ee865511de2b64157886094b7299466b8a5b057223fa52dca1314b629b46cc8a8880a3000403d8051019a00a2477c8ef01ca039c7674ad9872e0e361c68ad89407280c695806c940734b46948a650caa0ae48d4882319ae280c50c4d2d857634a64e882871a5601b46948a65143134ae2a391230dce17cc3904d29850e274415a91ad267d349e48791229a470e444a8927c90a3214435f4d1f817202dc68ec6631925187e04b861e97ef069c5fb833f182930060f58c009a370f6c1f38ef095373fcc81c811321a52a4e07e843295230f441e985c305fd29a620f94b6865b42ec20e8f8e838b07141964a5d95362a3c5348a5d1522065c5494d15a85e0f5c00c80d128a6455259aca6514022cd45114d119a2212e47a283db1e7134465b08f4a97bf29f464a82e117bd34361ed8ee099ff134c4d1490587d2241250ec43900f51e1e1e086cc8d2f03441eb41c78f0e1a5c0e3464b945a287c1ba8a1c86cb0d943254cf9a86a15e2670c79b0a8e0e74219440384d6100a322c645231d05060a08ce08807094c76d8efb08063c325b0c3db1e7d29de15a91ad0ed528ee51d8a7690bf037c20b8f1e81c33904147865d01c229944c6944d144e14e4320851116c20ae432a82af145a0db450f885f143933d65138a09145a276c50e4b33813e2cca679ca1f1bca289a671ca1f144e52545164ce181a24f0266bd3cf1485246648e89191fd932ce2358467144d2d86776867901c2522ca4485db19ae0852070c679196603845114405880a00a2448cb9317322b0c4ed8b6081c3338444880e1290e3bf2448cecd006622447ba4ce19e4e03847c64cd78fce1f8441787a90c3617ac82e94751ee9334604c807a912317ac4488f8c997b176412e4cb3a32a42e482e94871f0d32c697a8e3924051df68ec8e390ef9326e26a8582992f151c499876f25e9323e05c80b70e75321e1fc80ba8ed71dac6434c8b87de129a566c66b15990a9e15385d4990f52bc5104c7d84be09ac7794c7b8cd61f7263cc9c3167d31de977942e970f28845b382ed170d192e32587308f771eec51549c39386305263ad22f24e131b6295807a93af1134068927093a3275c4e88e2894cb473c5324c6985ee1752632c90f066d312e33a8c4a989b2dec5c2ca2108de2e12625c0d305b1300660085d4989317dca384c43811a123437746c1a65e476a35dd16d227d16de36085b70d7530f685c8f2104d240c2189c101062511b6238846d14a1304e2698582981b30341ba8c6697b7304c1eb478986f2) (ReplayFast.packedGroup 6 0x23aa304c72f0c112ebe2a387d296b32ebc5ac453582fe14d2482c0331209192e1c8864a989f313c6284be78df24bd20c8c6f717cd063e0c68191031e3d6a5a7c75f0379049e093811f00510d761ae8b4e831b3f7c851818d1f0138de07380e51da92f865f08c4a88631e642b3843099a3508466894529c670d2c9c04979a26244dc4bc81bc9c631714373932e9c5319bc16a4be7a09a3ed45f39102830b08840d8818493fb0e544fe4e23a40a529270fcc45182e0dd46044a018ece280270dc1f7148534162da902c994b07dc94a4a599ea23d323c5c0a915a519fe29c816c86871e2c33f434186860d0452c428da6e20a3257ec101061915362a68d0495eb3294579454b8a962bd457e46b383d21dfc8aa44c38d663e6225bd155089219c41eb44b5896e130c25a900e932f265c1c24e0f917e0b5447180ba94c30bb4530438da27e27741c64ddf941a155c5284c99889631c464c4cb986ee17048aa454b8a96158465c4af58a922bd21aecddf06b912f625b910f097a40421adcc05183e2fd41ad8c1c896f405488984b7222d382e164823e9c0b4a0c1c24dcd84661c7244ec89d1b9935fe1c780c886c335fc1a8431d86c20c723d0c5ad0f4131b686483dd21bd2e0e1f28b8289d713b42758c6c95af00dc56b4d9985a60b5c15a81b69ab30ddc2264d43933212e416290d29a270e441864b0f82fa14da553c2a11bad0d861c2839106c129de9b782be94df17e49b0485fa69e08520fec15f03f91fae3a48a768da735f49b842f9a2160f7487341fd8fd61c3c6af87eb0da607f4a248629260a17d42f982f90e8e195a3f5cd5f03fa0acc369861d0f9335f49f7479187ba3c521b0c07b06c20232369c1fd056614ae241921d27dd07f60fe870f0a5637a40fe452b83fa14ac6c986d30e1e364c13d85470c524c142e285f3154e4fba17cc2f907b60f9c6a146d38da64fba17cc2f91a951b4e0fe827b1abe14ac19d870f25520e543e486530c0a18a498285f50be60dfc16982d70b1e4fd448382b5226205b458791e710be1e443f593110da629ba295c1fd1b2607f4387852b03fa5124968452b8912344c9f742cb9ab20f941f38f5683fb4fbc16581fd1abe381430e41fda5ce357c16581fd0a56383c70582b5184a120c9548d991b69383e14f92e69c17050c00b8e0589fa37f69d380cf01a60f4a295c54709064874954867501a60a7c283865306a22fa429541fd859637f40fe83950a8e120c90e92a901a60abc15a82a10466309444d86af1c0304840264dfd9abe0b2c6898dfd090537fe36c92831bad37f690e92a9053e050c00b8d9989fa3882689c3950a8e194c3cc8483255219d406982350e361a4c459875906ae159c44d42cba7de357c2448d13055e190c15a861d0a8e2ddc1ca828b05920b2ca028d9922a937ce80983e91dc537be7a9825520e1344e90e84871a1335f430e4b878b6a2e1a571d00d082e3d92553c799072a2b8c2c781d50b612a7654e8aa708b23422682cd050a96344a4edca5114ae28344ed8a40908b21141874ded84aa092c779483da70e20f26f4d4490cad378606f8f2c9bbf063c0c88f609bbb1d043a484249bb3003c10f49d9a9224e1a167d3a10b760b3c4ec413d8db204f46ebc5bd05a137366e68aa49bab095c1378f0c9b9b2ad42a28aac9b9309bc1318ef49b8f3d8420b90069b8b03ec15f4dc39f62037c7a34dc18b4e18d2295c39503fe140c3cc850709c20d44305832b047a14ac6b84dbf89fa226a6decee501be247a6dccc41148e0bb460b4b87882240da175c1bd23ae026a174cb8705d62a1c1748a6c9b6b48746bc89dc9b6729f466482ed1929115e53f8457150d36c61068235059622d26d7ca6b1b574ffc9004ce393ce23bc6714da798a6517c60d4da59aba29342c14d9f844206c42e2914108f5366611984e102ae01344d74d95816e02e40144d9188aa305a6c7cc07182a0dcc56e487f90fe0a2a4f1d0cf082e3e522acc9e30ab135fe4878d4c9933112422380d124790bae17582e7193135f690e94050db24cec1684c63818a050c63186349af713047fd4d718fa61a4c3554d69a7ee05b20dbc1dd03aa06da6b3d3b30485212e8318f3120f6362c86f40fd85a61b6416887770ee216f407e884a9ac716f416a4d61813236026afca45102f30541768c30871b31c411f8cbb00ce113a0a1c14307190dde066881683e70ddc0f94d5b80ce1132404c1231011356688c83e91e9535562da90489aa311340669452871f1da41c74d4da2c60d426a4c3cb0dd126b625391e5135a45ca6a2c1d90fa528762888a1c858b107420882c49a83055c95d4d3d80fe0c3269dd091082e3dfa4ccc9991f3106a60d4819f00f534e63a286a5294134de2f9858e81ef16d407b4d2fa22212e488c42c5858a3e9a315c2f70c5534b62a386930eb134ae96b913b0cf71a9c97a43398cf60ce2694c30d0b760c3c080843f26692b0e79883e921bd157e561855f0aba2e62561cacf0ab62b0a591cc350abe2b722a1c55b0aba150c5914b078ab615745834d1fa24212e488d4c4f98ae14fc627453b8a7615446304c8d981a3082631ce391be60da41b386a520d52feea348ff697133eec20b910a96c7443c25c91169613210c63349f793ee2c221bbcc4515be0ddc60449bb9be626ec8ce4b359eba105c7f84a778d8a1d0424687d2942f)) (q (ReplayFast.packedGroup 6 0x77c57547438e961d0c1e08c688d8b3b946c6824f1f9d11d6547847519d91a6e1408bf88aeb248461442d985b227722b8c4ef13790f26645874e823f247498584bf1fd903fe93780ff0caa120a07fc11f01fe49bc2d787990aea15c42a38383037e47dc0dd81dd03be0ad457a865301720aec90e875f07921a6c3f586c517651a6e3a0854715f6109434d844f0b8219c434f8a3d275a0b7a34dc06f08760f3463283c118850f266bf8e6884832774625867511c2388208fc0ff24de16bc2ba8641226a0e0c0dd40ff823e49bc32091350b5e15d407f8eab070606f207fc11f24de190489a85af0f3215d407f85c5070606f4696869b26dd03fe937811f086e10d421185470c8244d428185af0f3215d41c181570fa606f42f180a126de025402382bb18ba1c8c21880ff23d625141ab93b7005213740d889cd1a9e013c19987df0f4a45341e4822f1c960c64717411f8f3249bc2ba83830a8e090402380b70caa120c4a6811f09ae049c1bb838f1cd334b41e7844e929b0e0c2a3824102ae253415a865524de120c90e82bb0a0e1e642ba8e7f0eea1d64734828905bd39fe0cd804702360ddc465494d9c9e09061c1857524de16bc0de816f02e244c428381570a8e1954404812102aa1bec241894d1ba2113c4ee838f009209024a6c65524de0e0c24188090aea16bc0de81df0a8e1e644bc83cf087634b4349894c92f3151c4bc4be5806e4dac5f24e7b8bbe4d3c10b4e77a552121a0a2c14507f9348601e85dd1a41268e3a889a29c4f1e5c3a0864f0d0222cc6344ad7808a0a0c94e49b79bda0f9c1ed89b70a99266e01f899a85c742ec853905d20623e1c2ef82e30bde2b5a4b1cc3d12c6195a35ec5df042a1f9444486bd23e61a3c8494d5b8c860acc69686568feb17bc3fa488b8c860acc10686f9111534e62fa946c99e3111c22681e319a133061c2858124fa03ec4ae4bf984ee0a0c0704be5806e085a501c12102360834014875f14052f7e6fe89dc977f4dc46ad824688cb332453e846519812c661ca86ed8dda1daa57fc0130036021257ac65503f9035602f80d494ff2f7c2a58aff17ca0b845454201922a080477b494993ba113c0ee81d503c6513c4a44a6783ba1e0a4bdcdb512f6103252ccd390e55152e2a58af4913f29fc5338a6d1516227c53e485394b20fa468f45418a8209bc12b8efe86570234195885295ff15842a48afe85df35b416182ef0fdd24865fc8c37187633c45df45f98a9232d458c44bd8bf2389a25ac4b5097913b6276892086cb084c1b2808c8f4f01543d347f58586016c3fa42038586016c1014e738bd608ba67cc70926992d763848e68963b02843b9c2bb044515ae3188b1d0ad64a445ae873f0b1d09062a386cf0ee62abc1204381870233e26f6cded268120663b288189cdf12341eb4e69a69a1b2a731c06d1cab3584a264afb8e0e1c042ca86b115f619c43a083f497134eec5c4452d886e14b2728c44f0a5b027429685a491d71d444754e1b98e21872419cfd1097641b21fdc83307f5310e3a08749188537be3a587430b493746105806f005125364a6808c96cb19dc5b2493b92760c42296c52d08192d562a3869316a91aa6354916c89eb280427a4dc59bfa36d2294c28f1c42005a291cd790a4614a26a2c3df1ff9206e019881a9a273884a17828a92774cd439e43139a1624ea16cce2105b2312c9d4430f8b220c3c0dd81df06250c3e0d086b9061d31f6130904486430c8459f492d82e244d44968b9c8f07078c085837685b71e0c16d4c61a30e0c9ca1a4bef9bde09bc12b8f0896631e6c1ec4b2584624aa239ecd130e7911e62ca847887b30f64345495b8e560d5a377c6ef12b52c365869378964338dc52349ab93562cc2586cbef17d52c268de82469087210c5844ab39ca2349a519cc7d1465072e0e58ab2959f2cf40368dd116952ad67a580df1f692abe3a487410ca625c4693869f1a8922f60ec82469117008445e82aa8e6f1e1439b4887a14a42847c090590bd6222a421c887108614f46304aad9c3630824cfc99f1caa2b3a2a0cf3304aa4192005c54100162c34592854916412a568c98dc4862b08840d886890d0638ec18a4897912e2ab455a8a94912f2abc44b4ab58a922ad26f0c4171bc1180e04686030e55396660b8827187d39562ab8bb08f071e0c99f42db9432290c16d8a2e9c6f395460b49f581be3d824b2c57f12ca27d26e1ce371b852abe2aa853d155d39561708bbe98cf319c7984e51841e25c2727c11b0309393631a8164979b2f341708c269c7708e4107422b858608aa633c0df1f2905960b28c519c763144633855b187d38ee71d8c390aa2311271dc54f0aaa315a0b2c16518a123f616488fc9c171cfc4ff4a4f945e293c520925d1491015e1c88e3906ce077402b4d1fa23e347a61ec653116909c661e82711e92099c779427184e209948254ae781322b9a68dcb3b16a20dd459e4c5b8ea22dfa627c811068d2bee57d93388a8b1b143a087491a8914ee627853b18ce151462d48eb8ca61d3447b416598ae302c0b28c1a90af0784475454d9a36215a2a0c5410a9920262bb8808996303ec658477d81f61df26a4c0671c1534e63388d48936b18fc69c47d98a8e1f62484c20d121126c694889b49313174c4d8494d8ece2532460c20b118125a63cd898891d735944b4420f841e) (q (ReplayFast.packedGroup 6 0x40ac12585e10bda34ec20f87e121361ea42d3932b091210d433c8687211e4efc84e40a3814e40ac7bf807d20ae092c05185e10bda06643f390750f7e043c05740a3814e40ac03e90570bda1f9c3df85e10496028c2318be520ea4244087c2b31665028e053902b00fa415c06f8f190bda1f9c3df824b131e12c40c180a302aa3f7426080352136422c3ab88a680fb0ecc087909d04f619f484b807d068a3dfc06f8f19014e40ac0af908900c6133c3f087a905da19e41318489078a109c847860126d20f5c69d84fb05fa1844655442787ba4d8c17486f104622fda1e2c10f213a09ec03e83450cfa425c33c82ed05ca2f8c5ea83dd1a7651dc84743b3821e427413d867d212e01f41a28f7f014e40ac26787df0fe60b9433c907510f64244a3b8483211e48741ee9350868b043c84e827b0cfa425c33c82b50a5509ee03e80a72056043c84e82630bb600fc19987e7105e09ec84b80e507ca3dfc4f283b30836104484d9091281e19049b38fda84f7043c84e80a72056176c13183330fc21ea49df908f0c021f9c417827b02be38848b694770da60ad469d834484f7043c84e80a72056176c13183330fc21ea49df908f00de18043f3882f00fa082c7228f1901be22c420c8f7f096250141eb9477087a424420a909b04f607f457a847d0b0602e405b88ec876f31c41acc2b51af909ee14886ba80fb09ec03e8f19021e4274053902b04c6176c19982fd0fce0f74417908f0c020d160aa83b684f701f478c8063041639141a2909b083e105420d8f7f2122425c0208eab0c8226bc13d4345868a3dfc03e8f1902be422415e8e5b21150d1603e8f191c8a028420e8d3b212e2f44995827b8872212203ec10f213a0fa408780a72056427420087e70f6e098c03e410f821e3dfc13d8f1901be029c81582610bc20ccc3f387b70f7e20bc0578345212e0d24847806f1a710d2602a83df28150d161f39474815f3dfc053902b212234ec057427b8bee109a087c2bd0bee029c815908b06b23f741e286371e32098499487e50fc6204440083df211e01bc1eb810f04f642248b6839726e20d2416086f105e219e4314410f878a18dc78c83df211e01bc05383591fba40ac130908b18e250f42fd810f250202e40cb410f814e40ac13093290fca20443f387cb0076422c93893f3062e0d148448b3d209e19ac566802701d6043c59d4345872e0d121e2c3c51e3218de13e83c780c625aa1e2d08b014e40ac1308b3f04f60f121acce4506b2053c78c43598bee39141ac90970d0e184c1e383df10d6423a1e3c6872116413c1e2d45121110d66053902b04c20ccc3f387b701ce0f9c03e410f86e6043a134c5db04d210041f188d28533176c4698cfc8253176c9e140e38dc61922053c2b9014d036621e8848814f029c15d8f7e814f422c40490891c8602840948f190c1a42743dc9257049209d482b839701ca038c06c85eb212e1ff405380a5055e105c69d841f20ea426c161883111c2423c6fc805b1c0e1fd410187f10fde04b431b88350fee0f1414c8359078d23866be8bd290630f74692908e8ffb1ee40948f192116495c4049089072e09d482b82490c1a427402280a110620f74847806502aa3f740ad87fc9063183484e80390bb20ecca42882905ca45346fc82af211e35f45de47fd8f264f623dcd08b1012396c8444129a116202484482af20ea037c135839701122cf410e82ef20ae09dc84e83e90252015484787b19c4245b43694129811200b4a0587b10f6a1ee43de88310156060c0c58fdd1162468425880eb02510bbe1cb826b00a6346416182ef287e1ff2437c2771bb249c2404c15f1e32238484e826f05763dfc01680df07d21764510827320ae202443748e185763dfc0af8f1901be07f4343909707ce50aa44ac281043d217e1618b2c876f3f741db948d1fb60f749b2908e901319e40fe47db813a21221bccabb06f22cf23a7c3571cdd1d0e6ea8d968c8f01ac9f945f18df22424107836e8adf1c2426987430d8d00f601e80391ec9124e04683f51822070219bcc8f226e0cda1adc79517962d5a171c5f523310a1608d8d3283cf17c432a83830a8e03fc32981e70ea21d243a0848908da2bd41428629260a10942f9849317d216940eb83910362394c0dd92311c6a0c6406142858d861f520f3c2850be2079c10e82cd81723802142c5f103ce087405c80ff0caa0e0c32986050a8e1ccc0218285037e15bc3a587450e9a0bdc21287d3116e1bc434682cc83cf0d6c1c185f10c4a2d542a386530e7e1ccc32a80ff15ea079c37887d50d1a1a4c2c78795243e18143a782cda7de0924244846d10be14e433a82bf1d6e191c16682870fb620241cb944d05c6310242fd0d92072177442f4809955a3064611889518411d3e13b82af27de0b4407e81b68d270e549f7435b83ce19542f89305269a18a42f993ef07060e5438d858f2261079e32a82b503ce18a498285f705a64fba0f3c2b50f9e0e0c07f865508da2bd424482bb016e194c2f885470f2a18943ea873f243e1a4c5aa858b231e14e42bb81a3036606b458e93ef1b4e29c41ad8233059e079c01481031ae10d6e4e484ff072e0d6a2f8c6550e9e0ad42f888c305a60b7a3a7c8090e9e19541c188c322922c642b581fb024205544bc44d1984230145568c1f09a230723a7c3830e9606fc32a856a8e97) (ReplayFast.packedGroup 6 0x44bc862442ba25e12e485e44138246050a0a7c381008e053c1478e4f01650ffe14786d3002d0fb61c0814e877f2be45308a1087534de49bf8bea836706cc26a8ea11d910e0605082110576353a108c21106b606c4110839512ce0b7a1b9c5510aaa263a114ceaf097e3a9a0a9c22902a627321adc1b104420554190c15701c10c7e0ab81b104424d6a162c2fd058a16d2185c1a718060cfc61342ad8baa086e11c8d26839b00e421541c99c4e37720e3c79f249505ae0fd854706fa52a490280b90cc504be0978bb10a922e4a097c53d115504b60138b3e825705cc6958366817f05cc1c885470a0e13fc28280bf02ae046c09088cb0b7a0ddc09581b5070232c4255927d0af21e543e7864b1406019c9ed893a8257141c2a380bf023605cc1c888cb02420ddc3e884810b7a055c0a3815509fe07ec1be91d7030a16649ed80e100d204b40958771266a44ec1b5412d8e1a18749a8412b86fa1cf44c982ad227a0a1c19040ef89c20382074cdfd25e102fe28284ff0a0e05cc0fd837d295206ec1c084ab017e32c493e8579056a1f3a05fc54703f60df490294a90172198c2c884ff0a0a05cc0dd8507070212ac0698377061603a405f93ee81d31dc43388445175e354a05fc79b0a0a141c2a386dd043502c60be84ac814b0d6c32b40279682009c5a585030825009e231802716a215dc0954027804e118c5a08a1908d607dc1b9859f10e2218c43a885b0a0a069c27c8b470dae02c45a4856d0255009e23180270a0a069a013cb4106e6118c01380e901de060c25880050f8a21540528491092d02965a08a1906e6118c01380e91222029405f40e98916060c25880050f8a215450c81f71692457c8ae851918ba1a541b892d516a1029609781c9039a1e340778183096200143e2846b03ee167c43b87c310e2218c43a88a307521e8c05283f701d2499c1f48d21264502fe36b878d08c6009c077848b030612c40028705105a1f1c40787c51682286423581f706e6167c43a88a310b621f42c3891109ce0efc0968c5d017e2d22096c18308c612c401380050f8a2154096915f038d04b65a08a1908d607dc1b9859f10ea216c36b84e7077e1e34231802701de060c25880050e0a20b43e3880f0f8a228c43e8587122202fe1d4831f0f461bf405f816b13221eba095c1830962009c00287050fca1f145a0850316960dcc09181fb09f22d1c28281a70dae286423581f70b3e21d4451885b12220ea4199812b025a136a095c78d168e1ab499183ff07ba0cec9458b3927020fb492b903c804f2d0450c846b0a062d2c0fb83730b3e21d4451885b0246141427c8027034e2d1c35684d30f1a4c8c1ff83dd07d20cec800928b1dce0fb459c402782462d0450c846b0a06141427c8b4b034e2d1c3c687fb0dae21d442d88a302560cec0af86070dfa2d34302891507722a84245845b004d04ae5a08a1908d6140c5a58505034e1fec43a885b09f22d1c36b812303f604ac0a58499099e0ee41f6928b1671133e5a08a1908d63b042408b3d05c22c9c1ca80d313ba4874291807a893328640d38b4108d601cc3fd8875107607dc5a381fb0c0a500ca198e3d13e22d0c59e806d05c22c9c0698a5f13b904ae09181fb0f0e4e046b291ff0256139c1dc89150c62191c07041c78306118c25880050f8a03bc5a08a1906e607dc5a881c70d2a4b541b88519169212462489278838f215424c8715038d118e5a08413874e2d121e2c0df14310ece4ee82da825b122c27284e3039a04b409783df28d63ab21b9c5550a7a153c5a88b49168a0e0c28c4027968211ac48989fb05b60dc468d866b004e0aa414f8ce9256a46b490e81e3019e120439288d50d150d1695788ac84f7305c56f8373181109465408cc308de3352127ce2125e22efa126cd151aa23ada116c2b31b31064e342854701f20bdc39f862e816705440a38c86814f09dc46140a384c235da03ec631242e038201dc5df0062099410b4037814e40ac03e90570146425c059909d04a217ac01b8f1900620fac087403781664274051909707ca064c053902b006e3dfc01d8fdd1c8a053a0c9c07d20ae02cc84e85eb014e40ac12880a3212e043e5c085be816701f482b81931e32014c053902b049e02cc05190970bc20f9c08780e71b35064e0aa80b2821f028c84b841b0822107484d9091281e3dfa059c0a3212e01f482b80a720563f74059810f1e3217847ed815f06f64224847824d19fa17bc02d83db148a1f7c17e84591c31043e0598193212201f482b8053014e40ac1278fdd0146425c1f38fdb0982043c84d841d0a3a4dbc7bf419380fa415c02980a72056093c051909707ce1044087c5e1032502ce05980a3212e01f482b80a72056391412585e1131e2314208841d1e3242447bf94331b4200742218095281a151c11640b3814e40ac051909700fa415c847824b07b616d2051c07d20ae028c05982c3056a41d2059c07d20ae02cc78c8053021e1a1c053902b0bda1f7c8a6803f0bc2092c6fc880d211e178c8a485150c5102ce08780a7205601f482b85ed0fbe45343f980a304960ad483a82c31bf221ec84780b32121043e053902b00fa415c2f687df229a028c125909d015e3c640af82b5051241d400e82c31bf2423a057c5eb0bda1f843d487df229a178412583e90826351c07840a381463dfc03e9057014e)))) (q (q (ReplayFast.packedGroup 6 0x1a1c3428547012e084c43240978d0a1a1c2a388650c4e1a04342809f000a135434d86230d0e151c2e58097023a069463b896702ae05544b881af02a21be40f58369033e464414f824682a319540a88143057e067c0358a02835f241c4778a44834b151c3118627013e0014340868507de1b9436d84d51346026c27e84d50afa466409c811b024205440cf8050823b151c34286870d02188c313809f0d36001404b83ef0eae06d426a858124fa0e12076cbed05c232b204bc5cb09aa268c28880ed036a0acc3ab89610709001634d86230d021a1c3428547023a001410383c10426025c076c2bf042a0e8c04dc6e51255025e32a869b01da1a1c3138685023a1a0400282070782084c1f785cb0a8e188c12482bf01360a9c0d282ab0032025c2708849063a03820d2c995052e1f8c400867905820bcc17881a5289a057c9f68329009a042c3ee41a5872e350c54d846b170d026e103809f04921a1c34086230d3603b40028995052e1f8c40085cb0c4e19e40ee809b05824564a2c82f305e24fb4532839711dd026e0ee915503a20afc04d8e23127e182423040058a8e1a1434388650d021a1408e809f0eae1a1c2e583ef042600140ee8511034a45541c2893f0a063302002c09f0eae1a0408e868504260fbc3138cff0566151c34386230d3603b410880051476383408582c5009a01440d785ab11cd0b162a38d8322aa020c3c140058c4631dc2238004849b3b4c20b8f40800b092431185470a6e25841c28183132a00142b982970fce1f2c1268927188e0b12126cb8f2826371a002c9950af21f4425882970fce1f2c0028dc684230acc109875712c208441268385045315a4951421184260f041f786e5109a24ac9019479284e004401080cd1c1a01445eb85ab12c903b6108811d0d361a043428249040e0fbc1e08213123e263c7ac8f6701da3dca108c11d013e1a6c31386810d0e1a141088229057e1d5c67f8a4701be0b1c13e82d316410b1e55a8ef31cfa3b8a114c687013e1a6c08e85390c4e188c340868512120acc1e08213034e30a432a8c450f0a08a461d82c70746111c61b83bb21de40ec73e8ffc87472ccc58980fb0462093a163cc771c422cca114c655188a291c10983c10526151c372892b126635e460482c715be2a8c0db8e3708f645548ee421181ca291a103c6870d0a151c432411d813e1a6c3138687278e0472077c1b107220e5420e8e931bb6352c9c3805301dd04764cd822303620e441ca8249023a10747498dad1bb63abc9c384c51c3a3a2406e411d872a2c82077cb711c39027e08e80210032004418586270c461a0434386850a8e1a6c32a865110ca1c7418e82070fa250440668d5922aa0f5c9ab809f0dca0afc49980ef0726075c3ba8385061a209492186aa81df02743ed80ee840f151c34286810c46189c185811d0032194401080110e3a0c7434388650caa1a6c04382070422259c4978c508423376c20f82110445081e34386550d36189c12482071bb6263c25886cf0451081e34385470d0a1a0431186270616047400c86510042004438e831d10ca1a6c1f783c1040e259c4978c38863b4fb45598246840f12c431a850902ae259c0b28246824f07740ea81b8823b0c2c31186870d0a151c32a865110ca04741038d87081a049c3e880871b0e210a093c6810d0e1a142a392f90d6631dc27483cd0782049c26d42078d0a047434d86870a8e219432886810caa0c2c31386230a121eb449982070b8e1bec18e87d712b6514a18ec54710ca4be4359915509d2084c0ee83a30f05081e2848547040e0f5437d87d71475081e284820702ae259c0b2806f0466367a103c7d708250476328830b0c4e047428481390639047634d86870d0a151c43286510d021954185862304920fdc103800b081a122c0438c770fa2171c08e420789961cac2318533040e0774500844d1c42259a245c6510d0e1a0432a800b081a021c22387d087ef12c4497877b0446081c4ce898f0016378a08ec54702390c7634d86870d0219542a386230baa0c2c31386850a121eb449983f7063a05541c2814311de276a18ec7ad0916075c0f4831c89171754209c3ef078239321fbc0a1250a088c36783ef1c990c2e3438685251d08566bc8a76840f1cac2d2918c82cb45b41078c7e810f059438793ed20d2122c0af8f470d021a1404394ab21d60f7c5108dc3056a420c169885e810f059438793ed20d2122c34086851d4e151c43283c1222e1a6c82485df042a1f9c41787df10aa084c84a83ef221e188c328815f1e8e014c5b18d55010e0f7c3198a0121d6142c68a416582ca3a9c10386850b2a1a042a38ab30a8e17dc69341659d4e081c07c87130d0a165485b86810a8e1954248911702ca01b428287390b360fbc5b141658caa3a9c2a38df50c46219434d93dd061624cc1f79049251e4fec0b2910f114a2b6480881f7082626a2103d0b71d4e1a0434285470e0617cc103928f07ee4f7432a86510e42124434d87ad07de445c8248509221e22948088125024605540598dc287ef151c37542078be61c0c317408790aa00fc75386810d0a151c2ca80f90baa1cac1f7910f16c6081c3198699010e0fdc5ce90fe89231c244aa448b84a6095485b815f1e8d118e2e2918d11e22c2a22dc1e3066a250a198c66109e9081e1039342827f04fc198442b8856) (ReplayFast.packedGroup 6 0x7847758053007a037c2418f65056a48745f1403d806e001c7e481e11dd600fc2f082170fce1edc0298dbb01e201e47e9804f00aa17dc30990052532030201bc0071f920984131803c806710d46c1400780a607f401b8eeb1fda09ac003803303a20ae47fd839716d100ce11480071fda00dc775820900a636ec20b841f201a40746f886410e8a1d340e882f71361001e01b8eeb1fda09ac019901f07d20aec1578f651fb2037c10280891b16028c0038fd3082e107c806901d28ee401402a85890f4e3a2c26e80eb091e12c45cd9018800f0fa42ec80068147014c80a83eb0cfa2a1a003cd9b000e2a0a029c053049207cc775825504de09ac7e9901f1fda17dc6f5405380a63d9415d8fc903e63bac0518333202a1f9c3438211105e106480f422985763d92029c1f31dd619e406f82291fa6014c16380050516407c15785eb04563f62114c229058f07cc1e28eea845307cc77580df000a407c1148fc90bb60fa468b4229800a407c0f98eeb057209cc7fd8fed072e0fa453641f383e60c7c80241f383e608a40519014845308a400e9499006e3f242a38dbb131e12c416386011c42501421086db08fa10f431a8d5d10910b1e0f080371d6908a60f0901f006e098c7e441f3863e07cc802824900ca526494e8229058d07ce0f0901f006e3f242ed8dbb063e4014032949904523d9402081f3203a0ca41f290152656056c0a5843d11ba321a114c54704510ca6a4c80650a8e0ca47b28229883a40543448228865300dc7e4803f03c2407c03285470cf236ec02082190fc21ea430d85e307aa0f5c09c80a3202a056c21e83f90d5e321a18fc0371f92078480f8679063b00fc2ed826304324afc9df42ef8bb209bc3f69151277d09a604a85470082503433188dc845336ec20f8417203a40343208215886a51cc3a74211a03e19e41348401015e40143f3882f0c021a0c80f85471b7622c42589477280a3884806843d08fa1b6c20b84151eca40742c181a31191028e10380a31eca10740728a7c81471944103854705760ad47e485e104223bac07380a2842300fc10381e10082407c131810f05fa178c2f485eb082217548028fd3201a0edc369809504f2162a103c3e707ca00f677581e1203d00de02281e1203e00f401b83231fa60f74802815f00ca3fb40ad82af05720aec32a8fd9235a3fec3c98f6505860e5c66b878b186500de01e81e1203e0f94022803d040e09fc80a821503c2407c19182111fda02047e982091b76052c0ad83dd200a529c21e80c300f60c640bd8afd006d08560f0901f090e13f4736918084234aa424384fd1bfa4602103c03d03c2407c00e918084071d84042403d840e09fc7f6824904ea3f4c15c8ffb072e0abc7ec82c305763d9404481e1203e17ac02288e1007a401410180eb1bae2f4a103c76b008a0c8c57f8c7b05d107861088215202a36ec11481e1083a106c2088f65203a4034320936f0a42064c2b541e1840e08a410a9015003a401497883db03c24c9417e42c780823d92103c215202a368480283db040e40342088c58840f085480a8da1200a0f6c162825f040d0b1617e841d1d563d92114c27d1fa617b43ef914d0fe609242a38dbb000a0b147b282b51fb20b0c6fc887b200a403492d85f50c8208a2162c215202a0a9e072841d148d0a5e22188dd281908a645b8656842b08541418fc904fa3f4c2f687df229a09243438163111e17d48028df905824fba10ac68702c618c2108c60d1f91081e0af8fec815f02bc7e941f38836105480a900d03d710d475541d185760abc13b82b91eca3f647e98ffb035f037c04482ee835b4614422927d1a790696320851d174233ec01085930e9a1a246f840878d0e021a0a8c1510ac21554580415196be336a08eca5906ad027e98286291a6e4eca028c15f000a014432e86550ca2187426a88cd05160aec15c82af1d7646b404f81b725ea15b42b980f70216364464b84e082170dd496140f7979a295a04fcebb028638e4281857e80a31db4028409783ba44d425b4061851207649d640518efe1a2a002c65500a2001404f869b0c4e188c34086870d0a181412485470ca2219415a806103660af434080a104461a1410984c70d0e18142a380970ede243c1b481430a062a6c0f989f908de276a04bc4d303661a0405082230d0a084c2a3850312c9018605082bd0366088c10982b5098e134c25885390492151c0d681a31b0e15cc90280b917ce085404b87c1034e151c6b1802900020184035833119e20a1c19c87d11b220cec4e48575181a0e6471e8a4f05c22f1204bc1a70a8e1b443b7857119e2198c3e88a9b021603dc70f8c8d1ac61154527839727a501460a880050142027c34d81b304460af431386230d02025c0d6811d240a01420a8c0050142027c34d81b304461a0434386850a8e0fbc432411d8a8e1b6c07f850880a3027c00280970d36189c31186810d0e1a142a38865034606b405081b30446268c15e85390a8e084c0f582b50172198c08588dd00a2358c014878308f601841148e33023a241c70f8151149e204c9f28bcd05c2491a0a8c96f188d04766d78c2a812f1a143138681000a028404f869b0366088c4d182bd0c461a1c2a3936d0caa219415a85830b020fbc10984fd12ba050c1eb809719d6241c6d58c2a812f004404a8b0e800b1a6c002831f0d02)) (q (ReplayFast.packedGroup 6 0x45e157828a81df0e5451c4039806a18140d8822107260e5401c80ef022e0a2c51c8350822f057c077c117007200d40d882570c0a088414480db1c2a35bc6e5801d058603ba08bc039006a06c412b860504420e5419d82190512036c00e82df07320f7411293991ba503be2d9805b1c9500e61ca93ef006a00e406d839105721954077814302aa1d2a077c605036207a40eb83931c2e392416180ef1c5a261c73c8bc9272503be0d88393072a148a06dc0350c0a06c41108395051e038416f4039806a0e540af80391a6a030e1f48398807306c41618039057200d42ec8605036207f4762867911f6097469f403986e20e440eb81df072a2bd40a18e1f07320e9c9678bc2806b06c41c88395007200d40a980c301b6361420b8e9d270e0afc71282c301de3b146ab80df145d03be0d882c3072a0e1c72f40db8186054c0d88391072a028474380db1c4a367471f40c381de0a040618035072a045c9f740ef8186079401a803907220e5415f80ef270e045c74c93971d25030e0f2839501b6030c111835b27dd07960a980a107023a1c06d82230502125428e4153807206c41c983951cea054c05083811d0e036c1118e171c5a0a0416185231c91054e01c8e75006a35cc20f841d1ce2399473540358072079428a8e251d0e36141ca8391270e3a7473a80350942054c6f393bd04f62f92250c1e50a2a4f2213dc18304f500d601c81e50a2a0e541c88e25270e3a747438d85011639d40d88db7006a1efc3f385ed055e379a0f2c1e50a6e14ac1c882bb09f5079629b852b007207940eb83951cea0a0425085168a6f14ac14980390446028415f452b872a0d6c1d4452386322eda24ac1b105860e441ca8495177238aa061c2811ad6030c6b7451d8502384c0618e148a2f0b7c14181608a2b0e541d484a1836208840f4800509410a5604080830051045e0d882210efe07a407080050d0e00744548e93089a3602077c41d036208840fe868702be37b407740c383620e4c1ca82530632030c34d811685030a0428a403980720e543498227800a0b6a08bcb2916a60b8450d4039836208841ca80390572055c14482da807306c415c822704420e441ca80391d860b6c144811715ea0e1208bc0a1052a1fa201cc1b10572379c2f687e70f96092c6db8227007208841c88395098a0b6c14482b315ea38941c282c30306045c2d942279b0a0e0415b8222844b19e40d885eb0bb20e4c30c86f100d908660d885eb01b608946a78223007e08641c087df1b1235ac8a68319044d08961128381044514561c989ee85f7169c26982fb0a123884385816301c24d842e28ae889f70dc43a5827a85f7134c2d38d2509d24cac21d84ef09f60bec21e88c90eea1d446a944fb9bde3572273c5f70d81139610586650cd638c44e944e38cca0fd226acff71fea12cc4c7444986ee1122267c1b716ee456416d40ab81be02aa265c0550bde09546b644ad9bca2afa250ca3722b2007a1f5ca2108b22df20e8cdf31e5237cc1f581d0893312641f38d44893334347714497850218ba229c453172908be10382af014e0aec0fe839918960b442418e54844f089c004822e89230c5c62743f783ba0fda247c5d9277d0b6606982d88917082c2a2447b8b8a2c2a04dc5d301350a16099828488e303345ba406780ce23f211fc2450b8a082c714823e83f307e4652446386e2318a22ac20b12f9109e1ca8db088270e444d943f98e4e26221fbc8b922610f661d194aa879b151c5a742cfa7460b3a1e2c5c90d99026e2e2809a877717d463b420d841a2af21dbc47108b2334a1d1c0050d150e665e08a4486d311bc52243398cd21f42198ced704c23dc2194c40d15ce101a18fc4db1c990b1e2778dfc858b13a46fe422b86f22d42114c1ef031a2b7a0c7d12d0baa08e4188418d831e06347c5818b1fd108463218655053e23044ec83950566079c10688b725d20b5c31285f304f607740ea809f24b2014c2368aab21a9081e64a865519920bb453e42058bea00146f541f38c7a19da0f0c1fb104907461f28ee881e30f947fc40af8bc2176482540a393da2ff203cc04105120212029c7990b1e16c201ec44b05b619c48aa80cd03ba111c1e583cf0bea180422585c9007a0f6432a865d0f3e014c144821d055e0ae415d802906da29340a184a1195222ec00590df18520f9486a40538bea0f643cf865d03ba18042e4815f0516087415782b9057600a41b68d41028612846548ebb11de29fc425403d88964fba01bd2a90c024bc2003c053000e3f2401b81fd007a407c03c9015015e0fa41ee8eeb200a0074144842101e2028c4c740f1807a407c05783dd200a01e480a805303fa001c1f48eeb003a0a24a3b900d082a4e5c80e40af80f2405401e901f00a607f47f680071f9200fc2f08037042e1f843d480af200a4d442418427255102be01b80071f920bf403c9015007a407c02981fd01e23bac14880af076e51dc57140f1800e3f2401f85e1006e085c3f3882f153e01e480a803d00a607f400e82890842028e9cb863480f300f480f8053040e19f4618403d80a6001c7e4803f0bc200dc10b87e70f6e36ec0f08eeb007a405410380e705fa03c403c84111fa6015480685470bee40146f88641058a110445b403d83c23bac02981fd000e36ec28b803d07be40148a485f5050e18a47018962807b) (q (ReplayFast.packedGroup 6 0x52c0ad89d117bd084601a8643052607a404180811642151c14f821108a21f444e5844a84230844140833f052f32245798ca70b0a32b2140cc6f15da32042c28c8484232a641088d0284f700d40fd88468263291c0988ce719ee320c665845f1d6504c613d8ca3193e31cc64a86d7026220e213dc1f5104109566dc81e91642095413a82af2359095e283848084ab07a45908db90d360a3c119866b0a8e195410e8219004204cc3928c3303d21a6c590828f04620ae415783ff1851094e0108aa684975014053861c847f1f64558422588ee117454642199b9a1f72108cb111922477c68341e99682291c1738c16839b4a2452d41b1886a2a420c5c18b082e0cc207dc0350416251407d808c831731f47a141598d7208fa086d3a5177503c60d8814281cb00d40ad83ae81b300d40ad814b075e05cc64340c183f61e4a001c0031cba092492b80039c220ae401a8e1101b209b472082570bb203c406080e50142082412491a903fa0abc10f91fd0ca23be4008800301123c140e686890d06105c20f8f0317de50b4a2994790c06251407dc73f06a1036607880e5014238441248f0b04a6390406c91a903fa0abc90691ad1e260b0c2678ad081e309bc12a8e1101ca037c0788fd10142092415c85410316133c50640f1849246a2060c0f104d609bc12a8e410182055c7e840c1821a131441980c10e8503c60788f0b04a639040ab8ee9098a12ec3a180c11e9d03c613682571c8203c40ab8eda81e3131425d874301823c1a072c0e51c2203c412b82bb1d9503c60728e1105763b5a072ce1105763de206cc2b91c21030634e8928815b19a497889d6814732fc1cc401f87be45f2003c0c1003e3fcc07280071ff21a1c402848325520ea2003c03501b2007c7f980e5014614e406085470c0a0f747f785a705f6019458b800709121a2432a86510e9e1c4c0788fdf1c161bdc6818d07015a2a62078c15f01cb3b7c0728ff907d20362072c0350146007c7f9868701b2027c1ef8fef26561c0c386843b0b1e2bda00fc0d901e2007a06cc0c1073236cc33580fa8147036405180e50d061a1c23e8ff901f60fa41ee8edf20be3fba07dc0c114fa0e6464a82e705fa3f0415d82af1eba0b4c06f80fa81cb028c06c80c11fe64ab407881d514fa0e640728a551eb9028e06c80c101463fcc07887d114fa03941cc92e31eb9028e06c86790d0e12047fc842301463fbc1ee82ef063a3b7c7e0839901db0abc19191ac8147036424084230d0e3fe432a86791fee030421a8ff101463b7c1f48419120a331c66688290b7214fc1fd40a3806a0364240843d086a1a1c34486830ca219547fb80c10a8e007403282490e9e03b439583cb0c0205640f484b10966028c4a88ff483d300d40608547131e3f04022817d1091056601a81bf02ea0aec0ac828881db092432a8ff70182002c44b81bf056a0aec9178fc101da0dcc44240f187ce03c41ed8edf000a00747f740fb86463b7a06cc0d91fe6007e0608b0d003e36cc1f380f107b63b7c13e8fef2552368206cc0c101b203ec2448483003e0ea44ee92a9046a518207dcedf0182120c00f83a9243a19d43218db307d23fe410892d081b3030406c8edf090610d47f783df1b6503667fb80c10a8e007c1d4824925d208d413a8fc103d250c426a40c181823b7c10c80d91fee107c20a841b1eba3fc47f9936f281a50ec24440d9806a086406c87330ea21d143a68007044a03ec17b84250ad63f045d786f1049200fc3468e7a844b151c06c8af511d61d447ef800727263fe210cc65501b3030476f80d91fee107c20a841b1eba3fc47f98041056a19040f584a31c1e4b447f78ff9042b0f741cc40d981b23f0415d803501b23f0407d8ff901823b7c2a38f5d166a10743208df11fe619e43418689055e0c8c7eb8fcd04ae0b0c10c8fef00ca085210ccf3d091d03ee01a80c11dbe01142a3828305762b5c2b5929111522bfc59a86871ab2360206cc0d901f63d7459a841d0c824b447f940fb806a030476f8637056a3f347eb824b0bda0b0c3ef87f3229a21ec6fc8ff11fde3aac221826881b33fe406c86790cfa4e5c7f940d99ff20c747f780d91eba2cd420e8d251fe5036601a80c11dbe03ec7fc8263007e03647f980f10822043c7f885e31d56383414b40d9806a169c9958d5d01b103ee7fc84b1098e134c7fa80070d1e175c0af8fde81830304135825504de3f7c7e688db1ff1030610c80fb056a03047f983e708223fc475580c3a43a0e62060c035056a3f5c7e083330fbe45343d280c31fde0f7c02a84cb1f9a08947f88eab2736128c21187ed1ff21a1c30980c0844b1fcc43d822385820e62061c2b51afa07ac7f884151fee4e5c34380c31ff103ee7e083330fce1edc7ae82bf166a037c20e834901f63fcc21a8fee84330abc15d8f5d166a107420f8ff31fee34949958fef243a0f7c1cc41e99f82001c25f898e83cb02040b041df853e37fa0ebc66907764be20d8c29f06ce07741a2417b8102020c0bd41778a8e0a7c154836d057e05dc10e80290466375a0a9c4532355045e30e839881df19ac24240dba38a122201cccb3010d00d601a80a107021dca01ac039055e03bc06d8039006a18140d8822107220e5414482df0ca222a415540ef82be00e401a81b10c0a08841c980ef022e0d42077c039006a06c4302822101de) (ReplayFast.packedGroup 6 0x7ec2d8876518aa01c403d80d3088632dc2538635066205c62818594827f07ec2d8876500e213f428181610d7e47fc09a8e0d1082213c2e185c5096e13b4299918e80e313f4283850301fe07ec2a3814702aa055c09086cf037a067c0cd817302e206740ba875f00e23884070813f0b6210643b394251c3e1cec2618a5c827f38840b980ff0b5a120c21d83cf09aa04fc99b86ee80e3055c0de819d0242151c3af817502e6066c0cf81dd02aa051c283850301fe07ec0388093083216b42cf8ac90751167e0fd8147037a05d429143a98d9e07bc18a888f08064e4c5c441bd8242046c27e81fb0a8e0ffc1bb858903790c5636793ff14d626620dec50702aa06f42d38157023604841ff85a90b7a0e6430e809f074601f20dec1fb062a170c090811b07fe16f42a3837702ae05540a385070b4a120c070806b075206f4447859e8b4b07ec27e83150b8610cc08d812107fe16f4283815518aa512408b44198a4605b218ac503023604841ff85bd062a31541988092862b151c08d812107fe0c542de837702ae05540a381fb0906038403583a9037a167c20c82ad24e1167e0ab815505721c64148812c862b03fc0aa8157023604841ff81fb0b8a167c2a385bd06ee051c2d2848301c20db451e83070629169607f8c550cad167e2e286f501c2195a094cf5520a604a487c459b9786306c1708a4a8b1f151c2de82a10b1d068e02081a306cd16662a38083010209ea2cacca119de0bb454745938a8e10f4032827a8b1f198c03d458980020f4a2c3c0ff0d9d0e8ea3f83a28393151c0e444018b5e114a018c40100624e2a2c2cc19182a308c5fa92a1183915d601e936125f115ce73693610b8600f4288844307f500d601a88e889c700d427141a5806a069208ec035023909a601a826880a700d402941c9806a072204fc035013d02ce01a80b28ae300d43ed456f806a187a249c035092515b601a874e8ad700d42b74563806a389a0c9c0350325090601a82408aa300d445b454f806a33c22a4c0351cdd151601a8948865700d419544ed806a13b21b2c03506c9150601a8b648a7f00d457e4479806a11e229ec035125914de01a86028a5700d461e4523806a3342275c03509d5147601a8c868a2f00d43154515806a1faa0d4c0350351143e01a89d089f700d469444e1806a287226fc03519c1135601a8a92899f00d464544cb806a1912259c03511b9128e01a8bda894300d457b4495806a2542247c0351739040601a8100891b00d45eb41ab806a06aa242c035165511fe01a897488c300d43a3445d806a25621abc03506ad116601a89bc88a700d44574433806a253a217c035125d109601a8954883300d439643ff806a232a1fdc03510910fd601a891687e300d449b43ef806a252a1e4c03511650f0601a88b480d700d40354001806a00021ddc03509190ed601a83f0876300d41fa43af806a16ea1d4c0350b310e9601a8594874300d42c74395806a158a1c9c03509c10e4601a847e870f00d42194381806a0fba1b9c03507810dbe01a83b486db00d41d84367806a0eba1adc03509bd0c0e01a8302869300d444642f7806a0bda109c035042507b601a81ec82cf00d40b34115806a045207cc03501f1023601a808c80f700d403d4345806a249219fcccf15021164661433187320e9c17a42ef943e2d9c22f8b6a855700d430f82aa859f519c46f42cd85be0ad42418d0905d10a5e5e38a50850b35d430c42798a0e0e92127c0350a1d031e3b780c684230e8490b40938126305a0f4c01100420862049cdb90caa08440498b21052e36e433581e9235a151c1299159019e1bec11641e9806a2c846dc866b052e07a42a3823504f209cc0fd824f05921c8416783ef050a0b3410c42e781720132127c035164207a41738235067636e433582970f3e30fc6f284510ca21f44069824f089644d446442e783d22c846dc83711c3e4ad416442538022094a14bcdb903870844049829716420a7c0e187650cd64a040ee836f230a48743cb8c330f3e0cec9fb87d124fa002c72c4297812607a40e182e70f2e30cc5908385052e0a4c8d682790d123aec614429783861e5c049838518661e7c19d8c2905de114414b8de5187d0bbe0e1879718660b9c75d815f01250b9e00281e8859319443358547053e4a048d681dd046a175449986a312c1070e0f48b210cd61954164809318660e8c228833b034e305c6228adf138a070c61f881f112610bc2818c38859307a4590834f055300d42a386dd0c4e1e6c335871107821c8411a93df23590956230857e842307a41a58092828b034c38d409383d236e412a80930263001414840939b7219540f4808301022c842a380930ebe051412a8db9000a0a2411a8dfb00e619ac10c86510e420084099868d13aa09ec70580d305924e0c41b83f92506387c61481310422142424084b11a161adc2eb866c842300d4099879f0a060f22049cdb90caa00d4590854703d2024c6dc800503c6020c0ea8c8704aa0a2411a85bd05920842140c5a718d908463908e05057d024e01a81e9164209546dc8005051208d4041866b0a8e08443cf81ff038e086439081ed01260f042818dc1187108466dc8655006a2c842a381e91b7248bc321828101060ad412a80051bf602041088155109205f44d782b30afe08a2140c03501060204a03848109fe))))) (q (q (q (ReplayFast.packedGroup 6 0x33aa02fc05f089d0f56046872b091d0f36228846b08ce0e8c3cf8a50875b0e4c070438f81ce27d21c1c00503731c2428d81b90d910b365308a0a84331adc9ba8ec0839f10ec1e8416f8a8e1992011c2c1004619ba0a7c7410e92158c28b40ffa3f247dc471859880b3151c57a81e701fe179402c82910512018c3af81fb070605bc3a883cd029e06ea07fc05915ea079c1c1816f0a8e03fc04987510e921d0432a8653155e0b7c24487ab152a05b415a82cd07ee073c168405983f60e0c0b780ff0ea2195415d84890126016489b841882df19549f781fb07aa2bd41d6838303ce17941c7821902de317a1eac9fd075a2bd40f385e503f61d5c2bb854701fe208c902814b0b32020401480d311d61d143a686530a120d5c41b866e8787048413d43ad8caa2dda1d5c4bf1af50946128847508ce506a1d4c66b1c6232ec07043a58e82138a1c8c4c911a10cde1c8833704ae1e6c2a382bb0e12492c08c87630cce1a7c1d2922327590e96272800301c225ac1cc802726d90e4638582568673135c22e43378d0e1a0c12b83b507621c2c3a082ce84af1e6c2a386550ca21cfc12b8711075a188407c868108fe1ce44b4872b0d4a0cdc070815504f2141c18f433788b62954273425784ae1c3c19b425784ae19443cd85470d0e0ce447b4349a43a0b6a19cc2b5243a0d3c16d43378f3604641cd924b0cce0cdc1cc815f0c3a38341ea938309664db219bc5470f361d8c346839b1d560464333809305761bc433c850706720cdc88b9049222a00fc18e934b21d6240c5b143378daa105488183ab20810cc6002862883931c243148005249d06c603880ba822b023c2a380410cc633ac03885930901024604881150a8e1c7a048c5cf2766024208ac1c90e820452048c71f0c5206c42ea408f811e02441fd430184920f1c00142d9a43a4fda055c02d015506f63a888ce83731c240e441b18c7e04520d5c65703431c0c38683a4823b00140c940d986ae0474290872b0a3e180406c4171890205b20b5c85916e60b745ec4099a85a10d404c809d08021202099c261042d039604c857081b30c042a240978d0e19046f88483091210e421b87990ae21544a29872305ed02561eb8443069101c604a81fb0a0613f42d68133027e01c428380ff012e1b3c6e04097812a140c27e813302d611f404b889b05e9025e07f8071012a07ec28184fd0b5a04cc09f816b08fa05c404b81ab10c202e42d380e512d603640d08063066e48543bb860a8357141c281834b0d9e37040124097812a07ec09985a700e206e4a108071012a07ec2d381b903ba05c409b816b08fa025c4ee844f03fa21842cc945482e302540b5847d03f6140c27e85ad026604fc2d380710a0e03fc0d581b90a7a1b3c6e08a5b02e207f40f741ab812a05ac23e81fb0a0613f42d68133027e169c04b80710a0e151c05c80b70362198c4ee81bd0356238c2cc82de835702e40d581a106fa13ec3c141bd82d602542a380b7017211f403881fd1a3906c68c785c3231e2434265416b812a120c0d8866b02d6169c03882d505660ad40df41b1812a04cc03881fb0a0613f42d6813f0a0e03fc3678dc10b35068e60d8c0b06ea315a0b5c071012a169c0fd81dd0372058615e88e2827f0e44267843f090619ac0b04133812a169c0388132812b01c404a8569026750ec15e92b6812b03fc281850709fa025c099809502be024c5bf93372766129c31481a70b42205c3368d0b08d61bdc6978da6812b04cc2838095289203fc32b4095812e01c427e85070a0603fc2a3813f0ad250ec66292b706e21d9430e8cb7012a02e468e80930676069c61a8c2d114230aa09fc0970c3a141c1cc80971b6a03fc281813305d24ffc03881fb1c662fdc09f809309fa4cdc0fe84a71fce2a7485d413f8a0e140c2c34133812e04cc09f81c7022d058666f91bb095104fe49180710a0e140c07f81fb000a500c28d86ed027e485c15a86d8826701c428381fb026600144918c5501fe068ca01851b027f064ca5487308267057c281814b18aa14e43cf8923012e13f40e3865d0d162f3c09983c3115226fc06a80030b2212344dc8d0b11f2024c1cb8a3482671e7c34581c70a0e012204bc4fd0a0e03fc0fd80970ad2169c2d48133027e10cc33883d903fa13f404b85a702c2078c0388573192505860fd84fd027e025c2d480ff0ad20004251807102d6164209fc0970ad207ec0ed852300e2076c0fd80970b5213f407f856902e6128c03281610b4e04cc0ee942303f904ce2c483d106de05cc8de409789fa07ec04b813303ba10f42c4413389fa025c0d885ad00e2141c28180ff03f604fc03d81b908a610cc0dd813308fa10ec4bf82b1092a18d416c82f4827f025c2d684fd01fe05cc0ba813f07a246f41b7413f80e2076c0fd80970b5a13f407f817302ea128c032816108fa07f204bc1bd09fa07ec09f814b00ca4d8473685c3012e01ec187c443007906f662a807109fa141c28180ff03f605340de81b9256e10640ee839102e21b3c31a41bd83f616c43b48c5509fa388403885070a0603fc0de800100d205d41c8830f22aa2f8489a8bf30c6a0bd2187c503037a01a427e81fb000205d41c8814d0b621d9c71080710a0e03fc1e885c512fe0c3c31a8d4d0e36166a0dec4fd07a60f5c2e180970a0e140c07f84fd07ae25fc2e283d3029a) (ReplayFast.packedGroup 6 0x9da151c2a3084d0ab62fb81a482cf1b8c0b341d7853e0e620cbc6870e06001427f88a90c421e6c2a381d70e0618840cb80f90e56103c13c827782da024a0ebc66907aa075a131c03f142d096e36f8621126902761bb8029013a455201ec0d1088600f41eb409d813a01ea112c465044a339422f8a96849f114423692f90fa108de3358669237508b642e80928013200c8a6831904b60fcc0048e7280bf019402f403187c600c2114c5f5034902461c18090840f134c62d40898e8202220f9c03f0711038e2a68e7b050902d605a821b01c601643ab85470e9a1954103821b034a0a440418289046e37ec2a387770c7a07cc94482ad0612162c1bb83fb011e05f41b182be81c719549e893ee816b1d4405a80e304ee4f6a05ac21b0a8e1d3405a82078ca62aca05ac777016a01220d9c655272e1d5c11482070caa1d143a882e907320164124822d214206cc0bb8d8e836706cc15d8a710e2d08b6236843109fa37141db845684531d343a2822904c608b468587450e9a0eec4c08d830a8e194c9b083570cea4d943a8865509f205547f382f4845b19549cb422984521d1411685a701b6093a116c4ff045a079c161942f26aa110400780190176513404942c3845a1a0428282c30a0e11b2161c7511d0205545388da6845b1d1412742298a8e1d4432483a502c6342c3708980832f1a0421941718ece1dbc3bb92f5070d025e0af82c30fb2094c00e92a9012e080c3b082d30086010414f82b3045a08a4282850702e20ba4012848719b21de40cb88f90e1229d20b8c65527ea024c6d2817084530b4c159822d05ae1f6495485471a4e4fd404982290902398a114c06d0452169c72a4097a52219ac33987d90a8e025c358880a812f19ac174929100061ddc8918659255201cc55b82f3012e2d6c23b82ed0c220d0c5b58899103a21e45b784fd16e607dc23942f38cd60ba4948801d1a1619ac97442c3808a0abc57f8dd6812333e404842a78bee19ac316429b8b860692142c47527c909a6127826385ee0692130ca8915162a1453689e9142508be32e852f0a6607748dc88f082770c9409d412f825e2e441fb8baa84470c3433d8310842b02341af838683d7006c8f241cfa93e2ec42ad8ba2839332cc5c240978f760d0404b41a5866218ba0c9d2f1107904ce0028b9f1716117c516410f9c420a1a076c6a1088d039e43f82908187098c2ed8284814f141427f91e4812f28ac53d833d14c500ce0538fbf0bc2043c7ad80331dba025c7f2809301be123c20b801f1fc602647f040a7812e3f940538687021e3d6c0198edd0126105c7f180e7045e37c2053cfeb01da00cc76e810f1eb6025c7f280a70126037c13784171fc61904a3e81331d1601540614133812e3f9405384b1034a3f9a076c10f1eb600cc76e80971fca029c33c809301be09bc20b888101d9043e01982bb1f7e043c7f581330cf20384148831d056a19347f04133857600cc76e810f1fd60fa414882e8821f025c7f28687014e14e4985848881db3f846928fe281cf029c04b8fe507be030e6928fe0814f029c7ad8fe9083e024a053cfe9012e3f940198edd012610547f181eb1d563f841ef82b50185025e04b80a70cfa3faa053c0331dba0f9c04b867901ce03b415d82af1eb63f5420e829b014e0b0c7e540ed80663b741f380970cf23efc24781cf0b6a1074208841b1eb63f8c7f4864126ce51f47f34097812e3efc01f85e100663b741f380e7091e04cc3f1880104460bca04bc2a705763d6a044c749011900ce019809704924a44076868701123f940498399083a080c0208f5a81db1bfc2514097812e3f94076810f04fa024c20883991fc605161298cbe821f025c7f280ed16f62e140c983ea812f1a1c241880525520e64044c5470112092400280ed1fca024c244930b012e10547f140ed83920f6c208841b083a3f847f18fe91eb617d4a0a8268811300747f083db1fca1a1c318880505be141c73b40339fd600cc7f083dd011200cc7f08feb0cf20c741cc80ed1f7d00ce087854700ca360c9b0801d027213f404180330946526432a83991afa034c94082b304f628fc7ef4033803a020c087936109fa04e46c18feb07ca3f94019859302b6022427c80930a3a07bc32a8582821f3fac0878fe10c02007414482bb055e3d6c6be839907ca3f9404c8093082e3f8a087c5c51fd608547df831d0cf202267f580890b8a178c1308fe1042a3efc13183dd007e043c7f284830732051417442159fd60c8c15786d9042909860448601003a0a24051c2af0f9102260448fe126c213f425140899fd609847df82bb06460abc7ad8fcb00063f5404487f50c763f8c1ee80e5014509862f4854704c60f7401f89e505fa043c7f284a30906169c038930b12320e64583867507921f4a10dc5470b86086a0e4c3e507b63fac7f085f515ae0dec0e48fbf1fce263a0e7c26105fa263c1f383df1fca3f842fa81c90bea12c47f3891909d2169c0e7843e894712242368fe488e711cc8a9449583ba3942247c26104d63efa246c97b071911d61f38b60887f4d5c274801b092a1c34284423998fe08e40b2443ba8464be401e8696874b1d6c32785c5074a2d5a219c75d049d0e8639f83a0880305ac3c08a268517001414541938a0e18c427e81ff255a500c454857528f2064a1fbc55517510f6624088a900e2)) (q (ReplayFast.packedGroup 6 0x19b40a9c6f71355019e04986510caa007492b80d511522bfc16d809725e20f1c4e78a95132a0afc0b6825f00ce0a7c59f802707f606045cb852502f1035692b8aff01aa0ad402083c71bae0b6a06ac15502be00cc454802301262634a269489065a19045d088a5216a10747c4402381aa008c0a985030a0e1b3a0a9c7510e924a3a06ac03502a6025c16f40358caa22a457f815f0a8e0e0c0118153006a141438384ff0442492c1c881cb0aea035473683fb04b635743e6403594f2057c2a383830046054c0e58177054e134c27c847b0a5e15d43b788d714e5008e0a98023037200d4341815f0902017c042c65502d500d60dc83b502a6140c01a93f0804706e401180848373054c2448503006a2dfa042c085008a057c0a981b9000625ac2a38aff02aa0ed432a865127e21b1c69381cb02ee134c27c8535256e0a8c4488b5903dd008e282802308ba058a0d0c3bd09fe0f4a0a9c06302be09140d08b1502a61c041d88089059d091610585c5029e09120a9c1530d9e13e47108a79278e0f1c0a5815b162a0a4c156822f845e506432b429382a61b3c281848901b61a2421241538e82018c3a483f10a8e2bd4557414f8b961a7c4b840358ea2008c02c88a919d6057c3a981550a8e053c557806d0006063455d40238a8e1d0402c87490ea21c2c36187090e020ec492b83a5006a11e42e080232482000c2f186f102a6141c24089a720924454875803f07ba4b1a110c1b916fe057c161822113161944367879b0526183c16742c396fe057c0dc8176855b10640494177800605dc0bf85470caa19440978d27054e134c36483b500da42da153c65514f219440a585470a12007427a417782fe052c0ad85470a0a0e9419b8279054e1ab40bb845d08310a9e2a386511c15072e454865502d636020bfcc4d03922bba0b5c0e10c820a9c206854702d6047434283830d0e05543b7872728f2149c39588670e724a3c171416b8c820a9c20686690a8e349c0aa815b02960ab40e5843508721a2423e853707f6456439f817502fe05aa0e5c2a70c8210342a38d2702aa056c0a582ad0cd219e497b80450082000c0e582b30f560464711822b00da221a0e5c6690232312c33482a70c8210342a38d2702aa056c0a582ad25ee01140018041179e0afc0e5817f29520fec03684430625072e1b8800302aa151c693816b256e14e4567416b800633d40e5816a855b19a42a3867904920a24041808105760ae415780290a1e38e4060835b0232050c221888711f22fda153c0e501c10a8e14481ca8527151c1d88e0a839701cc2cb85471a4e000c0d3889119ea279c3c681cb0392260c256428789e624f4252424786e6505a121c405197108562a185f9163d07c64d783fa80ab015498f41a1804648f20cccc0113ed05de5118b93173204bc5c881f70e2a168a0b3cbbb27ae069a092c6cf13d64ffc4cc404383e207d4506402b9be205b200fc953060900560ab802b003e010c009800f02ee0494070832f002a49c415384df00f90056021812501c2059c01580151c360e6200ac04b02ee010c09280e102ce00ac00f86550e32005411e8721060e0b5c68d8ebb167d05de0158b77003e488c00f916d00860384710804702ce00ac02581770e3218745108c7914c905de021802b00f9059e015801f002a04dc0b39215066a17fc373872116ed059e0158b77003e012c02180470026038419781670d0619543448215230e0d9415f416780860384015801f002a003c1e291650486172c353866b0d122512092c02b16ed038e4ff8655067100ae021804b0522001414385f70c52141c015804b00860a1c14885f7000a0684314402b808e012c00780110026005400f8043050e0a442fb80050c5205dc15f812100561f54346812503324dec14882870bee001431486f1046209241cc83850e66059c3ab809301b605b425e80e28333007c00a8970824b08c400a8013001e063c092895e82ef08c415986431cc21ca40c7836b024b076ca22401f803e141c161804b0086055c14382ad0521007e0ab801e81df343c1768cae803f010c02582c30522007c1568286803f0b0c021804b0522001400782870bee091c0238015003e1ca40bb812501dd007e021804b05860a44002846d0586010c0258291000a048400782870bee091c1608249008e00441518293057e48746be8371090e007c704819901be3e741ef8c5915ba301c61789771b9d066619987df0fe621ec6c08f40803f121c30282f3003e3b4c2c68a5114a628345248ddf1341007e0cc8f9d0bc2007a0ccc5e103310bce2a68a448333066400f84171b02438a151c04300960b0c1488005001e0a1c2fb82470492011c151921d1afa121c8138f7b1e2241f42f080df003d0a8e161804300960a4400782870bee091c151800526410b5e09083848587055c007804316ee038412285c50bfe44fc9f989d30caa0b0c03689ff059e0ec2161c04b00861c640e28b3e81df012c02181fd05660a4485780ef058603243ce804700960afc007804305220a1c2fb8247243a03bc00a801305aa1cf40ee81d512c20e140da92e08587003c021804b05220a1c2fb8247243a011c15f80ef090e03241618d6901250b0e0098df1036a15f427f83850e1a348a077c00f0086012c14882870bee091c023801500220ab415182bf0a561d5c283842901de) (q (ReplayFast.packedGroup 6 0x2852008c093022e18740088323008a008c15781fd0572342c47c83970a8e4fbc52192f1016204f42c241178c3a004419181250de61954539802302aa0abc15c88f9022e47340a18aa3036e166208bc61d00223b1468582b911f20e5c19182af235a008c2a3866d012e0f340d389571775004609285470c3a1adc08b8d0b04be004432e865100460554144899b025e04dc336809701e604ac10b83cd13563ecc3ef8ec128a6107c42a850b222a51045d09110826f187403180230caa04dc53c91c102da08bca2941378cba151c1d884e30552053c9be412f8caa1874072816d135604ac8e084d3099a141c6a9412b9a16151c30e866d012e4e4a008c1171a1604942a3861d00460a24031812b00220084072816d1356052c0ad82070ade19b415f86f70eae069c99b827911be029c503412b8c3a045c011828900c604940aa86b71a16097c2a3812b0cda03cc041802901d604bc97893ee825f342c2a38d81171a05b44d582192726060c283850511d6160a095c61d004604942a3820702da00ac320840b09161d043a480a525e2012424941258c3a04ac15d815f024904ae30e8041011e02ec0c183ed0602151c4b5802900e203ac09782bb025504be2368337079904ae0578218824b187403182890045045e0af861c81f3057c08b40cf861a08dc29f4067819e00141a88327000a03e4011812500ce089a092c65504521a1c18580710a06160439791670a42050c75088ef120e049453e40cf8536151c002868701c60d82065c70f000a019c43788950026146c24b85f306a2281409b829b0a8e1a1c2fa816f0576205432a868502ba31841949239127e0ab2033c6870cd6195419d800501c6019c16992a922b21f4415782b5053e37b467180cf0196077452640b1a4760a8411f407b80f607b4058412393c6024a090ccb50429046e27483d107a617140f540e98be60692071c681042102ae2a98a290331022e0458059015502fe01681fb037502ae04580ab00e2073a055c0ab0aaa2d2c038808a8157022c038808b025e28b45d8846f28ba2ed45d88b79145a151c01685310a320dc41708b370cd6379419d88bf01720ac468e8aff1ac5022e055808b0abe2b1c2b08ba68157022c281899e811702ac0458b73144e19541768bac81572aec2ae86550a0628945b682ed1749022e4d285570b2e28240fb8505034e19545658ac12272196c27c8ac514122b2c24482e501d22ae203bc33b00d700b4411404f9a920e4a016c1fb0242046c016804f02ae02fc05580710116048c328806b01c6163c566866b040605d4a10848d049e1204519812c80d707ec090811b005a01dc027815700d607742de86f5078a0fba091c02d0236048409185bd05bd048e091864300b2195a091c04f00d7393c05582bf005a07ec0ce806b02b1038e15980e2809f00b409081fb025606741b3832103f60484095811b0246013c1ca412b825600b408d812102c6375c16f4163825602ac15f83ed064104ae05f811b024201c40fd812b0b1e0a840cd817518f64aa4204848704ed04ae15980bf03f6038e15a864305d502fe03b811b024207ec0cf80bf0c86163c0a382aa817f048c0da811b1d920afc055c02d235101de0ab80bf02e600b4091812103f6151c02c86cf23520d9c03e8719197a01dc15286fb0002100c0eb407786fa046c15f812b030a05c2016c157015601dc01680ab02aa0a3c045854701c6058c08b40e38dba038c08b4077828e13fc6fe8076815705a40a3807701560e620b8c11b242a05c4891416982aa00b4147808b9c4204e404540ab82aa048c02c86cf005a048403881fb051e051c284808b038a187420180ab07fe0e54354801714b60e5c9fd8c268157046c09080710a8e0ddc240408b823604842a3806f280a0ddc1e140778a8e17441fe402d805a046c0908005009d00b601683fe809f16f49f7402d80b205a4038800503ba076c2cc819b033a048c0ba8183049204840cf85470ebe013c016889d091223ba016cf951e6200b463380770f6a1ef4055808b2842433a0b4c17502e6066c0cf8005024601c45ae8155034611b429d81cb03a6134452184ff27f605a20e9c375181e0bb452041cb94ae31ac1768c2683931bdc82640ad800a02b2063c765018d04d609a81e48373119c1b4410382060a1a012c1e30049065e1a5821a832313048f4418f8b8a25920c0c20b031d05e610585f082ef11548ed411f9cda344a06ac4eb068902ce105823a808f011c059402583a613b2011c54702be008c03380250a0e122404bc65101a9009600e809700ce05540af8023012605dc012811f03de0ecc995411f8ca2195434488a902be360421c816b07f6273c296402588a212242d38503023e009204bc09700d905de1ec82b5078e312c16d409780ce151c0af82db012e08f45bb86890ca21a0c55940d584ae065c705406796ee007492b80d51152056c0aa815f004605e403380930ca2195415982bd02ee097c4ca8d81243a05ac1cc88570d6d05de04981c90a0e4ab40bb92170e6a01b20bbc79f0126492c3798bcf073212140bb4179a4ae03540af802300ce0acc0bc91ad05b505e615e82b30126194400e88a90a8e018c4c5817905b64bc46b0899504be060470589ab02ee06440d34181832e485a0bbc5471c1605da0bcc0930a8e31d416a844d1c160e646c08177834e) (ReplayFast.packedGroup 6 0xa2c1e7821d0485035698b8da901c502ce0fe8027000a501c6fa839b09ee04841cc406b800a27ac1cc81c702a230bc60a81b9104d015e08682e115b5010e0fe86890caa1a0c21280390962151c013800504920d2c02185030902136c217815f09f205748c2872101360e6402b80e71dee24545ee813680af07f434186890caa009c00282af057201ac02b8142813708d49544043804e00e40fe86510caa00140af850309f205340ae932b098e13845ef893f132e0e640a1806a807307f432a8547004e0014059868308ba010c04d802703fa1a0c34480050c6a057c0ae80d5023e034c21e80390731010e013834f03fa02cc34481fd0caa024c013833b034e306c62b8a4b15c21e3c021856101520b8432f9277246e0b2460540b383fa19540138005069e02cc0af80af179e160c06d86350a1213a497880f881b707f432a833b04a224c204dc5a7013503661a580268113070404440cb805a0c6a059caf50d9d00e620184c51229009e0fe8039001a008c013847d023d009e01381fc809f01942a4402782be032c06c802700061a2424080db0166013c07688d8809f194407d876f02ae195419b834d227e0e3424a848d009e11c4a3c92b7230e0e12027c34d066e013c15f40ed819603642408027000602cc04980db0d12194407d876f0a8e0d4416d81a7243a0a8411e8615056a0f540c540b3855e0d22013c0b301b21a242a3865101b60d4401389448167036434480db0a8e194439f808d004f02cc0af802681b30034065c0391b2502ce23680b30073057c01c40b388da1144006409b8d121204453857b0c9e026c06c85088137193c1d0406b8ca219542a38ebb002e024c3448683090210f404d82bb26da15b40598ac3001601ac3958601000502ce2bf80d913e638841d6409b9d76120400b84350126231c20f8ac3127e37844ed406b933e002c14586010e55019e0af80ae801b003403580af073619540338003193202cc978921d1bfa1eac8cf820d09f235e4367809a816731c401a4067801a01ac0578669179e024c0ab86550cba05fc033815d06e2346c11593eb295101ae0af800d804601ac07085470e42180400880cb0d161e7c00686550cf231e4049839925e24fdc3e8944d057605ca035c0cb0d161e7c070800d0ca219542a385c51c8e01ac0088c71227e19340598973060e0acc071c1431d7501ae59f85470e320aec15c806b04c2270c53240cb81c219ac2fd803580220e62006c6f30a8e141c006811913fe1a7c01a83a880cf022c19d806717622dcc513840103ea034c940839e80cf022c19d88271679009e59f80af00721c4c049808b0caa2f3c5a88b3d004e010c5a5837924e500e6057866901261a1c387829b000a04740718685040a03b4954815d0a9e019c1cc8521136e4a3c0458038815f024c0ab833b015e1a1c387829b000a04740718685040a146c389865500ce032c3e88071251e13f428193f10a72173409989b70d8a0cfa099c00502660fac177846b0f122822065c0af000a019c04986550e1e081434380e3053604740748157019637b4045808702d201c427e82550b9a1cbc0b740678e1e0ae4033416f80e2279c1c28a9a82d3271c8cc40cb812602bc002870f0a36081434380e30536047498281570676151c28180cb1bda022c043856b28e6019c6f6809306e20af4159893919e626541268b2f0ffe0a141c780df030e3e92065c2b9019502be08f81690fa2024c0ab867902de0e64335948127ee492c05782bb055e26ac12682d304de09cc59f40af87324fdc16080930f6602bc0ba8995049a345c0b88f6082eb0e641ac817387320af495a8a6b21ae40e418e90c682e302bc4d5899504ba0a6468b8b2f280a3e720b7c171023e05a43e8809300225014548800302de27840b6808b05760a2a0b7c171023e00446fe816f0f3605a4284805105b505c60b78797023e05a43e8865d012613e4008940509d205c46a98d5d1ac20e4a0b8c003029a057432e89e1039e02ac1458869057610620b7c11f0d16492c3338011130a0f441d184f90dd905a63cf81c70d160e6427e8121a752004208fc157090201c427e85030a0e195422e932b09021a0c34480930ca205a415e82b305720e1476380f306a6270420384cf02422e245548dc11b92085c3ef87f313ca05bc65e811f12820be414e838a82df0fa47aa4169a656024c0b7816927fe0e6487093f5082a43420b7c14319ae118c062883f056a133c6de4169a6562b0c00b83d3083e4db4463409583f6112c32091350003000404a416385760ae495d415985160b9c6e8414f83ba4aca09ec14b0add04de09b87911e2d04de1ef83e92119043ea19810e8083010404781b0822f033414a40538046045c13e81ff0a0e0a6c07493050cae014c097d2e927dd045e08b8041004609f409780bb1bee4fba097c02304fa016432b87d927dd045e0978023022e09f42a381372552094c3ec86570faa0164282808301020fe42bd41378a8e008c13e81170c4a04bc09b84890356189414185470eae14ac04184ff057e29bc43684491116064a09bc6411be20514288873f0782150422283fa825f008c244827d012605b40a293ee822f1224236802304fa024c04f802b02da05140f3811701d24c14230815506b9033e06783ae825714e433f80e51105045e08b83be824b2e0c7604117859a)))) (q (q (ReplayFast.packedGroup 6 0x14403382c1046207a49fb823505e20a542818721072e07fc03884fd01d601fc09f8581070a01a2033c1ff00e20e1415f813d1cc1014624086890d06194432a8547059203dc038801f117a059c39782e1183e306431c8ada801b1bc400c86890d0619442a3800d27b9007e00c800d832e2aca005c00100d6004400280228003151c00c86550002501407c80e109e213a46d08065004605549328d830512011415c82bb018213f446b81a102b6160c028848110320ab2000c00d0046002c00283230c02383471080650caa151c00c86510e42000407793e122da0c240c08385022e019a000c00b0c02151c3908651001a008c002801f0cba19a408c8bcf1c42108403281550caa006404693e122da0c240c08111063e13e46ae8d5302b60002046c00b001a008c002801f0cd204645e7842100ca055432a937106b248ac0f488cd0d9e369418f401f8cd20034344804f0016008c0028bcf0c0210840aa86550a8e1c840638373063e0bec21e8689001a002c71084ef004600145e786011c1a019433486550a8e007c1098067031d007e00686690d12013c21e865512da14941fd400b801a008c03286690caa151c00f8689013210f423e8115009e020c0a583fb04f627cc0bd817d00160e140a18122803f003401180050032007c144404f811a13bc027401f8cd200340328547008a056c0a5809d003e4d9418781ec803f007c00680450032151c0aa865514ce05aca11401f801a0114011800500ca052c334854702b6027432e8bcf02aa195408481050202110c8e882bb02c632a4156400d80320034002828f001a007c3008e0d00de001433486550a8e006415c82af0e421b4c91d87b101ba44b434480af028629ac03b8980815f3aec035401f801a0014057400d8cd2003400c868504d208a431f847f003e44fc070400d8032003463880e0801b19a400c8dfd25520f2c89f800d0d12059207dc63514b503e673680e081df006414482b30da503b6002921681cf501414440e5802201ae6af806b11b1038e1b9872080d70e64335800501c62f3c9fb865500320aa49f08bf700d6024c0f480710bca140c1c280bb0629038e1cc80190552001432a93e117ee01ac04980e501c630ba035c09307320b2495a868906fa01aa072ca4508de30ba071cbf714d6038c1168c1481c7379464e40dd8032194451e8e3b18c900e601c828481b70b2c26281d0814f2bfc05340d9803242ba06ad0e9097243ba003c3850286001a05fc36f0b12041c25740319e9643bc82680312231011e01680468173050c0ef93ee80f717242e2810300f502de4c681ef00ea02dc05c8687090610d4480841f146102e605b807514d223ca05bc0b70a8e07bc320898d017212242418657086e10e43cc839905aa051411a82471ab502e603a80b703de263434180bf026102de03a81ef131a02e4174867901c21a0ca3b80b7017f0abc16c839881731a1c174407583de02cc0f7898d086a02e402980bf00ea107c4ef90aa817f26340f78439086e02fc0ca8398817f07bc320898d01ca103405c8489184a05540c68b0314260bb457840b9931a1a1c33c81ef086a02dc1918084816f02dc20f8f691f060c747c640b7a06642ac18e90c2816703946c040af80320a42014c0290ade375a04ac9470eaa035a034c0070322037452d902c80bf2afc16e8a10809b116c16a40438bee00147234039898a126201bc0ef154900d68c88134804f00b4649401b8ee2110417f83f48033010c0fe8027000a006415d82b5243a0e6400d801102be039a00dc019056a487401c802d017207f419b82bd0576009c0028bcf0cd2194402c85470d12006c284815f029a039c500835700d209ec0b488e2803707f400c8039005a02dc15d8651004e00d4068801b226a0e4a00dc0d1003619a402f8159089d00d60fe8019066e19a401c80590d12114415a921d0732024c01680b9057a0aec0138005179e060c2a38d950ebe069c14b80f70aaa4a1c4398893017e03ac00284c702be0a2c195813b0e261b4c1008736803300d400c80270072151c01b821d0ebe350201bc03703fa00d401c8651057e2c6c6a04037803200e42a3802701a60534033403583fa00e432880350d12009c0028bcf0cd200642a382b3057248740168037069e0164284815f14020d5c02680e702d2078201bc15f0566487401c837d057207f401a86890cd2006402c802705160cac1a58531161100d6013834b03fa009c002865d179e006401c802d006e00d49b88095079602bc15c821d018102be145803d0292166201ac03903fa00dc0138005006902560fe85470e4200e4016801900b2009c1eb84f90272019c09394150af2127c6a94067805a09ec2cc821d05cd00de01b809525e1006600c803903fa1944033806983fa009c1a780af28fe03440a7839280cf00e40fe8027003201bc14582af01b2006c15c8223132601a48ac83b90ca20164002833b069e01c40168d41015e024c1cc81bf226a050429c843b08a2019c0d38c8d17e2167407b88750216216c5fa928b1839019e4638de114a237945214019803600642a38295004d014624083a28087019c0fe403982ae009c1a78043007207f432a80270676070c059806b02be0f3401c81fd004e0cec32a81c301660e8c03580510f3e001432e85470022278400580d50936108424e8721015e) (ReplayFast.packedGroup 6 0x2e00580531da5002e0038f6d0bc2098c00e8249000a3ed410b87e511120cec0138f9d0036002c274810e8037001c7b680051f6a009c7ce86f1045100267c380071eda3ecc47a8008800b006c00280071eda007412482fd131e05542588f6109763ebc048801100ca4d94274808302b601ec01e8e6c803b003416f401b8036081c015401b800e3db42f08263000a014c7d980191f0e099c10b87df0f4a151c00687510e921d043298fb102da022c00d8f7703b20294024824680373ecc095842300363e74008805b100d006e00d804e800b0244002400d80320034378801f005e007476980071eda17847c380331f6a00ec3f28889058a002a019cf870de2007476980912336001c7b682650bc2098c28982171eee1f94248913e805f007c00686f1000e3db47ce80e501221c3c7da8f870312009c0f98ed3014e3eba013c3df00a9007e160801f1f3a09240038f6d0bc2098c013401f801a13fc6fe400d8582001c7b685e104c600347ce801f0492009e10b87df229a37e47bb806b1f3a0f7c9528010803f01ac3188010801b003400e806b0c62466a006c0071eda17841318249042e1f7c42a806b058e37f426e84f109d23ebc00c8da3001a466c0aa81131ec100367d78091269a3ed430b869126a63d8489d8f7c800f001c00280071f6601ac008800d04fe09d41f08f771f0e007c9c98fb5034e18440138f7d063200045ff402784121a7c08885150d95007e003806b0022019427f8dfd16624fba006c06b000e466c00880452539001e00c801f064602447da801f000e3d847c38ed3001a3ebc13580271f3a01bc9ab401f803e02447da401f9eee001c7b08f87005e0c5c0198ed3003e3e742fa86b506aa0692019c2830e6900be7bb802f0c1a3b4a017cf87000e3d8472b8f7d001a46147d74027898a17741ef881b01ad00360038f610bba00bc8da86f10019007e12c83df0129001e969815501c20244003400d8452246a004cfb50bba00fc2fe82671a021f7c3f387e50fc23e7441788890f52002c210936509d23ddc2e285e30012337430c8f7d1ec219e425584c522d6131c2db87330055002e7da8faf0c2e1362003c04b055e03f49f74005a33601aa000c00708a200042a380190caa194400580050d021a14048826900461dbc070807d015a05dc2fb833708fe1ce41ce87d10e56116c1c08501245e0acc00680f1034629ac0218c55035225ba006c8ef120e227a005c00708a20032003c655000e01443348001003e113c06881d508fa1a1c2a3801900d6009c01181550106002c0198161104900ce0058183000e19a4000801f089e03342a3801900a21a1c23e806b004e008c14a80eb0492055403980930d1203440f180bd13ba14e402080a1066e0aec03c842501ba03cc9d68061052e17fc2f3816927ba12c401980f51215010600580070cd2000400f844f0a8e0064028868708fa01ac01380230106055434481d503c627740db80dd057252a403080cf136a299a005c0070cd2000400f844f019a151c00c80510d0e11f4035802700460a5404181550d12078c005825525fe299c06e81ac8017001c02886690002007c22780cd0032151c343847d00d6009c675800a804f078c01386bf10a2326c055804c803f010400380510032017402f8131055e48740318547057201dc32082bb0d121a1c3348001003e13e42828bf70a524f7441589410152015a020c06300a2017c2a3801900ba04c415c80770c82001c23e86890d0e19a400088a70156117402688f70081017e00c80510d0e001c2a386410872017c02e4067810607c2031c00700a2017421c86410d0e00042a3801900d6071402fc5e5010207c202ec02300a21a1c00c805d0e3204b400080510d0e01ac00380930032017438c808b009a0714320847d0d1219a42a3857f1826148447b894500d9017600380510d0e000403580930032071423e854705760ae41578941002e01dc90e8401072e156447f804d04d609b464d920d00be2b4a028c0070002006497c800d015a0212006c06b00020042005c0931712002c1ee82f9082e3e7a005cb89083e10541ee8f9a800f01ac0058019000e04c43288001012600343438481038a01742d3808b009b10b41f49390801b006407081310002151c2a6861d14660e9c3408685012209a42fb80ed01160a1437c86f108fe021c4da86bc8017001c328800100320abc070800b00d6003430e80050d021a1413485f702ee31243b7820f0099003615c854700ee00043438017072e4cac15d800112820ae400b82af0caa050c71c854b19ae037c216400b800e000400c800b1d0201aa005c01900021a1c0e2806a800f0064005800d0576001c99580750125001e34186890646018c00c865100a2120432a8067000e0e040aa932b0a0603ea003c6510caa1a1c00c848105720c8c02886830d12018c03882af0002151c3908a730dd21dbc209814302aa4cac2818007135a064452d406786e64fc2031c0010a8e006412d80e3012d01462a38d268083007c5fb400d8126002c00c800d09024cac0208074801b002c34385470cf20064006805102aa4cac4cd80b315522e2406185e30e420ed404b81a680a3002c0208480801b002c24080410016003499580b31551003600586870046092432a86830d12006414486f106661f8c400800d00c612042a3867902aa)) (q (ReplayFast.packedGroup 5 0x1ac0738010800f01ac010800906ba06fc00e8019000e024413882911575001e0038031141a00045728ae1096a26ec5304009800e002434f81bc801300740008019001212c400f85010aca069c04f8eb70065002601080270012013c06d40278002369a010c031004e001a00ec04905720abc15d801d00d6001400680010032024c125841721622cbc12690cd035e420200ec01f0572001c0008df11b021df475b843100424dea003c049000d005e09b838b1a62005a003c01f0a0e00c4003801d012201ac00c800d045203a474081cd005a00e2018c503003d0076003800d00020064035803d049600fa003c01f00320124025805109fa01c40ff8503003a4a3c3cc804d00a600c4736801118562c8c00340318d7e47fc13884530061014e0aa919104e20f4c018c01127fe00c2026c01f00920074947879900a200046f4401d803a007c2d4850303fe13f4024804b0002369c026806a803b007c2d4850300e213f4028804b009205548c883d30002036400c82710062004459f801d27fd0146283801e809f046c01c404d801202fc0088039807600e2025c01f0a0e012400f800100961e649d7404b8002081c94740498002120a022c85302aa3702021c3ab17f50106000850701b100ce019850d171e054ca26401f8002122400f4037803200fc0209370803f01ac049801f005700049f7401f807a007c000802b034a4c1404f85f701360b4c0f482b5110500ae01e8019007e0044a0282331afa034c2258643055e00ac148401f803e00f2016c015005a452c06a83df1a21009e00a80ca803f009c381870d003e00042504027803200fc03580010912024c00888e5074e369a00fc0010032194c01e801f004e00fa00fc001012601ac23683a7007a194c02c86050c4a007c32c85050002314c01b81f92109010600c803f0472388201fc289001a0a3a01ec00116ed00ee00080528067412c0e49030805f11ac2348a528057151c03340298a8e0222013c5470149007e2a385508037151c287400d800200349cb801a803b02d43a281b30a9200445fb401b8002183403580a300210036000814b008a056c19180230a8e02049f780290fb2057c05892a90036055400681e100d6183415782b905a20b4c36c8d7d03ba1da43b889d500221d6447b84870172140c56a82810982296a00dc00100360c8c097401b82aa01ac306800101460492006c08f0046057c0aa8045056e03fc05d400b8002316a004d483097213148074007a092445c7339010800b000400280191f0d001600580071eda1784131801d0492001410b87e10f521f94408833b001a3ecc47a9363068e3e7418b80090519) (q (ReplayFast.packedGroup 4 0x16002928f0f32000a002c005012600bc0354005800a002c2b380028017051c0ff8522800b011c281850702aa01c40498005289a105c0058017220200141268b8f07d21bdc58280a91511001e159921d000d005e000809e8027006405a400f803206ca006d13f0919002600c8c7f22da283c3008e03041d000e00f800f00a2001c000801900421e842d793b3266e06940018013055e003415c8df10cae0324147921d0c7e00dc227800903ba083c0bc801700d5004e028800100424ecc0d29337275e16bc2d3800f0032140c03884fd006a0f5c00e8013003605548f580451a3e4ffc59181288037000400393370b5e169c6e084a7004a006c93083850286010a009c013002a47946e0401d801e001c02880010a06000c52d8b2505e9000e028800100424ecc0d29337275e16bc2d3800f00060064281807109fa007401a80c501260f5c05b82bb057a2b54682402180024fbc00380011be2112a007c001266e4ecc00382db01a61fe2001c051000e000400c8249004618c40018719055e087c90e800f1acd002600380011be24c84120844f03ba0db2003c0070002002200ec91923d610aa004cb8d0449001e00382b300920022003c001000e120c15a800980d6007c00e800127de35f4008803b0081001e0008483000e00ec011801d0032) (ReplayFast.packedGroup 2 0x7c001802b000a140c00080070862194c02486750051001e0008799000e194c024867525523714006837f0011001e0008dbf00910016003802a800300643cc850703fe13f494780010e8a001400b801108b215cc8ff40058006003c0288c7900262fda000c001000a140c24181ff00e2005418180d327dd)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35014 : (runProg 6 (evenMask 217) (s35014,get4 s35014 0) p35014).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H4_R1_H2_R1_H1_R1.H4 := by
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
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
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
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
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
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
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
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
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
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
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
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
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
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
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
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
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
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
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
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
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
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
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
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
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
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
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2470 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2520 := (m.upC 48 0 [52, 16] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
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
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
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
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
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
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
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
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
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
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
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
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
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
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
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
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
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
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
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
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3345 := (m.bitC 2 3 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3918 := (m.poolC true [25] [16, 32] 0 1 (by decide))
  have Z3930 := (m.poolC true [31] [16, 32] 0 1 (by decide))
  have Z3950 := (m.poolC true [42] [16, 32] 0 1 (by decide))
  have Z3954 := (m.poolC true [44] [16, 32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3993 := (m.poolC true [7, 25] [16] 0 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4169 := (m.poolC true [13, 44] [16] 0 0 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4197 := (m.poolC true [19, 25] [16] 0 0 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4225 := (m.poolC true [19, 41] [16] 0 0 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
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
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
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
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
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
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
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
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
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
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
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
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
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
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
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
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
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
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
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
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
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
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [30, 46] 0 1 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5883 := (m.poolC false [9] [30, 46] 1 0 (by decide))
  have Z5886 := (m.poolC false [17] [30, 46] 0 1 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5922 := (m.poolC false [36] [30, 46] 0 1 (by decide))
  have Z5930 := (m.poolC false [40] [30, 46] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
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
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6258 := (m.poolC false [18, 34] [30] 1 0 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6445 := (m.poolC false [24, 57] [30] 0 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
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
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6506 := (m.poolC false [29, 39] [30] 1 0 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 39] [30] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 45] [30] 1 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [39, 45] [30] 1 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6650 := (m.poolC false [39, 57] [30] 1 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [27, 34, 40] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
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
  have Z7769 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 45] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  intro h24 h26 h34 h72 h76 h86 h88 h90 h96 h100 h102 h108 h114 h118
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u34 := posOk (f:=f) (i:=34) ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mpr h34)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u98 := (R u34 Z1712 34)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u54 := (R u118 Z2753 118)
  have u63 := Z3230
  have u127 := Z3231
  have u33 := (R u49 (R u34 (R u1 Z1669 1) 34) 49)
  have good : Claims4 f s35014 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3547,Z7141,(R u1 Z3 1)⟩,⟨(R u49 (R u1 Z821 1) 49),Z4722,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R Z1896 u33 33),(R (R Z5519 u26 26) u90 90),(R Z1896 u33 33),(R Z1896 u33 33)⟩,⟨(R u113 Z2636 113),Z6268,(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨(R u76 Z175 76),Z3767,Z7461,(R u76 Z175 76)⟩,⟨Z1011,(R (R Z4861 u72 72) u100 100),Z1011,Z1011⟩,⟨(R (R (R Z2078 u72 72) u100 100) u102 102),(R Z5621 u102 102),(R (R (R Z2078 u72 72) u100 100) u102 102),(R (R (R Z2078 u72 72) u100 100) u102 102)⟩,⟨(R u118 Z2886 118),Z6574,(R u118 Z2886 118),(R u118 Z2886 118)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4156 u102 102),Z7800,(R u65 Z446 65)⟩,⟨(R Z1257 u26 26),(R Z5153 u100 100),(R Z1257 u26 26),(R Z1257 u26 26)⟩,⟨(R u108 Z2280 108),(R Z5811 u102 102),(R u108 Z2280 108),(R u108 Z2280 108)⟩,⟨(R u108 Z3100 108),Z6770,(R u108 Z3100 108),(R u108 Z3100 108)⟩⟩,⟨⟨Z669,(R Z4472 u96 96),Z669,Z669⟩,⟨Z1536,(R Z5271 u100 100),Z1536,Z1536⟩,⟨(R Z2399 u102 102),Z6086,(R Z2399 u102 102),(R Z2399 u102 102)⟩,⟨(R u127 Z3263 127),Z6971,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3616,Z7176,(R u65 Z28 65)⟩,⟨Z917,(R (R Z4774 u72 72) u100 100),Z917,Z917⟩,⟨(R Z1948 u54 54),(R (R (R Z5538 u26 26) u90 90) u96 96),(R Z1948 u54 54),(R Z1948 u54 54)⟩,⟨Z2678,Z6334,Z2678,Z2678⟩⟩,⟨⟨Z247,Z3859,Z7636,Z247⟩,⟨(R u86 Z1052 86),(R Z4879 u72 72),(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨Z2122,(R (R Z5718 u96 96) u102 102),Z2122,Z2122⟩,⟨(R u113 Z2952 113),Z6626,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u76 Z496 76),Z4224,Z7850,(R u76 Z496 76)⟩,⟨Z1364,Z5183,Z1364,Z1364⟩,⟨Z2329,Z5922,Z2329,Z2329⟩,⟨(R u127 Z3152 127),Z6822,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z705,(R Z4548 u96 96),Z705,Z705⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5292,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R Z2477 u44 44),Z6126,(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨(R Z3316 u96 96),Z7006,(R Z3316 u96 96),(R Z3316 u96 96)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3661,Z7265,(R u65 Z62 65)⟩,⟨Z965,(R (R (R Z4814 u26 26) u72 72) u90 90),Z965,Z965⟩,⟨Z2015,(R (R (R Z5556 u26 26) u90 90) u102 102),Z2015,Z2015⟩,⟨(R u118 (R u113 Z2732 113) 118),Z6440,(R u118 (R u113 Z2732 113) 118),(R u118 (R u113 Z2732 113) 118)⟩⟩,⟨⟨(R u15 Z305 15),Z3883,Z7677,(R u15 Z305 15)⟩,⟨Z1129,(R Z5063 u100 100),Z1129,Z1129⟩,⟨(R u34 Z2154 34),(R (R Z5753 u100 100) u102 102),(R u34 Z2154 34),(R u34 Z2154 34)⟩,⟨(R Z2991 u26 26),Z6700,(R Z2991 u26 26),(R Z2991 u26 26)⟩⟩,⟨⟨(R u79 Z556 79),Z4344,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1403,(R (R (R Z5226 u26 26) u90 90) u102 102),Z1403,Z1403⟩,⟨Z2352,Z5988,Z2352,Z2352⟩,⟨(R u118 Z3208 118),Z6856,(R u118 Z3208 118),(R u118 Z3208 118)⟩⟩,⟨⟨Z723,(R Z4604 u102 102),Z723,Z723⟩,⟨Z1783,(R (R Z5423 u26 26) u90 90),Z1783,Z1783⟩,⟨(R u49 (R Z2524 u33 33) 49),Z6172,(R u49 (R Z2524 u33 33) 49),(R u49 (R Z2524 u33 33) 49)⟩,⟨Z3380,Z7042,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3724,Z7346,(R u65 Z116 65)⟩,⟨(R u24 Z982 24),(R Z4835 u72 72),(R u24 Z982 24),(R u24 Z982 24)⟩,⟨Z2038,(R (R Z5580 u26 26) u90 90),Z2038,Z2038⟩,⟨(R u63 Z2823 63),Z6490,(R u63 Z2823 63),(R u63 Z2823 63)⟩⟩,⟨⟨Z366,(R Z4018 u72 72),Z7729,Z366⟩,⟨(R u24 Z1190 24),(R (R Z5108 u26 26) u90 90),(R u24 Z1190 24),(R u24 Z1190 24)⟩,⟨Z2204,(R Z5791 u102 102),Z2204,Z2204⟩,⟨(R u127 Z3050 127),Z6739,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u76 Z612 76),(R (R Z4404 u26 26) u90 90),(R u76 Z612 76),(R u76 Z612 76)⟩,⟨Z1483,(R Z5249 u102 102),Z1483,Z1483⟩,⟨Z2368,Z6034,Z2368,Z2368⟩,⟨(R u63 Z3241 63),Z6894,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u79 Z750 79),Z4660,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1824,(R Z5469 u100 100),Z1824,Z1824⟩,⟨(R u49 (R u34 Z2551 34) 49),Z6212,(R u49 (R u34 Z2551 34) 49),(R u49 (R u34 Z2551 34) 49)⟩,⟨Z3489,Z7109,Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3560,Z7146,(R u1 Z9 1)⟩,⟨(R u113 (R u65 Z847 65) 113),(R Z4751 u72 72),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨(R Z1919 u102 102),(R (R (R Z5523 u26 26) u90 90) u102 102),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨Z2655,Z6280,Z2655,Z2655⟩⟩,⟨⟨(R u1 Z200 1),Z3774,Z7577,(R u1 Z200 1)⟩,⟨(R Z1018 u88 88),(R (R Z4866 u72 72) u100 100),(R Z1018 u88 88),(R Z1018 u88 88)⟩,⟨(R (R (R Z2082 u72 72) u100 100) u102 102),(R (R Z5654 u96 96) u102 102),(R (R (R Z2082 u72 72) u100 100) u102 102),(R (R (R Z2082 u72 72) u100 100) u102 102)⟩,⟨(R u118 Z2899 118),Z6588,(R u118 Z2899 118),(R u118 Z2899 118)⟩⟩,⟨⟨(R u65 Z452 65),Z4178,Z7807,(R u65 Z452 65)⟩,⟨Z1277,(R Z5158 u102 102),Z1277,Z1277⟩,⟨(R u108 (R Z2289 u100 100) 108),Z5820,(R u108 (R Z2289 u100 100) 108),(R u108 (R Z2289 u100 100) 108)⟩,⟨(R u108 Z3111 108),Z6775,(R u108 Z3111 108),(R u108 Z3111 108)⟩⟩,⟨⟨Z686,Z4500,Z686,Z686⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5275 u100 100),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6098,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 Z3268 63),Z6976,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3632,Z7220,(R u65 Z34 65)⟩,⟨Z938,(R Z4781 u72 72),Z938,Z938⟩,⟨Z1989,(R (R (R (R Z5542 u26 26) u90 90) u100 100) u102 102),Z1989,Z1989⟩,⟨(R (R Z2694 u100 100) u114 114),Z6348,(R (R Z2694 u100 100) u114 114),(R (R Z2694 u100 100) u114 114)⟩⟩,⟨⟨Z262,Z3866,Z7654,Z262⟩,⟨Z1063,(R Z4888 u72 72),Z1063,Z1063⟩,⟨Z2131,(R (R Z5722 u96 96) u102 102),Z2131,Z2131⟩,⟨(R u113 Z2958 113),Z6640,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R Z510 u90 90),Z4236,(R Z510 u90 90),(R Z510 u90 90)⟩,⟨Z1375,Z5209,Z1375,Z1375⟩,⟨Z2339,Z5958,Z2339,Z2339⟩,⟨(R u127 Z3163 127),Z6828,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z710,(R Z4564 u100 100),Z710,Z710⟩,⟨(R u34 Z1725 34),Z5303,(R u34 Z1725 34),(R u34 Z1725 34)⟩,⟨(R u108 Z2492 108),Z6138,(R u108 Z2492 108),(R u108 Z2492 108)⟩,⟨Z3320,Z7012,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3682,Z7274,(R u65 Z67 65)⟩,⟨Z970,(R (R (R Z4818 u26 26) u72 72) u90 90),Z970,Z970⟩,⟨Z2025,(R (R Z5561 u26 26) u90 90),Z2025,Z2025⟩,⟨(R u113 Z2743 113),Z6450,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u15 Z320 15),Z3950,Z7701,(R u15 Z320 15)⟩,⟨Z1167,Z5069,Z1167,Z1167⟩,⟨(R u108 Z2165 108),(R (R Z5758 u100 100) u102 102),(R u108 Z2165 108),(R u108 Z2165 108)⟩,⟨(R (R Z3013 u90 90) u114 114),Z6714,(R (R Z3013 u90 90) u114 114),(R (R Z3013 u90 90) u114 114)⟩⟩,⟨⟨(R u76 Z599 76),Z4356,(R u76 Z599 76),(R u76 Z599 76)⟩,⟨(R (R Z1420 u12 12) u26 26),(R (R Z5230 u26 26) u90 90),(R (R Z1420 u12 12) u26 26),(R (R Z1420 u12 12) u26 26)⟩,⟨Z2356,Z6000,Z2356,Z2356⟩,⟨(R u118 Z3214 118),Z6866,(R u118 Z3214 118),(R u118 Z3214 118)⟩⟩,⟨⟨(R u15 Z731 15),(R Z4616 u102 102),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R Z1791 u33 33),(R (R Z5428 u26 26) u90 90),(R Z1791 u33 33),(R Z1791 u33 33)⟩,⟨(R u113 Z2533 113),Z6184,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3417,Z7052,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3739,Z7379,(R u65 Z127 65)⟩,⟨Z986,(R (R Z4840 u72 72) u102 102),Z986,Z986⟩,⟨Z2042,(R (R Z5584 u26 26) u90 90),Z2042,Z2042⟩,⟨(R u127 Z2840 127),Z6504,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨Z375,(R Z4032 u72 72),Z7776,Z375⟩,⟨(R u24 Z1200 24),(R (R Z5114 u26 26) u90 90),(R u24 Z1200 24),(R u24 Z1200 24)⟩,⟨(R u108 Z2217 108),(R Z5796 u102 102),(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R u127 Z3061 127),Z6745,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u15 Z631 15),(R (R Z4416 u26 26) u90 90),(R u15 Z631 15),(R u15 Z631 15)⟩,⟨Z1495,(R (R Z5259 u96 96) u102 102),Z1495,Z1495⟩,⟨Z2378,Z6042,Z2378,Z2378⟩,⟨(R u127 Z3250 127),Z6905,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u79 Z754 79),Z4676,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u34 Z1834 34),(R Z5477 u102 102),(R u34 Z1834 34),(R u34 Z1834 34)⟩,⟨(R u49 Z2597 49),Z6224,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3496,Z7114,Z3496,Z3496⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3585,Z7154,(R u65 Z20 65)⟩,⟨Z864,(R (R Z4757 u72 72) u96 96),Z864,Z864⟩,⟨(R u34 Z1925 34),(R (R Z5530 u26 26) u90 90),(R u34 Z1925 34),(R u34 Z1925 34)⟩,⟨Z2664,Z6292,Z2664,Z2664⟩⟩,⟨⟨(R u65 Z225 65),Z3800,Z7611,(R u65 Z225 65)⟩,⟨(R Z1022 u88 88),(R (R Z4870 u72 72) u102 102),(R Z1022 u88 88),(R Z1022 u88 88)⟩,⟨Z2095,(R Z5678 u102 102),Z2095,Z2095⟩,⟨(R u49 Z2921 49),Z6600,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R Z481 u12 12),(R (R Z4197 u26 26) u90 90),Z7820,(R Z481 u12 12)⟩,⟨(R Z1285 u90 90),(R Z5163 u102 102),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2302,Z5849,Z2302,Z2302⟩,⟨Z3119,Z6786,Z3119,Z3119⟩⟩,⟨⟨Z691,(R (R Z4520 u96 96) u102 102),Z691,Z691⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5280 u102 102),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6106,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u63 Z3272 63),Z6984,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3641,Z7231,(R u1 Z38 1)⟩,⟨Z948,(R Z4800 u72 72),Z948,Z948⟩,⟨Z2002,(R (R (R Z5548 u26 26) u90 90) u100 100),Z2002,Z2002⟩,⟨(R (R Z2699 u100 100) u114 114),Z6416,(R (R Z2699 u100 100) u114 114),(R (R Z2699 u100 100) u114 114)⟩⟩,⟨⟨(R Z271 u22 22),Z3874,Z7660,(R Z271 u22 22)⟩,⟨(R u86 Z1110 86),(R Z4898 u72 72),(R u86 Z1110 86),(R u86 Z1110 86)⟩,⟨Z2136,(R Z5735 u96 96),Z2136,Z2136⟩,⟨Z2971,Z6652,Z2971,Z2971⟩⟩,⟨⟨(R u15 Z531 15),(R (R Z4314 u26 26) u90 90),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1388,Z5215,Z1388,Z1388⟩,⟨Z2343,Z5966,Z2343,Z2343⟩,⟨Z3175,Z6835,Z3175,Z3175⟩⟩,⟨⟨Z714,(R Z4578 u100 100),Z714,Z714⟩,⟨(R u34 (R Z1734 u33 33) 34),Z5309,(R u34 (R Z1734 u33 33) 34),(R u34 (R Z1734 u33 33) 34)⟩,⟨Z2504,Z6146,Z2504,Z2504⟩,⟨Z3351,Z7018,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3688,Z7282,(R u1 Z90 1)⟩,⟨Z974,(R (R (R Z4822 u26 26) u72 72) u90 90),Z974,Z974⟩,⟨Z2030,(R (R Z5568 u26 26) u90 90),Z2030,Z2030⟩,⟨(R u118 (R u86 Z2783 86) 118),Z6464,(R u118 (R u86 Z2783 86) 118),(R u118 (R u86 Z2783 86) 118)⟩⟩,⟨⟨(R u79 Z344 79),(R (R (R Z3993 u26 26) u72 72) u90 90),Z7711,(R u79 Z344 79)⟩,⟨(R Z1176 u88 88),(R (R Z5088 u26 26) u90 90),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2172,(R Z5764 u100 100),Z2172,Z2172⟩,⟨Z3018,Z6722,Z3018,Z3018⟩⟩,⟨⟨(R u108 (R u76 Z604 76) 108),(R (R Z4376 u26 26) u90 90),(R u108 (R u76 Z604 76) 108),(R u108 (R u76 Z604 76) 108)⟩,⟨(R (R Z1442 u90 90) u96 96),(R (R Z5234 u26 26) u90 90),(R (R Z1442 u90 90) u96 96),(R (R Z1442 u90 90) u96 96)⟩,⟨Z2360,Z6008,Z2360,Z2360⟩,⟨(R u118 Z3220 118),Z6873,(R u118 Z3220 118),(R u118 Z3220 118)⟩⟩,⟨⟨(R u79 Z742 79),Z4632,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R Z1812 u100 100),Z5440,(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u113 Z2537 113),Z6192,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3452,Z7065,Z3452,Z3452⟩⟩⟩,⟨⟨⟨Z139,Z3758,Z7392,Z139⟩,⟨Z990,(R (R Z4851 u72 72) u96 96),Z990,Z990⟩,⟨Z2046,(R (R Z5598 u96 96) u100 100),Z2046,Z2046⟩,⟨(R u127 Z2849 127),Z6518,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u1 Z421 1),(R Z4040 u72 72),Z7783,(R u1 Z421 1)⟩,⟨(R u24 (R Z1204 u22 22) 24),(R (R Z5138 u96 96) u100 100),(R u24 (R Z1204 u22 22) 24),(R u24 (R Z1204 u22 22) 24)⟩,⟨(R u108 Z2224 108),(R Z5801 u102 102),(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨Z3071,Z6755,Z3071,Z3071⟩⟩,⟨⟨(R u79 Z646 79),Z4440,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1500,(R Z5263 u96 96),Z1500,Z1500⟩,⟨Z2386,Z6056,Z2386,Z2386⟩,⟨(R u127 Z3254 127),Z6914,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u15 Z761 15),Z4692,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1873,Z5504,Z1873,Z1873⟩,⟨(R u113 Z2621 113),Z6242,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3505,Z7120,Z3505,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3602,Z7162,(R u65 Z24 65)⟩,⟨(R Z888 u26 26),(R (R (R Z4770 u26 26) u72 72) u90 90),(R Z888 u26 26),(R Z888 u26 26)⟩,⟨Z1933,(R (R (R Z5534 u26 26) u90 90) u96 96),Z1933,Z1933⟩,⟨Z2669,Z6314,Z2669,Z2669⟩⟩,⟨⟨(R u65 Z233 65),Z3831,Z7622,(R u65 Z233 65)⟩,⟨(R Z1044 u22 22),(R (R Z4874 u72 72) u102 102),(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨(R Z2108 u33 33),(R (R Z5714 u96 96) u100 100),(R Z2108 u33 33),(R Z2108 u33 33)⟩,⟨(R u113 Z2940 113),Z6614,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R (R Z485 u12 12) u26 26),Z4208,Z7831,(R (R Z485 u12 12) u26 26)⟩,⟨Z1343,Z5173,Z1343,Z1343⟩,⟨Z2318,Z5883,Z2318,Z2318⟩,⟨(R u63 Z3138 63),Z6817,(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩,⟨⟨Z697,(R Z4536 u96 96),Z697,Z697⟩,⟨(R u24 Z1620 24),(R Z5284 u102 102),(R u24 Z1620 24),(R u24 Z1620 24)⟩,⟨Z2469,Z6118,Z2469,Z2469⟩,⟨(R u127 Z3293 127),Z6991,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z42 1) 34),Z3652,Z7241,(R u34 (R u1 Z42 1) 34)⟩,⟨Z952,(R Z4806 u72 72),Z952,Z952⟩,⟨Z2007,(R (R (R Z5552 u26 26) u90 90) u102 102),Z2007,Z2007⟩,⟨(R u49 Z2717 49),Z6426,(R u49 Z2717 49),(R u49 Z2717 49)⟩⟩,⟨⟨(R u86 Z290 86),Z3879,Z7670,(R u86 Z290 86)⟩,⟨(R u118 (R u86 Z1120 86) 118),Z5058,(R u118 (R u86 Z1120 86) 118),(R u118 (R u86 Z1120 86) 118)⟩,⟨(R u34 Z2144 34),(R Z5746 u96 96),(R u34 Z2144 34),(R u34 Z2144 34)⟩,⟨(R Z2987 u26 26),Z6672,(R Z2987 u26 26),(R Z2987 u26 26)⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),(R Z4328 u96 96),(R u79 (R u76 Z545 76) 79),(R u79 (R u76 Z545 76) 79)⟩,⟨Z1393,(R (R Z5222 u26 26) u90 90),Z1393,Z1393⟩,⟨Z2348,Z5978,Z2348,Z2348⟩,⟨Z3200,Z6850,Z3200,Z3200⟩⟩,⟨⟨Z719,(R Z4592 u102 102),Z719,Z719⟩,⟨Z1765,(R (R Z5419 u26 26) u90 90),Z1765,Z1765⟩,⟨(R u49 Z2514 49),Z6160,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3359,Z7026,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3718,Z7332,(R u1 Z103 1)⟩,⟨Z978,(R (R Z4827 u72 72) u96 96),Z978,Z978⟩,⟨Z2034,(R (R Z5574 u26 26) u90 90),Z2034,Z2034⟩,⟨Z2806,Z6472,Z2806,Z2806⟩⟩,⟨⟨(R u24 Z356 24),(R Z4004 u72 72),Z7717,(R u24 Z356 24)⟩,⟨Z1181,(R (R Z5103 u26 26) u90 90),Z1181,Z1181⟩,⟨Z2181,(R Z5783 u100 100),Z2181,Z2181⟩,⟨(R u63 Z3025 63),Z6731,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u76 Z608 76),(R (R (R Z4388 u26 26) u90 90) u102 102),(R u76 Z608 76),(R u76 Z608 76)⟩,⟨Z1455,Z5243,Z1455,Z1455⟩,⟨Z2364,Z6026,Z2364,Z2364⟩,⟨Z3226,Z6884,Z3226,Z3226⟩⟩,⟨⟨(R u79 Z746 79),Z4640,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1817,(R Z5460 u96 96),Z1817,Z1817⟩,⟨(R u49 (R u34 Z2544 34) 49),Z6204,(R u49 (R u34 Z2544 34) 49),(R u49 (R u34 Z2544 34) 49)⟩,⟨Z3464,Z7081,Z3464,Z3464⟩⟩⟩,⟨⟨⟨Z164,Z3762,Z7437,Z164⟩,⟨Z1004,(R (R Z4856 u72 72) u96 96),Z1004,Z1004⟩,⟨Z2050,(R Z5604 u96 96),Z2050,Z2050⟩,⟨Z2859,Z6530,Z2859,Z2859⟩⟩,⟨⟨(R u65 Z434 65),Z4140,Z7793,(R u65 Z434 65)⟩,⟨Z1247,(R Z5145 u96 96),Z1247,Z1247⟩,⟨(R u108 (R u76 Z2272 76) 108),(R Z5806 u102 102),(R u108 (R u76 Z2272 76) 108),(R u108 (R u76 Z2272 76) 108)⟩,⟨(R Z3092 u44 44),Z6764,(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨(R u79 Z657 79),Z4456,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1516,(R Z5267 u96 96),Z1516,Z1516⟩,⟨(R Z2395 u102 102),Z6070,(R Z2395 u102 102),(R Z2395 u102 102)⟩,⟨(R u127 Z3258 127),Z6929,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u15 Z768 15),Z4708,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z1885,(R (R (R Z5512 u26 26) u90 90) u102 102),Z1885,Z1885⟩,⟨(R u113 Z2632 113),Z6250,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3525,Z7125,Z3525,Z3525⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3553,Z7142,(R u1 Z4 1)⟩,⟨(R u49 (R u1 Z827 1) 49),Z4724,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R Z1897 u33 33),(R (R Z5520 u26 26) u90 90),(R Z1897 u33 33),(R Z1897 u33 33)⟩,⟨Z2645,Z6270,Z2645,Z2645⟩⟩,⟨⟨(R u76 Z181 76),Z3769,Z7470,(R u76 Z181 76)⟩,⟨Z1012,(R (R Z4863 u72 72) u100 100),Z1012,Z1012⟩,⟨(R (R (R Z2079 u72 72) u100 100) u102 102),(R Z5623 u102 102),(R (R (R Z2079 u72 72) u100 100) u102 102),(R (R (R Z2079 u72 72) u100 100) u102 102)⟩,⟨(R u118 Z2888 118),Z6576,(R u118 Z2888 118),(R u118 Z2888 118)⟩⟩,⟨⟨(R u65 Z447 65),Z4160,Z7802,(R u65 Z447 65)⟩,⟨(R Z1259 u26 26),(R Z5154 u100 100),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨(R u108 (R u76 Z2281 76) 108),(R Z5812 u102 102),(R u108 (R u76 Z2281 76) 108),(R u108 (R u76 Z2281 76) 108)⟩,⟨(R u108 Z3105 108),Z6771,(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩,⟨⟨Z671,(R Z4476 u100 100),Z671,Z671⟩,⟨(R u86 Z1546 86),(R Z5272 u100 100),(R u86 Z1546 86),(R u86 Z1546 86)⟩,⟨(R Z2400 u102 102),Z6088,(R Z2400 u102 102),(R Z2400 u102 102)⟩,⟨Z3264,Z6973,Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3618,Z7181,(R u65 Z29 65)⟩,⟨Z922,(R (R Z4775 u72 72) u102 102),Z922,Z922⟩,⟨Z1977,(R (R (R Z5539 u26 26) u90 90) u96 96),Z1977,Z1977⟩,⟨Z2680,Z6336,Z2680,Z2680⟩⟩,⟨⟨Z249,Z3860,Z7639,Z249⟩,⟨(R u86 Z1053 86),(R Z4884 u72 72),(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨Z2125,(R (R Z5719 u96 96) u102 102),Z2125,Z2125⟩,⟨(R u113 Z2953 113),Z6628,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u76 Z498 76),Z4225,(R u76 Z498 76),(R u76 Z498 76)⟩,⟨Z1366,Z5186,Z1366,Z1366⟩,⟨Z2330,Z5930,Z2330,Z2330⟩,⟨(R u127 Z3153 127),Z6823,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z706,(R Z4552 u96 96),Z706,Z706⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5294,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2478,Z6128,Z2478,Z2478⟩,⟨Z3317,Z7008,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3671,Z7268,(R u65 Z63 65)⟩,⟨Z966,(R (R (R (R Z4815 u26 26) u72 72) u90 90) u96 96),Z966,Z966⟩,⟨Z2016,(R (R (R Z5557 u26 26) u90 90) u102 102),Z2016,Z2016⟩,⟨(R u118 (R u113 Z2733 113) 118),Z6445,(R u118 (R u113 Z2733 113) 118),(R u118 (R u113 Z2733 113) 118)⟩⟩,⟨⟨(R u15 Z308 15),Z3885,Z7682,(R u15 Z308 15)⟩,⟨(R u24 Z1130 24),(R Z5064 u102 102),(R u24 Z1130 24),(R u24 Z1130 24)⟩,⟨Z2155,(R (R Z5754 u100 100) u102 102),Z2155,Z2155⟩,⟨Z2992,Z6706,Z2992,Z2992⟩⟩,⟨⟨(R u79 Z557 79),Z4348,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1412,(R (R Z5227 u26 26) u90 90),Z1412,Z1412⟩,⟨Z2353,Z5994,Z2353,Z2353⟩,⟨Z3209,Z6860,Z3209,Z3209⟩⟩,⟨⟨(R u15 Z726 15),(R Z4608 u102 102),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R Z1786 u33 33),(R (R Z5424 u26 26) u90 90),(R Z1786 u33 33),(R Z1786 u33 33)⟩,⟨(R u113 Z2530 113),Z6174,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3395,Z7047,Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3733,Z7349,(R u65 Z117 65)⟩,⟨(R u24 Z983 24),(R Z4836 u72 72),(R u24 Z983 24),(R u24 Z983 24)⟩,⟨Z2039,(R (R Z5581 u26 26) u90 90),Z2039,Z2039⟩,⟨(R u63 Z2826 63),Z6492,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u24 Z367 24),(R Z4020 u72 72),Z7769,(R u24 Z367 24)⟩,⟨(R u24 Z1191 24),(R (R Z5111 u26 26) u90 90),(R u24 Z1191 24),(R u24 Z1191 24)⟩,⟨(R Z2210 u44 44),(R Z5792 u102 102),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R u127 Z3051 127),Z6741,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z618,(R (R Z4408 u26 26) u90 90),Z618,Z618⟩,⟨Z1490,Z5251,Z1490,Z1490⟩,⟨Z2370,Z6036,Z2370,Z2370⟩,⟨(R u63 Z3247 63),Z6895,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u79 Z751 79),Z4664,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1828,(R Z5470 u100 100),Z1828,Z1828⟩,⟨Z2594,Z6218,Z2594,Z2594⟩,⟨Z3491,Z7110,Z3491,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3575,Z7148,(R u1 Z12 1)⟩,⟨(R u113 (R u65 Z853 65) 113),(R Z4753 u72 72),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R Z1920 u102 102),(R (R Z5525 u26 26) u90 90),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨Z2656,Z6282,Z2656,Z2656⟩⟩,⟨⟨(R u1 Z201 1),Z3793,Z7587,(R u1 Z201 1)⟩,⟨(R Z1019 u88 88),(R (R Z4867 u72 72) u100 100),(R Z1019 u88 88),(R Z1019 u88 88)⟩,⟨Z2083,(R Z5659 u96 96),Z2083,Z2083⟩,⟨(R Z2910 u88 88),Z6590,(R Z2910 u88 88),(R Z2910 u88 88)⟩⟩,⟨⟨Z455,Z4180,Z7812,Z455⟩,⟨Z1280,(R Z5160 u102 102),Z1280,Z1280⟩,⟨Z2295,Z5824,Z2295,Z2295⟩,⟨(R u108 Z3113 108),Z6776,(R u108 Z3113 108),(R u108 Z3113 108)⟩⟩,⟨⟨Z688,Z4502,Z688,Z688⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5276 u100 100),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6100,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u63 Z3269 63),Z6978,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨Z35,Z3633,Z7226,Z35⟩,⟨Z939,(R Z4782 u72 72),Z939,Z939⟩,⟨Z1990,(R (R (R Z5544 u26 26) u90 90) u100 100),Z1990,Z1990⟩,⟨(R Z2695 u114 114),Z6402,(R Z2695 u114 114),(R Z2695 u114 114)⟩⟩,⟨⟨(R Z268 u22 22),Z3868,Z7656,(R Z268 u22 22)⟩,⟨Z1075,(R Z4890 u72 72),Z1075,Z1075⟩,⟨Z2133,(R (R Z5723 u96 96) u102 102),Z2133,Z2133⟩,⟨Z2961,Z6642,Z2961,Z2961⟩⟩,⟨⟨Z512,Z4240,Z512,Z512⟩,⟨Z1376,(R Z5211 u96 96),Z1376,Z1376⟩,⟨Z2340,Z5960,Z2340,Z2340⟩,⟨(R u127 Z3164 127),Z6830,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z711,(R Z4568 u100 100),Z711,Z711⟩,⟨(R u34 Z1729 34),Z5306,(R u34 Z1729 34),(R u34 Z1729 34)⟩,⟨(R u108 Z2493 108),Z6140,(R u108 Z2493 108),(R u108 Z2493 108)⟩,⟨Z3324,Z7013,Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3683,Z7275,(R u65 Z69 65)⟩,⟨(R u24 Z971 24),(R (R (R Z4819 u26 26) u72 72) u90 90),(R u24 Z971 24),(R u24 Z971 24)⟩,⟨Z2027,(R (R Z5563 u26 26) u90 90),Z2027,Z2027⟩,⟨(R u113 Z2744 113),Z6458,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u79 Z340 79),Z3954,Z7702,(R u79 Z340 79)⟩,⟨Z1168,Z5070,Z1168,Z1168⟩,⟨(R u108 Z2166 108),(R (R Z5759 u100 100) u102 102),(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨(R (R Z3015 u90 90) u114 114),Z6715,(R (R Z3015 u90 90) u114 114),(R (R Z3015 u90 90) u114 114)⟩⟩,⟨⟨(R u108 (R u76 Z600 76) 108),Z4360,(R u108 (R u76 Z600 76) 108),(R u108 (R u76 Z600 76) 108)⟩,⟨(R u76 Z1428 76),(R (R Z5231 u26 26) u90 90),(R u76 Z1428 76),(R u76 Z1428 76)⟩,⟨Z2357,Z6002,Z2357,Z2357⟩,⟨Z3215,Z6868,Z3215,Z3215⟩⟩,⟨⟨(R u15 Z732 15),(R Z4620 u102 102),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1808,(R (R Z5429 u26 26) u90 90),Z1808,Z1808⟩,⟨(R u113 Z2534 113),Z6186,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3418,Z7056,Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3741,Z7380,(R u65 Z128 65)⟩,⟨(R u24 Z987 24),(R Z4845 u72 72),(R u24 Z987 24),(R u24 Z987 24)⟩,⟨Z2043,(R (R Z5585 u26 26) u90 90),Z2043,Z2043⟩,⟨(R u127 Z2841 127),Z6506,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨Z406,(R Z4034 u72 72),Z7778,Z406⟩,⟨(R u24 Z1201 24),(R Z5116 u96 96),(R u24 Z1201 24),(R u24 Z1201 24)⟩,⟨(R u108 Z2218 108),(R Z5797 u102 102),(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨(R u127 Z3062 127),Z6747,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u15 Z633 15),(R (R Z4420 u26 26) u90 90),(R u15 Z633 15),(R u15 Z633 15)⟩,⟨Z1496,(R Z5260 u96 96),Z1496,Z1496⟩,⟨Z2380,Z6050,Z2380,Z2380⟩,⟨(R u127 Z3251 127),Z6909,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u79 Z755 79),Z4680,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1837,(R Z5478 u102 102),Z1837,Z1837⟩,⟨(R u49 Z2598 49),Z6230,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3498,Z7115,Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3589,Z7155,(R u65 Z21 65)⟩,⟨(R (R Z885 u22 22) u26 26),(R (R Z4758 u72 72) u100 100),(R (R Z885 u22 22) u26 26),(R (R Z885 u22 22) u26 26)⟩,⟨Z1928,(R (R Z5531 u26 26) u90 90),Z1928,Z1928⟩,⟨Z2665,Z6298,Z2665,Z2665⟩⟩,⟨⟨(R u65 Z226 65),Z3823,Z7612,(R u65 Z226 65)⟩,⟨Z1023,(R (R Z4871 u72 72) u102 102),Z1023,Z1023⟩,⟨Z2096,Z5691,Z2096,Z2096⟩,⟨(R u49 Z2926 49),Z6602,(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨(R (R Z482 u12 12) u26 26),(R (R Z4198 u26 26) u90 90),Z7822,(R (R Z482 u12 12) u26 26)⟩,⟨(R Z1286 u90 90),(R Z5164 u102 102),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2303,Z5865,Z2303,Z2303⟩,⟨Z3124,Z6790,Z3124,Z3124⟩⟩,⟨⟨Z694,(R Z4524 u96 96),Z694,Z694⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5281 u102 102),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6108,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u63 Z3274 63),Z6985,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z39 1) 34),Z3642,Z7234,(R u34 (R u1 Z39 1) 34)⟩,⟨Z949,(R (R Z4802 u72 72) u96 96),Z949,Z949⟩,⟨Z2003,(R (R (R Z5549 u26 26) u90 90) u100 100),Z2003,Z2003⟩,⟨Z2700,Z6420,Z2700,Z2700⟩⟩,⟨⟨(R Z272 u22 22),Z3875,Z7663,(R Z272 u22 22)⟩,⟨(R u118 (R u86 Z1111 86) 118),(R Z4899 u72 72),(R u118 (R u86 Z1111 86) 118),(R u118 (R u86 Z1111 86) 118)⟩,⟨(R u34 Z2141 34),(R Z5736 u96 96),(R u34 Z2141 34),(R u34 Z2141 34)⟩,⟨Z2976,Z6660,Z2976,Z2976⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),(R (R Z4316 u26 26) u90 90),(R u79 (R u76 Z539 76) 79),(R u79 (R u76 Z539 76) 79)⟩,⟨Z1389,Z5218,Z1389,Z1389⟩,⟨Z2344,Z5968,Z2344,Z2344⟩,⟨Z3177,Z6836,Z3177,Z3177⟩⟩,⟨⟨Z715,(R Z4580 u100 100),Z715,Z715⟩,⟨(R u34 (R Z1735 u33 33) 34),Z5310,(R u34 (R Z1735 u33 33) 34),(R u34 (R Z1735 u33 33) 34)⟩,⟨(R u49 Z2509 49),Z6148,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3352,Z7019,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3690,Z7289,(R u1 Z91 1)⟩,⟨(R u24 Z975 24),(R (R (R Z4823 u26 26) u72 72) u90 90),(R u24 Z975 24),(R u24 Z975 24)⟩,⟨Z2031,(R (R Z5569 u26 26) u90 90),Z2031,Z2031⟩,⟨(R u118 (R u86 Z2788 86) 118),Z6466,(R u118 (R u86 Z2788 86) 118),(R u118 (R u86 Z2788 86) 118)⟩⟩,⟨⟨(R u79 Z346 79),(R (R (R Z3994 u26 26) u72 72) u90 90),Z7712,(R u79 Z346 79)⟩,⟨(R Z1177 u88 88),(R Z5091 u96 96),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R u108 Z2174 108),(R Z5765 u100 100),(R u108 Z2174 108),(R u108 Z2174 108)⟩,⟨(R u63 Z3019 63),Z6724,(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u76 Z605 76),(R (R (R Z4378 u26 26) u90 90) u96 96),(R u76 Z605 76),(R u76 Z605 76)⟩,⟨Z1447,(R Z5236 u96 96),Z1447,Z1447⟩,⟨Z2361,Z6014,Z2361,Z2361⟩,⟨(R u118 Z3221 118),Z6878,(R u118 Z3221 118),(R u118 Z3221 118)⟩⟩,⟨⟨(R u79 Z743 79),Z4634,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R Z1813 u100 100),(R (R Z5454 u96 96) u100 100),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u113 Z2538 113),Z6198,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3456,Z7067,Z3456,Z3456⟩⟩⟩,⟨⟨⟨Z141,Z3759,Z7396,Z141⟩,⟨Z998,(R (R Z4852 u72 72) u96 96),Z998,Z998⟩,⟨Z2047,(R (R Z5599 u96 96) u102 102),Z2047,Z2047⟩,⟨(R u127 Z2850 127),Z6520,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u1 Z423 1),(R Z4044 u72 72),Z7784,(R u1 Z423 1)⟩,⟨(R u24 (R Z1205 u22 22) 24),(R (R Z5139 u96 96) u102 102),(R u24 (R Z1205 u22 22) 24),(R u24 (R Z1205 u22 22) 24)⟩,⟨Z2230,(R Z5803 u102 102),Z2230,Z2230⟩,⟨Z3073,Z6757,Z3073,Z3073⟩⟩,⟨⟨(R u79 Z647 79),Z4444,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1503,(R Z5264 u96 96),Z1503,Z1503⟩,⟨Z2387,Z6058,Z2387,Z2387⟩,⟨(R u127 Z3255 127),Z6916,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u15 Z762 15),Z4696,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1874,(R (R Z5509 u26 26) u90 90),Z1874,Z1874⟩,⟨(R u113 Z2622 113),Z6244,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3517,Z7121,Z3517,Z3517⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3604,Z7167,(R u65 Z25 65)⟩,⟨(R (R Z889 u22 22) u26 26),(R Z4771 u72 72),(R (R Z889 u22 22) u26 26),(R (R Z889 u22 22) u26 26)⟩,⟨(R u34 Z1935 34),(R (R (R Z5535 u26 26) u90 90) u96 96),(R u34 Z1935 34),(R u34 Z1935 34)⟩,⟨Z2670,Z6320,Z2670,Z2670⟩⟩,⟨⟨(R u65 Z237 65),Z3847,Z7629,(R u65 Z237 65)⟩,⟨(R Z1046 u22 22),(R (R Z4875 u72 72) u102 102),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2115,(R (R Z5715 u96 96) u100 100),Z2115,Z2115⟩,⟨(R u113 Z2943 113),Z6616,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u76 Z486 76),(R Z4212 u96 96),Z7837,(R u76 Z486 76)⟩,⟨Z1344,Z5174,Z1344,Z1344⟩,⟨Z2319,Z5886,Z2319,Z2319⟩,⟨(R u63 Z3140 63),Z6818,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z702,(R Z4538 u96 96),Z702,Z702⟩,⟨(R u24 Z1623 24),Z5285,(R u24 Z1623 24),(R u24 Z1623 24)⟩,⟨Z2470,Z6120,Z2470,Z2470⟩,⟨(R u127 Z3295 127),Z7001,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3654,Z7258,(R u1 Z43 1)⟩,⟨Z960,(R Z4809 u72 72),Z960,Z960⟩,⟨Z2009,(R (R (R Z5553 u26 26) u90 90) u102 102),Z2009,Z2009⟩,⟨(R u49 Z2719 49),Z6428,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R (R Z295 u72 72) u102 102),Z3880,Z7672,(R (R Z295 u72 72) u102 102)⟩,⟨(R u118 (R u86 Z1121 86) 118),(R (R Z5059 u26 26) u90 90),(R u118 (R u86 Z1121 86) 118),(R u118 (R u86 Z1121 86) 118)⟩,⟨(R u34 Z2145 34),(R Z5748 u96 96),(R u34 Z2145 34),(R u34 Z2145 34)⟩,⟨(R Z2988 u26 26),Z6690,(R Z2988 u26 26),(R Z2988 u26 26)⟩⟩,⟨⟨(R u79 Z550 79),(R Z4332 u100 100),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1394,(R (R Z5223 u26 26) u90 90),Z1394,Z1394⟩,⟨Z2349,Z5982,Z2349,Z2349⟩,⟨(R Z3201 u54 54),Z6852,(R Z3201 u54 54),(R Z3201 u54 54)⟩⟩,⟨⟨Z720,(R Z4593 u102 102),Z720,Z720⟩,⟨Z1770,(R (R (R Z5420 u26 26) u90 90) u96 96),Z1770,Z1770⟩,⟨(R u49 Z2515 49),Z6166,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3372,Z7031,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3719,Z7334,(R u1 Z104 1)⟩,⟨Z979,(R (R Z4828 u72 72) u100 100),Z979,Z979⟩,⟨Z2035,(R (R Z5577 u26 26) u90 90),Z2035,Z2035⟩,⟨(R u63 Z2814 63),Z6478,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u24 Z359 24),(R (R Z4008 u72 72) u96 96),Z7719,(R u24 Z359 24)⟩,⟨(R u24 Z1187 24),(R (R (R Z5104 u26 26) u90 90) u96 96),(R u24 Z1187 24),(R u24 Z1187 24)⟩,⟨(R Z2187 u98 98),(R Z5785 u100 100),(R Z2187 u98 98),(R Z2187 u98 98)⟩,⟨(R u63 Z3037 63),Z6732,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u108 (R u76 Z609 76) 108),(R (R Z4392 u26 26) u90 90),(R u108 (R u76 Z609 76) 108),(R u108 (R u76 Z609 76) 108)⟩,⟨Z1470,Z5244,Z1470,Z1470⟩,⟨Z2365,Z6028,Z2365,Z2365⟩,⟨(R u63 Z3232 63),Z6889,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u79 Z747 79),Z4648,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u34 Z1819 34),(R Z5461 u96 96),(R u34 Z1819 34),(R u34 Z1819 34)⟩,⟨(R u49 Z2545 49),Z6206,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3465,Z7101,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R Z165 u12 12),Z3763,Z7440,(R Z165 u12 12)⟩,⟨Z1005,(R (R Z4857 u72 72) u96 96),Z1005,Z1005⟩,⟨Z2051,(R Z5605 u96 96),Z2051,Z2051⟩,⟨(R u24 Z2866 24),Z6532,(R u24 Z2866 24),(R u24 Z2866 24)⟩⟩,⟨⟨(R u65 Z437 65),Z4144,Z7795,(R u65 Z437 65)⟩,⟨Z1248,(R Z5146 u96 96),Z1248,Z1248⟩,⟨(R u108 Z2274 108),(R Z5807 u102 102),(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨(R Z3094 u44 44),Z6766,(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R u79 Z658 79),Z4458,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R (R Z1526 u22 22) u26 26),(R (R Z5268 u100 100) u102 102),(R (R Z1526 u22 22) u26 26),(R (R Z1526 u22 22) u26 26)⟩,⟨(R Z2396 u102 102),Z6072,(R Z2396 u102 102),(R Z2396 u102 102)⟩,⟨(R u127 Z3259 127),Z6939,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u79 (R u76 Z785 76) 79),Z4710,(R u79 (R u76 Z785 76) 79),(R u79 (R u76 Z785 76) 79)⟩,⟨(R Z1892 u33 33),(R (R Z5514 u26 26) u90 90),(R Z1892 u33 33),(R Z1892 u33 33)⟩,⟨(R u113 Z2633 113),Z6258,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3536,Z7127,Z3536,Z3536⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3557,Z7144,(R u1 Z5 1)⟩,⟨(R u49 (R u1 Z830 1) 49),Z4726,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1912,(R (R (R Z5521 u26 26) u90 90) u96 96),Z1912,Z1912⟩,⟨Z2647,Z6272,Z2647,Z2647⟩⟩,⟨⟨(R (R Z190 u72 72) u100 100),Z3771,Z7471,(R (R Z190 u72 72) u100 100)⟩,⟨Z1016,(R (R Z4864 u72 72) u100 100),Z1016,Z1016⟩,⟨(R (R Z2080 u72 72) u102 102),(R Z5624 u102 102),(R (R Z2080 u72 72) u102 102),(R (R Z2080 u72 72) u102 102)⟩,⟨(R u118 Z2896 118),Z6580,(R u118 Z2896 118),(R u118 Z2896 118)⟩⟩,⟨⟨(R u65 Z449 65),Z4168,Z7804,(R u65 Z449 65)⟩,⟨(R Z1260 u26 26),(R Z5155 u100 100),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨(R u108 (R u76 Z2284 76) 108),(R Z5813 u102 102),(R u108 (R u76 Z2284 76) 108),(R u108 (R u76 Z2284 76) 108)⟩,⟨Z3108,Z6772,Z3108,Z3108⟩⟩,⟨⟨Z680,Z4484,Z680,Z680⟩,⟨(R (R Z1549 u90 90) u96 96),(R Z5273 u100 100),(R (R Z1549 u90 90) u96 96),(R (R Z1549 u90 90) u96 96)⟩,⟨Z2401,Z6090,Z2401,Z2401⟩,⟨(R u63 Z3265 63),Z6974,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3619,Z7185,(R u65 Z30 65)⟩,⟨Z934,(R Z4777 u72 72),Z934,Z934⟩,⟨Z1978,(R (R (R Z5540 u26 26) u90 90) u96 96),Z1978,Z1978⟩,⟨Z2682,Z6338,Z2682,Z2682⟩⟩,⟨⟨Z251,Z3861,Z7640,Z251⟩,⟨(R u86 Z1057 86),(R Z4885 u72 72),(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨Z2128,(R (R Z5720 u96 96) u102 102),Z2128,Z2128⟩,⟨(R u113 Z2955 113),Z6632,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u76 Z500 76),Z4228,(R u76 Z500 76),(R u76 Z500 76)⟩,⟨Z1369,Z5189,Z1369,Z1369⟩,⟨Z2331,Z5954,Z2331,Z2331⟩,⟨(R u127 Z3154 127),Z6825,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z707,(R (R Z4556 u100 100) u102 102),Z707,Z707⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5295,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R Z2479 u44 44),Z6134,(R Z2479 u44 44),(R Z2479 u44 44)⟩,⟨Z3318,Z7009,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3675,Z7269,(R u65 Z64 65)⟩,⟨Z967,(R (R (R (R Z4816 u26 26) u72 72) u90 90) u100 100),Z967,Z967⟩,⟨Z2019,(R (R (R Z5558 u26 26) u90 90) u102 102),Z2019,Z2019⟩,⟨(R u113 Z2738 113),Z6446,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u15 Z309 15),(R (R Z3918 u26 26) u90 90),Z7684,(R u15 Z309 15)⟩,⟨(R u24 Z1133 24),Z5065,(R u24 Z1133 24),(R u24 Z1133 24)⟩,⟨(R u34 Z2156 34),(R (R Z5756 u100 100) u102 102),(R u34 Z2156 34),(R u34 Z2156 34)⟩,⟨Z2997,Z6708,Z2997,Z2997⟩⟩,⟨⟨(R u76 Z593 76),Z4352,(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R (R Z1415 u12 12) u26 26),(R (R Z5228 u26 26) u90 90),(R (R Z1415 u12 12) u26 26),(R (R Z1415 u12 12) u26 26)⟩,⟨Z2354,Z5996,Z2354,Z2354⟩,⟨(R u118 Z3211 118),Z6863,(R u118 Z3211 118),(R u118 Z3211 118)⟩⟩,⟨⟨(R u15 Z727 15),(R Z4610 u102 102),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R Z1788 u33 33),(R (R Z5425 u26 26) u90 90),(R Z1788 u33 33),(R Z1788 u33 33)⟩,⟨(R u113 Z2531 113),Z6176,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3412,Z7049,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3735,Z7350,(R u65 Z118 65)⟩,⟨Z984,(R (R Z4838 u72 72) u96 96),Z984,Z984⟩,⟨Z2040,(R (R Z5582 u26 26) u90 90),Z2040,Z2040⟩,⟨(R u127 Z2834 127),Z6498,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u24 Z369 24),(R Z4024 u72 72),Z7770,(R u24 Z369 24)⟩,⟨(R u24 Z1192 24),(R (R Z5112 u26 26) u90 90),(R u24 Z1192 24),(R u24 Z1192 24)⟩,⟨(R Z2212 u44 44),(R Z5793 u102 102),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u127 Z3056 127),Z6742,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u15 Z621 15),(R (R Z4412 u26 26) u90 90),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1491,Z5254,Z1491,Z1491⟩,⟨Z2375,Z6038,Z2375,Z2375⟩,⟨(R u127 Z3248 127),Z6900,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u79 Z752 79),Z4668,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u34 Z1830 34),(R Z5472 u100 100),(R u34 Z1830 34),(R u34 Z1830 34)⟩,⟨(R u49 Z2595 49),Z6220,(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3493,Z7111,Z3493,Z3493⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u33 33),Z3578,Z7151,(R (R u1 Z18 1) u33 33)⟩,⟨(R u113 (R u65 Z856 65) 113),(R (R (R Z4754 u26 26) u72 72) u90 90),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R Z1922 u102 102),(R (R Z5528 u26 26) u90 90),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨Z2657,Z6284,Z2657,Z2657⟩⟩,⟨⟨(R u1 Z213 1),Z3794,Z7602,(R u1 Z213 1)⟩,⟨Z1020,(R (R Z4868 u72 72) u102 102),Z1020,Z1020⟩,⟨Z2084,(R Z5676 u102 102),Z2084,Z2084⟩,⟨Z2912,Z6592,Z2912,Z2912⟩⟩,⟨⟨Z459,Z4188,Z7814,Z459⟩,⟨(R Z1282 u90 90),(R Z5161 u102 102),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2300,Z5846,Z2300,Z2300⟩,⟨(R u108 Z3114 108),Z6778,(R u108 Z3114 108),(R u108 Z3114 108)⟩⟩,⟨⟨Z689,Z4512,Z689,Z689⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5277 u102 102),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6102,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u63 Z3270 63),Z6979,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3637,Z7227,(R u1 Z36 1)⟩,⟨Z940,(R Z4783 u72 72),Z940,Z940⟩,⟨Z1999,(R (R (R Z5545 u26 26) u90 90) u100 100),Z1999,Z1999⟩,⟨(R (R Z2696 u100 100) u114 114),Z6406,(R (R Z2696 u100 100) u114 114),(R (R Z2696 u100 100) u114 114)⟩⟩,⟨⟨Z269,Z3869,Z7657,Z269⟩,⟨(R u86 Z1108 86),(R Z4894 u72 72),(R u86 Z1108 86),(R u86 Z1108 86)⟩,⟨Z2134,(R (R Z5724 u96 96) u102 102),Z2134,Z2134⟩,⟨Z2965,Z6644,Z2965,Z2965⟩⟩,⟨⟨(R u15 Z525 15),Z4244,(R u15 Z525 15),(R u15 Z525 15)⟩,⟨Z1381,(R Z5212 u100 100),Z1381,Z1381⟩,⟨Z2341,Z5962,Z2341,Z2341⟩,⟨(R u127 Z3165 127),Z6831,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z712,(R Z4572 u100 100),Z712,Z712⟩,⟨(R u34 Z1730 34),Z5307,(R u34 Z1730 34),(R u34 Z1730 34)⟩,⟨(R u108 Z2497 108),Z6142,(R u108 Z2497 108),(R u108 Z2497 108)⟩,⟨Z3325,Z7015,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R Z87 u98 98),Z3684,Z7277,(R Z87 u98 98)⟩,⟨Z972,(R (R (R Z4820 u26 26) u72 72) u90 90),Z972,Z972⟩,⟨Z2028,(R (R Z5564 u26 26) u90 90),Z2028,Z2028⟩,⟨(R u113 Z2745 113),Z6460,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u79 Z341 79),(R Z3984 u72 72),Z7705,(R u79 Z341 79)⟩,⟨Z1171,Z5071,Z1171,Z1171⟩,⟨Z2168,(R (R Z5760 u100 100) u102 102),Z2168,Z2168⟩,⟨(R (R Z3016 u90 90) u114 114),Z6719,(R (R Z3016 u90 90) u114 114),(R (R Z3016 u90 90) u114 114)⟩⟩,⟨⟨(R u108 (R u76 Z601 76) 108),Z4368,(R u108 (R u76 Z601 76) 108),(R u108 (R u76 Z601 76) 108)⟩,⟨(R u76 Z1430 76),(R (R Z5232 u26 26) u90 90),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2358,Z6004,Z2358,Z2358⟩,⟨(R u118 Z3217 118),Z6870,(R u118 Z3217 118),(R u118 Z3217 118)⟩⟩,⟨⟨(R u15 Z735 15),Z4624,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1809,(R (R Z5430 u26 26) u90 90),Z1809,Z1809⟩,⟨(R u113 Z2535 113),Z6188,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3420,Z7057,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3746,Z7385,(R u65 Z129 65)⟩,⟨(R u24 Z988 24),(R (R (R Z4849 u72 72) u96 96) u100 100),(R u24 Z988 24),(R u24 Z988 24)⟩,⟨Z2044,(R (R Z5586 u26 26) u90 90),Z2044,Z2044⟩,⟨(R u127 Z2846 127),Z6510,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4036 u72 72),Z7779,(R u1 Z414 1)⟩,⟨(R u24 Z1202 24),(R Z5118 u102 102),(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨(R u108 Z2219 108),(R Z5798 u102 102),(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨(R u127 Z3063 127),Z6748,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u15 Z634 15),(R Z4428 u96 96),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1497,(R Z5261 u96 96),Z1497,Z1497⟩,⟨Z2381,Z6052,Z2381,Z2381⟩,⟨(R u127 Z3252 127),Z6910,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u79 Z757 79),Z4682,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R Z1843 u44 44),(R Z5480 u102 102),(R Z1843 u44 44),(R Z1843 u44 44)⟩,⟨(R u49 Z2606 49),Z6232,(R u49 Z2606 49),(R u49 Z2606 49)⟩,⟨Z3500,Z7117,Z3500,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3595,Z7157,(R u65 Z22 65)⟩,⟨(R (R Z886 u22 22) u26 26),(R Z4765 u72 72),(R (R Z886 u22 22) u26 26),(R (R Z886 u22 22) u26 26)⟩,⟨(R u34 Z1929 34),(R (R (R (R Z5532 u26 26) u90 90) u96 96) u100 100),(R u34 Z1929 34),(R u34 Z1929 34)⟩,⟨Z2667,Z6302,Z2667,Z2667⟩⟩,⟨⟨(R u65 Z227 65),Z3829,Z7614,(R u65 Z227 65)⟩,⟨Z1037,(R (R Z4872 u72 72) u102 102),Z1037,Z1037⟩,⟨(R Z2104 u33 33),(R (R (R Z5708 u96 96) u100 100) u102 102),(R Z2104 u33 33),(R Z2104 u33 33)⟩,⟨(R u49 Z2929 49),Z6604,(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R (R Z483 u12 12) u26 26),(R (R Z4200 u26 26) u90 90),Z7827,(R (R Z483 u12 12) u26 26)⟩,⟨Z1287,Z5166,Z1287,Z1287⟩,⟨Z2312,Z5874,Z2312,Z2312⟩,⟨(R u63 Z3127 63),Z6809,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z695,(R Z4528 u96 96),Z695,Z695⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5282 u102 102),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6110,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3291 127),Z6988,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3649,Z7235,(R u1 Z40 1)⟩,⟨Z950,(R (R Z4803 u72 72) u100 100),Z950,Z950⟩,⟨Z2004,(R (R (R Z5550 u26 26) u90 90) u100 100),Z2004,Z2004⟩,⟨(R u49 Z2712 49),Z6422,(R u49 Z2712 49),(R u49 Z2712 49)⟩⟩,⟨⟨(R Z273 u22 22),Z3876,Z7667,(R Z273 u22 22)⟩,⟨(R u118 (R u86 Z1112 86) 118),(R Z4900 u72 72),(R u118 (R u86 Z1112 86) 118),(R u118 (R u86 Z1112 86) 118)⟩,⟨Z2142,(R Z5737 u96 96),Z2142,Z2142⟩,⟨Z2977,Z6664,Z2977,Z2977⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),Z4320,(R u79 (R u76 Z543 76) 79),(R u79 (R u76 Z543 76) 79)⟩,⟨Z1390,Z5219,Z1390,Z1390⟩,⟨Z2345,Z5970,Z2345,Z2345⟩,⟨Z3196,Z6838,Z3196,Z3196⟩⟩,⟨⟨Z716,(R Z4584 u100 100),Z716,Z716⟩,⟨(R u34 (R Z1736 u33 33) 34),Z5311,(R u34 (R Z1736 u33 33) 34),(R u34 (R Z1736 u33 33) 34)⟩,⟨(R u49 Z2510 49),Z6156,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3353,Z7021,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3697,Z7291,(R u1 Z92 1)⟩,⟨(R u24 Z976 24),(R (R (R Z4824 u26 26) u72 72) u90 90),(R u24 Z976 24),(R u24 Z976 24)⟩,⟨Z2032,(R (R Z5570 u26 26) u90 90),Z2032,Z2032⟩,⟨(R u118 (R u86 Z2794 86) 118),Z6468,(R u118 (R u86 Z2794 86) 118),(R u118 (R u86 Z2794 86) 118)⟩⟩,⟨⟨(R Z349 u72 72),(R (R (R Z3996 u26 26) u72 72) u90 90),Z7714,(R Z349 u72 72)⟩,⟨(R Z1179 u88 88),Z5099,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R u108 Z2175 108),(R Z5770 u100 100),(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨(R u63 Z3023 63),Z6727,(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R u108 (R u76 Z606 76) 108),(R (R (R Z4380 u26 26) u90 90) u96 96),(R u108 (R u76 Z606 76) 108),(R u108 (R u76 Z606 76) 108)⟩,⟨Z1452,(R Z5237 u100 100),Z1452,Z1452⟩,⟨Z2362,Z6016,Z2362,Z2362⟩,⟨Z3222,Z6880,Z3222,Z3222⟩⟩,⟨⟨(R u79 Z744 79),Z4636,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R Z1814 u100 100),(R (R Z5455 u96 96) u102 102),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R (R u113 Z2540 113) u114 114),Z6200,(R (R u113 Z2540 113) u114 114),(R (R u113 Z2540 113) u114 114)⟩,⟨Z3458,Z7070,Z3458,Z3458⟩⟩⟩,⟨⟨⟨Z160,Z3760,Z7422,Z160⟩,⟨Z999,(R (R Z4853 u72 72) u96 96),Z999,Z999⟩,⟨Z2048,(R Z5600 u96 96),Z2048,Z2048⟩,⟨(R u127 Z2852 127),Z6522,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u1 Z424 1),(R Z4048 u72 72),Z7786,(R u1 Z424 1)⟩,⟨(R u24 (R Z1208 u22 22) 24),(R Z5143 u96 96),(R u24 (R Z1208 u22 22) 24),(R u24 (R Z1208 u22 22) 24)⟩,⟨Z2241,(R Z5804 u102 102),Z2241,Z2241⟩,⟨Z3082,Z6760,Z3082,Z3082⟩⟩,⟨⟨(R u79 Z648 79),Z4448,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1504,(R Z5265 u96 96),Z1504,Z1504⟩,⟨Z2390,Z6066,Z2390,Z2390⟩,⟨(R u127 Z3256 127),Z6920,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u15 Z766 15),Z4698,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1879,(R (R (R Z5510 u26 26) u90 90) u96 96),Z1879,Z1879⟩,⟨(R u113 Z2623 113),Z6246,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3519,Z7122,Z3519,Z3519⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3613,Z7169,(R u65 Z26 65)⟩,⟨(R u86 Z902 86),(R Z4772 u72 72),(R u86 Z902 86),(R u86 Z902 86)⟩,⟨(R u34 Z1937 34),(R (R (R Z5536 u26 26) u90 90) u96 96),(R u34 Z1937 34),(R u34 Z1937 34)⟩,⟨Z2671,Z6322,Z2671,Z2671⟩⟩,⟨⟨(R u65 Z238 65),Z3848,Z7631,(R u65 Z238 65)⟩,⟨(R Z1048 u22 22),(R Z4876 u72 72),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z2116,(R (R Z5716 u96 96) u100 100),Z2116,Z2116⟩,⟨(R u113 Z2946 113),Z6618,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u76 Z489 76),(R Z4216 u100 100),Z7839,(R u76 Z489 76)⟩,⟨Z1345,Z5176,Z1345,Z1345⟩,⟨Z2326,Z5890,Z2326,Z2326⟩,⟨Z3149,Z6820,Z3149,Z3149⟩⟩,⟨⟨Z703,(R Z4540 u96 96),Z703,Z703⟩,⟨(R u24 Z1624 24),Z5289,(R u24 Z1624 24),(R u24 Z1624 24)⟩,⟨(R Z2475 u44 44),Z6122,(R Z2475 u44 44),(R Z2475 u44 44)⟩,⟨(R u127 Z3296 127),Z7002,(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z44 1) 34),Z3656,Z7261,(R u34 (R u1 Z44 1) 34)⟩,⟨Z961,(R Z4810 u72 72),Z961,Z961⟩,⟨Z2010,(R (R (R Z5554 u26 26) u90 90) u102 102),Z2010,Z2010⟩,⟨(R u118 (R u113 Z2727 113) 118),Z6434,(R u118 (R u113 Z2727 113) 118),(R u118 (R u113 Z2727 113) 118)⟩⟩,⟨⟨Z300,Z3881,Z7674,Z300⟩,⟨(R u118 (R u86 Z1122 86) 118),Z5060,(R u118 (R u86 Z1122 86) 118),(R u118 (R u86 Z1122 86) 118)⟩,⟨Z2146,(R Z5749 u96 96),Z2146,Z2146⟩,⟨(R Z2989 u26 26),Z6692,(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨(R u79 Z551 79),(R Z4336 u102 102),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1399,(R (R (R Z5224 u26 26) u90 90) u96 96),Z1399,Z1399⟩,⟨Z2350,Z5984,Z2350,Z2350⟩,⟨(R Z3202 u54 54),Z6853,(R Z3202 u54 54),(R Z3202 u54 54)⟩⟩,⟨⟨Z721,(R Z4596 u102 102),Z721,Z721⟩,⟨Z1772,(R (R (R Z5421 u26 26) u90 90) u100 100),Z1772,Z1772⟩,⟨(R u49 Z2518 49),Z6168,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3375,Z7033,Z3375,Z3375⟩⟩⟩,⟨⟨⟨Z113,Z3721,Z7336,Z113⟩,⟨Z980,(R (R Z4829 u72 72) u102 102),Z980,Z980⟩,⟨Z2036,(R (R Z5578 u26 26) u90 90),Z2036,Z2036⟩,⟨(R u63 Z2815 63),Z6480,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨Z364,(R (R Z4012 u72 72) u100 100),Z7722,Z364⟩,⟨(R u24 Z1188 24),(R (R (R Z5105 u26 26) u90 90) u100 100),(R u24 Z1188 24),(R u24 Z1188 24)⟩,⟨Z2189,(R Z5789 u102 102),Z2189,Z2189⟩,⟨(R u127 Z3045 127),Z6736,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u108 (R u76 Z610 76) 108),(R (R Z4396 u26 26) u90 90),(R u108 (R u76 Z610 76) 108),(R u108 (R u76 Z610 76) 108)⟩,⟨Z1471,(R Z5247 u96 96),Z1471,Z1471⟩,⟨Z2366,Z6030,Z2366,Z2366⟩,⟨(R u63 Z3234 63),Z6890,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u79 Z748 79),Z4652,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u34 Z1821 34),(R Z5463 u96 96),(R u34 Z1821 34),(R u34 Z1821 34)⟩,⟨(R u49 (R u34 Z2549 34) 49),Z6208,(R u49 (R u34 Z2549 34) 49),(R u49 (R u34 Z2549 34) 49)⟩,⟨Z3467,Z7106,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R Z166 u12 12),Z3764,Z7454,(R Z166 u12 12)⟩,⟨Z1006,(R (R (R Z4859 u72 72) u100 100) u102 102),Z1006,Z1006⟩,⟨Z2064,(R Z5607 u96 96),Z2064,Z2064⟩,⟨(R u24 Z2878 24),Z6570,(R u24 Z2878 24),(R u24 Z2878 24)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4148 u96 96),Z7797,(R u65 Z440 65)⟩,⟨Z1254,(R Z5147 u96 96),Z1254,Z1254⟩,⟨(R u108 (R u76 Z2275 76) 108),(R Z5808 u102 102),(R u108 (R u76 Z2275 76) 108),(R u108 (R u76 Z2275 76) 108)⟩,⟨(R Z3096 u44 44),Z6767,(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨(R u79 Z659 79),Z4460,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u86 Z1534 86),(R Z5269 u100 100),(R u86 Z1534 86),(R u86 Z1534 86)⟩,⟨Z2397,Z6078,Z2397,Z2397⟩,⟨(R u127 Z3260 127),Z6964,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u79 Z788 79),Z4712,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R Z1893 u33 33),(R (R Z5517 u26 26) u90 90),(R Z1893 u33 33),(R Z1893 u33 33)⟩,⟨(R u113 Z2634 113),Z6260,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3545,Z7138,Z3545,Z3545⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3559,Z7145,(R u1 Z8 1)⟩,⟨(R u49 (R u1 Z831 1) 49),Z4732,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R Z1918 u102 102),(R (R (R Z5522 u26 26) u90 90) u100 100),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨Z2652,Z6278,Z2652,Z2652⟩⟩,⟨⟨Z194,Z3773,Z7485,Z194⟩,⟨(R Z1017 u88 88),(R (R Z4865 u72 72) u100 100),(R Z1017 u88 88),(R Z1017 u88 88)⟩,⟨(R (R Z2081 u72 72) u100 100),Z5648,(R (R Z2081 u72 72) u100 100),(R (R Z2081 u72 72) u100 100)⟩,⟨(R u118 Z2897 118),Z6586,(R u118 Z2897 118),(R u118 Z2897 118)⟩⟩,⟨⟨(R u65 Z450 65),Z4169,Z7805,(R u65 Z450 65)⟩,⟨Z1274,(R Z5156 u100 100),Z1274,Z1274⟩,⟨(R u108 (R u76 Z2287 76) 108),(R Z5816 u102 102),(R u108 (R u76 Z2287 76) 108),(R u108 (R u76 Z2287 76) 108)⟩,⟨(R u108 Z3109 108),Z6773,(R u108 Z3109 108),(R u108 Z3109 108)⟩⟩,⟨⟨Z682,Z4496,Z682,Z682⟩,⟨Z1553,(R Z5274 u100 100),Z1553,Z1553⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6092,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u63 Z3267 63),Z6975,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3620,Z7195,(R u65 Z32 65)⟩,⟨Z935,(R Z4780 u72 72),Z935,Z935⟩,⟨Z1983,(R (R (R Z5541 u26 26) u90 90) u96 96),Z1983,Z1983⟩,⟨Z2691,Z6346,Z2691,Z2691⟩⟩,⟨⟨Z260,Z3863,Z7653,Z260⟩,⟨(R u86 Z1058 86),(R Z4886 u72 72),(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨Z2130,(R (R Z5721 u96 96) u102 102),Z2130,Z2130⟩,⟨(R u113 Z2956 113),Z6638,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z503,Z4232,Z503,Z503⟩,⟨Z1371,(R (R Z5208 u26 26) u90 90),Z1371,Z1371⟩,⟨Z2338,Z5956,Z2338,Z2338⟩,⟨(R u127 Z3162 127),Z6826,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z708,(R Z4560 u100 100),Z708,Z708⟩,⟨(R u34 Z1723 34),Z5297,(R u34 Z1723 34),(R u34 Z1723 34)⟩,⟨(R u108 Z2491 108),Z6136,(R u108 Z2491 108),(R u108 Z2491 108)⟩,⟨Z3319,Z7010,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3680,Z7272,(R u65 Z66 65)⟩,⟨Z969,(R (R (R (R Z4817 u26 26) u72 72) u90 90) u102 102),Z969,Z969⟩,⟨Z2024,(R (R Z5559 u26 26) u90 90),Z2024,Z2024⟩,⟨(R u113 Z2739 113),Z6448,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u15 Z315 15),(R Z3930 u96 96),Z7698,(R u15 Z315 15)⟩,⟨Z1155,Z5066,Z1155,Z1155⟩,⟨(R u108 Z2163 108),(R (R Z5757 u100 100) u102 102),(R u108 Z2163 108),(R u108 Z2163 108)⟩,⟨(R Z3012 u114 114),Z6713,(R Z3012 u114 114),(R Z3012 u114 114)⟩⟩,⟨⟨(R u108 (R u76 Z595 76) 108),Z4354,(R u108 (R u76 Z595 76) 108),(R u108 (R u76 Z595 76) 108)⟩,⟨(R (R Z1418 u12 12) u26 26),(R (R Z5229 u26 26) u90 90),(R (R Z1418 u12 12) u26 26),(R (R Z1418 u12 12) u26 26)⟩,⟨Z2355,Z5998,Z2355,Z2355⟩,⟨(R u118 Z3212 118),Z6865,(R u118 Z3212 118),(R u118 Z3212 118)⟩⟩,⟨⟨(R u15 Z728 15),(R Z4612 u102 102),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R Z1789 u33 33),(R (R Z5427 u26 26) u90 90),(R Z1789 u33 33),(R Z1789 u33 33)⟩,⟨(R u113 Z2532 113),Z6182,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3413,Z7050,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3738,Z7370,(R u65 Z126 65)⟩,⟨Z985,(R (R Z4839 u72 72) u100 100),Z985,Z985⟩,⟨Z2041,(R (R Z5583 u26 26) u90 90),Z2041,Z2041⟩,⟨(R u127 Z2837 127),Z6500,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u24 Z372 24),(R Z4028 u72 72),Z7772,(R u24 Z372 24)⟩,⟨(R u24 Z1199 24),(R (R Z5113 u26 26) u90 90),(R u24 Z1199 24),(R u24 Z1199 24)⟩,⟨(R Z2214 u44 44),(R Z5794 u102 102),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u127 Z3057 127),Z6744,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u15 Z622 15),(R (R Z4414 u26 26) u90 90),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1494,(R (R Z5258 u96 96) u100 100),Z1494,Z1494⟩,⟨Z2377,Z6040,Z2377,Z2377⟩,⟨(R u127 Z3249 127),Z6904,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u79 Z753 79),Z4672,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u34 Z1831 34),(R Z5473 u102 102),(R u34 Z1831 34),(R u34 Z1831 34)⟩,⟨(R u49 Z2596 49),Z6222,(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3495,Z7112,Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3582,Z7152,(R u65 Z19 65)⟩,⟨(R u113 (R u65 Z857 65) 113),(R Z4756 u72 72),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1923,(R (R Z5529 u26 26) u90 90),Z1923,Z1923⟩,⟨Z2658,Z6290,Z2658,Z2658⟩⟩,⟨⟨(R u65 Z221 65),Z3799,Z7604,(R u65 Z221 65)⟩,⟨(R Z1021 u88 88),(R (R Z4869 u72 72) u102 102),(R Z1021 u88 88),(R Z1021 u88 88)⟩,⟨Z2087,(R Z5677 u102 102),Z2087,Z2087⟩,⟨(R u49 Z2920 49),Z6598,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R (R Z480 u12 12) u26 26),Z4196,Z7819,(R (R Z480 u12 12) u26 26)⟩,⟨(R Z1283 u90 90),(R Z5162 u102 102),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2301,Z5847,Z2301,Z2301⟩,⟨(R u108 Z3117 108),Z6784,(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩,⟨⟨Z690,(R (R Z4516 u96 96) u100 100),Z690,Z690⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5278 u102 102),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6104,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u63 Z3271 63),Z6981,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3639,Z7229,(R u1 Z37 1)⟩,⟨Z941,(R (R (R Z4799 u26 26) u72 72) u90 90),Z941,Z941⟩,⟨Z2001,(R (R (R Z5547 u26 26) u90 90) u100 100),Z2001,Z2001⟩,⟨(R (R Z2697 u100 100) u114 114),Z6414,(R (R Z2697 u100 100) u114 114),(R (R Z2697 u100 100) u114 114)⟩⟩,⟨⟨(R Z270 u22 22),Z3873,Z7659,(R Z270 u22 22)⟩,⟨(R u118 (R u86 Z1109 86) 118),(R Z4897 u72 72),(R u118 (R u86 Z1109 86) 118),(R u118 (R u86 Z1109 86) 118)⟩,⟨Z2135,(R Z5734 u96 96),Z2135,Z2135⟩,⟨Z2966,Z6650,Z2966,Z2966⟩⟩,⟨⟨(R u15 Z530 15),Z4252,(R u15 Z530 15),(R u15 Z530 15)⟩,⟨Z1382,(R Z5213 u102 102),Z1382,Z1382⟩,⟨Z2342,Z5964,Z2342,Z2342⟩,⟨(R u127 Z3166 127),Z6832,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z713,(R Z4576 u100 100),Z713,Z713⟩,⟨(R u34 (R Z1733 u33 33) 34),Z5308,(R u34 (R Z1733 u33 33) 34),(R u34 (R Z1733 u33 33) 34)⟩,⟨(R u108 Z2498 108),Z6144,(R u108 Z2498 108),(R u108 Z2498 108)⟩,⟨Z3345,Z7016,Z3345,Z3345⟩⟩⟩,⟨⟨⟨Z88,Z3686,Z7279,Z88⟩,⟨Z973,(R (R (R Z4821 u26 26) u72 72) u90 90),Z973,Z973⟩,⟨Z2029,(R (R Z5567 u26 26) u90 90),Z2029,Z2029⟩,⟨(R u118 Z2781 118),Z6462,(R u118 Z2781 118),(R u118 Z2781 118)⟩⟩,⟨⟨(R u79 Z343 79),(R Z3992 u72 72),Z7708,(R u79 Z343 79)⟩,⟨Z1174,Z5072,Z1174,Z1174⟩,⟨Z2169,(R Z5761 u100 100),Z2169,Z2169⟩,⟨(R (R Z3017 u90 90) u114 114),Z6720,(R (R Z3017 u90 90) u114 114),(R (R Z3017 u90 90) u114 114)⟩⟩,⟨⟨(R u76 Z602 76),(R (R Z4372 u26 26) u90 90),(R u76 Z602 76),(R u76 Z602 76)⟩,⟨(R u76 Z1440 76),(R (R Z5233 u26 26) u90 90),(R u76 Z1440 76),(R u76 Z1440 76)⟩,⟨Z2359,Z6006,Z2359,Z2359⟩,⟨(R u118 Z3218 118),Z6871,(R u118 Z3218 118),(R u118 Z3218 118)⟩⟩,⟨⟨(R u15 Z741 15),Z4628,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1810,(R Z5432 u96 96),Z1810,Z1810⟩,⟨(R u113 Z2536 113),Z6190,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3451,Z7062,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3756,Z7387,(R u65 Z130 65)⟩,⟨(R u24 Z989 24),(R (R (R Z4850 u72 72) u96 96) u102 102),(R u24 Z989 24),(R u24 Z989 24)⟩,⟨Z2045,(R Z5589 u102 102),Z2045,Z2045⟩,⟨(R u127 Z2847 127),Z6512,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u1 Z415 1),(R Z4038 u72 72),Z7781,(R u1 Z415 1)⟩,⟨(R u24 (R Z1203 u22 22) 24),Z5125,(R u24 (R Z1203 u22 22) 24),(R u24 (R Z1203 u22 22) 24)⟩,⟨(R u108 Z2223 108),(R Z5799 u102 102),(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨Z3068,Z6752,Z3068,Z3068⟩⟩,⟨⟨(R u79 Z645 79),(R Z4436 u102 102),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1499,(R Z5262 u96 96),Z1499,Z1499⟩,⟨Z2384,Z6054,Z2384,Z2384⟩,⟨(R u127 Z3253 127),Z6913,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u15 Z760 15),Z4684,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1871,Z5491,Z1871,Z1871⟩,⟨(R u49 Z2610 49),Z6234,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3501,Z7119,Z3501,Z3501⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3596,Z7159,(R u65 Z23 65)⟩,⟨(R Z887 u22 22),(R Z4769 u72 72),(R Z887 u22 22),(R Z887 u22 22)⟩,⟨(R u34 Z1931 34),(R (R (R (R Z5533 u26 26) u90 90) u96 96) u102 102),(R u34 Z1931 34),(R u34 Z1931 34)⟩,⟨Z2668,Z6306,Z2668,Z2668⟩⟩,⟨⟨(R u65 Z232 65),Z3830,Z7617,(R u65 Z232 65)⟩,⟨Z1038,(R (R Z4873 u72 72) u102 102),Z1038,Z1038⟩,⟨(R Z2107 u33 33),(R (R Z5713 u96 96) u100 100),(R Z2107 u33 33),(R Z2107 u33 33)⟩,⟨(R u49 Z2932 49),Z6608,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R Z484 u26 26),Z4204,Z7829,(R Z484 u26 26)⟩,⟨Z1341,Z5167,Z1341,Z1341⟩,⟨Z2316,Z5882,Z2316,Z2316⟩,⟨(R u63 Z3128 63),Z6815,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z696,(R Z4532 u96 96),Z696,Z696⟩,⟨(R u24 Z1617 24),(R Z5283 u102 102),(R u24 Z1617 24),(R u24 Z1617 24)⟩,⟨Z2454,Z6112,Z2454,Z2454⟩,⟨(R u127 Z3292 127),Z6989,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3651,Z7240,(R u1 Z41 1)⟩,⟨Z951,(R (R Z4804 u72 72) u102 102),Z951,Z951⟩,⟨Z2006,(R (R (R Z5551 u26 26) u90 90) u102 102),Z2006,Z2006⟩,⟨(R u49 Z2713 49),Z6424,(R u49 Z2713 49),(R u49 Z2713 49)⟩⟩,⟨⟨(R u86 Z281 86),Z3878,Z7669,(R u86 Z281 86)⟩,⟨(R u86 Z1119 86),(R Z4901 u72 72),(R u86 Z1119 86),(R u86 Z1119 86)⟩,⟨Z2143,(R Z5742 u96 96),Z2143,Z2143⟩,⟨Z2986,Z6670,Z2986,Z2986⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),Z4324,(R u79 (R u76 Z544 76) 79),(R u79 (R u76 Z544 76) 79)⟩,⟨Z1392,Z5221,Z1392,Z1392⟩,⟨Z2347,Z5972,Z2347,Z2347⟩,⟨(R Z3198 u54 54),Z6849,(R Z3198 u54 54),(R Z3198 u54 54)⟩⟩,⟨⟨Z718,(R Z4588 u100 100),Z718,Z718⟩,⟨(R u34 (R Z1737 u33 33) 34),(R (R Z5418 u26 26) u90 90),(R u34 (R Z1737 u33 33) 34),(R u34 (R Z1737 u33 33) 34)⟩,⟨(R u49 Z2511 49),Z6158,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3357,Z7023,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3716,Z7331,(R u1 Z101 1)⟩,⟨(R u24 Z977 24),(R (R (R Z4825 u26 26) u72 72) u90 90),(R u24 Z977 24),(R u24 Z977 24)⟩,⟨Z2033,(R (R Z5571 u26 26) u90 90),Z2033,Z2033⟩,⟨(R u118 (R (R Z2800 u102 102) u114 114) 118),Z6470,(R u118 (R (R Z2800 u102 102) u114 114) 118),(R u118 (R (R Z2800 u102 102) u114 114) 118)⟩⟩,⟨⟨Z354,(R Z4000 u72 72),Z7715,Z354⟩,⟨(R Z1180 u88 88),(R (R Z5102 u26 26) u90 90),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R u108 Z2178 108),(R Z5774 u100 100),(R u108 Z2178 108),(R u108 Z2178 108)⟩,⟨(R u63 Z3024 63),Z6728,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u108 (R u76 Z607 76) 108),(R (R (R Z4384 u26 26) u90 90) u100 100),(R u108 (R u76 Z607 76) 108),(R u108 (R u76 Z607 76) 108)⟩,⟨Z1453,(R Z5238 u102 102),Z1453,Z1453⟩,⟨Z2363,Z6018,Z2363,Z2363⟩,⟨(R u118 Z3223 118),Z6882,(R u118 Z3223 118),(R u118 Z3223 118)⟩⟩,⟨⟨(R u79 Z745 79),Z4638,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R Z1815 u100 100),(R Z5457 u96 96),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u49 Z2543 49),Z6202,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3460,Z7071,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3761,Z7425,(R Z162 u12 12)⟩,⟨Z1000,(R (R Z4855 u72 72) u96 96),Z1000,Z1000⟩,⟨Z2049,(R Z5603 u96 96),Z2049,Z2049⟩,⟨Z2855,Z6524,Z2855,Z2855⟩⟩,⟨⟨(R u1 Z426 1),(R (R Z4136 u26 26) u90 90),Z7791,(R u1 Z426 1)⟩,⟨Z1235,(R Z5144 u96 96),Z1235,Z1235⟩,⟨(R u108 Z2271 108),(R Z5805 u102 102),(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨Z3086,Z6761,Z3086,Z3086⟩⟩,⟨⟨(R u79 Z656 79),Z4452,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1510,(R Z5266 u96 96),Z1510,Z1510⟩,⟨Z2393,Z6068,Z2393,Z2393⟩,⟨(R u127 Z3257 127),Z6925,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u15 Z767 15),Z4700,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1880,(R (R (R Z5511 u26 26) u90 90) u100 100),Z1880,Z1880⟩,⟨(R u113 Z2624 113),Z6248,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3521,Z7124,Z3521,Z3521⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3615,Z7171,(R u65 Z27 65)⟩,⟨(R (R Z914 u90 90) u114 114),(R (R Z4773 u72 72) u96 96),(R (R Z914 u90 90) u114 114),(R (R Z914 u90 90) u114 114)⟩,⟨(R u34 Z1942 34),(R (R (R Z5537 u26 26) u90 90) u96 96),(R u34 Z1942 34),(R u34 Z1942 34)⟩,⟨Z2673,Z6326,Z2673,Z2673⟩⟩,⟨⟨(R u65 Z239 65),Z3854,Z7634,(R u65 Z239 65)⟩,⟨(R u86 Z1051 86),(R Z4877 u72 72),(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨Z2121,(R (R Z5717 u96 96) u102 102),Z2121,Z2121⟩,⟨(R u113 Z2947 113),Z6620,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨Z492,(R Z4220 u102 102),Z7841,Z492⟩,⟨Z1363,Z5177,Z1363,Z1363⟩,⟨Z2327,Z5918,Z2327,Z2327⟩,⟨(R u127 Z3151 127),Z6821,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z704,(R Z4544 u96 96),Z704,Z704⟩,⟨Z1629,Z5291,Z1629,Z1629⟩,⟨(R Z2476 u44 44),Z6124,(R Z2476 u44 44),(R Z2476 u44 44)⟩,⟨(R u127 Z3298 127),Z7005,(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z45 1) 34),Z3658,Z7262,(R u34 (R u1 Z45 1) 34)⟩,⟨Z964,(R (R (R Z4813 u26 26) u72 72) u90 90),Z964,Z964⟩,⟨Z2013,(R (R (R Z5555 u26 26) u90 90) u102 102),Z2013,Z2013⟩,⟨(R u118 (R u113 Z2731 113) 118),Z6438,(R u118 (R u113 Z2731 113) 118),(R u118 (R u113 Z2731 113) 118)⟩⟩,⟨⟨(R u15 Z302 15),Z3882,Z7675,(R u15 Z302 15)⟩,⟨(R (R u86 Z1123 86) u88 88),(R Z5062 u96 96),(R (R u86 Z1123 86) u88 88),(R (R u86 Z1123 86) u88 88)⟩,⟨(R u34 Z2153 34),(R Z5750 u96 96),(R u34 Z2153 34),(R u34 Z2153 34)⟩,⟨(R Z2990 u26 26),Z6698,(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨(R u79 Z555 79),Z4340,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1401,(R (R (R Z5225 u26 26) u90 90) u100 100),Z1401,Z1401⟩,⟨Z2351,Z5986,Z2351,Z2351⟩,⟨(R Z3203 u54 54),Z6855,(R Z3203 u54 54),(R Z3203 u54 54)⟩⟩,⟨⟨Z722,(R Z4600 u102 102),Z722,Z722⟩,⟨Z1774,(R (R (R Z5422 u26 26) u90 90) u102 102),Z1774,Z1774⟩,⟨(R u49 Z2520 49),Z6170,(R u49 Z2520 49),(R u49 Z2520 49)⟩,⟨Z3378,Z7041,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3722,Z7340,(R u65 Z115 65)⟩,⟨(R u24 Z981 24),(R Z4834 u72 72),(R u24 Z981 24),(R u24 Z981 24)⟩,⟨Z2037,(R (R Z5579 u26 26) u90 90),Z2037,Z2037⟩,⟨(R u63 Z2820 63),Z6482,(R u63 Z2820 63),(R u63 Z2820 63)⟩⟩,⟨⟨(R u24 Z365 24),(R (R Z4016 u72 72) u102 102),Z7727,(R u24 Z365 24)⟩,⟨(R u24 Z1189 24),(R (R (R Z5106 u26 26) u90 90) u102 102),(R u24 Z1189 24),(R u24 Z1189 24)⟩,⟨Z2203,(R Z5790 u102 102),Z2203,Z2203⟩,⟨(R u127 Z3049 127),Z6737,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u108 (R u76 Z611 76) 108),(R (R Z4400 u26 26) u90 90),(R u108 (R u76 Z611 76) 108),(R u108 (R u76 Z611 76) 108)⟩,⟨Z1480,(R Z5248 u100 100),Z1480,Z1480⟩,⟨Z2367,Z6032,Z2367,Z2367⟩,⟨(R u63 Z3238 63),Z6893,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u79 Z749 79),Z4656,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u34 Z1822 34),(R (R Z5464 u100 100) u102 102),(R u34 Z1822 34),(R u34 Z1822 34)⟩,⟨(R u49 Z2550 49),Z6210,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3488,Z7107,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R Z167 u12 12),Z3765,Z7458,(R Z167 u12 12)⟩,⟨Z1010,(R (R Z4860 u72 72) u100 100),Z1010,Z1010⟩,⟨(R (R Z2077 u100 100) u102 102),(R Z5615 u100 100),(R (R Z2077 u100 100) u102 102),(R (R Z2077 u100 100) u102 102)⟩,⟨(R Z2880 u54 54),Z6572,(R Z2880 u54 54),(R Z2880 u54 54)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4152 u100 100),Z7799,(R u65 Z441 65)⟩,⟨(R Z1256 u26 26),(R Z5152 u100 100),(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨(R u108 (R u76 Z2278 76) 108),(R Z5810 u102 102),(R u108 (R u76 Z2278 76) 108),(R u108 (R u76 Z2278 76) 108)⟩,⟨Z3099,Z6768,Z3099,Z3099⟩⟩,⟨⟨(R u79 Z660 79),Z4468,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u86 Z1535 86),(R Z5270 u100 100),(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨(R Z2398 u102 102),Z6080,(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨(R u127 Z3261 127),Z6970,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u79 (R u76 Z791 76) 79),Z4716,(R u79 (R u76 Z791 76) 79),(R u79 (R u76 Z791 76) 79)⟩,⟨(R Z1894 u33 33),(R (R Z5518 u26 26) u90 90),(R Z1894 u33 33),(R Z1894 u33 33)⟩,⟨(R u113 Z2635 113),Z6264,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3546,Z7139,Z3546,Z3546⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35014 ok35014)
