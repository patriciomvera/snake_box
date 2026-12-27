import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H4_R1_H1_R1_H3_R1_H1_R1_H4_R1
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
private def s37762 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3195157) (lf 1004423677276291154) (lf 57349)) (node (lf 990878240020267148) (lf 136350381572142) (lf 828753596270444582) (lf 990878240020267148)) (node (lf 1614019) (lf 8265123215508996046876) (lf 1614019) (lf 1614019)) (node (lf 16040927463) (lf 1099000913752653832) (lf 16040927463) (lf 16040927463))) (node (node (lf 1188959098322862084) (lf 3440961) (lf 7453367386077380771848) (lf 1188959098322862084)) (node (lf 30239724199943) (lf 1135024766928781398) (lf 882806686598266936) (lf 30239724199943)) (node (lf 12249052440094292082700) (lf 837769590141796398) (lf 12249052440094292082700) (lf 12249052440094292082700)) (node (lf 16040943823) (lf 122605479493652) (lf 16040943823) (lf 16040943823))) (node (node (lf 13892706443) (lf 3260781) (lf 9002920912068589207564) (lf 13892706443)) (node (lf 3154468879) (lf 7896134284241535614992) (lf 9002920942854914785348) (lf 3154468879)) (node (lf 14430036119) (lf 8265105217603160948794) (lf 14430036119) (lf 14430036119)) (node (lf 16712130791) (lf 105014769614890) (lf 16712130791) (lf 16712130791))) (node (node (lf 14429642887) (lf 963877532842246168) (lf 1098959680724140052) (lf 14429642887)) (node (lf 135801968418983) (lf 963853888913047576) (lf 135801968418983) (lf 135801968418983)) (node (lf 794719) (lf 9298239994716249522262) (lf 794719) (lf 794719)) (node (lf 140754468946164) (lf 134153237332028) (lf 140754468946164) (lf 140754468946164)))) (node (node (node (lf 1335431) (lf 3408159) (lf 1099000919389798492) (lf 1335431)) (node (lf 1269911) (lf 927843788759089210) (lf 909818391442309158) (lf 1269911)) (node (lf 13893165191) (lf 1116987273641312300) (lf 13893165191) (lf 13893165191)) (node (lf 1621361844068098150) (lf 1004410478438940684) (lf 1621361844068098150) (lf 1621361844068098150))) (node (node (lf 1187977) (lf 3359055) (lf 8117513223126915891208) (lf 1187977)) (node (lf 15637880969) (lf 684626312492679184) (lf 990893079265935416) (lf 15637880969)) (node (lf 6510223439) (lf 138546787123246) (lf 6510223439) (lf 6510223439)) (node (lf 140753663541480) (lf 891802892548751396) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 87970662154376) (lf 3506553) (lf 738671709997269012) (lf 87970662154376)) (node (lf 7583834129) (lf 9298167898639304491024) (lf 8560199086184591867974) (lf 7583834129)) (node (lf 67626072629275) (lf 1008923970718318656) (lf 67626072629275) (lf 67626072629275)) (node (lf 13872528070710259515496) (lf 909832140035276850) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 10268893333) (lf 963877533110681628) (lf 828752495416639524) (lf 10268893333)) (node (lf 16711622839) (lf 774704900902060060) (lf 16711622839) (lf 16711622839)) (node (lf 1153045214564941984) (lf 12818571324) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 2105567) (lf 1044942878508122180) (lf 2105567) (lf 2105567)))) (node (node (node (lf 2483200005) (lf 3162411) (lf 630578719991365640) (lf 2483200005)) (node (lf 4362346521) (lf 119857706909760) (lf 1098971775351881770) (lf 4362346521)) (node (lf 7181295691) (lf 8264979109117012951084) (lf 7181295691) (lf 7181295691)) (node (lf 1925227) (lf 1044957718492545036) (lf 1925227) (lf 1925227))) (node (node (lf 11476885643) (lf 3359063) (lf 738667311950757900) (lf 11476885643)) (node (lf 129204227498123) (lf 774698305040252944) (lf 107759387836476) (lf 129204227498123)) (node (lf 102158438002440724053245970) (lf 837769590544482358) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16846315731) (lf 1098968476817285156) (lf 16846315731) (lf 16846315731))) (node (node (lf 14161436819) (lf 3539327) (lf 7305739396888977145876) (lf 14161436819)) (node (lf 133603213631667) (lf 7600833261072361553944) (lf 945866979670638666) (lf 133603213631667)) (node (lf 1810525) (lf 1008919572671791182) (lf 1810525) (lf 1810525)) (node (lf 2056315) (lf 891817741928415288) (lf 2056315) (lf 2056315))) (node (node (lf 6107389979) (lf 927836092177694764) (lf 882795692287361060) (lf 6107389979)) (node (lf 1126004372998078634) (lf 1116978477548290076) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 1990891) (lf 860278797419986952) (lf 1990891) (lf 1990891)) (node (lf 8658067521) (lf 990900782491205702) (lf 8658067521) (lf 8658067521)))) (node (node (node (lf 2617319431) (lf 3522871) (lf 765686710691774472) (lf 2617319431)) (node (lf 417827) (lf 1080977173353726030) (lf 8117450195821876772914) (lf 417827)) (node (lf 6241738821) (lf 9298086849239174463532) (lf 6241738821) (lf 6241738821)) (node (lf 68727060930605) (lf 882786897200971796) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 702640716170477700) (lf 3473761) (lf 1044912086343712780) (lf 702640716170477700)) (node (lf 4094009381) (lf 819734301314039824) (lf 1098993765584617532) (lf 4094009381)) (node (lf 64327672045637) (lf 8855446061760190873654) (lf 64327672045637) (lf 64327672045637)) (node (lf 13724936103172250566740) (lf 945860936248999974) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 86321931657349) (lf 981891930814890000) (lf 8117450179329202356244) (lf 86321931657349)) (node (lf 1098979476094877844) (lf 8855256894083166552088) (lf 1099005860212703312) (lf 1098979476094877844)) (node (lf 68725987057693) (lf 1135024762163740756) (lf 68725987057693) (lf 68725987057693)) (node (lf 2072701) (lf 122608700391484) (lf 2072701) (lf 2072701))) (node (node (lf 51131384569877) (lf 1116999921515298860) (lf 1044925280483409956) (lf 51131384569877)) (node (lf 11658900734477227884572) (lf 1080949679992602652) (lf 11658900734477227884572) (lf 11658900734477227884572)) (node (lf 6778560549) (lf 909832137216704520) (lf 6778560549) (lf 6778560549)) (node (lf 3195139) (lf 1044946177043005514) (lf 3195139) (lf 3195139))))) (node (node (node (node (lf 90119) (lf 3375385) (lf 115461539594322) (lf 90119)) (node (lf 270351) (lf 107214598045750) (lf 91266713354278) (lf 270351)) (node (lf 1613893) (lf 9298167905236374257692) (lf 1613893) (lf 1613893)) (node (lf 16040911047) (lf 860277698176778252) (lf 16040911047) (lf 16040911047))) (node (node (lf 84122371432583) (lf 3178821) (lf 882780301003620360) (lf 84122371432583)) (node (lf 12282290311) (lf 1135026965952036954) (lf 7305793459875714990136) (lf 12282290311)) (node (lf 44535523106831) (lf 1116992771199516718) (lf 44535523106831) (lf 44535523106831)) (node (lf 62129856946281) (lf 1004393987374891044) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 1140957193) (lf 3457393) (lf 76973062357004) (lf 1140957193)) (node (lf 61026049810471) (lf 9150512881256066826256) (lf 107759387934788) (lf 61026049810471)) (node (lf 16711950551) (lf 113255335444544) (lf 16711950551) (lf 16711950551)) (node (lf 16577880247) (lf 1044940128319766570) (lf 16577880247) (lf 16577880247))) (node (node (lf 13745439023113) (lf 1116999920173121560) (lf 990873289130475540) (lf 13745439023113)) (node (lf 9076653869361651826838) (lf 1134990677303263256) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1843423) (lf 9298167939321234718810) (lf 1843423) (lf 1843423)) (node (lf 140754468896988) (lf 1004411581708681284) (lf 140754468896988) (lf 140754468896988)))) (node (node (node (lf 1597579) (lf 3178789) (lf 1099005865245966440) (lf 1597579)) (node (lf 1237135) (lf 963877535123947578) (lf 990883184735125542) (lf 1237135)) (node (lf 1630405) (lf 7600878308063751618604) (lf 1630405) (lf 1630405)) (node (lf 16712016103) (lf 909832137485139980) (lf 16712016103) (lf 16712016103))) (node (node (lf 5033271307) (lf 3539279) (lf 1044909887589253128) (lf 5033271307)) (node (lf 1044936279761125512) (lf 8855121781696298680336) (lf 8560235107285029503032) (lf 1044936279761125512)) (node (lf 53331750412305) (lf 131948912214062) (lf 53331750412305) (lf 53331750412305)) (node (lf 7852679251) (lf 105014366961700) (lf 7852679251) (lf 7852679251))) (node (node (lf 5570207763) (lf 3375485) (lf 7748380189865518874644) (lf 5570207763)) (node (lf 1466419) (lf 6346382606463792283672) (lf 1044943972181082182) (lf 1466419)) (node (lf 104576584825608357357895706) (lf 1008926169741606976) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 13872528070710259417144) (lf 945860937054306354) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 10268876937) (lf 1116999920441557020) (lf 8560118002699601379364) (lf 10268876937)) (node (lf 2039993) (lf 7600833263271384809500) (lf 2039993) (lf 2039993)) (node (lf 942183) (lf 115461539487826) (lf 942183) (lf 942183)) (node (lf 2056415) (lf 107764958199876) (lf 2056415) (lf 2056415)))) (node (node (node (lf 10000343173) (lf 3359023) (lf 6789068426640514777096) (lf 10000343173)) (node (lf 6510092321) (lf 131952334995520) (lf 7748515309948968140842) (lf 6510092321)) (node (lf 129207314800843) (lf 927836086473326636) (lf 129207314800843) (lf 129207314800843)) (node (lf 7181262891) (lf 1098983321835044876) (lf 7181262891) (lf 7181262891))) (node (node (lf 1946296333) (lf 3490135) (lf 765688906493804556) (lf 1946296333)) (node (lf 1053936882281627786) (lf 8264916043329066860560) (lf 1044943972181000252) (lf 1053936882281627786)) (node (lf 120410953375891) (lf 1008906378532094006) (lf 120410953375891) (lf 120410953375891)) (node (lf 2007157) (lf 1004400584578973734) (lf 2007157) (lf 2007157))) (node (node (lf 46730922074131) (lf 734172510832263184) (lf 828743702544842772) (lf 46730922074131)) (node (lf 12416606357) (lf 8264916047727113371672) (lf 9003002010946742485066) (lf 12416606357)) (node (lf 53332555816989) (lf 8855401038958056620110) (lf 53332555816989) (lf 53332555816989)) (node (lf 8389615675) (lf 122607895183416) (lf 8389615675) (lf 8389615675))) (node (node (lf 12550643867) (lf 963877534184423468) (lf 882795694166409252) (lf 12550643867)) (node (lf 35738222026797) (lf 9150404801462079504412) (lf 35738222026797) (lf 35738222026797)) (node (lf 1990819) (lf 1004400582565707784) (lf 1990819) (lf 1990819)) (node (lf 8657969249) (lf 108858899685446) (lf 8657969249) (lf 8657969249)))) (node (node (node (lf 10134560903) (lf 3359035) (lf 801715505831755784) (lf 10134560903)) (node (lf 1466531) (lf 117660831105108) (lf 9002902918560800620594) (lf 1466531)) (node (lf 6241738765) (lf 1080958476085788716) (lf 6241738765) (lf 6241738765)) (node (lf 1957999) (lf 909832138022010900) (lf 1957999) (lf 1957999))) (node (node (lf 774704907479523460) (lf 3162467) (lf 882782498147827724) (lf 774704907479523460)) (node (lf 7315365933) (lf 837748699823554576) (lf 134148204101692) (lf 7315365933)) (node (lf 12544200348022960848916) (lf 9298239977124063477814) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 139104933028069) (lf 1044940128051331110) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 702645114753925252) (lf 1080971122617221136) (lf 891794095449096212) (lf 702645114753925252)) (node (lf 31339772796967) (lf 927825091357048856) (lf 1044950569519480914) (lf 31339772796967)) (node (lf 8389369885) (lf 1080987063388209236) (lf 8389369885) (lf 8389369885)) (node (lf 70926889558077) (lf 12818448444) (lf 70926889558077) (lf 70926889558077))) (node (node (lf 85837127663781805736280076) (lf 102265520603182) (lf 945846088949710884) (lf 85837127663781805736280076)) (node (lf 516155) (lf 8265069172313467502620) (lf 516155) (lf 516155)) (node (lf 16443547845) (lf 945860934235734024) (lf 16443547845) (lf 16443547845)) (node (lf 3293443) (lf 111057922941002) (lf 3293443) (lf 3293443))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3195163) (lf 1099000918718709842) (lf 77978150488493595035746308)) (node (lf 778267) (lf 981891933365026870) (lf 882796791798988838) (lf 778267)) (node (lf 125357547602052) (lf 837764092583591980) (lf 125357547602052) (lf 125357547602052)) (node (lf 15503777959) (lf 1004393985764278284) (lf 15503777959) (lf 15503777959))) (node (node (lf 1122439) (lf 3342661) (lf 909801896888844296) (lf 1122439)) (node (lf 11208532105) (lf 1117015865977405536) (lf 8117450199120411656248) (lf 11208532105)) (node (lf 113813078204559) (lf 1135009369000722478) (lf 113813078204559) (lf 113813078204559)) (node (lf 8657969261) (lf 860288694903832612) (lf 8657969261) (lf 8657969261))) (node (node (lf 82209907356971112272592904) (lf 3228021) (lf 990868891083964428) (lf 82209907356971112272592904)) (node (lf 3154485265) (lf 8043744265628499492880) (lf 945863681135755332) (lf 3154485265)) (node (lf 2040033) (lf 1080977167783411776) (lf 2040033) (lf 2040033)) (node (lf 9150697582724241866934) (lf 860288695843356722) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 31338296188949) (lf 107212853067804) (lf 1098959680724369428) (lf 31338296188949)) (node (lf 66524816023607) (lf 9150548914451132366872) (lf 66524816023607) (lf 66524816023607)) (node (lf 1843297) (lf 9298276037806919712880) (lf 1843297) (lf 1843297)) (node (lf 1007735) (lf 107764957970500) (lf 1007735) (lf 1007735)))) (node (node (node (lf 1089541) (lf 3309861) (lf 134148204101727) (lf 1089541)) (node (lf 1826959) (lf 1080966176089964602) (lf 7231952432688632627242) (lf 1826959)) (node (lf 1630345) (lf 8855256905078282829868) (lf 1630345) (lf 1630345)) (node (lf 16175145189) (lf 105012756348940) (lf 16175145189) (lf 16175145189))) (node (node (lf 5033385995) (lf 3342673) (lf 7231790286609372577804) (lf 5033385995)) (node (lf 32438747504683) (lf 702640711002193936) (lf 1044936275868319800) (lf 32438747504683)) (node (lf 7583965201) (lf 1008926169741606958) (lf 7583965201) (lf 7583965201)) (node (lf 8255332403) (lf 990896932388569124) (lf 8255332403) (lf 8255332403))) (node (node (lf 10134659219) (lf 3506557) (lf 7231889370199221420052) (lf 10134659219)) (node (lf 11289920815357025861650) (lf 7895909108658213191704) (lf 9003002008747719229510) (lf 11289920815357025861650)) (node (lf 121510733373595) (lf 1080987063388209216) (lf 121510733373595) (lf 121510733373595)) (node (lf 17249018101) (lf 105015306715186) (lf 17249018101) (lf 17249018101))) (node (node (lf 6789122479188201341064) (lf 819749701120606252) (lf 891802890870947876) (lf 6789122479188201341064)) (node (lf 67624059232307) (lf 8264916049926136627228) (lf 67624059232307) (lf 67624059232307)) (node (lf 1925349) (lf 860264503768612872) (lf 1925349) (lf 1925349)) (node (lf 2023615) (lf 1098986069003329604) (lf 2023615) (lf 2023615)))) (node (node (node (lf 11074117765) (lf 3195187) (lf 7748299118475156291592) (lf 11074117765)) (node (lf 10805780625) (lf 138549404860480) (lf 945849385739747370) (lf 10805780625)) (node (lf 981897982089117834) (lf 1008900880973955116) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 16846250155) (lf 860278798225293332) (lf 16846250155) (lf 16846250155))) (node (node (lf 86321394720907) (lf 3440987) (lf 801717704855011340) (lf 86321394720907)) (node (lf 3020251173) (lf 819734300642885648) (lf 945866977925742652) (lf 3020251173)) (node (lf 1089990970752647314) (lf 8265069186607118663734) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 68727597867109) (lf 882810541465698342) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 46731190509573) (lf 107212047761424) (lf 909808493555843092) (lf 46731190509573)) (node (lf 16443138197) (lf 837753097467314200) (lf 990907372917112912) (lf 16443138197)) (node (lf 8389369947) (lf 8855446074954330406990) (lf 8389369947) (lf 8389369947)) (node (lf 16980599003) (lf 1044940129259290680) (lf 16980599003) (lf 16980599003))) (node (node (lf 12550627467) (lf 1008900885470511148) (lf 891802893421166628) (lf 12550627467)) (node (lf 68723570860077) (lf 8264979100320919928860) (lf 68723570860077) (lf 68723570860077)) (node (lf 7852597349) (lf 74773166522376) (lf 7852597349) (lf 7852597349)) (node (lf 17249050865) (lf 1099000917913403462) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 13355835527) (lf 3522875) (lf 7231952413996934955016) (lf 13355835527)) (node (lf 10773348923200854310916) (lf 131954482479188) (lf 1044932977064804402) (lf 10773348923200854310916)) (node (lf 5436383245) (lf 8265123224305089069100) (lf 5436383245) (lf 5436383245)) (node (lf 7584210991) (lf 122605479264276) (lf 7584210991) (lf 7584210991))) (node (node (lf 5301739535) (lf 3309923) (lf 882782500026875916) (lf 5301739535)) (node (lf 59927477723149) (lf 79170474868752) (lf 8117459212916736180292) (lf 59927477723149)) (node (lf 65426781003847) (lf 1008908577555349562) (lf 65426781003847) (lf 65426781003847)) (node (lf 1135043461982863588) (lf 1099000915765919782) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 5838921751) (lf 878296495538143256) (lf 8117477200926966628372) (lf 5838921751)) (node (lf 93694038668630720082395158) (lf 1080947480969347096) (lf 1098999263142969436) (lf 93694038668630720082395158)) (node (lf 139103322218653) (lf 8265123247394833252438) (lf 139103322218653) (lf 139103322218653)) (node (lf 68726792364093) (lf 120959097602108) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 121506572230797) (lf 113262784528430) (lf 1044925280752042020) (lf 121506572230797)) (node (lf 1564855) (lf 1008892084881096732) (lf 1564855) (lf 1564855)) (node (lf 1892455) (lf 1044940126038065160) (lf 1892455) (lf 1892455)) (node (lf 3211529) (lf 122609640030288) (lf 3211529) (lf 3211529))))) (node (node (node (node (lf 1335429) (lf 3473693) (lf 120959097733212) (lf 1335429)) (node (lf 1319063) (lf 1116999922186387510) (lf 9002893904764476096550) (lf 1319063)) (node (lf 12027736546106338197510) (lf 963864884029014060) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 13282196226605860044900) (lf 1004403881369075724) (lf 13282196226605860044900) (lf 13282196226605860044900))) (node (node (lf 10268778629) (lf 3260743) (lf 990866690986868744) (lf 10268778629)) (node (lf 15637733513) (lf 1135043458626453624) (lf 891813886658396216) (lf 15637733513)) (node (lf 999912930287337614) (lf 119852807749678) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 140753663541480) (lf 882810541331480612) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 720655664502898824) (lf 3375481) (lf 738671706776043540) (lf 720655664502898824)) (node (lf 7583686673) (lf 8855419019271705673744) (lf 9003002007648207601732) (lf 7583686673)) (node (lf 1794139) (lf 131948912214080) (lf 1794139) (lf 1794139)) (node (lf 70926621122665) (lf 882803389875388466) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 10330428900450345598996) (lf 89620667170844) (lf 765702101975515172) (lf 10330428900450345598996)) (node (lf 1405189058732695606) (lf 8855446045267516456984) (lf 1405189058732695606) (lf 1405189058732695606)) (node (lf 106390194929471084095471648) (lf 122606687084582) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 115457138689183988937637950) (lf 1004418178778546244) (lf 115457138689183988937637950) (lf 115457138689183988937637950)))) (node (node (node (lf 4630585349) (lf 3227943) (lf 6789032397843495747592) (lf 4630585349)) (node (lf 2214830097) (lf 113260637044800) (lf 909820588183748650) (lf 2214830097)) (node (lf 1908873) (lf 7600896322462261133356) (lf 1908873) (lf 1908873)) (node (lf 16712081641) (lf 990868890211549196) (lf 16712081641) (lf 16712081641))) (node (node (lf 11476770955) (lf 3293523) (lf 6272631652368769122316) (lf 11476770955)) (node (lf 90068884478223274941366282) (lf 9150287701274697891856) (lf 107757508788284) (lf 90068884478223274941366282)) (node (lf 50033618231379) (lf 1135030259721961518) (lf 50033618231379) (lf 50033618231379)) (node (lf 16443662547) (lf 105014367191076) (lf 16443662547) (lf 16443662547))) (node (node (lf 12013723795) (lf 3408255) (lf 7453286327881157722132) (lf 12013723795)) (node (lf 12550824083) (lf 774702701878804504) (lf 111057922818122) (lf 12550824083)) (node (lf 8191345281055680184474) (lf 1135039055815114816) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 16712114361) (lf 105015708975160) (lf 16712114361) (lf 16712114361))) (node (node (lf 3959660571) (lf 94562295316515) (lf 1044925280483246116) (lf 3959660571)) (node (lf 94905178124558541550600218) (lf 85766202310684) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1925351) (lf 1004384089891045384) (lf 1925351) (lf 1925351)) (node (lf 2105473) (lf 108864469598278) (lf 2105473) (lf 2105473)))) (node (node (node (lf 13221798021) (lf 3326259) (lf 738665111048454152) (lf 13221798021)) (node (lf 1335331) (lf 963883583041880142) (lf 1098971775352274986) (lf 1335331)) (node (lf 5436432453) (lf 927836086876094508) (lf 5436432453) (lf 5436432453)) (node (lf 7584194667) (lf 860288693830090772) (lf 7584194667) (lf 7584194667))) (node (node (lf 95117487743109) (lf 3318163) (lf 882782497342455820) (lf 95117487743109)) (node (lf 33538124898341) (lf 1008885487811018768) (lf 1098989367538040892) (lf 33538124898341)) (node (lf 51132995624981) (lf 8043744286519220420662) (lf 51132995624981) (lf 51132995624981)) (node (lf 13724936103172250681444) (lf 909832139229970470) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 10182981046450943836164) (lf 107212047908880) (lf 1098959680723976212) (lf 10182981046450943836164)) (node (lf 16443023509) (lf 1116976278525034520) (lf 1044956066809086032) (lf 16443023509)) (node (lf 68725987057749) (lf 981902372551442516) (lf 68725987057749) (lf 68725987057749)) (node (lf 16846250203) (lf 1098983324787834936) (lf 16846250203) (lf 16846250203))) (node (node (lf 33537051025429) (lf 1080958479508570156) (lf 909817291930681380) (lf 33537051025429)) (node (lf 68723839311901) (lf 927827290380304412) (lf 68723839311901) (lf 68723839311901)) (node (lf 7315693637) (lf 1004410478170505224) (lf 7315693637) (lf 7315693637)) (node (lf 17248952545) (lf 945866978798223434) (lf 17248952545) (lf 17248952545)))) (node (node (node (lf 7305658333200028598407) (lf 3326269) (lf 74772159889416) (lf 7305658333200028598407)) (node (lf 15369347237) (lf 1008923975214694486) (lf 990889781804892210) (lf 15369347237)) (node (lf 7315628101) (lf 9298167914032467279916) (lf 7315628101) (lf 7315628101)) (node (lf 110620845065368920025317422) (lf 1044940126843371540) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 5301985295) (lf 3309929) (lf 7748542315054057996300) (lf 5301985295)) (node (lf 11611226252) (lf 1080943082922835984) (lf 7748542345840383574084) (lf 11611226252)) (node (lf 14430134471) (lf 1008908577555513402) (lf 14430134471) (lf 14430134471)) (node (lf 7986896983) (lf 882810541734133802) (lf 7986896983) (lf 7986896983))) (node (node (lf 14429659287) (lf 107212584779800) (lf 945837291111841812) (lf 14429659287)) (node (lf 135802102669491) (lf 7896134288639582126104) (lf 135802102669491) (lf 135802102669491)) (node (lf 1135030266232520860) (lf 8855446079352376918102) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 114852675792886373586534460) (lf 7248273468) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 720662262378037388) (lf 123156241842222) (lf 765703203366191142) (lf 720662262378037388)) (node (lf 565315) (lf 8265105201110486532124) (lf 565315) (lf 565315)) (node (lf 7047274535) (lf 122604674187272) (lf 7047274535) (lf 7047274535)) (node (lf 3326217) (lf 12818677840) (lf 3326217) (lf 3326217)))))) (node (node (node (node (node (lf 90117) (lf 3277077) (lf 1044950575089516626) (lf 90117)) (node (lf 990879889489035404) (lf 136352529055790) (lf 882796790993616934) (lf 990879889489035404)) (node (lf 1630403) (lf 9298140883638609985564) (lf 1630403) (lf 1630403)) (node (lf 16577798375) (lf 860268902083624972) (lf 16577798375) (lf 16577798375))) (node (node (lf 1188963496369373188) (lf 3506497) (lf 882780299124572168) (lf 1188963496369373188)) (node (lf 56628540203047) (lf 1008926176385433690) (lf 909828284765143096) (lf 56628540203047)) (node (lf 12249124504285802430476) (lf 100059853537326) (lf 12249124504285802430476) (lf 12249124504285802430476)) (node (lf 16040911055) (lf 1098983322371915796) (lf 16040911055) (lf 16040911055))) (node (node (lf 13892706439) (lf 3342701) (lf 945832893065330700) (lf 13892706439)) (node (lf 7449468971) (lf 8043708236831480463376) (lf 945863679390908484) (lf 7449468971)) (node (lf 135804116164807) (lf 9150593969139103825978) (lf 135804116164807) (lf 135804116164807)) (node (lf 16712130775) (lf 945860936517435434) (lf 16712130775) (lf 16712130775))) (node (node (lf 14429905047) (lf 981891931351760920) (lf 8117513229723985657876) (lf 14429905047)) (node (lf 7010591510958326464662) (lf 1008889885857841176) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 778331) (lf 9298276023513268551766) (lf 778331) (lf 778331)) (node (lf 1153060609606975708) (lf 134155384815676) (lf 1153060609606975708) (lf 1153060609606975708)))) (node (node (node (lf 1597575) (lf 3440927) (lf 127556167499880) (lf 1597575)) (node (lf 1269903) (lf 927848738104918074) (lf 1044926379995037734) (lf 1269903)) (node (lf 14430036103) (lf 1135001672419229740) (lf 14430036103) (lf 14430036103)) (node (lf 1621361844068098148) (lf 891817738975625228) (lf 1621361844068098148) (lf 1621361844068098148))) (node (node (lf 1253513) (lf 3408207) (lf 9002956938666584981512) (lf 1253513)) (node (lf 101166211170440) (lf 7600743184681767469072) (lf 1044936275599687736) (lf 101166211170440)) (node (lf 7583965263) (lf 113255335444526) (lf 7583965263) (lf 7583965263)) (node (lf 17181843688) (lf 1004411579561197604) (lf 17181843688) (lf 17181843688))) (node (node (lf 1204243) (lf 3539321) (lf 9002749779680795328532) (lf 1204243)) (node (lf 1369155862459154448) (lf 9150666003643397701648) (lf 909835983628353606) (lf 1369155862459154448)) (node (lf 104576584825608357357961290) (lf 1080981565829988416) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 113643749955258445950943288) (lf 1004413779524010034) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 12416393367) (lf 1008895937198424092) (lf 7231952429390097743908) (lf 12416393367)) (node (lf 12416639129) (lf 6715389547731715719196) (lf 12416639129) (lf 12416639129)) (node (lf 843877) (lf 107764958093380) (lf 843877) (lf 843877)) (node (lf 2105535) (lf 1044942872669577284) (lf 2105535) (lf 2105535)))) (node (node (node (lf 4630683653) (lf 3244331) (lf 630578721870413832) (lf 4630683653)) (node (lf 6509830169) (lf 119859854393408) (lf 7305793452179133595690) (lf 6509830169)) (node (lf 5302214667) (lf 8855274919476792344620) (lf 5302214667) (lf 5302214667)) (node (lf 7449976939) (lf 105012756578316) (lf 7449976939) (lf 7449976939))) (node (node (lf 13624369291) (lf 3408215) (lf 9002749775282748817420) (lf 13624369291)) (node (lf 129205167022219) (lf 7600833256674315042832) (lf 1098986069003108412) (lf 129205167022219)) (node (lf 102158438020455122562727954) (lf 9150422830154240180278) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16846315699) (lf 1099000915631702052) (lf 16846315699) (lf 16846315699))) (node (node (lf 7748434236364146507923) (lf 13086752803) (lf 828743700665794580) (lf 7748434236364146507923)) (node (lf 133602945163411) (lf 774702704428941336) (lf 9002956974950468698186) (lf 133602945163411)) (node (lf 53332555817045) (lf 1080977167783460942) (lf 53332555817045) (lf 53332555817045)) (node (lf 8389615731) (lf 1004411580903374904) (lf 8389615731) (lf 8389615731))) (node (node (lf 85232590957988797898440714) (lf 927848737165393964) (lf 7748515306650433257508) (lf 85232590957988797898440714)) (node (lf 1126004372998078618) (lf 819740898383806492) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1925315) (lf 1004393985495842824) (lf 1925315) (lf 1925315)) (node (lf 8658034801) (lf 1044943978019749958) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 4764803079) (lf 3211577) (lf 9002776794681489833992) (lf 4764803079)) (node (lf 1351843) (lf 1117005970372755534) (lf 8560172053591711318066) (lf 1351843)) (node (lf 7315480645) (lf 963864884029325356) (lf 7315480645) (lf 7315480645)) (node (lf 7584194605) (lf 1004410478975811604) (lf 7584194605) (lf 7584194605))) (node (node (lf 774698310208405636) (lf 3490145) (lf 76973062193164) (lf 774698310208405636)) (node (lf 3020201997) (lf 8264961079325340647440) (lf 120953527566396) (lf 3020201997)) (node (lf 51132995510293) (lf 9150593966940080570422) (lf 51132995510293) (lf 51132995510293)) (node (lf 139104933028083) (lf 1004418176765280294) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 10537345173) (lf 1008895936393117712) (lf 8560172037099036901396) (lf 10537345173)) (node (lf 134152365310100) (lf 837753097870065688) (lf 134148204101712) (lf 134152365310100)) (node (lf 8389369941) (lf 1008926169741606996) (lf 8389369941) (lf 8389369941)) (node (lf 68727732084845) (lf 108864469516348) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 51131384569869) (lf 1135001675037114412) (lf 90167201890340) (lf 51131384569869)) (node (lf 11658900736126696652828) (lf 1116978477548437532) (lf 11658900736126696652828) (lf 11658900736126696652828)) (node (lf 16443580645) (lf 1004413776705437704) (lf 16443580645) (lf 16443580645)) (node (lf 3219847) (lf 1044946171204460618) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 155655) (lf 3408153) (lf 115455969452114) (lf 155655)) (node (lf 778273) (lf 927848737836482614) (lf 1098969576328626214) (lf 778273)) (node (lf 6778691653) (lf 9150666010240467468316) (lf 6778691653) (lf 6778691653)) (node (lf 16040911015) (lf 738667311078342668) (lf 16040911015) (lf 16040911015))) (node (node (lf 9731907719) (lf 3195205) (lf 9002893888271801679880) (lf 9731907719)) (node (lf 15503646887) (lf 1080987066810892384) (lf 7453367412465659838520) (lf 15503646887)) (node (lf 100949364644900102929465358) (lf 102258876825646) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 70926084186217) (lf 860280998322323492) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 44531361882121) (lf 3482023) (lf 1098955282677628940) (lf 44531361882121)) (node (lf 61026049777679) (lf 963849490866536464) (lf 1098986069003206724) (lf 61026049777679)) (node (lf 15101255833) (lf 963883575726948416) (lf 15101255833) (lf 15101255833)) (node (lf 16577781975) (lf 105014769844266) (lf 16577781975) (lf 16577781975))) (node (node (lf 31337759301653) (lf 1135014318682636312) (lf 9003001981259928535060) (lf 31337759301653)) (node (lf 9076653868811560468630) (lf 8043744270026546003992) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1827035) (lf 9298239996915272777818) (lf 1827035) (lf 1827035)) (node (lf 1056891) (lf 909834889686761540) (lf 1056891) (lf 1056891)))) (node (node (node (lf 1335443) (lf 3195173) (lf 1099005860212703327) (lf 1335443)) (node (lf 1564823) (lf 981886984287633466) (lf 801734196187250730) (lf 1564823)) (node (lf 15637995717) (lf 819749695819005996) (lf 15637995717) (lf 15637995717)) (node (lf 16712016103) (lf 909804096918732812) (lf 16712016103) (lf 16712016103))) (node (node (lf 2885804043) (lf 3178833) (lf 1098953083654602760) (lf 2885804043)) (node (lf 127555698213000) (lf 9150269686876188377104) (lf 945857084065988664) (lf 127555698213000)) (node (lf 62127843434513) (lf 136347495596078) (lf 62127843434513) (lf 62127843434513)) (node (lf 7852679219) (lf 122606553006116) (lf 7852679219) (lf 7852679219))) (node (node (lf 5570224147) (lf 3391869) (lf 747678909252026388) (lf 5570224147)) (node (lf 11289668611578869858322) (lf 702645107840745496) (lf 108858899562566) (lf 11289668611578869858322)) (node (lf 121510733439179) (lf 1080983764853276736) (lf 121510733439179) (lf 121510733439179)) (node (lf 13872528070710125199416) (lf 1004418177570586674) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 12416393365) (lf 1135014318951071772) (lf 828752498637864996) (lf 12416393365)) (node (lf 1531963) (lf 774704903452196892) (lf 1531963) (lf 1531963)) (node (lf 942187) (lf 120959097626716) (lf 942187) (lf 942187)) (node (lf 2056383) (lf 107759388057668) (lf 2056383) (lf 2056383)))) (node (node (node (lf 11074084997) (lf 3522863) (lf 666607515668217864) (lf 11074084997)) (node (lf 10805813401) (lf 131954482479168) (lf 8117450191423830261802) (lf 10805813401)) (node (lf 120410416439435) (lf 94563637657644) (lf 120410416439435) (lf 120410416439435)) (node (lf 16040943819) (lf 1098955282677751820) (lf 16040943819) (lf 16040943819))) (node (node (lf 3020038157) (lf 3539287) (lf 7231889365801174908940) (lf 3020038157)) (node (lf 8633913990596238000266) (lf 8855211853688846254096) (lf 108858899480636) (lf 8633913990596238000266)) (node (lf 1089990970954113218) (lf 1080963973643763766) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 68727597867123) (lf 860288695038050342) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 15944596496389) (lf 878287698908119056) (lf 9002839851673342902292) (lf 15944596496389)) (node (lf 16443187379) (lf 8855211858086892765208) (lf 1044946171472969802) (lf 16443187379)) (node (lf 6241869909) (lf 9150548944137946316878) (lf 6241869909) (lf 6241869909)) (node (lf 8255135803) (lf 945860937456959544) (lf 8255135803) (lf 8255135803))) (node (node (lf 14698127515) (lf 981879287706239020) (lf 9002893903664964468772) (lf 14698127515)) (node (lf 35738222026781) (lf 837755296893321244) (lf 35738222026781) (lf 35738222026781)) (node (lf 8929278100447367282850) (lf 860288693024784392) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 8657969217) (lf 122608834936902) (lf 8657969217) (lf 8657969217)))) (node (node (node (lf 11208302727) (lf 3391803) (lf 7748434226463977652232) (lf 11208302727)) (node (lf 1351717) (lf 119859854393428) (lf 909824986633027634) (lf 1351717)) (node (lf 7315480589) (lf 1135001672419541036) (lf 7315480589) (lf 7315480589)) (node (lf 7584211051) (lf 909808494965243924) (lf 7584211051) (lf 7584211051))) (node (node (lf 1171471) (lf 3195235) (lf 7748515293456293724172) (lf 1171471)) (node (lf 7315234829) (lf 8855274904083629555728) (lf 7453376426261984362564) (lf 7315234829)) (node (lf 12544308438262509879316) (lf 927843783054721082) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 16980582645) (lf 105014501408806) (lf 16980582645) (lf 16980582645))) (node (node (lf 1237015) (lf 1116982327450206224) (lf 9002902902068126203924) (lf 1237015)) (node (lf 65424767508531) (lf 83568521379864) (lf 1098993765584830546) (lf 65424767508531)) (node (lf 139103322218715) (lf 1117015860944044116) (lf 139103322218715) (lf 139103322218715)) (node (lf 68727329366109) (lf 6375997500) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 85837127663780156267462668) (lf 107214866432046) (lf 9002956954059747770404) (lf 85837127663780156267462668)) (node (lf 516151) (lf 8855364982673246896156) (lf 516151) (lf 516151)) (node (lf 16443547813) (lf 1004418174752014344) (lf 16443547813) (lf 16443547813)) (node (lf 3326211) (lf 122609103372362) (lf 3326211) (lf 3326211))))) (node (node (node (node (lf 1106053) (lf 3375389) (lf 1044956072647655516) (lf 1106053)) (node (lf 778263) (lf 1008906383028650038) (lf 7748515307749944885286) (lf 778263)) (node (lf 1630279) (lf 94562295332908) (lf 1630279) (lf 1630279)) (node (lf 9076870068535266164902) (lf 860280996711710732) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 84122371432581) (lf 3162439) (lf 8560199052099731406856) (lf 84122371432581)) (node (lf 15637733541) (lf 1135030264486920288) (lf 8560172056890246201400) (lf 15637733541)) (node (lf 131405532717199) (lf 113254932676654) (lf 131405532717199) (lf 131405532717199)) (node (lf 7584194641) (lf 1004403882979688484) (lf 7584194641) (lf 7584194641))) (node (node (lf 79724190736521) (lf 3277173) (lf 1044912086612508684) (lf 79724190736521)) (node (lf 7583686701) (lf 8265105194513416765456) (lf 9002956971651933814852) (lf 7583686701)) (node (lf 1843353) (lf 1117005965339246656) (lf 1843353) (lf 1843353)) (node (lf 2039929) (lf 1004403883919212594) (lf 2039929) (lf 2039929))) (node (node (lf 31337759285257) (lf 878301993364799516) (lf 747687702123823140) (lf 31337759285257)) (node (lf 66524279136281) (lf 9298122867041077215256) (lf 66524279136281) (lf 66524279136281)) (node (lf 12987084341976450695248) (lf 105012756471820) (lf 12987084341976450695248) (lf 12987084341976450695248)) (node (lf 1007711) (lf 122608700489796) (lf 1007711) (lf 1007711)))) (node (node (node (lf 872488965) (lf 3326245) (lf 134155384815724) (lf 872488965)) (node (lf 8191210140627507527822) (lf 1080971125435793466) (lf 828755797172748330) (lf 8191210140627507527822)) (node (lf 15637995657) (lf 9150404810258172526636) (lf 15637995657) (lf 15637995657)) (node (lf 16712016101) (lf 122604942393356) (lf 16712016101) (lf 16712016101))) (node (node (lf 5033517067) (lf 3162451) (lf 666609716033650700) (lf 5033517067)) (node (lf 58827831894059) (lf 702640712344371216) (lf 1098979471933669432) (lf 58827831894059)) (node (lf 62128917192721) (lf 1135026961187029038) (lf 62128917192721) (lf 62128917192721)) (node (lf 7718199347) (lf 1004423674189283364) (lf 7718199347) (lf 7718199347))) (node (node (lf 10403094675) (lf 3539325) (lf 7453250299084138692628) (lf 10403094675)) (node (lf 12550856883) (lf 8264843990133075312664) (lf 945866977925791818) (lf 12550856883)) (node (lf 138003542139035) (lf 1117015860944044096) (lf 138003542139035) (lf 138003542139035)) (node (lf 141303956283577) (lf 97863783407666) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 1269787) (lf 878301994438541356) (lf 909817289648865316) (lf 1269787)) (node (lf 33539064422427) (lf 8855211860285916020764) (lf 33539064422427) (lf 33539064422427)) (node (lf 1990885) (lf 630578720997998600) (lf 1990885) (lf 1990885)) (node (lf 1958111) (lf 1099000917779185732) (lf 1958111) (lf 1958111)))) (node (node (node (lf 13221601413) (lf 3227955) (lf 666607518889443336) (lf 13221601413)) (node (lf 15100813465) (lf 138551552344128) (lf 1044928579018293290) (lf 15100813465)) (node (lf 1053955576127045770) (lf 1080958476085624876) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 15772246187) (lf 1004393986301149204) (lf 15772246187) (lf 15772246187))) (node (node (lf 95117487743115) (lf 3473755) (lf 7231952416195958210572) (lf 95117487743115)) (node (lf 4094009387) (lf 79169132544016) (lf 990902974870536252) (lf 4094009387)) (node (lf 8929206034056095482002) (lf 1008906378532257846) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 68727597867093) (lf 1004410480183771174) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 10182728842672787832836) (lf 878301992559493136) (lf 81369229656084) (lf 10182728842672787832836)) (node (lf 12416491669) (lf 83567179055128) (lf 1044950569250865232) (lf 12416491669)) (node (lf 6241869853) (lf 9150593980134220103758) (lf 6241869853) (lf 6241869853)) (node (lf 16980598971) (lf 105015709368376) (lf 16980598971) (lf 16980598971))) (node (node (lf 14698111115) (lf 1008900880973979692) (lf 909817290051633188) (lf 14698111115)) (node (lf 68723570860061) (lf 8855274910680699322396) (lf 68723570860061) (lf 68723570860061)) (node (lf 7047258181) (lf 122604673794056) (lf 7047258181) (lf 7047258181)) (node (lf 17249050849) (lf 111063492853834) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 11208417415) (lf 3178813) (lf 828737103596027912) (lf 11208417415)) (node (lf 1315106069256880132) (lf 136352529055828) (lf 97863783284786) (lf 1315106069256880132)) (node (lf 7315628113) (lf 8855419034664868462636) (lf 7315628113) (lf 7315628113)) (node (lf 7449960527) (lf 945860935041040404) (lf 7449960527) (lf 7449960527))) (node (node (lf 3154239499) (lf 3342691) (lf 9002893890470824935436) (lf 3154239499)) (node (lf 95119232770189) (lf 963849490866372624) (lf 891820485607211076) (lf 95119232770189)) (node (lf 47834326425623) (lf 1080966172667019322) (lf 47834326425623) (lf 47834326425623)) (node (lf 2023543) (lf 860285396771553322) (lf 2023543) (lf 2023543))) (node (node (lf 10268893331) (lf 107212584632344) (lf 8560199058696801173524) (lf 10268893331)) (node (lf 93696104730989123407855638) (lf 1116976278525181976) (lf 1099005860212736104) (lf 93696104730989123407855638)) (node (lf 138553499295962) (lf 8855419057754612645974) (lf 138553499295962) (lf 138553499295962)) (node (lf 114852675792889672658419804) (lf 122610311200828) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 88521223348365) (lf 13086916654) (lf 9003056033251550101540) (lf 88521223348365)) (node (lf 4362575929) (lf 1080949679992766492) (lf 4362575929) (lf 4362575929)) (node (lf 7449944167) (lf 1044909887320743944) (lf 7449944167) (lf 7449944167)) (node (lf 3227913) (lf 120959097602128) (lf 3227913) (lf 3227913))))) (node (node (node (node (lf 1597573) (lf 3490077) (lf 120953527591004) (lf 1597573)) (node (lf 1319055) (lf 1135014320695902262) (lf 891803991053746214) (lf 1319055)) (node (lf 12027736550504384708614) (lf 981879282806931500) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 13282196226605860044900) (lf 882782497342480396) (lf 13282196226605860044900) (lf 13282196226605860044900))) (node (node (lf 1122437) (lf 3293511) (lf 1044909887320621064) (lf 1122437)) (node (lf 12416491657) (lf 6346364587667236257808) (lf 909828285167910968) (lf 12416491657)) (node (lf 1071978770998050958) (lf 123151745286190) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 140753663541480) (lf 882795693293994020) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 79724123619464) (lf 3408249) (lf 7231862348601457147924) (lf 79724123619464)) (node (lf 4362444817) (lf 9150566924451595370512) (lf 1044942872938086468) (lf 4362444817)) (node (lf 51133398278219) (lf 136347495596096) (lf 51133398278219) (lf 51133398278219)) (node (lf 70926621122617) (lf 1004410480989077554) (lf 70926621122617) (lf 70926621122617))) (node (node (lf 10330428896601853558792) (lf 107212853215260) (lf 765702103854563364) (lf 10330428896601853558792)) (node (lf 1405189058732695576) (lf 9150593950447406153752) (lf 1405189058732695576) (lf 1405189058732695576)) (node (lf 12987084341976450596896) (lf 105014501302310) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 2105595) (lf 990899682979577924) (lf 2105595) (lf 2105595)))) (node (node (node (lf 1409392645) (lf 3260711) (lf 630578718649188360) (lf 1409392645)) (node (lf 4362346525) (lf 113262784528448) (lf 93463857561642) (lf 4362346525)) (node (lf 127556637982856) (lf 837764094328520748) (lf 127556637982856) (lf 127556637982856)) (node (lf 16712081641) (lf 1004423672578670604) (lf 16712081641) (lf 16712081641))) (node (node (lf 13624254603) (lf 3342675) (lf 738667308729532428) (lf 13624254603)) (node (lf 90068884532266470469812234) (lf 774698303832293392) (lf 945863679390810172) (lf 90068884532266470469812234)) (node (lf 63227757764691) (lf 1117024657037197358) (lf 63227757764691) (lf 63227757764691)) (node (lf 16443662515) (lf 90167202013220) (lf 16443662515) (lf 16443662515))) (node (node (lf 14161207443) (lf 3441023) (lf 9002812830075578630164) (lf 14161207443)) (node (lf 16308986035) (lf 6715389545532692463640) (lf 1098989367538090058) (lf 16308986035)) (node (lf 9224371956933029675162) (lf 1135043453861691456) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 17249018089) (lf 122607895019576) (lf 17249018089) (lf 17249018089))) (node (node (lf 6107144219) (lf 94568939257900) (lf 90167201726500) (lf 6107144219)) (node (lf 102816351084699) (lf 85767544487964) (lf 102816351084699) (lf 102816351084699)) (node (lf 1990887) (lf 860277697908342792) (lf 1990887) (lf 1990887)) (node (lf 8658067577) (lf 122608834707526) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 1105927) (lf 3359031) (lf 738665112927502344) (lf 1105927)) (node (lf 303139) (lf 981897981551394894) (lf 9002839868166017318962) (lf 303139)) (node (lf 6241787979) (lf 8265069181109560524844) (lf 6241787979) (lf 6241787979)) (node (lf 8389501035) (lf 1004403881905946644) (lf 8389501035) (lf 8389501035))) (node (node (lf 95118293082253) (lf 3375457) (lf 909804095509331980) (lf 95118293082253)) (node (lf 24741897609229) (lf 1080943082922688528) (lf 127550328799292) (lf 24741897609229)) (node (lf 64327135158341) (lf 8265105215404137693238) (lf 64327135158341) (lf 64327135158341)) (node (lf 13724936103172250681428) (lf 1004413778718703654) (lf 13724936103172250681428) (lf 13724936103172250681428))) (node (node (lf 86321931657363) (lf 927848735286345744) (lf 7453367392674450538516) (lf 86321931657363)) (node (lf 101167016476820) (lf 6863008534118911098904) (lf 120953527566416) (lf 101167016476820)) (node (lf 53332555767837) (lf 1008923970718318676) (lf 53332555767837) (lf 53332555767837)) (node (lf 16846250171) (lf 1099000916973879352) (lf 16846250171) (lf 16846250171))) (node (node (lf 33537319477269) (lf 1080958476085649452) (lf 9002920925262728740900) (lf 33537319477269)) (node (lf 68723570745373) (lf 85767544635420) (lf 68723570745373) (lf 68723570745373)) (node (lf 7315693605) (lf 891817738707189768) (lf 7315693605) (lf 7315693605)) (node (lf 1157563659344281824) (lf 1004418179181199434) (lf 1157563659344281824) (lf 1157563659344281824)))) (node (node (node (lf 1122313) (lf 3350935) (lf 1044909887320457224) (lf 1122313)) (node (lf 1351813) (lf 1008923977362178134) (lf 1044932977333436466) (lf 1351813)) (node (lf 6241689613) (lf 9150666019036560490540) (lf 6241689613) (lf 6241689613)) (node (lf 16175194347) (lf 1044916484390510612) (lf 16175194347) (lf 16175194347))) (node (node (lf 9731956875) (lf 3342697) (lf 8117477196528920117260) (lf 9731956875)) (node (lf 95119165653132) (lf 1116971880478670864) (lf 8117477227315245695044) (lf 95119165653132)) (node (lf 16577650899) (lf 1080966172667183162) (lf 16577650899) (lf 16577650899)) (node (lf 7986798679) (lf 882798991828877354) (lf 7986798679) (lf 7986798679))) (node (node (lf 12282159251) (lf 927848735823216664) (lf 990873288056635412) (lf 12282159251)) (node (lf 101717107859607) (lf 8043708241229526974488) (lf 101717107859607) (lf 101717107859607)) (node (lf 138553297944732) (lf 9150593984532266614870) (lf 138553297944732) (lf 138553297944732)) (node (lf 139105067245789) (lf 12818677820) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 8117288054694580748428) (lf 123158389325870) (lf 7231925408891845099558) (lf 8117288054694580748428)) (node (lf 581699) (lf 8855401011470265925660) (lf 581699) (lf 581699)) (node (lf 7449927751) (lf 1098953083654234120) (lf 7449927751) (lf 7449927751)) (node (lf 3293453) (lf 14966161488) (lf 3293453) (lf 3293453)))))) (node (node (node (node (node (lf 155653) (lf 3293461) (lf 1044950569250971730) (lf 155653)) (node (lf 270363) (lf 138549404860462) (lf 891803990382575654) (lf 270363)) (node (lf 1663171) (lf 8855446047466539712540) (lf 1663171) (lf 1663171)) (node (lf 15638257863) (lf 666609717040283660) (lf 15638257863) (lf 15638257863))) (node (node (lf 1188963496839159814) (lf 3522881) (lf 7748515291257270468616) (lf 1188963496839159814)) (node (lf 10847144907794593103878) (lf 1080983770423492698) (lf 101160438956088) (lf 10847144907794593103878)) (node (lf 1695823) (lf 100061195714606) (lf 1695823) (lf 1695823)) (node (lf 1080995317913796814) (lf 1099000914557960212) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 927820697673220230) (lf 3211631) (lf 990868890010124300) (lf 927820697673220230)) (node (lf 3154436111) (lf 8265069165716397735952) (lf 990899676335702084) (lf 3154436111)) (node (lf 9076798001593970114710) (lf 9298167921729048674362) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16712130743) (lf 990896932791222314) (lf 16712130743) (lf 16712130743))) (node (node (lf 7896026202252887867526) (lf 1008895936929988632) (lf 9002956945263654748180) (lf 7896026202252887867526)) (node (lf 9076653869361651925158) (lf 1080947480969510936) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 778327) (lf 8855446081551400173658) (lf 778327) (lf 778327)) (node (lf 140754468946140) (lf 891820491177246788) (lf 140754468946140) (lf 140754468946140)))) (node (node (node (lf 1204363) (lf 3490079) (lf 127550597431391) (lf 1204363)) (node (lf 1564827) (lf 102265520816186) (lf 91266713518118) (lf 1564827)) (node (lf 127008023109831) (lf 6863008545114027376684) (lf 127008023109831) (lf 127008023109831)) (node (lf 16175145191) (lf 891789698409218060) (lf 16175145191) (lf 16175145191))) (node (node (lf 1138699) (lf 3457359) (lf 990866692060708872) (lf 1138699)) (node (lf 127555698213028) (lf 684626313834856464) (lf 101162318168120) (lf 127555698213028)) (node (lf 5436465169) (lf 1117005965339246638) (lf 5436465169) (lf 5436465169)) (node (lf 1990771) (lf 909832139095752740) (lf 1990771) (lf 1990771))) (node (node (lf 1812111379) (lf 3187075) (lf 747678906030800916) (lf 1812111379)) (node (lf 1369155863667130384) (lf 9298239956233342550032) (lf 945864778902536262) (lf 1369155863667130384)) (node (lf 104575551798932480008470554) (lf 1117010363385823296) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 13872528070710259515448) (lf 105015306485810) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 10805780629) (lf 1008913529384468508) (lf 828752496758816804) (lf 10805780629)) (node (lf 16711622839) (lf 6862963500321660567580) (lf 16711622839) (lf 16711622839)) (node (lf 942181) (lf 122608834625599) (lf 942181) (lf 942181)) (node (lf 2056439) (lf 1044957722250641476) (lf 2056439) (lf 2056439)))) (node (node (node (lf 4630814725) (lf 3260715) (lf 9002641686692668473352) (lf 4630814725)) (node (lf 4362346513) (lf 123156241842240) (lf 7453367404769078444074) (lf 4362346513)) (node (lf 58829174300683) (lf 9150422824656682041388) (lf 58829174300683) (lf 58829174300683)) (node (lf 7315742795) (lf 76973062479884) (lf 7315742795) (lf 7315742795))) (node (node (lf 13624500363) (lf 3424599) (lf 7231871351402665394188) (lf 13624500363)) (node (lf 837764100167843978) (lf 774698306382430224) (lf 909835981346619452) (lf 837764100167843978)) (node (lf 102158438020456222074355730) (lf 927841584031465526) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 16309182643) (lf 860280998456541222) (lf 16309182643) (lf 16309182643))) (node (node (lf 1220629) (lf 13086916643) (lf 7748461254658811691028) (lf 1220629)) (node (lf 8929061901273685835922) (lf 7895981166252251250712) (lf 8560280153176907939914) (lf 8929061901273685835922)) (node (lf 6510321755) (lf 8043744299713359953998) (lf 6510321755) (lf 6510321755)) (node (lf 8389615723) (lf 909832140437930040) (lf 8389615723) (lf 8389615723))) (node (node (lf 10537361555) (lf 94568939421740) (lf 8117450188125295378468) (lf 10537361555)) (node (lf 1126004372998013082) (lf 7896026204447548293148) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 1925283) (lf 860280996443275272) (lf 1925283) (lf 1925283)) (node (lf 8658034785) (lf 1044943972181205062) (lf 8658034785) (lf 8658034785)))) (node (node (node (lf 4765048839) (lf 3277113) (lf 801715504489578504) (lf 4765048839)) (node (lf 1368227) (lf 1135020368882270286) (lf 882803390747803698) (lf 1368227)) (node (lf 5033730061) (lf 981879282807242796) (lf 5033730061) (lf 5033730061)) (node (lf 8389500973) (lf 891817739512496148) (lf 8389500973) (lf 8389500973))) (node (node (lf 774704907479523466) (lf 3514795) (lf 7305793435686459179020) (lf 774704907479523466)) (node (lf 7315234853) (lf 8855256889685120040976) (lf 127550597431356) (lf 7315234853)) (node (lf 64327672045589) (lf 9298167919530025418806) (lf 64327672045589) (lf 64327672045589)) (node (lf 16712114419) (lf 990896932522786854) (lf 16712114419) (lf 16712114419))) (node (node (lf 10268876933) (lf 1008913528579162128) (lf 882786898073387028) (lf 10268876933)) (node (lf 134152767963284) (lf 837753099212242968) (lf 990907373990936658) (lf 134152767963284)) (node (lf 6241820701) (lf 1080983764853276756) (lf 6241820701) (lf 6241820701)) (node (lf 68727732084797) (lf 122608834625596) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 85837127537679366701088780) (lf 1135014320024813612) (lf 1098968476817162276) (lf 85837127537679366701088780)) (node (lf 1564735) (lf 1134992876326354972) (lf 1564735) (lf 1564735)) (node (lf 15638241477) (lf 105012487913480) (lf 15638241477) (lf 15638241477)) (node (lf 3260675) (lf 1044957722653294666) (lf 3260675) (lf 3260675))))) (node (node (node (node (lf 155659) (lf 3424537) (lf 122609640243282) (lf 155659)) (node (lf 221207) (lf 107214598209590) (lf 7305793449980110340134) (lf 221207)) (node (lf 5704818693) (lf 9298239962830412316700) (lf 5704818693) (lf 5704818693)) (node (lf 16577781959) (lf 1004392886252634124) (lf 16577781959) (lf 16577781959))) (node (node (lf 9731907719) (lf 3260741) (lf 891787498379329544) (lf 9731907719)) (node (lf 1035927981061849222) (lf 1080987068958376032) (lf 882806687403638840) (lf 1035927981061849222)) (node (lf 100949364644900102929432590) (lf 102260219002926) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 62129722695761) (lf 860285396368900132) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 5435957261) (lf 3539313) (lf 8117513225325939146764) (lf 5435957261)) (node (lf 91277957943849737030778894) (lf 1008885487811330064) (lf 8117513256112264724548) (lf 91277957943849737030778894)) (node (lf 2040023) (lf 981897974504865856) (lf 2040023) (lf 2040023)) (node (lf 16577781943) (lf 122606955888682) (lf 16577781943) (lf 16577781943))) (node (node (lf 31337759301641) (lf 774708756574732316) (lf 1044916484659019796) (lf 31337759301641)) (node (lf 1515577) (lf 8265105198911463276568) (lf 1515577) (lf 1515577)) (node (lf 1827031) (lf 9150666047623862812768) (lf 1827031) (lf 1827031)) (node (lf 1056887) (lf 909834883244310596) (lf 1056887) (lf 1056887)))) (node (node (node (lf 1597587) (lf 3227941) (lf 1099005867393450088) (lf 1597587)) (node (lf 1826967) (lf 1008908582051905594) (lf 801734199408476202) (lf 1826967)) (node (lf 13356277897) (lf 8043600165833586163756) (lf 13356277897) (lf 13356277897)) (node (lf 1908967) (lf 1004413776973873164) (lf 1908967) (lf 1908967))) (node (node (lf 5033287691) (lf 3211601) (lf 6051198665889813790732) (lf 5033287691)) (node (lf 127555698196616) (lf 6346382602065745772560) (lf 9002956965054864048184) (lf 127555698196616)) (node (lf 7584096337) (lf 138546787287086) (lf 7584096337) (lf 7584096337)) (node (lf 7986896947) (lf 945860936114782244) (lf 7986896947) (lf 7986896947))) (node (node (lf 5570256915) (lf 3416479) (lf 9002758786880050085908) (lf 5570256915)) (node (lf 11289920815357227327522) (lf 6715317487938654404632) (lf 1098987168514834502) (lf 11289920815357227327522)) (node (lf 121510733439131) (lf 1117012562409111616) (lf 121510733439131) (lf 121510733439131)) (node (lf 136905775554745) (lf 990896933328093234) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 12416458905) (lf 94568939110444) (lf 9002839860469435924516) (lf 12416458905)) (node (lf 33539064487979) (lf 7895981168451274506268) (lf 33539064487979) (lf 33539064487979)) (node (lf 106994141370981130044981282) (lf 127556167467103) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 2023663) (lf 122608700719172) (lf 2023663) (lf 2023663)))) (node (node (node (lf 13221568645) (lf 3244337) (lf 7231790284410349322248) (lf 13221568645)) (node (lf 10805813393) (lf 136350381572160) (lf 8560172049193664806954) (lf 10805813393)) (node (lf 129206509461643) (lf 963864884029161516) (lf 129206509461643) (lf 129206509461643)) (node (lf 16040943787) (lf 860277698713649172) (lf 16040943787) (lf 16040943787))) (node (node (lf 3020136461) (lf 3359067) (lf 765688907835981836) (lf 3020136461)) (node (lf 1053944578863022218) (lf 9150359758868735950864) (lf 1098987168514752572) (lf 1053944578863022218)) (node (lf 981902380672499858) (lf 1135007169977516086) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 66528306159701) (lf 1004403883113906214) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 46731190542357) (lf 774708755769425936) (lf 882786895388966932) (lf 46731190542357)) (node (lf 12013838485) (lf 9150359763266782461976) (lf 9003056054142271029322) (lf 12013838485)) (node (lf 68725718605909) (lf 9298122896727891165262) (lf 68725718605909) (lf 68725718605909)) (node (lf 16980599027) (lf 1004418177973239864) (lf 16980599027) (lf 16980599027))) (node (node (lf 12550627475) (lf 981891932693938220) (lf 891802891542118436) (lf 12550627475)) (node (lf 68723839311931) (lf 837755298235498524) (lf 68723839311931) (lf 68723839311931)) (node (lf 1876069) (lf 1004403881100640264) (lf 1876069) (lf 1876069)) (node (lf 8657838145) (lf 1098987173548294214) (lf 8657838145) (lf 8657838145)))) (node (node (node (lf 13355786375) (lf 3440955) (lf 801715507710803976) (lf 13355786375)) (node (lf 1315075282931302404) (lf 123156241842260) (lf 945853783786258482) (lf 1315075282931302404)) (node (lf 6241787973) (lf 8265105209906579554348) (lf 6241787973) (lf 6241787973)) (node (lf 7584211047) (lf 1004413777510744084) (lf 7584211047) (lf 7584211047))) (node (node (lf 1140973579) (lf 3228003) (lf 8117450174931155845132) (lf 1140973579)) (node (lf 59927477723173) (lf 9150422809263519252496) (lf 891820483728162884) (lf 59927477723173)) (node (lf 12544308438262509764628) (lf 102260219052090) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 16712114405) (lf 122606687453222) (lf 16712114405) (lf 16712114405))) (node (node (lf 3691192343) (lf 1116999919636250640) (lf 909808493958610964) (lf 3691192343)) (node (lf 31339772698647) (lf 963853888912883736) (lf 1044956067077619804) (lf 31339772698647)) (node (lf 123709890977949) (lf 1117024657037197396) (lf 123709890977949) (lf 123709890977949)) (node (lf 68727329366077) (lf 115461539381308) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 85837127663781805736230924) (lf 10939269166) (lf 990882085223497764) (lf 85837127663781805736230924)) (node (lf 516143) (lf 963856087936303132) (lf 516143) (lf 516143)) (node (lf 15369543845) (lf 990896930509520904) (lf 15369543845) (lf 15369543845)) (node (lf 3350935) (lf 1099000918181838922) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1138821) (lf 3391773) (lf 1044956066809110620) (lf 1138821)) (node (lf 86441664369572614215221262) (lf 1008913531129298998) (lf 8560172046994641551398) (lf 86441664369572614215221262)) (node (lf 12027736550504854511682) (lf 927836086473179180) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 1908841) (lf 860285394758287372) (lf 1908841) (lf 1908841))) (node (node (lf 9731907717) (lf 3211591) (lf 909801898767892488) (lf 9731907717)) (node (lf 12416508041) (lf 1117024662070427760) (lf 882806689282687032) (lf 12416508041)) (node (lf 131405532684431) (lf 5637668910) (lf 131405532684431) (lf 131405532684431)) (node (lf 7584161873) (lf 105014366797860) (lf 7584161873) (lf 7584161873))) (node (node (lf 88520417976457) (lf 3309941) (lf 1098955282677858316) (lf 88520417976457)) (node (lf 4362461201) (lf 8855401004873196158992) (lf 8560280149878373056580) (lf 4362461201)) (node (lf 2039961) (lf 117653516222528) (lf 2039961) (lf 2039961)) (node (lf 66528440393833) (lf 105015306321970) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 31338296188937) (lf 837759151358033948) (lf 7231871364596804927524) (lf 31338296188937)) (node (lf 66524816023577) (lf 8265123213309972791320) (lf 66524816023577) (lf 66524816023577)) (node (lf 12986944728738600452128) (lf 122606552866852) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 974959) (lf 945863686705791044) (lf 974959) (lf 974959)))) (node (node (node (lf 1409359877) (lf 3162407) (lf 5460866824533992112136) (lf 1409359877)) (node (lf 1318945) (lf 1116999922454822970) (lf 882798990016872490) (lf 1318945)) (node (lf 1908933) (lf 9297978762848117375020) (lf 1908933) (lf 1908933)) (node (lf 16712016101) (lf 945860934504169484) (lf 16712016101) (lf 16712016101))) (node (node (lf 9597722763) (lf 3195219) (lf 7748299120674179547148) (lf 9597722763)) (node (lf 90067113590792198824411146) (lf 7895909104260166680592) (lf 891820483057057852) (lf 90067113590792198824411146)) (node (lf 12396716473473078771728) (lf 1080987063388209198) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 16577896691) (lf 1044940127917113380) (lf 16577896691) (lf 16577896691))) (node (node (lf 12013707411) (lf 3359103) (lf 765693305882492948) (lf 12013707411)) (node (lf 12282388627) (lf 8855139800492854706200) (lf 990902974870585418) (lf 12282388627)) (node (lf 138003407855819) (lf 1135030259721961536) (lf 138003407855819) (lf 138003407855819)) (node (lf 16712114409) (lf 122607492759602) (lf 16712114409) (lf 16712114409))) (node (node (lf 1946378259) (lf 837764099630121004) (lf 90165322678308) (lf 1946378259)) (node (lf 67623924949019) (lf 9150359765465805717532) (lf 67623924949019) (lf 67623924949019)) (node (lf 1876163) (lf 1004379691844468744) (lf 1876163) (lf 1876163)) (node (lf 1958079) (lf 909835989198389318) (lf 1958079) (lf 1958079)))) (node (node (node (lf 11074183301) (lf 3277107) (lf 9002677715489687502856) (lf 11074183301)) (node (lf 15100813457) (lf 113255335444515) (lf 93465736773674) (lf 15100813457)) (node (lf 1053962173196812426) (lf 1116987273641459756) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 1126030764498567338) (lf 860280997248581652) (lf 1126030764498567338) (lf 1126030764498567338))) (node (node (lf 95118293049483) (lf 3490139) (lf 828739302619283468) (lf 95118293049483)) (node (lf 3020251149) (lf 79170474721296) (lf 1044946171204288572) (lf 3020251149)) (node (lf 51132995625029) (lf 1080963973643927606) (lf 51132995625029) (lf 51132995625029)) (node (lf 66528306045013) (lf 891817740720455718) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 83418980732527781374738436) (lf 837759150552727568) (lf 1044916484390223892) (lf 83418980732527781374738436)) (node (lf 16443187365) (lf 83568521232408) (lf 115455969345616) (lf 16443187365)) (node (lf 68725718605853) (lf 9298167932724164952142) (lf 68725718605853) (lf 68725718605853)) (node (lf 16846315739) (lf 101162318291000) (lf 16846315739) (lf 16846315739))) (node (node (lf 14698373275) (lf 1008913530458210348) (lf 8117477209723059650596) (lf 14698373275)) (node (lf 35738221912093) (lf 9150422815860589019164) (lf 35738221912093) (lf 35738221912093)) (node (lf 7047258149) (lf 882810539452432392) (lf 7047258149) (lf 7047258149)) (node (lf 17249018097) (lf 122609103142986) (lf 17249018097) (lf 17249018097)))) (node (node (node (lf 13355901063) (lf 3244349) (lf 828737105475076104) (lf 13355901063)) (node (lf 10773348923200854310916) (lf 138551552344148) (lf 1098976173398556722) (lf 10773348923200854310916)) (node (lf 6241787917) (lf 8855446056262632734764) (lf 6241787917) (lf 6241787917)) (node (lf 7449960495) (lf 990873288258060308) (lf 7449960495) (lf 7449960495))) (node (node (lf 5301723147) (lf 3178857) (lf 891789697402585100) (lf 5301723147)) (node (lf 11611226276) (lf 981863889644290064) (lf 9002902928456405270596) (lf 11611226276)) (node (lf 12618104422856248672278) (lf 1116994970222854202) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 8121147479) (lf 860288695306485802) (lf 8121147479) (lf 8121147479))) (node (node (lf 10268893319) (lf 878301993096364056) (lf 909808495837659156) (lf 10268893319)) (node (lf 93696104730989123407757334) (lf 1134990677303099416) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 123160135155868) (lf 9150566962934502342742) (lf 123160135155868) (lf 123160135155868)) (node (lf 114852675792889672658288700) (lf 127556167467068) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 121506840682637) (lf 117660831105070) (lf 1098968476817391652) (lf 121506840682637)) (node (lf 96718788228421268288241696) (lf 1134992876326518812) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 7986815079) (lf 105012488142856) (lf 7986815079) (lf 7986815079)) (node (lf 3260681) (lf 122610311200848) (lf 3260681) (lf 3260681))))) (node (node (node (node (lf 1138823) (lf 3522845) (lf 122610311331932) (lf 1138823)) (node (lf 1564833) (lf 102265520652346) (lf 8117459196424061763622) (lf 1564833)) (node (lf 14430101703) (lf 1008900880973807660) (lf 14430101703) (lf 14430101703)) (node (lf 1621357445551800420) (lf 882810539720867852) (lf 1621357445551800420) (lf 1621357445551800420))) (node (node (lf 10268844169) (lf 3342663) (lf 74774039101448) (lf 10268844169)) (node (lf 15637880997) (lf 684626311284719632) (lf 909828287046959160) (lf 15637880997)) (node (lf 1071978770998018190) (lf 131948912050222) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 16175186152) (lf 1004410480049553444) (lf 16175186152) (lf 16175186152))) (node (node (lf 87970662170764) (lf 3424633) (lf 738671708118220820) (lf 87970662170764)) (node (lf 7583834157) (lf 8855446040869469945872) (lf 9003056050843736145988) (lf 7583834157)) (node (lf 50033349713947) (lf 138546787287104) (lf 50033349713947) (lf 50033349713947)) (node (lf 66528306077753) (lf 891817741525762098) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 10330428900450345598984) (lf 927848736091652124) (lf 801730898994544676) (lf 10330428900450345598984)) (node (lf 1515703) (lf 9150666008041444212760) (lf 1515703) (lf 1515703)) (node (lf 17248821469) (lf 105014769737770) (lf 17248821469) (lf 17248821469)) (node (lf 2105591) (lf 990899676537126980) (lf 2105591) (lf 2105591)))) (node (node (node (lf 2483134469) (lf 3309863) (lf 7231754255613330292744) (lf 2483134469)) (node (lf 6509830173) (lf 13086916672) (lf 1044928579018129450) (lf 6509830173)) (node (lf 1663051) (lf 7896044227642150830124) (lf 1663051) (lf 1663051)) (node (lf 1974505) (lf 1044940126306500620) (lf 1974505) (lf 1974505))) (node (node (lf 11476787339) (lf 3391829) (lf 7231862344203410636812) (lf 11476787339)) (node (lf 102815948431499) (lf 6715389541134645952528) (lf 990899676335603772) (lf 102815948431499)) (node (lf 63228026216531) (lf 1135039055815114798) (lf 63228026216531) (lf 63228026216531)) (node (lf 16577880275) (lf 122606553235492) (lf 16577880275) (lf 16577880275))) (node (node (lf 12013756563) (lf 3473791) (lf 828743699323617300) (lf 12013756563)) (node (lf 16308920467) (lf 6862963498122637312024) (lf 8117513259410799607882) (lf 16308920467)) (node (lf 9224371956933029609626) (lf 963883575726997582) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 16712016057) (lf 882810542673657912) (lf 16712016057) (lf 16712016057))) (node (node (lf 3959644179) (lf 94562496806956) (lf 1098968476816998436) (lf 3959644179)) (node (lf 138001260109995) (lf 1008892084880785436) (lf 138001260109995) (lf 138001260109995)) (node (lf 1892547) (lf 738665112055087112) (lf 1892547) (lf 1892547)) (node (lf 8658067569) (lf 945864786217418822) (lf 8658067569) (lf 8658067569)))) (node (node (node (lf 1006706695) (lf 3424567) (lf 765686707470549000) (lf 1006706695)) (node (lf 319523) (lf 1008919577168183374) (lf 1098976173398392882) (lf 319523)) (node (lf 7315529803) (lf 8855364991469339918380) (lf 7315529803) (lf 7315529803)) (node (lf 68727060930661) (lf 105013293056020) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 95118293049477) (lf 3408225) (lf 76971183144972) (lf 95118293049477)) (node (lf 59926403964965) (lf 1116971880478523408) (lf 7248412732) (lf 59926403964965)) (node (lf 46734814781461) (lf 8855401025763917086774) (lf 46734814781461) (lf 46734814781461)) (node (lf 13724918087124272316500) (lf 105014501179430) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 10268876947) (lf 107212048072720) (lf 882786896194338836) (lf 10268876947)) (node (lf 134152768077988) (lf 819738700702728216) (lf 1098999263142838352) (lf 134152768077988)) (node (lf 8389402717) (lf 1080981565829988436) (lf 8389402717) (lf 8389402717)) (node (lf 16846119099) (lf 107764957872188) (lf 16846119099) (lf 16846119099))) (node (node (lf 33537050976269) (lf 1080971124496269356) (lf 945846087204864036) (lf 33537050976269)) (node (lf 11658630518499585654812) (lf 963856087936139292) (lf 11658630518499585654812) (lf 11658630518499585654812)) (node (lf 7852564549) (lf 891787499385962504) (lf 7852564549) (lf 7852564549)) (node (lf 3162371) (lf 990902975072010314) (lf 3162371) (lf 3162371)))) (node (node (node (lf 9739988966106397196292) (lf 3375425) (lf 74774038937608) (lf 9739988966106397196292)) (node (lf 1876133) (lf 1080981571400237142) (lf 9003056040948131495986) (lf 1876133)) (node (lf 7315431437) (lf 9298239971626505338924) (lf 7315431437) (lf 7315431437)) (node (lf 16175194343) (lf 105013293449236) (lf 16175194343) (lf 16175194343))) (node (node (lf 9731956871) (lf 3178861) (lf 8560199054298754662412) (lf 9731956871)) (node (lf 11611177100) (lf 1134986279256588304) (lf 8560199085085080240196) (lf 11611177100)) (node (lf 14430134423) (lf 1135009369000935482) (lf 14430134423) (lf 14430134423)) (node (lf 7986667575) (lf 891817740988891178) (lf 7986667575) (lf 7986667575))) (node (node (lf 14429642899) (lf 107212584943640) (lf 1044916484390387732) (lf 14429642899)) (node (lf 135802102669479) (lf 8265069170114444247064) (lf 135802102669479) (lf 135802102669479)) (node (lf 138553499295900) (lf 9298167937122211463254) (lf 138553499295900) (lf 138553499295900)) (node (lf 141304224719069) (lf 7248535612) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 990879889489084564) (lf 131952334995502) (lf 801732000385220646) (lf 990879889489084564)) (node (lf 614467) (lf 9150548916650155622428) (lf 614467) (lf 614467)) (node (lf 7986798663) (lf 1098983321566609416) (lf 7986798663) (lf 7986798663)) (node (lf 3457297) (lf 134155384815696) (lf 3457297) (lf 3457297)))))) (node (node (node (node (node (lf 286725) (lf 3326229) (lf 1044957723190165586) (lf 286725)) (node (lf 270359) (lf 138551552344110) (lf 909818389160493094) (lf 270359)) (node (lf 1728707) (lf 9150593952646429409308) (lf 1728707) (lf 1728707)) (node (lf 15638257831) (lf 1004384090159480844) (lf 15638257831) (lf 15638257831))) (node (node (lf 1188963496839159812) (lf 3547567) (lf 8117450172732132589576) (lf 1188963496839159812)) (node (lf 10847144912192639614982) (lf 1117012567442522202) (lf 101162318004280) (lf 10847144912192639614982)) (node (lf 44535523139655) (lf 1080963973643681838) (lf 44535523139655) (lf 44535523139655)) (node (lf 1974385) (lf 860278799299035172) (lf 1974385) (lf 1974385))) (node (node (lf 1187857) (lf 3285391) (lf 1044912086343876620) (lf 1187857)) (node (lf 25841409253391) (lf 8855364976076177129488) (lf 1044942872669454404) (lf 25841409253391)) (node (lf 1843415) (lf 9298239979323086733370) (lf 1843415) (lf 1843415)) (node (lf 16577880279) (lf 1004423674591936554) (lf 16577880279) (lf 16577880279))) (node (node (lf 1253401) (lf 1080971123154092056) (lf 8560280123490093989908) (lf 1253401)) (node (lf 9076653869361651925142) (lf 1116976278525345816) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 778319) (lf 9150593986731289870426) (lf 778319) (lf 778319)) (node (lf 139105000128732) (lf 891820484734795844) (lf 139105000128732) (lf 139105000128732)))) (node (node (node (lf 1335435) (lf 3522847) (lf 127558314983528) (lf 1335435)) (node (lf 1826971) (lf 107214866645050) (lf 9002956955159259398182) (lf 1826971)) (node (lf 8486466157489704943750) (lf 819749694476828716) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16175145191) (lf 1004411577950584844) (lf 16175145191) (lf 16175145191))) (node (node (lf 2885787659) (lf 3490127) (lf 9003001974662858768392) (lf 2885787659)) (node (lf 127554490237064) (lf 8264825971336519286800) (lf 1098979471933440056) (lf 127554490237064)) (node (lf 62128917192783) (lf 123151745450030) (lf 62128917192783) (lf 62128917192783)) (node (lf 7986913395) (lf 1004413778584485924) (lf 7986913395) (lf 7986913395))) (node (node (lf 3422724115) (lf 3219847) (lf 7231871355800711905300) (lf 3422724115)) (node (lf 1369155863667114000) (lf 9298275985030361579536) (lf 990900775847329862) (lf 1369155863667114000)) (node (lf 104576584825608357357961242) (lf 1135024762163740736) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 13872496543863466164280) (lf 122607492530226) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 101715094446217) (lf 1080971123422527516) (lf 7748461263454904713252) (lf 101715094446217)) (node (lf 1515673) (lf 774704902110019612) (lf 1515673) (lf 1515673)) (node (lf 876647) (lf 111063492976714) (lf 876647) (lf 876647)) (node (lf 2056431) (lf 107759387836479) (lf 2056431) (lf 2056431)))) (node (node (node (lf 9463472261) (lf 3326251) (lf 6051198663690790535176) (lf 9463472261)) (node (lf 6509830161) (lf 123158389325888) (lf 882798990822244394) (lf 6509830161)) (node (lf 58829979607051) (lf 9297996777246626889772) (lf 58829979607051) (lf 58829979607051)) (node (lf 7315742763) (lf 122604942622732) (lf 7315742763) (lf 7315742763))) (node (node (lf 1155085) (lf 3473751) (lf 747674509326467084) (lf 1155085)) (node (lf 1053944578930204834) (lf 8043555114444149587984) (lf 108857020432444) (lf 1053944578930204834)) (node (lf 133605361377491) (lf 100061195796534) (lf 133605361377491) (lf 133605361377491)) (node (lf 9224480056519836713138) (lf 860285396503117862) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 15944596496403) (lf 123156241842243) (lf 8560117993903508357140) (lf 15944596496403)) (node (lf 12416606373) (lf 8043555118842196099096) (lf 990902975944425546) (lf 12416606373)) (node (lf 68725987057755) (lf 8265105228598277226574) (lf 68725987057755) (lf 68725987057755)) (node (lf 8389615707) (lf 105015709139000) (lf 8389615707) (lf 8389615707))) (node (node (lf 10537361547) (lf 107213927120940) (lf 8560172045895129923620) (lf 10537361547)) (node (lf 9224227823600260169882) (lf 8855256896282189807644) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1990851) (lf 860285394489851912) (lf 1990851) (lf 1990851)) (node (lf 8658034753) (lf 108864469827654) (lf 8658034753) (lf 8658034753)))) (node (node (node (lf 9597689991) (lf 3309881) (lf 7231925392399170682888) (lf 9597689991)) (node (lf 1400995) (lf 117658683621460) (lf 9002893911361545863218) (lf 1400995)) (node (lf 7315628107) (lf 1008900880974118956) (lf 7315628107) (lf 7315628107)) (node (lf 110016824881924623630630956) (lf 1004411578487455764) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 774704907278172292) (lf 3539297) (lf 7453367388276404027404) (lf 774704907278172292)) (node (lf 4094009357) (lf 9150404794865009737744) (lf 1099005860212703292) (lf 4094009357)) (node (lf 64327135043605) (lf 9150666024534118629430) (lf 64327135043605) (lf 64327135043605)) (node (lf 16980549875) (lf 1004423674323501094) (lf 16980549875) (lf 16980549875))) (node (node (lf 10537312389) (lf 1080953530431176720) (lf 9002893894868871446548) (lf 10537312389)) (node (lf 1499191) (lf 9150422813661565763608) (lf 9003002015344788996178) (lf 1499191)) (node (lf 68725718556701) (lf 1135026961187029076) (lf 68725718556701) (lf 68725718556701)) (node (lf 70926889558125) (lf 122609103093820) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 85837127663781805736280084) (lf 107214597963822) (lf 8117513238520078680100) (lf 85837127663781805736280084)) (node (lf 532543) (lf 7896134290838605381660) (lf 532543) (lf 532543)) (node (lf 15638241445) (lf 122604673957896) (lf 15638241445) (lf 15638241445)) (node (lf 3285391) (lf 111063493083210) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 548875) (lf 3490073) (lf 1098993770618060882) (lf 548875)) (node (lf 221199) (lf 963877534855512118) (lf 7453367402570055188518) (lf 221199)) (node (lf 11953940565910645915652) (lf 819749693805674540) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 16577781927) (lf 860278797688422412) (lf 16577781927) (lf 16577781927))) (node (node (lf 10268778631) (lf 3293509) (lf 8560181037701221892104) (lf 10268778631)) (node (lf 12416508069) (lf 1117015863829921888) (lf 7748515317645549535288) (lf 12416508069)) (node (lf 131405532717255) (lf 1080966172666970158) (lf 131405532717255) (lf 131405532717255)) (node (lf 7584194665) (lf 1004400584444756004) (lf 7584194665) (lf 7584194665))) (node (node (lf 5435957257) (lf 3178869) (lf 9002956940865608237068) (lf 5435957257)) (node (lf 4362461229) (lf 1080943082922999824) (lf 8560235113882099269700) (lf 4362461229)) (node (lf 1761433) (lf 1008919572671742016) (lf 1761433) (lf 1761433)) (node (lf 16577650871) (lf 1098983323848310826) (lf 16577650871) (lf 16577650871))) (node (node (lf 18143619751945) (lf 878296495806578716) (lf 9003056024455457079316) (lf 18143619751945)) (node (lf 35737953558553) (lf 8855401009271242670104) (lf 35737953558553) (lf 35737953558553)) (node (lf 1827023) (lf 9298240000213807661152) (lf 1827023) (lf 1827023)) (node (lf 1056863) (lf 1004413780731969604) (lf 1056863) (lf 1056863)))) (node (node (node (lf 7158066364012550996100) (lf 3260709) (lf 134153237332076) (lf 7158066364012550996100)) (node (lf 1564815) (lf 1008913531397734458) (lf 828755793951522858) (lf 1564815)) (node (lf 1908935) (lf 8264961094718503436332) (lf 1908935) (lf 1908935)) (node (lf 16175145189) (lf 76971183169548) (lf 16175145189) (lf 16175145189))) (node (node (lf 2885902347) (lf 3244369) (lf 666609714691473420) (lf 2885902347)) (node (lf 1400875) (lf 702640709794234384) (lf 990893080339775544) (lf 1400875)) (node (lf 6510223377) (lf 1080981565829988398) (lf 6510223377) (lf 6510223377)) (node (lf 8255332435) (lf 1004418176631062564) (lf 8255332435) (lf 8255332435))) (node (node (lf 5570453523) (lf 3441021) (lf 765693304540315668) (lf 5570453523)) (node (lf 11289920813158002606098) (lf 702645109048705048) (lf 990900776921169990) (lf 11289920813158002606098)) (node (lf 138003542139083) (lf 1135026961187029056) (lf 138003542139083) (lf 138003542139083)) (node (lf 16712130793) (lf 1044940128856637490) (lf 16712130793) (lf 16712130793))) (node (node (lf 12416393353) (lf 107213926809644) (lf 882795691481989156) (lf 12416393353)) (node (lf 33539064487963) (lf 8043555121041219354652) (lf 33539064487963) (lf 33539064487963)) (node (lf 1892581) (lf 12818677855) (lf 1892581) (lf 1892581)) (node (lf 2023647) (lf 1098986074036666436) (lf 2023647) (lf 2023647)))) (node (node (node (lf 10000375941) (lf 3162419) (lf 666607517010395144) (lf 10000375941)) (node (lf 15100813469) (lf 136352529055808) (lf 882798992701292586) (lf 15100813469)) (node (lf 1053962173398212802) (lf 981879282807078956) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 16846250187) (lf 1004392886789505044) (lf 16846250187) (lf 16846250187))) (node (node (lf 80999653353768227677749252) (lf 3391835) (lf 765688909715030028) (lf 80999653353768227677749252)) (node (lf 1417261) (lf 9297933711458680799248) (lf 111056043720764) (lf 1417261)) (node (lf 1089988771729391762) (lf 927841584434233398) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 68727329415253) (lf 105014501015590) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 46730922074117) (lf 878296495001272336) (lf 891794094777925652) (lf 46730922074117)) (node (lf 16443138213) (lf 9297933715856727310360) (lf 1098989367538319434) (lf 16443138213)) (node (lf 51133398294557) (lf 8265123242996786741326) (lf 51133398294557) (lf 51133398294557)) (node (lf 16980599019) (lf 1004423675531460664) (lf 16980599019) (lf 16980599019))) (node (node (lf 14698111123) (lf 1008900880973791267) (lf 8117459195324550135844) (lf 14698111123)) (node (lf 33539064438813) (lf 7896044218846057807900) (lf 33539064438813) (lf 33539064438813)) (node (lf 7315726437) (lf 105012487749640) (lf 7315726437) (lf 7315726437)) (node (lf 17249050873) (lf 1098987168514957382) (lf 17249050873) (lf 17249050873)))) (node (node (node (lf 11208351879) (lf 3506491) (lf 9002812823478508863496) (lf 11208351879)) (node (lf 1315106069726666786) (lf 123158389325908) (lf 990889780731052082) (lf 1315106069726666786)) (node (lf 7315529797) (lf 8855401020266358947884) (lf 7315529797) (lf 7315529797)) (node (lf 7584211023) (lf 105013293219860) (lf 7584211023) (lf 7584211023))) (node (node (lf 3154255887) (lf 3260771) (lf 8560172032700990390284) (lf 3154255887)) (node (lf 59926403915789) (lf 927820693310537744) (lf 7748524331441874059332) (lf 59926403915789)) (node (lf 1761367) (lf 963872580610555962) (lf 1761367) (lf 1761367)) (node (lf 16980549861) (lf 1098983323579875366) (lf 16980549861) (lf 16980549861))) (node (node (lf 5838675991) (lf 774708756306296856) (lf 7748542319452104507412) (lf 5838675991)) (node (lf 30239992635415) (lf 1008889885857677336) (lf 9003056064037875679324) (lf 30239992635415)) (node (lf 139103053766813) (lf 1135039055815114836) (lf 139103053766813) (lf 139103053766813)) (node (lf 68727329235005) (lf 122609640030268) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 86322065875085) (lf 13086752814) (lf 9003001990056021557284) (lf 86322065875085)) (node (lf 1564859) (lf 981870486714220572) (lf 1564859) (lf 1564859)) (node (lf 1099005867796758692) (lf 1004423672310235144) (lf 1099005867796758692) (lf 1099005867796758692)) (node (lf 3178761) (lf 115461539381328) (lf 3178761) (lf 3178761))))) (node (node (node (node (lf 1204357) (lf 3440925) (lf 1044957723861254236) (lf 1204357)) (node (lf 1319067) (lf 1080971125167358006) (lf 882796793678037030) (lf 1319067)) (node (lf 12027664488512300269574) (lf 94563637510188) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 66528037642343) (lf 860288693293219852) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 9731907717) (lf 3227975) (lf 945830694042075144) (lf 9731907717)) (node (lf 15637880999) (lf 1135039060579942512) (lf 9002893914660080746552) (lf 15637880999)) (node (lf 1071978770998051014) (lf 117653516058670) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 111225898279995991999184976) (lf 122606552842276) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 720655664502898824) (lf 3252619) (lf 6789140490831622602772) (lf 720655664502898824)) (node (lf 7583834159) (lf 8265123208911926280208) (lf 990899677409542212) (lf 7583834159)) (node (lf 136354475983000) (lf 123151745450048) (lf 136354475983000) (lf 136354475983000)) (node (lf 66528440295481) (lf 882810542271004722) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 10330320810210796666888) (lf 878304192388087836) (lf 765702100633337892) (lf 10330320810210796666888)) (node (lf 1405158271937331224) (lf 8855419023669752184856) (lf 1405158271937331224) (lf 1405158271937331224)) (node (lf 12987084341976450695200) (lf 105014367084580) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 974943) (lf 945863680263340100) (lf 974943) (lf 974943)))) (node (node (node (lf 2483101701) (lf 3211559) (lf 6051162634893771505672) (lf 2483101701)) (node (lf 2214830105) (lf 1135014320964337722) (lf 891806189405831210) (lf 2214830105)) (node (lf 1613961) (lf 837764092986343468) (lf 1613961) (lf 1613961)) (node (lf 1908965) (lf 1004418175020449804) (lf 1908965) (lf 1908965))) (node (node (lf 10403029131) (lf 3277139) (lf 9002677717688710758412) (lf 10403029131)) (node (lf 90068884532267570048622626) (lf 8855139796094808195088) (lf 909834881834975292) (lf 90068884532267570048622626)) (node (lf 1728595) (lf 1117015860944044078) (lf 1728595) (lf 1728595)) (node (lf 16846332147) (lf 1044925280483532836) (lf 16846332147) (lf 16846332147))) (node (node (lf 14161191059) (lf 3383707) (lf 7231925398996240449556) (lf 14161191059)) (node (lf 16308953267) (lf 9150287705672744402968) (lf 1044946171204337738) (lf 16308953267)) (node (lf 9224371956933029675210) (lf 1117024657037197376) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 136905641238713) (lf 1098983324385181746) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 1946378251) (lf 878304193461829676) (lf 990882084149493796) (lf 1946378251)) (node (lf 94905178124558541550665754) (lf 9297933718055750565916) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1876131) (lf 860268901815189512) (lf 1876131) (lf 1876131)) (node (lf 9445859000902036996286) (lf 1004413780866187334) (lf 9445859000902036996286) (lf 9445859000902036996286)))) (node (node (node (lf 13221666949) (lf 3309875) (lf 738665109706276872) (lf 13221666949)) (node (lf 1008894837687255184) (lf 113262784577614) (lf 1044928579286925354) (lf 1008894837687255184)) (node (lf 8634058124478159274122) (lf 1135001672419377196) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 68727060930667) (lf 860285395295158292) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 86321394720901) (lf 3539291) (lf 828739304498331660) (lf 86321394720901)) (node (lf 7315234859) (lf 963849490866225168) (lf 111057922768956) (lf 7315234859)) (node (lf 64327672045651) (lf 1116992771199762486) (lf 64327672045651) (lf 64327672045651)) (node (lf 68727329300565) (lf 1004411579695415334) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 10182981044251920580612) (lf 89619861864464) (lf 81371108704276) (lf 10182981044251920580612)) (node (lf 16443187349) (lf 1080947480969199640) (lf 1098993765584617552) (lf 16443187349)) (node (lf 6510321749) (lf 9150666037728258162766) (lf 6510321749) (lf 6510321749)) (node (lf 16846315707) (lf 122607895412792) (lf 16846315707) (lf 16846315707))) (node (node (lf 1286173) (lf 1080958476085461027) (lf 8560199067492894195748) (lf 1286173)) (node (lf 68723839311917) (lf 9297996768450533867548) (lf 68723839311917) (lf 68723839311917)) (node (lf 7852630117) (lf 882780300131205128) (lf 7852630117) (lf 7852630117)) (node (lf 17249018081) (lf 945866985240674378) (lf 17249018081) (lf 17249018081)))) (node (node (node (lf 13356032135) (lf 3277117) (lf 882780298319200264) (lf 13356032135)) (node (lf 1417381) (lf 981902379597906006) (lf 945853785531105330) (lf 1417381)) (node (lf 7315529741) (lf 9150593961442522431532) (lf 7315529741) (lf 7315529741)) (node (lf 7449731119) (lf 1004423673115541524) (lf 7449731119) (lf 7449731119))) (node (node (lf 5301723143) (lf 3211625) (lf 909804095912099852) (lf 5301723143)) (node (lf 95119165653132) (lf 1008885487811166224) (lf 909834882237677636) (lf 95119165653132)) (node (lf 12618104422856248573974) (lf 1135009369000771642) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 8121147447) (lf 105014769451050) (lf 8121147447) (lf 8121147447))) (node (node (lf 12282175639) (lf 878304192119652376) (lf 9002920916466635718676) (lf 12282175639)) (node (lf 101717107957927) (lf 927825091759816728) (lf 101717107957927) (lf 101717107957927)) (node (lf 1135030266232520860) (lf 9298140915524447191126) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 114852675792889672121417788) (lf 127550328922172) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 121506572181645) (lf 119859854393390) (lf 765703200144965670) (lf 121506572181645)) (node (lf 1597507) (lf 8043744272225569259548) (lf 1597507) (lf 1597507)) (node (lf 7047274567) (lf 74774039224328) (lf 7047274567) (lf 7047274567)) (node (lf 3293449) (lf 127556167467088) (lf 3293449) (lf 3293449))))) (node (node (node (node (lf 1204359) (lf 3359007) (lf 1098999268176199772) (lf 1204359)) (node (lf 1826977) (lf 107214866481210) (lf 909818389563260966) (lf 1826977)) (node (lf 15503843527) (lf 1080958476085477420) (lf 15503843527) (lf 15503843527)) (node (lf 1621361843598311524) (lf 882782499154460684) (lf 1621361843598311524) (lf 1621361843598311524))) (node (node (lf 10268844169) (lf 3391821) (lf 1098953083654373384) (lf 10268844169)) (node (lf 15637717129) (lf 6715299469142098378768) (lf 945857082321141816) (lf 15637717129)) (node (lf 8781650092016033906830) (lf 136347495432238) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 17181843694) (lf 891817740586237988) (lf 17181843694) (lf 17181843694))) (node (node (lf 87970662170760) (lf 3449251) (lf 7748371182666264117268) (lf 87970662170760)) (node (lf 7583670289) (lf 9150593946049359642640) (lf 1098986069003436100) (lf 7583670289)) (node (lf 67626072694811) (lf 981902372551442496) (lf 67626072694811) (lf 67626072694811)) (node (lf 70926621024313) (lf 1004411580500721714) (lf 70926621024313) (lf 70926621024313))) (node (node (lf 10330428900450345582600) (lf 107212853379100) (lf 9002812838871671652388) (lf 10330428900450345582600)) (node (lf 12416639129) (lf 9298239960631389061144) (lf 12416639129) (lf 12416639129)) (node (lf 15101304993) (lf 105015306608690) (lf 15101304993) (lf 15101304993)) (node (lf 2105583) (lf 1004423676336767044) (lf 2105583) (lf 2105583)))) (node (node (node (lf 4630618117) (lf 3326247) (lf 7453115184498247565320) (lf 4630618117)) (node (lf 2214797329) (lf 117660831105088) (lf 93465736609834) (lf 2214797329)) (node (lf 6107553867) (lf 8043618180232095678508) (lf 6107553867) (lf 6107553867)) (node (lf 2040041) (lf 1044912086343999500) (lf 2040041) (lf 2040041))) (node (node (lf 13624270987) (lf 3424597) (lf 738667310071709708) (lf 13624270987)) (node (lf 129205167038635) (lf 6862963493724590800912) (lf 1044942872669356092) (lf 129205167038635)) (node (lf 102158438020456222141603906) (lf 1135043453861691438) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 16577880243) (lf 1098983323445657636) (lf 16577880243) (lf 16577880243))) (node (node (lf 14161240211) (lf 3506559) (lf 7231952420594004721684) (lf 14161240211)) (node (lf 102816619585683) (lf 774702703086764056) (lf 8560235117180634153034) (lf 102816619585683)) (node (lf 9224371956382669815962) (lf 981897974504915022) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 9445854497302812360888) (lf 1004410481391730744) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 3959644171) (lf 107213926957100) (lf 7453367401470543560740) (lf 3959644171)) (node (lf 855786745484361882) (lf 1080949679992455196) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1892515) (lf 1004392885984198664) (lf 1892515) (lf 1892515)) (node (lf 8658067553) (lf 1004418178912763974) (lf 8658067553) (lf 8658067553)))) (node (node (node (lf 1543577607) (lf 3506487) (lf 7231889363602151653384) (lf 1543577607)) (node (lf 352291) (lf 1008919579315667022) (lf 882803388868755506) (lf 352291)) (node (lf 5436432397) (lf 9150512896649229615148) (lf 5436432397) (lf 5436432397)) (node (lf 8389533805) (lf 882810540257738772) (lf 8389533805) (lf 8389533805))) (node (node (lf 6346382602072256233604) (lf 3440993) (lf 945832893065166860) (lf 6346382602072256233604)) (node (lf 59927477723179) (lf 1134986279256440848) (lf 134148203872316) (lf 59927477723179)) (node (lf 64327135158293) (lf 8265123229802647207990) (lf 64327135158293) (lf 64327135158293)) (node (lf 13724936101522781798484) (lf 122606687223846) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 10537312403) (lf 963877532305375248) (lf 7748515297854340235284) (lf 10537312403)) (node (lf 134152768077972) (lf 8264961083723387158552) (lf 127550597431376) (lf 134152768077972)) (node (lf 6510321693) (lf 1117010363385823316) (lf 6510321693) (lf 6510321693)) (node (lf 9298289549712696230074) (lf 107758515421244) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 51129237020685) (lf 1116987276527599660) (lf 990882084149657636) (lf 51129237020685)) (node (lf 11658900736126696767532) (lf 1008892084880932892) (lf 11658900736126696767532) (lf 11658900736126696767532)) (node (lf 7852564517) (lf 1004411577682149384) (lf 7852564517) (lf 7852564517)) (node (lf 3187075) (lf 1004423676739420234) (lf 3187075) (lf 3187075)))) (node (node (node (lf 9739988966106397196292) (lf 3408193) (lf 1098953083654209544) (lf 9739988966106397196292)) (node (lf 1368103) (lf 1117010368419266646) (lf 1098976173398786098) (lf 1368103)) (node (lf 7315628045) (lf 9298276000423524368428) (lf 7315628045) (lf 7315628045)) (node (lf 16175194319) (lf 81371108990996) (lf 16175194319) (lf 16175194319))) (node (node (lf 13892722831) (lf 3244397) (lf 909804097791148044) (lf 13892722831)) (node (lf 3154468903) (lf 927820693713305616) (lf 909834884116725828) (lf 3154468903)) (node (lf 16577650887) (lf 8043744288718243676218) (lf 16577650887) (lf 16577650887)) (node (lf 16712130803) (lf 909832139498405930) (lf 16712130803) (lf 16712130803))) (node (node (lf 12282159239) (lf 963859940656201752) (lf 81371108868116) (lf 12282159239)) (node (lf 100617327796375) (lf 8855364980474223640600) (lf 100617327796375) (lf 100617327796375)) (node (lf 1826911) (lf 9150666042126304673878) (lf 1826911) (lf 1826911)) (node (lf 1153060609606975708) (lf 14966161468) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 990879889489084556) (lf 131954482479150) (lf 7231952430489609371686) (lf 990879889489084556)) (node (lf 680003) (lf 9298122869240100470812) (lf 680003) (lf 680003)) (node (lf 6912794663) (lf 1098953083654496264) (lf 6912794663) (lf 6912794663)) (node (lf 3178773) (lf 990907379560972370) (lf 3178773) (lf 3178773)))))))
set_option maxRecDepth 524288 in
private def p37762 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x114a22ac40508a9134620384d08a7f162c29f453b8b1614ea29cc58b0a7114f62c5853ca71710149c545a18b121682a3fc40328fd512e203944aa867099ca1953c587e24f12a4dc057274120562c0859711ba24b440a83e903724ef40f480eb018e045aa4cc199292f237c406c91f101920864108214a92b010c2075493a346469c021812929230564a0f840ea91f217c464c8e51191217648f885ca91b01bc119548b84a2047aa44c1c903f1521e36e9485881e520e4478914a25b049c9135127a24e44b2a40c805122951fe03b8611084d51f613487530e9a0d12207c3f9081d51ee2c087cd0b2d484e3e6855b029a517ca019478a2531d442b78782899f101c2675127a24e44a42739212a24f137c26d9126a8f308ec1e581b903cd51de26f930ca61f139c26f930ea8eb1f142c2946f097223344678937125a236c4618597040e13d2a39c7c50ab6517ca38c23d11ce079c40ec887103951be0e0874b0972149aa36c09f28d709440d854698ea60f022cdc5810b35519e33e867b0b95519611e855b28c716043e285970e42518646f891d923e2472a2fc581047a156c2cb545d9a32348c25c8d2aa5c3462c98c84dd26cd489e1fc804302ae507c20744cf8d8a133a622d45913512f566228be317aa0f245da52198fa21e02896d12d244e137490c4e859d0a404426e8fb2a2b3456497084dd2585133e0a084cea8b72dcc5b383c91699437e86f90af09ba4362a2cca4f079628d2a20c4050ca6172a622d44118aa0f2c62243c387de0f0aa2bc217044206c2423c87b108d515610f822d0361514e02c8410a8a3511c125822103f9513e09b84d0a89b16342c48516a897162c2c684caa893183c30587b6865f09841975447849606c2a22c3f315f634dca21c319193d51061e783d519e950fe2038137099d50f63a983c2a7c71f449f1543b880e133aa1cc5f700c6187c041943791f21fde46c87f6a5eb4bd4980848726150f161f783c4a86b0fbc3a983c4a867194c06282caa863093406d811ca85f174c30f542b84be029c15d5429a85250ac8768463222150aea14942b08c243c2a16c5d3081d50ae2339429a1fe43ec23c90e6a84f11d4238845f25f550962348465262d508e12f80b30575223e46c888ea84304a402084df277e4ee40ab480591b22012a0fc891100f21ec40350a1a142429c26d9086a83b1f041fa478981b603543c4806f005d506e34991c0a8334ffc3e787b6909f100c2c7858d084d0486492884e8237048410d811aa82f0944a0ac0ff0231504ea0985df0bb64c7aa09d1c90bae472aa08d411261217749b154118bae1764985540f8282134a1b9c3eb06e550363f8888aa7e3100c2c793f11dbd0d0e017939706860e1aa05c0bb08a150260e581c708a1501e2c6817d005e07141194849926e2122a02c5810b320794a01c8dd280324b440a53ff8e9e1d342e540e98c961a12072c0e5002a03a29fec0bb08a54fd69fe930927ea4bda9fed3fd08ca118c88453fda67211f487b53fb8c9e114c22780270eaa172a848d083213a118c84853f98ea215bc3c253f7837614a29fac46b08c643a29f9c0bb08a94fc603b8426a7df15bc3c353eda106427423e9040a7d74fac984847b22114fae23c847f21d14fa6882935b08fa4c129f3c88311c7239447153e58e9607041db53e38cf61eda101c58b07de1d743db42018402085c10153e189ce4f7e0938158a7bb175413953db8bfe019420d53d984a204629ebc27127ab02049e9c82b0fe3249c3f8427585da09d29e8c063030e020a9e7c1d70a321d842bd53cd84b620a413953cb918224dc40453c981be07bc0f9823291ff245c47f53c78eda1b7a3f3c7e712261b7a9e2c70f03060e1a9e1c5c70b6610429e0c4df025205629dfc5df04e94ef611e82150b2e207c49b88daa77705649dcc82f1007241c40153b782de1bd49dac19d0e524ece40788e512414ec633f869ea75f0fac0b686f706ea1ca49d6c85b126e24629d5c7510a751cee05c80de8e5f1cbc39d87b68d4710149d5469d8d3a1e7c35153ab8ca6031422953a98eb60f029d2c5cb0d0a1adc3db5377826604c41194835a75220d23c4c1ef03e60354119813126ed1e1e3c3879b0f114dde13280e1005e07bc0f99376913705dc1cf81b08937163c24d483f82e608ca3f6c7ed107d224e46c889a8fbf1f7c4494007800e00149d253a9924a23d29d0c401274121064928840a74f191c3229244916f1f9c45b48f78bee10623f1c7e311ed4e961d686ab066121563f38854912b1f8c44a4837906e249c42853a3924e20da9d0c5e908214e7e4928834a73b214c421c91710854e6e2fc861ea73323843fec90b0ff905f60be8181005d4e5e0bf817b005d05ce0ba8173005d4e563a881cb0a754e4e434893712514e460458095005d433e17282e305a2433a958c6950d264ac29c7c47921314e3610c822103fd4e2e0e381cb08a94e26202840127124b5c23e92b6a71311ac23292c0a70f099401185bd051909c612d8270a70b1e8c3cd81c907854e0e9be8a4b12b20c644f7537da6fa27fc18a8968a7031a4c34a92e4a6ff1a4c34a927aa6fb0c5c1908950a6f71e8c3d0937980de4dde0398232a15b0c5c1908adca08f0a3c17e503780a6104281ad037206a00cc01b90aca06b40dc823803d206940de01a803b008240da9bac24907e9) (ReplayFast.packedGroup 6 0x3c40778ca4a7ef1efc9fb555b880e101429c55598dfa0dcaaa7d54f033922a640f88a8aaaf05c437e93e2aaab1e6c3cf853d2aa7088c24d5551a99207a2a65c1b90e92532c0f4554f901a20429f4c0610bf24fa2aa6c04f0e75552ea648774aa93013c06f554787d221a43f583b702d60ca41c35545844614f2aa1c7e311d1550630f87e3111554fe03d827f2a7b1854155553b8142047aa66c16f299954e63d58784a9e3093ca78550387de540aa9bc04900ce00baa9ad3f1294154ce111811eaa63194c24d552f839615b40ff552d83aa0f0aa95d19905da4952a94d17f26c6139c26f930926aa4f0ca93c507099554960a681e4aa47233c46e55219036220aa70d4e1081d547e46088db0b35501e06b9406a9e706e4a79551d80f60672a8dc1c5038e00baa79c3d329e554660b6819caa2f1ae4a1f5515919e228aa89c1c9286954463ce87a50f09543e3e8950d8c7a1a6aa85c7530f09542638387b6aa0f10fca82c6770915540e3ab83c30d7f1afc3db55018c3e53fe3f1882aa9fb194416654fb8eb60f12a7cc7510ad61e12a7bc1b9079607a2a7ac5610f7e1662a79c749077153c63ec85a0a9df244c43f416182c2056c01754ed91de231427b54b78fa652daa75c59b292e0672a74c07b04fe0a9aa73c07b023d53960dc94e383d2500446e8594a9c320cc44854df813a09449ec8229036153763a5843f0a51025604a80d9023550961fa94250339536e9cb8388a9b303e424654d78eba14faa6ac0d901a600ba9ecc09d27b1534e0bb8386a9a3013c07054cf81fa047aa56c65f0f7a15a40dd8747087e1ddca568528a99b500441054cb8eee532640e8932a98f028408d54c58c7a1a72a61c0ff023d53060e0874b077152fe0e08528a97b027ca4554bb883e172a219c0ff093a1a84219811ea7ef4fdc2cc54b982de0672a5bc24f0ae21682a5ac1cb0a7952ce1118118a9631d1c29454af8862047aa56c87b1261505e04f9416a95707543ae853ca95305340f354a79106238c2cd54a5a80607a2a3ac0bb01cd51be0f494030b3150b63a8853c921b2214486480ba802202aa12c80f110550860d08232a83b06ec3a384b90a4d501645b888ca7f7237c46284f4a7ef1ddc9f8c91311b94fae4478822908f211c412406991da236a033c06700d208ca9f4c7e910454f8e10a88f0a7c319fc24e53dd8bba521a9e6c747122d4f2633f86a0902b08f440a4789809e1e229dfc5dd27994ef602793c886870fc41a153af8b024ef29bac6f528e9250611e9404927f00dc9eb45978f8a165a49ec5df278d24ee1c993ae92734fac9f449378b0651ba49ac46b284924b601c942c92571d3c9f14411880a1042493c3e72839249612d9420923f16349f849178b064fda47bc3fb11ed242e02093be91cb096c9ee48d9880a4fea46ac04327c10cae130832a84db096c13642b784be0ada15dc25f05750ae612f82b88b3316042cc441587f6105220dc3fb08350dd61f58374850f0974143428584ba0a121b8c3eb06e10c361f6830c84e7096c139426f84b609ba15ac25f05690cc61308330865b0984196488787ce4dd21fac3e707e913061ff84c0882f0fec20b441987f6106225fc3ff097d13161ff84c48a4b160c29245298b0614a2245c5870915148e2c18522903f221c40f4885910e2212438c88710e1218644388609097221c425421591ca085240dc8e51035229e47288a690f7239446a480f91ca203a008c87b002121e643d8878906721ec41947f990f61fe242cc87b10b11fa646c87e88ff723643fd48b991b222e2484c90b1211229648588a4917f247c45f48c5923e2312489c92d1255233e49688ce917b24b445e489f925a227a435c92d10d523b649b88ec8fd724dc3f548cd926e2332460c9371181228649b88a090d324dc434485b926e216a483c907122521de483887690cb241c43248af922e22ba43ac91710e9213648b884c8cf3249c33c48ad924e22b2431c92710c5209e49288268fbb24943ee48b3924a22ca3ccc93d0f3124164a0879891e724e43cc48f1927e1e62477c93b0f3123b649a87988cf3241433c45ad91de16b2475c8ed0b5923a647585ac904f23a42d6482591e616b2411c8f10b5908564128214903f209c10a4811904608523f5c81f0429070e40881c280231fac00847e98fd200423f2c7e500211f863f080108fbb1f74008427584b6175c13a54a380ae52721dbc3e9076d0ee61f483b88a4f160c29344f58b0a13d227bc58509ed12362c3848c89870ffc26154a18b02165a2c9c5810b2516562c08594a8f70924a3d546987de51a29d5c58b275540de2009036a8a71004a29544184ce5102a1ec3ef2879513e203944ea8471924a115409880a5022a05c4052815503e362940ea7e710149f953e587d24f929fec40527f94f6e1fd93daa787014c9e153a987de4ea29cac56f2729127e2c7849e858b099c16242c984ce0b22163c267058d527e20290368a6f162c29b549d8802104222bc40508ad11462028450889f101422744998b1e126224bc58f092d12762c7849c870b0fc41c2438987e20e221c5c3f10715132e20384ca878f0fbc1e343c187de0f021dfc3ef077d0a36132828c8597099c16544d3880e134a266c407099914162c6850487070fc41c1438787e20e1a1a2c26906890b3613382cc884f100c2134453880a)) (q (ReplayFast.packedGroup 6 0x516c74386911dd2175417795d5008209c44178907028a1b24af783632bee3b8426f893d1dd5584e42f880f0331575672895d506ae3bbc3488ee928b63a1c17785d504de20b447f8ecf1dd633343b696118d1e199ab01c1d702d157ee41789070db1576e1f88c8307262d4aaeac69128b60a92177d45b05de3a1a348d45b1d0e1a44177d5db059e516c743960505dd1a46a2d8e872baa516c7438691008209c441788772bf63bbc2f196032c220f8c76756119d9e077470790372c1f3bacb06ced12c1711bc76e5603a8b63a1c348804104e220c440295ff0ec2582cb018158ac171a44afd95d31ddd582635c86f0aba7178c39a86f10d723b8426e95d2ac070fbc67683d31d9d57be35595ef1d8d57fe09481271dc257dc76355fba8b63a1c348804104e220bc4838831100a20a409095fb1d8e049c355832f2c061b7ca2d8e870082185436e81570f7624eaafdd45b1d0e1a440208271105e241c41888050c2a0fbc1f895ef2bee3b3c77093c109be249436f86dd0ed20f4c49d8cc0abef0fbc1f895f382821b141a255f18bca40daaf7c3ef07e21a94354834502823b82348c6911ca1576e1688ec48d23516c74383ef07e23b3c6cd86911d8e0d241a881351d963bbc1a285df0d4a57bcaed8271105e241caf895f30db9576ea2d95db1d0d57be1f783f1026a0d143628ee106a257bc77755f387de0fc43698ced198e0f4c1c98bdb02c62daaaf8c3ef07e204d41a286c51dc21a94a2d8e8706a23bbc2ef86df2bdf136cae94ccd8c8e57c476246919d9e366c34882a11999575e47f8666999b516c7758ecf1b360ca41f7835d199a575c17a80b9059a194c76c84632bdd33367758ccd1c1d000e001800505764e741984d9ba8b63a1c1768eea999b11f476885e52be52dd669b839319951a46a2d8e871b8200dc7678d9b07de08bc1f2821d07e209b4416884d0d22383c08b810915d22b84569832705460ec433883a707522a8457d86f72b321f0caaf4691a8b63b3caeb82f50c2a3bacaf8945b1d0e3bac2ed8dc1006e09b441688ff1d9e1eac3d183f105460d5c1d383a91dde1e043b68b751a76333433386911275575e1f78c372c0a575aa2dc3ef04ee57fcb028ec528b60a7cafb96091ca20d347638ecf2beb0eb41698c36a8b709dcaff96051d8a57ec76583ef0f460fc43d88ee92bea39441ac834d1dde1cfc7638ecf0e3a2f541d68cc302c633d41c7945aabeb57d4afbd5fb2bed57d6b0482772bfe581476280a32c0e582c13b95ff2c0a3b14afd8ecb07de1e8c1f887b1186e309c1c98c550e7e0d3cafa8ec6ac1709dcaff96051d8a0b4c767560787de581ab04c14504ee57fcb028ec52bf63b2c11583ef043a37040d881932c0f2d8c5a982b1167d58161f795eaac07139cae955ff9c1e57ec765827707de087411283f11d9e57fcb0183591ca207e40ee8ba3174a2e9c1c883cd17aa1bac5db560384ee383c76795ff2bf63b2c10e82252c0639440fc81dd07e62e9ab01ceef04ee383caff95fb1d961e8c3d896031dd21cfc38e9600ac0709dc70795ff2bf63b2c117821d053e370408b83f302122b02b00c3ef17aa57f40b18b4cabff0bc477555fd87e230ce62a838f186557ee1aa8277053a3ba47778ecf0f561ed43d1869b1dd61e04347876d05d231f2afcc391071e055ca4086dcabef3b3c1f98ecaabeb0eb476755f388fa528c76855f187de190432282cd018a3b62a15c3ad0c8e50aaaf7d49b1da1523ea4795b0abdb10a476a55eb81720b12af4c15727722392af3c4ef09f23b54af2c5f700c6106aaf1d5dd055157862fb942eabbf1acc09784c0abbb17a4ae855db808a574aaecc2710dba241c41742ef9dd60bbc70755d7875a3b12aeac5e12ba710d476855d1809a5272ae7c6ab0db9573635c944ea7f7138c26e93fb28f5572e1f4874911d9572642d887cab8f12e421f854b26791b0e3ea863b0d351afe36186be8eef1d243bb55c5808209b2ae1c7d92b8309542d0550581f25412a5dc449297556fe37a816f09ed559e12380f12ace166aadec0370bbe56ee04195b9a7a609caadbc1d50eba14eaab0c7bf2ac1024e07d80fd005d02260498089005d56d60dc8749076d56ce2a2843f09424cd2ad8c6fd02e20dd2ad7c56103d156b60b795ab8dea13d2ad4c5692995569e4198824ab4b0ca436483628f331a5c4848798ab47178420754cb87a6532a430c59b2b32218447355a1a72e00bc19a8386ab3f0ce41e1559d8026039aacdc0b901cd1c8e37b83930e455296a5294a0ab170e4cac55599872605b437b8374ab2f1bd4ac6892111c623242cd820709e95656a1982670a7e03040e782cb0b8600baac9c6610ef156460c18504ab1f090c0ce558d8dea1c92ac5c16d2b0904fea14893525f611f49a3413b827e04ec11955898cc6197c63f55878aba157c2ab8bf4ab0b1f14a75c24329d5560e009801d01cd2c7eac18b1f09422c22ac1c4af094a354aac0c3ef039208caabfc56d0b4155f60e483c4aaf72bec2548d12aa630b243409530aaeb55d46c6555982e25562abcc86b10fd55de16480bd01720472abac4a11aad55c6ab88b1f095a2c8aab9c1c9287955c625784b11b1955be45b84c2aadb0184143556b8bda528aab4c7470eed301e2ae8569180d559e2459565914a2382ab1c55904865586a5093f10ee9557e4308904aabb) (q (ReplayFast.packedGroup 6 0x3ee4af78f511d7201147438df5052a3d4c139871d1f7b20ac3f195e09d0f01142fb86ab04c20fe4031945b2bce1f7c413840f0832138426d8485088240648048fe70a563a1a7a8d5ef277e3aa62378ea89e5f3b747a88eb51e5e0114afb95ed20053d461fc8ecf1ea23a7c78e8fc704b60114afb8fbd0d52136c1398829106220bc4478907125a1b7caff865b104d3d46b1195f71ea23ae480480452bdb136c9f5d4e104e53d46afb85f707f20fbc1f893bf1d5a1aa426d8f51051a16e42dd8345004a04d41668e4d1d16010c12f864727d6103a7a8c3f907de0fc402d801d003e01ac1a28dbb0b8224b416688891d16097c7a853bf808a096c2fb83f904e64efc418882b111e1f8c20795e10c3a1b3432c88269dbb3b3c1f783f12bda5864b118edd003e01ac1a286bb1f5e3f346fe8ebf205e00e4aea4eddac460fc414685f12c4a3a647d4961d1dba09bab14c0630326020ab12c3ef07e20a342dd8345026a57dc767962b2c4a3a7c7de96291cc958ae75c90091cfa58a602288e52c4f1374a70562587de0fc414685bb068a04d42f895f72c423ab472684dd11ef010c20788f71115588e7678f171e3a3a347989621808a5752b0fc01f0519587674c8fa905da3d72b0ccfa11d6a40a48118f2f008a57dc1a890031cf23dd426e82ed199957b6af695ef1f41585605c82ccac1f0bd4071560b8b7217c49fe8485083157be811846f1fed57b61f895ef2bda57fcb058faf1baa3ea4035828d05ca1a3c2d785b90b7609bc416882b11fe1f8c30d87131f521bc43b0960f0cce191c77c560babfe0114b0588e510561f8c30e86951ff1583e1f782c7059a02e417e560d8fc61872b05c0452bfe3bfe1728efeabff3b3c1f885f10bee0a340358ddaabdb57bc76783f11d3236ec74f8eb900d617dc146868f0b76187447a95ed08c63a92af6c3f904c23cdc74586472bda209a7dccfc71d9e11bc7dc55ef80f63b3c21d55ed8d663ab41f8847908fa3ac4704852b0176134422a801f2bd316e414655e7806e17dc031889111161fe441987e3010209c418f861cabab23942fb8edca8b700dc41488e49e6f0fbc794c653018a0b3277fc2711dbb20ac47bc7e305bb1a3c30e42db85de3b3c1f783f105b616bc2e685b10b6617b42f285e9051a016c00e801f00d60b341a28f2911ee3f348148f371d7e40bc78783fb0bee098401b864705ba09c441487df104e106c35984ef2876403a47bc3ef07e20d1416688f71e3a3a347978ef31e620fec2fb825b006e191c16e827110521f7c413841b0d523b7247bc7b5045e516c47b9023093a3fdc229845d1fc123de1fd86ab04c20fbc16685f72baa1f7c4138f5111ee3c2c242864508a63bfaaeac82911ea1874ae98eb90d1a3aa2ae9c03711c93d462fb83fb1ea1516e3da822f1f723f1c24e845308ba3ed27a8c7df104e23dc3248647090a114c7f34f299bfa37d46ed8df11b7637146e3864707f617dc12d82dd0d56209c414826e9e4353fc30e4eef8c8e209a775c01729390b6e16d82ee9dd322dc44c4ee58baa54044724ee1a7a6020a76cd3d304e13b5675a828f1ea137962c380f9042936c644a87e0953f2a7c1c88aa085b73b5476783ef0f6a08bc1f89453293a004c00a80170062015c0268053051a16e42dd85f10c5a0b3416d849d08a50b6e1f783f1068a36c416d83fd015239bc6f28fb91d52018c1f783f1068a096c76c87df0fba106c09481271dbb13bca1d8f289db31fbc41480810196571276acecf07de1ed411783f1093a514ca4e8013002a005c0188057009a014c14685b90b7618b41668453068a36c422f82db9cd23ed477f8de11d4a3c841fd825f05b6029c03181271da257126d8ce3d1c06388c70a8e291b62382470983fb04c2049c03180b311ca3b463f488309d9f0fc4765c61100ee0a32763c041032657a2743c3f1089e1144728c5b9003a0a32707c01d01c10bbeb078edd05de39443da822f294616c4775847708ba383c76c93fd085212726e0c5e529453336a7082708d2317dc20a42ef9dba1a446668eef05de3bac2d884e51dca137c770847708ba383c76c8d9b8a564fca177c691199a3bbc2738ed105de20c43fb945b1d0e010481b95d11c1e37042148ed51dba018c0858080999b3334aff945b1d0e01041778831100a57540a94ccd9d961a443d587a30e72333477284e309b23b4477085e90d721e143784ccda8b63a1c7678d9b2b8a20b447f86911d8e3ba4ae987611dd6176c66686670d263b72763c1871d961ce4a2d8e871d9e366cae288290fbe57bc6e0960d06963b1caf38ee107fe1acc775945b1d0e175412d8ccd2c163b4441385f72bd9579e35c95e70de2145c2b584caac1b17a4b0755efabba583a765c691028a516c76581931b82577476884dd1dc23b16afb835a8d2357fc177882f120e516c7438041106220140ac8ec50d223bbcaeaceeb1d9e077470796172c191a4634895ef0dbe0f647674ec5a8b63a1c2f085d51da210d477442efa8b63a1c17795c48d233b3caea8145043a089434881f91c1e0774a2d82ef05fa2e9a348d61d1d8e585477783ef0d220eb476280b9059a3bac3298ed908c65862348d45b2baa0514b0e835b1d0e1a4477485d505de0104138882f10ee0fbc1ee8ced029a0e9c5b1561dac2a3bbc348945b2c370d2c15256199da2585e2f49036ac2b) (ReplayFast.packedGroup 6 0x20bc3fb88771f72061c39a816903ae3d741f983dd07c60eb43b08ef90de23bf62e082cc9c4724946ed83f10c0e0a3402d82990526388c74c8dd51cbe00dc0c980830fe220ac1368ed5859e0b447288ef89c470fc414c82970c0e0a3400f805b0526388c2f080451dfa36dc13988310fee3b5277ec0450bc209cc418888f081e13741ad8ec587de0fc4afb83450d76403a74fc10701c1388e14c829705263b3c74f8dbb1c9a00e40c98fb90fea200c666815709ba3b147564ccd824e04a474695f71d5924966ed83f10c0e0a3400e805b00260a641498ecf199a24942ee8e231d3e36ec72680390326139c7dc8e87a81a103a711c5dd008a09cc41887f71d0e388c0c98ed58102043c7374e878bba011413988310fee020c711cdb709ce388a72bc1d701c1249674c8dd51cbe177c01b819304e620c440287f700fa041c0848e1d01c6038416781d7124a054c7ca81272bee3c5a666cddb07e2181c146801d00b6004c14c8293199a3a646ea85df006e09cc41887f71cae020408381091c3a07dc0704e578bbe375401b8273105e21dc41887f7003e007402d80131f36395c76a807d020e038c07082cf03ae3a1c7ae4ed59f363b547ae82e11d0d3b560c396029caf177c6ea803704e620c43fd87f7003e016c0098e1d05c6042403e81871cae580c0674e57814e02a477c8f371f15333636483f10c0e0a3400e805b00260a5c14c8293199a3b5427084db1cae3ffa76ac5dd1c4600e42078eb51122041c41988791daa09cc76ec1091c113b5607180e1059e075c1388e951d623a1e1f9876f07c5388e2ee8e651b7533362ee83f10c0e0a3400f801d00b6004c14b82990526388c74381f701ce038416781071d6a36ec0228ccc9d6b00e475a4e878bba3a1c6dd8e090072042475ac40f281a0202743c5dd1ccb01149f54e238bba1b2426d8e231cca011413988310fee3a1c72b8de89d0f0d74afb8edd1c6939967568e57abee0d72711c4db0d9207dc0b4818706ba57dc75695bd1bd1376e14b8f3d07e20a5c14c8dcb05263a440228607051a016c2f08e2304e2376c4184e23859e0b447288ef49bb71fdc040810f1e8d001e16d82ef1d0e09dc0034847830e489a221c893104508ae32488472845001e221962f05223b3c728828f000e3e146ea822b11f21fdc77c8f3d0f6a1e8c3d88e57006a397c1ac8faf0e7e1c747d4869b0d1e0b5c63d422b9d9e3e142fb962f0c3a1a3c7d44007851e3b3c115800700723c246ed8f411daa018c040810701c602ec7a284631ea5376e767829104560a3c0038f0900720fe472883ef07e2395c77e825f1cca020c043805b020e04241468e230b7617c40718ddb004a02ec7e683451f6a1c7478e8649285e1aacaa14e658f461ec40c98e6506b21cfc7e6871d2bfa0b4c7b14e5787de1e8c3d880631f7202040c98fc10e7e0d3c1ac8e571caa3ad472e4fc1830e0fc47e095fd1f870e4c1ca8c269f830c6c18895db193d3c2601c8ecf051e01540288ed51e12042470196291c453c26040808700c6064c7324ed59e82385c0318edc800f39441488dc507de372c003834f1b8e373c75ac3f32be9001e1488dcb0f461ec439f8dfd1ea2001c72882911b8a57fca1788f9111e103c2738db71b9e0b4cb0040079ca20a446e295ff008636dca1788f502420d346e380071b9d08ae3fc88fb052208ac01c80432bfe36dc1a983591ea250ba115c7f911f639441488ecf051e3c2476a828f0ff223ec7288291045608747e085f72bc218741ac81b10d1e3dec1f98fc32bb6371472a83131d693f0e1f883f305a6309c1c996069f830a3c72882911d9e3bf46edcddb045608741ac8f632c5a3992784c7f91122103c1f787a30f621cfc7e18fc71e123f3438e84e109ce3f0473281f717aa3d8a784c7f91f8e23ec2fb861d0d1e3c227e3c8fb1da93f0e47d83f907de08bc10e81171f863d646e58f411dea385c2fb95e104be0b5408486cd157e2aec15988249f873f0c23e8f09a05e3c247e34fc39c463924784c71d2bc13b567a98f410bee0b726f8d02f09c24062221d62f1f4209dc22190232c663c247678fc3052237c4031803904d60a3c76a80812c6a041c0848e3d01c602ec2318fe088870a44b198f09051e09ac76a96352c6e097c7678fc31be2018c01c83f907e21fbc3fc8891081e110c146801d01ce582c80984e109c640a41ac8e78ac1737c4115821d03ee39e40d88f7503260fccb0344438fbe16ec2f8960b0832106c7f08441088613bc41387dd0976048ca1d9002ac6f37c4117821d1c7a045c16a810915820fcc7ba56359be208ac117821d00aa014473c81b11c7a045c0c982d502122a6ab19cf371fc2118c8114e5187de0fc41638e51058958beb178fa10bb2408ab18c7f71f7158be2e785d31f5158b60d883f305a63ad60c98b3e9d0f0b6c7438eb50baa174c74c4eb59f42178475a4e8785b63a1c177562b8f6a1e8c35048c7914a231ab12cef905b23d72b11c6951cdd58761f783f1026a0d12b0cc16f2b1a57be9d98198abcf0c8418c8c94a8b706a40fb8168a77f14ac265512d89ce44b27dec0451f7a09ca7dcc06301053d466fe871d1b953cbe02081932b753b7608480809d0f3b747678e871f0a3e8474c8fa90bee3cbc6ea80371dfd3cbe7678f850bee0a5479e82e50d1e1c7413794ff0c353a1e76e8ecf1e5e)))) (q (q (ReplayFast.packedGroup 6 0x3ab426d86a90b8237c47458ccd1c061b7c48788b3098614649f98ea5016619246fe82d31d29380eafb8ead09b617046f88e8b000e0fbc17f8e95192a0f346464ccdabee333472683491d223a542e08df11d163ab426d8df49bfb21046f88e8b000e0bfc15c4de19c260d340c895f7068e385c6f08f3d1cb23d2c79c804309ce52147284de19c2e384c1a7834d032257dc7018e1d1eba37f46f08ef89c07388c7018e5d1bfa378472a4e238f461eac3c08e231c6a11bc7184e359bfa38d477b876d07e60ba413b8c569c6b04a435484e70086001c16b82ff1c6a57e413b8c129c6b0fc413b8c0e9c4738d47b68dfd1bc23c0a70bc347069e39247c08f591bfa37847874e139c860d1c7a98f7b1bfa37847854dfd85e658126f0c2770cb11c6e0c992268cb31c6c0034191832217742eb8fa8832302b40c885d90cb240ba38dc2d31c2519662ec834f1d71064674c834f1f5d02b605685e10bb63ea2056d5f70cb237840c88045015a1c6c71a8e0309ba4faa38dc71b04d657dc73284dd09ce3b148048025002e118c0718fd71e6e0bd26e5c01d01c536de00b802501c11c6e02295f71cf239cc38d8e5906963a0c26d86a91cba09cc4178907127a39f2663c0612b751c6eafb8e73008a09cc418888f0e363a0c26d840e8e37011472e8273105e21dc1f783f10d760d1400b802505c21cd472e83f30bc603840eb83e30ec21bc2056c1911bc202b4663804504e63974416884d1cfa041c38d8e6e998f02b40838191008a57dc139882d109a399426e8fef1eda402438dc3f31cad15561c98395198d02b60c88de10cb2041c02295f70e3602b46db855509ce4faa2aac34b020e57dc003900f0aaa37f26dbc0071e96372c2aac4dd0aa902b638d80ad1e8e11bc7a940ad808a57dc1a582a11b5a400c05690288e3739e472c871b054236da38dd5f71ce60d2c74184db020e001c2aac0611d6906466f086592bee3e846d18e1d1f2a397c0208e171d1a0644056c2730d52137c09483ff000e09741f28829106220bc4598805120e130426193c102ae1b7436f86f502de1d1c2aa81bb046e1eec39493b71242018443d82150fba02b429441918d52137c083804102520fbc1f88273105220c4417882d11662014483884d09864f040ab86dd0dbe15540c883930e360e546608f9129960b947114e8d820e01047d7834b1e7a3d74139882d109a3e441f98fa91caf0bb4711c693064d385e02095f71f2a0fbc1f88e17059e09c4417890710ee388c77c80b91be23d747d485b10b820d1400b8e511f5e0d2c79e83f31cae1d847674e579cae0f8a728c4df0d524f1a711ce1704d60abc17a4e17800e581477c82d105fe2aec60983210c7a307a6f0c26b2c3a17041a48de11c3a3cf47ae8df11df20b646f88ef91eba385c6f882f49c2f001c709c2ff1bd30fcc6094de1808a0d44afb8de11c6a57b47244de1826a0d44afb8de11bd239926fac00707e60bfc64a4df187de58526f4c04f1bd2403c26a945b203d37a602784db09c2516c7ff4de1869209ac003827f05451966afb800704ba17e46f083f9008a37d41a8961d026a1a941a488e5105220c4417882b273e209c3fb888f120e1f8c70986591bd201846edc0811bb60a1232cc04f000e17e4207861d0cb206a40b481f71be137a66f48dfd1ea2136c36e4e139c6a392470b84db0e3a1b726facde1008a37d4472882b0fc6001c2fc96230c3937d66f0804511ca57dcb13882b0fc6001c2fc861d0d2a3fba6f0ce1d1bc209bc16796052c493786417882b120e1f8c7d4868f1f52001c2fc861504d609fc30d8de12c363eba6f6c2ff1df13786afb8f950e3a1aa479e83491eba397c26f893c9bb70c6430e4dd5804a0d126e7c5f70d1a18726e3c5f71b75371604094370c3936ee34a861c80070eb40014d9786220c6c64e49259c263cdc71447998d1e186a1eec5f70c390dae18c832116a50bbe9e995c485b70e3c607400785de0b6c00382930532376c4928e231baa0dac02280391b750dae1f88607051a0074009829905260f7475f83511d1a3a541f9836b0f32041c07081f71b2d1e661f882930532181c14680131d2a36ec00e805b01021fd443b8799043a08bc14c811e9b2f3ac423c8eb88f33038407181d703ee0b3c1f18eb10ac62bc21b5c3f31b76365c30a83ef045e0f9410e83f1022e3b747048ae115a62ba41b5863d0c7e0ec423e8471288a2be43e186710f310f762f0827307ba0b3c17082d11ca23bda1eec82f10ee20c444787f707e2181c146805b07ba020c14c82931bfa0d446e38dcf07e6373c1f78de11b8a0eb417a8c369bc33cdc6f084631be90f7614c81871daa37f41f8829906a2371c303828d003e004c1498dcf07e6373c207816903ae0f741f183ad0ac637146f68e5103ee0bf276ac18707e2181c146801f00b6004c14b82931daa020420781091c9205a40fb901f06ba13547624ed587e20d440c38607051a007c02d80130102103c087810902d2075c7848ed51c2a3c540fb83e30ac63cb2784c3f1071e0c541ca873519113b561f88607051a004c0c3801f02d23da40eb83dd07c60eb43b085631daa3c140fb8e129dab178c1f88607051a00741f782cd0b823b3e39a86f09bab388c4928ddb07e2181c146801f003a004c14c82931d9e0fbc7c28e991baa3ebc01b85e306a23c5c76a826d1062) (ReplayFast.packedGroup 6 0x32cc28d8e3b203a0bcc3478f731e0e0f1469c8d0707e60eb47894cb38b16362c6598d2e8a373c343478e471f9a3c0428d4f0d8b123c3273bc7b30f421a6c3f387af06b20d4c39f8e770d1e40cc7ab871d18fe0c7469d4e779cee16242c58d8b1e1b15146c74e77a03a40847a7868f0e3a364228dcfeb0a3640323fdce771d02033c703858b0b1e502c2338e6c88d31a340858b18819f033c2348f5308fa11dc7c940cf88d21f9c06785d31ea63eb2067c7e708d23a040678ebd1f0a40347b48f0d1f2a162c2c7844f0c823d4c7d6803f0ff6222420784db20591fee12f87fa86470bfc1914f958b1a163c2fc85f71f951fee1ff88270d661aa479a835120650436030893e819f11a40678f53021a407423d8fac821b11f423f8f9e819f1f9ca22882d11fe20c43fd82e3007a17542c4858b0b1e11442ba8573089e02940eb87610c82033c08696111ff511a62348f9528b63fac3d487a11eda1e047679008a8b71f9c2ea944510561f8c347846b1fde1872a22c03d0baa0b8c13853c78bda514a58cc58d0b162c627cacf951fd6117c7fd53b7890e1062816c3592065409e25c8c729f2b3e542358ea700aa405c23e8f8ea02f17b4a4e5013818e08c42c6821f0b163f5408e810d1631403e2fc806105092c665878b1909722c52804c4651f59401e2ea82709f973f2ca3f8eec9fff17e42fb8fd39d1251fc7514f959f2a11a2729c58d0b1e17e42fb8e5328fe399a581c48702162c0a234cfd308d23ffa801c1ab28993ffe23a8fd49fdf16342c785f90bee3b6ca3f8fb6915322a42454f13869a0d4c7894fe58b1a163c2fc85f71faf3b4ca3f8f889fa316342c78ef128fe3f427e9cfdf08d6407270bc5e11c2d3f362c5858f28153b3eb0b8589043e089c2c5949b1d9d106603285ff08313f1e3548f4527813f06266944b003e16ec4274b038b1a162c2c78b0109722c0a7d7c2430f8a5284a3087289f4b23144084e418e2651325cbc16f04861efca4c94a08fcf2e5c7f290270fce118c7d247e78f521e842c4858b0fce3ebc7204fb58f521e842c4858b1f5f1e042b94e419c82401c3f3902d204e2e5c7f287a90f42162c80b877f09ae359e28d876b1acd3e6e094956e9c83162c2c684cd289616cc77547e7972e3f94813846b2c2e39020fdc7e71119077e063821f044e162c0a281df03f6146c26c8bee9f2b031c7c8c589043e089c2c58ece9f0b16342c5858f08a2113c01285c109a52e5e2c5858f172e502c7204cb3862e32ca7c0cd1d1ade0c5c6564f7b9eda1ea43d083590f013db62c4858b0ae53da62c5858f018a194c22b4b97a04e11f47a98fa496f72e5c5ca4b778b16163c5bd84b916ed3d8e085848715452e5e2538b969eb3585c3c04f538b16163c228844f002a16c4a4e40f7895a2dfa07ac0f501ee1f727a8c91d0e513d2e2c6858b1d7d3d1e0ab8f45a9021b7a7a0c38707120cdc14585ca9e6316242c6858f16f22e342538b8e9e4b1ea43d0949b0f013c763d987a10d41243648686969e1753bc3ba4f099db2021a781c2ff05093c062c6858b1d893bde09392271dbb061ca264ed58d72512a767c1f90ae93b1609b84cc9d7f101ca074eb19c4e51fc7084ead8f7e1de2754cbf50a8e2fba752c75d03aa0f1274cc55d1d2b1c94a3094a09d23099413182a49d1b16042ac86d30b2e3a2ea3087249d07085ca594e7d80ca0a1273cc7510a6d39ce32984549cdf173c6e78e69a9fe09c20d6c1870a2d068e0d681a30465397e2b981cb0af939762b9857d1cb3072c29f4375aabe0dd272bc5f700c6106272ace5103ba245440293c09c9b1d4c3c04e498bf255b2721c5f70c3d38d637787809c63030c06283c49c471c3cac84e17808a09c241cc2bd03a20efa356c12f06621ab41384323850a0c8c42688389c2b00940734e13866223546fac3d30dbd37c63e3892587ea38243924799804a038a39bc5df0d5609cc19786ad824220a21f2c4631c850c263f5887c815f02bc7ae8f7b08de3da2057ce03015a02bc70e8e15008a17841f282711052390c420830908c624921f2c2ed1c8502be70180ad1bea02ba195d6051df102be72f80411e2e001c1ad8363015e3ea42ed82ed04e620a441588410fc60c2477c8df10b62170437887130e6e3e842fc87988613001c1d686471c4502be72f87611f5201046d185db05da09cc414882f105a2104090887711fe02bc77c83079e6e3e2c22e8f90815f049c00383e5075a191c15b82bb06620f7c1f0832b0cce0c2418380af0d5a1ac43e581db06de4f8a6facdf51e6211bc7924df5808a178413988290242210470b8df5059e0b64b028e549beb37d47098e549beb0eb46fa82b7056a16ac006c00d0661385e02285e104e620a40908841000e049c70b82d9075a0cc42d58e2385fe0ada70bce171e6e388c79b8fe708b23fe2711c46308de3f4a70bcf0b08de3c02709cf371cd2118c73e4e09910a248a701ce031d3124064838900904b0cc442c88249c073aa475c4dfd87c20cc4439c12110e537d617f80069bc30f646234ccda90a1b7a3f6c5b10b821bc20c8c7ed112102b6afb80ad1bc23a6475681911d7e0d441a58e4d1d223a5426e8ccd1bea3a2a666cf371d4a118c75c464987a633b20c8c0ad1bc23ae405695f71bc23ab40c88e091d321924b0e8e4d199a394474a4ccd8086136ca424649abee)) (q (ReplayFast.packedGroup 6 0x213c0418187032611a47a6484f8fde1f7c72b84871ea63f6a2f8c84707363acc6f78ff50baa00dc2f887ef0ff21f7c47d8e57094618722f8cdef00c617c44278082908f211c81084df2001211e27284d920211c6e2c6858b0b1e3b54266944b004a170422b884709ca3b0c7008fed0e363ff2423ceb31bde3fd47ef871b890e574c72b86dd912620c22f8cf4f1bde134e01a962889831e842c4858d0f5e51547b0405f923e377c02f85d30be201642e6949c80bf185448f8ddf0dba017c260851b1dae05147bd87a10b1216343d7858b1f763c741478ecd28aa064c28b8f310e7e3b5472984b916f62dda260c91f1bbe4f1c2f883f90dba3dec496888b0fc60e6c2c4858d09821c6c28b44c18c2a247c6ef851b09a6211a02fc615123e377c28d81450dba3dec0aa8e5307fe017c7e884c11c4e01646cc4e27923e377c30a851b00be3f442f584c102aa394c1ff86dd1ef60514a4e8d998be224b444587e31b3251341aa94549b330e6c38dc713285d13060aa8e5309ba389a02fc1551ca6185448f8ddf0a36137c0aa805f1ca505562c6858b1f81017e201871b0c2a247c6ef851b09a61b747bd80351b3215fc1ff8eb10e261c54a268187085217c44968889112222cc40387f90982130c0aa81bb00bd3ac636e8f7b0736187c47c888f125a389e21485f09bbf16342c78fd2923f1b747bd839b123e369601b85d51dfd247e2c6858f1f9523be32086451b163b6a2f8c58d0b1e3f5a269c129024e134c72986c50be1213e0c384688dbb10c47dd84311dae1b742188f650d2a0e6c2ea82e11e4209ba269c58d0b16048c09484d31ca51c6e2c6858b0d521aac729940f0be11b761488ea28be316342c7871a80bf021c041823900be01747d284f688d316242c687390a2d0e6e2fb85f90b12163430a839b109e3f9421b8f7b08d2033c28d87fb1d623c4c0d580370a2e3e543898f6888d317dc2fc84691fa217c44278fe508523b5c1cd8d990bea17cc2d185a90b1a15fc2c58035123e3c4c1398829106220bc09088b3100a241c47786dd1ca6587c26646dd8252137c260815709861b7436f816f0e321d1ca76491f909e4f1c7f24469909e3f942fb85f90736168c39c8ed52bba51347298f7b030e04a401a846902ae200c417827306aa3c4a234c84f1fca5774234484f8bee17e46ef884f09ce13747e88ed51ca5213e6ef85f70bf20e6c2d1858d0b1e213c7e88739123e51fc77b834b1d91247e6ef85a3073617dc2fc884f1fa21ce477b834b1e3d23be1b383771e3e049c197484f9bbe010c7138f130bee17e41cd85f50be6168c2d485f1290e1c644778ed7109e10c448f805b1ef6043c75a48ef8086103c44689070dbe521c6cc858d0afe163ca3f8da511de217476383471e3d3b1e021840f11120484093832f2b32489a6d2c58f0b1a51fc3b28f649b3316342c78da528fe3662713c5a327d5377e2fb85f90736168c30a851b0ff63c4c7808f07008a394caf68fd096cb07dc2ba471b9e3e51fc764439b8bf217dc76685a307363d2c5b28f7b1bbe389c72981290e363f942348ec7069e3c4a234c42908d11c6e09484dd0e35394e2c6858f1dc651fc7df4e279bbe0e6c30a83510ff5377e2fc85f71d9a2d947bd86151fa21c746ef80cf0a363ac478980371ed23e526efc7a10f5e185439f8b65171316242c6814528aa145a5b2c39b1e9617e42fb8ecd0b4616a42188fbf1712394c5b28ddf1c4e3f4438e8437290e3f92713c39b1e9617dc2188fbf1712394c6ef8b650b4610dc7f294e116ca168c1a782731e25377e2fb85f909ba137c7f295dd1fa12e260d48f7296cb010c21b8fe4873717e42fb8ecd1f06394c7bf8ed70736010401a8f130522377a1cdc5f90bee3b347c18e531efe3b5c1cd8f13052217e42fb8ecd1f06394c7bd819307363c4c7cf8f7f0f521e8411387af0c2a513439f84690dd609dc1e18f6517122d0c1e88b6488d317dc76a8fbf0bf23dec3d982310f42087c30a84dd1fca585c7dd8e2702323e5434c84689eff17e42d185f10b1a162c2c7947f109e10c47648dc30852007c09381931fca489c26e84cd1dc50e6e7c18e530bf217dc76685a30be216342c7827310621fdc1cd947f0862370c0c98f7e873717e42fb8ecd0b4609cc41587e3105e219441887f71f063e7c729822d0f5e0e1c7f78f7b03265134389862307360c840434fef8bf217dc76b85f100d60a327cfc0a328a93e0e30a81451a5e3dcc0d482ac9eff213c02d80829ef716342c78ddf28fe370a7b9c5f90bee18540a28d2f1e26033c758944d0e263e547b48045006e3f9421484371bbd3da62fb85a304e620ac3f186230d1a3da47f284291f753da62c5858f08c6502c7f74f618e7e145a766c58d0b1e3d0ca3f8ecc9d6316342c78eb09eaf4e7c3f74f138b1a163c7ff4f0d81720b22783c73920053bbe3fc889c9cef0b847b04e07a9361fee3fd8e809b7717546dd47fb819e381c2c5858f0ff611747384d8b8b16163c05d84568ff7502c736451b9a5e1fec28d8e812c2e398c2c5858f2816118c736451b9f6a146a697c51b0ff632ce0fb85890b1615d23fdc51b019e3dec7034771835251323b5c25f0b9e3bba28dc7a90f421e143fd851b06b21dac81990210ee23e0a3b5ccb30ed61dbc7bf4cb3a03a1db47b9451b8ff6033c3f387b30f521e84113869b1cee) (q (ReplayFast.packedGroup 6 0x6bc0ef80111f59115e02093bb04e500460d781df1f2606bc0ef858b0b1e185400880cf1c421174a058f8e802306bc00881df1d3a017c02082e51cdd077e008805f0f661e842c4858f0c2a077c03184bd08d200d42f885cf0d32115c6e7868d11f2350c6b487f70952020222bc39b08ad17c625e81df0bd257740088ed51ff611a402f8231043e40dc08c85f1090e3d4c3d987a10b1218547168fdb02162c3425386a1202517c61cd85890b1e395c6a08aff0fbe042c25988f51c1a175430e44bd8c2a381a22bcda51d55077e30a8e071daa57746f585e9293a014c6da8ecf1ea637bc0ef8de280233b541188589043e163c30a851b028a11a400895dd06aa515478e8457097a37ac6f3811f0d2a2c646a184a91ad112f630a851b03263d347a48231043e047c34a810f1631115e118821f170a047c223cb6b06422a92008c6150a3611a40d78ed50022017c7cc81290522376401a83551e7e064cb1487f51006055a20dcea917e106be0d78457088e174c0088615097a146c2348043025217c42078891100e0a446e9841b1b6912f622b844700be174c30a84bd019e3834b108e46897b174c23480430252103c4488807106609cc25e45f18072017c2e984691d0e58a225ece0d08363a5a0d7c4470ba618540d78045097a38640678469081e22444199444897b06bc02285d30c2a3c1c3fd846927d506be22381af1c1a0d5470c41af88ae174c30a80cf007611a4094840f1122201c0d78f3b083707740ac41af80be0e6c2e98615019e00ec234840f11161f8c30f861d0f8622443fc888911661f7c22b81290d9215fc1aa8d95035e36fc0318e571f72106c75a866f0312063c278958d01e22464491881f11da147c35784c288af111c76a84571c6d12ee460891888af1854067803b0ba611a420788911066201c01d82731d5e0d3c7b78f2b03ba4f7a223c05f1daa111c22b84690086174c207888b0fc6371c7f844578ba6185428d87fb1e024034b108eae888f115c223805f0ba612ec2348043081e224441982731d7912ee2e985890b1a18543fd8ebd008a09cc7de88310e261fdc28b818703523ee46fc44578ba6185428d8469008604a42078891100e055c0c386150a36010c2e98469081e222c3f1839b0be1111e2e9839b0c2a111c28d846911ed111e02f85d30736185422b844711ee1fea223c5d31cca12ec23c84468977174c207888b0fc6373c755445780be185423484d50ff6115c223c5890b1600e40228dbf1d661dc40fb844688af13542e983fb0736115c25e87df0976209c12d826106a23a3a25dc5d3073612ec359841b00c60d446e48e8f0ee21c4c7de44bd8b12162c414827316ca3aca22bc5d30c8219146c595d51d4d004602f83fb0736185400880cf0a361fec7088e891e02096c2ea8ee308ae12f41a88ec90d66211c769871b04e63bb441488ef104d211e30a80110ff6033c7088f011dc6115cb0b84bd9de2135c7da8ee688af185400887fb019e384422b8ef11e023b8c3d487a10b163f347da8edb1dce3bb43bf8d6688af1854008851b1d12175422b8ed30e364faa22bc6150022146c3fd8f072bc50046234884700223b4c2e9922708d2017c0088ed30c2a1c6c2e9840f11161f8c0c3944d0e265782223c6eb0aed00464278ee3108e11a402f84572bba370c76f80351ea63b6c00885cf1dd9004603183fb073616342c5858f090e295469e8d3f1cae12f444e88950022111c4744457909e3b8c234805f07f60e6c2c78ef10ba21aa476f8f531db6121c52a84371b86115c72b86410885115e01a805f00c6213c77186a90ba2211c23483fb0736162c2c78a551cae34fc44e8895002223a4052844708ae3b6a427c469028a017c116858d0f5e162c2c78615080e12dca07838b109e3b4c21b8edf1daa512c26684c10b8200941c684571db6121c69e8ccf0dfa05c4a4784f4909f163442384690b1218542e9871b1daa512c77886a5290e489c38981ac908f16342c58129024e3b8c75f8ec88e37010c022851b1d1111a648f884f00821754234805f0b121634581871b1bb209cc41888470fee1ce40d68fb88e373b5402085d50b12163426e8deb0e3609cc39c88310a2e1fdc9e84b03909e175402f85890b1a2c0c7de87130146145a581c84f00821754234827310561f8c1cd861d1f261a347d641af8b12163439c81af0a2d247e427804104d611a40a2805f073616342c5858f16063b4c7d984df1f32101ca0784cd2896048c01286a50b82115c7c7891f1bb20a541b04b03909e09ac23481450b1a162c2738e85080e503c1b1491f8baa096c1fd806304e620a43ef87dd104e111472b484f88d21854427891f1d3a139c761491f923e2c0c273828f1de12c0e1478ed2923f0514581891f1da52c0e0a284e71de2247e14884c0909f213c234805f1daa3e647578ee30ba6010c1aa82910e373d340a28deb28aa1c6a427c46900be137426f8e9d1da63ecc1488355108f211c2e78fac908f376401a814528aa3cfc38dd44d03261c4ca1c446988d216cca2585e91f6a211a234d5d100be16342c5945308d240dc38d8eeb09991c6e38d8deb09be3b3c700471b828a40d47a98231043e1c6c7068ea71d5e04645818eaa8e37175438d95b91f711c6e2ea839b030e09cc41587e30be3390430f44698e36211c2f884d91d5e37ac7f8803700c6) (ReplayFast.packedGroup 6 0x5544ab441eb83d608140f64207808209c20cfc7a70f3e38d20cdc72b1242203c0cf82070335537e0dc9472a9bb08340f34edb8ac2389c9f88edaa9670c7418f8afaa94f07349c854458f8e50926cbcd97063a0c7c1898ad2a5634ac4952868f254542e685c9444a84b0904a12548f8176038a860cf83239211c48605487a3c60bac85f5481897206baa2dcd3109423442a29c1d5078d402680491d9239211848f65445a3360b5486048358bf2403c41a861ca1730bac16b90b8a3531f1c12091a8a8732c1c2508b1ca333478c16b9198a86f09047a8542b8486507637b8e8ca81f34c41878cb49b2f365c57c830f15b53d5e01a8f56a7d74d843479362a7cf1a3c98453df84a23c729e8c4b926d54eee9e893baa2c7458c5bb918ea7a31a54349918ca77745fc347917ca72b1bdc0b693e2a3e71f14121859aa3b712847f2419183223aca453c8a71241475641e889327b53e7e7cf869323a93e7e7cf91f0a3ab1a3c8f051bd9dee02748d7cb3f062e2ce28d6c0631d6946a6acc95c907e9461e1c88b3aa1c31e7c3d686ed0c6a1cfa861c2550b6216bc78e4f5187ea3d444404fe584823f9285ed4990b3540d659f8321153540ce2fc861ca05b09247f250218a2231d2800c229022d221ea3d93e7110d3f963e694a7110d3efea1b80809ef70c8456640698e9601a278ed4c30d093bde77b8319062e2b0277bcc1306422aea718c5b11c623efc77b82e905ae3c7416b82e905d616c42f390e11e1a48f277bc79f1c623efc7bd87a704fa3f94629900107e646a42f187811dee46b2800c79f0f4e46e42f18781237a31f431a8c7b0da631a27f2c79f0f4e3f94800879f1ef61e9c8d483f30cbe38d462b501381460ab2800c79f0f4e46e47f2c5e30f02197c7f74f7b9ef6178c2f591b905d23f9462985eb0bc646e480086ef18f940063d3876107b23bb45d981c906960f0a7f2cf7b0bc617ac34991e09ef71e9c3cf878104fa3dec174900118fa1db47f2500184fa3dec7f2876d2001404637b8728a01340248e28467237d4026231847923a940061748fff8f4e1e7c3c08fef98ae3fb618b8c229fcb18dc8f94f7b84fa46e42f28f7a9faf51842cd4fd383920f0a7dfce3104fa18dc8f84f95959e0f3455f4f7391c23bc648486969c633dcc7188ef105ae0ba42d88f949de31a3c30a8c531f7e17ac7e991a1055a0a9403585af051a16c43778eed06663bc27e9c5eb0c2a0ab43768c7b072a2d2c04e8fcb95960c5460f4fbf8d1e1e7c62986150f4e1eb43c0873f18fa31ec7df83f30eda09f48d64fbf84fa46f438e91a09ee716c47df8f731f7e1e7c71886150f5a1cfc13e91bb235647d41f9871d1f8f34dc7e0c31d0626327a7dfce3104fa46ec8d583f31f3e314a78fcc55062e3082718c5b11e3e38c417482d71f2b09f478ecf131e1a465a718c68f04fa38c42f48f1d1ef53e0e237847721793d3e8e0847d217d38c67ca86150b621e9c3cf87810bde31f47a7876d0f4e479422e847723b6430c718805327fa3e0c7bf4f959f2a17a47bd86ef1dd93e563d3879f0f0231f47768f4f9e9e46f27c1c4932a613c7e2d88f1f1f063dce2f58f7323753e0e78f86150b6209f48dd8f130bde0b4c8cd8f8305953c7e78f8f949f7b02e40714f1f84fa46ec3778f9f1e3d3bfe37b885b1dfd3ed65d08317174d3e7e34a91e29f2b09f43d3879f0f0247d47ca91e29f071e9c0298f829f2b1a5463e8f4f9e9e31a27c1cf0d1eff0f14abe81d101cd3c762d886ef1e393dee8d7846f23693dce78982d31e1a466a7b7c0391eaf01848078f5701013da602380e29ecb09340fc4f618086139c35593dc9e9f1b4c79dc3a918f53cc6355812706613c7e3d38eed18fa0d2c62983c307b207245d94f1d9dda0d2c7784f139e260ba417390c09e2742ec17591ba9e0f049c0ef4eff92321c926edc06111122244445939f0ff21f8c6ed4ef78eda31f2778c7a707820f0c06082c89ddb31f462183cd18a53bae77582e905a64952775d2dd05ae48ea3c4c2650f1101f601b807c9dcf137c7e346ad8d661ab2115c3fd04550d0e2e383429d1b1eec7464e558bae395216ec5cf05b93b8e25495669dbf174c7de4edb8f7a564a76bc23d2b5d3b4e3df956292ff08f44bf4ec9808209ca759c5d3292937961f68de49d630b7ca154ea981f2541a74bc1c129b93a262a7941c8b2f16042cb4b9b82fe2e6a743c037200d3a16b0b8fb49c830f4cada4e37849e55fa716c24f2a5d389e11e94f4925b0fe4496490b84b6242a443c7cd110d34be0a28d2e9c2303fc9f04e078b164e526f7c217044604726efc5f70bf2486a6e7c0190036519a6e4c05328e911a626f84689b8714ac22a4da58a8651ea6ccc6010c061eda1b9c6f706e536562b694f09b171664ab2848c9acf072c29d4d3f8f5a1e9c3639466999f01c41194b9b85120e225bdc24d01fa08ca5bbc4e109ce461a5b2c5f905092c661a481fc80fb3b6403e4b0382ea5232552c58f01fe08ca52ac2410331260613284030c224ffa4bfc5492941247e4bf89810b9523de47b847908c64b4a47bd2bd08ce4ada477c5810b0a35ea427c6810b95211e35d86f0859702e4165477f8f3e1e9c3bf471b8496537c04e80d701a205cc0d846af847653da2f8c391071e2e6a25ec7c52b1911a60208fc683bf1aac19741af8f8a090ca8f95ac8023))))) (q (q (q (ReplayFast.packedGroup 6 0x12e448e8e072ce20e546274fed9e3e5a6c60c96a92b225a0c7f686d30ac64acc32f839526e215b426593d1189d3fb67f696738f4e1e7cb3956ab8712306478f87c32d3654c4718879f1f6a08dc0a696ab0d921bc4b0c83952d52564412a85652d6212e4627856b0b415ac6ad684eb117a230ab55d69b1f6a053411b8f1f0712306437a87c32d5658641ca8c1307da1e9c3cf96731d1316143d386690ace3a2462796af186e0ccca9656afab961d241e989290ee93a262c28e890e8e5ab646788f2ad571b4c7ff56a9830e164428b4c1998320c5c62652b38da6197c95956a7986e0c5c608569d9106206ca3c43898712141cac843899c621ed43d387b30f3e19a43d687c904863c7cb4d969d1f6a12b42cd88db11ba2284489839d07124f14132944906660cd4b538395182626fc61b85cb0d02192c62494d90826388c268964118ae155c32f86d30e921dcab53d531095a090c3e4859b11ba244c46f891d2d463ffc364834f0e4e1854b52c0a105595a8e3e486d30ab25a4c39387910d1e1dcab50c31717415a7e01b93d51d0d5a763cf969b0f9238c43da87a70f6619a43d6855b029a517c46f88db117e21a4450839d07124f14132944906520cccb4e8317137e30dc2e58e410d02315c62484a729b2104c7118781096e1b24275569d9822484c609569b982e0c5c625484f8d06213aa98c6872a615a660dc881ead2f0cec1e1569597660f6463e56938f761b4c3925691872a314ab47c01b0052039ab46c7b50f665a2e9bb81688ef315943e186d30cbe0f643bc9689a9de0fd2395c91d0e561b24ac65687809e05a2b42c6c90d8d20de41b8330ad071e9c3cf8780abdb57b446e89130f92197c2ae93df0e3a1de2b40c53f189d59fe3cf87ad07521b9439f4c339f8630ca7abc16d2c3e57d47ab9010acfb09a420386c50b9554feafa958b2a7e4042b3dc96f12e2172a4f0c9df13c2172a4e1c9c11386172ab3cc9d113aa172a4e2c9c5138e172ab3bc337070d1cae37e81710f4e1eb4462885d0e5559d619b94d2a933090c0a6949928bd59ce3c08c56ace305bc0d7958d09be42f23c6c27f2b611cae27a9559096e0ca436347278e561e34393566f929e25342e5566d8d921e02b26d64d194159565668315184158e6b1c8ac8a33359548cc56658f7e5992b35c3cd0e921b4c3ba5669820a08cab33c23d156159862c89660accb15742c95663813e046ab30c4af2c6d38c6b258e30acbf31446248c4f048658bcb2ed5651d51596e121855709ce58b2a8ace972a2a3aa2b2cc53f04421412b2ac2e52ca9595e121816d2c5953263ba94c903cd5936b268c9eacab495416891e29b1712846c5565387ae0e54493565180f6104c21d4fe5872a3f92b27c12908ad58ce1ec8bb0ab731eec36995b8a19f03341ed814d2c6542e686790b8ac9b1b4c64a564b8c621a72b24c2431d1a1b4c3c88ed2ac8f2a741878aa0ac8b304c1ca8fe5079a0f646088ba103920f0c19483332bfe303a870c3a921c1590e1ce9534ac8315bca5a563f98920c5460a563d98460c5462b563b96720c5459f563998a20c5460e5637958612845645635abde1c92652c4a5194958ce332856903d653243bc562f8f8a166ab16d4990b2954d619993c49d5b08dc3dd85612a6a3ab2b14c09f2915589e0b884f49eaf3d5c85e54e9a9d2562ab12c07b054d51c6a388598a807500ca504eef80c657947778080ac47441c38e910aac43475473e561f82da1f0cac5958f0d2a203c4909010aabf0fac37e955f2b6158763df85592941586e1ca838f19cd58462b083d9110d582e21f9332ac0f0e448085603866650f2b00c20d128157fe0b68372abfb02043f887e0abf314f429b81cf287557de3e295f584862182af6c7c90b35578e0b68198abb71f242c954df829a0f3ca6f55d78ad614f2aeac3d9186957262ba8782ab8b2cfc59c83171695547ea8f8313063a2d4aa8fcb71061e2d5a861c5f71dc938c671894f70142430c16882e505c216c4a8f811aab7b3efc1ee55bba6ee0612ac9c6f707261ca29efc7c91ee6166a861d4f70b6216bc050959321864f7c5a550c3a9ee0284718826b0c6e0ab41d490c2ab5f56c42868c6ea18753dc05090c32b2631d41218e3104d618dc153827f055a31ec1ce8c312b32217c63488e3033e165c2ac8c7cab2738c413594f7014218dc15683a929ee028431b8e312b2656bc13582ad218656ec1d38b48ab77028431b82ad04920e741c683a7033e2d3459d8b43283a2d3aadcc5630ef156d62ae8c6aab2756bc18b8e3129ee028431b90c32b2656e460e826b014218dc15687cb071a53ac1ce816d181d56bea7b8e3104d656bc0508637055a0e9c59f548b81fe522a784c0371e1156bea7b80a10c6e564cadc95af2b6956e63498695215156d6a7b80a121863142ad7d4f71c6209ac0508637055a0e741c687c929d605b461355939c6209aca7b80a10c6e0ab415381070b9a16bc01b827110621fdc040805b073a0a329dac6f702da4ed2ac8cc512aff0c5c60e556f98260e5459c556d83aa07342685567806e3a1c03193d4aac706749d98724aaa3307c18a8c528713060c1c45543808a09caa98cd971ded54be17282d1247d547e786923eaa0f1e9c3cf8784a9ef365c77b94f59f96314aa76d5d710594e669cc81109cfb17fc73e4e3584760f6449342058376) (ReplayFast.packedGroup 6 0xcdc3739129030605ec2668d3e876b0e541da816b2ced12f60e18521016258e412181791c6219a4aa8867f2c7e03c4254962f11be236c48e88a1091a12f46198fb518320c5461344bd8a4258e412181792aa219fcb1f84a92c5e236c3e286691dc610f407885811c621e9c3d696ab097a0e5460989bf07da519cb3b816b0442060c3f58c4d035e12dc28e9680897b1eb4b5585212c72090c0bc95510cfe58fc254962f11be21743e28e310f4e12f418a89af2c8a308ca339677066e1b9c0b5835f028a42f225ec7ad2d56090cb1788df123a1e9c4df94672cee0cdc0c18c4d035e12f425b96848a4358ec54d41c3acaa3152058c38d2c7205e471880b115962aec4a7894d1582519c1ce8abd02da1bdc0e18ac4876b1f1412185812c5e40b485e88db03b21faa0e1c67f15861f14121879f29323a345568acf0dce44a456396612cba3692058d6390f8a090c1c6858102f238c433495510cfe58fc07884a91dc658bc46f88db101a217448e88a1091a0e747da83ed062a26ec4df8c2728ce05b437b958b0e560dcc8088b0303321fac47695e5024e02c41da8521112a070a7dac2432c5e237c3e289af135a303ca3395f50e565882581cc4b0712309a1a0c67b0f4e0724abe83c304ce0b241a08b029e3b2e9c18a8ba098331f14a9f4c158cf61e9c1e183c504d20cec1648b038052519a4dec567299126e61998386902b31a4618838982da52620bcc1790712144c8d74179871246bc28a9531071246bc12891bd074e05e47da8163288e0e66114811e82f33c7c0bc87612b220e64b5a86f7071246bc1d3969b0f9246f4a98823d0ab6517c46e940110c60aac30a881528c9218e12887b50f4e1ecc3cf9449051a01bc0ba93d9046606c406381b3028a079240ac7a70f3e59b21ccc389235e0e9ca988251237a1eb40bb94d303620d447ff4179ab220e248d785152d363fbc2ac87c90b0254c41c491af04a246f43348f1f073220547da84ad02c6576ca23945711b605e4b5b8c192d4e1bd4ae54815aa620e248de91af07321b4c2ac87c90b0209443da87a70f661e7c33487ad28be237c46d88dd123a21a448996a3102a5ad41f586f707225194b5788ed0c2a5a9c3a382ab189e512414681d5160520560bb96a8873315641c683a32d6a1bdcb49892111c612b4aed4389871214441cc478d982a312237cc3ed114203e4a6c95050fd6018c05895fc87330e241cc865d8dd65a0a1ccd69b2b22090c25687c90b363fbc3c6868707120ea4a988815049a56443da87a70f661e7c050863f0556512478e838907521eb43cf863f0e7e54c405082ad069e1b242868c190ab2237448988db0f92160438986690c8219349d496a70e92572c76987730dfa1be437d83f30cba26e44de839910c623a2b39c5c30d091e361c483a92b22090c25687c90b36237c42e96732d6a05b4a75807b0f195ade3d3957d29ba07e23c6c3890c7e1434155878d183159ce7f795912d3615641c483a90486205425687c90b36237448987a72d665a9c3a483890f3e1eb431f873f0d92197c3b948159f6a5644b4d9673071a20541c4879f0f5a1bac959c63f0e7d2056ac88fb51fde5ae4b4d96730f92517c46f880d029a090ca9888152d6a05b41c7819700f64acca618c48a5675a6cb3996b5071e304c0b683eb0ab61f2407c96b703664eba40ad673071a1f24a2f88db10d2237c406855b029a090ca9887a70f5a4accb54816b0442065c1e1807b2d4e0f4c40a56b9ab223ed47f7969b0f92517c3d688db10d259cc1c682192d525ad41c789bf1376085c1c48e312d6e312434186810b9618fcb3f56b7ad3659ccb5a838f18261f24a2f816d07d6236c450855b07121e9c25380f92a0a4ebc21e81bb0372313cb53853f0786143426756a9a5660e1ab39c7c9071252640b7850d183159c6a4b94a08e8708841e34389aa621a1c1c485bb0b821a1407f874304aa54ea3a1cf1f0f860e243d386692b22160412196a9095a58bc46d8743071a0e547e183372d664f14b538c190dea572c7f786e72ce51d0e78f95910e865ad412186872d5212b4b1788df123a54c412687c3071216ec2e0868501fe17242e387b52d3659c460c8183154a071c0e29391023d5aa6b5b838d1e3e3f0c1c48337278a5aa2b5bcfb51e3e1f0c1c487ad0e865ad41ce8337070e5a6c0b594989837090c746438987123c7c61996b50e865644b5b94b71e3e0e2461996b50e865644b5b8fef0cbe38c437b83eb0f8619a4378969b0da6158cb49903126e22464476856d0e8e306c18b8c4ead6f3c7c1c48c332d6a1bdc0b68fb52d6e3fbc11b87c30f4e1e7cb4d814d2cda58d2b5bc6f702da08dc3e1969b0da621860a696348e871bdc3e187a70f3e090c3a18fef095a58bc46f891d2cda1c923a1c2430b021bdc0b683eb0f861e9c33484ad2c5e42f443088df11b6097442e891d2b9623b41b996450e4a1d0c3a28127062e0a0c36889bd1049051e12185810dee05b41f587c30ac2528446f88db101a2174ae588ed03320dccacc8743028e00d4198806101021fdc42b56b5981e0c5c6134c15862e3052b59c1c906660f0ab55c26504d20e12a6ec64d1e194ace19483331c825a9a393d4610e4d3fb6a6e8198871338c43d3879f07123c7cb4d8c19073a5aac7f686f1256656449e8c5710f094ace3e18243095a166c0d788df096e)) (q (ReplayFast.packedGroup 6 0x519c25ec315135d0e263d387ad137e519c3739677066e05ac0c186c70332313425b83888683312421f8c4e8613272471887ad06120e341ca8fc3182626ec4df8ba71896315c1f694670da61eecb3b8183189a1bd474443098f4e38c405889c90cf619fc33487ad097a0c2478e8ba717422ea44c7898d176e2eac55683e70f8e090407c858728ce0954abb8745174605b437b880b2d250c2625e8e31016227241a087432b861504184474393a627540a689e4868319f433d80b11c621eb45638ac304aa570c2a095770e860d043a2d677045254ea3a1c67d0cf61eb43a1814d189627141ec967702d608a4a7394448e8708dc33e867b0f4e1eb43a289c5157659dc19b87428e8b1eec11b87ad0e892aee6258abb18765a744934ac38f5a2b1c11b8e3113a627543dd814d0e8b1b4c4b89619137e31343a29466897b1e9c05889c90cf619fc33484bd1e3a2e9c5d08ba9176e2eac55683e70f8e090407c85870da60954abb839d174605b437b87251017248448c821510b6572c0d98373174a0ca41e344bd9c6202c44e48ac32b8615041ce83098cfa19fc33d84bd029a312c4e28c6b07b2273418444bd8cfa19ec25e8c57068230d44e6816d188e29544059478897b08dc33f84bd139a279455d830893cb1eec11b89e4861308dc6258c1718b230ac61d83e7124e03e42c3816d03720c22561c237073a274c3dd89d5029a279636989710a3a309a4eacc4b182e0c5456249d3ac7a2b3a4e6c67b0f4e0cec4f249c982f2314c5d9969118d205344b88c7d138630c41ce82410f8e1e9c3cf87810d92586463793c506660d4462183cb2279270e12087c70f4e1e7c4dcd66d0a3925c60a6824107b2159c49388159102220c406881b1fd91ac64da89b728cd12f633e867b138a1b4c33e867b068212f43dd851d82da1bdcb1a40b182f238c40588b4b0cfe2d045a48b3f04922d3459c87a7168614743588b4f0aae12842cb88db11425414754843d2c822d1a358cb3f04921f142ac859711ba244cb358ac3167914765a1867f168203e45a487c512de25c4a338b3f0f5a2ca4a2f855b11be231428e8b4f0dce1ac4443838d07222cec19b9677278a34fc0b58b45096e56aa358c6e716521e9c3cf83cb0f062cf458185748a3b1f14a2f88dd1226236c424855b167e1e9c33487ad2c2259ac1c68391167a0cec59d8385070e09fc110830d055e0f1a058c179016206d6a628c7a816305e471881b5016231d46288c1d0a3a2ec433f8c5b01f2161c4e889d528ce09043e383e70f4e1e7c33487ad15861b9c8948783188231c42a081c11d2e1d2c46b887b11e2207c37b816b185e0e74b3b451d8cfe316c07c8241072a0f9c4e889d528ce1b9c33f8c5b0b0e319c0a6851d185e05b40cc880910b61fac1b981b303720ca4a1e8c408a3b27444ea94670f5a0e7419b96771a7e4f140b584b718da06641c4d3cb2b5902c605881b50712205433e867f0cf61f141218e310f3e26e41ca851d0d621b2437384bd13861bdc392892111c61284b1746b1872a0f9c0eb87c5048616043b087a70f3e19a43c191290a82221ca5088df11b6203442e88a113a605b437b819906e623b43588127076237f2439c87307c114767188ac30cfa19ec3d68ac72d061b9c4e29467080e14744db8e070aae4dd44e649b9982626ec4df8c490b96128437391292cbd2056121817918a60e54b4186c90f8a31a440a8c310dee155c74a481598d209343e287b50f4e1e7cb598c430aae1e149fc94a118e6236c9ba88cd18de3a5c0c18c5d154a07c46f7451d880e100c71189c8871306d4718851d186626e41c4881493a7303c6148c2d139f128475443898cfe0f9c3e282430b021e9c3cf89d30dce273c3c18541294215d446f88e710ba2c0c1c48ba517462e845d4816d06e603e41d7881e87130f2c612838918752c0e19d952c93a719f433d89c5097a05b4a4c898f131a519a40ac7c502f220545d949b98f8a2c0c5d3451d82f238c43d68ac70a3a26e43e282430f4e1e7c3d68a9b13a61b9c19b87830d8e150425b94a10aea237c26388c52b5a318c61e92131759274e33e867b138a519c4c79213136d273e33f8395110e155c8ed8c5893730e543d687c502f22ecc1ce8c6924265264621816b137114763e287a70f5a314c4df8ba728ce1b9c19b86c7096e312c28e945f071a237c9e288c52b5a313228ecba70f4e1e7c625949902de313426395c8836b05e471886690f5a147463a8c5113a2275463c867f0f8e0e54120946718b6161c0da8ac318820f341fa887d2b961bdc37a8c2f18da0e743a2c1832ced06d62c386a518a209041ca87c707ce31e460e89cf13a619a45d883d907ea2204441887d10ba24744248da5185e05b437b91a906e63794ae588ed050606d43a288250da21c926d2c0f90f4e19a43d6839d066e59dc1c2816b044209fc6f2830d03720abc1e38c4098330724b5b4ac7873a5aaa28ec179298a1472561c1c918292aee62583cd18752a6e33d87a70666279660a83c103a20b2228ec2430f4e314c63e8c69072a5844b248e8d17663bb437b96b3186112f64d989b128cd0d064f189e50b9502c60bc8e312c72070c29080b1097a2b2c560867f072a0d0455e9637076b090cb17946118310d0633f9661157619fc56180f9072a25344a7946707da1e7c3d6902d076a2ab41a08f952cee) (q (ReplayFast.packedGroup 6 0x2d16a6282e7197602c465e8665193a09041eb965310fe244cadc8ca896871eec2ae94a0958f0e545634b3da98a0b9c65d80b1195232744f2c7c7072a279259dc4a10b292b3e2b895c2958f157c4434ac38e920f4476949c58f76271255dc39512e12ab6b23831106362d4a54dd3930eed276e05894c51b2d26e62ad962c80d31604034897e903303fca9d48118a9206ec9d7480b8f6a1ecc16480b901f608cc08b816b2a391d162af946e8ac31584a018ed68e2f091ca0e4661996a32f4654942b190d18e63e2880a85cf02c471887a70f3e0c7418995310cc2327c17386390726320c38b874527a22ee23a2c0b1063a0c4c64a839319060e3433187c30cd208dc0a680cd0aca2a6c0f2881912121a5c30a871d0142276c156835926c51c5e12a89ef13da1eb42518745109e324a31cc0b106260c7433082e7193e1f0c64a8639190626e438b463981620c4c18e95310cc20b9c33182550c721c5ea5b8bb88c7332540eb814d019a0e748a490d7009e212cb4642e781620c741898c9f0cc2326c4088c9501620c7418983931906090c3e189ef13da38c43d3879f0cd20b9c5dc96b32d06322c373866307d2213c9fc84ad0aae324c64c93df0e2e1caa173c2430ab6517c0a688dd28022a6c31c82e703c92a6e0d981b92c06322a408c0b106260c7464d8c9f063e20440588313063a2ab45dc87a7073a5acc54d891a902320446414aad81620c741898c9f0f86326c4058c94909703ec073466181623f040588313063a54c44258ca10cc209543e18e310f5a3254b2690cf17722aec55683931906095497487450de12aee058831d0626593465086611c621e9c17083d119161be40e48c190de20f0c1a691f4955b19843e18313063a56e4497891d0a0e563464b4a9b8c9a0b1a425c0b106260c743d38669193632841218a9b0726320c25695ed10960f445dc96b319152a6e189831d095a599446f88dd123a244cb518c94902312b4408480b8486156c405814d28be526417388dd041a50040f249e587aa05342b28814937305344dc49db829a4eea4dcc2370f4e1e7c1c989b893af1bd40b789d5abde1ca24e9c4a3087e4ce24e6c7bb046e05344e4c6d30a39271636990ce931f0e4c1ca8cca9237246c17482d32465246e91782d7250d241616b91969197157c4a0484b8cc21f241ed8e271db6238438e8ef09023090cb1788df123a1f247ab480ba932083431c46f986763f4a0a3c1472c3d18e60a69472876b0e4c1da437392f20e4c5044309863625a20a7c37310be216c471880f1232165c0cc84e50e4902c60a780b102f318e434e414f816214540bc8b4b18d20c240bc8c530482307c05886690a22028463a87cd0df230c40b6838f2932053c5d98c5d049a530a37cc79f0162028431f87ad074a1cfc156880b298605e4058850d18de05bc3cf87b50f661e9c050863f055651243d6873f0d920ab4629851118ea1f341208c1f0cd23174342864d029e0fcc375834f18fa0f0476987491885053e08389db13ae12842c0859b217a53ac46d8149029e1be2405c219069e0e1a184c17929e902c6184851301611dfe0ae81b086135314184474384ca098c151439f873e59d2358cc0f062a2af2184c0b102f227644ee8c7b18ea31a4aa88acb06122ecc19bc3a702c61c6a184c09d04a2314c12487c50f5a517c2ad88df11ba2474a0083a7061230c4431953d2c0d0c260bb94d303620ccc0a29479188502c60588179298a2d2a0dac23b07b2249c7049692816302c40bc81b481630c2405881791c621e9c33487ad0d620e341c983952d22309c60989bb137e312c33f96b307da519c6248c372cee0cdc2c380f902d6060c1c28c4d04fe1bd4a5b8c570f76158c3a1872b047e313c560856d2b851d0e1f687bb0da6158c3a495cb120a24a4425881f0eea0ecc18646b181620c24a62824f02f21e9c3cf8c6918a61ac49e88c7c8d6309043e387a70ac61ac461896b318860f34b44966a8d631b4c12087c70dee1474392814512363064489966b18850e262dd85c10d090c2671887a70f5a272433f830907120e341ca8fc32d56304c4df8ba71892519c1f680f9046e161c37383372cee4f14363816b0442313425b943d2b5a30dcb4c88ca87130c2405889c90cfe38c433487432b8615042b583890d622e9c5d4898f131a2ebc5d183e70f8e519c37b872b139a2e92395c5871d2e1d2cb5646b184aa19ecabb95c30ad6150433f82370e5605344f283e70f8e20541e586b1139a30946088c39187e05b407c858703761fac4048a548d631e9c6e786b11efe37bc60a472b846e19f433f867b1896305c62c89c5185631941f387c701f2161c0b681bb10221cac2838c62871302c44e483090e86095471887ad158e0e244c7874528cd0e2633d867d01621dfc3d68ac72b86150412a8e31046e05341c487c7102a0f2c54d87450d610e261ce83888eff02c412a8e310f5a27143a2c39d0e891d0e4e4867f1c6227544e9814d101627943e387430dce1dfc2a088150796273455f83151821205611b881507e91d0e33e867b1c6259bc3a183151359279611b8c131892309c1f680f90b0e05b40cc880910b61fac1b981b303720ca4a1e8c3693a73c74556480b873a1eb456389d51c621e9c3cf8237029a0e243a186e72cee0cdc0c1817b0d8e13342b587828e8719f433d8e312cde) (ReplayFast.packedGroup 6 0x53464a4c978cbe32824e1c18715a62abc5688b2b1386053456a4b2b95a62b6c5578ad115be2cac579c6f707b2319256bcb1d15e62b5a56ccc9715b12c7658e8319062a348a64bccb506423b8a58ecc97064232ba56ccad916392bce579831716292d665b9831516b132d6698831519692d5e5ab8ed91a6e0c5465d4ed9a15a510a5abcedb16452a7676c808286d72d5c1b58aa1062e2a72771c31919352d5e5b88aa9062a2d5a56ccad9062e2bda76dd0ad15f53b5e00c802701c131ae18c8c6a9c1f004c70741b5814206d2756c15f03f13a563d387ad2cb108161ec82049d1b53fc1374b6381f20c32596cb2f07222cb25adcb6307222d6a4bac373072225d2744c76511d92866527838f1431389e13b82fc9c130744a534dfd84aa03fc08e4dcf8f960fd26d2c0c1183934ae3e383f49017100c4054cb997be33c41e98d34988f2474b034c19826e05a21b8c16d06e127f618b8ca690bf197c9b84717a5ba1a3c96d4485862e32e20dacc47298a27f408381c704ee305415382ad00b6007407e828900ee0e3460c84850c72047c11a82550f3e1ed43d987a7289209fc0e382cf05ea34ac0cf85170afa1c5c2778cb7036a31ac6d2816d1276566442f880f14aa067401a969f1dde47348e88473239d36966748bc72c223382242c1c7020e18e408f8f9f04aa121417a46858d0a1a54347909c8d0b426c34990a8890b1e7c3da87b30f4e51240e382cf0c9a313469586850692173424293bb04de145c0208829106213bc3ef87f7082e02048468695211d311ea62879f188e0a4c0e3811b01a618e431b87b50f661e9c6cc8d2b05e9202e202880b1a7f03fc24c4d2b84ca193460e8c4d0d0a0ccc19d9387109d311e0e38277188d337622e92828e2f1c5c69b4c47838e1e7c3da87b30f4e3664a628c47138932de3e287c71a6132662518be898d734e45f08ccb139a3462632c7c71ea12cae18b824104762caa631c0fd00f1311e08d8639073210bc07f849900f2101462381c6989b1e9c1e18c1c988f034c17a8c2d04ce535261fc063127d2ede5ba8bb716c20e445b84b75ac362dd261ec7c7286d30d601b93d504d930be0398336985b1e9c17a959f1839208637a86f719b91c5e38b88212c223642614c249185130ae69891a919c130a611e8243165d30965cd95a0983b1934166481190222f7a60cc24d01b6045a60bc21920012ede5db8b9c982b09dc15382ad073a0cda605c65f2b512f060a68d18836b2dc45c28b9f16c206d459a4bbd9a722f841e98cf2904320845f14bb796e60c5c5ac4bafa2da45fc231915c975b1b9c90c434397360d0a1ccc21907312ea65b7823717bd09e613c85ee967b099c13182f68c17180430582a69587516c25684a31a1d27f6a6296291016071c08d80d904a227f408f879f0f6a1ecc3d38d990d0a171407e864d01a61dfc0e3829d05e927f60e389db874e218a4e2c6851213193417a486384ee0ab2410cbc1062e302a408cc05062e2ef20dac6f70369202e2de9672866f1ed43d387b30f3e0cda38bcd8d1a660c5c65b46978f6a1ecc1d1c0b7016a08ca0f6c0c10465071e05894c51b2e07b428981c6866f512414641c78162071c187831d03da027412894c50f5a503c4fe89ff101602c418e830f298a32ec4ff89fd03da321c1c88337177e32a41ea855b110d071e0f6809d04a21eb40e38697074605dcb55838713de1c5a34bc1c71936071c34b477f82e61dfc017469783da0e9c04e94c5016219a464e8c9f13de27b43e18337177208f4a458c93192a129c2ad945f11ba2384a00890910c60aac30a86630d2d071e0f6809d04a2531405887ad0626292452581c710170e8c0bb83870e2f06c409a811f0236013c04941c781620c4ca6281ed19960274a4581ed298a02c41898d37281e1f14287809d074e071c342864d0b8203a41898d1101f22924525833717c20fb43d38d2302e2204469595f90a824ebc75289c4838f180430582aa81332b4c6508c830e2e3252047c24b02c60e9ca2881fd0132023c0e281c7005e098c134835a83db02c40f694c52a3d0b9e81b811a83db53140588b3d061e0b9c71887a70f3e34dc5248a4b03da202cb4186e7109e4fe43c28d111a5615042b8843f1a62516ca8287c504865594a50480b93b607b4a6280b1167a0c3c17383ed1c6234dc69c87bb049a1e9c68c86d3104234c412185591586528467988df039255f4b59880d0c9a263c40548219a6e34e468c86d30f761e9c33486650ac62ea469585830e8e1dcc494882111da0f4437b8cf32d66332a5d4c56d1ace58249b8482190d21eec3d386690b061d1c47686f50dee348c66596b3073a4f14679832927c907b6a6280b1167a0c3c1738d370f5a2f844108d3103da346231cc2172a6507b631c838d131e07b469c8ba929be33ca5d4c333287a2e961108386938b06e467941ed8f8a517c46e94010ab6053411b83db0da63ab417581ec904302c4187879f17c208dc5258a4907da38c43d38d19029a271469c80cd0aca1e143c0856b0dce34ac4278583037634440f280f91026500441088cd02de05b474b8d231996590c6794ba1948e128451d4b53809e039c5a3c02502d12d161c989cc967b0b9c4ed80b1298a32ec59e8bbf168a2d1ca5b940e968f32a464e8395048209342ab8597110e237c1e4880d191e544c0e4864d1015)))) (q (q (ReplayFast.packedGroup 6 0xa8a578c5f119c52bb65b3838f19852b962569574943328644c447b38f6a1ecc32682cd1b4a02f411949cd939a0c845724745848e1d1249ac6d30ab2558223dd429027e24d423f847b25fd2ba6754956516751d16064874495bf266c18a899095bb10fc87b406580ca0a1a56ac56729512b4e32f877695372a6ca794069838e09dc0344a9f883a1412034c1c700d20bf2300c601153d25ae13b82a68c17011c070437b8a961caa0c1c2ad06f60a9a034d4c500d1051e2528d5081331a54349937280d325ac0da8069038e2b6404c824f2706035406e8183073a09dc3da87b305ea099c60e81c9185a00bc03382a70c16051a4e6cae5062a32f24e2c9c515e125ae0da81c7013225aa4e2cb0f062e2b524b5c2771c1e305402380e111c302e417a47fd848e58ba34bc5050a2d01a603480990d3901a63fe8068835f579c68c83151951044656f8afc80d3044404c81b5038e23840348e9106d6090c9c185910f6a1ecc3d68277055a0a944e6807b008e309406a80b7016a12bc12b962f0466237c0b5837f101a065c0a2835a80d3026447081b52706071c03480dd01aa060e74887ad04ee30944e6406991c206d41b581110b2202640e382570f5a2b745cd8e9127061f143d38669138a30546db807b008e00bc05d80b70d2e05ac0c18ad70dea25ac5588ad313b62ba41f681af00d212dc29f8af492d71f141ca896b2b092b7613b89cd855a0a94035833691c304440da836b038e27342578099073a180413b88e0939b0e744e64aab92261dca4e6c1c7139a0e340da836b02224e0c04c8669153e09dc1f586f711c23b644ed83171556128458386810d061e9c0cf8d309557090c3e2858115be2d0c2ae8e9911b63a2444349cd873a27340e381b5013204441b582770c0212bc47046018c020c8477149cd873a27324edc4ad15f127360e381b5013204441c6836b0f8a2a7c13b816d11c2383c4b58c1515f201ecb0f496b8486383c76c8c15062e01ec55b958f0abe59c2470c7c529d257d23fec1c7013219f2088c1c70132044433ec0a313b5166e4e6896c828f1ed43d98c2f291a0a32088c1b502222d645554111836a071c5ab867f0cfa09dc2c88099018e1eb4121896b028e2734aae8adb15ba1efc08882ad054a01ec023806b051a309457680d5180e2b82088c96b036a2d5c33f838d073a2bcc57681c7036a2d5c4e6814715b62b743df867f2aba090c33d82770132031c2cd88df11b6238442e88490ffa044403d82a704fe2becb0a82f495f71e9c33481c92afa0f0c1578329061a0dc46444af3838e06d45ab89cd028e2b6c56e87bf0cfe557412185910132031c7078c07182a01ec5708aedaaf60c546524ae1a732166256eccbf062a34ea4b5c243036a071c5ab867f0cfa09dc2c88099018e1eb44b68add12d62bec56d8b2715c20ab4152804700d60a344e28c2515da2c7c06a83cd0aba539455c4ae192da25ac56d8b270cfe2c2457d87cd048616443d3838d163e15742cc88db11ce22844428ea907ea2c6c1e68aed1606592ca334adb8f4e2eb40cf9466955f50d46794a01862e2aba484c43905451de60a084d08c0328046654099838e09dc04c877901460a8c13281b50c7a4e0c31b86010f5a2b6cb3a890895b70a346178013003a0384568c163288d229e453848c9387058c1b24779838e09dc04c8601018e06d43d686370c7a4e0c5ab836b13862cac56889c50ef208fc56d8ae50f762bcc5708c9d177a33cc0778749037215a40f4881310d2551c720858506524f1458e4af397c22b9e18c8bb895c30c6463595a919152b6e11f8321062a0e5465e8bbf191e0f642b486af2a4234aa3bcc1c7138a4e0c5688b2b06d62d5c063833b0ef22be457e8ab115d208dc60549c58f4e1eb41998ba507851de61b59383038e2cac5688adf16ae0e541208779062e2adc55d8b0e8ef32b6c557877915a9270e0da863d06d62d5c9c18637038e09dc300861516562b444e189c515c218045958ae50f7608fc30a8ae70632332c5e08be095cf32bc64e4ae59a720c6465049c586420c541ca8c87197a2efc37b83d91879270e30082770c6e18f49c18ad116560dac57389c50c7a0dac13b863713852b463d38ad093874e0c30086150f4e2cac56f8ad104822b9c4e1831715ca2bcc55b4c658dee0e446324c6b8632325a570c39314022dd2484c9090b952b464848d30953f2b845688ae4949b293454f8ae7872a0e4c5704a4d95f62aac1c78ae694030c6464140998c7a02624e6ca4f062a280a4e2cae115fa2bc44e68ab08cc3085c2d04147949a0c545004099853a071c17a81b5038e02649c18637053a18043d3864d1a61026631b829d036a0e9c1ce8b5727060e343008615038e19a459580990a0e27140e382f504ce1e9c3cf8681109e051c1a582f5017258546268b03042e15ec2d0433b8f8e1f0c57c41478d021e9c3d682f504ce58544278b0306761b1c762836281330dac56c814701320c8418a8660813331ac04c4b2b8f6a1e9c3d9879f0f5a0bd43c082670dce213c32693a4828f0dac5958edb15f22ac4570814715f93b8e18a8c8695a30c5c5684edb95be0c5cb088ab69a6334c417a4ed9895a2b6a56fcadf062e2c92698c2672c2a1be42e54cb5903607aa5e0c16d0c2a4044490880f17820662657c23f06421f0c5dc8c8302da4044490880f0332) (q (ReplayFast.packedGroup 6 0x39ec239845d202a3f8c6cd93fd200a58a435484c5024605a2098c0bb08ba3f8a018c5b11c96161c2c08131270e3eac23b845d1c3e3e3405d8d9b27fa4fcc7cb853102ea22ec45a88b3106622b44878e9f1f46179c74d80310d2612d274fce4b02624e1c7d584771c3e16c422e8f8d1b363e5c05d93fd27e614c40ba88b3121e2a9445a88ad0b0e160430a868d0bde12d40288e9ea7272a9425f80e109be4e4a018c1070b62173405d8d9b1f2e2a9407080e500620b3c13853a58b3a1a629ccc4731f394e4e0278e60a70f04c47ce8f5f88e63eaa36ec6dd0d2104c60988f5ea6f322cc25f502b88de406a7afc46f08da406a098c4711ebe392c2db85b50b6217342bf9379270e136c8f884bf006200e402188b5112a1a4423784591cfe3f246d78df71fd207dc81580bb27fa00bc0988e50a70f15042d8846f08b23f3a9bcc46f1c89369e027857f01c236dc05d80b5016e05a46d39420a6eb07dcaa452ad89ce4882917c52b08b23f8a7afcf5f1c9548862c185850b0235642838d62a057161c2c2805b00da40aa8f8c4db23e140ae20b8fc89ebf3d7c27084db08de11c422c902a9ebf1734238846d08de11647af902b23e3103ca0284bea05716c47e7d01b1c8a3fa46cd900a897f160c2c286a9097d3d7e0228f5f0bce3aea7afc46f2049394602393f3092202ec2988233022a0382552c1f71cc239447af41758d52368c2db85b50b06161426281230252398402781f7005e03840b48175034a2a927d8c0bb005d3b0605c802e9c97392c9178fb09c9710d421b8dff205610a49568fcf113a3b0403187f9293a014c725903182164882760c5cd0bda3b048f89030a5a702d405d849a8d23161c2c28690a55b161421b84291bfe57947e75297826e00ba945c8331d0d4a0e25a88af105948be2379030a44f1acc19752218066020290dc03701ce0384167810727ad47c644e87df106623d4743866307b9479e3e48598a3b71db42eb8666a39f0fc438287b69ce7031473951c38f3e12728dec7d90cfe168410d849c8f33005c3cc51afa6f20a328c4c5df2bb11b068c4916508c245d235ec6c10d7a1eda8c3c4d72385460e26d91e69bcb1adc35a87b690fb35f41e68d008e0305340cc93cb09e91bfe38086ff0b9518ce13b83648c5318fc1d488628a3f18a431993fe886719dc1f685831102220c43e88c51bca23b428f84f4810f19fc3e8824d0865021604380010109452e2ee88d50d563d124e2c1af138944f630687b6a25305dc0d8511f808209cc9dc8152a2371ae426550ff96460c6c63d50d798aa52cc69b4ead8436088c06d8f651d5a059c04950cf8f4e1e6c34d50bd818e0be2856d4b7095a2c5a318c6eb0f0d189e313863127fd42a600887e69da31f54350426d9da209b2847c0630d1e173cade4fef88063fba65cc0c51e52567c0174c0d879a303257dcafb197142363e487bf1a7141ae2738da488d3177c2344e518bae394272ac03b1ca941462a19374998717846614c6b83ee31aa65bc7c3196d2eb63a895d68e9b1d345d6504d8e1259da816c3932bfd2c0e3ae8b02a00319dca6c439f8e120e7a37cc7570df13ffe3a896409153161c454482584c220927f7c6090b953fb69fa8f739ee611bc23b845d21cd3f4e7e98fed08de11dc8694feda1aa11f49464fd3a54a4a5423890d69f8711749454fc183ee2d4a7dac4390d393e5653e8a85097229c27b9cf7308be11c497f4f73a1e2116487f4f578aa6157c6b14f5189be43aa646cc8d192a0f2c5dd4c879ea2321c8914f5189b6139c88f4f418086011488e4f1d8bba010c27394850dc13bc612a94149ddb0534771c43f097245ba76dc7c91ee6166276cce230a2d3b162ea8063180d312e0a68814937308f40a689b896c3128c6a94b1d963a2d8261dcb2718a52eae6258bab079630ea74cc3ad0d593a2627084d521453906133826305e9385617f8f6e9b4b385c2f0804529c134ee89f914b09b64512698c12909ba489a682c36516760d72678c36506ee0d8a671c4db27b9332e848845908de4252661c5d90ba647c265fc45908de476265ec5d50bb6178498d4caf88b24882652d1e308c6474a650c03927b9327664e84e709ba4ab264ed29709be4a3a64bc6a90d5641aa644cc89209a414426d90549913322427384dd2145322684584df2109321e26e91ea98d7013c60c4c41802e3852619c6a90dbd30be8e1911b09be472a616c0b701cd30a634093f31a7d30560308c069817176c603c03727aa09ca074c48f01d12f4602184e727b92f2635486d88ef31b143bc4bc18bb2504a5b0cb6117bd2d9e031806124352d66a4382e522120b8ca43465d8dde17ba0dac65d03692bf657e8b58833f1e9c3cf8781033e2d9a5d4c0db1c4d2e966198b3e96cf1b9c4274b6199e20f3c6284b5f84c609ec0174b4d9866461c5a64b2d829a08dc1c9851c95eb2cb457a4b5998522ea2593cb2717660f245e94b2d872a2cb25a1c391072a2d82578c019004e039a2f8c5f115e20e545af4a1986e628624bad18309b645821b9c975072a0dca59dc13502d12cde11b9524963b2c745e883c917612cae375873e964f0f541e58c42963b0f541e58c4096370e74b558f40960f2c1c236845b256d2c1e969845925792bf6614824104762cca57dcafb079a0f645e84afb9a0a0f2c6044af597920e3c59b4af38142) (ReplayFast.packedGroup 6 0x205c214880e902f125c69f867f161612c46ae480f80fa392c21784b5245e3e8a330c56b0cc22eb23aac46d09b611c422c84e71fba38ac7358c6b1fb11c1e24b849b09f2109411184170a7d1b7674a8496882f1d543ac85ca8003000420b84350dab12fc366d02b1f3912fe2368f5e882f01f4018901508da11d47d1949f1c7d105632f901a878f16142c085870a22351a12cc7970416084c3c789d4817f03fc24e40058b0e16142c08d470a2215ac69e8d4b0da63532000ce4b006201f405f852b078e10d400086cd1f2d0006725807d017e14ac25a8031078e10e421a85830b0a1aa412c8001113a22643fc88b7097e131426d80050016375c087808084b33e1c12c8ddc8003161c2c28415082e168c000806323e2375a1e3c4b50b0e16147e29005078e10dc7d185dd09b647c425f80010da90f1e80284b51f8a161c2c2843b1be60f1c03184bf0dab3ba420b44b5885210c42178df31f46401412cc0390bba47c205fc0bf00fa392c2c385830afe16142c08d451ae236cc2cf85110a2635d45c586d31aee52dc5fb814d04b235cc2588b1101fe06d424e8431085e3bc46d68e7b26ee5a1a12cc0bf0b0a160c2c38d450cfe16046b8859d0d3d02fe25a8259089e115405f85830b02141c20e93e10aea15cc24e8d85096206d4856448f8f5a123c282444387264f1466f42598a0e392c12c852b0886136c366c46f201514066ce8d9f19f20eb46d0444384b211bc295900b04b2392c238846f097e22ec4038e45088615f40eb81f71cfe010c9e04443897e22cc48785dd0ec230ca159c4711c8909662838258850700640158168850300545a342598a5609641418e4b006201f42958281078e12d4202844b05650f1ea518435200a137c73d42b3883a01f40188e4b0b0e160c2c28fa31f2e3e1c21c86a909be375c7308063082e227444c87f9116e13140978f1904d21404282817d009e40c470f4283896a101403e80310b0e160422993fd14ba354400a84b108222c147d18439085e140460b850484b30a0425a807d0062392c287850d0dba14c4297852b080a1e3c2c28581083a388c9f082290a0a1c1c38594410b96006412c8269151e251c4c289f9142610441e386d50d9a24ec77d8f87145a0a0c9ed82b308851b760188453002a10449fe86dd1c3d0a06295850705011b7623b8faa8a03180c38385ca850314342c385811a8201f40188e4b0416084c3c78d6b0a1e10745c18e2319a6329c49d959307260a04490880f033a140481b93c7086a3adc71f85df0216301a280c5851f2e3e1c25f8ee927b512d625a852b0892140428385870b023502280c50108ee1504283850d1c96161c108820b042616046a986d31aaa381c5f4850f16fa0534a928817101a066430cc3951a1d140603e8e4b204a402c21a8fab0bba47c401c84391bed12d625a807d204a10d47d58e4b0a0e160c2c08d630aea11c42738e4503ee39fa25ac07d006212d42809037086a11dc71f45018a0e160c2c085730aea11bc23b8663096242b470f80db18e112d632785830b02141c6c292190ae501f6725857f0c2a3a84346846f0c321b7444b8da308ba11dc7c68e1f017602247cb807d096a13fc280864f0c961edc2ce841d0b0e15fc2c08d510a1a24ac6a08b1f0da63552280c5010176368c2bf93fd27e61244298823303ea03940708e51059e01446eb8e9f1d3512d67c680bb01123e5c25a93fd27e6123c2c28581115a356c6bc8dbd0d321b4c3e88d7c915b16142cf859d0ada369c34c8e6109be357225ac5870b0a16042dc864b096a11242138d470ada383a25ac5830b0a16046b893a51ae5022627c852b1b861704265407d88de1a3403e81f7154a398448784df26f101f608385d10b0e160403e88b5115a12d203ec6a9020e02ec20185830b0a12fc26284df0016048c0978e611e32013c134834d28ea05a40448e9b059e061c03e8dd6912f10a430c46dd8c3210a4750846f1f3a11cc75046199d4211bc30c93991d421864018869188e611dca4e80531c711866750846f006218647c384770db91866750868d08ba392c23785d10062161c2c083fb0bee1a4444c88970fbe225448388b7115e23d425a861908ee041c70586dd1f2e3e3470f80bb2725382e2e886dd1f1a387c2958d9b0ef248843208f190d9a098447446ddaba240dc9e386dc9b67160c2c28d588dbb36cc7128e0b0dba574a75dc4751c893a8675080310bcf4f1c81b95d11d76179c722810b1bed3a867d584711f56392c2e88ea109b647c425f8039116a37dc44a869108623f22750cea108b23fa2750c46d087a402c80d8fcf0a561704a2792ad1cfd22c62c385830b0a16046b8841d1a9d05d62838426826307dc0734031806217b42e6813102ea22c26dec5870b0a16046a388ef0cfe3b420bac68d0b0e160421b8ea11b7a043c0ba84b49d431a341728e9f04de20a43ef86910852377274fc5870b02043c9418e86916317b42c385811d761a5421b8df7021e4a0cae948ab803e05a22f3c585086e10a46fb8fc9006e3bba0bac8ab0fbe1a442148ea0826300c42f281311c7e179423b9024826300c42f685e51d6e40942d88e4b0262075c239845d202a3f8c6cd81f7200a39ec7bb876d08d104c601880530bda179475b90250b62392c2c385830b0a160434982e50262038408384b5115622c445988331216))) (q (ReplayFast.packedGroup 6 0x844105878f0b0a144c1598abb13f20f4c5818cee856700043648585171e0edc32f84350bcd0136000828b0e260a0c37885c1033e00c42c185850566527400a8053009a10a422a8ef1092e2c4433f84b11ae50ace018800105161c4c14186f10d6a1adc2e0857f056619fc52e87b68567160c2c28d730cbe3eac23884591c8a4fcc7f44283833e00c400085830b0a16c42f485e327920a0c71b8d771ae6197c4578fab27e60aca141c0010bc64f24018858505062ffc5fd865f0d2a4092141c19f0a26067c24884150002178c9e485e9051600c42bf8585125636045c988af14ba22c40a6844b0a560a0c50988ef0b3e03fcb45492b800217a436487930422082c3c78585115e14ac298852f076e2aec0a689f911de0f4c1a883c319dd0ede3c9821104161e3c2c28b6d171e0f6432f83b713791246145819f0062160c2c28d771a3e2aec2898b8a882b20fc000419f85161c4c01880010b0616142c08d71033e124420a8bf90e0621a6378883f8bd21b52381c6b70d72359a20ac5850b0235f42bf85671b56105433f8de5092a1bc220ac5850b0235f420a8d78892300c42c28581033e35f453c8a7b0b0635c41458713000215fc38185e90bc64f246bc857d1cbe22bc52e84b10cbe112c2958b13142603fc24847038002067c14587130de21ae435b85410b0616042c280311ae215fc2be8e5f1cb21c0ca4f949d009a12d458984b11af219fc34c8de5085608bc24e47038b0616042c280311ae2000435c86b71cb2112c35a819f1afa29e453d828b0e2615fc52e89d50cfe124c6bc84b10cbe2c4c5098491849a20fc28b419f8b0616042c280311ae200042bf875110d215bc38188af033e126c24b822f01fe12446f2943b002e36dc456d49d1fd9067e2c2858114f229ec0cf470380021c0c2f485eb0bc61972381c03100021c0c477949b0b0616042c28d7108921d4453c8a7b00021b9c0cf88ad0b951c0e2c185810b0a00c46b88449000221a42b78bf90ea229e453d814d171a1b9c0cf85cb115a527c3818d790c4a1a62456c5830b0216146b8857f14ba12fc6cc860d0d3212746bc80ff115923be0008e7f08ee11bc70296171cc121a62c185810b0a35c43a887848d9b3aec80d41d583aa1d741e1428b8d9a1604018858505162e3428a88ee8e0716142c084b1282e2c4a1dbd00b09ba3eaa145c0310d9a23bc00085850b0229e453d85831ae21b243c9857f0422082c3c786ed0dd61b946be884f1a421c0c49582031a02258c494893310d222141db892706520e341c78cdb239e0e14145841692c7158c3ba492b8e0a336c1c785631e160fd2381c5850b0235f453c8a7b0b0635c443e83d718da1c0c75246cd80621b340004703857e1bfc10146cd8a26160c2c285111aea2e4471b8bfd0aca0534366856b0b4239d410b951727551b362c28bfd17221b243c9821104161e3c6c189f907b23492281c3d913f100c601885030a0e160c2c0850d1b0d140e2c08583125600c4283841d01fe2c5c28780010d921e5c2c1820b04261e3c2c08b950a06337c1c9810f2ac5140e7118779073a4f1224ac5e30d3100c628380308507284c7d580e1056500c64958495116a13ec24a892b116a140c24b8449080a1c2c381870f045e15fc0008de501fe160428786cd0de2172c7038963130a268c1418ed700611b3600086c90f2e082c109878f0b0217a42f18699087655c403d8b1f09622b8c3668aa6963f33843668b988a071e942818490916b08bc114857f0f6e10742828535092d12563d6892b0452125428280010d72101c24980ff0a0e19fc2c088af1169179e00085e90bce4092552c21903f12a3e2db85c90de12a2e225840502fa00bc264848e8d9b0e4cab144bf8afe12fc3668a5d9b4611bc6d74a13a0163eac26e84711cfe013c72249f98ace552c56a49d58afe1b363db852f0d99251e2f186f092771a0c212849c9257143420e88b780d21272458c46f0d1a3e8a457c0010bd222bc7f484591f5522be22e846f1f191d560e7802e8923088c248853e896b0934a0a4031829a03247024005883e1a0c24e40018b0e160c2c28581000200140188d711a9e32c425a84f9092e19fc6c283171a5112d600080050b0e160c2c080311a9e16146b888b104b3125c24c87ad00fb08a42824031800201f47258259006212d424b84990f4e131e111853e806309640008755092e000412c87551a7e101c00280310b0219fc45784c7116b213c54584b112c522be2c28581115e35e23aac75500fa392c21784291f4613849179014915f16142c08d3f115b12c4589489d8ea214fa44cc49709321e9caa248978a6e14e43d3955284b31d540028e4b0b0e16142c08d4704b23554369850d1aa5203e0ea94d684b3001403e80010eaa16042c38fff17d216146a3850f0b0a16042c38d4716fa05342868d530c3209623aac005000200c44078754902f564c9d6902c901f161c2c185811a8229b46b18a6f083a1c1c74a84c7109d1d5600286618b0a16046ad40058a22141c03e8e4b0b06161428980051aea36cc5c586d31aee52dc5fb814d04b20e5468f445f8fa61982002c001000a117c3aa8f8d08da3f723aac45908b63e7222fc00100fa00c422f40058a26141c000807d0062392c0028755101e117e81b84351c7e117c7f1480f80023e3422e8faa800b392c00280010b0a) (q (ReplayFast.packedGroup 6 0x124c3618fca892b001c1f783f11826309c1978369058e0b1478b85c11ba9124e1f8965507221ac2225c3ef1f52112c247d4332c0a38742358f8a88973ea477c832f05ae3d741f78c1118261eac3d183cd075a308c78b834b0f010cbe6f68006850f102449c847108da4442122c241048a2a9a005c5f906d2187c47a939f02420a1c005832e88873fd42218fcd1c7611dc80e44439fbe407422e8ff4878f097c05387dc876f0424847439f895a316a159c4ad23cd0a2e09484df04271aa426141cf839e050a108c5d51d0e53fc721420b8396093c2b681fc83ff153449b41d3919e230a018c24d01b607fa015c23d294900062c380010056160c01885850a0e351200bcead28610006109828b006200ac0008017296e38dc0e587030f3614f437885b127fa38b200bc213006200040e987d30ea2168410b853b0daa1ae42f4949d002e141ca1d41d3806200ac00086c90f26161c108820b0f1e16140e9428b806200ac28483c6842700c401580010d921e4c2c3821104161e3c2c2856d0ad6074e28385131a9a2f9c69e8b790a06342a026c56b275500c62c08587005600c45f4804d0001067e0e98754812f011c7d8404d8b0a16042c38d470d921e5c10582130f1e14342878d411aa62df40a686192c6900c60cf85870b0200ac2c18d4f012e15bc6aa8541009a16146a380010d921e5c3c9878f0a1a143c3788d53108e2df42e086b70d7239649fe80310ee624bc48e8725071a0e4c9e28cd0806311dc018419f8056161c2c185811a9e025c2b7804d0b0a351c000949d002a143437885c10d6e1ae42298e58812f1b54026903700021b54a4d8200809b22bc00085e90b6200ac9fe804d000217a41db404d9c8a00c62378e1e805700040158731009a00c43e886f10bc61a72018c00100561cc404b80310efa1f6a018c6d5005600c4aaa80010bd2527c34886cc812f013401580010fae1f4c2ce8868806300c40cf80970a0e22c2018c02b012e067c2c185810b0a35c41c6879f0f3a10742878031172a1de4221419f812e00ac3cf80010d921e5c2c1820b04261e3c2c28581033e35c420e850f093a2e5407f9563021e2c5a0cfc0970b0a00ac3ec85830a0e35cc34987d30e260004364828b06963d5204bc02b012e160c2c285811ae21f5c6ba40978a0e00ac00085830b021cc46c3404d80561e7c3ce80010d921aec35c8097033e1f5c3e9804d05171e743cb858304161e3c2c28d771a3e35d414589250b0a160c68f838d0cba0e44a698cd88517160c2c283d9079a2fdc9c28cfe85071dd4a778d2a833f160404b858300561e743cf80010d7216140268d70812f00ac3cd879f00021ae404b853b0446127421486d4812f00ac000877d0f26082c3c785850b02025c0cf857d05061cc43ed42839afa356c36487d51af6348437c887d12c624cc4428d2b072a0e445c6839f19b5067e2ce802a812f00ac00086b90f3e1e74026c41d006301f424e402b8002013414186b90056107412c402b806200ac2c185811ac6112c00082830d7217242e3819f009a00c4015858105161ed433f8493091e35a410c818102fa12c458680970232501c0da857c85171ad435d857f0b0237941018f370a010a0e026803100561604141828b14da0acc42787070892172c38588b512750ace2c08031005600045368283009a17a42f193c91ad222bc2588b0d01fe107421d849d011a025c545428b880e101420186dc850700c401585830b02358a0cfc583006216040cf802b1ac5067e026819f112e13e444c419f809a067c1118493116a1e9427d853a833f01340cf87a7083a12720cfc57f000201340cf893b08921014141883f0b950a0e018802b0b0229b20cfc6b90a760884112848f1bc90136018802b0cc100c628380310a8200ac00086c90f2e1e4c2c1878f0b0a35642b58d61009a357432f8773125e144c288891d1702357c39283951a290136283802b0b0a01345858e11085e4f22026c0010cfe161401585070b06356471b8bed006215ac2bf80c9009a1adc35c86b51bca08946c9853f2c2e12fa026c67f092a144437840318a0e00ac6d995c1005600c42c28b0a8063168410b955b0056087410d80010afe16142588a671aba19fc8de84951bca52ec24d402b8b061614018819f009a52dc0158bf70ad6570455a84b117f619fc159402b80620a2c0cf804d00021b2415987a70506168410b825310c2556c29d86b9287600ac42785e90bc6179a430c7970b06082c109878f0b0a19744308b8a9163144c32ec5830b0a347c1ca8b8a8bcf00042f5865c856700c40cf858505061684ae0821b093a10bc3508ad6850701340cf80310b0616142b593b11ae612c45888255103101362c2804d0062067c2c18d771c6e2ffc14580010d921e5c10582130f1e144c5c9814d2c6a0e54693404d80020a2c38982830de21ad435c86b70d4a211c0cf80310d921e5c3c985830f1e16140268e370566158c2f3867f17f6197c3b9900b1e6624bc0978513123a1314598872511760e4c42c92268bcf38dc3cb857f0f1e16143db820307e22f3c5ee8bc5092359ac20ac391125e2474b4942b380020a2c38982830de21ad435c86b70d4a211c2c1857f0b0a0acc3db8da91b3e04bc26288bb10b20cc41e98da0876f11dc2388faa8567067c026867f0506000414587130de21ae401886c90f26) (ReplayFast.packedGroup 6 0x26fa527c6872705234e3de899b15c6290c4698a4b0cbe293c20184051a7e4e0a527ca4b080a274c51d48d38f7a266c51e8ae314861d842e385b5080a101c33f8a3b087e141c2888a3f149e1bc425c86d326852296504816d12f11f6620284070e922ada3dec4030f7a229446987d91c22292a469ca47047a1efc2b489ef080a101c51d8ba10b32236c46e88a12802244c75495051486203c50f87d508d62b4a452c7bd148e08f43df856903ae1d84014840100361014203895901c212bc23d85990af2237440794011616287a3ecc9ef0806101445247bd93de100c20284070f7a0f4c50f880f0fb228ec33f8a4b114b0c6469f89588fb3290c2b481d70ec227bc21f93cd11a6229475484a509462564525857b2b851ef60eb87610052100400d84050f7a292c3ec8fed01c2570c34e869f0052006c20284011fda03842bd87a7080a101c29f84390c7119fe20184050cfd1ef64f78403080a0c644ac87bd1a7e28ea3dec9ef0ce21ef42b48405080e161ca568a43101e287c34889292b962c0c56f4b6d814210ea5b2c56b1625260e4c1880f12ed2d3650a8e2314f5257e20084051fd9254e4a98e2312bd2d1e5a38a910f922a525a3c7c30f8a2a3259cc40514ca2a24ad98a9296634d6c9828b1f88c64cd258bc9931c462682589c405080e39e2588c4af094a297a586d4f101c12b764ac84a515b92c2e06487d49607100c20386f70dea28247118a3e95bb2564014801b080a52dc22f899b01c2290c0648adc95c715b44be4adf8a22293a569c3d30eed2ade50f8747101e290a54dc221043207f233fc67f092d2a2ea7895c314f32b7c4a5497d8396556a4a7c5630a962a22366c959137e0c444f744bd897a253c1878950897b0c6c25e451d933e1474318c401080a11ea2a3c31713e5147628e81cb14d6072451382230366151c5378a3d0c62257406d89c7061e27ca318c7cd04921d2c3188a5709521b32318c403080a127c33f8a788a8f2ad4ae180db14e2271c18e8a3c8a3b28f4aad8a6b0a8e29bc28e8a750aa22b4c4ae94f115151476571897d0a8e29bc12781fd028a18c43c382410806101c28e46318f8e18c4539454795c625f42a38b03144e580ca1e8a0d147a2adc3c387cd0d921bac5398eff15352c0e51e955b14d615143e6955b14d61d2c0e083e915c625f42a382431616160ca5088db119a1faca5f8b03036a257407789f29617100c203816d02de29a2581c403080a03ac24f843f14ad151e2a38a3c95370ca4199902d1419151eaad8a6b14ea151c5698a9a95c7092c0b181fc95a729d401889c707ae19949714ab7aab629ac2018405071a0e541c78a73141a5acc19987a7065608a424f95b314ad2ad651e8a9b95362572553c33306552a6e18a89f295170c84538451d8d921bac53983950a3a5864534ca0d1c4629a253cca71063227ca0e2c1c502be07f2536c6f5072a56b425d872494cf3e0c7a74935879a24d252ec3d31535284e8a3929309ba4aa24fcc6bd09a1275698589bda30213749ab49a3a04611f471e4985879a1dda4b1c5450abe155c5f7493b88fa11947f3493382da0e4cac7492b81f219dc6c54925874659a2376cbf31a3235a4b088d6e8bdf1bb42f748ef977a23bc5e983d91a0d23be1e58c0c91c323848e4845923b12386237845d237d231e55b8315177d230e231929a917b4da42379352889b040422646e9997a330c8e485cf238d1b8e37186e90b9522d645a869527cd22d69838693263522c686b90ff29663dea38bd3810e2d0ae63f1903280130b5c004406d84ce01b420180471d81002617f864716ca002415c45098a12444c28488b1220d22be23788ae9163142423790ee915f117497e489981fe03ec22948978d560cc2350c7d10d4121f606a828083b3238417e412583b204940ac430186024f8a006c3ad001a0aea434c3ad18211136226849a90c317847324549847a15242cc44ab8dea05bc255866f01e2122c46384f480171aac005484785c23c4a41fc52b0ef10ede20e80be806700cc1db452f8c9e14bc22a47d7ac6220c23eac1b907a607a23cbc38f2a311e4e12a80ff295e34fa3c7c27709251d562c695088a531afc1a24209887e1d2c0e08e970a52234c10488a509151d1612681fc8e63012494b470787d605b440f470381ee2e642518b7c81ef128407b46dd84420f0a36ad4a109da22f446e46cd8a8a10fc294c5992a4614a235ac7572d2d1ac625787448d231ef456941ed858a02f40f64661a292137494a465d993a34ea29ec53d222a43cc237910a8c3311d423990f08bcf04bc913457f8baa09ba29ec53d08e211f49b1453da63e11dc98545098a1211c423e935e8a134c6c23b93068a0718ac31a85ca8a0356ec11944c384c609a4547835c850f11bc14344958ef257341ae4493969a2e92247c5d90ba617749b9444b88e211f48f1432fab1231ec3328d9086571c141c34307866a0e0a175c00707de0fc41838ef9065e0cac0568f1708960bac7ae83ad19020da414e8f3c88970cac0568f17060e0cbc77c8fa907de1ed43d18fa10d361a3c64783ad1eb90bae175830705e90cae18390bd05d50c1e1838fa885d73ea422582eb05ae0cac70e444b9f52123c197844a891f0fbc247444b88963cf424a8493000e08bc1f88c0f06d20e3c78b8b39015a031c9ec44bf871e2d2a249c7b51dee)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x19947f680db13c11f662468a910806166c7088a63094229cc2ab803128f6236c45089428fab166c2468a91080610143ec8575150e1f5470895b314c51f564d487d9150e1f542468a91047a166c5398557152a12b415988db114226260da889d1286298a3ecc7d90faa26a42468a9114e6155c2028407101e12a40d98989168e51640154989946a1f642468a91135208f42cd8a730aae100c7088a6309425164a7247d98faa123454889a90b3629cc2ab8405080e00c4a3d88dd28021f642ba880f095228d46228221242651e44438989028a0e34a3647d9891a2a445398557018e04fe2008405027d1f562468a91135208f42cd8a730aae100c2028407153215f4b0e8a1f11b6237470888cd2802298c3ec8a87101e556c51a821704461f54063811c92db1014203853f1cbe14da246ca3d0cfe298c53985c70b6a1014203848d2b8625b42838a7f14062b8ca5b8a870de210fc25c9333268611c451fc4e721f207dc8b74a03947a29cc2838a7f0a26262433f8a63005a006c2028407135205a40a68a0316ca3b8c5434a03947a144c4c489a9046e1234ae18405080e2a642bd880f146a0f4c0dc8a0292db1014203896d150e203c5b28ae3146a2a644d483d3037200c411d8a03947a19fc5318a0301f20fb42c38a730a26141c4c48a7f299a2b524b6ca3d0cfe298c5398401080a101c21f8a3f25f1123651e867f14c625b42528029003610142038a4b14864ccc21f8465150e12348814a4b947a19fc531896d094a00a4200801b080a4bdc21f8a8715c626a407080c921d1290e51e8a730b8e00b42da801b09b61374289850714fe12e45438b651b2a1bc40b49180947b00a4200801b080a28f454c94b7148603847f64a4789b6442a521ca3d15322d945438a9514e6100c20284071a7e298c251843f266628fe25c850714fd28f654a8a730b8e16d42008403080a101c3b0865f0de228f469f8a6309464d8c98484db26a928f62e385b50ec21bc45398a950cbe257c51e8029003625b407084b115c607dca944a3d952a29cc014801b143e1f4c5b294b72b822a1c4d480e112da152c06484b12209287e2e385b50de2287a51dc405080e571a50fca9514e610042038a990ac6197c504d365262e136c9b849fb8ba220d24f7c069092d22762018405113925fe3e2897e93cf525c2cb43b38806101c37a83b2938705bc52a49bf874e09dc4e1499b8806101c37a86f71699260e4fd831912c925e620284071305256620184071416388c52c49538806101c4a949439d52280a44bc6f7205a225c39243b38dee0eca495c403080e279c71189f4922f100c20386f50dee2c5a469d47b0061233e53b8e23142122e655588dc914b0f64018420584761f2c10248a393f60c5c546489d81fe127a253c4a70cde3b6a411c3cd00611fae25789408fb310fc9e647bd8e8e1f043ba478b8bc2550a36ec3ad06624e74a1146cd83920efa2a4c3eb07ce0e5a279c25b0bb61914ad3827089e30fcc01844c586660e141c187a50db9123657180e080cb17fc032448b8f4a1e021d9ca1b1c462a020c5c5c70b6a170c2de8403080e05ac0c58505123d07962a2951480630ecc018812b8806101469f4031898a291c2c083b30256294c4f783ed080e28ec5d0867701f200c45218e07162612a44cd8541147a06cc10b823d0b2a237c46d88dd117e22843f59401091a122c2788a3f02de13cc0b889791412027c44d814503ca119427444f18806101c711850f114900c62628ba11476291c1d9812b14a627bc01485c30a8a10fc75495151146228450f88cf11b615244cd951303920b2401884f11479152648b878b0a9113c6200840525ee101c9998519098a04ac52984db09ba15d499d916d06a255ca262c3b30256294c016801b080610142038b651486144c2838a3d1a7e52dc4bc8169147e28ec776899a87674e0c1d984f089531014203889c876725643ec8a470952091c3de8541098a27bc36683b315d2290a3ecc12b14a619fc56e8a3a8f7b18c4262c9590052006c0708a3d080a04ac5298fff1486075c4f784c50ae2291c12384a909e217f62a58ae8898b2a2c2628a4687671014203880f076512a625984a9149613c633f8a3a8257234c52387bd133627bc2fe88d30ec200a42e18405080e04ac3668573101e0b34096c27705e904ae278812b11a61d8401485c3080a101c2b98665101e04b44df46a78806125a2fec97d0c62290c27889590632131452544f182561ef44cd80db0cca26fa095ca4f1496234c095867f174104ae4698a47149e292c3de899b025625f452184c5880a19fcad98a3a8257234c3b0812b0a3215ca1d9c0290b8604b616682f882571ef44cd8a43147a10142038e590f4e234c52387d913de250c201849714760ecc095824704862564b318978825703e433b855d0f7e16041f683f70802101c2cc892b11b6237445088ed1226122c2fe877308821a9c36b8823117204ac9818465220504ae27884c5025604b43f543b393de1ef44cd8405080e39643d38403092e28ec07c8a3d0f56203c50f80290b860b340e5858b11a6291c2ae87bf0b021f641f68023018e07d40fb8ab701b62564492824702d616649fb88db11ba1fac44f83b30906494426e9134956f00a42e182cd1dd626fa527ca4f156e389c4df4ab7862627ba527ca4f13de1ef44cd80db0626) (ReplayFast.packedGroup 6 0x7fc9899343119a118c49487728d4f59ac018469183ce123412989a5133e19c6181803087670e4c60d43038e92092449a425381de100c20383031c462a040f389ab091a29d42cb82531512414449b84b91526234446295ad1015094e0778a7503ce26ac2cb8403080e0c0c7118a810b0a094c24683b307d22b8c3538a9314ca1f143ba45978a8225f44a7430383ce03bc4d58a7506062a4c571894f01de079c4d5830315262b8c544848d07d229d41298a1b0b2e29941d98e9711a2231434845978b060ecc2018405080e19fc5038a970ce21f0c47888c90b360964540430381de079c4d58253091a0ecc53a83e9080610142c087c50ffa2a242a1905115020c0c46d88ed0cd2165c24b8a648b2f150c8288a810606165c46d47fd891a1f142c080ef03ce26ac12983b307d225f4353854114ca1dd6250859311b623b433b8a068d4f03bc0f389ab080a101c72c87a70d4d19c633b867114ca19fc54b46918b3614ca2cbc8cd1d2d0c0e2cb82430a1e262a129c405080e1d043a58e591511079e0f383d30e9203bc0eb82530af6161c2e385b50de21234014801b0eea0c0c2b0895f01c22074ae1881b14e224c43484561818e257a181c1e707a612343dd81b914de08f42b080c706051dd63dd8401080a101c369934926ce4c643ba846509ba32d449845338a0e2a02129c5330e92079e01887fd04a603bc53a8587091a079c405c5131315161e2b4856514e914ce3fe848d08061014203881f0a661e943d6853f0a6e088c2a0880b04a6127c2c38dee903f1014203879b0b3a14da299c405080e14ccaad853f0f4e202c2a08253113a12344af8587818e1a7c2c387bb103a206c49887750d221b4c538458781de0fa424683b314ca2a5c2c387c30cde23cca00881d8d5e00c2299c533101700a400d81d701c2257a299c2250b16207429987b710163ed431c481d842e16843fec1d701de15f412987d988021014318c8f725ae4b0423092e2860703bc0eb857d0c6103be18180ef0952028431c46b1844652f2181c303080e03bc7038a78860703bc254822316ca100c202830309320c6e58889650942256a181c48d10fe00a4077801b080e381c0708b130a8212a40d98b650b8e16d42e185bd006208ec1e58303028a51c44b2831b1c4e59e2181c3cb04760c0c01480ef0036101c70380e11626150425481b316ca1ac44b2938929c51ac620084070192437a181c0ef095206cc5b2848d14de25743e286b104a70f2c018418b8802101420392fb267a13748b840ef8fb203bc3e980290036100c20294b703161684ae0821b04a6038424c8303133e26744a5854b087e129499a43038aa60c0c4ae8a5701921294882430380620f2c2a9848d0b8e16d42e185bd12a2079c48f8a3b12f5079e3e383951895062e3fe854101de52dc3ec8401080a062c4ff89910cfe27c474b88d7103a00c435780c71fd9062e3fe854101de52dc3ec83e9091a062c4d389170cfe267433b887f0e55062e46787fd0a8203bc3ec81c10b060fa424680310f8e08ec1e588e70cfe25441818a591d2e19dc07c88d70e56207c40e88850de6079c695851303150c0e3e381c10e96160c1f486f5126e235c43d887111e20c0c1dc495180620f2c11d848d0f8e070420184071c46142c50c83f51106206c43d81e71d2e05344bd48e780621f1c1f48403080a4e0c69f8a610cee1cac37a850714f9233e3fe85410fb21d2c2c183e9091a29c42a2867f14ae3a5c43d89f30cee23c443fc7c700611ff62a087d9091a100c20287c30ffa151443f86690cde125c52b4545891a100c203854490ff0fa420184050e56295c69f89f3063225723fec48d0f86150407794b70fb21d2c2c183e90806101420387fd122e21fc478872b10f6267449b8259134121fe20184050cd219bc24b899c8ffb1ff40184813a1d2291c88147fd8d0e4e0c20184051a7e0f2c11d85410fb212344af80c70d5e204ca0088cd10fe3a5c49b8d2b072225623ecc7d901de1f4c034869e81df5314077459b8972589a2a2c6f50dee29a2104c40108062db2077c8cf091a100c203820914e22a3454289ff12d241442c081c101de12bc1238a7d0ffa388c4738a170e0e143c4c342098412166c501898303821d2c2c18b4707d2123420184050a8a12b42c988e711c6254c47886690ce2127c4f9895101d64144123892b13ea1c1c287897292a71bd437b892b0632254a104cb47131219bc1048a0393ee0c644b04989951a2a144ff894389420792467c12b0b36233c337867713fd233e5a382090fb32a144fb87d5862e00c21bdc403080e1bd437b88ce84130dec2a284a104110dee1f4848d13360dec537459b968e0fa42468a5714be298452d858120a212b42a1874b12b2164c37b88e311e219c44f8448d880a29cc2468a910aae166c3ea87d9152a12b4aed88db11ba23344898989146a280c348894293131f642468405080e203c4c48573143d26262038405101e2a1c2468a910fb22a542568a730aae576c46d88a11312166a501c48d15221f6454a84ad14e6155caed88db119a1f542cd84051046250e54c8fff150e3a5c0958a628fb31f542cd848d152229cc2ab8403080a101c7088a6309421f64543880f1c0e28d454c87bf2cca237448989431353261401849438b361f5420387d9150e381c54c85c70b6a170c20085bd080a)) (q (ReplayFast.packedGroup 6 0x582a1f4c403080e388c50b86f70a1e261c0b683932cb61c92095c407080a100409592f926061174988412b891a00ac0f380ef1466101c202880f150a152c09581bb151a0fa437a81c90b8e16d410286f1287a580c1a58351142e05c401893fb072245121f4c6f5080e10144078a850da62a5c3a996b3142e166c46088db11a508162028407268611649ab41bb8256101c20280ef03ce28cc407802b091a171c2da840103763e54a5b86f1152e1b4c9b5935708de4c4a0ddc1e703760fdc53041bb83ce101c20280ef1466203c542843f07d204ac01581e7080e10140778a33101e2a142a5848d0b8e16d4200933d25f215c499986f1152e11bc369934e825700ac0f38407080a03bc519880f150a152c24689a703760814546812b14c210fc2838f9514fa149446888c50a2656b44c3412b83ce101c20280ef1466203c09589a70052100400d8405080e03844b480c907ee3e5487590f908b2440a1fbc403080a101c12c43e98a0e3e52102c1e7080e10140778a33101e2a144d381bb0056152c24680290802006c2c887c528be15d446d88a113fe273c530812b01c225a410280c921da13743f5437b88ca4c2a1b9c401080e204a181c5870ac6165c4d5420588021014203933d261a119488641ff8a2605a20f3c48d03ce1bd437b87d51255079e202840703ce203c0ff41e787ce00c418b89af03ce0dec24687c3095a00ac129859311be247410280310056094c246830306e615d2181c30325c61b241f9872487cf0c7401842538aae152c54142058d261a3c0f3848d0f86081436483e6840b1a4c3478663040a079c12943e78e422484471859306f7228c0184253891a1f0c2e385b50b8616f43c3857500620c5c129875306e659e42c996b311be311c4d9437380622ea49be425381de27aa102c1e7091a1f0c01585c70b6a101420386f1040a203c4a7857304a62a4c256859311be2474181868f0e5213c43ec43038802101c50442538da6217a102c5c70b6a1bc424687c3005603bc2008405145e28dc2ae86d30cbe4d3c98f9371038215cc3a0896c83cf079c01883170b8e16d4378802b091a10042028a070da6197c9a787fd263d079e0f381ff806203bc18b89ea83cf1f4c3a993d10ea600c418e81e7062e2d943e980ef0052100400d8405080e1e047f680e10f2627dc4f88277087e128c4e991d3259e4bdc99985d9008a0fcc356929b069649aa0f3c7d30052100400d84050f0a3fb42b880e6805700ac5388547006100ae0778a27005629d43a987d1006248643c286c902ee150424687c701de289c3a985450ae25acc5378a0d28f60e4474541778fa200a4200801b080a3fb407081b50d3d00ae0188407080a03bc513880f14d6151424687bb0b8e16d43b086f1005605dc0f3867f14ae10fc4cf81ff12ba129499c41ff87ce19fc52b8407080a203c53585510e8e160c4f9867711da24a4ab483d71752271a0f3c99f080210144af8a7100620c844ae80db138e0f5c96092dd08b24b5a0bbc17701de289c24687bb0b8e16d43b086f10056101c202880f14d61544014801b03ae15ec2b0895f01c2570c5388205006105de0778a27091a1eec2e385b50ec21bc40158407080a203c535855114de15cc28e897f11ba244c45295688057101c202880f14d615443b0840102ee29bc2b9847b0a3a031c0dd88a5005505de32f8a710ec2101c202880f0052100400d8fed02ee075c2bd95c301c105de2038405101e29ac32f8a710cfe295c21f84010cca3fb44e3899f01b62574252933b0eda4b3a077c48d07d2079c12987bb02ee267c2a280ef15c629ac2a881ff0cbe29c433f8a570e5619dc4f941ff84a605dc0f380ef091a1eec0ff840110464b020ffc99f15c629ac2a8874903fe52fc4668929135107fe22c882325b903be0bb854503ce123412987bb0b8e16d407786f114de15740ff86d10d960dcc181855d0b02267c4a2874907d20fdc2018405080e196c3b6846f08c611f4b3288db0a3a4b4496290db119a23b40fb94bf0bf645447cd85ac86e703bc2e385b50de2079c129848d0f7605dc0ff8a6f0aba267c20083730cca1db44e3938921b2036c55a437394de0c0e018898527e251ea0ffca6f03fe100441192c283ff1d2420281c110464b620e0c55d08b2118c45c966482ef1234129856302ee0704018830313361eec181966b082a28520e0c48d01de079c129817709222b8c2e385b50de207040ff80308383158c36987bb0e9210042018405080e1bd437b837b141e07043b992f504b225620ffc5630da61eecb35892f123a5a4c1c883731422142c0ff8a0e8923158c3dd891713261244018417784a6158c24686d30b8e16d407786f1005a100400d84070eea05dc4be92e102d2144c34841778ce21dd420184071c46094c2b1848d0f761d240f383e902ee2b8c4d085850d4e23b43348403080a125c4ce8677132105de20184071c46094c2b1848d0da61eec077857d0a2e05dc01883032cd629ec497891d2b1a0e340518ad08ce31dd4129848d03ce245c571867113351dce202880b29622334494933b08de1dca405c4630ffb11649b1477584a6158c24686d30b8e16d407786f1080210143ba93492632118c9b84775880e094c24686d30b8e16d407786f1080215ec4af81f710464562353c7bb12521a9a0ffc5630e92100420284070972) (q (ReplayFast.packedGroup 6 0x100618d826904ce0dcca348e4113690c6e134826706e651a420c826704c610041e79197059e2bc418d440186060c3c4cc43b3879e0b521b9c30307661004158837304ce101c91f440188020ecc20cc303081b0c3c50e440784ce098c1d9837306060ac41729196880310041348267077e07241d982cf15e110061b982d507650dce20083b3059e09a413383d707b60dcc366899888030ecc181830f14a10ece1348267080239044f1840707660f641df81c91319101e2068e4113c610042e485b70b8a16fc20383a72cf5101e1ce89b10752277c1c687c104c609042038926882b195c413440d880239041818e91098618ec18b89d888170c0c131826504ce465c17f9192880f0654440400180023daa202c63d054d0ece1d989ba8807119c84344019c8226ea1f4c0df05a90dbe134826502d60dbc4d8839d07050f9e4ab8955079625221d9c3cd13690dee1bd898d079626d21bdc3c907aa26521b9c9bb14a20f4450e4303860639044d6832d84ce54bc1318267064724148dd42d584c6099c18d90bb05aa465a18dc2d105c64322181ce41135a27b41e483d713d20c0c502430981b62cf2181c26904ce51a20efc01b1d06035ca8d41bd8f8a404200bc01b002d065637b816d101a217448e8199205a1c940a295a481e31aac2ff85dd00720fe4030825d06d2019441e883b2746224c3fb885511d210647dc808103be0cb43398441094a03c40ca818d037a22a2129c3c3077e1944786420983ee02eca68420585ae0c8a0ffc5f90baa187a0f4c21b044607f20f3cc9720de1acc85141c18a9e159c2ad8d8881df3b5c59e40318a7e14e43a8857c805b12c42518aa2803700c401680ef00360c5c4d7401b806200b4343937d0366006a0c5c0a110c505de2ee840e81df0f9c016c03102ee03bc0c5802d0035062e16784bc81df00c40bb830901de006a0bbc01b02ee27740c581b3814218a20c5d38302ef05e400d414f85e60ab20a4c7cf165504fe13b82a282571aa426d918881df18fc104402d8c760822015c7bf294100a612187c50dee05b40a740238dee0eca00dc0ef091a171c01685b50802006c2018405080e00ac09580230cfe04fc37881490052203c5718a3714461b4c97a8459040a144c26e816922ed00a6015812b0046171c2da813f0de20c0c0a48029091a1014203857b02ee062c23881b32686070488041b3880a101c26d8a3e83171004202840725f24c043698a89097214ca0bbc13f005604ac01185c70b6a1bc433f848d0802116422e81b30da64c7a014c0290802006c202942702ee570ca78845901c243b20a4c02b027e0c0c2e385b50de204ac011867f01de12342008405080e062c4078573167205dc3698459263104fe09580230cfe03bc01485c3080a101c0a4813f0316203c2ba95130636079c06d82c883cf10042028f72831728bc2508a2282930524011812b0052100400d8405284e062ca5b95c301c243ec22c90ec8317008c2008149031611640ddc45d262d062e589812b004619fc0dd84a114b603bc5118149005600b400d8405080e4cf40c5817709720d440f38a58837704ac33f8b13029200ac077802d003628bc5418a5f037628ec0c5817714f60d440f3c50f2ae605a20a4c02b0a82155c2a5814916262a0a0e0c4dd03ee45da0bbc401080a101c97d933d09b64d22011c023005603bc2008405080e4bdc99981770816103426e933b22da0d441ac926b23a64b3c99c82ed0d5905de2008405080e4bdc26d9332804700ac077848d0b8e00b42da840100361014203802302ee203c5b28ae30de228dc369930b26ae13740ff918082ef008c095867f005612342e385b502ee1bc40d986d3038200a400d81e72b862c320f3c401080e15ec0fb89d4838310041bd837283672a2421f8a6482ef008c09fc13f0ae205dc095413f829200a400d812b2b8653c4070813e829304ac01585410aca2a2a011c02b004615041298b130605008e01580ef091a10142038149101e28bc3e2859311ba50040e08e070952265c0d9823d00461194a9281e9128225dc26e84e70a1e28a427895968047101c202880f01de381c4cb823d095206cc3a8848d0f8a164c46e889f2802237c45f812b0056008c90c86c909da05344bb80290b860b34014801b05f21ac40704023880e101440789970046100400d89b72b2a5a3c06690cb09060b7c0f441c1891a03bc20384050292203c51787c50056171c2da84010de225b451b87410da607049854149825619fc09580ef091a06ec3e2859311be24740a48a2314b6079c2ba857300621d4c1f486c92d66282c1fbc6f707221c921f4c7532431079e24687c50056171c2da840103ce1bc453286d30e8e070498c41e781de288c09587d12a15052621f8403029204ac20081e712c2027c31e843a83cf10fc018831513ed052609580ef0cfe05244bd843f12f10526246812b0cfe06ec015814903ce10fca40895883cf100c2038ed9142106ee541843f14bd052624683930dee04ac343802b01de100420184070f8a164cb2b88df0292217448e88972b261c9442885d109be139c3f183dd25dd04ae01580ef091a101420381e71466203c54281bb168e2a340958f950a9610042018405080e096453084a1087e4bdc2c9946107d104ae0f381bb151a101c20280ef1466203c5428403025629f412c8a610942) (ReplayFast.packedGroup 6 0xdb672d8f011e9a00dc389836d0e6a10d47ad8f3f0d52338a1b6c03704bb1f9c1cd8ee4836f06c428b40f39c0237ac26d8dd880231c6c00887e70e520d6433440118e52185428d8d2f0d66116c22180111d9e3cfa008c21f045a1ca430a8d2f0362146c35986a71daa00449e38f988023004430a851b0326017c01a80830fde4e7c724836901e6173c1a78f3481e704a41ff81930022017c01a825d0736116c2c480830fde1fd43fc939f0fba200c43288fb1c92403c07981530a92187c1b68391036e1c7c9d78b6e8d4f1ca430a851b1a5e1acc22d86a708851ace10f822d03620e6c76a85890b1a010c2e987731bd6137435985168ee7010c10f822d03620e6c2c4858d00be145c389942f11f21fdc4478083125a064c26e8f4c8ea31ad420c4677824e04a433b846320191cc63f182dc8e57116c7c884428e530d5438dc7a10f521e0422d8f6d08851bfe7318e6d08c63a02371c5dd225901e603c84188da337649ee8e008323064403246b1806e568ca0686b08d9b4f4c35846b38e26550420746b1806e018404146a79d9e3762352c45b1d9e110a348c45b1966110a343ce1902163d2233fc67f008600e46dc467f9cc600d46ec46738d521aac3398eae8cef16342c58f231d7e3f6a339cf4b1d1d19c60208ee48cd308b410f8735289a10e40d8465b8d4a1aa4355944b1e5511d60a280ce88b711d422d405f80c2018c02f46578026372a23fc6a90d563e647a58f1a88b7116c23984671fa9116e7f5845b1ff511d62c5858f281611d4239847f1c6511d672384751ff518ee1f785890fa61d4c2c046278dfa556431084f70d6620dc73e422b84820274632816d04fe1854b12822a8c4715acae046218dfa589a302c59115c917f635585d70eda191c36f890f1082048400645fb8bc2011426d8ccc8b9701d466745c9818a194c1644103820600ba2e3c0d71ec9170e06e80d502f916feab6943c8b7b175401b85b780c6043c7df8dc680f316fc303860500f200ba2dac7510f01166e33b8b628b2f009c1f784f1087e0454089833906b60f0c3d4937684db096c1364587a3aa01922c1c6230b4618822c0c609227915c625c8a6c8037006c65c456780361b8a2b0c01b0e61140e00d8502812f006c04b44178036105a0cfc01b033d154600d94068a9f006ca8d451f8036147a2a3c01b0dfd151600d94da8a67006c313452580362c6a28ec01b16bd142e00d8ada89e3006c70444ed80363092261c01b0efd023e00d808e897b006c42744a980361c6a049c01b0125126e00d95a082c3006c0b04491803654da246c01b29a9120e00d878888f7006ca0c444d80364ffa220c01b272d05ce00d817282fb006c0be443f80364e42017c01b005d106600d85ca881b11ac23e920e880f049c3558824880302e462642b18b920ac21f4c3a1154d09161248244860f05ec18343e78f9a42321bdc68108990dce1f5939486df263c6154343848e2b82196c40919950c6e61480be861f08dc56a4309872a30f2158c7090685097e2c2955e84570e54a2241e584be08aa077c5651ead02761c791a8810f1f1cb03402786060ac40f280ef013a0dcc01385c506220c3c4ab83e7148a021c2298a391ffe250c52041e581de02741b9830303ca021c720840683cb098c13382f506e602742e2802708a63ffc0f2830304ca099c4e089cb087e48e417f920681df0c6c077809d061210044ec431b83ca0cb2158c26904ce0dcca34836f04d2099c1b99469013a0c0c184840d1369079604e826904ce0dcca34831b03ca52dc158837b07920fa4043841886f70c6c04e837303ca52dc1bd8a45010e128451c4419945a128451042b1813a0dcc0f294b70832274418d84ad0942276404389c083cb106415881e508030c0c18b89ba85630794189830283cb0c6c04e826904ce0dcca3480270b8a52dc20082b1010e11042298fff03ca28741248a2c85630c0c131826714620ac4a954441880202741b994b7063609a413394690606009c2e2808708a63ffc0f28a2d144228ac2fe8a2483cb0c0c1e48a4514720794520440188320c6c04e826904ce0dcca348303004e17144da89d9159e021c4e889c108a63ffc0f2840088330c6c184809c881703fc24d43e9946212b4516437b949212b4522431b87d20c6c1bd44019c82272a1f4c37b0606390418889ba87cf0dcca5b809c86f70dec131826712ae0f2417a894c876705bcaa7437b84d2099c1b9946906df2554181831514390b568f98393032a237a077c0ef06060c5418b896681df0c0c4ab83191491027672080ef013a0b544c640ef813a2664134826706e651a4720837a813b3904077826904ce0dcca348027003202744a683e707d1027604e85b7004e171400c8af11bfa114c456431b862a0c0a077c303062a03ba182c7d329f103be08380ef04d2099c1b99469143a009c00c80df076626ea04ece4101390b5657882d4813b0c1404e82d305a2102a04ec30304d2099c1b9946904c609944c689d101620c6c4a689bb06f60c5c4ec836f013a0e9c151436f8b9216dc2e285bf12de2b1c36189e086370c0c18a89ba860b0c6c1318267060a0bd44e8430584c6099c17a831b080210642c0826904ce0dcca34830307da098c13289bb131a0dec12487cd037247dc915830506de085444183f5071a2bca20cc30301de101e4dd83151299)))) (q (q (ReplayFast.packedGroup 6 0x211c05c8f6901bd058619c802e81bf0b3c42380b9058a3c342dc82e905c23ae433980270546416c0db80df155a064c8909549009e07bc12985810586097206fc24b01be05cc0e494470b020582125c013009e44a414641b7859e211c05c82c51e1a16e417482e11d72085c10c821b04a606dc8908193155a092c39d801306660a322cbc6c31b2e0ba41708eb9108e116c2cb82ac8ce719cc17082e9235519de09a802e8ce7468417292868ce30fbc19c83a3005d0b0e19f82c3005d19a60cf853a8cb706d40aa4537882e14da302c79d0f5a1a7a2fdc5b90599172eadb8f288b1f1904474458d83a20734017458b8466560a2c4c17b0285131e2248759098e127a2c0c07300de033a2bbc22328124e2c340849c8a9317449cd439f89460e7a294c5dd2929146e2fc8dda8a03139c46a941f02ed13b62768501230a13848af450189aa135c8b344ed92ea462a260c39d09d9124622984510c9e14ea008c0110b95120e008858088ff0044492447b802227e223ac0110a01116e008872e834700440d141ed802207b2221c0110a510e8e00883a28737004435e436d8022379212ec011235d08ce0088b7a846300446cc422d80221afa113c0112b0104ee008813a843f004424841ff8022540a033c01100cd06de00893bc83630044a2441ad8022120a0aac01108f50466008937681e700443db40cf802208ca02fd43d0de1004602f801108de11647f5805f002211c42378fcd1c8d004602f80cf0e2600447f88ed51e023d2c7fe81b71ce100460678713002210e43f3839b08623eec02f8edf285e3aac47c851b111e137475940cf80be004421c87e70ba616242c687711ce206b4368405f80be10dc008407f8c0a2d8202fcf9300be3e3c22e8fac80bf3e4c7e68fad08ee3882008c07f02aa01fc02f8dd9019e0044430846501e63e146f1405f836201fc02f838d08b6110c742944d1b6a10d423a9454819f01fc08c8145019e01fc6fc84351bb211bc6f341b180fe004438981b10e6a1f9c8548dd30baa07fc6fc88fb05da20cc13741b18e2601fc02f838d0f421ebc700873f086a37640d88f011e9636e40dbc65b17a106c603f8e011bd603cc35486b0819f033c0aac67f1b6901fe03f805f071a116c22185890b1615cc0aa84351e4a13020aac07f00be004401b838d036e1e2c41887f702aa06c40c38fb906d906c63d087af043d055602f801110c2162c2c4845b088615cc3b0807f071a1e843d781b109ce05540c3821fa56651320aac78b10621fdc2f080370d0e3ee47298f0102aa399a0dbc58b0b12116c22185730ec201fc02f8011006e16347d9847f0bbe09cc418882f0fee241c36c87130e3a145c3f38187085e3ee47c441b18d5217ea03fc07f0d4a051434881b1019e3884723846f1c6506c62c5858908b6110c2ba805f071a08b42c6873515a2145a03fc45b08863b3c03f4119843e08b402f838d03620044334944d0fce1fec389839b0ce101fe22d84431daa017c0088589043e089c2c5807f0bc215d40eb81f91f9a1bfc0c98677223d01fe008805f071a398c33481930aed00460088dbf00be0e3422d8443046208b410f858f00fe06dc0a28193036209742148e851ea63a8c70681191d4e3d8c755425d8e263a7438f87e70e6a3b0c3398bd0836f01fc38980111b7e393c2a4825d0fce1cd421a8ec31d3a19cc26d8ca080ff00440db87e70d9a393c21a8e9d1d5611c403f46cd80be0e345c441b780be0e3411685890b1a087c0db825d802218540a280cf00ff1a44706405f8022097403f8e9d086a017c706871b019d01fe02f801104ba38346df807f0d9a1c4c39e8739019e3b0c33984e719411b3602f801104ba383403f90030e52176475e425d80be01fc22d84430d9a09748018f908e5351340c384710da239c212ec0370e261cf412e471b828a1caa366c05f08b6110c36681451f211b3602f8db500fe36e406781ab0e7a513202fc05f0cff116c2218e851bb21a446dc867f002236fc6e986cd10620b8470b46cd808a223cad1467f89ce13747008ed51bd5017e008807f0d9a1c6c3f3839b08b6110c74285890b1a017c348867f0ff61ca428b87131dc91ca674e845b088616242c6858b0a2e15cc38987390ec23c74761405f8fce017c03f8011030e06ac33f87fb0e3e3b84ae9471f9d3a174c6988eaf1daa3d2c76186e31d1d1c6e755845b08863a147c985e10e7a400c7388edd0da334c47f88ed51e963ff43718f268d9b3f3422d84431d0a00443668de31f1e3a9c2f086d10fce0e6c02f95d3180e20ac258960c8da31b347e68de300223a9c2178fb700c6043c61a82e11ecd1b3622d84431d0a00442c6858f0d9a10eca3f82a68d9b116c2218e85002210bc22c8dd91d3a3e24031810f1cee30d2359c82b0fc60f72358c0111b7e376402286d08a933abc7808e4e86db3f447d985e10d0d01fe03f8dcd00223a4c1b68f3f0a920db479f81450cd23d6c353c4e710c115260a287e70d6613021b6c45b088610d42148e850fce3d0c7a48e1902163b1203fc0111d26373401b85890b1a396c1b68517030e152479f807f1eb615dc2178f431f721fc4415878a8d0f00dc66345778fce42a436695d28a93116c22184351d0a033c70c407f88b6110c7808f4d0d5200dc2c4858b09b605dc2fd86b111221d8476687f90aee018c0fb868700fd) (ReplayFast.packedGroup 6 0x1c6e1e483d717ad08b61ea83db079e33da08cc36d045a0d8a08ac11502311c260b696132b311bfe3798fae887f181c151408d811a533a08cc113023210fa366c5dd0bc22f048fa46078c0e0972261c16509851b0e0c9917e8d7f1c3c26045038eae1d6c281455181a21542348c75d28a51a1e1d180e6830b00740c24117843a08bc08b43a18362097208ec24d0239052638283a1029119ce27184ec8cc713b427392e08c9f1d54385841885af332416b8d328b47090c550459780a23ef2254c4dd09ce443a253c13b287510ae85890b709b642d21e2c70d0e121062192c4ad06490e5e32780f2864b12bca1c43138e5a1ccc07942e989ce139498b42e38e2203ca0c2c02503090b5e1c98b6e820b0874117811e817b02f408242d397c20f3c67941c79e8a05620b0d62321a9022e0e3808b004e0b3c13d816105c60a7c243824d0d220c72168c15f0125058616782e3090e071c16982d1004e12a4171863d02c218fca8f824d05ae022c14f827b023e024c18382e916ea198c35f42e9859e0b4494392851236172466e42d7859e0b8c24381c705a60b4401384a905c618f40b082cf0c7e547c12680d101160a7c13d8639023e03f4049830705d2246c786865105ad0ba61f9868716e90b8e168816105c50b4e045827b038e009c16781f302be0c4c04593c705a6071c0af81f705a2058401382ab0122025c31842d3838e057c045834d03e60b3c1ac827b05a2058401382d305d20c4c15580910a3a02e492c922d24ae47e4919800b8e3a17440054313853e121c049811e85a30c4c045829b053a4f1c1684313859e022c1a3835305360a740e38313072e0c767418f64862702e436881c905890c4621d84f90a2d0b5e28e959f05890b460b083110e360f1419282d1247a0b5c972431185a60ba48fc925720c20b4492741c7859e1b0c24386c301160a7c08d82cf01161b0c13d863f0c7a0a74188831d01ce10d405d81610e36022c14f83c508560c4c0e343c5a0fa0b5c82e4325a46a0b5c96043118d86022c31e82cf04f60a7c366862d063a0c441e2875b0b2d0c76167959a86270bfc91a923908b248ea0e3c0b5020e0b3c0e392d30c6252f408f85412a3e08d412a83132502064c5a9914c8627018401c80810fde1fcc9cf884d050a0c7419285a319762efc4f28eb486230b3c33942d186220c4c168431d863a0c4c64d8c93201e129a361c1610d860b8e17182aa8cff19fc3d281488d871a746cb82cf01160a6c1a3835506a609ec36686ff0d863bac0b0871b27021c7c91f905d225e48f492085d7006a0b442db9235085248da38fc2d705fe4b9483e89fb25d11c6e8fb82d724111bfe167811b0da302e412982c48d9b30b474146c3859e0efc339c673063a2c9a0b0c08b0526058235fd157032641f234dc0270fa2142c34d416182c20e5a215c2d7246a118c91c416181160a4c0b0437b89fa1ac20b0c0a10236022c9e3816085630e54561416181160a3c0508051004e0b3c21d8ecb00ee058405d80e7005e093440c947f066a4f120b0c08b059e0144050843b00ee05847758ecb0c720e64215827f000e2c1c15880d10746095435e947f25a60dec3d68e310a491af627c86b1806215d2158c0a108763b2c045828f00a20ac4167807702c2184413ec02704fa130420c87a50f5a1952352c38f19d110ae045829308551a460af8093022d19ce33983130d2119ce3398be08d23322c1e78bb88d0f3f1c18986868cff1bac3e7878088571a74215808b278e19fa343c393190519fe045811b00a218e434e82e905a60b3c21d8077051e0584775925712361a541f9867317c2093440c947f0a0e2b0a339c3db079e2abc69c4597804e09f43a844f183ea07c4067431f8a2a1c42188c2d1063e3dba0dbc05301c5022e04581b7059e0c4416982e9233617248ec91e308b210d48e444878c7a53da045c2e3036e3c4c04582cf072e18e418882d305d2466c78680b9058a16e412982a71d720ddc12e828d049a5672188c1b7059e46ec8da82d7232e1174188442b8142365a188c5c923650b4603085f90072174c16842e58b5e0a32170c41d0a2d0b4641a861d06223efa0dbc2e505c2022c16781b708720a5c31e8d97020e0b442e492d720fa4b74904803700c202043f787df276e4b2c21582c285a30b9416882e1247d06de17282d105c2022c16781b705c60a9c1cb8639247e41f496e92e5017216f416292cb04a60ddc7654397859e092a191c0610bf23712171c2cf0142092e34e94f6836f0b8c17282e121c5022e125808b036e46ec16785c9236611748da424b84960b3c0db85c901160b9405082ad25ae0b9496e843505871164960424b8646092c16781b70586026c04882a502c23c4a161c2c30647092c15642c38496024404d81b7059e0a9416181619e1a02e42dc816105890b0e17182e50116438a125c63d1b2d06de0db808b064506dea97808b85c20b4c174808b233505ce0d8828c81bf0e8c071408b859e211c05c82c51e1a19442dc94dd0ce60b8417485c907e6165c06f810701160a8c82d81730026013c146912106ce064c1cb88670fee02120b9c2e905c2476442383f3059e058407e828900ee01cc24f91d102e6089c073417384a2478c2438d13198a0e4c5b44161804e00bc14681cd067e094a045c0b9058a009c023808b09e2058412940df859e)) (q (ReplayFast.packedGroup 6 0xaf419c872892fb57ec137497b8202025c24c4979804e36dc04b49778fa657024bac96512d504464e6811092e70e9c0b4496f8436168246bc8d7161e12946a145538aa636224b6cf290f6506f620981bc89ef2b645ab836b05aa180225dcad916ae0dac3008cb705a906f637b817109ee12ec0de496984ba0a9a16ac24305a9258e031921c8e4b1f143924447888e2e1228dc51b12590ad61d682b48c1f183c282495781aa037401748f784fe001c47b40ef92c6255c0774967a25e45348aa904b1c2a4492242c4851b1d0c96765843a828f0c940a34965873a3b2a1d2c3a50519257e111821b03f1256e15383a504b920e6752883908a923be8ae8da52239051e0a38b05094650e2460c8c111dd208659084b11b1d040e59a902d178d040608081028dfb01bc24e46139042339c37e8d7e884b109430944418bbe57ec138438b88820e2a1cdc4f9073513564ad84d512bd25868db8da52579257e8c391ca92bb158c2b2854b1805256e8f7918323892566744908509ae422a077c96301dd255e2a585651801072e0e585388a9b30242a68c0092ab255468b48ab802622aa4aac9fd1ad1193e3d287ad0c9d135627084d523d50e261c48118807f00fc85f49538f4a1eb43d8864e92a313748ee40c5818a0ef4166494f98c231241e68c38929b07cc06f4417882e14fa254d0cf243110ae21584a91ea243ca4a5c0351dcd252660990011891240694684db253d1e264808788928b2b240648bb09203240469a83db17bd24061eb83d518111c463e28fd70f8a1c820ffc1ff12021c424a1d5f30eba1de2332c6650dbd1a7e22687808a171f44285869e8e2307fc388480f8d22172440749418726330249cd35509ba45fa49bc46f22061374859493599ae0e3c68d492f9e520be2495d2b9259e118c96e491b92360f72494c1f729a1249e57a8bc3165e0e4c5f14925974e0324560491f90c24c2248dd28b11f5245e1d180e087370e6c265490586da251a160c2c101c1240615f841891ef057c0d642c181760b0432a48f187020d6a40ec81d252a3f0c94640cb819a032c55948ed83ee0392474c23108311c46a7d84188dc303cc24187108db704e41a245a58dc2169436d4543897a125a0e0c1c10ab2150a238c4712581220e17580af08e211f47fc464991d2220c3248d1c8c33477426e911c850f24e41438618828f12c40a348e991060f641e58cfc8c33186498b847721d9239e6438c2e91af128c2588afe81df03bc5f848d589463502469cd13193e34b4a8a8cf48e3f1c7c8ce48d1a3ba136c8f248cfaaf25302225d0c10895078e0f190ed03c242c20f1c1e303ba4582461c221154923062568afa9173010ca4846738942317209ec17d0862141209cc13902790b4e59382d3187513b62188e228987130c27684e50ce522b62ea950104e1113e1cb844e914b0e5c22a444ba382112c85f45b58b6a15f243dd163114a21ea325c38906d90e5e3258396915314ac26647b38932125c10d82290f650c4e328864d0625103620690c4914b458c5bb84e326dd228e0ea8e7287770eec77e83448cc7145c9e2883f1c4507260e48662913b39cc0ea8f28912f099c0a095f3057a00ba441cbcd17ea0f345ed487f897a127243dd31d09ca4c52438c4c90a2d15c63e3857080530e4c014484f8f76213a380c2370e01219e0458c348a03010c28043f78f8e0fda432c4e722950c9e04583268b2f0bcc2cb44c78d02131a311c7d30c45217e02295a28e53026c048872890a3009c20c41b184fe06c22c2c5852aad213e1c989c88e0305bc380449bad56126a285c0270a151e4e3c98c54903b207423788c2903b4a7422c92a48be317c440e4847abe60afcb3e483da5be4ae4273915290774a348a184e7254d166e2cd88da906f0e1cb558440906b2404333467389b219cc989459b909222842cd9505055e10f432a4825857e0bd22f8c5f108da11cc94a4823a34a369494642838f760a0a2a2d6ab0a8917c6952928d08f24a8216bc5f105ad207e943928508de4a0240ed2af252211bc950413d827a033a102c0610bf2081240dc7870b6b16d42ba48138b82194430180f290173ca435a94408ffb561c443446588ca40fc231904288cb11f423290948cc7030416644c3a5c2198ca3b84ec81f752f4046839901f6130a3fdc96f13be0e544dd47f5969231dc1ca8c508fd742640c9917a8c9f193c07947e784fe001c03586390b011f665a48b3f169e584459447d58fa21e123c4c78918a11efe013844c8187030c22847b78eda427a3d7c0d101ae00ba397c72f21220cb422e90808f531dc463340b1811602c22a8c1810aa11e861e98c368f272ed41ec8c7e8f170f2c6f04789ac6631e20b3c15f02ce00ba3bfd2dd21ba11f495c416589ce137c95d415d82ca0574017477588de11dc86c4773a9da09c20d8c007036113ce35583fd09e51dc62ab95b48eb31744191475799da0f3c5ed41df804e077c0fe42538666094a385c333077d184e38586128eab41fc83b904b1ec241922b3c0270ace1e0234cc7d10d321e9c7ac45438a86300a3a8c5b9084d1cfe22e90fc8e7716bc2dd86f08e67489465792168e5f0cb4844471b88de117495b43d1a422118c90f422d845a1c6c5e583d117c91cb616f90ca8e57018c03092048e53009c017471f8d564792301c6030e21130e12884c328d5) (q (ReplayFast.packedGroup 6 0x530a102d35508c64cca0a8d225213a30548f1409d840a1e4c1cd809d063a1e1c06880d7296e09a41d4839d013e07c42b787790a2e05f411982a712ca183c146409d813a046a07bc3d5158502761028793073602741ce856701ee560c153832502070a3402989da81ef027c3c38541036a1d8419483a9073a0e34167809512d6034c17a863904fe145c2da857509de0edc3dc86a300620dec3ec84b72be6225ca4e84090756016c2e6809f15fa031ca62810707420dc42de94a111be237442e88bf113e13a40a8957501ee0534081415193aa12043228667120620cc43c826f07c247840a886088b7b027c57e94c510222e6467089891b190dc604f94c512aa528446f885d170a0dc466a43a19f3e486c3424311a24e322403083a0813b0e6c0da879307520e74102809f0f0e159c04e8517076e0c4204ec1b5013e041c4b582f50c7209fc28b83b70d460dec4e887170139159e12a878918821f9c17a43a191ce301c644439b8f2608142de94c504d20ea41ce838d013e041c153811b0c720e6413f89650b160cdc14680bf0b5e16e404583a1073e27441cd87af0282193a1d0c2a7073a046c1cc86390b160a342dd85b904aa25a41058b190b8e16742b3875f074125a61cc811b0d0e014c19245bd87520e741c689750236034c4b5827f04d2005c17a87e704aa25a44d894c511820ca404f810700d202fc35187030afa52ac0e089d90b7a1a4c3b686ed2aea363c0148ce8936318e40838069017e1a8c2be89dd038226c429c4969820e27449c0809d06df01a405f409d813e531456187032aea02741b78ac7178d1f9e1cc811b12d602544b487e70ace16e4b0a439b81160e6a188c31113175314045839e8c13416477791cc81d3182407444d789ae262a4f2cc69094631624b3d0a523da305491447d986f610ea3c9c20506c507b646181ed1186089a3c4c7d328fa1e02368cc3118f60b5463a46739846315c18b8c7c877f5a54629439b8fb21e4c3c495f717465754613431181161c5c4f24205823609dc1a386390da24f1c1a383990c72098c147811b075209dc10282330f5e050c3a280b10622082c21d859d07350c4604f8310840b18e41df94c5020e022c4f689e913c208140a693bb1875108e0be842318c508164b3867309ce482c974907f24820814973475181fa03fc3a8889893c3022c4f08ba6890b121469a49f1806a1d624f6d4c513bd27ae27e84a68f431e8462b49e98116027ca6295c49383270446d49df8116277a4f2c09f298a2d2c63a8c7b1fca314a4b4c63912d1278e6a184a11ad1270646689c092f31d4c3d4c7d30f011dc63b887a88bf7009c0ea85fb082d119665291c081f711944bc407f80fe55d204fc09f01f510fe8a1928d09ba4a7a128c43f055903ee12883a70e8603ea4f0d6a11765277eb4d8c6893bb4d6484c93271d8a477a366c6cd2825276e2d7949c93b342948f6932f1d8a4db24ead32b213a478c762935e93a759fc87084bc93a346d496d90791d8a4b1a4e7c9530a09273664c8c049397123c4e5931d0bae4c6a4e5c5cf139519ce33992c09397174498f491f8f4654e2339d2bf20ee480c102923488070cb42014531923e478a061c531018507ee2ee81fa873f0e7c3398c748183033c09c80c0848f203446294b92ca256fa122c245048d1dd61228775047e2bda4e4c229028604024e3c60d084d1dd6122824716dd11c63ba8470938330dc6248e97189d1cb639690f088e311c487149bba21245fc0ee92dc814f493c05390f0880742242019080936f11e4231917092f34224840846b2079070e04581c281bf03940fa80de8b4708ac5a54247848e168a3b8c7710ac631e24a6c0e5009e253229cc4910a7125861fc83fb25d5204e4e281110da62d5a35ec6b304e1146e2e9851a87771cecb04841683830eec0e046838c92258233bc87d1251107e20f887e8ce323942ea8f208c3f1754746861e8caf015c682454b8aae152c2b18d888b17162c32b451b8072146a2a9ce0f12f10eee2af8552818303041dd45fd85be17f2212c6830849031632980c48cdb09a433b462782e2189a0cac39303290dee28386bc84cf08841bd401b84ce006a2c2c64d10250816347820483bf09340ef456784d219c22a6c3eb0b09106e3e785668383106c0e0854c8cd719ac3368826936b18b420c49858c5a10ec30882a6864b0c941534421884226124d9c3c9179926c6a5595f289670b5c52684b3176d26be21889ad885e0ab24d5c08b092526a60648ac4895f12bc4ed49a7959231d41908c50934b00d426984e7281a05da38ec71d095a12bc565471d959212c463a45498e3a15224d0c4db1865267e394813e933b0b5c2578a4c9337208c480c901254d06b613f80070359266613f890992120a924cbc42f0555254e3ce895292df091cb334959886a10dc156452592b242821e2c3c50a49154e2b4855289b3125c24c879f12dd135e26c84e509ae45e24cac32115cd264e24b849900de0cda4c8c991096212946ab49919646128c584498f931e12c42528d48931f2c542518b00931b10dc153498b89b24d4426f917a8b7b429c99891ef0b7a4dba26cd18126ae13649ae4989829a1c22108c21126c1261e84b91dd264a08449a9464f8fb6145c32785049043208425684af16492616080849c93071bdc4bfc16d2ac5067e0cf8416857b) (ReplayFast.packedGroup 6 0x1acc10344f78baa018c0de44ed886a499a261c277298a49fc261925b24ba022c1f98c530d2649d2274c52b1ce5130e93a927f08de499c261843524f9130e14d906f06a644ec01a927f0b9e125c93392750b6e12fe2149268892f49fc20bc46f24e90df614d803086873ac41d6884510ee0f82154c0270b86230a035c06b0ade0aa4245867f042252dc13b835b0ef20df41a182770dd2075c43180a10a2e13b44ce91c123ba447409484dd11710d0e245869b06fa01ac2b782a904ee0d6c3bc82110cfe52dc1a1841710c511060ec8728882f145c27688b5176d0d0e1be806b0ade0aa413b835b0ef2122c33f82ad296e145c1678da504ee0844245802700f6028427680910136267452682d70a9e1a6c4418bb70f9224e41678da50a8211f449b834303ea170c07580ce86fb01ac2b782a904ee0d6c3bc821109161ba416781d706fa105c8a48441227d105e108848b04ee1ba4167856f06b61de40eb837d082e4a3c955844188de10fa20bc21104ee15bc1ad877903ae0b3c24586e906fa105c0208a1309ba19844318431251a39bc9444417a22e468c26e91a686fb0df4a49911686fb369489f964f251d01ae245867f0552080406e802701aa544426094b704ee0d6c54d82f5055a0a940358ecb112e1a5a154c48b004e057c20b8787123e0d641be80d511ee07cc0f7821f05510df61be841783ee389a108c211082e17a42204211a78e0bf43c393c709024fbcb41848b059e52dc3b081d701b607dc22093c30b9a16c49f989bf0d3210a421b8497028e12fc28b84cb0e26261c2618211209e11a484f4211806e09c441789071792084499644c3a3ca41644a5911c897f009c2e185050ef20d8a245c48b0f0e389c0fb845709024fbc01394b704ee26fc1b187790a49122e71384c30a3e009c2f1862d0c7e12fc226848b01ba0354a8884e907160a7417a889d2ae61e143dc80db07ce52dc28b853109ed14fe39391f28a63051c20e87b28a3f09dc28f4525885e145c2e185048a3f130c48444e984ee130c1a589088987178c013862d0916544406a80dd0526130c35d8419104a135400f84c10519135601782890689130e14982970c5a122ca8880d501ba20dc146801f035a0d6a25fc08f091707d4b0b81f703e21df42a080d501b6031c2f180270c5a113431f86c907ce1854a5b827705ea02bc245864d01e61bcc25f83a716ae2b641229462897f0d6c25f83350702267a25fc6071211122e0fb80c72c2e09dc05782f503e218b42f180270832110c35d840089031e7424544578f9e009c28f878088871df43bd836d11d1110606e949c882f4f1c17e43e7804e18bc31283e70e9a10621f3c67b2a1d0f969f982f8876f176c3b943a18d8226dc8b0846722b50e6e89c8463226d0df63c3835905f90dc601385512719071e3558127038d0cbea6289e08333090c4f381988623191c15d42db86220c5c16d432592760f94714431d8bbe25f2188c09f298a12fc61842e58d4a2e7a16ac9df13d205344f042d1a6124bdc2339304859311e458f41a786c60d740d3828083ff185c36c41bd806e2a720cacecb0dfa0a320b9c223139105063e282d482331aac2204031875200c2077c65105910276079837d02e500c608d8195013a0d4c1ce8027009e531401881bd0436095412680e70176022c0a0839f085e1262018c195073218e414b809d06a60d24027838d013e036c17a889d023218dc60c949d006203bc2ba8b310f0e027c57e82f5055e185401394c5085e145c69f864f0a0a1c0c56188250de6230418487fd06e104661a4835305ea227406d80d3059e009c027810704aa047c07e8093026e04642dc85b1104a067c29f949d0af61b3421784810af6149426a921b021a25744b1411981b618e408c4195813a0654013809f037a09345a941bd809e0e6408f82d10d0d065604e8353073a013c04f80db12d622ac19282e5293904661cd961503aa50f42bd409d813a1cf408c811a82835314045837b13c2157c1d08140823307fc18e809d0c5a18dc013829d0c2a0e341ce81190f0e5a0c34f85410f725314045837b02820e7c25683b7017e31bc63d81bd18610506a62808b06f627a41218599032a237a08cc09d053a0a5c18e81ff073a0e3431b862d086a1b341cc86390b1653143ed8363004e1854083808b016204641bd89e908320f9c197857d03ae09343d78819024605041cf83110a6223bc36888b908ae506a197c9e901625314083874518822784221855f0eb6259c07986ff065d07fe04e829d05ea036c18e862d0c6e009c14b839d06c6211c0ff87870c72202c20b857483ff0bd4316863706c6211c06d82cf004e531408387db086a1b34188863900d2202c2be81ff082e0704341431d813a09541cc83a30986023431b8027052e0a7418e80d70f5e52743668363028213a218ec09d04aa0e641d184c3052e0a74620868700a60c7229fc0270fa61a7a18ec6cd06c613a4362831c89d3041c18889ec8987009c12a808d091a036c3168637053a0d8c19c833d02821064261863905ea194c328853f0f5215ea261c0db0c7209a44bb84350922130c240c6490c610e8665b87c918f506563688f1f032a5ad21cdc63901b2009c12a95c1023e58543cd959f01250dee0458c512afe31d21b8cd331b1a340c6c388cf1b9d0c76083850713da50ec188426984aa))))) (q (q (q (ReplayFast.packedGroup 6 0x16482993c722ca00e414e918d22fe0d5432785d12776043c191828f225507fe3b784e10cc901660ff847d06a601640ff846f216507fe0ff835300b24f1c85841ffa78e0d4c23b915c80b301642f6903680b30a74326835506a6193c02c808b068e08441cd85970d561db42eb86bd22b644c49d383ad001a079447e890f03fe476a35ec4632266191c00688fd0d671a3c8ed400d90820484355800c8b2f0bcc2cb960506f9193605d805106aa09dc14d810501c51046028827728e901661a9805908224544338864d229906de2eb88350dbd00c601881b685970bcc32988a3059519c6237915288230d4c22e915280b30d4c02c8671229901661a980590bda42bc235841122a119c61a9847d215d199636f94831259156683b82df20bd119e829906d2156140484441ed92be07b2106c20d11ba500459b445f889a1e121f0c90712790d16a62839e84231564108846308be119c1f085db04221174b0b80531fee4d8421b93c30852426c9948063068a45f40fb81a10502486a1a2c6b321364ca403180370bb6096c32283fd1e5e4a8c332882910821f7c35e925301660c443ee83ab0246049c338927109de0d149ed837724451af6332882d11fe20bc43b86b321364ca403185db25b61db48ed86bd03ae0f8c19088668d7b02e490d46b385da4b6a332c08b1215194607081d901c9119e108845d08ce4d62304c1270d563d1a1f0c21108ba118c1f093068af715bc3bc446988d20842253c1270d561b72234c46308bf117498343e1842211749e391e084234cdc457855908e64d141089617269a175c253917308be075c96a876d278e4f0c8eb804105da11a4138933f105e21dc1f083ab085215ec304869d1041182610595268af7531406d8d3f129e128c63e44a7a78e475c0fb80531fc210dc21481a121264c8414080632435117e457855908e64d14b0b934d0bae08440298fe1086e10a49e393c30afa15ec849932123ae141c2cf851900c6117c99f84a7016a486a22fc5d70d52137c14588bb116620cc48786651215084622e88af0422585c9e380a11fc20dfa108c45d115e585cb4180530d42117c10894b70ca1117eb0b934d00a63f846db80e125a6051c22f87d308f6235c99f851309be05a48b945598ab211dc39f45598c12441a08ac1a70229115e3758456859311bc1644421834e2532010c021084100ae2ac802a848b1dd42c88244817b01bc05e46a587fa258234fc2490b222bf404f896e8d37256c15646278c4e56c213ec27b04f91a66023897a84cf141c13344218026108234bc3930e111a1e9d4883883a7149c0e995ac88af0ea422b402b848600aa341c9e3095a2352250c9cd095a12845f5467f88de11b422c93468cf718dc4da433d867a0d7208bc0a1022d0b8e3e9850705c519c6091812928764d4a330c66123c2174c8e046618baa1784983464fa3024644327846f22cd193e21a864f086e4152328c0e325a6051a327c64f021e4602327d18f0c9e42dc029808b085245acab390172245193e8c88477230119362f6949e8c9301142ea808b0d7918be023948e8573175401b80612d3e401c41584b10571183e0318db12bc901f674a8e59093e1e9403e460988d64cda303c5f90ce117ee13f80071c1e01bc03984f08b6b249406483cb157d12160d3892911da013c0fb81a110f90b0635c89ea854309dc071417f82fe0e0a13cc277045f5314a7b422583ee1e1a10ecbe1132a2ac20d3c60f034e380c13b822511da0872112c60f034e380c13b809f044a2d4a10ec21d090a1e8c2d04225843a12143d181f70b41069e135860f004e121406380ad0c0e001c13f87ab0f6a08bc3d1821d0f62013c0d382a7044a1b1c4c286370b42047c20c81f705820392112c5b5090a1e8c10e8224834f16d424287a3043a069c112cc6b0b41069e24287a3043a1684303860f0c120a8413580c7015a07dc0d381f70b6a09ac24280c70c1e02b430387ab044a2d4c13c82f50f523cdc2fd857a8c1309ac063860f015a181c1ae45b58a26121624281f70c0e1e8c2da44858c0e121430786091ee2031c0568f2d203e1e8c3d587830c5e1924088876d2031192606d86488c5f581478290190eda18ba324cf710f461eac3c183ef11823fca242c7a30c0e1eac3c186090c9219341bd848501b615a4408464d8c121e8c30387ab0f0615742ab8f808c932b642ae81108c6309dca7b462f800e0fbc17f83ad1921183e30783530c4b10d4003827f1319183e21b800704fe10d415546098f6a1e8ca86460786b20d5c4cc80068bd352aca7e94b48b9b57a416645c78baa022c7468dba89ab4c4498f84df22c90dfe01882ac827304e436d84d506fe0e8a2dec5dd0dbd16660508996820b04140184567846e08ec59f447188e21dfa2a8c76d068514c606382fc8a530d941ae82fd026a5a1a292c6eb08af115c33f41a58dd61f3c40d41a1813e06940d0891689db139c29444c3820e0b3c246805b127d12fe0ee832e8957177c139c03704e5125e72183dd1cae57942558fb8885b022c087893e882f49fc261919f09da49f42ea808b082e49a493a8e8d1b8d105e20b849724ea043c216906e882f105c9334497897e125c93344bf897e10dc83744bf8986467c276927d0116559c25f44ed887241bc27684c3233e022c2f0842f24ea49a40878c3e8a3f175448d42078baa) (ReplayFast.packedGroup 6 0x135405384df26363eac7d381dd006a049c13083fb00c6183c3f487e10fca215c44a88031e0e3cc472b8153261218840b883af0912063c7d240a7814e02a427492fe815702640ee812709ce22e204cc6ab006a049c88990f109ce07fc45c840f0086076c444876929961b1201dc00100621db41aa93c7139604a402c8353013202ac0ee82f100760d0c2358865261e21ec92684e925f902ae3b686ab008643ba04cc00100621db41aa93c7139604a4355800300b20264055804321961cb41d68647001a1b1c47e91db0d1a1932055c76d006a049c0ee82f11caa00ec1a1886509ca492492580ab08d64912055c6ab04c214ac0448551015613bc45484cb004a170422a40ab8bee0fec30795e5014a22542c78454811313e40444099800200c43b6812900b202640ee82f10d8e0eac0558277286502ae9e38099000200c43b6812900b2077443280ab051e1032055d3c706aa272c00080310eda026417880590252077436383ab10ca3954175812900621aac02c8003006a049c130835304ee0ea41d3832f058e07b416282010c82167c052851727d20ff435284f925f10266000803106aa4f1c4e581290d560164001826106a60e3404c84e509ce10ac87684e921ce0ff432280ab11d623fc04586b2815717e414790c481331db43558035024e09840e386090dbe19940f18189121e244470f8e1b024223fc7838f3107620f3c04c90eb09d2439c1fe864523b6209c345866b0bea17e41ba409991661aac13083ff0426577c28c8e7321ce19148ed88270d1619ac2fc825e80bb228ca19403186aa00c49e3853c80630d5402e936300624d3c9e38459263d00c61aa805d26c640bc000812905360d1c05d82cb24b20eb4055937108da4c7c21a80310d0e0262055c35500ba00040948347059649641d680bb0a5e0f0414e809986aa01749b18003021e40bc34e809906fa2baa02ec29d278e01740458355015603ec34782770d3a2b2a055c35500060174055821501ea0df207dd31d08de4d8207ac00705d640a470a8f0e81574f1c1aa853c80bb000c1aa810f0212442c0018355278e041c028810f2616118c99d80bb054100061aa800125d20174961846f25bd01761aa800125d210a402e85cf086a4b9a02ec35500024b3400183550002016401a843525ce16dc96f400180060164000805d015610d497240ab806a174421492dd0b6e4b2a02ec0011ef23df409486ab00b2000c01a8127258217741fc84e7053a4b94332892d0a021b8c5e887bb1112063c0c481211e6215a41e34001853a4f1c2eb80590002139c95f8059000600d495c805d015500062eb81290006016400092bf01ea4ae402ec059000600d419140018002017207ac5d7006a000402e80ab257d01762eb86ab006a05dc2768bd10ece1d8c444805d111502ae95a85b72571000e094829b00b20d5400190ab20fa02ac83083ad1e62215c44784ed278e4222055c29b000641f402c834706aa0d4c05593c708cd02ae0eb81dd03ce410a001d3c706aa0a6c001907f0bae04a43558dd100b20d1c1a9838d20ee07ec3aa84ed0dc6010c4448891111a222c11b87670242201c4838f0701ea18549da400382520a6c02c800301561aac2eb876d00860cc49e3903d03ba0bc401d834309ca417c84384e901f50cc602c80ab02521aac3b6804305360cc40eb93c706e5010e02184e702ed0dce0f3905f0ab2129c2089080866302ac3b681290536016428093c7042a417c2ac830b875a1b1a055c29b06aa4f1c05541e780a20bccacd40aba11611bc84f400385360d1c1aa835303ce0dcc18590a30006411423e93c72115000e14d83551bf637fc02c8129024e0e341dc833110b222ecaef839b024e0cc4429884310ae201416f864700060c440ab8159024a02ac11b83b2877304a414d8355075a0e6e10a906286170d4c1aa829b06e604a402c85d70eda00ec1854373a78e3222185c76d0bae0d5414d834703ce04a402c85fd0dbe245444784ed06164f1c81e430b853608549e3905e842b0d542cb403b807607740e34129853a04a20cec0630bfe3c0a094c3470252067410a93c724c211cc92f421588f211bc937419da4e649e49e3846d24c904a6094834706aa105c14d8059278e498c368843a82530d1c1aa841700b2139c247804308120a6c21d84ed1112224444688b3100e241c094819d09f20224147821524f641b428d91fc842b105c273840908d208542379068842b1024237851b07a1067693b846f24d904a60948c3304264f3c9e040899152009404440f589ce1aac2de87632b9e1eec0908f070dee1b8c0b68501046e3cc40dc839b07f2017483d80f5033a0ee440486c10ed5017628086e3046e048479881b91e0e1aac093826109ce010c1fc80f50772191c413805d0d7a17cc1b9405d80ba02ac3ee40f58dee0fac0b6812704c2010c1fc886d10de21ac42e891d042a23cc763959301ea17cc3448643061619e21e3c1b90eee532c52e8931078e017410a43238d1a043c191896524051b462e8925f20ce4dfc01a810f064625948fd46c790e63cc2362c1211e610e6e273839a8d8317ccae5416582ca456235ec7071246564a2eec5d70bba4b022a8d2f324861544872464da1d2077495c439b8bba049c3558e1283f741fc83b850120c905de0fd817685ab531416a41ff8ba207fa02cc3530536)) (q (ReplayFast.packedGroup 6 0x26ca03cd4c513be06cc15b8ca7013e2d5464a8cab072a01e4a628ca913be4ac40508255011a09a404a8200856f028404f8b55192a32aca628ca9095a47cc46f891d056e041436483f7073a321215bd4c513be01e40c54201820a4e8421d81750002261203cc0a10c2a3254a628ca90f96027c5aa8241060608041c6800107520e740828cab190a1b242f1834b0e46248c44283f513be2ea417e8bbb191a034c06c83d91f021b9ca1e88250442088c0e680788403028404f94c519520adc653826919460aeca5b84a30402022c4ef827705fa036468293a11045080604f8b55192a0c0c10042bb856e329c64a809f16aa32b415d94c5195202841348ca30cde185464a87cb13da2ea45dd84a30cbe243471a42b7a98a325415b8cad058258445dd8ba913bd0b0664a809f16aa0aee1ca863f19550ade04f8b55192a0c0c15b8201872a0e3c6558c850c5618d43828200856f53144ef8615298a32a404f8b55091609dc17e84ad01b2341436486eb0a7e32aa11dc69f28c508e6197823b04722b0215ad5d3006e1f5a150c2a712ca0ab2003c00705c50a2e00382c08273001c09c4261800e0dfa0d0c0070341097e003844284bb001c1b8409d800e0272128c00704a1037e00380de8183001c0604233800e0e22118c0070d3508be0038904845b001c278421f800e1b8210ac0071149084e00383128403001c32d41ff800e0e5a0fdc007089d07b6003864a83c7001c2c241e1800e16020edc0070b15071e0038482836f001c23f41b1800e11ea0d3c00708e9068e00381a2831f001c1d14171800e0db20acc00704b9055e003823282ab001c118413b800e04ea0a9c007043d019e00380668253001c0aa40f3800e03ca067c007019d004600381ef02ce07cc0084125845a0492093c2410f2d0496197878b0f41045e734861a8217001c22d40fb8502534207ac2372bc5032e81683f706521b2402c40b38dce1bbc20c40af8c7e0ab2056c69d028d02a6164933908c24d6a02cc05906c5029e0539155015e10d48a640a7a2ae454c0538477215d029e8a980ad0166455c06591512096446401b80af229a02a402980bb01c60b3c73780a6819711748ab40ad815e453405691530c2a1a748ab868f011602a4059904b021e09dc56540b3815e10dc8a6400991ea21049cf8008815302a48a680af8ce2455a054c0a9015b10d48aa40a9a2ae02a4857847722a502a6b0b80a1000e18549e3837e814f10a48a740a5819626a4197409983b2182c17e40899076277a040c27704c60144049815f10950166000835e807700ec2aa8b5d07222daa01dc935170d00c6108931a800f00c4312800680634f1c003c031018e069c00380ae80630fbc0188f29064a0baa018c00700620bdc08b94f6800f000400380a10c6200c601886152c55001e0188615000e09fc155403180620bac1f7803b125e0c9201dc031018e069c13b80ae806301647ba803b018e069c05680af1e2a000411780311e7101661f78059018e069caf580ad015e022c000822f01023bcc0188ef48103001c1f7865905fe21a4788405985d6268c01dc117090d00c64f4808b000e0fc41b482db184d003e3bd877d0361000e080849880030a7409480310d56000402c8003006a00ec04085d70eda4f1c05280890086003c04c81c70dbe075c48781e7024222cc9258f31079e1a3c0db8641274e4fcc05d8dc30a320a2c924400f8eda175c35582df075a191c798800d10a623f448788430cce1b641888617001e101a04cc277278e016401881290d560004040876d008602640eb82eb00760d541be80e48133026402c8031278e000c09486ab000202043b68043006a0294053924b015202ae13b832e815309dc04c93c700b200c426f81290d560004040876d00864924175803b00a20d54054822906fa037a054c03b03ea07c49e38059006204a4355800101021db402182eb09e2068c09d84fd099a15b41d48516814f1db416f830a8133085401d408981320222052c76d0bae13940f081c68133000401880810eda04a4355804300b102269e380010062020401d812900b20224798885311fe21d4421876d0bae022c36381d703ce0f7c92686470cce0c5c15b4089a78e00ec0008129075a08549264081a78e00c40948059010202247988857111e13b2044c12900621aac000805900860f4c280408186aa272c01d812900621aac130805906a64c6c0538f3110ae215404082e909aa026405280bb0112370c97986410bee0fec2d640a580b2000c01a8129024e098497f83fd0fd20184147921681330d4c1aa84d5006201641748129014e3cc442b88930006003c04c92f30bee395c2038641088a366c97f409981124bfc05980988103016401881290076029c7988121121e214c4268857100a4c6c1aa89cb00a21aac0008003006a049c04081590dbe02940eb83d901c2041c45a8326814f000409483ad0133085492740819f563e9c3558035024e1ffc487815902ae04946fa86df2b9e075c0ed81891e621d943b483db0e2a079c429924f10860ad415d8675060100ee0948031000201640018355278e272c01d80990156029c02c800103ba000c01a8129024e056440087f1051e4c2490b810b00c20202053c03b00b204a4001800100624f1c1aa89cb01560d4c17484d5014e4bcc0448fec814f272c04c80ab05d2) (q (ReplayFast.packedGroup 6 0x141c286834905ea019c0d882390f4a0f0c0d68f2902be181408081471662152c4e241b180ce036c13c81f303de009c06a81f7026e0b7c0a9889d080217a420287db036108e601385c301aa004428241a393d2068a0f4c9e9063d02a633f80a8835708640f440818b5e06aa01fc75b007d00860408278803f007c010422783da1062003c511000d08360eb85b48027004c2114201951e0eea0fcc5e304bd07a6114825c836f022cb1c41ab8b76107a0d0c2290515060e02781a0819b0ccc1c140c981922b340668ab882bb156c4dc820d0b2902fe25e80be825302842a94117a422019497640558bf2045a00ac055002a013c17e40498e0a18d40944019811619ca00ac1b7035607a41c6808b003200540098145073a059c1d4832f0092185431e88b10346060c0c29011276603d2024c05500920a9c13f94c5036e0ea41ce81e91162060c0458019002a004c0a2815d02ce068c11c869683d306dc02481cb86ae04120dbc04900aa0ab431e94f70092013c08d403f857e0f0201ec03f008a00f4874403f807e47020d6cd67115619a20d3c7050a89060e04581831579068e04590351695065604589a6830b1f1c3e18c528307309c1908c3082fb17dc45641418a86126435c86bb02e504e61008baa8257011409540c981920cba081c103170a0c5c5b5410380f2111a06fc87d29ed03060d78b0e816b5024127820b281607e2056d56f1841020e02082ef010501f600e84370235007621b801d086a4f1c156401d803a014c9d08104803b4f1c029807d01c6007421a80c10cfa18a428b407d81720bd421a824a803b10d4060807d016e02d40d1801d0306063c12b80d50495007600e843502060a9a03ec053086a01f406093a1085240dc28685af0b6216cc1ce80df0d3a038c07082a7132602b409c828d003e06b426884d7138904e607081cb296a0b7c4a1805881bf0a9c01393f308a6037c034819481bf0a247118535056d01f6060802700a610d421493c7206e4f0c15385af0b6217ec09c80df01c2038c017817d00ce07d40f882f50ae606dc264807d051a050444e40df854e17ec0ec80df03060a3209cc139004a02dc05d80b528761ac411681a3030904e615385fb01c224a40fa83a5051a226c28b40c1804e014c21a93c7054e04e481b93c30b3e17ec28385130b5e030419f81f703e2069c017828d06ee16220d3c18f030b060c0c24139a78e0cfc289802700a64e8421a8429049e141c2d09037278e1e6c2d885b3054e04e40f7943f26f6359c9f984d9036e08a40c181a682732a6c0f4822702720162100c2010ead0b6e21490f485a30b6c168433f80a61942198c6b529f619ea016c02d16fe129455443258a06042a191c00105f9045e2ea8116863f022c2904313a166457423e917e8617450c189913f086a0c4c185913e862711bc8a443118a1e0c7a185c30b086e4122185c08b228e450c34a84292282147c9e391168607022ca628217049a0efcb0182d285d705342ad82ea8603317c5a0839518910b6e5ad839512810b465768cf485531dec3be80f282ff0a240bf425384a65222130c1050545090e05d889d2c1d08c623c846f23bd087e05482d080e7153c0db406f80de01ca109c99514010506012833f0599044e1bc83810545023e27f821e811331443888c5480cf023ca87808900ce53da07ec6e705b5023e05880678916019c03582772025019e00082f501fa023c3bd877d0a820e3424586c9011252dc033811300d21a840798ad916ae1bcc3928cb71242238c2c9947b095d044e109841a80cf076401382fd01ba023c0f881f50916044c1538067005e0bd42dc83110599044e04782fd03ea07c407e877b0efa122c044800f0bf60a5404e823100d1023e24595070d4254441c680fd0d92022401394b700021bac1a582fd03b20374047838b0c022b645ab86f7074e25ac3e2824506d601ec4bf408f800203f41a5957306ae07a417a848b2a0e1a8404494b7011e1bac0008f2912ca2b645ab836b073a127c3008147028103f607e8113137e01aa09ec66d106d044e13080890226000417e94f68227098409e8787022601641d383a9011252dc2bd851709022a7c15494f6827b044c02c83a700020ea40448027296e090c245878701ba035417a84810af6145c09e85c312d602f411642618fa2009c25485330f01090e04494f68227089471380fd8112121c04484a929ed0226a6380d701124e84044830b022640dc9e385e504c10226185811301fa088c06b8303004e024c1808fff048618dc377826101020222180c0d108a215bc29c813703bd090e06d830b0626044c07e802701a23ffc121816703be02c4a5b809f0efa1dec07986550a8e254c28b4243861603f401380d102ce022618980db0616044c08294b7298a0dec4f482430116544c111830306021d142a089df011220f41f989c10b290c4e18580d701b6009c04995eb06230ce4ab9430b849a54ea181c24d10310c061268819296e531c06d898a85e353141bd42eb8f9258044dc42e9a20e1a3c8844181826e013c04f8c19004e07bc0f987af0126060406742e398d6027c49442df809e04dca6881ad01c50b6e37784bc85970fcc1f142c98d1e1922060c4cb287615b46db407380e60a2406042c7a0ea41cc23b90388583018c21642bb84224d7a15bc02f099219a2100cbab07aa) (ReplayFast.packedGroup 6 0x2edc16b803b286a249c3e4814d05a206e4465405f8be2032c40e928d25324a94a05852b0bb2018c75a843f18160d648d240498e062b0c03f8395103a022c351812d0689005e04f94c5087210bc21a8735053a0a5c1ab94c7073218e4045836f18c60d2c01380490e060d1400b848d05ea12840a1889d0a2e1a0c264814d0aea0e82024c027069610bc14b84390732318c39a836f011618e4a638357053a0e34316809f298a10d42f186c90c2a03d42e080690092150409e86f100be019c226877d15fa15d407986f309f6073c246837b0112037c44340498732318c063808b013e53140ef821f0d460bd41bd81a30092278417589ec81eb10649fe80b30d721adc72e821e819741cc83a82c708de585c83840c188de41ca047c08b0d260132043c6a302d901e6060807901162ea46344079824a01e468c809f170a0e540d98d6c80f334644ef809f170a021c6ae8bf3046e028416780f50a2235b40658d6f0fa6188c0da8d6500f20f2c67d875312f205fc07981710c06023c0678e2680f314446b686f50f8e027c5c2816f014201e41fa8309110210cc30a8d43048e007477840cb813e2e1437a87c702de08dc08385691c6a0f6440a8881284a0c246f881450296231442e891d0c2a1b2406587592b7e091c66a851f278e33c48c940f5810e027c28b81a50dd9021e5f9809f170a041c01385071ad2157c286888728f635b41ea80f511be389c406885d123a034c06c80870d7e33520bfd60303a207341998027073a05fc28e835b002a163207dc18301f505ee20e80ce82db051c10f416b85ee53da0b4c0112a99058e19a814282af087410988c682a7049c10841499cbe08042b9413d8e6a145a09cc01129a1001e2f18947089a001a093c68f024b022c026411d8e16049206fcbd502722c7406f823a81ef0d1407b84a0816b09dc46e94010abe0c5c5a885310d5d021e1ca816d010e0fdc093959913e22952026c16318d2012463a80b5073a314c08e8c7b004e2d2c1ca8149065e25c40a68c7d06160a044558015183204f401786bf0de604cc0268c6e8293047463d80b518a60e54120806718fa1b4c0a496b31886055c3a485630505052608e8c7b00ce31f436980b5073a314c1ca824101621e943a0879b0ac60a0c0ab9535040631bc2b88c72816b02d41d4804918ea0524a5b832f18a61f4c05a8c3118f61f1c0a98753074e2d2c634966d1659054e0248c75029252dc62982d302a5058e04f94f682a702d461883a9074e00042d18c7a8293314c05a81491696090463e87c102a631a41c68c3101620ea40008c7b0dee213c3699693045605144c1891902ae01ec42d9599205a09fc19482a700b24e141174153816a05245a58c7d065e314c1d48c7b157631a205ac0b516960526024851318e902d60248c7518a630c41c78187016a0cbc634814d0616005460c816902661444283897118de184c63e804d8e02013481340b5809231d46298c310a26093c5a5838f29ee028440c811b023e18e412893c7004202d440e411d8092408207ac3f302a501260b1851518a6054c1f98c690aae058c07a80b1004e2d2c1c78c3128f61c145cd88df11b623744628849119a5004a7b804918fa052436786d702d6310c909832f023a0cd43d794c6823b1c145cd8387045205ec3d7811c82d7307c38283ab07d254d4199816b18de0e1413f8199033613d43ca86fb035631cc3ae86912d660abc197830d041e0c3a0d5c5270a46083c0f2830c833712dc25c880f18e506663c8874709ea31cc25b880e8293009c058816318a6054c1c78c31009231f4634855729ee51ec46f88bf07e63b4c0cc87410e9212dc62184eb2d660b52024c1490c5601220ccd47b11ba244c76987bd0e9231cc6218333101d03d61c680f518a5058e63d8c5302a653dc1ca89e882a703d40a9855f065d054e033855d18f903d6013947b110e237c0ab880d123a058c07a8c312a6a0ccc637817f29ee27a418189c3028a0d6c13d858d2c06094c1df40f5910e51ec46f880d123a058c0ab83ab10ba23141248153169627a456583150a2a31ec1fb86c9033231bc07a8c69283a393463e4199aab21884097862682a7221ca3d88df101a24740b1885d02ae02c4013812702a601ec63d8325055609fcad74163874e0e74a7b8b4b1862049c03d81050d920fdc79d415785a6310c03383cd18f9054ea3d88df123a217440687cd02da564c49983b52b320fdc0cc8035021e1d6207ac5910fb631ec2878b4b28f6221c46f8067101a217448e832f164e54d461880f5028a032a08ac92b0e360b0c96b4101ac2a04b416a40df8aae1594a62854112ee2042067c01d087501ce013807280b7172c739401183ee058c067801129e2145c39e869c802304540b180df03e6057c08a8279004e07bc0b3815303c20044af882a68023040406781630a2e07dc0f985a1009e0d2401381ef02ce016c0af815300221ee41ab811504f252dc0a2838d0d9a10ec30a8b5710262b5c1b582430336275c804823f180d045601380d1022a072a080c0270e72040406881150209040606787390a220e340b18225028a2b5c56c811106d627142ab8b96819f009c0fb81ef019e06ac068815702cd033e283850d019e0e34045806702c60514210816b0ee207a40db81990385033e06d827903e607bc01385c3019e00740fb8163009e)))) (q (q (ReplayFast.packedGroup 6 0x76406682ad054a09bc023806d1d9620a419a83670d7e048492f835d06b6179ca8b9302819b030c8e088b5260e03d4066915d008225943039210819b030c00c81d905fa033409c40f5a5da00640458277238203d421c80fa81eb4c1c33080f50afd03ee061930925da420c031808b2382176c07d8109127d03ee87493092382176c0459083006e09c441688ff10524e7c21d863d25da018c066801925720bd40ec80fb251a0a5c0019211022e4c2c2ff828506ce1db408082cd02220ea41d38979097504062ed808b0c82199c18c810c81f7176c045803704e220bc43b88310fee4bb4066800326161db416581d709a653448ae40f590561f8c45a83dc819b030c8e081070142420c07a80cd055903d6050908301864704083808b020a000c983956705424bb2075c61102e9033607580cc81e718e412840eb8bb64c22066cc0700c603ca061c277003303ac045863d009a4c2432f80c300ce0062061c0cd05320a5c946863d29ee27a404f94c716a6030a079c42f25d90336075863d019a53dc077c0a100060982075c0f32611033614e80eb019a4c22075d28d2422022c92382ff1bd24ae2066c0f301d60a7c149829d0c7a02e416280ef251a02c404594f7013e0e64066810b092503ce983869d024d03ae2e48fec81bb531400c40b581161e32006c2d90019020e2588a4c80ff41e482784bf2081012619f82fc802f07dc1ad4013856201fa003c17310fd000e2178027000e000c00b8083002615f42ba877b0efa14ac26381550165004e217801700261cd42f180670de21be44b680488113137484b4083885e005c0018007004e1cd42f181490a86126435c822300ce1ac200bc003000e1cd42f180170292019c0038013002e02240a38003086a3fb407d8baf08721cbc041881d032603942f1873502921dec3be815503da01a41b58277027e03cc47883108107001c00980170112051c21a8fed01f62ebc07282cf08721cbc217838d00020a5c2328b6710ce020c0c48157035e26e456c40898006001c2f1873507ce052202fc0670ae9005e00986a3002e019c02f812d01c9017e001801700ce1a8c01382f900be02c40fc405f8006004c17c877d0c7a150400387350d9218540ff86f3032a08ec4584017800e18f439a85e30de21f6c0f640038006005c2f187352c12001c01384350c5a017c10f80a90a6e07040dd92fa80bf005c2f180130e6a582402d8049825a121a001c013000e178c39a80172c1218f421a8287090e009c21780dd0092000c02d812c8007000c0a0825902b6145a024c147043e02ec2bb8490802f009c00b85330fa9005e0038013085e10d439a8017043e27bc0a34017886a0a1c3168027085e1cd42f18017009210649f986b92756088c45b4049886a0a1c0098487091602ec07080510ca60bd200bc013090e122c21a82870d46004c05d80e100a20bd42434007885e10d439a85e3000e0a1c00b804900be582437887ed0d6e4fcc29d82170446470c2d0405f800e18b401385e30fa6117a024d40b27fa0c143f640178026121c096863d0026001c21784d90e6a10d410f89910a0e263c37a8513005a10e439782870d9218541799009021e0cec3908921119256fc0318866800f18b431e85070026009c21784350e6a178c2ce800706960004024801705ea22744f7839d03c6089a024cfed05fa17240b540078c5a004c21a85e3090e001c7f682f928821aec44e403b932200b425184b1072a2bba003c013090e1674316802708721cd40348171045e001ca5b877b04ee04fc07d88f101e5005e07280b100ce08ba009c0130e6a005c01d89770fa61dec0aa802700d20e74373800680771cd400985e3002e0d2c12a94c5087210d4b0480270de21fb414e83570d6e531c1cc863904d20234119814307864ff42ce87af02020e8200bc013298a10e421784350e6a178c00b8fd30be220742ce803b0c461bc413481ec80770c6ca0540178026095404f84390e6a18e404580170f1e094200bc5e30e6a004c21c8399298e141c21a861500760a4c12a811f01d601a43a182690c720e6404f94c5020e1b241e287ed12ee019c3e986230ef6580c2a080f32816005c37983810e5e0fcc1ad814500be012403c8d3716e2348ca2e96b080bf2f646758d0d1a162da46848d1303721d2c25c81d2809319bc251846511a6219c3e1872100c6229a01dc909069e0e0a00bc115281611c2009c439023610bc39a836f002e18b404f94c5020e10e421784350e6a178c30a804900be00ec009813d01124ff40a4806704ce009c4e786b9083102262a0809f298a1b242e287ed089a06d4033877d15fa03cc379870f176e0b5c4d5892723ce1c4413b8825016a2dca009c5e30e6a10d421784390c5a005ca62809f0092041c02f803b043e1a8c46c93fd281617140448013260a040c04f85650aae1fb40338b32802710e4065801322f6037e23c917e81974e3c84e4013886a087c05d809f020e10e404287ef0ff21fc49cf88911056032c2ec8ec904620a4c028851700260ada065c42f26564d6c92a84e310be478c149819d244900ee01d821f11b24ff4a0585c501121fac06184790d864272061d08303264572044c09f0a2e013c0c081ac8077027c01d872f0292064c0338baf0aea009c455804f18d6067a01dc0c7013e531435193fd2816030c33187ed0ade) (q (ReplayFast.packedGroup 6 0xd486a83930326410414890c7086243d40c8858709ba13bc881911b0a2e5824296852b1759019601c800b006a442c273806521aa05840c9829f2081019601a829b053a0a3c82091070a36431a02ac42f21e900e601c910b001b442486e876d006a102401e90bf04ea118c87b85e1105e241c4d0910310520bf4143883f21a200342e490cc8073000c07d400b8072002c001806506aa0152032c00b0006441c01c803521aa046414890c70bf250bc47a939f086243d40328369069e434208cc08b001600e485f80350006441c2e98409007a09c441587e32bc20112005c039087200e4005829b00ab00d4204803d217e441c14a8b59218e0ba402a400ba20e00d4885803921aa046485f8291218e152400588f921a2223c276834d2165046601a8edf008b10c487a4039a082011401c90d5032642cc1568003221642fc255882f120e437485f803522122d643b6812b0b4a118c88184e121ee125429591048073011401a9041007203ec001910b025e442485f834921ba2d64868876d023104be02280fb0006442c85f80350d4e42ca07dc0fb220d03b608d863d0c61011608d8278806f0d348684035806a000c8838037026642fa01bd3c721d100d68748035278e42fa01ad0e9086a441c01a90e9008a04f201ad10b0272440c35483ff0bbe09ac87490d1025e00d485980c321ba2d6421b8429221209bc18e904121ea20a438c803700c63b1415a851f0fbe1cdc356826d047e1a24af281bf076203b42a64139a216177c13590e9096e04e4883842916b210dc87a910904de41042fb8829106220ac01b8ec5027a1f7c3fb87e3092e13cc868413da20e09ac01a90b306922d640b0861e827310d48744035a1d200d4472882b0fc6175430a813921ea0ba41ee4139885243a2099c61504d603ee07d9108808b17dc16d4035806a10dc82040418bee17e4906402b805610eca6280a129ed00ae13b8515298a022c00c8713005604cc022932b26be01048f1404588760284045847902721a3c2c1807911f620cc70b846514ce08c433b82f5008a13a44a84139a3c24d6415d85091b4a19dc02282f509ba13a445e41338876531401580a101160064389804d1f3e385c41587e3026611f409381530c5e441a099d32b2bc24d7a022d17d223a45a4020c04502f900ae21d85150142144400c871329ee0ea40158041013711bc65f846d089647b4104912080831454288843b014253dc38980190a1a0ea40158f9f00f2051427184dd08de32fc09991ed23d21b949df402b88760244050808b08de385c22c846d10561f8c015850926da4d2c33b813e80571a542c140198a2a5314288843b014222d403d850d048a0dac56c8ad702de00aca5c8019032d00ae1b58079101a237c01584570221006600c827f071a0a94a6288b502710066389843b008204f4a62843b0522022c05080270122026c2888145003222d42f7804d0c6604fc0a08146827f009c713809706b60bd40a3833912d904f600c82a5242a1a540bc8139811609dc0264041852a0a6c90a9195241a022c2fb8041115904de0b280a6826b0bb43b683b68267448427391f4821f03bc153410d80060ab2042c0a1010a043413b9058821b0434a63808501a60364167810f02664e840364133810a0284086826b065a032c27482f4821f028484f801d00da032c83582e3209d04360508085298e0b3c84b810d021e048600e806c821f427c26d8da4821b02840429097298e0214050801d000601b443084dd0266413a042c085021e000c13b94c7021a01f4036803901a6036c06c809f0242478c8f2865f04620b8c59d88d10e3e05da090c07d2822028408781050e8601b4a638107059e369461f84c3026e10bc99284db26590216050810f020a09dc03e806d020e0b3c0909411085e045c0428193223a30fc8b44085820e021478487f9223a479444884ec8243000c087c27700fa028408782ac821b01f408694c70266000c06c809f01b6306431f80a10242034ca6282cf027e09dc4cd8bb7051219b41ae41338316048605081ca821b01f4086810f8142041421d8277054104360868003031504360d9810d04ee26ba086c10f00fa5044a6380a1022e034c06c94c504ee04345ba411780da041c94c883b2359043e03e941100da00e4a6380d301b2028404f94c5020e02145ce87f30ff221344488327081e20ec13b8b43021b04fc1b082890226126a085c65f01b904160018104821309dc04f81050a51040e1558001054d04063748359139503d6a62818b009903363e5818518a9015e03680c31b82033402b956b12b1015e080878700ae040c084802526ea03d2084c06712e503d6254835301ea013409a8133287a057c197820d05d1040e05081048203000400e82fc819b370406692dd25b61a7413b8126819b370496d92dd086e41e48da80370b9e022c38b8273019a0eda061c06d293601b4a51806d0202040c3b6843526c210a49968437018617b48f282ed0cbe147a081c101085210dc21a907925b64b1c2e783fb0bee526c96f94a30bda46d400e825b006e574c8618b5910521b2c20a851e820310a421b909d086a4f1c00e89d50212442207dc69d05fa049a07ac2cf233205a45ac40cd9056169c398400d8c8e0032061d09d0f6e41e2036c0f5085e006698380f5004e006404593090b9e030c8e082f505fa) (ReplayFast.packedGroup 6 0x3dfc00b82d300d5005e00994c7003e014401781e700aa039c96987a71efe02ec0108017095a2c74035c01d0229007e0358055003e0dba035c0a11359015600980211316005a017c24d0026008400b94c5011620641cf401f814218fc15680a1003e0934a63863f019e14340178751023d00be05080130c7e4f1c28694c7003e034406b80cf0042005c04f94c5022a2074033802f15860d14381947f07ae03b41c781a7095a3392017c63f004e015200fc63f298e009c0098021002e53146209583003e014401780bb278e045407b805593a6102a00fc0a1015d004e050811b00aa007c3518013003a207200fc013003e531c06d8021002e531400e85f10af23a9403b40558142046c00e8021003e004c02a806a80ef230440f406b8afa17c202ac0a101b612d2009c1b3031602841cc80210c6e1d0c0098017013e01ac256805505ad01ae01086370026027ca628bb700ab413421780be803f01542928021002606d4205801f01fe009c040818b1c4e09dc0968637091a194ca2080b30679015604f806b059e028402a8109000603d202ac1b500aa1bbc03b8277103a17c401382f50ca607e4958407781420b9a02ac09f00d601dc9e3805480ef027c0358fd301b209dc68240218142046c03e808901420084149843b00ee09a407540218112014403e851104c6095400b80a1013e53142cc843b0006141c08f82690116024c0108059060e133c04684930cba2792046c2770113028415684350112028412a808b01e61444046408984aa028407982ad00060224089835c8113095405080f3298e2bcc132809501a61302042c67711d90196001805880c3018483b907908de41f2030d07d20f200740304063818a2272030c4772075015e2ea85cf2375015632b836480a7023c94a4013802e027ca6280130e0500d627f89c6802f00d400b8065014204147cf8001002d00d602985db006a09ac00b8065010a0284a62810700aa1a140938965180e018c99440558142043a029c03526be1754050826b020e275402a8965002d00d600b80a10209005e050811b00a65a9431f808b01420e6401a8085002d014e050811b00c2015c029803500ca021405083990206022c21d8ecb0112064c9dd8017069a0caa030c035010a028408d8399011618fc00b4057810a27a2029c43500a600d4032808501421a149dd819313d1014e20480850186014c02b80dc80a70d644ac40358142046c01a92a50bae173c9538003254500d602980a120e6019401a92b10042000c2178435022d00d60638053014241cc0328085298a041c05692a30526047c900824d04aa018419789e906f60bac75a8034815b019430a92b080a7469402985d50bc200d49514053814241cc8d28107011624fc0319299085e4ac40324017a98a0134063809f0926005c05680b5016e02e405d80d1031e0cbc11a82550fea12b42af82b300a64cd446e80b1062e0514a0092d3068207aca16811c816b028431c809f0926005c3fd94c5009a02840ed80f100a6128c256830104d21fd2029c0a113d21fac044801d0326037c0364017813e1fec0298017016a07dc11681f101ae03fc049940b0a56058a05ac09f00a6005c21e8541015a53140268dc91882560c197808d0a3a159c3fa82b3095a236c450950506020284156842f06dd014e2a0809f015a0fb43fd94c5009a033405080b7017203440c7832f046a09543fa82b3095a236c45080b113d20c5c9698c490112252407c818d08264ebc06781b9066230da00bc017009e04c200bc09f209a1fec029824d045a07c406b825301261304af583350e1a09f400b40538a82027c056904d0ff6531402680a11882560c19780e70a3a159c029808d055a03bc1bd80b1062e19ec13f82b3095a102c624857d0e9e166a046c09f016a1fec0508255298a0134a63839904d202340c7904d0602128c036808913d2064c078917f175e11e406587ea81e3059c5a940cb84aa0284134811f0c72027ca6285c91132502c2d886230ada14ac4ef86f116a6047409b40b581420954a62804d298e17c440e811f04d2226405a940b2562277c2e084a30c4614ac4a38900811302840448065086a1a12044c08901420194042809f011603c483980cb092503c60508065020a1a12065c63f0d090226050808920b2021413d80cb00ce1cbca3a93ec81970194042810b21390226036808b073a09ac6d2806d010a027c39780cb27da3f041ad904f107e0222076d4c507ae0f2407684c51a0d03b604f94c507ae0b92032d4c5010a049202ac10702a100ce019801d217500ce2148435086e415c02291b1006646ea022c045086e0192022d2e520f603b48dc85db00aa4b6c160804481db4f1c032d2e500ab4b6c23792be808b10a4964403983ae22e201bc9bd09b6139c8bc4035886a01b2006c275026a20bc2d583e08017002c88580370019002e884800b0872441c0228035006e0b2485f400b8116000c8839041006e42fc00584f721ea00dc21780fa806f00dc34e8277006e441c0939108806f000401b8003221500de01b8439208100de01a90d5006e42cc4d28054806f435401a8e2f08724104001910b085e43d414990c701e200da005c0390002019401c800b01da0d640b040ed80720a7c0764065a166019401a8409050d019601c806506aa01940019107007217ac0058713030e))) (q (ReplayFast.packedGroup 6 0x81200cc0d1087209dc1524013886e0024068827701aa024410f80130142016c17a4013886e00240688277043e10e421880a3012203ac023809f03fa093c17a802b00b621c47394009808e10c421c80a30122002410d8013016a02fc24c849d004a01ac3d6879f0f4e07d410a80e501da145a009c00901a209dc12780928013034404880a3002610c421c807b0042002400c8511005e02fc01680c3072a00ec05684a5003d00be13b802500d6037c1ad8335010602e200cc013087201ec010800901a202440518431086e02d405f806b016a00644f780c50cc6013a010c0d104ee02440098047086210dc21c809303b2004400c82f5013e07f401080b513de006e297801a804310dc21c8431052a082c7398031013601042e34013886e10e4048801304ee10c40108431025215dc13b804705ea018c00d402188b211bc9a59323013617dc2e3401388b211bc2188021012a035c05f80a9016a036c2b68507018245d426684dd268100360068003003a0244330806d23c6026c01782310252025c009911d0246186401c402f881200ca006c02f08723e7c0064033813602bc118402f824200bc11891e2805f06a4042400d824244748f284ed11161f8c21c91e10ba2478c006876d008616a430e400d801a00bc06682cf20d646d2006c64f22fe10240178baf062611e47a0911d22f6029c09a800d0c82366c01b402f881200cc5d7802f062500ce204807909ce14f49b1827701ae0152017c27701ad009e9f584e72775004e05d8d9b0ca604b4077400f8872004a003c0070ef61df40e38427085201c403a8fed045a0222005c733016e0f42003c77d00ce1dec37786e7000e008405d800b02aa5104017400b8efa017c033800702520224b0b877b0876071c06e80b30552112401a40078dce1bbc3be805f00ce14ac046877b004e003c9e3834f001602d407084490552034c059860d0876012c003400b801600cc4dd80aa80674f1c01e400f8dd61df43bd808d00be14ac03386ef0dce009c17e85c92172013419780cf00a226ec00580a50192038c02e80610166003c01e832f0016029437580c9000601343e185410d921024aee86d500fe07740a6872b0066011402b81bc80c31f0c3be85410d9207fc379871108fa1b5403681dd029a577401992c7056a018202ec429007b11f4036402786a20d640ea802705f61a8c4b681c72881009e1ac949b00ba42e4067800b00da00f4001810108fa009a02fc05f011b0344073856b0119039e2b58e73296e008405d802e807f531401f40dda98a03a201dd4c5007501e6a628078810f531404340cda98a0492026d4c5009900b6a62802c8197531406e40c5a98a0332061d4c501950306a6280c4816b531405a40b9a98a2eda047d4c5011d0206a62808080fb531403e4077a98a01da058d4c50fb502b6a628d10803f531400f408d9ce60be2017c02f05f1022ea6280c280ab118c99d4053a98a0232009c01304ee02c2009c013002b531417e80ac802710d400186cd085e004c05c801101b6005402d80e705450056804821f0152022c23980c08027005421a801301b6087c05d82f500a9004e06d843500061b34217805300260304078846d214903c6160846d265d030684482c125e5004e21a814500264722029c43500a610d400186cd08de10bc21a84730117421c16092f080a711bc23991c4809f071407540118022013c06c80f0801303e40608009103a4a4c0369295234611dc869868f011617c4057830b040e10c4944400981f2030494a805324620a4414f91ff252617e4004405380da3f4c17994c500a5002600482dc81f310dc060c0c120e2007416340c1818241d207bc6810ca9033ea6280ce80934f1c02440f584320682079c23d02b90346a6280ac80a308f4178402f805e014417a40b78e6611bc22e920e813723842324017802e1bac04c83a70a2d026600094b70126008404487d300060e7409681d9054e173419b87530139024e04c8020802f019c0008021002e0bd201fc17b0169009e939935523c6495474c92dc802f008400b80890002000c05c8c1d007e0aa43878026807f585c285834b06ae227428783a101ba02040a6808c802f585c1a586e70dde000c285943d0ea616fc0ea83c1007e08840688e73016602dc4b28093084a18ec1548016804f02640ec82f50b9a0a9a003c027000d004e009809a810b004c042404980260122078c0130ca1020e00980828077004c01d40ef80263da2043c013010d02ce01380b280e7004c03940c980260322076c02713a503ae013895681cf004c16f40e5804e0ada071c0131289038601380fc805b004c016409980260262052c0130149037e013816681bb004c0ab40db8026121206cc01304f1035e009862e81a7009c0fc40d1804e273a067c0130e3902f600980bc819b004c25940cb80262642062c01311ad030e0098110817f009c34c40b7804e254a05ac013028d02c60098486815f004c10440ad802653da050c0270ac1025e0138096813f009c2a7409580261e62049c0271fdd023e0098600811b004c4e240898026383a040c01306d501f60098ad880ef004c5ab406b802636da02ac01301c500be00980e08043004c072401f80262be200bc16d0027028400980010236041415080ce8027004ca6294c7003e014402a802f03ce039c05d92d30f4e) (q (ReplayFast.packedGroup 4 0x1a404e401391ce003c00a826b0012004c0868360802b003c0098065003e0074135843500120a9c82380d08027004c00e826b0029004e00d83a9073a0e9c194801f0c2a014c0408077011e00a440b807d0f76004a00fc00904d60a8421d40118006004200dc00904d60ab4001826b00210066040808f00ee032c0458b4500a5004e002808a80230d94007c0d100220364004800f0559004606c801105f9003600482ac80170b8421d400780120aaa002c0d1296e001c00580490009002e3e987810e9e0c1473983e4800b1f4c0038781000a52dc7f6806b04ee002c2898084801701641b2839d28f9001e00283050dce1bbc02f800b1fda02640018fed0ef61f4c004843b0a0e071c0038851029e03da005d4b70091001618287d30b42086c06887870f0a544437780030f7e002400281fb00164f1c81b82fc801702a4167843b043e100c018898104ee238415c800a8013002471380d0801310c421b8439008e002403680d1059e09dc374800d00260a540498da51c2e024400882f510561f8c00c802b00da27bc10f82bb175e07d46ef861d09ba009c10280f500e5006679482bd1139004e06882770126004c0fa80db087210dc218800901a209dc006806d059e369404880eb008e027c06a801905ea00ac00d806d13de2ebc05e84dd0276) (ReplayFast.packedGroup 3 0x688277000200440078001025a18dc316829d000610d41ce8059108e004c0294001801e09dc0028007025a00040ec835b0c52110404882bd066a1732002c3a9000300041c6800480030004002c2770019000600780010cfa002c096839d00120a9c0028323073a005c04080770116014c047802300f90016002873b0fda00640e4824f02b1002e33e800100b20bf400e801b00120a9c0ec812d003e019c058801503ea002c043401f8002016433e82fd003a006c28b8009007e031c040805300fa03cc065401b8a0e014c2678012802b0e7403785cd077a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37762 : (runProg 6 (evenMask 217) (s37762,get4 s37762 0) p37762).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H4_R1_H1_R1_H3_R1_H1_R1_H4_R1.H2 := by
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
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
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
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
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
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
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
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
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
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
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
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
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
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
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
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
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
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
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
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
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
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
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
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
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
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
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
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
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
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
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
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
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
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
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2979 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2982 := (m.upC 57 0 [61, 49, 41] (by decide))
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
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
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
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3084 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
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
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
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
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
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
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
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
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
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
  have Z3930 := (m.poolC true [31] [16, 32] 0 1 (by decide))
  have Z3946 := (m.poolC true [41] [16, 32] 0 1 (by decide))
  have Z3959 := (m.poolC true [47] [16, 32] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4269 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4271 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4297 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4299 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4301 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4303 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4621 := (m.poolC true [38, 41] [16] 0 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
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
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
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
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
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
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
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
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [30, 46] 1 0 (by decide))
  have Z5886 := (m.poolC false [17] [30, 46] 0 1 (by decide))
  have Z5887 := (m.poolC false [17] [30, 46] 1 0 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5891 := (m.poolC false [18] [30, 46] 1 0 (by decide))
  have Z5895 := (m.poolC false [20] [30, 46] 1 0 (by decide))
  have Z5903 := (m.poolC false [24] [30, 46] 1 0 (by decide))
  have Z5911 := (m.poolC false [29] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5923 := (m.poolC false [36] [30, 46] 1 0 (by decide))
  have Z5931 := (m.poolC false [40] [30, 46] 1 0 (by decide))
  have Z5939 := (m.poolC false [45] [30, 46] 1 0 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5947 := (m.poolC false [53] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5987 := (m.poolC false [3, 29] [46] 0 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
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
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6025 := (m.poolC false [3, 57] [30] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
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
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6061 := (m.poolC false [5, 33] [30] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6073 := (m.poolC false [5, 39] [30] 0 0 (by decide))
  have Z6074 := (m.poolC false [5, 39] [30] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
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
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [18, 34] [30] 1 0 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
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
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6443 := (m.poolC false [24, 53] [46] 0 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6506 := (m.poolC false [29, 39] [30] 1 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6523 := (m.poolC false [29, 51] [46] 0 0 (by decide))
  have Z6525 := (m.poolC false [29, 53] [30] 0 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6561 := (m.poolC false [33, 53] [30] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 39] [30] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6606 := (m.poolC false [36, 40] [30] 1 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [39, 40] [30] 1 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [39, 45] [30] 1 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6646 := (m.poolC false [39, 53] [30] 1 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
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
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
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
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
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
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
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
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [18, 34, 45] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [20, 39, 40] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [24, 36, 39] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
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
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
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
  have Z7773 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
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
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h24 h38 h84 h87 h88 h90 h94 h96 h100 h102 h104 h106 h108 h118
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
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
  have u20 := (R u84 Z970 84)
  have u26 := (R u90 Z1288 90)
  have u36 := (R u100 Z1818 100)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s37762 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3413,Z6660,(R u1 Z3 1)⟩,⟨(R Z722 u94 94),(R Z4362 u87 87),(R Z7336 u104 104),(R Z722 u94 94)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5183,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2621 113),Z6028,(R u113 Z2621 113),(R u113 Z2621 113)⟩⟩,⟨⟨(R (R Z164 u20 20) u36 36),Z3616,Z6840,(R (R Z164 u20 20) u36 36)⟩,⟨Z934,Z4692,(R Z7633 u94 94),Z934⟩,⟨(R u38 Z1946 38),(R Z5431 u87 87),(R u38 Z1946 38),(R u38 Z1946 38)⟩,⟨(R u127 Z2846 127),(R Z6164 u118 118),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u79 Z341 79),Z3814,Z7015,(R u79 Z341 79)⟩,⟨(R u24 Z1132 24),Z4877,Z7747,(R u24 Z1132 24)⟩,⟨(R u108 Z2224 108),Z5694,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R u127 Z3049 127),(R Z6322 u104 104),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u79 Z556 79),Z4100,(R Z7157 u104 104),(R u79 Z556 79)⟩,⟨Z1382,(R Z5036 u106 106),Z1382,Z1382⟩,⟨(R u63 (R u15 Z2411 15) 63),Z5861,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R (R Z3225 u94 94) u118 118),(R Z6530 u94 94),(R (R Z3225 u94 94) u118 118),(R (R Z3225 u94 94) u118 118)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3462,Z6700,(R u65 Z26 65)⟩,⟨(R u79 Z747 79),Z4482,(R Z7375 u118 118),(R u79 Z747 79)⟩,⟨(R u100 Z1798 100),(R Z5325 u87 87),(R u100 Z1798 100),(R u100 Z1798 100)⟩,⟨(R (R Z2672 u20 20) u36 36),Z6064,(R (R Z2672 u20 20) u36 36),(R (R Z2672 u20 20) u36 36)⟩⟩,⟨⟨(R u100 (R u84 Z186 84) 100),Z3680,Z6870,(R u100 (R u84 Z186 84) 100)⟩,⟨(R u84 Z1016 84),(R Z4740 u96 96),(R Z7669 u104 104),(R u84 Z1016 84)⟩,⟨(R u38 Z2032 38),(R (R Z5463 u87 87) u96 96),(R u38 Z2032 38),(R u38 Z2032 38)⟩,⟨(R (R Z2910 u88 88) u104 104),Z6199,(R (R Z2910 u88 88) u104 104),(R (R Z2910 u88 88) u104 104)⟩⟩,⟨⟨(R (R Z405 u88 88) u104 104),Z3863,(R Z7051 u118 118),(R (R Z405 u88 88) u104 104)⟩,⟨(R u24 Z1202 24),Z4900,Z7773,(R u24 Z1202 24)⟩,⟨Z2315,(R Z5739 u96 96),Z2315,Z2315⟩,⟨(R Z3092 u44 44),Z6418,(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨(R u108 Z595 108),Z4168,(R Z7227 u94 94),(R u108 Z595 108)⟩,⟨(R u90 Z1424 90),(R Z5073 u87 87),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R Z2504 u104 104),(R Z5911 u94 94),(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨(R u127 Z3251 127),Z6558,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3517,(R Z6724 u104 104),(R u1 Z43 1)⟩,⟨(R u15 Z764 15),(R Z4534 u96 96),(R Z7443 u94 94),(R u15 Z764 15)⟩,⟨(R u38 Z1874 38),Z5359,(R u38 Z1874 38),(R u38 Z1874 38)⟩,⟨Z2700,Z6092,Z2700,Z2700⟩⟩,⟨⟨(R u65 Z237 65),Z3716,(R Z6915 u118 118),(R u65 Z237 65)⟩,⟨Z1059,(R Z4788 u96 96),(R (R Z7695 u94 94) u118 118),Z1059⟩,⟨Z2107,(R Z5587 u96 96),Z2107,Z2107⟩,⟨(R u113 Z2955 113),Z6231,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u65 Z452 65),Z3886,Z7109,(R u65 Z452 65)⟩,⟨Z1274,Z4944,(R Z7806 u118 118),Z1274⟩,⟨Z2348,(R Z5819 u106 106),Z2348,Z2348⟩,⟨Z3124,Z6458,Z3124,Z3124⟩⟩,⟨⟨(R u15 Z634 15),Z4282,(R Z7250 u104 104),(R u15 Z634 15)⟩,⟨(R Z1495 u94 94),(R Z5100 u87 87),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u113 Z2534 113),Z5966,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u63 Z3268 63),Z6586,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3579,(R Z6791 u118 118),(R u1 Z91 1)⟩,⟨(R u49 (R u1 Z831 1) 49),Z4640,Z7593,(R u49 (R u1 Z831 1) 49)⟩,⟨(R u38 Z1929 38),Z5396,(R u38 Z1929 38),(R u38 Z1929 38)⟩,⟨Z2768,Z6131,Z2768,Z2768⟩⟩,⟨⟨(R Z295 u102 102),Z3761,(R Z6989 u94 94),(R Z295 u102 102)⟩,⟨(R u24 Z1087 24),(R Z4827 u96 96),(R Z7722 u94 94),(R u24 Z1087 24)⟩,⟨Z2153,Z5647,Z2153,Z2153⟩,⟨(R Z2991 u26 26),Z6270,(R Z2991 u26 26),(R Z2991 u26 26)⟩⟩,⟨⟨Z496,Z4032,Z7133,Z496⟩,⟨(R u90 Z1338 90),Z4988,(R Z7831 u104 104),(R u90 Z1338 90)⟩,⟨Z2364,(R Z5842 u106 106),Z2364,Z2364⟩,⟨Z3177,(R Z6496 u94 94),Z3177,Z3177⟩⟩,⟨⟨Z690,Z4308,(R Z7275 u104 104),Z690⟩,⟨(R Z1525 u26 26),(R Z5145 u96 96),(R Z1525 u26 26),(R Z1525 u26 26)⟩,⟨(R u49 Z2551 49),Z5998,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3319,Z6618,Z3319,Z3319⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3432,(R Z6666 u118 118),(R u1 Z8 1)⟩,⟨(R u15 Z728 15),(R Z4428 u96 96),(R (R Z7351 u94 94) u118 118),(R u15 Z728 15)⟩,⟨Z1712,Z5189,Z1712,Z1712⟩,⟨(R u113 Z2632 113),Z6034,(R u113 Z2632 113),(R u113 Z2632 113)⟩⟩,⟨⟨Z172,Z3632,(R Z6846 u118 118),Z172⟩,⟨(R u84 Z951 84),Z4708,Z7643,(R u84 Z951 84)⟩,⟨Z1984,(R Z5441 u87 87),Z1984,Z1984⟩,⟨Z2860,Z6172,Z2860,Z2860⟩⟩,⟨⟨(R u24 Z365 24),Z3829,(R (R Z7020 u104 104) u118 118),(R u24 Z365 24)⟩,⟨Z1142,Z4881,(R (R Z7752 u104 104) u118 118),Z1142⟩,⟨(R u108 Z2274 108),(R (R Z5725 u96 96) u106 106),(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨(R u127 Z3057 127),Z6338,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z567,Z4116,(R Z7168 u118 118),Z567⟩,⟨Z1392,(R Z5041 u106 106),Z1392,Z1392⟩,⟨(R u127 (R u79 Z2437 79) 127),Z5865,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R (R Z3229 u94 94) u118 118),Z6536,(R (R Z3229 u94 94) u118 118),(R (R Z3229 u94 94) u118 118)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3488,Z6706,(R u65 Z30 65)⟩,⟨(R u79 Z751 79),Z4492,(R Z7393 u118 118),(R u79 Z751 79)⟩,⟨(R u108 (R u100 Z1846 100) 108),Z5344,(R u108 (R u100 Z1846 100) 108),(R u108 (R u100 Z1846 100) 108)⟩,⟨(R u100 Z2681 100),Z6070,(R u100 Z2681 100),(R u100 Z2681 100)⟩⟩,⟨⟨(R u1 Z201 1),Z3688,(R Z6881 u118 118),(R u1 Z201 1)⟩,⟨(R u84 Z1020 84),Z4748,Z7675,(R u84 Z1020 84)⟩,⟨Z2039,(R (R Z5491 u87 87) u106 106),Z2039,Z2039⟩,⟨(R u49 Z2920 49),(R Z6206 u104 104),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u1 Z415 1),Z3873,Z7062,(R u1 Z415 1)⟩,⟨Z1235,Z4905,(R Z7779 u104 104),Z1235⟩,⟨Z2319,(R Z5743 u96 96),Z2319,Z2319⟩,⟨(R Z3096 u44 44),Z6426,(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨(R u108 Z606 108),Z4184,Z7235,(R u108 Z606 108)⟩,⟨(R u90 (R u84 Z1435 84) 90),Z5080,(R u90 (R u84 Z1435 84) 90),(R u90 (R u84 Z1435 84) 90)⟩,⟨(R u49 Z2515 49),Z5931,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u127 Z3255 127),(R Z6562 u118 118),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3536,Z6736,(R u65 Z63 65)⟩,⟨(R u15 Z768 15),(R Z4542 u96 96),Z7447,(R u15 Z768 15)⟩,⟨Z1911,(R Z5365 u96 96),Z1911,Z1911⟩,⟨(R u49 Z2719 49),Z6098,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u38 Z262 38),Z3722,(R Z6935 u94 94),(R u38 Z262 38)⟩,⟨(R Z1072 u87 87),Z4795,(R Z7702 u94 94),(R Z1072 u87 87)⟩,⟨Z2122,(R Z5604 u96 96),Z2122,Z2122⟩,⟨Z2965,Z6244,Z2965,Z2965⟩⟩,⟨⟨Z463,Z3978,(R Z7116 u118 118),Z463⟩,⟨(R u90 Z1317 90),Z4948,Z7814,(R u90 Z1317 90)⟩,⟨Z2352,Z5825,Z2352,Z2352⟩,⟨(R u63 Z3128 63),(R Z6468 u104 104),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u79 Z647 79),Z4292,(R Z7255 u118 118),(R u79 Z647 79)⟩,⟨Z1502,Z5125,Z1502,Z1502⟩,⟨(R u113 Z2538 113),Z5980,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨(R u63 Z3272 63),(R Z6595 u118 118),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3589,(R Z6811 u104 104),(R u65 Z116 65)⟩,⟨(R u113 (R u65 Z857 65) 113),(R Z4652 u106 106),Z7604,(R u113 (R u65 Z857 65) 113)⟩,⟨(R u38 Z1933 38),(R Z5400 u106 106),(R u38 Z1933 38),(R u38 Z1933 38)⟩,⟨Z2806,Z6138,Z2806,Z2806⟩⟩,⟨⟨(R Z299 u102 102),Z3765,(R Z6994 u104 104),(R Z299 u102 102)⟩,⟨(R u24 Z1091 24),(R Z4838 u96 96),(R (R Z7732 u94 94) u118 118),(R u24 Z1091 24)⟩,⟨(R Z2158 u44 44),Z5651,(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨Z3002,Z6282,Z3002,Z3002⟩⟩,⟨⟨(R Z507 u106 106),Z4040,(R Z7138 u104 104),(R Z507 u106 106)⟩,⟨Z1343,(R Z5004 u96 96),(R Z7840 u118 118),Z1343⟩,⟨(R u38 Z2368 38),(R Z5847 u106 106),(R u38 Z2368 38),(R u38 Z2368 38)⟩,⟨Z3190,(R (R Z6506 u94 94) u104 104),Z3190,Z3190⟩⟩,⟨⟨Z695,(R Z4322 u87 87),(R Z7281 u118 118),Z695⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5168,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2575 113),Z6006,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3325,(R Z6623 u118 118),Z3325,Z3325⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3443,Z6672,(R u1 Z18 1)⟩,⟨(R u15 Z734 15),Z4452,(R Z7355 u104 104),(R u15 Z734 15)⟩,⟨(R (R Z1763 u102 102) u106 106),(R Z5315 u87 87),(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,⟨(R u113 Z2636 113),Z6040,(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨(R u100 (R u84 Z177 84) 100),Z3641,(R Z6856 u104 104),(R u100 (R u84 Z177 84) 100)⟩,⟨(R u84 Z999 84),Z4716,Z7648,(R u84 Z999 84)⟩,⟨Z2016,(R Z5453 u87 87),Z2016,Z2016⟩,⟨(R u24 Z2874 24),Z6186,(R u24 Z2874 24),(R u24 Z2874 24)⟩⟩,⟨⟨Z375,Z3845,(R Z7032 u118 118),Z375⟩,⟨(R u24 Z1185 24),Z4889,(R Z7757 u118 118),(R u24 Z1185 24)⟩,⟨(R u108 (R u100 Z2285 100) 108),(R Z5729 u96 96),(R u108 (R u100 Z2285 100) 108),(R u108 (R u100 Z2285 100) 108)⟩,⟨Z3068,Z6402,Z3068,Z3068⟩⟩,⟨⟨Z577,(R Z4132 u87 87),(R Z7172 u118 118),Z577⟩,⟨Z1401,Z5045,Z1401,Z1401⟩,⟨Z2454,Z5872,Z2454,Z2454⟩,⟨(R u63 Z3237 63),(R Z6542 u104 104),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩⟩,⟨⟨⟨Z35,Z3495,(R Z6711 u118 118),Z35⟩,⟨(R u79 Z755 79),Z4502,Z7424,(R u79 Z755 79)⟩,⟨(R u108 (R u100 Z1853 100) 108),Z5349,(R u108 (R u100 Z1853 100) 108),(R u108 (R u100 Z1853 100) 108)⟩,⟨(R u84 Z2686 84),(R Z6074 u104 104),(R u84 Z2686 84),(R u84 Z2686 84)⟩⟩,⟨⟨(R u1 Z212 1),Z3696,Z6891,(R u1 Z212 1)⟩,⟨Z1025,(R Z4757 u96 96),(R Z7685 u118 118),Z1025⟩,⟨(R u38 Z2046 38),(R Z5499 u87 87),(R u38 Z2046 38),(R u38 Z2046 38)⟩,⟨(R u49 Z2930 49),Z6218,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u65 Z434 65),Z3878,Z7072,(R u65 Z434 65)⟩,⟨(R Z1260 u26 26),Z4915,Z7793,(R Z1260 u26 26)⟩,⟨Z2330,(R Z5747 u96 96),Z2330,Z2330⟩,⟨(R u108 Z3109 108),(R Z6442 u118 118),(R u108 Z3109 108),(R u108 Z3109 108)⟩⟩,⟨⟨Z612,Z4262,(R Z7239 u94 94),Z612⟩,⟨Z1454,Z5084,Z1454,Z1454⟩,⟨(R u113 Z2526 113),Z5954,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u127 Z3259 127),Z6567,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3555,Z6742,(R u65 Z67 65)⟩,⟨(R u79 Z789 79),(R Z4550 u96 96),(R Z7468 u104 104),(R u79 Z789 79)⟩,⟨(R Z1919 u102 102),(R Z5369 u96 96),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u113 Z2744 113),Z6106,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨Z275,Z3737,(R Z6964 u104 104),Z275⟩,⟨(R u24 Z1077 24),(R Z4800 u87 87),(R Z7706 u94 94),(R u24 Z1077 24)⟩,⟨(R Z2134 u106 106),Z5628,(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨Z2976,Z6254,Z2976,Z2976⟩⟩,⟨⟨Z477,(R Z3992 u87 87),(R Z7120 u94 94),Z477⟩,⟨(R u90 Z1324 90),(R Z4954 u87 87),(R Z7819 u104 104),(R u90 Z1324 90)⟩,⟨(R u38 Z2356 38),Z5832,(R u38 Z2356 38),(R u38 Z2356 38)⟩,⟨(R u127 Z3153 127),Z6482,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u79 Z658 79),Z4298,(R Z7263 u118 118),(R u79 Z658 79)⟩,⟨Z1509,Z5134,Z1509,Z1509⟩,⟨(R u49 Z2543 49),(R Z5987 u94 94),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R u127 Z3292 127),Z6600,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3596,Z6819,(R u65 Z127 65)⟩,⟨(R Z887 u20 20),(R Z4664 u106 106),(R Z7615 u104 104),(R Z887 u20 20)⟩,⟨(R u38 Z1937 38),Z5408,(R u38 Z1937 38),(R u38 Z1937 38)⟩,⟨(R u63 Z2815 63),(R Z6144 u104 104),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u15 Z309 15),Z3773,(R Z6999 u118 118),(R u15 Z309 15)⟩,⟨Z1096,(R (R Z4852 u96 96) u106 106),Z7737,Z1096⟩,⟨Z2203,(R Z5659 u96 96),Z2203,Z2203⟩,⟨(R Z3012 u106 106),Z6292,(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨(R u15 Z531 15),Z4060,Z7148,(R u15 Z531 15)⟩,⟨Z1362,(R Z5009 u96 96),(R Z7851 u118 118),Z1362⟩,⟨Z2390,Z5853,Z2390,Z2390⟩,⟨Z3197,(R Z6518 u94 94),Z3197,Z3197⟩⟩,⟨⟨Z706,(R Z4340 u87 87),(R Z7290 u118 118),Z706⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5174 u106 106),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2594,Z6018,Z2594,Z2594⟩,⟨Z3352,(R Z6632 u104 104),Z3352,Z3352⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3455,(R Z6694 u118 118),(R u65 Z22 65)⟩,⟨(R u79 Z743 79),Z4464,Z7361,(R u79 Z743 79)⟩,⟨(R Z1788 u36 36),(R Z5321 u87 87),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R Z2668 u36 36),Z6056,(R Z2668 u36 36),(R Z2668 u36 36)⟩⟩,⟨⟨(R u84 Z181 84),Z3647,(R Z6865 u104 104),(R u84 Z181 84)⟩,⟨(R u84 Z1006 84),Z4732,(R Z7653 u104 104),(R u84 Z1006 84)⟩,⟨(R Z2025 u104 104),(R (R Z5459 u87 87) u96 96),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R (R Z2906 u104 104) u118 118),Z6194,(R (R Z2906 u104 104) u118 118),(R (R Z2906 u104 104) u118 118)⟩⟩,⟨⟨(R Z401 u104 104),Z3858,(R Z7042 u94 94),(R Z401 u104 104)⟩,⟨(R u24 Z1192 24),Z4895,Z7765,(R u24 Z1192 24)⟩,⟨Z2295,(R (R Z5735 u96 96) u106 106),Z2295,Z2295⟩,⟨Z3082,Z6411,Z3082,Z3082⟩⟩,⟨⟨(R Z588 u44 44),(R Z4146 u96 96),(R Z7195 u104 104),(R Z588 u44 44)⟩,⟨(R (R Z1416 u20 20) u26 26),Z5051,(R (R Z1416 u20 20) u26 26),(R (R Z1416 u20 20) u26 26)⟩,⟨Z2478,Z5890,Z2478,Z2478⟩,⟨(R u63 Z3247 63),Z6548,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3501,Z6719,(R u1 Z39 1)⟩,⟨(R u15 Z760 15),(R Z4522 u96 96),(R Z7436 u94 94),(R u15 Z760 15)⟩,⟨(R u108 (R u100 Z1864 100) 108),Z5355,(R u108 (R u100 Z1864 100) 108),(R u108 (R u100 Z1864 100) 108)⟩,⟨(R u100 Z2690 100),Z6087,(R u100 Z2690 100),(R u100 Z2690 100)⟩⟩,⟨⟨(R u65 Z226 65),Z3704,Z6902,(R u65 Z226 65)⟩,⟨Z1046,Z4766,(R (R Z7690 u94 94) u104 104),Z1046⟩,⟨Z2084,(R Z5505 u87 87),Z2084,Z2084⟩,⟨(R u113 Z2946 113),(R Z6226 u118 118),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u65 Z446 65),Z3882,Z7099,(R u65 Z446 65)⟩,⟨(R u90 Z1267 90),(R Z4937 u87 87),(R (R Z7801 u104 104) u118 118),(R u90 Z1267 90)⟩,⟨Z2343,(R Z5751 u96 96),Z2343,Z2343⟩,⟨(R u108 Z3113 108),(R Z6450 u94 94),(R u108 Z3113 108),(R u108 Z3113 108)⟩⟩,⟨⟨(R u15 Z621 15),(R Z4269 u96 96),(R Z7245 u94 94),(R u15 Z621 15)⟩,⟨Z1471,(R (R Z5091 u87 87) u96 96),Z1471,Z1471⟩,⟨(R u113 Z2530 113),Z5960,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3264,(R Z6574 u104 104),Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3561,(R Z6757 u104 104),(R u65 Z71 65)⟩,⟨Z811,Z4628,(R Z7488 u118 118),Z811⟩,⟨(R u38 Z1925 38),(R Z5390 u106 106),(R u38 Z1925 38),(R u38 Z1925 38)⟩,⟨(R u38 Z2756 38),Z6122,(R u38 Z2756 38),(R u38 Z2756 38)⟩⟩,⟨⟨Z285,Z3756,(R Z6982 u94 94),Z285⟩,⟨Z1081,(R Z4809 u87 87),(R Z7711 u94 94),Z1081⟩,⟨Z2143,Z5638,Z2143,Z2143⟩,⟨(R Z2987 u26 26),Z6262,(R Z2987 u26 26),(R Z2987 u26 26)⟩⟩,⟨⟨(R Z484 u26 26),(R Z4008 u96 96),(R Z7127 u94 94),(R Z484 u26 26)⟩,⟨(R u90 Z1334 90),(R Z4964 u87 87),(R Z7827 u104 104),(R u90 Z1334 90)⟩,⟨Z2360,(R Z5838 u106 106),Z2360,Z2360⟩,⟨(R u127 Z3164 127),Z6490,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z677,Z4302,(R Z7270 u118 118),Z677⟩,⟨Z1516,(R Z5140 u96 96),Z1516,Z1516⟩,⟨(R u49 Z2547 49),Z5992,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨(R u127 Z3298 127),Z6607,(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩⟩,⟨⟨⟨Z139,Z3604,(R (R Z6832 u94 94) u104 104),Z139⟩,⟨(R u84 Z903 84),Z4678,(R Z7628 u118 118),(R u84 Z903 84)⟩,⟨(R u38 Z1941 38),Z5414,(R u38 Z1941 38),(R u38 Z1941 38)⟩,⟨Z2829,Z6158,Z2829,Z2829⟩⟩,⟨⟨(R u15 Z320 15),Z3799,Z7010,(R u15 Z320 15)⟩,⟨(R (R (R Z1126 u88 88) u94 94) u118 118),(R Z4856 u96 96),Z7742,(R (R (R Z1126 u88 88) u94 94) u118 118)⟩,⟨(R u108 Z2217 108),(R Z5689 u106 106),(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R u63 Z3030 63),Z6310,(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩,⟨⟨(R u79 Z545 79),(R Z4080 u96 96),(R Z7152 u104 104),(R u79 Z545 79)⟩,⟨Z1371,Z5030,Z1371,Z1371⟩,⟨(R Z2398 u102 102),Z5857,(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨Z3203,(R (R Z6525 u94 94) u118 118),Z3203,Z3203⟩⟩,⟨⟨(R Z718 u94 94),(R Z4354 u87 87),(R Z7305 u118 118),(R Z718 u94 94)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5179,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2598 49),(R Z6024 u118 118),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3359,(R (R Z6646 u104 104) u118 118),Z3359,Z3359⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3417,Z6662,(R u1 Z4 1)⟩,⟨(R Z723 u94 94),(R Z4364 u87 87),(R Z7343 u94 94),(R Z723 u94 94)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5186,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2622 113),Z6030,(R u113 Z2622 113),(R u113 Z2622 113)⟩⟩,⟨⟨(R (R Z165 u20 20) u36 36),Z3618,(R Z6841 u104 104),(R (R Z165 u20 20) u36 36)⟩,⟨Z935,Z4696,(R Z7635 u94 94),Z935⟩,⟨(R u38 Z1950 38),(R (R Z5432 u87 87) u96 96),(R u38 Z1950 38),(R u38 Z1950 38)⟩,⟨(R u127 Z2849 127),Z6166,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u79 Z344 79),Z3817,(R Z7016 u104 104),(R u79 Z344 79)⟩,⟨(R u24 Z1133 24),Z4878,(R Z7748 u104 104),(R u24 Z1133 24)⟩,⟨Z2229,Z5703,Z2229,Z2229⟩,⟨(R u127 Z3050 127),Z6326,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u79 Z557 79),Z4104,Z7159,(R u79 Z557 79)⟩,⟨Z1388,(R Z5038 u106 106),Z1388,Z1388⟩,⟨(R u63 (R u15 Z2417 15) 63),Z5862,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R Z3226 u94 94),(R Z6532 u94 94),(R Z3226 u94 94),(R Z3226 u94 94)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3463,(R Z6702 u118 118),(R u65 Z27 65)⟩,⟨(R u79 Z748 79),Z4484,(R Z7380 u104 104),(R u79 Z748 79)⟩,⟨(R u100 Z1800 100),(R Z5326 u87 87),(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨(R (R Z2673 u20 20) u36 36),Z6066,(R (R Z2673 u20 20) u36 36),(R (R Z2673 u20 20) u36 36)⟩⟩,⟨⟨(R u100 (R u84 Z187 84) 100),Z3682,Z6873,(R u100 (R u84 Z187 84) 100)⟩,⟨(R (R u84 Z1017 84) u88 88),Z4743,(R Z7670 u104 104),(R (R u84 Z1017 84) u88 88)⟩,⟨(R u38 Z2033 38),(R (R Z5481 u87 87) u106 106),(R u38 Z2033 38),(R u38 Z2033 38)⟩,⟨(R (R (R Z2911 u88 88) u104 104) u118 118),Z6200,(R (R (R Z2911 u88 88) u104 104) u118 118),(R (R (R Z2911 u88 88) u104 104) u118 118)⟩⟩,⟨⟨Z406,Z3864,Z7052,Z406⟩,⟨(R u24 (R Z1205 u20 20) 24),Z4901,(R Z7774 u118 118),(R u24 (R Z1205 u20 20) 24)⟩,⟨Z2316,(R Z5740 u96 96),Z2316,Z2316⟩,⟨Z3093,Z6420,Z3093,Z3093⟩⟩,⟨⟨(R u108 Z601 108),Z4174,Z7228,(R u108 Z601 108)⟩,⟨(R u84 Z1428 84),Z5075,(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R u49 Z2509 49),Z5915,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3252 127),Z6559,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3521,(R Z6729 u118 118),(R u1 Z44 1)⟩,⟨(R u15 Z765 15),(R Z4536 u96 96),Z7444,(R u15 Z765 15)⟩,⟨(R u38 Z1875 38),Z5360,(R u38 Z1875 38),(R u38 Z1875 38)⟩,⟨(R u49 Z2701 49),(R Z6094 u118 118),(R u49 Z2701 49),(R u49 Z2701 49)⟩⟩,⟨⟨(R u65 Z238 65),Z3718,Z6916,(R u65 Z238 65)⟩,⟨Z1069,Z4791,(R Z7696 u94 94),Z1069⟩,⟨Z2108,Z5596,Z2108,Z2108⟩,⟨(R u113 Z2956 113),Z6232,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z455,(R Z3930 u96 96),(R Z7111 u104 104),Z455⟩,⟨Z1277,(R Z4945 u106 106),Z7807,Z1277⟩,⟨Z2349,(R Z5820 u106 106),Z2349,Z2349⟩,⟨(R u63 Z3125 63),Z6460,(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨Z643,Z4284,Z7251,Z643⟩,⟨(R Z1496 u94 94),(R Z5116 u96 96),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u113 Z2535 113),Z5968,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u63 Z3269 63),Z6590,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3582,Z6792,(R u1 Z92 1)⟩,⟨(R u113 (R u65 Z847 65) 113),Z4644,Z7594,(R u113 (R u65 Z847 65) 113)⟩,⟨(R u38 Z1930 38),(R Z5397 u106 106),(R u38 Z1930 38),(R u38 Z1930 38)⟩,⟨(R u38 Z2769 38),Z6132,(R u38 Z2769 38),(R u38 Z2769 38)⟩⟩,⟨⟨(R Z296 u102 102),Z3762,(R (R Z6990 u94 94) u118 118),(R Z296 u102 102)⟩,⟨(R u24 Z1088 24),Z4834,(R (R Z7728 u94 94) u118 118),(R u24 Z1088 24)⟩,⟨Z2154,Z5648,Z2154,Z2154⟩,⟨Z2992,Z6272,Z2992,Z2992⟩⟩,⟨⟨(R u90 Z497 90),Z4034,Z7134,(R u90 Z497 90)⟩,⟨(R (R u90 Z1339 90) u94 94),(R Z4991 u96 96),(R (R Z7832 u104 104) u118 118),(R (R u90 Z1339 90) u94 94)⟩,⟨(R u38 Z2365 38),(R Z5843 u106 106),(R u38 Z2365 38),(R u38 Z2365 38)⟩,⟨Z3182,(R Z6498 u94 94),Z3182,Z3182⟩⟩,⟨⟨Z691,Z4310,(R (R Z7276 u104 104) u118 118),Z691⟩,⟨(R Z1526 u26 26),(R Z5146 u96 96),(R Z1526 u26 26),(R Z1526 u26 26)⟩,⟨(R u113 Z2569 113),Z6000,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3320,Z6619,Z3320,Z3320⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3433,(R Z6667 u118 118),(R u1 Z9 1)⟩,⟨(R u15 Z730 15),Z4440,(R Z7352 u94 94),(R u15 Z730 15)⟩,⟨(R u38 Z1729 38),Z5190,(R u38 Z1729 38),(R u38 Z1729 38)⟩,⟨(R u113 Z2633 113),Z6035,(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨(R u84 Z173 84),Z3633,Z6847,(R u84 Z173 84)⟩,⟨(R u84 Z952 84),Z4710,Z7644,(R u84 Z952 84)⟩,⟨Z2001,(R (R Z5443 u87 87) u96 96),Z2001,Z2001⟩,⟨Z2870,Z6174,Z2870,Z2870⟩⟩,⟨⟨Z366,Z3830,(R Z7021 u104 104),Z366⟩,⟨Z1148,(R Z4883 u106 106),(R Z7753 u104 104),Z1148⟩,⟨(R u108 Z2275 108),(R Z5726 u96 96),(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨(R u127 Z3061 127),(R Z6342 u118 118),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z568,Z4120,Z7169,Z568⟩,⟨Z1393,Z5042,Z1393,Z1393⟩,⟨(R u127 (R u79 Z2443 79) 127),Z5867,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u63 Z3232 63),Z6538,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3489,Z6707,(R u65 Z31 65)⟩,⟨(R u79 Z752 79),Z4494,(R Z7412 u94 94),(R u79 Z752 79)⟩,⟨(R u100 Z1847 100),(R Z5345 u106 106),(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨(R u84 Z2682 84),Z6071,(R u84 Z2682 84),(R u84 Z2682 84)⟩⟩,⟨⟨(R u1 Z206 1),Z3689,(R Z6883 u118 118),(R u1 Z206 1)⟩,⟨(R (R u84 Z1021 84) u88 88),Z4749,(R Z7676 u118 118),(R (R u84 Z1021 84) u88 88)⟩,⟨Z2040,(R (R Z5492 u87 87) u106 106),Z2040,Z2040⟩,⟨(R u49 Z2921 49),(R Z6208 u104 104),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u1 Z421 1),Z3874,(R Z7066 u118 118),(R u1 Z421 1)⟩,⟨(R Z1256 u26 26),(R Z4906 u87 87),(R (R Z7780 u104 104) u118 118),(R Z1256 u26 26)⟩,⟨Z2326,(R Z5744 u96 96),Z2326,Z2326⟩,⟨(R Z3097 u44 44),Z6428,(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨(R u108 Z607 108),Z4188,(R Z7236 u118 118),(R u108 Z607 108)⟩,⟨Z1447,(R Z5081 u106 106),Z1447,Z1447⟩,⟨(R u49 Z2518 49),Z5939,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u127 Z3256 127),(R Z6563 u118 118),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3543,(R Z6737 u94 94),(R u65 Z64 65)⟩,⟨(R u79 Z785 79),(R Z4544 u96 96),Z7449,(R u79 Z785 79)⟩,⟨Z1912,(R (R Z5366 u96 96) u106 106),Z1912,Z1912⟩,⟨(R u113 Z2738 113),Z6099,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u38 Z263 38),Z3724,Z6936,(R u38 Z263 38)⟩,⟨Z1074,Z4796,(R (R Z7703 u94 94) u118 118),Z1074⟩,⟨(R Z2130 u106 106),(R Z5605 u96 96),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨Z2966,Z6246,Z2966,Z2966⟩⟩,⟨⟨Z470,Z3980,Z7117,Z470⟩,⟨(R u90 Z1318 90),Z4949,(R Z7815 u118 118),(R u90 Z1318 90)⟩,⟨(R u38 Z2353 38),Z5826,(R u38 Z2353 38),(R u38 Z2353 38)⟩,⟨(R u63 Z3140 63),Z6470,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u79 Z648 79),Z4294,Z7256,(R u79 Z648 79)⟩,⟨Z1503,(R Z5127 u96 96),Z1503,Z1503⟩,⟨(R u113 Z2540 113),Z5982,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨(R u63 Z3273 63),(R Z6596 u118 118),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3591,Z6812,(R u65 Z117 65)⟩,⟨Z864,(R Z4656 u106 106),(R Z7605 u104 104),Z864⟩,⟨(R u38 Z1934 38),(R Z5402 u106 106),(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨(R u63 Z2808 63),Z6139,(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨Z300,Z3767,Z6995,Z300⟩,⟨(R u24 Z1092 24),Z4846,Z7733,(R u24 Z1092 24)⟩,⟨(R Z2159 u44 44),(R Z5655 u96 96),(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R u90 Z3004 90),(R Z6286 u118 118),(R u90 Z3004 90),(R u90 Z3004 90)⟩⟩,⟨⟨Z512,Z4042,Z7144,Z512⟩,⟨Z1345,(R (R Z5005 u96 96) u106 106),(R Z7842 u118 118),Z1345⟩,⟨Z2377,(R Z5848 u106 106),Z2377,Z2377⟩,⟨Z3194,(R (R Z6507 u94 94) u104 104),Z3194,Z3194⟩⟩,⟨⟨Z696,(R Z4324 u87 87),Z7282,Z696⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5169,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2576 113),Z6008,(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨Z3327,(R Z6624 u118 118),Z3327,Z3327⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3451,Z6690,(R u65 Z19 65)⟩,⟨(R u15 Z737 15),Z4454,Z7356,(R u15 Z737 15)⟩,⟨Z1765,(R (R Z5316 u87 87) u96 96),Z1765,Z1765⟩,⟨Z2645,Z6042,Z2645,Z2645⟩⟩,⟨⟨Z178,Z3642,Z6860,Z178⟩,⟨(R u84 Z1000 84),Z4720,Z7649,(R u84 Z1000 84)⟩,⟨Z2019,(R (R Z5456 u87 87) u96 96),Z2019,Z2019⟩,⟨(R u24 Z2875 24),Z6188,(R u24 Z2875 24),(R u24 Z2875 24)⟩⟩,⟨⟨Z380,Z3847,(R Z7034 u118 118),Z380⟩,⟨(R u24 Z1186 24),Z4890,Z7758,(R u24 Z1186 24)⟩,⟨(R u108 (R u100 Z2286 100) 108),(R Z5730 u96 96),(R u108 (R u100 Z2286 100) 108),(R u108 (R u100 Z2286 100) 108)⟩,⟨Z3071,Z6404,Z3071,Z3071⟩⟩,⟨⟨Z579,Z4140,(R Z7177 u94 94),Z579⟩,⟨Z1404,Z5046,Z1404,Z1404⟩,⟨(R Z2475 u44 44),Z5879,(R Z2475 u44 44),(R Z2475 u44 44)⟩,⟨(R u63 Z3239 63),(R Z6544 u104 104),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3496,(R Z6712 u118 118),(R u1 Z36 1)⟩,⟨(R u79 Z757 79),Z4504,(R Z7432 u118 118),(R u79 Z757 79)⟩,⟨(R u100 Z1854 100),Z5350,(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨(R u100 Z2687 100),(R Z6076 u104 104),(R u100 Z2687 100),(R u100 Z2687 100)⟩⟩,⟨⟨(R u1 Z213 1),Z3697,(R Z6894 u104 104),(R u1 Z213 1)⟩,⟨Z1038,(R Z4761 u106 106),(R Z7687 u118 118),Z1038⟩,⟨Z2050,(R Z5502 u87 87),Z2050,Z2050⟩,⟨(R u49 Z2932 49),Z6220,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u65 Z437 65),Z3879,Z7074,(R u65 Z437 65)⟩,⟨(R u90 Z1262 90),Z4917,(R Z7797 u104 104),(R u90 Z1262 90)⟩,⟨Z2331,(R Z5748 u96 96),Z2331,Z2331⟩,⟨Z3110,(R Z6443 u118 118),Z3110,Z3110⟩⟩,⟨⟨Z618,Z4264,(R Z7240 u94 94),Z618⟩,⟨Z1455,Z5085,Z1455,Z1455⟩,⟨(R u113 Z2527 113),Z5955,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u127 Z3260 127),Z6568,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3557,(R Z6746 u118 118),(R u65 Z68 65)⟩,⟨(R u79 Z791 79),(R Z4552 u96 96),(R Z7471 u104 104),(R u79 Z791 79)⟩,⟨(R Z1920 u102 102),(R Z5370 u96 96),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u113 Z2745 113),Z6108,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨Z276,Z3738,Z6972,Z276⟩,⟨(R u24 Z1078 24),(R (R Z4802 u87 87) u96 96),(R Z7708 u94 94),(R u24 Z1078 24)⟩,⟨Z2135,(R Z5634 u106 106),Z2135,Z2135⟩,⟨Z2977,Z6256,Z2977,Z2977⟩⟩,⟨⟨(R Z480 u26 26),Z4000,(R (R Z7121 u94 94) u104 104),(R Z480 u26 26)⟩,⟨(R u90 Z1328 90),(R (R Z4955 u87 87) u96 96),(R Z7820 u104 104),(R u90 Z1328 90)⟩,⟨(R u38 Z2357 38),Z5833,(R u38 Z2357 38),(R u38 Z2357 38)⟩,⟨(R u127 Z3154 127),(R Z6486 u118 118),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u79 Z659 79),Z4299,(R Z7265 u104 104),(R u79 Z659 79)⟩,⟨Z1510,Z5135,Z1510,Z1510⟩,⟨(R u49 Z2544 49),(R Z5988 u94 94),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨(R u127 Z3293 127),(R Z6602 u104 104),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3598,(R Z6822 u104 104),(R u65 Z128 65)⟩,⟨(R (R Z888 u20 20) u26 26),(R Z4668 u106 106),(R (R Z7616 u104 104) u118 118),(R (R Z888 u20 20) u26 26)⟩,⟨(R u38 Z1938 38),Z5409,(R u38 Z1938 38),(R u38 Z1938 38)⟩,⟨(R u63 Z2820 63),Z6146,(R u63 Z2820 63),(R u63 Z2820 63)⟩⟩,⟨⟨(R u15 Z314 15),Z3774,Z7000,(R u15 Z314 15)⟩,⟨Z1108,(R Z4853 u96 96),(R Z7739 u118 118),Z1108⟩,⟨Z2204,(R Z5660 u96 96),Z2204,Z2204⟩,⟨Z3018,Z6298,Z3018,Z3018⟩⟩,⟨⟨(R u79 Z539 79),(R Z4064 u87 87),Z7149,(R u79 Z539 79)⟩,⟨Z1364,(R Z5010 u96 96),(R Z7852 u118 118),Z1364⟩,⟨(R (R Z2395 u102 102) u106 106),Z5854,(R (R Z2395 u102 102) u106 106),(R (R Z2395 u102 102) u106 106)⟩,⟨Z3198,(R Z6520 u94 94),Z3198,Z3198⟩⟩,⟨⟨Z708,(R (R Z4344 u87 87) u106 106),Z7291,Z708⟩,⟨(R u24 Z1617 24),(R Z5175 u106 106),(R u24 Z1617 24),(R u24 Z1617 24)⟩,⟨(R u49 Z2595 49),Z6019,(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3353,(R Z6638 u104 104),Z3353,Z3353⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3456,(R Z6695 u118 118),(R u65 Z23 65)⟩,⟨(R u79 Z744 79),Z4468,(R Z7363 u104 104),(R u79 Z744 79)⟩,⟨(R Z1789 u36 36),(R Z5322 u87 87),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R Z2669 u20 20),Z6061,(R Z2669 u20 20),(R Z2669 u20 20)⟩⟩,⟨⟨(R u100 (R u84 Z183 84) 100),Z3649,(R Z6866 u104 104),(R u100 (R u84 Z183 84) 100)⟩,⟨(R u84 Z1010 84),Z4735,(R Z7660 u104 104),(R u84 Z1010 84)⟩,⟨(R Z2027 u104 104),(R (R Z5460 u87 87) u96 96),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R (R Z2907 u88 88) u118 118),Z6195,(R (R Z2907 u88 88) u118 118),(R (R Z2907 u88 88) u118 118)⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),Z3859,Z7043,(R (R Z402 u88 88) u104 104)⟩,⟨(R u24 Z1196 24),Z4896,(R Z7766 u118 118),(R u24 Z1196 24)⟩,⟨Z2300,(R (R Z5736 u96 96) u106 106),Z2300,Z2300⟩,⟨Z3084,Z6412,Z3084,Z3084⟩⟩,⟨⟨(R Z589 u44 44),(R Z4148 u96 96),(R Z7200 u118 118),(R Z589 u44 44)⟩,⟨(R (R Z1420 u20 20) u26 26),Z5052,(R (R Z1420 u20 20) u26 26),(R (R Z1420 u20 20) u26 26)⟩,⟨(R Z2479 u44 44),Z5891,(R Z2479 u44 44),(R Z2479 u44 44)⟩,⟨(R u127 Z3248 127),Z6554,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3503,(R Z6720 u94 94),(R u1 Z40 1)⟩,⟨(R u15 Z761 15),(R Z4524 u96 96),(R (R Z7437 u94 94) u104 104),(R u15 Z761 15)⟩,⟨(R (R u100 Z1867 100) u104 104),(R Z5356 u106 106),(R (R u100 Z1867 100) u104 104),(R (R u100 Z1867 100) u104 104)⟩,⟨(R u84 Z2691 84),Z6088,(R u84 Z2691 84),(R u84 Z2691 84)⟩⟩,⟨⟨(R u65 Z227 65),Z3706,(R Z6906 u94 94),(R u65 Z227 65)⟩,⟨Z1048,(R Z4784 u87 87),(R Z7691 u94 94),Z1048⟩,⟨Z2086,(R Z5506 u87 87),Z2086,Z2086⟩,⟨(R u113 Z2947 113),(R Z6227 u118 118),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u65 Z447 65),Z3883,Z7106,(R u65 Z447 65)⟩,⟨(R u90 Z1268 90),Z4939,(R Z7802 u104 104),(R u90 Z1268 90)⟩,⟨Z2344,(R Z5752 u96 96),Z2344,Z2344⟩,⟨(R u108 Z3114 108),(R Z6452 u94 94),(R u108 Z3114 108),(R u108 Z3114 108)⟩⟩,⟨⟨(R u15 Z622 15),(R Z4270 u96 96),(R (R Z7246 u94 94) u118 118),(R u15 Z622 15)⟩,⟨Z1490,(R (R Z5095 u87 87) u106 106),Z1490,Z1490⟩,⟨(R u113 Z2531 113),Z5962,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u63 Z3265 63),(R Z6576 u104 104),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩,⟨⟨⟨Z88,Z3572,(R Z6762 u118 118),Z88⟩,⟨(R u49 (R u1 Z821 1) 49),Z4632,Z7577,(R u49 (R u1 Z821 1) 49)⟩,⟨(R u38 Z1926 38),Z5393,(R u38 Z1926 38),(R u38 Z1926 38)⟩,⟨(R u38 Z2761 38),Z6124,(R u38 Z2761 38),(R u38 Z2761 38)⟩⟩,⟨⟨Z287,Z3758,(R Z6984 u94 94),Z287⟩,⟨Z1082,(R Z4810 u87 87),(R (R Z7715 u94 94) u104 104),Z1082⟩,⟨Z2144,Z5639,Z2144,Z2144⟩,⟨(R Z2988 u26 26),Z6264,(R Z2988 u26 26),(R Z2988 u26 26)⟩⟩,⟨⟨Z486,Z4020,Z7129,Z486⟩,⟨(R (R u90 Z1335 90) u94 94),Z4979,(R (R Z7828 u104 104) u118 118),(R (R u90 Z1335 90) u94 94)⟩,⟨Z2361,(R Z5839 u106 106),Z2361,Z2361⟩,⟨(R u127 Z3165 127),Z6492,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z683,Z4303,Z7271,Z683⟩,⟨Z1520,(R (R Z5141 u96 96) u106 106),Z1520,Z1520⟩,⟨(R u49 Z2548 49),Z5994,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨(R Z3316 u96 96),Z6608,(R Z3316 u96 96),(R Z3316 u96 96)⟩⟩⟩,⟨⟨⟨Z141,Z3613,(R Z6836 u94 94),Z141⟩,⟨(R u90 (R u84 Z904 84) 90),Z4680,(R Z7630 u118 118),(R u90 (R u84 Z904 84) 90)⟩,⟨(R u38 Z1942 38),Z5415,(R u38 Z1942 38),(R u38 Z1942 38)⟩,⟨(R u127 Z2834 127),Z6159,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u79 Z328 79),Z3800,Z7012,(R u79 Z328 79)⟩,⟨(R (R Z1127 u94 94) u118 118),(R Z4857 u96 96),Z7744,(R (R Z1127 u94 94) u118 118)⟩,⟨(R u108 Z2218 108),(R Z5690 u106 106),(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨(R u63 Z3035 63),Z6311,(R u63 Z3035 63),(R u63 Z3035 63)⟩⟩,⟨⟨(R u79 Z550 79),Z4092,(R Z7154 u104 104),(R u79 Z550 79)⟩,⟨Z1375,Z5031,Z1375,Z1375⟩,⟨(R (R Z2399 u102 102) u106 106),Z5858,(R (R Z2399 u102 102) u106 106),(R (R Z2399 u102 102) u106 106)⟩,⟨Z3209,(R (R Z6526 u94 94) u118 118),Z3209,Z3209⟩⟩,⟨⟨Z719,(R Z4356 u87 87),Z7322,Z719⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5180,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2606 49),Z6025,(R u49 Z2606 49),(R u49 Z2606 49)⟩,⟨Z3378,(R (R Z6648 u104 104) u118 118),Z3378,Z3378⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3418,Z6663,(R u1 Z5 1)⟩,⟨(R u15 Z726 15),(R Z4366 u87 87),(R Z7344 u94 94),(R u15 Z726 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5187,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2623 113),Z6031,(R u113 Z2623 113),(R u113 Z2623 113)⟩⟩,⟨⟨(R (R Z166 u20 20) u36 36),Z3619,Z6842,(R (R Z166 u20 20) u36 36)⟩,⟨(R Z940 u20 20),Z4700,(R (R Z7636 u94 94) u104 104),(R Z940 u20 20)⟩,⟨Z1977,(R (R Z5436 u87 87) u106 106),Z1977,Z1977⟩,⟨(R Z2855 u87 87),Z6168,(R Z2855 u87 87),(R Z2855 u87 87)⟩⟩,⟨⟨(R Z349 u87 87),Z3820,(R Z7018 u104 104),(R Z349 u87 87)⟩,⟨(R u24 Z1135 24),Z4879,(R Z7750 u104 104),(R u24 Z1135 24)⟩,⟨Z2241,Z5704,Z2241,Z2241⟩,⟨(R u127 Z3051 127),Z6334,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z562,Z4106,Z7162,Z562⟩,⟨Z1389,(R Z5039 u106 106),Z1389,Z1389⟩,⟨(R u63 (R u15 Z2420 15) 63),Z5863,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R (R Z3227 u94 94) u118 118),Z6534,(R (R Z3227 u94 94) u118 118),(R (R Z3227 u94 94) u118 118)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3465,(R Z6703 u118 118),(R u65 Z28 65)⟩,⟨(R u79 Z749 79),(R Z4486 u106 106),(R (R Z7381 u104 104) u118 118),(R u79 Z749 79)⟩,⟨Z1808,Z5340,Z1808,Z1808⟩,⟨(R u100 Z2679 100),Z6067,(R u100 Z2679 100),(R u100 Z2679 100)⟩⟩,⟨⟨Z194,Z3684,(R Z6879 u118 118),Z194⟩,⟨(R (R u84 Z1018 84) u88 88),(R Z4744 u106 106),(R (R Z7671 u104 104) u118 118),(R (R u84 Z1018 84) u88 88)⟩,⟨(R u38 Z2034 38),(R Z5486 u87 87),(R u38 Z2034 38),(R u38 Z2034 38)⟩,⟨Z2912,Z6202,Z2912,Z2912⟩⟩,⟨⟨(R u1 Z411 1),Z3866,(R Z7057 u94 94),(R u1 Z411 1)⟩,⟨(R u24 (R Z1207 u20 20) 24),Z4902,(R Z7776 u104 104),(R u24 (R Z1207 u20 20) 24)⟩,⟨Z2317,(R Z5741 u96 96),Z2317,Z2317⟩,⟨(R Z3094 u44 44),(R Z6422 u104 104),(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R u108 Z604 108),Z4176,(R Z7231 u104 104),(R u108 Z604 108)⟩,⟨(R u84 Z1429 84),Z5076,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R u49 Z2511 49),Z5918,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u127 Z3253 127),Z6560,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3522,Z6730,(R u1 Z45 1)⟩,⟨(R u15 Z766 15),(R Z4538 u96 96),Z7445,(R u15 Z766 15)⟩,⟨Z1887,Z5361,Z1887,Z1887⟩,⟨(R u49 Z2706 49),(R Z6095 u118 118),(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R u65 Z239 65),Z3719,Z6922,(R u65 Z239 65)⟩,⟨(R Z1070 u87 87),(R Z4792 u106 106),(R Z7697 u94 94),(R Z1070 u87 87)⟩,⟨Z2109,(R Z5600 u96 96),Z2109,Z2109⟩,⟨(R u113 Z2958 113),Z6234,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z459,(R Z3946 u106 106),Z7112,Z459⟩,⟨Z1287,Z4946,Z7812,Z1287⟩,⟨(R u38 Z2350 38),Z5823,(R u38 Z2350 38),(R u38 Z2350 38)⟩,⟨(R u63 Z3126 63),Z6462,(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R u79 Z645 79),(R Z4286 u106 106),Z7253,(R u79 Z645 79)⟩,⟨(R Z1497 u94 94),Z5121,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u113 Z2536 113),Z5970,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R u63 Z3270 63),Z6591,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3585,(R Z6807 u94 94),(R u1 Z104 1)⟩,⟨(R u113 (R u65 Z853 65) 113),Z4648,(R Z7595 u118 118),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u38 Z1931 38),(R Z5398 u106 106),(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨(R u38 Z2773 38),Z6134,(R u38 Z2773 38),(R u38 Z2773 38)⟩⟩,⟨⟨(R Z297 u102 102),Z3763,Z6992,(R Z297 u102 102)⟩,⟨(R u24 Z1089 24),Z4835,(R (R Z7730 u94 94) u118 118),(R u24 Z1089 24)⟩,⟨Z2155,Z5649,Z2155,Z2155⟩,⟨(R u90 Z2995 90),Z6278,(R u90 Z2995 90),(R u90 Z2995 90)⟩⟩,⟨⟨(R u90 Z499 90),Z4036,(R Z7135 u118 118),(R u90 Z499 90)⟩,⟨(R (R u90 Z1340 90) u94 94),(R Z4995 u106 106),(R Z7838 u118 118),(R (R u90 Z1340 90) u94 94)⟩,⟨(R u38 Z2366 38),(R Z5844 u106 106),(R u38 Z2366 38),(R u38 Z2366 38)⟩,⟨Z3184,(R Z6500 u94 94),Z3184,Z3184⟩⟩,⟨⟨Z693,Z4312,(R Z7277 u104 104),Z693⟩,⟨Z1553,(R Z5147 u96 96),Z1553,Z1553⟩,⟨(R u113 Z2570 113),(R Z6002 u104 104),(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3323,Z6620,Z3323,Z3323⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3434,(R Z6668 u118 118),(R u1 Z12 1)⟩,⟨(R u15 Z731 15),(R Z4444 u106 106),Z7353,(R u15 Z731 15)⟩,⟨(R u38 Z1730 38),Z5191,(R u38 Z1730 38),(R u38 Z1730 38)⟩,⟨(R u113 Z2634 113),Z6036,(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨(R u100 Z174 100),Z3637,(R Z6849 u104 104),(R u100 Z174 100)⟩,⟨(R Z969 u87 87),Z4712,(R Z7645 u104 104),(R Z969 u87 87)⟩,⟨Z2002,(R (R Z5447 u87 87) u106 106),Z2002,Z2002⟩,⟨Z2871,Z6182,Z2871,Z2871⟩⟩,⟨⟨(R u24 Z369 24),Z3832,Z7023,(R u24 Z369 24)⟩,⟨Z1155,(R Z4885 u106 106),Z7755,Z1155⟩,⟨(R u108 (R u100 Z2276 100) 108),(R Z5727 u96 96),(R u108 (R u100 Z2276 100) 108),(R u108 (R u100 Z2276 100) 108)⟩,⟨(R u127 Z3062 127),(R Z6344 u118 118),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z573,Z4126,(R Z7170 u118 118),Z573⟩,⟨Z1394,Z5043,Z1394,Z1394⟩,⟨(R u127 (R u79 Z2446 79) 127),Z5869,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u63 Z3233 63),Z6539,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3491,Z6708,(R u65 Z32 65)⟩,⟨(R u79 Z753 79),Z4498,(R Z7421 u118 118),(R u79 Z753 79)⟩,⟨(R u100 Z1848 100),Z5347,(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R u100 (R u84 Z2683 84) 100),Z6072,(R u100 (R u84 Z2683 84) 100),(R u100 (R u84 Z2683 84) 100)⟩⟩,⟨⟨(R u1 Z207 1),Z3690,Z6884,(R u1 Z207 1)⟩,⟨(R (R u84 Z1022 84) u88 88),Z4752,Z7677,(R (R u84 Z1022 84) u88 88)⟩,⟨(R u38 Z2044 38),(R (R Z5493 u87 87) u106 106),(R u38 Z2044 38),(R u38 Z2044 38)⟩,⟨(R u49 Z2927 49),Z6210,(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u1 Z424 1),Z3875,Z7067,(R u1 Z424 1)⟩,⟨(R Z1257 u26 26),Z4908,(R Z7781 u104 104),(R Z1257 u26 26)⟩,⟨Z2328,(R Z5745 u96 96),Z2328,Z2328⟩,⟨Z3101,Z6434,Z3101,Z3101⟩⟩,⟨⟨(R u108 Z610 108),(R Z4254 u87 87),Z7237,(R u108 Z610 108)⟩,⟨Z1452,Z5082,Z1452,Z1452⟩,⟨(R u49 Z2524 49),Z5943,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u127 Z3257 127),(R Z6564 u118 118),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3547,Z6738,(R u65 Z65 65)⟩,⟨(R u79 Z786 79),(R Z4546 u96 96),Z7450,(R u79 Z786 79)⟩,⟨Z1913,(R Z5367 u96 96),Z1913,Z1913⟩,⟨(R u113 Z2739 113),Z6102,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u38 Z267 38),Z3733,(R Z6939 u104 104),(R u38 Z267 38)⟩,⟨(R Z1075 u87 87),Z4797,(R Z7704 u94 94),(R Z1075 u87 87)⟩,⟨(R Z2131 u106 106),(R Z5607 u96 96),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨Z2968,Z6248,Z2968,Z2968⟩⟩,⟨⟨Z472,Z3986,(R Z7118 u94 94),Z472⟩,⟨(R u90 Z1322 90),Z4950,Z7816,(R u90 Z1322 90)⟩,⟨Z2354,Z5827,Z2354,Z2354⟩,⟨(R u127 Z3151 127),Z6472,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u79 Z656 79),Z4296,(R Z7258 u104 104),(R u79 Z656 79)⟩,⟨Z1504,(R Z5131 u106 106),Z1504,Z1504⟩,⟨Z2541,Z5984,Z2541,Z2541⟩,⟨(R u63 Z3274 63),Z6598,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3593,(R Z6816 u118 118),(R u65 Z118 65)⟩,⟨(R (R Z885 u20 20) u26 26),(R Z4658 u106 106),(R Z7612 u104 104),(R (R Z885 u20 20) u26 26)⟩,⟨(R u38 Z1935 38),Z5404,(R u38 Z1935 38),(R u38 Z1935 38)⟩,⟨(R u63 Z2811 63),Z6140,(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨(R u15 Z302 15),Z3769,Z6997,(R u15 Z302 15)⟩,⟨Z1094,Z4847,(R Z7734 u104 104),Z1094⟩,⟨(R Z2162 u44 44),(R (R Z5656 u96 96) u106 106),(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨(R u90 Z3006 90),(R Z6288 u118 118),(R u90 Z3006 90),(R u90 Z3006 90)⟩⟩,⟨⟨(R u15 Z518 15),Z4044,(R Z7145 u104 104),(R u15 Z518 15)⟩,⟨Z1349,(R Z5006 u96 96),(R Z7849 u118 118),Z1349⟩,⟨Z2378,(R Z5850 u106 106),Z2378,Z2378⟩,⟨Z3195,(R Z6510 u94 94),Z3195,Z3195⟩⟩,⟨⟨Z697,(R (R Z4326 u87 87) u96 96),(R Z7288 u118 118),Z697⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5172 u106 106),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2577 113),Z6014,(R u113 Z2577 113),(R u113 Z2577 113)⟩,⟨Z3328,Z6628,Z3328,Z3328⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3452,Z6691,(R u65 Z20 65)⟩,⟨(R u15 Z741 15),Z4456,Z7359,(R u15 Z741 15)⟩,⟨(R Z1786 u36 36),(R Z5319 u87 87),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨Z2647,Z6050,Z2647,Z2647⟩⟩,⟨⟨(R u84 Z179 84),Z3644,(R Z6861 u118 118),(R u84 Z179 84)⟩,⟨(R u84 Z1004 84),Z4724,(R Z7650 u118 118),(R u84 Z1004 84)⟩,⟨Z2022,(R (R (R Z5457 u87 87) u96 96) u106 106),Z2022,Z2022⟩,⟨(R u24 Z2878 24),(R Z6190 u94 94),(R u24 Z2878 24),(R u24 Z2878 24)⟩⟩,⟨⟨Z390,Z3848,(R Z7036 u118 118),Z390⟩,⟨(R u24 Z1190 24),Z4891,Z7763,(R u24 Z1190 24)⟩,⟨(R u108 (R u100 Z2288 100) 108),(R (R Z5732 u96 96) u106 106),(R u108 (R u100 Z2288 100) 108),(R u108 (R u100 Z2288 100) 108)⟩,⟨Z3073,(R Z6406 u94 94),Z3073,Z3073⟩⟩,⟨⟨Z582,Z4142,Z7178,Z582⟩,⟨Z1413,Z5047,Z1413,Z1413⟩,⟨(R Z2476 u44 44),Z5886,(R Z2476 u44 44),(R Z2476 u44 44)⟩,⟨(R u63 Z3241 63),Z6546,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3498,Z6713,(R u1 Z37 1)⟩,⟨Z758,Z4508,(R Z7434 u94 94),Z758⟩,⟨(R u108 (R u100 Z1858 100) 108),Z5351,(R u108 (R u100 Z1858 100) 108),(R u108 (R u100 Z1858 100) 108)⟩,⟨(R u84 Z2688 84),Z6078,(R u84 Z2688 84),(R u84 Z2688 84)⟩⟩,⟨⟨(R u65 Z221 65),Z3699,Z6895,(R u65 Z221 65)⟩,⟨Z1044,Z4762,(R Z7688 u94 94),Z1044⟩,⟨(R Z2055 u36 36),(R Z5503 u87 87),(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨(R u113 Z2940 113),Z6222,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u65 Z440 65),Z3880,(R Z7075 u104 104),(R u65 Z440 65)⟩,⟨(R u90 Z1264 90),Z4918,(R Z7799 u104 104),(R u90 Z1264 90)⟩,⟨Z2338,(R Z5749 u96 96),Z2338,Z2338⟩,⟨(R u108 Z3111 108),(R Z6444 u118 118),(R u108 Z3111 108),(R u108 Z3111 108)⟩⟩,⟨⟨(R u15 Z619 15),Z4266,(R (R Z7241 u94 94) u104 104),(R u15 Z619 15)⟩,⟨Z1466,Z5086,Z1466,Z1466⟩,⟨(R u113 Z2528 113),Z5956,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u127 Z3261 127),Z6570,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3559,Z6747,(R u65 Z69 65)⟩,⟨(R u79 Z793 79),(R Z4621 u106 106),(R (R Z7472 u104 104) u118 118),(R u79 Z793 79)⟩,⟨(R Z1922 u102 102),(R Z5371 u96 96),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R Z2750 u118 118),Z6110,(R Z2750 u118 118),(R Z2750 u118 118)⟩⟩,⟨⟨Z281,Z3739,(R Z6975 u104 104),Z281⟩,⟨(R u24 Z1079 24),(R (R Z4806 u87 87) u106 106),(R Z7709 u94 94),(R u24 Z1079 24)⟩,⟨Z2141,(R Z5635 u106 106),Z2141,Z2141⟩,⟨Z2979,Z6258,Z2979,Z2979⟩⟩,⟨⟨Z481,Z4002,(R Z7125 u94 94),Z481⟩,⟨(R u90 Z1329 90),(R (R Z4959 u87 87) u106 106),(R (R Z7821 u104 104) u118 118),(R u90 Z1329 90)⟩,⟨Z2358,Z5834,Z2358,Z2358⟩,⟨(R u127 Z3162 127),(R Z6487 u118 118),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u79 Z660 79),Z4300,Z7268,(R u79 Z660 79)⟩,⟨Z1514,Z5136,Z1514,Z1514⟩,⟨(R u49 Z2545 49),Z5990,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨(R u127 Z3295 127),(R Z6604 u104 104),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3601,(R Z6827 u118 118),(R u65 Z129 65)⟩,⟨(R Z889 u26 26),(R Z4672 u106 106),(R Z7617 u104 104),(R Z889 u26 26)⟩,⟨(R u38 Z1939 38),Z5412,(R u38 Z1939 38),(R u38 Z1939 38)⟩,⟨(R u63 Z2821 63),Z6155,(R u63 Z2821 63),(R u63 Z2821 63)⟩⟩,⟨⟨(R u15 Z315 15),Z3793,(R Z7002 u104 104),(R u15 Z315 15)⟩,⟨(R (R (R Z1124 u88 88) u94 94) u118 118),(R Z4854 u96 96),Z7740,(R (R (R Z1124 u88 88) u94 94) u118 118)⟩,⟨(R Z2212 u44 44),(R Z5661 u96 96),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u63 Z3024 63),Z6302,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u79 Z543 79),Z4072,(R Z7150 u118 118),(R u79 Z543 79)⟩,⟨Z1366,(R Z5011 u96 96),Z1366,Z1366⟩,⟨(R (R Z2396 u102 102) u106 106),Z5855,(R (R Z2396 u102 102) u106 106),(R (R Z2396 u102 102) u106 106)⟩,⟨Z3200,(R Z6522 u94 94),Z3200,Z3200⟩⟩,⟨⟨Z712,(R Z4348 u87 87),(R Z7292 u118 118),Z712⟩,⟨Z1629,(R Z5177 u106 106),Z1629,Z1629⟩,⟨(R u49 Z2596 49),(R Z6022 u118 118),(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3355,(R Z6640 u104 104),Z3355,Z3355⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3458,(R Z6696 u118 118),(R u65 Z24 65)⟩,⟨(R u79 Z745 79),(R Z4470 u96 96),Z7366,(R u79 Z745 79)⟩,⟨(R u100 Z1796 100),(R Z5323 u87 87),(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R (R Z2670 u20 20) u36 36),Z6062,(R (R Z2670 u20 20) u36 36),(R (R Z2670 u20 20) u36 36)⟩⟩,⟨⟨(R u84 Z184 84),Z3651,(R (R Z6867 u104 104) u118 118),(R u84 Z184 84)⟩,⟨(R u84 Z1011 84),(R Z4736 u87 87),(R Z7665 u118 118),(R u84 Z1011 84)⟩,⟨(R Z2028 u104 104),(R (R Z5461 u87 87) u96 96),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R (R (R Z2908 u88 88) u104 104) u118 118),Z6196,(R (R (R Z2908 u88 88) u104 104) u118 118),(R (R (R Z2908 u88 88) u104 104) u118 118)⟩⟩,⟨⟨(R (R Z403 u88 88) u104 104),Z3860,(R Z7046 u104 104),(R (R Z403 u88 88) u104 104)⟩,⟨(R u24 Z1197 24),Z4898,Z7767,(R u24 Z1197 24)⟩,⟨Z2313,(R (R Z5737 u96 96) u106 106),Z2313,Z2313⟩,⟨Z3086,Z6414,Z3086,Z3086⟩⟩,⟨⟨(R Z590 u44 44),Z4160,(R Z7220 u104 104),(R Z590 u44 44)⟩,⟨(R u90 (R u84 Z1422 84) 90),Z5054,(R u90 (R u84 Z1422 84) 90),(R u90 (R u84 Z1422 84) 90)⟩,⟨(R u108 Z2492 108),Z5895,(R u108 Z2492 108),(R u108 Z2492 108)⟩,⟨(R u127 Z3249 127),Z6555,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3505,Z6721,(R u1 Z41 1)⟩,⟨(R u15 Z762 15),(R (R Z4528 u96 96) u106 106),(R Z7441 u94 94),(R u15 Z762 15)⟩,⟨Z1871,Z5357,Z1871,Z1871⟩,⟨(R u100 (R u84 Z2692 84) 100),Z6090,(R u100 (R u84 Z2692 84) 100),(R u100 (R u84 Z2692 84) 100)⟩⟩,⟨⟨(R u65 Z232 65),Z3708,Z6907,(R u65 Z232 65)⟩,⟨Z1057,Z4786,(R Z7693 u94 94),Z1057⟩,⟨Z2095,(R Z5507 u87 87),Z2095,Z2095⟩,⟨(R u113 Z2952 113),(R Z6228 u118 118),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u65 Z449 65),Z3884,(R Z7107 u94 94),(R u65 Z449 65)⟩,⟨(R u90 Z1271 90),Z4940,Z7804,(R u90 Z1271 90)⟩,⟨Z2345,(R Z5817 u106 106),Z2345,Z2345⟩,⟨(R u108 Z3117 108),Z6454,(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩,⟨⟨(R u15 Z630 15),(R Z4271 u96 96),(R Z7247 u94 94),(R u15 Z630 15)⟩,⟨Z1491,(R Z5098 u87 87),Z1491,Z1491⟩,⟨(R u113 Z2532 113),Z5963,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u63 Z3266 63),Z6578,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3575,(R Z6782 u94 94),(R u1 Z89 1)⟩,⟨(R u49 (R u1 Z827 1) 49),Z4634,(R Z7587 u94 94),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u38 Z1927 38),Z5394,(R u38 Z1927 38),(R u38 Z1927 38)⟩,⟨Z2764,(R Z6126 u94 94),Z2764,Z2764⟩⟩,⟨⟨Z290,Z3759,(R (R Z6985 u94 94) u104 104),Z290⟩,⟨Z1083,(R Z4811 u87 87),(R (R (R Z7716 u94 94) u104 104) u118 118),Z1083⟩,⟨Z2145,Z5640,Z2145,Z2145⟩,⟨(R Z2989 u26 26),(R Z6266 u104 104),(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨(R u90 Z488 90),(R Z4024 u106 106),(R Z7130 u104 104),(R u90 Z488 90)⟩,⟨(R (R u90 Z1336 90) u94 94),(R Z4984 u106 106),(R Z7829 u104 104),(R (R u90 Z1336 90) u94 94)⟩,⟨(R u38 Z2362 38),(R Z5840 u106 106),(R u38 Z2362 38),(R u38 Z2362 38)⟩,⟨(R u127 Z3166 127),(R Z6494 u94 94),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z688,Z4304,(R Z7272 u104 104),Z688⟩,⟨(R Z1521 u26 26),(R Z5142 u96 96),(R Z1521 u26 26),(R Z1521 u26 26)⟩,⟨(R u49 Z2549 49),Z5995,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3317,Z6615,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3614,(R (R Z6837 u94 94) u118 118),(R Z162 u20 20)⟩,⟨(R u90 (R u84 Z905 84) 90),Z4684,Z7631,(R u90 (R u84 Z905 84) 90)⟩,⟨(R u38 Z1943 38),Z5416,(R u38 Z1943 38),(R u38 Z1943 38)⟩,⟨(R u127 Z2837 127),(R Z6162 u118 118),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u79 Z331 79),Z3810,Z7013,(R u79 Z331 79)⟩,⟨(R (R (R Z1128 u88 88) u94 94) u118 118),(R Z4858 u96 96),Z7745,(R (R (R Z1128 u88 88) u94 94) u118 118)⟩,⟨(R u108 Z2219 108),(R Z5692 u106 106),(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨(R u63 Z3037 63),Z6314,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u79 Z551 79),(R Z4096 u106 106),(R Z7155 u104 104),(R u79 Z551 79)⟩,⟨Z1376,Z5032,Z1376,Z1376⟩,⟨(R (R Z2400 u102 102) u106 106),Z5859,(R (R Z2400 u102 102) u106 106),(R (R Z2400 u102 102) u106 106)⟩,⟨Z3215,(R (R Z6527 u94 94) u118 118),Z3215,Z3215⟩⟩,⟨⟨(R Z720 u94 94),(R Z4358 u87 87),(R Z7330 u118 118),(R Z720 u94 94)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5181,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2608 49),Z6026,(R u49 Z2608 49),(R u49 Z2608 49)⟩,⟨Z3395,(R Z6652 u104 104),Z3395,Z3395⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3420,Z6664,(R u1 Z6 1)⟩,⟨(R u15 Z727 15),(R Z4368 u87 87),(R Z7345 u94 94),(R u15 Z727 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5188,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2624 113),Z6032,(R u113 Z2624 113),(R u113 Z2624 113)⟩⟩,⟨⟨(R (R Z167 u20 20) u36 36),Z3620,Z6844,(R (R Z167 u20 20) u36 36)⟩,⟨(R Z941 u20 20),Z4704,(R (R Z7641 u94 94) u118 118),(R Z941 u20 20)⟩,⟨Z1978,(R Z5440 u87 87),Z1978,Z1978⟩,⟨Z2859,Z6170,Z2859,Z2859⟩⟩,⟨⟨Z353,Z3823,(R Z7019 u104 104),Z353⟩,⟨Z1141,Z4880,(R Z7751 u104 104),Z1141⟩,⟨(R u108 (R u100 Z2273 100) 108),Z5706,(R u108 (R u100 Z2273 100) 108),(R u108 (R u100 Z2273 100) 108)⟩,⟨(R u127 Z3056 127),Z6336,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z565,Z4112,Z7167,Z565⟩,⟨Z1390,(R Z5040 u106 106),Z1390,Z1390⟩,⟨(R u63 (R u15 Z2421 15) 63),Z5864,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R (R Z3228 u94 94) u118 118),Z6535,(R (R Z3228 u94 94) u118 118),(R (R Z3228 u94 94) u118 118)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3467,(R Z6704 u118 118),(R u65 Z29 65)⟩,⟨(R u79 Z750 79),(R Z4488 u106 106),Z7387,(R u79 Z750 79)⟩,⟨Z1817,(R Z5341 u96 96),Z1817,Z1817⟩,⟨(R u84 Z2680 84),Z6068,(R u84 Z2680 84),(R u84 Z2680 84)⟩⟩,⟨⟨(R u1 Z200 1),Z3686,Z6880,(R u1 Z200 1)⟩,⟨(R (R u84 Z1019 84) u88 88),Z4747,(R Z7672 u104 104),(R (R u84 Z1019 84) u88 88)⟩,⟨Z2038,(R (R Z5490 u87 87) u106 106),Z2038,Z2038⟩,⟨(R u49 Z2914 49),Z6204,(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨(R u1 Z414 1),Z3868,Z7058,(R u1 Z414 1)⟩,⟨(R u24 (R Z1208 u20 20) 24),Z4903,(R Z7778 u104 104),(R u24 (R Z1208 u20 20) 24)⟩,⟨Z2318,(R Z5742 u96 96),Z2318,Z2318⟩,⟨(R Z3095 u44 44),(R Z6424 u104 104),(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨Z605,Z4180,Z7232,Z605⟩,⟨(R u90 (R u84 Z1434 84) 90),(R Z5077 u96 96),(R u90 (R u84 Z1434 84) 90),(R u90 (R u84 Z1434 84) 90)⟩,⟨(R u49 Z2514 49),Z5923,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u127 Z3254 127),(R Z6561 u118 118),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3525,Z6731,(R u65 Z62 65)⟩,⟨(R u15 Z767 15),(R Z4540 u96 96),(R Z7446 u104 104),(R u15 Z767 15)⟩,⟨Z1891,Z5362,Z1891,Z1891⟩,⟨(R u49 Z2707 49),(R Z6096 u118 118),(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨Z247,Z3721,(R Z6925 u104 104),Z247⟩,⟨(R Z1071 u87 87),Z4794,(R (R Z7698 u94 94) u104 104),(R Z1071 u87 87)⟩,⟨Z2121,(R (R Z5601 u96 96) u106 106),Z2121,Z2121⟩,⟨Z2961,Z6242,Z2961,Z2961⟩⟩,⟨⟨Z460,Z3959,Z7115,Z460⟩,⟨(R u90 Z1316 90),Z4947,(R Z7813 u118 118),(R u90 Z1316 90)⟩,⟨Z2351,Z5824,Z2351,Z2351⟩,⟨(R u63 Z3127 63),(R Z6466 u104 104),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u79 Z646 79),(R Z4288 u106 106),Z7254,(R u79 Z646 79)⟩,⟨Z1499,Z5124,Z1499,Z1499⟩,⟨(R u113 Z2537 113),Z5978,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u63 Z3271 63),(R Z6594 u118 118),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3586,Z6808,(R u65 Z115 65)⟩,⟨(R u113 (R u65 Z856 65) 113),(R Z4650 u106 106),Z7596,(R u113 (R u65 Z856 65) 113)⟩,⟨(R u38 Z1932 38),(R Z5399 u106 106),(R u38 Z1932 38),(R u38 Z1932 38)⟩,⟨Z2775,Z6136,Z2775,Z2775⟩⟩,⟨⟨(R Z298 u102 102),Z3764,Z6993,(R Z298 u102 102)⟩,⟨(R u24 Z1090 24),Z4836,(R Z7731 u94 94),(R u24 Z1090 24)⟩,⟨Z2156,Z5650,Z2156,Z2156⟩,⟨(R u90 Z2998 90),Z6280,(R u90 Z2998 90),(R u90 Z2998 90)⟩⟩,⟨⟨(R u90 Z502 90),Z4038,Z7136,(R u90 Z502 90)⟩,⟨Z1341,Z5000,Z7839,Z1341⟩,⟨Z2367,(R Z5846 u106 106),Z2367,Z2367⟩,⟨Z3188,(R Z6504 u94 94),Z3188,Z3188⟩⟩,⟨⟨Z694,(R Z4320 u87 87),Z7279,Z694⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5166,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2571 113),(R Z6004 u104 104),(R u113 Z2571 113),(R u113 Z2571 113)⟩,⟨Z3324,(R Z6622 u118 118),Z3324,Z3324⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3437,Z6670,(R u1 Z14 1)⟩,⟨(R u15 Z732 15),Z4448,Z7354,(R u15 Z732 15)⟩,⟨(R Z1736 u36 36),(R Z5314 u87 87),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u113 Z2635 113),Z6038,(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨(R u84 Z175 84),Z3639,Z6853,(R u84 Z175 84)⟩,⟨(R u84 Z998 84),Z4714,Z7646,(R u84 Z998 84)⟩,⟨Z2015,(R Z5451 u87 87),Z2015,Z2015⟩,⟨(R u24 Z2872 24),Z6184,(R u24 Z2872 24),(R u24 Z2872 24)⟩⟩,⟨⟨(R u24 Z372 24),Z3842,Z7026,(R u24 Z372 24)⟩,⟨(R u24 Z1184 24),(R Z4886 u106 106),Z7756,(R u24 Z1184 24)⟩,⟨(R u108 (R u100 Z2277 100) 108),(R Z5728 u96 96),(R u108 (R u100 Z2277 100) 108),(R u108 (R u100 Z2277 100) 108)⟩,⟨(R u127 Z3063 127),Z6346,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z576,Z4128,Z7171,Z576⟩,⟨Z1400,Z5044,Z1400,Z1400⟩,⟨(R u127 (R u79 Z2447 79) 127),Z5870,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u63 Z3235 63),Z6540,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3493,(R Z6710 u118 118),(R u65 Z34 65)⟩,⟨(R u79 Z754 79),Z4500,(R Z7423 u94 94),(R u79 Z754 79)⟩,⟨(R u108 (R u100 Z1852 100) 108),Z5348,(R u108 (R u100 Z1852 100) 108),(R u108 (R u100 Z1852 100) 108)⟩,⟨(R u100 Z2685 100),(R Z6073 u104 104),(R u100 Z2685 100),(R u100 Z2685 100)⟩⟩,⟨⟨(R u1 Z211 1),Z3691,(R Z6890 u94 94),(R u1 Z211 1)⟩,⟨Z1023,(R Z4753 u87 87),(R Z7683 u118 118),Z1023⟩,⟨(R u38 Z2045 38),(R Z5496 u87 87),(R u38 Z2045 38),(R u38 Z2045 38)⟩,⟨(R u49 Z2929 49),Z6212,(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R u1 Z426 1),Z3876,(R Z7071 u94 94),(R u1 Z426 1)⟩,⟨(R Z1259 u26 26),(R Z4910 u96 96),(R Z7792 u118 118),(R Z1259 u26 26)⟩,⟨Z2329,(R Z5746 u96 96),Z2329,Z2329⟩,⟨(R u108 Z3105 108),Z6438,(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩,⟨⟨(R u108 Z611 108),(R Z4256 u87 87),(R Z7238 u94 94),(R u108 Z611 108)⟩,⟨Z1453,Z5083,Z1453,Z1453⟩,⟨(R u113 Z2525 113),(R Z5947 u118 118),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u127 Z3258 127),Z6566,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3553,(R Z6741 u104 104),(R u65 Z66 65)⟩,⟨(R u79 Z788 79),(R Z4548 u96 96),(R Z7451 u118 118),(R u79 Z788 79)⟩,⟨(R Z1918 u102 102),(R Z5368 u96 96),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u113 Z2743 113),Z6104,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨Z268,Z3735,(R Z6944 u118 118),Z268⟩,⟨Z1076,Z4798,(R (R Z7705 u94 94) u104 104),Z1076⟩,⟨(R Z2133 u106 106),(R Z5625 u106 106),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨Z2971,(R Z6250 u94 94),Z2971,Z2971⟩⟩,⟨⟨Z474,Z3988,(R Z7119 u94 94),Z474⟩,⟨(R u90 Z1323 90),Z4951,(R Z7817 u118 118),(R u90 Z1323 90)⟩,⟨Z2355,Z5828,Z2355,Z2355⟩,⟨(R u127 Z3152 127),Z6480,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u79 Z657 79),Z4297,Z7261,(R u79 Z657 79)⟩,⟨Z1508,Z5132,Z1508,Z1508⟩,⟨(R u49 Z2542 49),(R Z5986 u94 94),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u127 Z3291 127),Z6599,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3595,Z6817,(R u65 Z126 65)⟩,⟨(R (R Z886 u20 20) u26 26),(R Z4660 u106 106),(R Z7614 u104 104),(R (R Z886 u20 20) u26 26)⟩,⟨(R u38 Z1936 38),Z5405,(R u38 Z1936 38),(R u38 Z1936 38)⟩,⟨(R u63 Z2814 63),(R Z6142 u104 104),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u15 Z308 15),Z3771,Z6998,(R u15 Z308 15)⟩,⟨Z1095,(R Z4851 u96 96),Z7735,Z1095⟩,⟨Z2189,(R Z5657 u96 96),Z2189,Z2189⟩,⟨(R u90 Z3009 90),Z6290,(R u90 Z3009 90),(R u90 Z3009 90)⟩⟩,⟨⟨(R u15 Z519 15),Z4058,Z7146,(R u15 Z519 15)⟩,⟨Z1355,(R Z5008 u96 96),Z7850,Z1355⟩,⟨Z2384,(R Z5851 u106 106),Z2384,Z2384⟩,⟨Z3196,(R Z6512 u94 94),Z3196,Z3196⟩⟩,⟨⟨Z702,(R (R Z4328 u87 87) u96 96),Z7289,Z702⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5173 u106 106),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R Z2593 u118 118),Z6016,(R Z2593 u118 118),(R Z2593 u118 118)⟩,⟨Z3351,(R Z6630 u104 104),Z3351,Z3351⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3454,Z6692,(R u65 Z21 65)⟩,⟨(R u79 Z742 79),Z4460,(R Z7360 u118 118),(R u79 Z742 79)⟩,⟨(R Z1787 u36 36),(R (R Z5320 u87 87) u106 106),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2652,Z6054,Z2652,Z2652⟩⟩,⟨⟨(R u100 Z180 100),Z3645,(R Z6863 u104 104),(R u100 Z180 100)⟩,⟨(R u84 Z1005 84),Z4728,Z7651,(R u84 Z1005 84)⟩,⟨(R Z2024 u104 104),(R (R Z5458 u87 87) u96 96),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨Z2880,(R Z6192 u94 94),Z2880,Z2880⟩⟩,⟨⟨(R Z400 u88 88),Z3854,Z7041,(R Z400 u88 88)⟩,⟨(R u24 Z1191 24),Z4894,(R Z7764 u118 118),(R u24 Z1191 24)⟩,⟨(R u108 (R Z2291 u106 106) 108),(R (R Z5734 u96 96) u106 106),(R u108 (R Z2291 u106 106) 108),(R u108 (R Z2291 u106 106) 108)⟩,⟨Z3080,Z6410,Z3080,Z3080⟩⟩,⟨⟨(R Z587 u44 44),Z4144,(R Z7191 u94 94),(R Z587 u44 44)⟩,⟨(R (R Z1415 u20 20) u26 26),Z5048,(R (R Z1415 u20 20) u26 26),(R (R Z1415 u20 20) u26 26)⟩,⟨(R Z2477 u44 44),Z5887,(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨(R u63 Z3242 63),Z6547,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3500,Z6714,(R u1 Z38 1)⟩,⟨(R u15 Z759 15),Z4512,(R Z7435 u94 94),(R u15 Z759 15)⟩,⟨(R u108 (R u100 Z1859 100) 108),(R Z5352 u96 96),(R u108 (R u100 Z1859 100) 108),(R u108 (R u100 Z1859 100) 108)⟩,⟨(R u100 (R u84 Z2689 84) 100),Z6080,(R u100 (R u84 Z2689 84) 100),(R u100 (R u84 Z2689 84) 100)⟩⟩,⟨⟨(R u65 Z225 65),Z3703,Z6900,(R u65 Z225 65)⟩,⟨Z1045,Z4765,(R Z7689 u94 94),Z1045⟩,⟨Z2083,(R Z5504 u87 87),Z2083,Z2083⟩,⟨(R u113 Z2943 113),Z6223,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u65 Z441 65),Z3881,Z7097,(R u65 Z441 65)⟩,⟨(R u90 Z1265 90),Z4919,(R Z7800 u104 104),(R u90 Z1265 90)⟩,⟨Z2342,(R Z5750 u96 96),Z2342,Z2342⟩,⟨Z3112,Z6446,Z3112,Z3112⟩⟩,⟨⟨(R u15 Z620 15),Z4268,(R Z7244 u94 94),(R u15 Z620 15)⟩,⟨Z1470,Z5087,Z1470,Z1470⟩,⟨(R u113 Z2529 113),Z5958,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u127 Z3263 127),Z6572,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3560,(R Z6753 u94 94),(R u65 Z70 65)⟩,⟨(R Z810 u96 96),(R Z4624 u106 106),(R Z7486 u118 118),(R Z810 u96 96)⟩,⟨Z1923,(R Z5372 u96 96),Z1923,Z1923⟩,⟨Z2755,Z6118,Z2755,Z2755⟩⟩,⟨⟨Z284,Z3741,(R Z6980 u118 118),Z284⟩,⟨(R u24 Z1080 24),(R Z4807 u87 87),(R (R Z7710 u94 94) u118 118),(R u24 Z1080 24)⟩,⟨Z2142,(R Z5636 u106 106),Z2142,Z2142⟩,⟨Z2982,Z6260,Z2982,Z2982⟩⟩,⟨⟨(R Z483 u26 26),(R Z4006 u96 96),(R (R Z7126 u94 94) u118 118),(R Z483 u26 26)⟩,⟨(R u90 Z1330 90),(R Z4963 u87 87),(R Z7822 u104 104),(R u90 Z1330 90)⟩,⟨(R u38 Z2359 38),Z5835,(R u38 Z2359 38),(R u38 Z2359 38)⟩,⟨(R u127 Z3163 127),(R Z6488 u118 118),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z671,Z4301,Z7269,Z671⟩,⟨Z1515,Z5137,Z1515,Z1515⟩,⟨(R u49 Z2546 49),Z5991,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨(R u127 Z3296 127),Z6606,(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3602,(R Z6829 u94 94),(R u65 Z130 65)⟩,⟨(R u90 (R u84 Z901 84) 90),Z4676,(R Z7621 u118 118),(R u90 (R u84 Z901 84) 90)⟩,⟨(R u38 Z1940 38),Z5413,(R u38 Z1940 38),(R u38 Z1940 38)⟩,⟨(R u63 Z2826 63),Z6156,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u15 Z318 15),Z3794,(R Z7009 u104 104),(R u15 Z318 15)⟩,⟨(R (R Z1125 u88 88) u118 118),(R Z4855 u96 96),(R Z7741 u104 104),(R (R Z1125 u88 88) u118 118)⟩,⟨(R Z2214 u44 44),(R Z5662 u96 96),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u63 Z3025 63),(R Z6306 u94 94),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u79 Z544 79),Z4076,Z7151,(R u79 Z544 79)⟩,⟨Z1369,(R Z5029 u106 106),Z1369,Z1369⟩,⟨(R Z2397 u106 106),Z5856,(R Z2397 u106 106),(R Z2397 u106 106)⟩,⟨Z3201,(R Z6523 u94 94),Z3201,Z3201⟩⟩,⟨⟨Z715,(R Z4352 u87 87),(R Z7296 u94 94),Z715⟩,⟨Z1659,Z5178,Z1659,Z1659⟩,⟨(R u49 Z2597 49),(R Z6023 u118 118),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3357,(R Z6642 u104 104),Z3357,Z3357⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3460,Z6698,(R u65 Z25 65)⟩,⟨(R u79 Z746 79),(R Z4472 u96 96),(R Z7370 u104 104),(R u79 Z746 79)⟩,⟨(R u100 Z1797 100),(R Z5324 u87 87),(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R (R Z2671 u20 20) u36 36),Z6063,(R (R Z2671 u20 20) u36 36),(R (R Z2671 u20 20) u36 36)⟩⟩,⟨⟨(R u100 Z185 100),Z3672,(R Z6868 u104 104),(R u100 Z185 100)⟩,⟨(R u84 Z1012 84),Z4738,(R Z7667 u104 104),(R u84 Z1012 84)⟩,⟨Z2029,(R (R Z5462 u87 87) u96 96),Z2029,Z2029⟩,⟨(R (R (R Z2909 u88 88) u104 104) u118 118),Z6198,(R (R (R Z2909 u88 88) u104 104) u118 118),(R (R (R Z2909 u88 88) u104 104) u118 118)⟩⟩,⟨⟨(R (R Z404 u88 88) u104 104),Z3861,Z7047,(R (R Z404 u88 88) u104 104)⟩,⟨(R u24 Z1198 24),Z4899,(R Z7768 u118 118),(R u24 Z1198 24)⟩,⟨Z2314,(R Z5738 u96 96),Z2314,Z2314⟩,⟨Z3089,Z6416,Z3089,Z3089⟩⟩,⟨⟨(R Z591 u44 44),(R Z4164 u106 106),Z7226,(R Z591 u44 44)⟩,⟨(R u90 Z1423 90),Z5055,(R u90 Z1423 90),(R u90 Z1423 90)⟩,⟨(R u108 Z2493 108),Z5903,(R u108 Z2493 108),(R u108 Z2493 108)⟩,⟨(R u127 Z3250 127),Z6556,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3506,Z6723,(R u1 Z42 1)⟩,⟨(R u15 Z763 15),(R Z4532 u96 96),(R (R Z7442 u94 94) u118 118),(R u15 Z763 15)⟩,⟨(R u38 Z1873 38),Z5358,(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨(R u100 (R u84 Z2693 84) 100),Z6091,(R u100 (R u84 Z2693 84) 100),(R u100 (R u84 Z2693 84) 100)⟩⟩,⟨⟨(R u65 Z233 65),Z3710,(R Z6910 u104 104),(R u65 Z233 65)⟩,⟨Z1058,Z4787,(R Z7694 u94 94),Z1058⟩,⟨Z2104,(R Z5508 u87 87),Z2104,Z2104⟩,⟨(R u113 Z2953 113),Z6230,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u65 Z450 65),Z3885,Z7108,(R u65 Z450 65)⟩,⟨Z1273,(R Z4941 u96 96),Z7805,Z1273⟩,⟨Z2347,(R Z5818 u106 106),Z2347,Z2347⟩,⟨Z3119,Z6456,Z3119,Z3119⟩⟩,⟨⟨(R u15 Z632 15),(R Z4272 u96 96),Z7249,(R u15 Z632 15)⟩,⟨(R Z1494 u94 94),(R Z5099 u87 87),(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨(R u113 Z2533 113),Z5964,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u63 Z3267 63),Z6580,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3578,Z6783,(R u1 Z90 1)⟩,⟨(R u49 (R u1 Z830 1) 49),Z4636,(R Z7590 u104 104),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u38 Z1928 38),Z5395,(R u38 Z1928 38),(R u38 Z1928 38)⟩,⟨(R u38 Z2767 38),Z6130,(R u38 Z2767 38),(R u38 Z2767 38)⟩⟩,⟨⟨Z294,Z3760,(R Z6986 u94 94),Z294⟩,⟨Z1085,(R Z4812 u87 87),(R (R Z7717 u94 94) u104 104),Z1085⟩,⟨Z2146,Z5643,Z2146,Z2146⟩,⟨(R Z2990 u26 26),(R Z6268 u104 104),(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨(R u90 Z491 90),Z4028,Z7131,(R u90 Z491 90)⟩,⟨(R (R u90 Z1337 90) u94 94),Z4987,(R (R Z7830 u104 104) u118 118),(R (R u90 Z1337 90) u94 94)⟩,⟨(R u38 Z2363 38),(R Z5841 u106 106),(R u38 Z2363 38),(R u38 Z2363 38)⟩,⟨Z3175,(R Z6495 u94 94),Z3175,Z3175⟩⟩,⟨⟨Z689,Z4306,(R Z7274 u104 104),Z689⟩,⟨(R Z1522 u26 26),(R Z5144 u96 96),(R Z1522 u26 26),(R Z1522 u26 26)⟩,⟨(R u49 Z2550 49),Z5996,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3318,Z6616,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3615,(R Z6838 u94 94),(R Z163 u36 36)⟩,⟨Z917,Z4688,(R Z7632 u118 118),Z917⟩,⟨(R u38 Z1944 38),Z5417,(R u38 Z1944 38),(R u38 Z1944 38)⟩,⟨(R u127 Z2840 127),(R Z6163 u118 118),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u79 Z335 79),Z3813,(R Z7014 u118 118),(R u79 Z335 79)⟩,⟨(R u24 Z1130 24),(R Z4876 u106 106),(R Z7746 u118 118),(R u24 Z1130 24)⟩,⟨(R u108 Z2223 108),Z5693,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R u127 Z3045 127),Z6318,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u79 Z555 79),Z4098,(R (R Z7156 u104 104) u118 118),(R u79 Z555 79)⟩,⟨Z1381,Z5033,Z1381,Z1381⟩,⟨Z2401,Z5860,Z2401,Z2401⟩,⟨(R Z3224 u118 118),(R (R Z6528 u94 94) u118 118),(R Z3224 u118 118),(R Z3224 u118 118)⟩⟩,⟨⟨(R Z721 u94 94),(R Z4360 u87 87),Z7333,(R Z721 u94 94)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5182,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2610 49),Z6027,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3412,Z6658,Z3412,Z3412⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37762 ok37762)
