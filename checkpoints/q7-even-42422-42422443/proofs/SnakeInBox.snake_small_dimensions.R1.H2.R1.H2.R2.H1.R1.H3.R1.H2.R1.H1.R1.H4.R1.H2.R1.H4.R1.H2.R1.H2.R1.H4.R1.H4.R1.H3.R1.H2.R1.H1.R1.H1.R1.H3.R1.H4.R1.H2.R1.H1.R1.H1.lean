import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1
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
private def s38239 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3244337) (lf 8117450188125295378468) (lf 57349)) (node (lf 90068884532267569981440010) (lf 95668786282536) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 62127843434573) (lf 119860189937740) (lf 62127843434573) (lf 62127843434573)) (node (lf 16846266603) (lf 1099000917242314812) (lf 16846266603) (lf 16846266603))) (node (node (lf 13624500363) (lf 3490139) (lf 828755795830571050) (lf 13624500363)) (node (lf 133603213631667) (lf 94563100688428) (lf 133603213631667) (lf 133603213631667)) (node (lf 134704470204565) (lf 9298167939321234718810) (lf 134704470204565) (lf 134704470204565)) (node (lf 132507124957392) (lf 1062970471157170268) (lf 132507124957392) (lf 132507124957392))) (node (node (lf 6107144219) (lf 13087604776) (lf 9002920936257845018680) (lf 6107144219)) (node (lf 138001394393259) (lf 1008916279371497518) (lf 138001394393259) (lf 138001394393259)) (node (lf 139103053766869) (lf 1004393987374891044) (lf 139103053766869) (lf 139103053766869)) (node (lf 66528305946681) (lf 936856480001851400) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 125905424130181) (lf 756690502795198492) (lf 8117504250012521594950) (lf 125905424130181)) (node (lf 47834057990151) (lf 9150548930943806783542) (lf 47834057990151) (lf 47834057990151)) (node (lf 16443580645) (lf 1004413778987139114) (lf 16443580645) (lf 16443580645)) (node (lf 2056439) (lf 945837291514511380) (lf 2056439) (lf 2056439)))) (node (node (node (lf 1335431) (lf 3359035) (lf 936838888352776228) (lf 1335431)) (node (lf 33538124898341) (lf 102265856147496) (lf 33538124898341) (lf 33538124898341)) (node (lf 50033618231379) (lf 1117010368754810966) (lf 50033618231379) (lf 50033618231379)) (node (lf 68727060930637) (lf 1004413780866187334) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 13892706439) (lf 3211625) (lf 8707755008982864412714) (lf 13892706439)) (node (lf 64324987412501) (lf 136350985551916) (lf 64324987412501) (lf 64324987412501)) (node (lf 1108007568553951382) (lf 105015708942344) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 16309182643) (lf 1098959680723648520) (lf 16309182643) (lf 16309182643))) (node (node (lf 10478164982626875818004) (lf 1597492) (lf 8117450201319434911804) (lf 10478164982626875818004)) (node (lf 68723570860061) (lf 1135009369000722484) (lf 68723570860061) (lf 68723570860061)) (node (lf 1843423) (lf 945860936114782244) (lf 1843423) (lf 1843423)) (node (lf 2056315) (lf 990907372917112840) (lf 2056315) (lf 2056315))) (node (node (lf 127005338443943) (lf 981870486713958428) (lf 1062963868517204048) (lf 127005338443943)) (node (lf 128106595147973) (lf 9150548933142830039098) (lf 128106595147973) (lf 128106595147973)) (node (lf 6912794663) (lf 1004410480989077554) (lf 6912794663) (lf 6912794663)) (node (lf 8657969249) (lf 747687704002871332) (lf 8657969249) (lf 8657969249)))) (node (node (node (lf 1351813) (lf 3293511) (lf 9003056033251550101540) (lf 1351813)) (node (lf 15906218149) (lf 927851485676027944) (lf 15906218149) (lf 15906218149)) (node (lf 8929188018558074372242) (lf 1080980466318344268) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 9298240007368016167084) (lf 122609103208522) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 14161436819) (lf 3178869) (lf 7674728338052042227762) (lf 14161436819)) (node (lf 93696104730989123407855654) (lf 9298140892434703007788) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 138003542139035) (lf 127558314950664) (lf 138003542139035) (lf 138003542139035)) (node (lf 139104933028083) (lf 846767993437601800) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 270351) (lf 14362894422) (lf 8707809062073997606972) (lf 270351)) (node (lf 516151) (lf 123158724870196) (lf 516151) (lf 516151)) (node (lf 876647) (lf 860288695038050342) (lf 876647) (lf 876647)) (node (lf 2072701) (lf 7305649324896429572116) (lf 2072701) (lf 2072701))) (node (node (lf 3825541159) (lf 136349911810076) (lf 9003074085033454960744) (lf 3825541159)) (node (lf 1053962173398212802) (lf 15033172044) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 108807751488355205487820840) (lf 1004406083345154104) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3326217) (lf 8707628904894762926116) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1188972292462395396) (lf 3227987) (lf 7674728331454972461094) (lf 1188972292462395396)) (node (lf 7583686701) (lf 9150539916047970631720) (lf 7583686701) (lf 7583686701)) (node (lf 64327403610181) (lf 8043744299713359953998) (lf 64327403610181) (lf 64327403610181)) (node (lf 16040714415) (lf 1044950575089516626) (lf 16040714415) (lf 16040714415))) (node (node (lf 1237127) (lf 3416479) (lf 8707854092572713254962) (lf 1237127)) (node (lf 66524279136309) (lf 819750794793762862) (lf 66524279136309) (lf 66524279136309)) (node (lf 51133398294557) (lf 891817739512496148) (lf 51133398294557) (lf 51133398294557)) (node (lf 16712130803) (lf 990889780730806280) (lf 16712130803) (lf 16712130803))) (node (node (lf 303139) (lf 123158725419104) (lf 8707800059272789360708) (lf 303139)) (node (lf 46734412128261) (lf 1008923970718318644) (lf 46734412128261) (lf 46734412128261)) (node (lf 1990851) (lf 1004423674323501094) (lf 1990851) (lf 1990851)) (node (lf 139105067180253) (lf 6936804515414115024916) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 128105521160359) (lf 8265096193911231774748) (lf 128105521160359) (lf 128105521160359)) (node (lf 12249124504285802504260) (lf 131955757547606) (lf 12249124504285802504260) (lf 12249124504285802504260)) (node (lf 136905372803273) (lf 882810542942093372) (lf 136905372803273) (lf 136905372803273)) (node (lf 3309861) (lf 9002839860469435924516) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 548869) (lf 3277107) (lf 7674737337554715590692) (lf 548869)) (node (lf 129205167038635) (lf 819747494782468136) (lf 129205167038635) (lf 129205167038635)) (node (lf 123709085573321) (lf 138551887888460) (lf 123709085573321) (lf 123709085573321)) (node (lf 16040943787) (lf 1004417079266902084) (lf 16040943787) (lf 16040943787))) (node (node (lf 1286277) (lf 3440993) (lf 7305757423382114566186) (lf 1286277)) (node (lf 1089971177395601554) (lf 1008900880973856812) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 1098995421161226388) (lf 9298276037806919712880) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 7852679219) (lf 1062977062656868415) (lf 7852679219) (lf 7852679219))) (node (node (lf 10537361555) (lf 1008898686447255592) (lf 945857082723811384) (lf 10537361555)) (node (lf 138001260044443) (lf 9150512897748741242926) (lf 138001260044443) (lf 138001260044443)) (node (lf 123709890928797) (lf 1004400584444756004) (lf 123709890928797) (lf 123709890928797)) (node (lf 113643491687329514818043960) (lf 1098986069003108360) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 1026913085091496068) (lf 7822176177757792567324) (lf 9003056051943247773766) (lf 1026913085091496068)) (node (lf 127008023060679) (lf 116560715481146) (lf 127008023060679) (lf 127008023060679)) (node (lf 15906676933) (lf 990896932791222314) (lf 15906676933) (lf 15906676933)) (node (lf 2023663) (lf 1098959680724205588) (lf 2023663) (lf 2023663)))) (node (node (node (lf 1597579) (lf 3277117) (lf 9002947946860493013028) (lf 1597579)) (node (lf 7315234853) (lf 9297996775047603634216) (lf 7315234853) (lf 7315234853)) (node (lf 63227757748243) (lf 1135026966287581274) (lf 63227757748243) (lf 63227757748243)) (node (lf 110016824881924623630630988) (lf 108864469663814) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 1204243) (lf 3178861) (lf 1062942977796276266) (lf 1204243)) (node (lf 31339638464533) (lf 1008916279237279788) (lf 31339638464533) (lf 31339638464533)) (node (lf 66526426882133) (lf 122608700391432) (lf 66526426882133) (lf 66526426882133)) (node (lf 66528306159669) (lf 828752495148040200) (lf 66528306159669) (lf 66528306159669))) (node (node (lf 10478164998020239958036) (lf 12215148598) (lf 891816086218522684) (lf 10478164998020239958036)) (node (lf 68723570745373) (lf 14227767348) (lf 68723570745373) (lf 68723570745373)) (node (lf 1843297) (lf 990896932388569124) (lf 1843297) (lf 1843297)) (node (lf 8255135803) (lf 129749620555784) (lf 8255135803) (lf 8255135803))) (node (node (lf 127005338427527) (lf 100066027552796) (lf 1062964968028831826) (lf 127005338427527)) (node (lf 1044949476249747652) (lf 13826064462) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 15638257831) (lf 945860937054306354) (lf 15638257831) (lf 15638257831)) (node (lf 3252619) (lf 9002758795676143108132) (lf 3252619) (lf 3252619)))) (node (node (node (lf 13221798021) (lf 3244363) (lf 6936777503711955402790) (lf 13221798021)) (node (lf 3154468903) (lf 1008916278968844328) (lf 3154468903) (lf 3154468903)) (node (lf 51133264076883) (lf 1008923970718318668) (lf 51133264076883) (lf 51133264076883)) (node (lf 1135039063399366828) (lf 1062972121162809418) (lf 1135039063399366828) (lf 1135039063399366828))) (node (node (lf 10182981059645083369476) (lf 3252619) (lf 9002893911361545863218) (lf 10182981059645083369476)) (node (lf 101717107957911) (lf 9150666019036560490540) (lf 101717107957911) (lf 101717107957911)) (node (lf 138003407790235) (lf 134155384815624) (lf 138003407790235) (lf 138003407790235)) (node (lf 139104933028053) (lf 1044926379994693640) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 86441664369572614215221262) (lf 15033172035) (lf 1098981670956761148) (lf 86441664369572614215221262)) (node (lf 1564847) (lf 116553870311476) (lf 1564847) (lf 1564847)) (node (lf 1892581) (lf 882810541465698342) (lf 1892581) (lf 1892581)) (node (lf 68727329366109) (lf 9002749779680795328532) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 57727112241161) (lf 963880281889751068) (lf 57727112241161) (lf 57727112241161)) (node (lf 8634058124478159274122) (lf 116562057658446) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 136905372803303) (lf 1004417078461595704) (lf 136905372803303) (lf 136905372803303)) (node (lf 3277077) (lf 7231925407792333471780) (lf 3277077) (lf 3277077)))) (node (node (node (lf 145138219294726) (lf 3359063) (lf 8117477210822571278374) (lf 145138219294726)) (node (lf 1369155862459154472) (lf 8265123222106065813544) (lf 1369155862459154472) (lf 1369155862459154472)) (node (lf 51132995510293) (lf 9150666037728258162766) (lf 51132995510293) (lf 51132995510293)) (node (lf 62129722695761) (lf 1098993770618060882) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 14429642899) (lf 3383707) (lf 9003074055346641010738) (lf 14429642899)) (node (lf 12416639145) (lf 8264979110216524578862) (lf 12416639145) (lf 12416639145)) (node (lf 53332555767885) (lf 1004418175557320724) (lf 53332555767885) (lf 53332555767885)) (node (lf 16577880279) (lf 909828284765110280) (lf 16577880279) (lf 16577880279))) (node (node (lf 1351843) (lf 119857706909772) (lf 8707809066472044118084) (lf 1351843)) (node (lf 11953940565910645915652) (lf 13423263798) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1876069) (lf 1062972118746890278) (lf 1876069) (lf 1876069)) (node (lf 139104664527037) (lf 846758099712180244) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 127554691580068) (lf 9298140883638609985564) (lf 127554691580068) (lf 127554691580068)) (node (lf 100949364644900102929465358) (lf 131956025983066) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 9150666052579048063176) (lf 1004413780195098684) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3227943) (lf 7674692301558441803812) (lf 3227943) (lf 3227943))))) (node (node (node (node (lf 286739) (lf 3424565) (lf 8707755005684329529380) (lf 286739)) (node (lf 8633913991695816810658) (lf 92364077432872) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 15101206735) (lf 981901280421822548) (lf 15101206735) (lf 15101206735)) (node (lf 9224444023324234301610) (lf 1004423676336767044) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 94568470102148) (lf 3539297) (lf 8117414162626811232298) (lf 94568470102148)) (node (lf 31339638579237) (lf 13423181868) (lf 31339638579237) (lf 31339638579237)) (node (lf 48934106587207) (lf 105014366601224) (lf 48934106587207) (lf 48934106587207)) (node (lf 16577896691) (lf 1099005865245966440) (lf 16577896691) (lf 16577896691))) (node (node (lf 12550627475) (lf 11543085091) (lf 1098979471933505592) (lf 12550627475)) (node (lf 9224227824150619963546) (lf 9298140893534214635566) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1008927827197329564) (lf 1004406082002976804) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 136905775554745) (lf 945866977925742600) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 30239724199943) (lf 7895981168451274506268) (lf 990902974870650954) (lf 30239724199943)) (node (lf 127007486173319) (lf 131953878499386) (lf 127007486173319) (lf 127007486173319)) (node (lf 15369543845) (lf 1062954526829281322) (lf 15369543845) (lf 15369543845)) (node (lf 1958079) (lf 9003056024455457079316) (lf 1958079) (lf 1958079)))) (node (node (node (lf 1089541) (lf 3195205) (lf 990882084149723172) (lf 1089541)) (node (lf 103915460059301) (lf 116559507521576) (lf 103915460059301) (lf 103915460059301)) (node (lf 133605092925651) (lf 1117024662405972080) (lf 133605092925651) (lf 133605092925651)) (node (lf 139104396091627) (lf 1044957722384859206) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 10134659219) (lf 3342701) (lf 828760193877082162) (lf 10134659219)) (node (lf 64325524299813) (lf 1008900880974053420) (lf 64325524299813) (lf 64325524299813)) (node (lf 1549304248486510676) (lf 122609103093768) (lf 1549304248486510676) (lf 1549304248486510676)) (node (lf 66528306044981) (lf 909817289648668680) (lf 66528306044981) (lf 66528306044981))) (node (node (lf 14832345243) (lf 1638563) (lf 7674755365147364638780) (lf 14832345243)) (node (lf 139100905906333) (lf 16107044916) (lf 139100905906333) (lf 139100905906333)) (node (lf 106390194929471084095537184) (lf 1062954526426628132) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 16980599003) (lf 1062977062656868360) (lf 16980599003) (lf 16980599003))) (node (node (lf 8486285992611741450374) (lf 9297996768450533867548) (lf 9003056058540317540434) (lf 8486285992611741450374)) (node (lf 1663051) (lf 15034024032) (lf 1663051) (lf 1663051)) (node (lf 16577781927) (lf 1004423675128807474) (lf 16577781927) (lf 16577781927)) (node (lf 3350935) (lf 7231889378995314442276) (lf 3350935) (lf 3350935)))) (node (node (node (lf 4765048839) (lf 3359055) (lf 8707691956389057855526) (lf 4765048839)) (node (lf 131403384971407) (lf 954855485617045544) (lf 131403384971407) (lf 131403384971407)) (node (lf 51132995625029) (lf 1080983764853276748) (lf 51132995625029) (lf 51132995625029)) (node (lf 16175194347) (lf 114362027802704) (lf 16175194347) (lf 16175194347))) (node (node (lf 14295408787) (lf 3449251) (lf 8707773027779420438578) (lf 14295408787)) (node (lf 135801968418983) (lf 11677368366) (lf 135801968418983) (lf 135801968418983)) (node (lf 9224371956933029609626) (lf 1004393986301149204) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 1135043461982863572) (lf 936842186350477320) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 1826971) (lf 16643981347) (lf 8707908141265799938108) (lf 1826971)) (node (lf 614467) (lf 138546787221556) (lf 614467) (lf 614467)) (node (lf 1876131) (lf 909832139229970470) (lf 1876131) (lf 1876131)) (node (lf 114852675792889672658419804) (lf 9002776801278559600660) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 31338833158153) (lf 1135017067730141212) (lf 31338833158153) (lf 31338833158153)) (node (lf 51132458688581) (lf 117661971955796) (lf 51132458688581) (lf 51132458688581)) (node (lf 136904835915945) (lf 101161445818424) (lf 136904835915945) (lf 136904835915945)) (node (lf 3391773) (lf 8117369123332002562084) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1171595) (lf 3490135) (lf 990883183661350950) (lf 1171595)) (node (lf 63225610018867) (lf 9298167911833444024360) (lf 63225610018867) (lf 63225610018867)) (node (lf 134705007206611) (lf 9150566961834990714964) (lf 134705007206611) (lf 134705007206611)) (node (lf 111225898279995991999184976) (lf 127556167467096) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 12416376981) (lf 756694358065217564) (lf 8560136028093227171896) (lf 12416376981)) (node (lf 136351858475176) (lf 113261375242286) (lf 136351858475176) (lf 136351858475176)) (node (lf 53332555702301) (lf 1004423673115541524) (lf 53332555702301) (lf 53332555702301)) (node (lf 16577650871) (lf 1062950674377408520) (lf 16577650871) (lf 16577650871))) (node (node (lf 1351717) (lf 138546787221539) (lf 1062957271447437380) (lf 1351717)) (node (lf 125907571875973) (lf 117659958689846) (lf 125907571875973) (lf 125907571875973)) (node (lf 7047258149) (lf 860288695306485802) (lf 7047258149) (lf 7047258149)) (node (lf 1139548161054703804) (lf 7748515297854340235284) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 1400875) (lf 900814494748737576) (lf 1400875) (lf 1400875)) (node (lf 131405666967751) (lf 136354475212896) (lf 131405666967751) (lf 131405666967751)) (node (lf 9150666052579047833768) (lf 122608163684412) (lf 9150666052579047833768) (lf 9150666052579047833768)) (node (lf 3195179) (lf 8560136017098110894116) (lf 3195179) (lf 3195179))))) (node (node (node (node (lf 1335429) (lf 3473719) (lf 8560199067492894195748) (lf 1335429)) (node (lf 1417261) (lf 1008898681950601256) (lf 1417261) (lf 1417261)) (node (lf 16174948553) (lf 1135023667752697940) (lf 16174948553) (lf 16174948553)) (node (lf 68726792478797) (lf 1062972120760156228) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 1433743) (lf 3260771) (lf 7674728333653995716650) (lf 1433743)) (node (lf 33538661834773) (lf 117659287601196) (lf 33538661834773) (lf 33538661834773)) (node (lf 103367511432038939215052822) (lf 105014769303560) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 16577880275) (lf 738671705165299720) (lf 16577880275) (lf 16577880275))) (node (node (lf 14698373275) (lf 1080958479508570156) (lf 7305793462074738245692) (lf 14698373275)) (node (lf 33539064504349) (lf 12214255668) (lf 33539064504349) (lf 33539064504349)) (node (lf 794719) (lf 1004411579561197604) (lf 794719) (lf 794719)) (node (lf 1121531563521933496) (lf 1044949469739221000) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 88859811084653856798556166) (lf 109961632186396) (lf 945870276863344720) (lf 88859811084653856798556166)) (node (lf 8486430125394151096454) (lf 954873084648259642) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7986815079) (lf 860288695843356722) (lf 7986815079) (lf 7986815079)) (node (lf 8658067569) (lf 6936723459416915230756) (lf 8658067569) (lf 8658067569)))) (node (node (node (lf 2483200005) (lf 3342661) (lf 8560280132286187012132) (lf 2483200005)) (node (lf 130304812884139) (lf 131952670539816) (lf 130304812884139) (lf 130304812884139)) (node (lf 133605092909203) (lf 1080977167783411788) (lf 133605092909203) (lf 133605092909203)) (node (lf 132507057823917) (lf 1099000917913403462) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 12013723795) (lf 3457393) (lf 8117414167024857743410) (lf 12013723795)) (node (lf 93091568025198314593337364) (lf 8265096202707324796972) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 104576584825608357357961242) (lf 14965997576) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 112434676557187077582258228) (lf 1044925280483049480) (lf 112434676557187077582258228) (lf 112434676557187077582258228))) (node (node (lf 14832607389) (lf 13825761358) (lf 9002920938456868274236) (lf 14832607389)) (node (lf 1135011022429847708) (lf 113263120072756) (lf 1135011022429847708) (lf 1135011022429847708)) (node (lf 123709958095056) (lf 860280998456541222) (lf 123709958095056) (lf 123709958095056)) (node (lf 16846250203) (lf 6567779561946705330196) (lf 16846250203) (lf 16846250203))) (node (node (lf 2751782949) (lf 117658213859356) (lf 1062977062656868440) (lf 2751782949)) (node (lf 58829979623499) (lf 13825065036) (lf 58829979623499) (lf 58829979623499)) (node (lf 62129454243881) (lf 1062972119552196658) (lf 62129454243881) (lf 62129454243881)) (node (lf 3211529) (lf 7748398213060121411620) (lf 3211529) (lf 3211529)))) (node (node (node (lf 11208417415) (lf 3490127) (lf 8117414160427787976742) (lf 11208417415)) (node (lf 1071961176664260750) (lf 8855364989270316662824) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 64327135158293) (lf 1135030259721961548) (lf 64327135158293) (lf 64327135158293)) (node (lf 16040943823) (lf 1062972121565462608) (lf 16040943823) (lf 16040943823))) (node (node (lf 954848892909928580) (lf 3219847) (lf 990889780731117618) (lf 954848892909928580)) (node (lf 9076653869361651826838) (lf 1080959575597154350) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 53332555817037) (lf 860290892853379092) (lf 53332555817037) (lf 53332555817037)) (node (lf 2023543) (lf 891810587452260360) (lf 2023543) (lf 2023543))) (node (node (lf 1564815) (lf 16912769148) (lf 8117477227315245695044) (lf 1564815)) (node (lf 1663171) (lf 963886874261880884) (lf 1663171) (lf 1663171)) (node (lf 1892515) (lf 1004418176765280294) (lf 1892515) (lf 1892515)) (node (lf 114852675792886373586534460) (lf 801722103438393364) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 7046897705) (lf 1008892084881031196) (lf 7046897705) (lf 7046897705)) (node (lf 59928820162629) (lf 136353669906516) (lf 59928820162629) (lf 59928820162629)) (node (lf 132506789388457) (lf 1062954527768805432) (lf 132506789388457) (lf 132506789388457)) (node (lf 3178789) (lf 6936804524210208047140) (lf 3178789) (lf 3178789)))) (node (node (node (lf 11476787339) (lf 3342681) (lf 9003074048749571244070) (lf 11476787339)) (node (lf 63225878437907) (lf 95669054717996) (lf 63225878437907) (lf 63225878437907)) (node (lf 134704470319253) (lf 9150566962934502342742) (lf 134704470319253) (lf 134704470319253)) (node (lf 132507057856721) (lf 134153237332056) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 1507478) (lf 1008895937198424092) (lf 8560172056890246201400) (lf 1507478)) (node (lf 94905178124558541550665754) (lf 123156980039726) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 68725718491165) (lf 1062972117538930708) (lf 68725718491165) (lf 68725718491165)) (node (lf 70926621122665) (lf 990895278289027080) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 88255274378863047984037892) (lf 1080983768276009050) (lf 9003056050843736145988) (lf 88255274378863047984037892)) (node (lf 8412670170696942895236) (lf 136351656640566) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7852564549) (lf 1004410480452206634) (lf 7852564549) (lf 7852564549)) (node (lf 1056891) (lf 9002902902068126203924) (lf 1056891) (lf 1056891))) (node (node (lf 90067113590792198824411146) (lf 8855211866882985787432) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 8781650092566125265038) (lf 138555109113976) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 7315742763) (lf 1044957721713770556) (lf 7315742763) (lf 7315742763)) (node (lf 3326251) (lf 7453367401470543560740) (lf 3326251) (lf 3326251)))))) (node (node (node (node (node (lf 90117) (lf 3309873) (lf 8560172045895129923620) (lf 90117)) (node (lf 102816082665643) (lf 900815594260381736) (lf 102816082665643) (lf 102816082665643)) (node (lf 62128917192783) (lf 123158724870220) (lf 62128917192783) (lf 62128917192783)) (node (lf 15906726091) (lf 891820491177246788) (lf 15906726091) (lf 15906726091))) (node (node (lf 1286283) (lf 3318163) (lf 8560118005998136262698) (lf 1286283)) (node (lf 133603213598867) (lf 954857684640104492) (lf 133603213598867) (lf 133603213598867)) (node (lf 1098999269653364932) (lf 9298239996915272777818) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 132506990739664) (lf 1062972122370768988) (lf 132506990739664) (lf 132506990739664))) (node (node (lf 3959644179) (lf 109962438402088) (lf 936849883469054008) (lf 3959644179)) (node (lf 138001394393243) (lf 1080973873409556526) (lf 138001394393243) (lf 138001394393243)) (node (lf 121510733455517) (lf 860280998322323492) (lf 121510733455517) (lf 121510733455517)) (node (lf 66527500640313) (lf 107758045659144) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 774711505958748292) (lf 92369446043676) (lf 990900775847395398) (lf 774711505958748292)) (node (lf 12027736546106338197510) (lf 13423296570) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 15638241477) (lf 1004418177033715754) (lf 15638241477) (lf 15638241477)) (node (lf 2056431) (lf 8117513229723985657876) (lf 2056431) (lf 2056431)))) (node (node (node (lf 1597575) (lf 3440955) (lf 8117504231320823922724) (lf 1597575)) (node (lf 59926403964965) (lf 900822191330246696) (lf 59926403964965) (lf 59926403964965)) (node (lf 47834460741651) (lf 1008926176720978010) (lf 47834460741651) (lf 47834460741651)) (node (lf 68727060930605) (lf 1004417079401119814) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 13892968591) (lf 3260777) (lf 8117477213021594533930) (lf 13892968591)) (node (lf 33538930286629) (lf 138550008840236) (lf 33538930286629) (lf 33538930286629)) (node (lf 1108007568553853078) (lf 105015977410568) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 9224480056519836713138) (lf 747687700647411720) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 85837127663781805736280084) (lf 116559171977268) (lf 8560172059089269456956) (lf 85837127663781805736280084)) (node (lf 33538661785629) (lf 1638452) (lf 33538661785629) (lf 33538661785629)) (node (lf 1827035) (lf 1004418176631062564) (lf 1827035) (lf 1827035)) (node (lf 8389615707) (lf 1098993765584617480) (lf 8389615707) (lf 8389615707))) (node (node (lf 100616656707719) (lf 1008892084880834588) (lf 1098992666073038928) (lf 100616656707719)) (node (lf 128107132035271) (lf 9298140900131284402234) (lf 128107132035271) (lf 128107132035271)) (node (lf 16040927463) (lf 891817741525762098) (lf 16040927463) (lf 16040927463)) (node (lf 3162371) (lf 8117315080136474017828) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1613957) (lf 3342663) (lf 9003074047650059616292) (lf 1613957)) (node (lf 15906349229) (lf 954873083440300072) (lf 15906349229) (lf 15906349229)) (node (lf 8929206032956583854226) (lf 1117009263874179148) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 1080994218402152620) (lf 1004423676739420234) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 1220629) (lf 3277173) (lf 882803389405626418) (lf 1220629)) (node (lf 93696104730989123407855638) (lf 8855446056262632734764) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 138003407855819) (lf 129755190755336) (lf 138003407855819) (lf 138003407855819)) (node (lf 136905641320661) (lf 882796790993436680) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 221207) (lf 14631067738) (lf 9002956967253887303740) (lf 221207)) (node (lf 516143) (lf 131954818023476) (lf 516143) (lf 516143)) (node (lf 942183) (lf 1004403883113906214) (lf 942183) (lf 942183)) (node (lf 68727732084845) (lf 738671708655091732) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 2751782921) (lf 138548935098396) (lf 2751782921) (lf 2751782921)) (node (lf 981897982089117834) (lf 16107044940) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 13282160193960349040680) (lf 882810542673657912) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3178773) (lf 9002776810074652622884) (lf 3178773) (lf 3178773)))) (node (node (node (lf 145136138895364) (lf 3277139) (lf 882796792335859750) (lf 145136138895364)) (node (lf 7583686697) (lf 8043744278822639026216) (lf 7583686697) (lf 7583686697)) (node (lf 48933972254741) (lf 8265105228598277226574) (lf 48933972254741) (lf 48933972254741)) (node (lf 8855513644349823500462) (lf 1044957723190165586) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 1499287) (lf 3506557) (lf 9003001997752602951730) (lf 1499287)) (node (lf 66524279136297) (lf 8855256906177794457646) (lf 66524279136297) (lf 66524279136297)) (node (lf 68725718605901) (lf 1004411578487455764) (lf 68725718605901) (lf 68725718605901)) (node (lf 16712130791) (lf 1044932977064558600) (lf 16712130791) (lf 16712130791))) (node (node (lf 319523) (lf 136352864600099) (lf 9002947964452679057476) (lf 319523)) (node (lf 11953940565911115702338) (lf 1008926169741606964) (lf 11953940565911115702338) (lf 11953940565911115702338)) (node (lf 1990819) (lf 1044940128051331110) (lf 1990819) (lf 1990819)) (node (lf 139105067180221) (lf 828743701202665492) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 128105521160357) (lf 9298113862040845713436) (lf 128105521160357) (lf 128105521160357)) (node (lf 1695823) (lf 136353804124246) (lf 1695823) (lf 1695823)) (node (lf 136905372803241) (lf 1004410481660166204) (lf 136905372803241) (lf 136905372803241)) (node (lf 3326245) (lf 7231970443788607258660) (lf 3326245) (lf 3326245))))) (node (node (node (node (lf 90119) (lf 3309875) (lf 891802892078989348) (lf 90119)) (node (lf 102816082649227) (lf 837761893560385576) (lf 102816082649227) (lf 102816082649227)) (node (lf 132505178595529) (lf 963883583377424462) (lf 132505178595529) (lf 132505178595529)) (node (lf 16846250187) (lf 945863686705791044) (lf 16846250187) (lf 16846250187))) (node (node (lf 1417349) (lf 3473761) (lf 7453331375972059414570) (lf 1417349)) (node (lf 1089973376418857106) (lf 1080958476085526572) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 9003002017000365523092) (lf 14965997631) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 8255332435) (lf 1062977068226936936) (lf 8255332435) (lf 8255332435))) (node (node (lf 10537361547) (lf 1080956280485314600) (lf 990893079266000952) (lf 10537361547)) (node (lf 7010609527555859234970) (lf 8043735274921919152174) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 139103322218653) (lf 860288694903832612) (lf 139103322218653) (lf 139103322218653)) (node (lf 113643749955258445145505848) (lf 108857557303304) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 1026915284114751620) (lf 8264898035527627112476) (lf 936859779073704010) (lf 1026915284114751620)) (node (lf 118210990497927) (lf 117660227125306) (lf 118210990497927) (lf 118210990497927)) (node (lf 15906676901) (lf 1004423674591936554) (lf 15906676901) (lf 15906676901)) (node (lf 2023647) (lf 8707854076080038838292) (lf 2023647) (lf 2023647)))) (node (node (node (lf 1335443) (lf 3350935) (lf 8560235096289913225252) (lf 1335443)) (node (lf 7315365933) (lf 13423149096) (lf 7315365933) (lf 7315365933)) (node (lf 102158438002440724053245970) (lf 1080987069293920352) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 110016824881924623630630956) (lf 122608834773062) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 3422724115) (lf 3195245) (lf 8707908131370195288106) (lf 3422724115)) (node (lf 64325255864357) (lf 1080973873275338796) (lf 64325255864357) (lf 64325255864357)) (node (lf 66526963769431) (lf 108864469516296) (lf 66526963769431) (lf 66526963769431)) (node (lf 68727329415221) (lf 846766893925957640) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 10537361557) (lf 13087719478) (lf 8117459208518689669180) (lf 10537361557)) (node (lf 95509714816837451367415836) (lf 14362001460) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 53332555800657) (lf 1004423674189283364) (lf 53332555800657) (lf 53332555800657)) (node (lf 114248065300118170422165562) (lf 134148203937800) (lf 114248065300118170422165562) (lf 114248065300118170422165562))) (node (node (lf 127005875298439) (lf 900819991501651996) (lf 1098993765584666706) (lf 127005875298439)) (node (lf 127556839325892) (lf 14228717652) (lf 127556839325892) (lf 127556839325892)) (node (lf 16040911047) (lf 105015306551346) (lf 16040911047) (lf 16040911047)) (node (lf 3285391) (lf 6567806592340562624548) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1105927) (lf 3375437) (lf 8707664934791293583398) (lf 1105927)) (node (lf 91277957943849737030778894) (lf 1080973873006903336) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 48933972369477) (lf 1080981565829988428) (lf 48933972369477) (lf 48933972369477)) (node (lf 1957999) (lf 1098989372571549770) (lf 1957999) (lf 1957999))) (node (node (lf 83418980840616371454885892) (lf 3375481) (lf 8117459203021131530290) (lf 83418980840616371454885892)) (node (lf 101717107859607) (lf 9298239971626505338924) (lf 101717107859607) (lf 101717107859607)) (node (lf 9224371956933029675210) (lf 860277698713649172) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 136905641205973) (lf 1062940778772611080) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 1269911) (lf 15033983072) (lf 8560280145480326545468) (lf 1269911)) (node (lf 1597507) (lf 119852807847988) (lf 1597507) (lf 1597507)) (node (lf 1925349) (lf 1004410480183771174) (lf 1925349) (lf 1925349)) (node (lf 68727329366077) (lf 8707610881700160389140) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 3825541157) (lf 1008916278163537948) (lf 3825541157) (lf 3825541157)) (node (lf 44535388921925) (lf 123159127523406) (lf 44535388921925) (lf 44535388921925)) (node (lf 132506789404873) (lf 1004418177973239864) (lf 132506789404873) (lf 132506789404873)) (node (lf 3293461) (lf 7305712384087305895972) (lf 3293461) (lf 3293461)))) (node (node (node (lf 145138219294724) (lf 3408215) (lf 8707773021182350671910) (lf 145138219294724)) (node (lf 167133283991592) (lf 9150566937645734903848) (lf 167133283991592) (lf 167133283991592)) (node (lf 64327672045589) (lf 9298276019115222040654) (lf 64327672045589) (lf 64327672045589)) (node (lf 7584194665) (lf 1099000918718709842) (lf 7584194665) (lf 7584194665))) (node (node (lf 12282159239) (lf 3473791) (lf 7231970454783723536440) (lf 12282159239)) (node (lf 136901614297257) (lf 8855274920576303972398) (lf 136901614297257) (lf 136901614297257)) (node (lf 68725987057749) (lf 105013293285396) (lf 68725987057749) (lf 68725987057749)) (node (lf 16577880247) (lf 101160975794184) (lf 16577880247) (lf 16577880247))) (node (node (lf 1368227) (lf 123156241842252) (lf 9002956971651933814852) (lf 1368227)) (node (lf 97926681115943859833552900) (lf 12214435894) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7315726437) (lf 1098983323579875366) (lf 7315726437) (lf 7315726437)) (node (lf 139104664395965) (lf 8117414150532183326740) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 1044936279962468516) (lf 9298167905236374257692) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 100949364644900102929432590) (lf 136354072559706) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 9150666052579048063144) (lf 945860937725395004) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3309863) (lf 7748479277853414228004) (lf 3309863) (lf 3309863))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3359031) (lf 9002902910864219226148) (lf 77978150488493595035746308)) (node (lf 8633859947400709554314) (lf 927833887449972776) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 16174948559) (lf 1008922878186094676) (lf 16174948559) (lf 16174948559)) (node (lf 1941613) (lf 1044942878508122180) (lf 1941613) (lf 1941613))) (node (node (lf 5301985295) (lf 3162467) (lf 8560136020396645777450) (lf 5301985295)) (node (lf 31339638579221) (lf 11543347244) (lf 31339638579221) (lf 31339638579221)) (node (lf 47834326425623) (lf 122606552645640) (lf 47834326425623) (lf 47834326425623)) (node (lf 16846332147) (lf 1099005867393450088) (lf 16846332147) (lf 16846332147))) (node (node (lf 14698111123) (lf 11544059948) (lf 8707908139066776682552) (lf 14698111123)) (node (lf 9224227823600260169882) (lf 8855446057362144362542) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 9298167940976811344028) (lf 882810541331480612) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 136905775456441) (lf 1062960569982205960) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 56628540203047) (lf 8264916049926136627228) (lf 1062960569982320714) (lf 56628540203047)) (node (lf 127008023044231) (lf 136351925076026) (lf 127008023044231) (lf 127008023044231)) (node (lf 9003074085041038983332) (lf 1062972119015325738) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 1827007) (lf 9003074038853966594068) (lf 1827007) (lf 1827007)))) (node (node (node (lf 1409359877) (lf 3227973) (lf 1044925280483475492) (lf 1409359877)) (node (lf 11611234469) (lf 117659019165736) (lf 11611234469) (lf 11611234469)) (node (lf 133605361361107) (lf 1135039060915486832) (lf 133605361361107) (lf 133605361361107)) (node (lf 132507057873069) (lf 1062958376529264710) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 10403094675) (lf 3285391) (lf 9002839868166017318962) (lf 10403094675)) (node (lf 64325524299797) (lf 1080958476085723180) (lf 64325524299797) (lf 64325524299797)) (node (lf 1549304248956297300) (lf 115461539381256) (lf 1549304248956297300) (lf 1549304248956297300)) (node (lf 66528305913909) (lf 936838887815544840) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 12684861589) (lf 1638595) (lf 8117477222917199183932) (lf 12684861589)) (node (lf 103916332482716) (lf 16643981364) (lf 103916332482716) (lf 103916332482716)) (node (lf 106390194929471084095471648) (lf 1062972118612672548) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 16980598971) (lf 1099005860212703240) (lf 16980598971) (lf 16980598971))) (node (node (lf 8486322021408760414342) (lf 13423050780) (lf 9003074072938827055186) (lf 8486322021408760414342)) (node (lf 50033081294923) (lf 16107765872) (lf 50033081294923) (lf 50033081294923)) (node (lf 15503777959) (lf 1044940128856637490) (lf 15503777959) (lf 15503777959)) (node (lf 3383707) (lf 7305676355290286866468) (lf 3383707) (lf 3383707)))) (node (node (node (lf 79187223900077411688054791) (lf 3408207) (lf 7231970444888118886438) (lf 79187223900077411688054791)) (node (lf 131403384938639) (lf 981877083783921704) (lf 131403384938639) (lf 131403384938639)) (node (lf 64327672045651) (lf 1117012562409111628) (lf 64327672045651) (lf 64327672045651)) (node (lf 16175194343) (lf 122609505861712) (lf 16175194343) (lf 16175194343))) (node (node (lf 10537312389) (lf 3473785) (lf 936846584934170674) (lf 10537312389)) (node (lf 7010591510958326464662) (lf 95662612316206) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 9224371956382669815962) (lf 860280997248581652) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 1117027414004498644) (lf 93464394285064) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 1237135) (lf 16644333688) (lf 9003056046445689634876) (lf 1237135)) (node (lf 680003) (lf 981897974504865844) (lf 680003) (lf 680003)) (node (lf 1925351) (lf 1004413778718703654) (lf 1925351) (lf 1925351)) (node (lf 114852675792889672658419772) (lf 6936777493816350752788) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 57728185999397) (lf 954848888547278876) (lf 57728185999397) (lf 57728185999397)) (node (lf 59928551710789) (lf 119860995244116) (lf 59928551710789) (lf 59928551710789)) (node (lf 128108608430249) (lf 122607895248952) (lf 128108608430249) (lf 128108608430249)) (node (lf 3440925) (lf 8560090981101837107236) (lf 3440925) (lf 3440925)))) (node (node (node (lf 1269899) (lf 3211609) (lf 8560280133385698639910) (lf 1269899)) (node (lf 63225878454323) (lf 9150666016837537234984) (lf 63225878454323) (lf 63225878454323)) (node (lf 121510330785941) (lf 9298140914424935563348) (lf 121510330785941) (lf 121510330785941)) (node (lf 132507192107241) (lf 127558314950744) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 12349259924) (lf 89620667072540) (lf 8707709980683172020280) (lf 12349259924)) (node (lf 1531963) (lf 116559910174766) (lf 1531963) (lf 1531963)) (node (lf 68725987057693) (lf 1044940126843371540) (lf 68725987057693) (lf 68725987057693)) (node (lf 9150697582724241866934) (lf 882808885621522440) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 29140078370853) (lf 138546787221571) (lf 1098986069003272260) (lf 29140078370853)) (node (lf 1026937276696404162) (lf 119858981978166) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 7852630117) (lf 860290894329774122) (lf 7852630117) (lf 7852630117)) (node (lf 1139548161054572732) (lf 882786896731209748) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 32438747504683) (lf 7822194198753371848744) (lf 32438747504683) (lf 32438747504683)) (node (lf 8781650092566125297862) (lf 138553498501216) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 9150666052578913616040) (lf 990896933999181884) (lf 9150666052578913616040) (lf 9150666052578913616040)) (node (lf 3244331) (lf 8707709969688055742500) (lf 3244331) (lf 3244331))))) (node (node (node (node (lf 1597573) (lf 3506487) (lf 8707773020082839044132) (lf 1597573)) (node (lf 3020251173) (lf 1080956277062271016) (lf 3020251173) (lf 3020251173)) (node (lf 16175079633) (lf 981902379933450326) (lf 16175079633) (lf 16175079633)) (node (lf 68726792478765) (lf 1098986074036666436) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 1695887) (lf 3309923) (lf 8560172049193664806954) (lf 1695887)) (node (lf 64325524299827) (lf 119858310889516) (lf 64325524299827) (lf 64325524299827)) (node (lf 118211661586583) (lf 122606955347976) (lf 118211661586583) (lf 118211661586583)) (node (lf 16577880243) (lf 801722100888010760) (lf 16577880243) (lf 16577880243))) (node (node (lf 8043618171440365453450) (lf 11678277678) (lf 7453367414664683094076) (lf 8043618171440365453450)) (node (lf 68723570860085) (lf 1135007169977434164) (lf 68723570860085) (lf 68723570860085)) (node (lf 778331) (lf 909832139095752740) (lf 778331) (lf 778331)) (node (lf 136905708437688) (lf 1062963868517138440) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 88859811120682653817520134) (lf 85767007666204) (lf 8117513262709334491216) (lf 88859811120682653817520134)) (node (lf 8486466154191170060422) (lf 1080973874214862906) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7047274567) (lf 860290894866645042) (lf 7047274567) (lf 7047274567)) (node (lf 8658067553) (lf 7231871364596804927524) (lf 8658067553) (lf 8658067553)))) (node (node (node (lf 4630683653) (lf 3162439) (lf 8707854084876131860516) (lf 4630683653)) (node (lf 15906218155) (lf 136350717116456) (lf 15906218155) (lf 15906218155)) (node (lf 133605361344659) (lf 963886874261880908) (lf 133605361344659) (lf 133605361344659)) (node (lf 139104396091565) (lf 1004417079669555274) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 14161207443) (lf 3482023) (lf 8707709977384637136946) (lf 14161207443)) (node (lf 93091568025198314593222676) (lf 9150539918246993887276) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 104576584825608357357895706) (lf 120959097602056) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 112434528969722038816768052) (lf 1062939679260966920) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 990895282651873428) (lf 13826023502) (lf 8117504244514963456060) (lf 990895282651873428)) (node (lf 1135011022429847708) (lf 116561655005236) (lf 1135011022429847708) (lf 1135011022429847708)) (node (lf 15101313232) (lf 1004396186532397094) (lf 15101313232) (lf 15101313232)) (node (lf 16846250171) (lf 6789140490831622602772) (lf 16846250171) (lf 16846250171))) (node (node (lf 31338833174565) (lf 119857237147676) (lf 1099008059235991640) (lf 31338833174565)) (node (lf 99740291179273090748661770) (lf 14227767372) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 66528037642341) (lf 1098983324385181746) (lf 66528037642341) (lf 66528037642341)) (node (lf 3227913) (lf 765702102512386084) (lf 3227913) (lf 3227913)))) (node (node (node (lf 13355901063) (lf 3211601) (lf 8560136018197622521894) (lf 13355901063)) (node (lf 1071961176664227982) (lf 7896161319033439420456) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 51133264076869) (lf 1117024657037197388) (lf 51133264076869) (lf 51133264076869)) (node (lf 16040943791) (lf 115461539430482) (lf 16040943791) (lf 16040943791))) (node (node (lf 1237015) (lf 3277179) (lf 1062947375842787378) (lf 1237015)) (node (lf 9076653868811560468630) (lf 1135002771930906670) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 68725987057755) (lf 1004406080929234964) (lf 68725987057755) (lf 68725987057755)) (node (lf 8121147479) (lf 909824986230177800) (lf 8121147479) (lf 8121147479))) (node (node (lf 1826959) (lf 16913031292) (lf 8707773037675025088580) (lf 1826959)) (node (lf 1728707) (lf 981901273039798324) (lf 1728707) (lf 1728707)) (node (lf 1990891) (lf 105014501244966) (lf 1990891) (lf 1990891)) (node (lf 139105067245805) (lf 8560090972305744085012) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 7046766601) (lf 1134992876326453276) (lf 7046766601) (lf 7046766601)) (node (lf 59929625501773) (lf 138552693194836) (lf 59929625501773) (lf 59929625501773)) (node (lf 136904835899593) (lf 1062972119954849848) (lf 136904835899593) (lf 136904835899593)) (node (lf 3195173) (lf 828752497295687716) (lf 3195173) (lf 3195173)))) (node (node (node (lf 13624270987) (lf 3359067) (lf 6936777505910978658346) (lf 13624270987)) (node (lf 92487031301390908245950482) (lf 819749693805723692) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 134705007206597) (lf 9298140915524447191126) (lf 134705007206597) (lf 134705007206597)) (node (lf 1085498367919587536) (lf 134155384815704) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 1507476) (lf 1080953531236483100) (lf 891813887195267128) (lf 1507476)) (node (lf 103916399648939) (lf 131953073193006) (lf 103916399648939) (lf 103916399648939)) (node (lf 123709890978005) (lf 1098983322371915796) (lf 123709890978005) (lf 123709890978005)) (node (lf 70926621122649) (lf 1044938474622779400) (lf 70926621122649) (lf 70926621122649))) (node (node (lf 88255274414891845003001860) (lf 1080987066810892384) (lf 9003074065242245660740) (lf 88255274414891845003001860)) (node (lf 1026937276495052932) (lf 138550679928886) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 7852564517) (lf 891817740988891178) (lf 7852564517) (lf 7852564517)) (node (lf 1056887) (lf 8560199058696801173524) (lf 1056887) (lf 1056887))) (node (node (lf 90068884532267570048622626) (lf 9150359772062875484200) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 8781650092016033906830) (lf 113263120072780) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 8255266891) (lf 1062954528037240892) (lf 8255266891) (lf 8255266891)) (node (lf 3391789) (lf 7674728330355460833316) (lf 3391789) (lf 3391789)))))) (node (node (node (node (node (lf 155653) (lf 3162419) (lf 8707745998485074772004) (lf 155653)) (node (lf 96218878664843) (lf 783718699239850024) (lf 96218878664843) (lf 96218878664843)) (node (lf 62128917192781) (lf 131954818023500) (lf 62128917192781) (lf 62128917192781)) (node (lf 15906726059) (lf 1004411581708681284) (lf 15906726059) (lf 15906726059))) (node (node (lf 1417355) (lf 3375457) (lf 8707691958588081111082) (lf 1417355)) (node (lf 837769598262853778) (lf 963864884029063212) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 990909030104334484) (lf 9298276025712291807322) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 1990771) (lf 1098999268176199772) (lf 1990771) (lf 1990771))) (node (node (lf 3959644171) (lf 92369916100648) (lf 8560226100085774745656) (lf 3959644171)) (node (lf 102816351084699) (lf 1135017068938100782) (lf 102816351084699) (lf 102816351084699)) (node (lf 139103053766813) (lf 1004396186398179364) (lf 139103053766813) (lf 139103053766813)) (node (lf 113643749955258445950943288) (lf 990899676335603720) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 1026915284316102818) (lf 900812294920142876) (lf 1062958370959065158) (lf 1026915284316102818)) (node (lf 12027736550504384708614) (lf 12482871354) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 15638241445) (lf 105014769680426) (lf 15638241445) (lf 15638241445)) (node (lf 2056415) (lf 9002956945263654748180) (lf 2056415) (lf 2056415)))) (node (node (node (lf 1204363) (lf 3506491) (lf 8560226089090658467876) (lf 1204363)) (node (lf 59927477723179) (lf 7822257249148155150376) (lf 59927477723179) (lf 59927477723179)) (node (lf 63228026216531) (lf 1080983770759037018) (lf 63228026216531) (lf 63228026216531)) (node (lf 62129722466349) (lf 945864786217418822) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 1712271) (lf 3309929) (lf 8707773023381373927466) (lf 1712271)) (node (lf 33538930286613) (lf 954873083708735532) (lf 33538930286613) (lf 33538930286613)) (node (lf 9076798001593970114710) (lf 122608163454984) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2007157) (lf 765702099425329160) (lf 2007157) (lf 2007157))) (node (node (lf 10478164998020239958042) (lf 117658683621428) (lf 8707746011679214305340) (lf 10478164998020239958042)) (node (lf 68723570810925) (lf 622644) (lf 68723570810925) (lf 68723570810925)) (node (lf 1827031) (lf 105014367027236) (lf 1827031) (lf 1827031)) (node (lf 8389615675) (lf 120952453791752) (lf 8389615675) (lf 8389615675))) (node (node (lf 127004935774343) (lf 1080949679992504348) (lf 9003074071839315427408) (lf 127004935774343)) (node (lf 128107132035269) (lf 9298167921729048674362) (lf 128107132035269) (lf 128107132035269)) (node (lf 16577798375) (lf 1004411580500721714) (lf 16577798375) (lf 16577798375)) (node (lf 3187075) (lf 8560036937906308562980) (lf 3187075) (lf 3187075)))) (node (node (node (lf 11074183301) (lf 3162443) (lf 6936741474914936373286) (lf 11074183301)) (node (lf 1062952877763674276) (lf 963880282695057448) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 8929206034056095482002) (lf 1135023662652096588) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 1135039063399415980) (lf 1044957722653294666) (lf 1135039063399415980) (lf 1135039063399415980))) (node (node (lf 46732801187861) (lf 3309941) (lf 8117450195821876772914) (lf 46732801187861)) (node (lf 93696104730989123407757334) (lf 9150593961442522431532) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 120410684874907) (lf 129757338238984) (lf 120410684874907) (lf 120410684874907)) (node (lf 139104664576213) (lf 91265370996744) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 221199) (lf 14631329882) (lf 1044938474623008828) (lf 221199)) (node (lf 1564859) (lf 138551887888436) (lf 1564859) (lf 1564859)) (node (lf 843843) (lf 860290894061338662) (lf 843843) (lf 843843)) (node (lf 68727732084797) (lf 8560027921910960783380) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 7046766631) (lf 109961632383004) (lf 7046766631) (lf 7046766631)) (node (lf 1053955576127045770) (lf 16643981388) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 13282196222757368004648) (lf 1004411580903374904) (lf 13282196222757368004648) (lf 13282196222757368004648)) (node (lf 3195157) (lf 6789203550022498926628) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1188972292462395396) (lf 3293523) (lf 8707745999584586399782) (lf 1188972292462395396)) (node (lf 7583670313) (lf 8265105207707556298792) (lf 7583670313) (lf 7583670313)) (node (lf 64327403610133) (lf 8855401038958056620110) (lf 64327403610133) (lf 64327403610133)) (node (lf 1974385) (lf 1062964973599031378) (lf 1974385) (lf 1974385))) (node (node (lf 1761431) (lf 3539325) (lf 8707908135768241799218) (lf 1761431)) (node (lf 66524279119913) (lf 102266258800686) (lf 66524279119913) (lf 66524279119913)) (node (lf 51133398229021) (lf 1004413777510744084) (lf 51133398229021) (lf 51133398229021)) (node (lf 16712130775) (lf 1062947375842476040) (lf 16712130775) (lf 16712130775))) (node (node (lf 352291) (lf 136352864952440) (lf 945863679793578052) (lf 352291)) (node (lf 11953868503918561476612) (lf 1080987063388209204) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 1597603) (lf 1044957720237375526) (lf 1597603) (lf 1597603)) (node (lf 139105067049149) (lf 9002839851673342902292) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 101166412513444) (lf 8043744272225569259548) (lf 101166412513444) (lf 101166412513444)) (node (lf 44535523139655) (lf 138552827412566) (lf 44535523139655) (lf 44535523139655)) (node (lf 132506789159081) (lf 891817742196850748) (lf 132506789159081) (lf 132506789159081)) (node (lf 3162407) (lf 7305757420083579682852) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 155655) (lf 3375413) (lf 8117459195324550135844) (lf 155655)) (node (lf 129205167055019) (lf 11274715176) (lf 129205167055019) (lf 129205167055019)) (node (lf 14027448521) (lf 1080977173689270350) (lf 14027448521) (lf 14027448521)) (node (lf 16846250155) (lf 1004418178778546244) (lf 16846250155) (lf 16846250155))) (node (node (lf 1417373) (lf 3490145) (lf 7674692304856976687146) (lf 1417373)) (node (lf 8929061901273685835922) (lf 100067101294636) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1098999269653250196) (lf 105013292728328) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 7718199347) (lf 1062977062656868447) (lf 7718199347) (lf 7718199347))) (node (node (lf 12550643867) (lf 1116985074618228776) (lf 1044936275599753272) (lf 12550643867)) (node (lf 9224227824150620029098) (lf 8043744282121173909550) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 139103053717661) (lf 1004403882979688484) (lf 139103053717661) (lf 139103053717661)) (node (lf 113643749955257345633878072) (lf 1098987168514752520) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 1368103) (lf 774704901304713244) (lf 8117504252211544850506) (lf 1368103)) (node (lf 127007083520135) (lf 119859250413626) (lf 127007083520135) (lf 127007083520135)) (node (lf 16443547845) (lf 1044940128319766570) (lf 16443547845) (lf 16443547845)) (node (lf 2023615) (lf 9003001981259928535060) (lf 2023615) (lf 2023615)))) (node (node (node (lf 1597587) (lf 3547567) (lf 8707809048879858073636) (lf 1597587)) (node (lf 59927477723173) (lf 11274911784) (lf 59927477723173) (lf 59927477723173)) (node (lf 102158438020455122562727954) (lf 1117015866312949856) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 110016382146554406048989228) (lf 1004423676470984774) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 5570207763) (lf 3244397) (lf 9003074050948594499626) (lf 5570207763)) (node (lf 64325255864341) (lf 1117002670294368300) (lf 64325255864341) (lf 64325255864341)) (node (lf 66526963769429) (lf 122608834625544) (lf 66526963769429) (lf 66526963769429)) (node (lf 68727597867093) (lf 882795691481792520) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 121506572230805) (lf 12483584058) (lf 8707755018878469062716) (lf 121506572230805)) (node (lf 139100906021037) (lf 14630469684) (lf 139100906021037) (lf 139100906021037)) (node (lf 106390194929471084095537232) (lf 1044940127917113380) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (node (lf 16980599027) (lf 1044956066809085960) (lf 16980599027) (lf 16980599027))) (node (node (lf 6715398561535624495238) (lf 102265050841116) (lf 9003002015344788996178) (lf 6715398561535624495238)) (node (lf 127557309112518) (lf 14362935382) (lf 127557309112518) (lf 127557309112518)) (node (lf 16040911015) (lf 122607492595762) (lf 16040911015) (lf 16040911015)) (node (lf 3293443) (lf 6789167521225479897124) (lf 3293443) (lf 3293443)))) (node (node (node (lf 2617319431) (lf 3391821) (lf 6936804525309719674918) (lf 2617319431)) (node (lf 96218744414351) (lf 1117002670025932840) (lf 96218744414351) (lf 96218744414351)) (node (lf 64327403610195) (lf 1117010363385823308) (lf 64327403610195) (lf 64327403610195)) (node (lf 7584211023) (lf 1099000918181838922) (lf 7584211023) (lf 7584211023))) (node (node (lf 10182981059645553156100) (lf 3408249) (lf 8560181060790966075442) (lf 10182981059645553156100)) (node (lf 135802102669479) (lf 819750793317351470) (lf 135802102669479) (lf 135802102669479)) (node (lf 8191345281055680184474) (lf 1004392886789505044) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 139104664461525) (lf 846770192460890120) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 1269903) (lf 16107462768) (lf 8707854098070271393852) (lf 1269903)) (node (lf 565315) (lf 123151745384500) (lf 565315) (lf 565315)) (node (lf 1990885) (lf 891817740720455718) (lf 1990885) (lf 1990885)) (node (lf 68727329235005) (lf 6936741465019331723284) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 2751766537) (lf 1080973872201596956) (lf 2751766537) (lf 2751766537)) (node (lf 51132727140427) (lf 131955220676686) (lf 51132727140427) (lf 51132727140427)) (node (lf 132506789404841) (lf 101160975851576) (lf 132506789404841) (lf 132506789404841)) (node (lf 3326229) (lf 7674647265562168016932) (lf 3326229) (lf 3326229)))) (node (node (node (lf 1138699) (lf 3424599) (lf 936839987864404006) (lf 1138699)) (node (lf 1466419) (lf 8855446054063609479208) (lf 1466419) (lf 1466419)) (node (lf 64327135043605) (lf 8043744303011894837332) (lf 64327135043605) (lf 64327135043605)) (node (lf 7584194641) (lf 120959097602136) (lf 7584194641) (lf 7584194641))) (node (node (lf 14429642887) (lf 3539327) (lf 7453331383668640809016) (lf 14429642887)) (node (lf 16711622839) (lf 13423198254) (lf 16711622839) (lf 16711622839)) (node (lf 53332555767837) (lf 122605479329812) (lf 53332555767837) (lf 53332555767837)) (node (lf 16577781975) (lf 990893079265738760) (lf 16577781975) (lf 16577781975))) (node (node (lf 1400995) (lf 131948912148515) (lf 990899676335767620) (lf 1400995)) (node (lf 125908377215173) (lf 113261912113206) (lf 125908377215173) (lf 125908377215173)) (node (lf 7852597349) (lf 1099000915765919782) (lf 7852597349) (lf 7852597349)) (node (lf 139104127525053) (lf 8707709960891962720276) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 127555698237606) (lf 774711498374479912) (lf 127555698237606) (lf 127555698237606)) (node (lf 114912858300615) (lf 138553095848026) (lf 114912858300615) (lf 114912858300615)) (node (lf 8855486620552901755048) (lf 1004418178241675324) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3326247) (lf 846766895805202468) (lf 3326247) (lf 3326247))))) (node (node (node (node (lf 1106053) (lf 3408183) (lf 7674755351953225105444) (lf 1106053)) (node (lf 8633913990596238000266) (lf 963862685005807656) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 132506252353737) (lf 1080980472224153684) (lf 132506252353737) (lf 132506252353737)) (node (lf 68727060930667) (lf 1044957722250641476) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 1171595) (lf 3195235) (lf 8707709972986590625834) (lf 1171595)) (node (lf 64325255864371) (lf 113261241024556) (lf 64325255864371) (lf 64325255864371)) (node (lf 103367511432038939215151174) (lf 105014500835336) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 16443662547) (lf 1099008064269221996) (lf 16443662547) (lf 16443662547))) (node (node (lf 12550627467) (lf 11543273516) (lf 9003056044246666379320) (lf 12550627467)) (node (lf 1548349) (lf 9298239972726016966702) (lf 1548349) (lf 1548349)) (node (lf 1135030266232520860) (lf 1004410480049553444) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 136905641238713) (lf 114355115524104) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 88858040197222780681601030) (lf 95667980976156) (lf 8707854105766852788298) (lf 88858040197222780681601030)) (node (lf 8486466157489772093634) (lf 138550948364346) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 1892455) (lf 1098983323848310826) (lf 1892455) (lf 1892455)) (node (lf 1126035162746568894) (lf 6272640672762163413028) (lf 1126035162746568894) (lf 1126035162746568894)))) (node (node (node (lf 2483101701) (lf 3260741) (lf 1062939679261392932) (lf 2483101701)) (node (lf 130303739125925) (lf 119858042454056) (lf 130303739125925) (lf 130303739125925)) (node (lf 120410819158163) (lf 1135043458961997944) (lf 120410819158163) (lf 120410819158163)) (node (lf 139104127639725) (lf 1062972120894373958) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 12013707411) (lf 3408241) (lf 7231970451485188653106) (lf 12013707411)) (node (lf 64324987297813) (lf 7896161321232462676012) (lf 64324987297813) (lf 64324987297813)) (node (lf 1794139) (lf 122609640030216) (lf 1794139) (lf 1794139)) (node (lf 68727329169461) (lf 90165859352584) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 14832345237) (lf 1335372) (lf 8560199080687033729084) (lf 14832345237)) (node (lf 138551150198956) (lf 16912449588) (lf 138551150198956) (lf 138551150198956)) (node (lf 106390194929471083827036192) (lf 1098983323445657636) (lf 106390194929471083827036192) (lf 106390194929471083827036192)) (node (lf 16846315739) (lf 1099008059235991560) (lf 16846315739) (lf 16846315739))) (node (node (lf 8486322024707295297670) (lf 10469605404) (lf 1044956066809086040) (lf 8486322024707295297670)) (node (lf 58829174317131) (lf 16644636792) (lf 58829174317131) (lf 58829174317131)) (node (lf 1908841) (lf 1044957721042681906) (lf 1908841) (lf 1908841)) (node (lf 3457287) (lf 7453250307880231714852) (lf 3457287) (lf 3457287)))) (node (node (node (lf 11208351879) (lf 3440975) (lf 7453331373773036159014) (lf 11208351879)) (node (lf 855780147877691534) (lf 1008898681950797864) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 64327135158341) (lf 1135026961187029068) (lf 64327135158341) (lf 64327135158341)) (node (lf 16175194319) (lf 1004423677142073424) (lf 16175194319) (lf 16175194319))) (node (node (lf 14295474325) (lf 3506553) (lf 8707800049377184710706) (lf 14295474325)) (node (lf 9076653869361651925158) (lf 981880382318608430) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1810525) (lf 1004400583371014164) (lf 1810525) (lf 1810525)) (node (lf 1135041812513980628) (lf 1062942977795899400) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 1564823) (lf 16643981379) (lf 9003074060844199149628) (lf 1564823)) (node (lf 1614019) (lf 1008919572671742004) (lf 1614019) (lf 1614019)) (node (lf 1990887) (lf 936853736994242598) (lf 1990887) (lf 1990887)) (node (lf 114852675792889672658288700) (lf 7231925398996240449556) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 57727112224777) (lf 963856087936237596) (lf 57727112224777) (lf 57727112224777)) (node (lf 59929625469003) (lf 123159530176596) (lf 59929625469003) (lf 59929625469003)) (node (lf 136905372803301) (lf 1004423675531460664) (lf 136905372803301) (lf 136905372803301)) (node (lf 3522845) (lf 8707664933691781955620) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1400971) (lf 3277145) (lf 8707854085975643488294) (lf 1400971)) (node (lf 63225878470707) (lf 9298239969427482083368) (lf 63225878470707) (lf 63225878470707)) (node (lf 134704470319301) (lf 8265123247394833252438) (lf 134704470319301) (lf 134704470319301)) (node (lf 132507192107217) (lf 129755190755416) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 1228948) (lf 10940022812) (lf 9002857885863061717048) (lf 1228948)) (node (lf 33539064487979) (lf 117659421818926) (lf 33539064487979) (lf 33539064487979)) (node (lf 51132995575837) (lf 1044957719029415956) (lf 51132995575837) (lf 51132995575837)) (node (lf 2039929) (lf 909830483788398600) (lf 2039929) (lf 2039929))) (node (node (lf 88253503491431971867082756) (lf 138551552344140) (lf 9003002007648207601732) (lf 88253503491431971867082756)) (node (lf 954873085387358340) (lf 123157516910646) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 7315693637) (lf 1004406082405629994) (lf 7315693637) (lf 7315693637)) (node (lf 1139548160517701820) (lf 8117450179329202356244) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 58827026571307) (lf 7895981175048344272936) (lf 58827026571307) (lf 58827026571307)) (node (lf 8191291231262545068174) (lf 136355548954736) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 1925227) (lf 1004423675799896124) (lf 1925227) (lf 1925227)) (node (lf 3260715) (lf 9002857874867945439268) (lf 3260715) (lf 3260715))))) (node (node (node (node (lf 1138823) (lf 3522871) (lf 9002920925262728740900) (lf 1138823)) (node (lf 4094009387) (lf 100066832859176) (lf 4094009387) (lf 4094009387)) (node (lf 1080987069898670280) (lf 1008923977697722454) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 62129722662989) (lf 1099000917779185732) (lf 62129722662989) (lf 62129722662989))) (node (node (lf 11745222795) (lf 3342691) (lf 8707746001783609655338) (lf 11745222795)) (node (lf 29140480991253) (lf 123156845821996) (lf 29140480991253) (lf 29140480991253)) (node (lf 1108007568553951430) (lf 105015306240008) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 16846315731) (lf 909808493555515400) (lf 16846315731) (lf 16846315731))) (node (node (lf 1286173) (lf 13087653934) (lf 7674728343549600366652) (lf 1286173)) (node (lf 33539064438813) (lf 12482723892) (lf 33539064438813) (lf 33539064438813)) (node (lf 778327) (lf 1004413778584485924) (lf 778327) (lf 778327)) (node (lf 136905708339384) (lf 1098992666072973320) (lf 136905708339384) (lf 136905708339384))) (node (node (lf 100617059377319) (lf 927827290380206108) (lf 990906273405534288) (lf 100617059377319)) (node (lf 8486466157489704943750) (lf 1117002671233892410) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7047274535) (lf 1004406082942500914) (lf 7047274535) (lf 7047274535)) (node (lf 8658034801) (lf 7305658340891777351716) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 4630814725) (lf 3211591) (lf 9003001990056021557284) (lf 4630814725)) (node (lf 12684992677) (lf 138549740404776) (lf 12684992677) (lf 12684992677)) (node (lf 8929206034056162730178) (lf 981901273039798348) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 139104127590573) (lf 1004418179181199434) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 12013756563) (lf 3506545) (lf 9002857882564526833714) (lf 12013756563)) (node (lf 1499191) (lf 8265105209906579554348) (lf 1499191) (lf 1499191)) (node (lf 121510733439179) (lf 122610311200776) (lf 121510733439179) (lf 121510733439179)) (node (lf 112434676543674628493180980) (lf 1098968476816801800) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 270363) (lf 14228676692) (lf 8560226102284798001212) (lf 270363)) (node (lf 138551150084252) (lf 117661166649396) (lf 138551150084252) (lf 138551150084252)) (node (lf 843877) (lf 860285396503117862) (lf 843877) (lf 843877)) (node (lf 16846119099) (lf 6936714443421567451156) (lf 16846119099) (lf 16846119099))) (node (node (lf 22542605918217) (lf 123155772080156) (lf 9003056064037875679324) (lf 22542605918217)) (node (lf 99740291233316286277107722) (lf 14362001484) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 66528037642281) (lf 1099000916571226162) (lf 66528037642281) (lf 66528037642281)) (node (lf 3260681) (lf 8117333094534983532580) (lf 3260681) (lf 3260681)))) (node (node (node (lf 13356032135) (lf 3162451) (lf 8707709970787567370278) (lf 13356032135)) (node (lf 8781505959233624260750) (lf 8265096200508301541416) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 64327672078421) (lf 1135039055815114828) (lf 64327672078421) (lf 64327672078421)) (node (lf 16040911055) (lf 122609640079442) (lf 16040911055) (lf 16040911055))) (node (node (lf 5838921751) (lf 3375485) (lf 1098976173398622258) (lf 5838921751)) (node (lf 1515577) (lf 6863008546213539004462) (lf 1515577) (lf 1515577)) (node (lf 53332555816989) (lf 882810540257738772) (lf 53332555816989) (lf 53332555816989)) (node (lf 8121147447) (lf 936846584397053960) (lf 8121147447) (lf 8121147447))) (node (node (lf 999903581216882830) (lf 116561655652436) (lf 9002920942854914785348) (lf 999903581216882830)) (node (lf 1613893) (lf 1008922871206674484) (lf 1613893) (lf 1613893)) (node (lf 1925315) (lf 122606687289382) (lf 1925315) (lf 1925315)) (node (lf 139105067245789) (lf 8707664924895688933396) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 101716168335525) (lf 7896134290838605381660) (lf 101716168335525) (lf 101716168335525)) (node (lf 59929625468997) (lf 119861129461846) (lf 59929625468997) (lf 59929625468997)) (node (lf 136904835899561) (lf 1098983324787834936) (lf 136904835899561) (lf 136904835899561)) (node (lf 3227941) (lf 8560118002699601379364) (lf 3227941) (lf 3227941)))) (node (node (node (lf 11476885643) (lf 3391835) (lf 8707664936990316838954) (lf 11476885643)) (node (lf 92487031319405306755432466) (lf 837764092583641132) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 121510330671253) (lf 8855446079352376918102) (lf 121510330671253) (lf 121510330671253)) (node (lf 132507124990184) (lf 1044956072647655516) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 1269787) (lf 774711505823563816) (lf 909828285704781880) (lf 1269787)) (node (lf 103916399648923) (lf 136351119769646) (lf 103916399648923) (lf 103916399648923)) (node (lf 139103322218715) (lf 1099000914557960212) (lf 139103322218715) (lf 139103322218715)) (node (lf 66528306077785) (lf 1062952873400696840) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 88255274414894044026257412) (lf 1135030262339436640) (lf 8117477228414757322822) (lf 88255274414894044026257412)) (node (lf 1630279) (lf 954873084379824182) (lf 1630279) (lf 1630279)) (node (lf 6778560549) (lf 1004411579963850794) (lf 6778560549) (lf 6778560549)) (node (lf 1007735) (lf 8707773011286746021908) (lf 1007735) (lf 1007735))) (node (node (lf 90068884478223274941366282) (lf 783718697629237288) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1712209) (lf 116561655005260) (lf 1712209) (lf 1712209)) (node (lf 7181262891) (lf 1062972120223285308) (lf 7181262891) (lf 7181262891)) (node (lf 3359023) (lf 7748515306650433257508) (lf 3359023) (lf 3359023)))))) (node (node (node (node (node (lf 286725) (lf 3227955) (lf 9002893903664964468772) (lf 286725)) (node (lf 129204361732267) (lf 9150368779262130241576) (lf 129204361732267) (lf 129204361732267)) (node (lf 1513271052884099148) (lf 136352864600140) (lf 1513271052884099148) (lf 1513271052884099148)) (node (lf 16040943819) (lf 1004413780731969604) (lf 16040943819) (lf 16040943819))) (node (node (lf 11611119755) (lf 3408225) (lf 7231970447087142141994) (lf 11611119755)) (node (lf 1089973376620322978) (lf 981879282806980652) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 1098999269653364884) (lf 9298240000213807661152) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 7852679251) (lf 1099000919389798492) (lf 7852679251) (lf 7852679251))) (node (node (lf 6107389979) (lf 981877088682983464) (lf 8707800052675719594040) (lf 6107389979)) (node (lf 138001260109979) (lf 8265069182209072152622) (lf 138001260109979) (lf 138001260109979)) (node (lf 139103322218709) (lf 860285396368900132) (lf 139103322218709) (lf 139103322218709)) (node (lf 113643749955258445950812216) (lf 1062957271447273480) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 8412490009117514285188) (lf 756690504405811228) (lf 9003002008747719229510) (lf 8412490009117514285188)) (node (lf 113812943986823) (lf 113262180548666) (lf 113812943986823) (lf 113812943986823)) (node (lf 16443613413) (lf 122606955724842) (lf 16443613413) (lf 16443613413)) (node (lf 2056383) (lf 990873288056700948) (lf 2056383) (lf 2056383)))) (node (node (node (lf 1335435) (lf 3522875) (lf 8707800041680603316260) (lf 1335435)) (node (lf 4094009381) (lf 8264979106917989695528) (lf 4094009381) (lf 4094009381)) (node (lf 50033618214931) (lf 1117012567778066522) (lf 50033618214931) (lf 50033618214931)) (node (lf 68726792233005) (lf 1004418178912763974) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 1704078) (lf 3342697) (lf 8707800044979138199594) (lf 1704078)) (node (lf 64325524332597) (lf 963880282963492908) (lf 64325524332597) (lf 64325524332597)) (node (lf 53332287348821) (lf 107764957872136) (lf 53332287348821) (lf 53332287348821)) (node (lf 66528306159701) (lf 801730896981164040) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 10478164998020038606868) (lf 138546787147828) (lf 9002893916859104002108) (lf 10478164998020038606868)) (node (lf 68723570810909) (lf 13825065012) (lf 68723570810909) (lf 68723570810909)) (node (lf 1827023) (lf 122606553071652) (lf 1827023) (lf 1827023)) (node (lf 8255266907) (lf 127550328864776) (lf 8255266907) (lf 8255266907))) (node (node (lf 100617059360903) (lf 1134992876326256668) (lf 990907372917162066) (lf 100617059360903)) (node (lf 114362699792580) (lf 1638476) (lf 114362699792580) (lf 114362699792580)) (node (lf 15638257863) (lf 1004413779524010034) (lf 15638257863) (lf 15638257863)) (node (lf 3219847) (lf 8707610890496253411364) (lf 3219847) (lf 3219847)))) (node (node (node (lf 13221666949) (lf 3195211) (lf 8707628905994274553894) (lf 13221666949)) (node (lf 1433647) (lf 981894681204572200) (lf 1433647) (lf 1433647)) (node (lf 1744981) (lf 981902372551442508) (lf 1744981) (lf 1744981)) (node (lf 1135037413930598572) (lf 1062960575552520266) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 10182981046450943836164) (lf 3342709) (lf 8560172053591711318066) (lf 10182981046450943836164)) (node (lf 101717107957927) (lf 9298167914032467279916) (lf 101717107957927) (lf 101717107957927)) (node (lf 138003407855771) (lf 134153237331976) (lf 138003407855771) (lf 138003407855771)) (node (lf 139104933028069) (lf 990883183660941320) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 778267) (lf 15033720928) (lf 1062952873400926268) (lf 778267)) (node (lf 1564855) (lf 113254932774964) (lf 1564855) (lf 1564855)) (node (lf 106994141370981130044981282) (lf 1004406082137194534) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 70926889558077) (lf 8707601874500905631764) (lf 70926889558077) (lf 70926889558077))) (node (node (lf 31338833174537) (lf 954873082634993692) (lf 31338833174537) (lf 31338833174537)) (node (lf 1053962173196812426) (lf 16912449612) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 13282196226605860028456) (lf 1004413779926663224) (lf 13282196226605860028456) (lf 13282196226605860028456)) (node (lf 3227925) (lf 6936777502612443775012) (lf 3227925) (lf 3227925)))) (node (node (node (lf 1188972292462395396) (lf 3342675) (lf 8707755006783841157158) (lf 1188972292462395396)) (node (lf 167128854790184) (lf 9150548923247225389096) (lf 167128854790184) (lf 167128854790184)) (node (lf 64327672045637) (lf 9150548944137946316878) (lf 64327672045637) (lf 64327672045637)) (node (lf 62129856946281) (lf 1062972121699680338) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 12282159251) (lf 3359103) (lf 9003056040948131495986) (lf 12282159251)) (node (lf 1405154423445291048) (lf 8043618181331607306286) (lf 1405154423445291048) (lf 1405154423445291048)) (node (lf 68725718605853) (lf 945860935041040404) (lf 68725718605853) (lf 68725718605853)) (node (lf 16712130743) (lf 1098976173398310920) (lf 16712130743) (lf 16712130743))) (node (node (lf 417827) (lf 113260637044812) (lf 8117513256112264724548) (lf 417827)) (node (lf 11953940561512599404548) (lf 837769591349788726) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 8929278100447367282850) (lf 1062954526560845862) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 139104664527069) (lf 7231970434992514236436) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 1044936279962468516) (lf 8265123215508996046876) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 44535523106831) (lf 123159932829786) (lf 44535523106831) (lf 44535523106831)) (node (lf 136904835670185) (lf 1004411581171810364) (lf 136904835670185) (lf 136904835670185)) (node (lf 3211559) (lf 7453331372673524531236) (lf 3211559) (lf 3211559))))) (node (node (node (node (lf 155659) (lf 3391797) (lf 8560181053094384680996) (lf 155659)) (node (lf 6862972516324592599178) (lf 109962437492776) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 132506252353743) (lf 963886881912307796) (lf 132506252353743) (lf 132506252353743)) (node (lf 15772246187) (lf 122608700555332) (lf 15772246187) (lf 15772246187))) (node (node (lf 11611119749) (lf 3514795) (lf 846770194340085802) (lf 11611119749)) (node (lf 33538930286643) (lf 102266124582956) (lf 33538930286643) (lf 33538930286643)) (node (lf 1761367) (lf 122605478772744) (lf 1761367) (lf 1761367)) (node (lf 111830139851395719213236274) (lf 1062977070374420584) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 14698127515) (lf 94562496708652) (lf 1062950674377670712) (lf 14698127515)) (node (lf 9224227824150620029082) (lf 8855419035764380090414) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1135030266232520916) (lf 860290893927120932) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 136905775554793) (lf 936859778536783880) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 30239724216359) (lf 94568469331996) (lf 8117513259410799607882) (lf 30239724216359)) (node (lf 118211393151111) (lf 123157785346106) (lf 118211393151111) (lf 118211393151111)) (node (lf 16443547813) (lf 1044957720505810986) (lf 16443547813) (lf 16443547813)) (node (lf 1958111) (lf 8707908119275567382548) (lf 1958111) (lf 1958111)))) (node (node (node (lf 7158066364012550996100) (lf 3178821) (lf 9002956954059747770404) (lf 7158066364012550996100)) (node (lf 11068532865973856059428) (lf 113260972589096) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 120410953392339) (lf 1135030264822464608) (lf 120410953392339) (lf 120410953392339)) (node (lf 110016824868412175078228012) (lf 1044943978019749958) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 5570453523) (lf 3309933) (lf 6936804531906789441586) (lf 5570453523)) (node (lf 33538661720085) (lf 927836086473424940) (lf 33538661720085) (lf 33538661720085)) (node (lf 1549291054346977364) (lf 111063492804616) (lf 1549291054346977364) (lf 1549291054346977364)) (node (lf 68727597867061) (lf 891802890870751240) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 12684861595) (lf 13087752250) (lf 9002902924058358759484) (lf 12684861595)) (node (lf 139100906021021) (lf 15033172020) (lf 139100906021021) (lf 139100906021021)) (node (lf 106389051217826615441096736) (lf 1044957720103157796) (lf 106389051217826615441096736) (lf 106389051217826615441096736)) (node (lf 16980599019) (lf 1098999263142838280) (lf 16980599019) (lf 16980599019))) (node (node (lf 8486322024707362447522) (lf 900822190524940316) (lf 8707908153360427843666) (lf 8486322024707362447522)) (node (lf 127557309112516) (lf 14631370842) (lf 127557309112516) (lf 127557309112516)) (node (lf 16577781959) (lf 990896933328093234) (lf 16577781959) (lf 16577781959)) (node (lf 3318163) (lf 6936741473815424745508) (lf 3318163) (lf 3318163)))) (node (node (node (lf 4764803079) (lf 3490125) (lf 828753596807315494) (lf 4764803079)) (node (lf 131403384971431) (lf 1135017068535447592) (lf 131403384971431) (lf 131403384971431)) (node (lf 48933972369429) (lf 1008926169741606988) (lf 48933972369429) (lf 48933972369429)) (node (lf 7449731119) (lf 1004418179583852624) (lf 7449731119) (lf 7449731119))) (node (node (lf 10537312403) (lf 3424633) (lf 9002902918560800620594) (lf 10537312403)) (node (lf 100617327796375) (lf 837765192095268910) (lf 100617327796375) (lf 100617327796375)) (node (lf 9224371956933029675162) (lf 860278798225293332) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 1135043461982863588) (lf 882798990016725000) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 1564827) (lf 16107724912) (lf 9003002003250161090620) (lf 1564827)) (node (lf 581699) (lf 131948912148532) (lf 581699) (lf 581699)) (node (lf 1876163) (lf 1004411579695415334) (lf 1876163) (lf 1876163)) (node (lf 68726792364093) (lf 8707628896098669903892) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 7046766629) (lf 1117002669220626460) (lf 7046766629) (lf 7046766629)) (node (lf 59928820162635) (lf 136353267253326) (lf 59928820162635) (lf 59928820162635)) (node (lf 136904835915977) (lf 105015709204536) (lf 136904835915977) (lf 136904835915977)) (node (lf 3375389) (lf 801730899531415588) (lf 3375389) (lf 3375389)))) (node (node (node (lf 5033517067) (lf 3473751) (lf 8707800042780114944038) (lf 5033517067)) (node (lf 32439284441139) (lf 9150593959243499175976) (lf 32439284441139) (lf 32439284441139)) (node (lf 121510330785989) (lf 8265123246295321624660) (lf 121510330785989) (lf 121510330785989)) (node (lf 7584161873) (lf 122610311200856) (lf 7584161873) (lf 7584161873))) (node (node (lf 14429905047) (lf 1597475) (lf 846777890921480248) (lf 14429905047)) (node (lf 16711622825) (lf 11677564974) (lf 16711622825) (lf 16711622825)) (node (lf 68725987057741) (lf 990896931314827284) (lf 68725987057741) (lf 68725987057741)) (node (lf 16577781943) (lf 1044936275599491080) (lf 16577781943) (lf 16577781943))) (node (node (lf 1466531) (lf 131948912148547) (lf 1044942872669519940) (lf 1466531)) (node (lf 117111478853765) (lf 116560447045686) (lf 117111478853765) (lf 117111478853765)) (node (lf 7047258181) (lf 860285396771553322) (lf 7047258181) (lf 7047258181)) (node (lf 1139548161054703836) (lf 9002857866071852417044) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 127555698237604) (lf 94569274638376) (lf 127555698237604) (lf 127555698237604)) (node (lf 131405666967755) (lf 131956428636256) (lf 131405666967755) (lf 131405666967755)) (node (lf 9150634525732254580904) (lf 105015977639996) (lf 9150634525732254580904) (lf 9150634525732254580904)) (node (lf 3162411) (lf 8117414159328276348964) (lf 3162411) (lf 3162411))))) (node (node (node (node (lf 1204357) (lf 3424567) (lf 8117477209723059650596) (lf 1204357)) (node (lf 8633913991695749628042) (lf 981877083783725096) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 15101206729) (lf 1117009269243183188) (lf 15101206729) (lf 15101206729)) (node (lf 62129722712141) (lf 1062957277017636932) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 1171591) (lf 3228003) (lf 9002857878166480322602) (lf 1171591)) (node (lf 33538661834789) (lf 116559775957036) (lf 33538661834789) (lf 33538661834789)) (node (lf 103367511432038939215151126) (lf 122606686879752) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16443662515) (lf 1099008066416705644) (lf 16443662515) (lf 16443662515))) (node (node (lf 14698111115) (lf 13087637548) (lf 9003074058645175894072) (lf 14698111115)) (node (lf 33539064504365) (lf 837769590141796404) (lf 33539064504365) (lf 33539064504365)) (node (lf 1135030266232471708) (lf 891817740586237988) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 136905708437736) (lf 990906273405468680) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 88859811120685952419553314) (lf 10469408796) (lf 9003074068540780544074) (lf 88859811120685952419553314)) (node (lf 7896134315035445444742) (lf 109963645648954) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 7449944167) (lf 1099000916034355242) (lf 7449944167) (lf 7449944167)) (node (lf 8658067577) (lf 6789149506826970382372) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 4630585349) (lf 3293509) (lf 1098968476817227812) (lf 4630585349)) (node (lf 12684992683) (lf 123156577386536) (lf 12684992683) (lf 12684992683)) (node (lf 133605361377491) (lf 963883575726948428) (lf 133605361377491) (lf 133605361377491)) (node (lf 139104396091621) (lf 1098987173548294214) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 14161191059) (lf 3441009) (lf 846774592386596914) (lf 14161191059)) (node (lf 93091568025198314593337380) (lf 8043735273822407524396) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 51133398278219) (lf 12818513928) (lf 51133398278219) (lf 51133398278219)) (node (lf 112434676557187077582389332) (lf 990882084149297160) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 121508719730837) (lf 1597516) (lf 8707773033276978577468) (lf 121508719730837)) (node (lf 138551150198940) (lf 13422395444) (lf 138551150198940) (lf 138551150198940)) (node (lf 15101313244) (lf 1099000915631702052) (lf 15101313244) (lf 15101313244)) (node (lf 16846315707) (lf 6272631656766815633428) (lf 16846315707) (lf 16846315707))) (node (node (lf 1384489) (lf 113260167282716) (lf 1098999263142838360) (lf 1384489)) (node (lf 43435877294091) (lf 16913072252) (lf 43435877294091) (lf 43435877294091)) (node (lf 66528037642343) (lf 1062954527366152242) (lf 66528037642343) (lf 66528037642343)) (node (lf 3178761) (lf 7674611236765148987428) (lf 3178761) (lf 3178761)))) (node (node (node (lf 13355835527) (lf 3457359) (lf 846767995316830246) (lf 13355835527)) (node (lf 1071961176664260774) (lf 1080956277062467624) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 46734814781461) (lf 1080987063388209228) (lf 46734814781461) (lf 46734814781461)) (node (lf 16175194287) (lf 1044957723055947856) (lf 16175194287) (lf 16175194287))) (node (node (lf 14295408773) (lf 3187075) (lf 945853784188928050) (lf 14295408773)) (node (lf 9076653869361651925142) (lf 1008901980485484590) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 53332555817045) (lf 860288693830090772) (lf 53332555817045) (lf 53332555817045)) (node (lf 1135043461982748884) (lf 882803388063301640) (lf 1135043461982748884) (lf 1135043461982748884))) (node (node (lf 1826967) (lf 16644595832) (lf 9002902928456405270596) (lf 1826967)) (node (lf 1630403) (lf 1080977167783411764) (lf 1630403) (lf 1630403)) (node (lf 1892547) (lf 945860936248999974) (lf 1892547) (lf 1892547)) (node (lf 114852675792889672121417788) (lf 7305712375291212873748) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 3825541129) (lf 981870486714155036) (lf 3825541129) (lf 3825541129)) (node (lf 51132727140421) (lf 131955623329876) (lf 51132727140421) (lf 51132727140421)) (node (lf 132506789388489) (lf 1044940129259290680) (lf 132506789388489) (lf 132506789388489)) (node (lf 3359007) (lf 9002812838871671652388) (lf 3359007) (lf 3359007)))) (node (node (node (lf 1663115) (lf 3293529) (lf 8707908129171172032550) (lf 1663115)) (node (lf 63225610002451) (lf 783720896652492844) (lf 63225610002451) (lf 63225610002451)) (node (lf 117112149942421) (lf 8855419057754612645974) (lf 117112149942421) (lf 117112149942421)) (node (lf 132507192074449) (lf 129757338239064) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 12349259924) (lf 13087506460) (lf 882806687940509752) (lf 12349259924)) (node (lf 94905178124558541550665770) (lf 119858445107246) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 68725718556701) (lf 1062954525352886292) (lf 68725718556701) (lf 68725718556701)) (node (lf 66528440393785) (lf 103359999082504) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 88255274414894044227608610) (lf 1008919577168183374) (lf 8707908145663846449220) (lf 88255274414894044227608610)) (node (lf 1026930679425286276) (lf 131953610063926) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 7315693605) (lf 882810541734133802) (lf 7315693605) (lf 7315693605)) (node (lf 1139544861982818492) (lf 9002893894868871446548) (lf 1139544861982818492) (lf 1139544861982818492))) (node (node (lf 58827831894059) (lf 8264916056523206393896) (lf 58827831894059) (lf 58827831894059)) (node (lf 8781650092566125297806) (lf 138554572243056) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 7315742795) (lf 1044940129527726140) (lf 7315742795) (lf 7315742795)) (node (lf 3309867) (lf 7305793448880598712356) (lf 3309867) (lf 3309867))))) (node (node (node (node (lf 1204359) (lf 3309881) (lf 7748569349845961801764) (lf 1204359)) (node (lf 7315234859) (lf 900819992306958376) (lf 7315234859) (lf 7315234859)) (node (lf 1728595) (lf 1080981571735781462) (lf 1728595) (lf 1728595)) (node (lf 62129722662957) (lf 909835989198389318) (lf 62129722662957) (lf 62129722662957))) (node (node (lf 11745222791) (lf 3178857) (lf 9002893906963499352106) (lf 11745222791)) (node (lf 64324987412517) (lf 131952938975276) (lf 64324987412517) (lf 64324987412517)) (node (lf 999917328870719638) (lf 122607492284424) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 16846315699) (lf 1062930883167813640) (lf 16846315699) (lf 16846315699))) (node (node (lf 51131384569877) (lf 1335348) (lf 882808886963765308) (lf 51131384569877)) (node (lf 68723570860077) (lf 109963645501492) (lf 68723570860077) (lf 68723570860077)) (node (lf 778319) (lf 936853736860024868) (lf 778319) (lf 778319)) (node (lf 136905574121656) (lf 115454627168264) (lf 136905574121656) (lf 136905574121656))) (node (node (lf 96218610196615) (lf 963856087936040988) (lf 1044949469739286608) (lf 96218610196615)) (node (lf 114912455614661) (lf 8043735281518988918842) (lf 114912455614661) (lf 114912455614661)) (node (lf 7986798663) (lf 882810542271004722) (lf 7986798663) (lf 7986798663)) (node (lf 8658034785) (lf 7674593222366639472676) (lf 8658034785) (lf 8658034785)))) (node (node (node (lf 1220741) (lf 3260743) (lf 8707908128071660404772) (lf 1220741)) (node (lf 130304812884133) (lf 109962437689384) (lf 130304812884133) (lf 130304812884133)) (node (lf 8043744303020015894674) (lf 1008922871206674508) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 1135039063399416036) (lf 111063492919370) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 14161240211) (lf 3539315) (lf 7305793456577180106802) (lf 14161240211)) (node (lf 31339772796967) (lf 9150548925446248644652) (lf 31339772796967) (lf 31339772796967)) (node (lf 121510733373595) (lf 127556167467016) (lf 121510733373595) (lf 121510733373595)) (node (lf 112434676557187076642734132) (lf 828753594659684360) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 270359) (lf 14362632278) (lf 8707800054874742849596) (lf 270359)) (node (lf 516155) (lf 119860189937716) (lf 516155) (lf 516155)) (node (lf 942181) (lf 1004400584578973734) (lf 942181) (lf 942181)) (node (lf 9298289549712696230074) (lf 7231862348601457147924) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 57727112241189) (lf 131951865233436) (lf 9003074078436385194076) (lf 57727112241189)) (node (lf 129207314800843) (lf 14630469708) (lf 129207314800843) (lf 129207314800843)) (node (lf 13282196226605860044900) (lf 860290895269298232) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3293449) (lf 8560054952304818077732) (lf 3293449) (lf 3293449)))) (node (node (node (lf 891803995751956615) (lf 3195219) (lf 9002857875967457067046) (lf 891803995751956615)) (node (lf 3154485289) (lf 8855392010868080934952) (lf 3154485289) (lf 3154485289)) (node (lf 51133264076821) (lf 1135043453861691468) (lf 51133264076821) (lf 51133264076821)) (node (lf 16040911023) (lf 1004423677276291154) (lf 16040911023) (lf 16040911023))) (node (node (lf 1237139) (lf 3391869) (lf 8560280139982768406578) (lf 1237139)) (node (lf 31339772813353) (lf 100067235512366) (lf 31339772813353) (lf 31339772813353)) (node (lf 51133398294605) (lf 1004410478975811604) (lf 51133398294605) (lf 51133398294605)) (node (lf 7986667575) (lf 945853783786012680) (lf 7986667575) (lf 7986667575))) (node (node (lf 6509830173) (lf 117661167280214) (lf 936856480538820676) (lf 6509830173)) (node (lf 55531042086981) (lf 981902372551442484) (lf 55531042086981) (lf 55531042086981)) (node (lf 1925283) (lf 990896932522786854) (lf 1925283) (lf 1925283)) (node (lf 139105067245757) (lf 9002812830075578630164) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 128104447402149) (lf 8043735265026314502172) (lf 128104447402149) (lf 128104447402149)) (node (lf 12249124504285802504266) (lf 123159664394326) (lf 12249124504285802504266) (lf 12249124504285802504266)) (node (lf 128108474212521) (lf 1099000916973879352) (lf 128108474212521) (lf 128108474212521)) (node (lf 3260709) (lf 8707691955289546227748) (lf 3260709) (lf 3260709)))) (node (node (node (lf 13624369291) (lf 3473755) (lf 6936804527508742930474) (lf 13624369291)) (node (lf 102816619585683) (lf 11543150636) (lf 102816619585683) (lf 102816619585683)) (node (lf 134705007206549) (lf 9150593986731289870426) (lf 134705007206549) (lf 134705007206549)) (node (lf 132507124990160) (lf 1044957723861254236) (lf 132507124990160) (lf 132507124990160))) (node (node (lf 3959660571) (lf 11275624488) (lf 8560199078488010473528) (lf 3959660571)) (node (lf 103916399583387) (lf 138550143057966) (lf 103916399583387) (lf 103916399583387)) (node (lf 123709890977949) (lf 860278799299035172) (lf 123709890977949) (lf 123709890977949)) (node (lf 66528306077753) (lf 1098981670956531720) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 125905692598437) (lf 6346436651858344083484) (lf 8707773038774536716358) (lf 125905692598437)) (node (lf 56630687948871) (lf 1117002670965456950) (lf 56630687948871) (lf 56630687948871)) (node (lf 15906709733) (lf 909832139498405930) (lf 15906709733) (lf 15906709733)) (node (lf 115457138689183988937637950) (lf 8707800032884510294036) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 90068884532266470469812234) (lf 6862972514117985091624) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 53331750412365) (lf 117661166649420) (lf 53331750412365) (lf 53331750412365)) (node (lf 16040960235) (lf 1098983325056270396) (lf 16040960235) (lf 16040960235)) (node (lf 3178801) (lf 882795692824231972) (lf 3178801) (lf 3178801)))))))
set_option maxRecDepth 524288 in
private def p38239 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x130c87e85f7247644442a787410e921d2c88590ef008604e4335862d09360f3c1ba8517082e440a322c4172425126e2238749221611bc23e91091ec602b415a80c885a33bac2cc8fdb03aa05843d8923b222215a42a8854d05a2126c0bd82b5053e3d8c85880b5051203bc07c449b85a23bac87b923b0f62130c87e8351222215a43f087af106e0da422a883b2212126c07c42d19dd643dc2da85992476164c3d884c321fa0d4488885690a9e15342a4883b00ba0e6c1ce83af07e2102c16887e10f5e20dc1b4844708da11547b1910924aa1102168ceeb0b323f6c0ea81610f6248ec88885690aa215342a58dcf1ba6473c0bd8219056a0ac414f86451ec643bc8588763016a0a24168879490773bac87b85991fb607540b087b1098643f41a8923b222215a487d859b009e01943dc87bf0f4e1ebc3ed8831114a20ea450c1610fb220bc44f883b82f60da435985c48f67072402680648b333bac0ed85988e871ccc3ca45998b16443c6e88dcd24764444775859121ee1ec426190fd07a617dc1a8856906ce20c43d388a110661ea4456883b220619ac2b485c30b8e18a42cc85970df21d2435787430efe239c3d988850a5a2cdc5a78415169920ee2c885b50ad20ff433483af0b8e18a43578b368f6300dc01a924921ed130e03b923b2222153c2a587b1069a0d3c1a990f721f644242c4910f078e0f1425e84c307da442c881874907b61dbc4b947b180ee3bac91d91110ad2153c2a58bfd21ee16442c48fdb221e07541e2804324ca1f643f187a50f62219c41d92632472440a932c161239e05ec10c822d056a024487781331ec5498e334854f0a9601dc1e283e3078e12d491d91110ad215443ed87dd0f4e1ea442d88a1115a170c2e385410a86166c2ce90fb209e017401780a9080e0f6c88584bd221210b422c86ad1ec618ac09a82190121493e92187dc97fb01dc2a7854b078e498c885923b222248c403b8eeb246e20bc3d2883b06ba16d42a7854b0a920f1491c9103075e0f5c5fe8483085e4994025804f249d49962da835d2476444403b8eeb246e20bc3d2883b24720ebc1f188310f4e1ee48f98eeb0a9e152487d839b00ba413c0e48066a4c748ec888923100ee3bac91b88310f4e1ee441787a510ba498c25a84bd22121a1c216800d00c5498e03b854f0a960f1a918c46d08ce11547b1910b221202dc91852378ad2153c2a5836908ce115491b83c6a4c307548e752318a9e153422384552461497e0e7821b239d497645488d71125496e1a885f70a8d496634386892212030485852578e9211ac35e52558fc21ebc41b834d247644442b480b7221211541b4525382c20ac4110817ca4a30d34916836b1ec6115405b9108a49f0e6c87d524d85fe0572925c3670c5e20cc921c8c9115905e60b1923b222215a42a8854b0b2216247ed910f037e05e40bd8219044608b414f9243210149262c88fdaa48f0ac4920c74b0d7948fe14490b0a477161c88792412476163c7ed858d21ee00f42b4923f0b1e3f6c2c392458452443a921c21521de0bec85852418b1e3f6c2c690f7007a0d342c3910f0ad248f41b3858f1fb6161c887922f0b1a43dc01e8569106e1ebc3f0923f839e473a91ec3d300ee43f291dc7e10f5e20dc3ec87a51076163c7ed858d21ee00f41a68581221a15a42a7854b06ce0f4c1ec90fd22063bac1e2923987c60fb487d859b009e0e0a91bd10b097a442291ac7ab11861af2919c6f101de0b5a918d109097a110a422c84511ae20ba917c22300ea4202916c579007611b41b5522b8ce61e52914c69f0e7a0a2a913c459015a032a912c57b056a05f23ebc6f101de12820a4c15f029214c43eb88e91109488e06587df244322cc3e4521f8fbe1eac3e480c88e1f1c3c3ca521d80860dda90dc6550cfd486632b825aa42f204c47488caa42b1cc426741858b0a0612909c5210a7500261e78008a41b0d6490652118b52078416580590365483e078815ca41b183c04083c4a41743cc0ee905ca4131cec18640b1816602c40ae520782d207740c152058b06162481f5203869209628f6c5270cc20fea8e9c16f23a50026004800323d90fde29383f68fdb1ec43f6484191062102900c8d7108947fe3d2883aa3fb05a40c44007800e00042ce8198a3cf0d548f347ef91ae1fba8fdc83d108d47e600380030bf207f28fbc0e502b9218e3d58862a3eb002400091f38b360e0a8f8c7a7114147a62c191e890131eac404483d8f4e20f28f7c59123c547b62fb83ba8fcf23643f351eb8b0a16442c59176a3d30d541d28376a3cf1634240837a84ab0d2412a51e58fce23643f8480791ae1f923f9c80711921fca8f1c1690315478607480ed005d1926324854b0c89039e07580e7005d477e07080df005d4776398810f099d476e33f857f0d01476602e81b28daf02d414446d18dae153436851d7a3ae2de416f8a3aa3af0b841728a1ca3ab0c5c5c451d3816a1a5c14451d181c603e28e7c16102f142ce0b58555050206d2857cfc5215e42cc7fa829121793f167e282a7051e0a8c7eb50b3852a0aac7e350afa15e3f16859829b05623f12859cfe1052e42ca857cfd9215e0a7c87a51cd8cda19bc8a851cb80aa01640ae40f781c603da63fcc7f095a12a463a4c7f98fe129c63c51c980860dea8e3c03f01b14716225845b1f05470e1a6846306c9) (ReplayFast.packedGroup 6 0x148429c52c786ae4bba7c0c2ed1f014b162c592c6a56f0d6c95b529f82da4a7a2b2c56525894c562c7925aa50305a494047d78a4a1f5a3d9c16f0f6548ce1a39232a3d3010c8f4521182d648428f3c04723cd4c4e2c086cea623195c340530f814e4c3602a81b0a61700bc08a92e684b306b40d985ad04b144460af9110a61343f40d985a907554c1e1fe91088f97220c3e580c8a60b039407a4871911e21c240bc8d1102d4c0e32b867ca60310640534189835a06bc00a854903114bfe35d836925fb20dc46252fb815649da97cd27f11894bde2c4837aa5eb18c431b8566a5e701741d552f18f2a094c0ae52ef80ba16cc1ce52ed813e02740174369869a0da2975c01b0a9e061a7c0c3470dce038c16b45378a0e14da7b9cf73089a11942308f709ee73e0422c84551ee53e067c0846d22c911061ad8440a5d30d2404c9218a597039496552e7812a0572972c57f0bdd4b8e3cf84ad09da4b5c448c15f1122048c3eac82d0fa912e60838729084212e2970c73306194b7e25684a917bd14d628c853494cb12b42548a64a5bb16a42f752db8ca619442b352d99112233e46888cea5af14640af84ed0a614b562d485eaa4eb164493a52d39eee45cc227916aa5a31e043b75277869a00ec064927706d111063508440a59f0d6c1aa8488a59b18ec3b852cb8a4a1bb41c484a2a2873dbc8a18457224d11060608440a5930d643078566a58f01041208186a58b155c01181b2a587148429b430f868a0c3a960c14b01e51fe641587f8a57f01241bd52bd816e110a95dc28d005e082c08a8310a57317fc3ba52b78a46149421e52b58b6216b43ca427b82ce09ea959c35b016e1102958c733061d4abe1ad8440a55b166c02792ab8b8a4aa603392a7914a1efe44187bea54b038c16c52a382d616a40d74311868a0c42950c3450e660c4294fc60f0102085294ec7970d5e1d5212dc34904b5062e0b4858f03154a6e2b785c4a533197c32d85668a7712442584365869a0d9220ac4150a754a5e1d783ab07e20e7294ac56f06d131466288c5d09b6315a949cecb038a3cc2948c0e509414a3e1a286930d2e0c4a946c14b01e94a2e1a286930d2e0c32944c16500de07fa943c169047a49ea942c57506d520de4418836a507052c07c52818b2201240c45225815a00e415a8459243e489293fc8830f9549f60208182a4f701040c552798b0e1da4367527790721f3641587cca4eb01240c34f219e423cbc22a8f04a4e7154c2aa873ea4e3152c2a6873ea1fb16cc87e526f818a048a936c57f0b521cb2935c4ad0a6149a61a683d90aea0d9a933c5850afe4012932c72d0f29498e1ab85270a4a0e7292ec7130f29316623280c883fb01bc0fe480591ae2012558cab10c46189462c4ab195621884563525b82d201140c45259a4b215ec2bb917aa4b340142b990069f3707340e18f9aa4ab49548b08579234949562b9857522c54946060844485870d041615249806e0d9c923c063248b126c418523f806e0d9a91ec35700ae028c1ce523b858e43f291cc041030d48de0af89b6a46301dc1e1522f821e042c1e151d98a4a4784017810902b91ff647487fca22314642998121221f221c886c8e10fa1442e07280f88e5b1cbc3968566a2130264053418782d2061a0d8c16b0361440e03b83c4a1fb05ac8ec50fb8c160f141e080270e6a159a787cf011e360f4c78750f78b021c542f550b18e6214143ba508186ae029c02b809b0739413e08084ba9fb701dc1e34f638e6a10cc2674eeb8afe180c321488d911e22326e8c0f500ee373601f80b1005d2ff6394810705f125ce1a2873b115b19443ca483b8a42142429b47e58a460d1439e87948f73011c1bb47b38d42030414447b18a8e497431747af854211b405580ca8f5715c40bd47a98b4201441c247a7837a1e968e7859980ca130e3ed849b91b21ee2168c6570cfd05e62b48179221a16142c18fdb21ee058401e849b09860b440be44c382f244342c28fdb0afe491224dc7e10f5e20dc261849b21dd130e3f087af106e1f7c3d588c30fba1ea44568179221a160c87b834d0b0a3f6c01e8581222215fc88785690e9608b4261836b0c5e48c42fb90fc898705e488685812222160c87b857f221e16147ed85690a9e152c1e9923d07ba43f48859231078e491c25e86872211126e0bc910d0b0643dc2bf910f09860f4c87e923d0935130e0bc910d0b0643dc2c28581069a3f6c01e91110ad248b41b58f63088e00fc099925101b1126e0bc910d0b0643dc1a685851fb600f42c0923722210b460bc910d0b0a16047ed91110aa2153415a829f1ec642c405a91d1051105e62b485510a9a48ec8888eeb0f62130c87e83510b323f6c0b081d505a2413c2ce804d02f243dc45087a50fca066c15e849b02f60ad414f8f630dae42c224dc7db0f4e1ee43d941798b12443c24d8589221e3bac168904f009a16742cc8fdb03aa05843d885510a960864111922f210205e410987d9048e1e943f2819889373bac168904f009a16742cc8fdb03aa058491d87b1098643f488885690aa215348e787d90f4a1f94449819b24b60af43449259247d0b4677585991fb607543d884c321fa15a41688589221e17dc11491cf0fba1ea4456849b0f9319ac315449b9dd616647ed81d50f6215a41688589221e08a48e787df0f561f243ee87a9115a)) (q (ReplayFast.packedGroup 6 0x1b7c16153b181f203ec06b91de8fa313cc3e853afa3e222529d6c19d04b6054c16c530981464c229d5c23b05a14ea6041808923bd4e9e02192eea6f70d149bd53a5a2923da4236911ea7473be482c81bd1fdd4e860a680a6a73f18ec33f539da3be03e29cdc87d110d4e669aa8368a72f18ec1685395834e4e4e13f802ea3b302248ec53918212042c017538f81ca128a9c6c2cf05114e2e43e8852a7130434950538786fa4e162da83aaa7071e043ba53818dd21e529bfc3b326fb193c1f4537b8e6e0c3c9bcc69b0f294dde02291e2a6eb17149b9d1f10fb54dc63448892a6df223429a536d8e760c429b5c73109fa1dd29b4c4f30f3614ca9b3c605042147de29291f6a6cb477c079536381a6033c017536181aa03ea9afc13301f54d768f888aaa6b7010c1ba5359831a07a29abc25504b6196c10a53558fc620e29a9c4fd25854d4639483b309754d3e16e80f2a69b024c1f5534b8e7a134a9a4c6390acd4d1e0458085005d4d1626984d1085e145a9a1c15301e54d0607182d685071cdc141533f812e029a141c11105060c4a996c20324052396310879909f2040439183b30eae4cb425d47d58faa239299ec08923be03d299dc15301e94ce604d80a6a66f16a40d853358b120dca999c50b0a714cc608784d0a65f16cc1cd532d9056238a927d24f0c5d4cae0af8532a653026490153278a164b0a992d10f02494c8e06180f4a643026498b531f80ee024298ed10f0a654c6e39884d0a633026410193178cae480a984c66124054bfe07f8124a5e308f493e52d390c620d295dc0d501e94a964598886a52b20dc3d652858ff21ed2936c04524d716148fe401380261eb292fc57f0bd5495e32a83f8a4a715e497f524b8afe4b52924c723117d48fe04e8254a44b106434151f38cae095a8e1c82105f143ee06086a10515413e00a801f01b137461ac8dd098b305bc95d48a18af22282476c34925e1052628c814891d70d34925425982d60962474c16b2611239e1a392a491c30d3492447a7806a1e9a46fcf7325a5236e0198c5891b31e7c93545378ae6495a28dc5210a6d12e628d84b8915b00dc94a472f8e5e22b246bc16b24d923460b0922491930d3494248c3869a48fa0fec5fd03f922fe28d904e91770d3c8f9488f8af6494a3d5c1610f55220e1ac90fa8f5f00ec3d748818ae2497a0bac16102e907ee0b281fa83ff05940ff420182ca0802299c5190a650e161a78384858b0d04162419b82c6066a0cbc163032d06660b18198832b058c0ca43bb86a20eea160c34105810bde19f82f684970d0c125417b82c205ea0bbc16102ed07e60b281f882fb05840be427d82ce09f21b3c34d06cd20b601d91c286c70d341b1436b869a0daa215c35308550e0e1a783828977146c25d43e98a3e0fa2413c82d104d2076416881c909f223c4274859911e2162415c88f11011f8e41587e28f8320ac3e040139106004a43bc88310ed2196441886480a722ec02948b9917622e242bc8bb10ad2046468881090db234443648b391c2237a43ec8e110f92136470884c901f238440747fb91c21fea44cc8e9113121ee474887a90d323a4434485191d22142410c8e91041204e47488128e5722cc395489d9166230a43ac8b310e920a6459882890932324424480191922002439c8d910e5216e46c885a9127235c44947a391ae1e8a42ec8d710b91dfe475877e913723b43bf489991ce1dfa395c8db0e551a3e45f868e8a8f22642a34897912e151a44ac8950a8d224e44985468f6b22742a347ad9136151a029c7b500a5004e3d680128f471e8c00947d182be1464299888711c21f4407f812311be1c943aa888511d2208415082f8a5ef011c23e837a85f30cfc17c44958a3a125224bc51d092d126628e849887d7147c1f543bd86a20ef2216c353085914c628c85308a5b1464296452f8a3214ba8e2c46323894bbe1aa92f6a5c30d1497052158a46485220ac52108294ae63c192b8a3930d548e452bf86aa4afa948c52525214b260b692c8a5630d1495852bd86b64af2933c58324cd48ee2d9923aa4f705a493d527d82d249f2944c5fd251148be1ac922ea4630d6491852518d4249427edc3591fb548b61a6922ca45305bc9144bfd867e2ff20c2c1690309440e1ac91028f530d3c3d447b986aa1ee290ec35524393d8e2918f62a4330d2490c5209868a4822902c5912409477628291dca40f011490342578692095a12ec34904b9060e0b4818287f7149c1fd420f82da083a109c16d042508460b6821086f30d541bc437786aa0dda265c52309950dd61aa837486f70d541bd437386aa0dca1e4c35907910f0e1ac83c287830d641e046d782de1b5a1fac52707e90fce29383f287f3149c1fc42d5868e0b5216cc34705b10b6e1a382da887b0d6c21e4313868a0c4a186c34506190c2e1a2830a836705ac0d941af82d606ba0dac16b036908560b68214850b05bc142428982de0a22222c35b088910fe1ad843e835b05ac0d6439b86ae0e6a252c5250949128e29284a28943149425042d3868e0b4a16bc34705ad0a360b7828c850f05bc143428b82de0a2a10bc16d042d0e761ab839c87330d5c1cc439586ae0e521cbc357072d0f161ac83c4878f0d641e3444386b6110a24ec5250939127e292849e89a7148c26944cf8a46133a266c5230999134629184d08a73) (q (ReplayFast.packedGroup 6 0x33fc02287870692202c8f1854b0b1608446b38d391aa204dc3b783349017287467f8d41068e0d149e18d3d173608c469c880b143a33fc0bf92871aa3184c6b58787068a35143b8829b0e960bd459042319ad6287467f8787046a08c46b38d498ee2351414d8c958e962cd25cdcd571ace2e6c50e8cff0b1e4a1c64a48eb8aea23aa5cdca1d19fe01142c791e3068e0d149e18d3d101605548f38d4907ba0f4c1ec8d5f1aa2355411e823308fe351469c82f5284e1b4c2aa855b2206103420985e91ac619ac5cd542785de03e26abca1d19fe01142c7824123c535061208d66992b351450e8cff008a163c8f18347068a4f0c69e82331a720bd41a28b849453163c9434a1d9016287469e8a29052235041778c94999f183c10b4c95a84e287469e8a29053e35ac14b8d45053a333c40581b7192a00d46ab87e1239e15f42bb8d492886359aa13ca1d1a7a28a414b8d45053a333c1a282191ab704cc1994d57992a00d46ad8837284e35242be8d56a84f287469e8a29053a333c14f91e71ad528a6a14880b284e325401a8a1d1a7a06dca20943f0dea1c546b5857b0d1228a40bd543fa88250fc6a48a1d1a7a05541a280f5288a1f7c44e8b29090211f406a8d6b1abe15ec34486bd0e821d3419b8d44a88b50fc6a4880b192a00d40db817b02ea15ec2bb82271ad6359c6a294438902510aa20d43f1a925104a1354438ed21b42a20c4470b0605541bd804701e950fe4058c95006a06dc2be817b0fc220dc6ad8d579aae0da2a1ec695287716043694d57888e118c225845b199e355c6af80b7287304d48e354378ece1b42a19c6fd1665509e405817103d150862cd804f07094a6e2cd929aa83b169c1cd521f8d1a02bc2154acd81aa0cda50ec80b036e0d141a38287050a1ecc9e186970152355c6678d6b08b20ad401c857b243e05ea405c345068e202c67f8a1d1a7a0a1c3d993c3283a1a5c6ab8ccf159a35ac10c88d0962f05f4514c6bb144b22743ef4a1d901633fc512834714520a446a082f1192a508450e4acd868e0d245128acd068a2c5c53d81f31a72507e03a820e94530d1c5128b189017509ca1a8d3d250235245128d6b1452333ca0f803b08da50cc344827b0f96202aa1ac345068e0a1c142854d002e47f2a19d41d054234f2514cd6b068a0d1c9e18045145234f48fe82950b0a3504a18ca2705e150be0618d4ca85b1da419a541f868a0d1c05480ab050a34f2512d41f19fe32540e68a25141950ae3f087bf00d550a60aa80f8a84b1a5495e541fa84e28945148d4d82aa03d2514cd6b068e01148fe85851ac6289c59982f10dfe3502513c78d0e2d2896a0f9425283a34f41a28347285233fc148829d053e0a5c6a08ccf1ad6351417886f50e2a32546b19421006a15c49568d4d144e289406a86c9066d289e6ad834514521dac9618d5f144e116c2958d49073e3552514c34514520cdc09b92c31abe13ac5135429a83a34f41a3878d284e35ac1508295199e350492d82f10bb61c5aa13c155262a03d2a12d41f068a2e0aa11c58f23f950761a28347283950860ea829f1ac61c546b5541f868a0d1c1378d3d283b0a1c14293c30a9a1a5c00b8ccf23fa35ac15a8cfea4af104c92b541b96460c6c5c15419807a0d8ca0bd355239d505621c84a4a827178c33e53798d3e4de2160c6dd04de0b84160537d8b1a48725c9c41b0a711b6636286cd2531023e901825b040e06842b34087810e26b436c8b8f0a0e023a5c5c41b24251b665c286d916392e1e049937c8db3021c4d68327172a1d9c36c83fd07fe10145c3921b17211b6604389ad28262e4c3cf815f08fe11c426a86a50a662224467879f0db203ec07a82dd01ca1c1c2558b8aa8271b2404754118f1219f236cc6d90db64a445c5408f972a0c9c58e40878a1a2e5423f892d125e03d40438a8f064a2c72043c087011e477aa07c88d105614cc09e84baa77b136c391879b02be4da419393bca81b00d40e8857b0556502e03384c302f55026026803700ce49141b2540782321cf426753bf8f364efaa02c095012e00baa01c0ff0e4a0be2a00c32d25414ffe37782daa31b13641d983ff23194ff636f80dd05894fee2798124a7f3205c41153f79fe6073477e53f58fc61ed29f9c57d06d14fc69528758a7df4fbc0ed81cd1fb94fbe77781cf1d514fae8f084a29b9b01d40b68dcc95634fac5588ac2a7db057c08084dd264a14c29f5cab1190e189c62b5117a22e444c38091c0a22f1bf43819116a7d31b6c9f188d5111a21c429a93e7827e125a9f2c6230eb14f8e36d8706817702fc05d815c93d313bc27884d913d1278e27784f109d2278a9f0c01527bf007404853dd868a04340ae53db821a0c429ecc7370e76476c2b3538da1664e3297ed2fd0d6d4ece06e93b2a15f4f0c85753d780ea181410953d580ea084a9c4c32f271131a69ea8c5b07fe31a29eac405180d17ce08692b08be317c42a485f2a7a7027c0d3825aa7a3034406b802ea79f10bc25053c5a78a044c14253cd84760c429e5c5870d9d066e026819aa76f19849db53c58f664f1414353c98c1a08529e3c15f080a4da23abc7230ead4f1634f84ce97fb09bc5fe451d81ba14729e1c0b505094f0607784a2a77f14c49ded2a50ea9147628e833f0dbe09bc16193bb903a226a9dcc35b06b213329dbc0a304b54ed634b9278a767) (ReplayFast.packedGroup 6 0x47fc1e3882f097a0d9c1ee8cbaa8d3516c01e8347069232646598223239e1f8441b836706d20f74223946919755116139803d069a33840b388950f6a20f43f18b67036e33fe11491ce96cf50fc1a38349035a06bc025801d0aa632ac65783c507c622ea139c03d069a33840b383d30bee08a45b382730f5a20dc1b34ce1a87e166c6554b678bee0f4c01e817d0fba490c67f4273868a0d1c139827116cd2dfe648827982ce50fc1a2834706922dfc0db81d5035a06bc6898d171a6a34c4025801d0aa615542ca834d006e085c68185f904ee346c1e283e3117647fc41e882f112a230c346946b1a4109de2fc834d02ce0d141a383d300de0d9c41788930f4609e413b8b6696ff50fc1a28b7f288a380c68b8e33007a51cc70f83d306ce20e43f187ab239e0a7414b821919c2356c6f25473807a50fca2d8d7b0446473c3f087db0f7e47c433583470692170c2ca81b528df012c0335445a88a344c698947128de346aa38c037009e0f4ca36546f806e166c027834f02ce516c68185f928ce1eb4342868d1a4251aca36cd7f06cd51ae1a3834907ba34a42389469897a01dc22183c7003e154c0da5467806e013c4b15465806e517aa22c04f006a51142cc83450f56473c14e8297043233746ad8de0a8bb00d40278d7ea88b00d4027834f288a35fc4565445806a013c1a28447288a5174a2f87ab239e0a7414b82190446334c6ad8d72a8bf013c2cc545d806a013c2cc83450f56473c14e8297043233dc6ad8dfaa88700d40279442a88b166c1a78167068a0d1c1a494451a7a01d410c8217239e17d42a9855b0fb206d48ff8893003e0e14346848f255e3992a2dc3450692333aa22c075068a0d241078219239e51063ed91f11c9719ac2e14b7f868a0d2470d8e371a6a3a5401e804f16fe36546bf88c307a6392c667c077199d35fe41c8b818f82019a5bfc04f16fd09d6118943f068a0d1c1a48b810a9215a42a5854d0b22160c2c68589035e06d40db804b003a007c10b828d28b609d41b68d7f1c6e3a446dd8d351d2a36541a7859b02ce00d42fc8223239e1f648ff8893070a1a3424792af1cd135fe1a28347051a0d2410b8d7f1b46341c6d98d6f1b6e0d3c2cd8161006a17e411191cf0fb247fc44983850d0e51026bfc345068e0a340aa878d02ce1a246bf84a3255e5114a2f945d089a3892a2fc6fd068a0d2410b859b28be17146819461113d51163448e2f1a5a398401a829f09221134057817b288a10aa6bfce291ce20d3c3448167068a0d2410b859b28ca47fc4499461117636441f185f7078a35faa32c7d91a4a518e01a829f0f5551862cd834f28c509d6118943f170215a42c885830b1a16241a483470a9206bc0db81b5068a152c00e82170a9a007c146945b009600541ba82751ce238a41a28349042e361469280351cf205942cd834f28c236ac14f87ab0fb2518e8ff8893117617f42fc83e3078a391aa30c6891b55516e6638cc3195632fc6488c99193a17e41a7859b02c2088c344829f11261f640bb4275868a0d2410b81b7287e09d46638cc3195632fc6488c99193a17e41a7859b0dfa05843448d8da75e171213ad43f28b61e340aa84a3088e0d141a48217036e517413a8d8d0b361bf469a8e951b2a00d4335888126e6170a6c6cd2d1d16363401a8b7f84461e924b1c7bf00cd09d63c68717068a05541a38c2112c62e745bf849104ea3984677c47701e909d61a783450692085c2cd85c5113e47fc45d83e3078a33bc6dd8e951b2a09d46a4c5f9112533be2cd85c511462274a2f8d211a3634c4683847708de0f546a48ceea8bf00d4956545d9c5e345c6d18e37006a1a2414f86fd0d7628943d5545b8f1a1c5c0aa84a317fe301c6a684ab08fa4b0c6014b81a8b62e04118545b846251560aa83470692515495143bb8bfa0eeaa2cc1dd24b5515e9b7881aa8ab078407c54538aaa0a325c0c15501ea011c5c0837aa8a30d141a38a1c9a9315b41508d48a89f218c41f53758ae24dd43d54b818f1a50fc0aa84a3068a0d1c07c80f523ce11dc38b93c305e206dc0ee9451170232fca278cb697031e3438b804f170239c473c8dab1a4a513614f8ba1806a51325c0c345068e514c01a8d2d1a6a348468386fd09222ccc5d0826f1701514e027806709361f6ca298e911a5a36cc2bd829f02f5514e02780670f6e47fc2cd944b070a124473454518f1a1c5ca288e28a89f331c64e944f192151467178d171b4638dca27c6fd053e2ccaa26c5990f55512e2b686fd255951261078d6ea88f08446b74d498d123522a22c8650fc1510e3db8066a883123c9578da8a87f0d1c1a494278b6601740da5367a6ce509c73c86ff1ce1509e38187011d214d9e6e78dd70dfa37729a7c5e10e2d35ae1a3834907820f0c6b3c553003a06d26b1c6031fb5357e12280909aaf160c97b4d55897a3f6a6a8c76d02720ce26a4c6fd08ca1aea6a2c58d08f64722060c345068e0304350828c9a83180c31f47f3800600140ff87f304f934f61a28349283d34e61a2834926cd33fe335862c973705549a742318462353250ec697050d202e2c5824124f508c650e8cff068a0d1c9e180451a7a2e6c6b5880b1ace162c8f18231047e34e46a2829b05ea2c72405cb9b1ad60d1c1a293c31a7a1e1c3098d4910160d1450e8cff047a0cca405cb9b068e0d149e18d3d143a)))) (q (q (ReplayFast.packedGroup 6 0x366e2fe9285251136660b58347069206226bdc54924f535ae0da801523c5359e0db806699ff154c3234275868a0d1c1a482111ace083a139c27504e6338667085710ade344a670ce130afa34b2139c27504e608c25bfc5530c7d2c7e22d8d248d4f180c881461788c63492139c2730c2e1e343538b1f16fe1c74689815519fe03d25bfc6171666161c6898d2d28f2341c5bf8ccb19fe342c3818d2496ff02ac93b844708ae1b4c34a8d20963f34b469a8a2716661bf469246a784e6185ca1f878d0d4e2c7c7178e370e2e50fc59986fd1c512c7e1a3834916fe2c7c7488a2719c206dc0d682f1009632fca068dd699c300f40bd87e1106e0da42308e7096cf11b497d4b1f8f1a2c7c38b803d068e2ccc17881b702f61f843df947d198e1bf465b4b1f8f1a1c649b38b3291431bfc59946a7a85e1a9a0e8c03903a2502a353c2730c2e50fc6cc88a10d4e2c7c67981550f1a128c1d58e71167a12446cd8e60963f013c01e81d528151a9e35286a7007a0d342c38617287e0d1471781d502f61f8441b88ad088e32ac6bd8ce11ad62c7c5b34ce18b0e50fc1a3834919c237943b486d503de15540d74ce1868a2c7e17a83ab163d32ae11d8d38914350fc65f8cab0d4a3664353943f068a0d1c1a48ce1036e22840d681af003a154c10b83ab19320bd458f4ce199c200f41a6858702c21e1c0a78347069205ec3ec87e10fb647fc41b91f106d20d9c94d84470dea1b4436987670aaa1a142ad8695036a224c267804b003a0e0c1e383b5195d3666a1f8e0316ff384c65381d5159b00d4027940a8c33156c3674617868a51e430c8d131b3e185c14b829d1c3637845bf8cdc8c3351e4a1f86191a2e341c6cc8d0b192200dc0278da31a6a0a8414d8ccb1a1e09e40db8acd0eda34a42338da99afe0da2566c3451599368e30c94791a0e3664685834519fe332c14c8d0f1adf1da46b74cff8b0e50fc68b8c91009e00dc696859b02aa1e342518d2519fe1d9c694845b06d220bc8ff8385092234846cdc695016e11e49574cff9a4a50fc68b8c91009e00dc696859b1ad633fc417847923fe348424883849b330d1414a8293051e34d46658d0f16ff1da4566c133066d18661a286190d4e0a5c14e88a1159a161c5b38b7f1adf090c19a4d6b99fe111c1b44cff868e0d2436a86d10aaa0bbc0d74b7f807a50fc6f28def194651741b4844708961b5434a8dea96cf00f4a1f87690ece37946f98def08b60da4a2e8ca2959b228401e943f068a38dc6ff8cfb198e013c6bf836902660cdc73c876d08b63a12450c347069206dc0d785490aaa228474881d5198d22861a281cf1bee33cc3b48acd0da91a9ea3c943f1b7651d46d986a703aa3272353c8a1007a1a9c8e748a1868a086469c8d6f044250b46cd46a78b0e1f843ed883723e20da494d84470dea1b4c36886950ece36a42288dae8c3300f4a3c943f0d4a0a7c1558d991b4636cc13c81b70c321f843ed883723e20da4359929a8c33473c44082191a7235ba13cc347286109ce13c827328f2185c30c8d2d053e36ca30cd4790d4a50fc1a386191a2e34c46838689052a342c64886a7036e50c230cd479287e0d1c1a4829f007a368c6db9465035a06dca3d8cfe8c2f344c13bc29f1b3d09cea1f82731c06384c6898e170b36329c0ea8035288205ea139c279287e18643448b7f04ee345c719827303aa51cca318e1f0fc20f4c41b88c284e750fc7198273288a32bc2fc945b1af509de5bf82771a62330c01e859b0d12059c1a6804f03aa510ca2e91ff11260da41b3838308ce11541f183b51d02399472384bd1ad509de5bf859b0d12059c1a68345068e0d2430b8c91009e00dc35381b7035a06bc00e8553042e340c2fc82770f5a346c4208b6707891a9e2cd8167069a51c468d945b1a0617e4a3387ac8c2f1a241a283470692185c0db81d5035a06bca22801d0aa617e410b8c988c3309e430c8d2d1b6600f406086a71cc206dca234619869a50fc4508d171b4638cc0b0803d01821a9c71281b70d0e11540bd87d90fc21f7c41b889d115a232435e8ce10c32224a450d44901821a9c0db88a11a62399401e944788aa4e669cc817a91431a9c0db80c10b360d341a283470692185c690868708aa22840da85530aaa0a3401280b5042e332c681803b02ca17e494a836891430d341a283470692012c00e801f051a32442ad88ad042e20bc681816528c11a9e1a28347069206b40d7801f28a5185e01e81610b360d340bd88a10fc21f6c41b91f106d20d9c94d85c30d4e185c449427984f2511ca35547d809e019aa24d43f068e0d246cf8da31a0e36dc01e9465035a06dca3d87aaa88f50fc1a28347069251d4a3b94791a0e36dc01e94490aa651940d681b728f6473c10c8223288d51ee0db859b28815196a248553007a0d141a4801d042e32746b781d528ca088c8e75449807a0d141a38349035e06d40db801d193a51948e7821904465122a3cc345068e0d2414382850aaa007c0da5475868a0d1ca3a5477868a0d1c70d8a1d1b3d51d66d18a1d1c6d51ae1a283471d2228746d9427984f2384c5bfcb7f197d51a603a821696ff50fc717804f1a5a00f474581cd04521e925b3c3e3070509e613c8b7f194e330c1398caf28b62d9c2fc8c9896cf09cc65794450d0a1a3401e8347069251a40db81ad035e2d9c00e85531966) (ReplayFast.packedGroup 6 0x58c1a28349032606443da87a30bea01b410b4793801e09f230bc24903f514de7408230810f23446838d130a6e1e4c66586171a1e0a646898231068a0d240438d030f630bd446240879a1e0a64055834d28b634f46558e33010e346c10c8d310bea34d41e985750d122c2a3c9c8d11a2614dc6878d070f0e0d1c3d8829b1a6a3494504879306360bd41378d0316de2dec655847f0ee91e4e6898d0f053634d46928a090f0e0d140a78adf08f211fc69084cf1a524b0c06a8b1f13621dd43c98b8c963f0d1419389ac93632e8c5d284dd13612b7e1a28b88941300fc223844b08b6348469480b715bd1ec61a285371a1e23446838d131412342c3d88d0305ea08c458ac349118b092456747b1807e343c1a6823102c6516c69e8cab1c66346c10c8d310bea152c2ad857507a62c5458588c51a6a111c36a86d30e821c543d8859d1a592c56344868d1a6a348423c80b7257a1b5485880d8961708c40b18787068e0d24352874b0ee22b6c3d881931635021e69e8219010d2b863098244810f516c6558e331a3634c42fa83d30aea021a3c9c4b50ece358c69484b71a3514de4688d071a2614dc6908b0b068a1e4c58a8335066604cc09c91dd199634a45708d310ed2358c69a848b1a360a8425b8b5a95c300ec6948b0b0f0e184c2ba83dd0ede0dac41b8ae0962b090c58588c59a6215d41188c911b7601340e18da88a6f1e1c1a28537199600fc09980b706660cdc06c824308f21f2e239876e8a6f2c2c0558b15118a2b8469a8689054214dc3e54ae1915e0d145708d3d066a340c3a0876b0ed234a469883dd0aea17e410f862e95c322bc3fb8231068a086412182371a62340c2ba85f9049207ec57083370e821dac31783dd1a512b8611882371a0609241218d31068e0d2409c8d2907ba2b4c1378ae0962b00ec1a2927f106e2c5469a8b9b066e0cd409c8243163d2e6e3b58769163f34a469883dd11912c561a282a10f5e14dc08e83328f9715e401d83450d7a1d0419c811d0196488441a83688a6f1a242bc803b069a08c40b18243046e34c468185f90f9614dc6948b1510721ed41b585a107b20f4c68b8d1f1a360fb403b84bd07852c5605587cd01911f2e01d80ab0f962312585cb0b1a42111c1a28b1f1a5204e419b876b1a6a11b466580b7238d09ee402827a9617112c6924adf826a036255bc05f005d28266838ab71996282411882bf068a0d1c1a4828f1a1e04cc19982371a06092456f4a0984620afc16e8231031a0d1c0f281c114112ade0618b9a91a3234474a8b15156d021e01d834506d620e441987cd2486032c317811f064234a40438b88956f03046908d13068a0d1c1a4828527860a1c054802519961554342855b0a9a1a5c10b8d351a06334c55b8337066a04e41218cd71a521d246984ab79a6a34846898ccb08ae1e1c1a2879306921d0466b833302724774694848b0ede358c68d84b7173e2c2c0f98ab699af115c10c82431a6217e466b834d0462058c45788c50f5a18bc31586b70b4216741ec86650dea345c6968d1f074617a266bc45710ca20dc216922d096a0f4c7ed8d1a99a70d142ad8349042e340c69a8ccb0462343c159824919ad2c5674a80c10462058c1a28347069238dca288cf7050a0a1ca1a80250d0a156c2a68217162a398467d8e691b2a0d3494384570bf237fc1248cd31bba078c6638dd91d21334e1a482a515a12c561a28347050e15349438e3728a233dc1a38345050e15342ad8349050a009410b8b1519a6184c3c3877119b236446b94cd9846209241568cd786922b42669c61304621e1c1a48cd3250e1dc466c82a723e92c561a28347050a0a1c2a6855b0692009410b943519ee184ca288e3704621e1c3c88dbf19ae334c94381e30ee23364679867d0e9609243358b149b7f0d141a38285050e15342ad8349004a085c342943519ee184ca288e9504621e1c6df8d77250e1dc47428de0a3eb1d2c745c24915b536fe9438dbe9d0b0924159874b15b536fe236834d0c2608c40b187870ee236446df8d7303c617e46518df71bb322b42ce92949b230acc64a4cf7a8a223447428e3723ea202c67b846d1d1637641568d90a3f708cc69e4d9184620d141a38349050e156c71991fb1b213a2e1a68231068a0d1c14394350ab606dc0f18e3319863a2c6c8804d115a1674124882f2483201c0cc51fb84922b4274ac8d11d2a15e42b98d1323eb202c70b4e9591a20d141a38e610aea2874742cd3510163a52468c26d11a215f42bd94769d0306e40bd4ce7a5a610aa646c345066a023419b48d191a238dc723803d191a339c23682b52731339ea2880c1046239a466384571cc9323664680c119ce514467d8455046239960268da29b3315fc6cc4e47837208c266ec0a924ed234671b88d119b9382e22c86872481234613680c11c16391c10c88d11cc309b4a3b4e479a7a35dc10d88d128ed38de1a28347278538ce1a2834928d138be37f86ba9c53166c33485c29c4b166c7014e1f80ca4a9c2e14e038cde170a004c3e5001247ec8fa4deb8b36170a6ebc695255d09ce0bd935506cd08c6118945504e536ee01e8037192136de09980909b6749141b44da3806e36a26b8c347069216a40da804b254606dc0f081df1a16370c650857d007a35c43d24d998cf217a26b8c219043609d46b84273846209cc6cc81dd2851)) (q (ReplayFast.packedGroup 6 0x1d241b188351066227492186bd0c5e0a7c10c93771a5d002e6248e45084e002c0668c731c2a15d41e988e11981109e0ab80f51892391406685f718e638541e98c3b105e48041de850f13ba11cc7318e73084e520401b8cc09877143c22380cd18e638542ba8c491c8a0f4c1b1450f819a31247228c731c2a0f4c30989dd0f0a1484291850f0a22047409a813919ea1dc401d8c3b285a232461e8e631072109c3e680c698e714842918c7f18e6143c2889449286932063c285210a46143c28881390ee131ce63f8c531cc61ebc74980cd0c26312472287850a4639fc3b78453096e1d246394c7f98a6398c3d78e93019a184c6248e4513ba1e14290878b0a4639cc38b943508fa39fc3b784b70e9232142558c8098a7055ca3d80f4970311d4a1647af82ae479c07a448b97021ed2066c157019a122c3d794871c291ebe739815701ea122c06684471d1e312472289dd0a4a149c23f84791cfe202c73183d11a5e124471892c728ba3592245c0cd088e3a3c29085231d26122c73f87af1c2a15e4629813508e614544058e630e821db469786871bf200f463f82b1246a20d2629ce93091639fc3d78e150af203342238e8f0a4a148c67a8c5319fe0d6c92892fb1b6933fe2458e7f0f5e12240664c718a9233fa629c2b528a91ebe74794832869122e0ab80f51d1e122c70a8589243a39cc6248e4513ba51ec73184b70922314c71883cd073e395a245c4d5019a3a3c6248e450a42148c1ae83d1091603544058d2f0f5e2d2e5a6899b09ba2d2a3d7ce93053e36d4a3084828917385474984470a4a148c67a848b007648b41ad9251107236d43e680ab05420322066ce8f0a4a148c0668e6306b64944a15843f256e50b46da8cf5002e02a4342854d1d260a843d78e7f08d60dec70a857924ed1ebe15085210a464e9ca3f850f0a2238543a0811d0af21af497c87ae819b3a3c2908523285e3a4c3438c711cfe4e9c2878511257a38543a0811d026a37e42bc845519ea0acc01d945b019931c6a178e93189239144ee84b708a631c2a17ce8f189239144ee85210a4650bc73f84b71ce611242488c6f1c6214ac72b8c11073e522aa17c5210a4650baa45cc3d07a23852a44d221106a0d92a43c48101e952163b385210a4611fc28754838b124bda638c5210a4631bc3c58e730e2e12ac63854818a4e14944ee84911c624b1c6b28163189239141a887a3009a3302a3fc5250a46111c23684591c2a398c9778017087d314e290878b0a4639cc38b8c4f0a4612ac629547b88ee50aaa3cc55b088951de29185270102183c1e445138ed6144aa3ac697051551ce0619434a8e31484291946b8e821452a33cc69185951962c7927aa8c314942919366a8bb33040de9408a8b74be435e5455901634baa29c045031551263c292f7026e479c2c4877098c3055c07c49dd93ba1e3c3408c61083214945ff54418832511a630c78f02ae148429285230a4e3124722944918c6318426c8e7f28a63854a2a867b0b125102a2ac419288e5112a29c5270a4a0f2c72b8419181551266248e450a42149429183b318ea0ffc72b84191835511e2c4921ca88b1e3c33e543582ae03d2624c5230a4e48c24eec5210a4e2774a1a8e5718921072a21c70d18974b642964c499982148c2928c4702ae149c73980f5189238541d58037258e359402680630f8220e46258e7f18fe50ac636844b1cc531fe223847f06d215e47494c4b8a4a148c2908c7509d213c463680d513c9312673985250a46148463a8c470f16479c38b8c7f18da035423e89e509e239fa4eec5210a4a148c29389dd18c6510c62449dd9896149429389dd0806101461b49dd82ae277407a4c3b88da115c749942d1cc5277662587a10a4a148c29392311c8a27741d9944509ae137461d80d513a951162938523246239144ee83b30186149473f8135288a27524eec0c30a4a149c61b84d91cfe04d44ee944582024442625c5250a46149c6328c4b18ee510e1d992311c89510697b80f4a87f2354465818d111a204c162813f0a6950d629085250a46149c63a8c7708063182a18c0b7088950be3b3850ea8571494291942aa85b1a5495b542b816e10fa9b3c35b24a14cbe15a817aa5a7148c293860307814af629085230eda143a953c79b0eb14a5639e811906214a160b5816903cd42c602e932e8817102c1fc4e9ba5b21c1a74cc2e905b1392e0ed8e4a9d2b01440cc4e918b523542742ce85053e0a8474c4e859d360ad47534e818b4e0e62734c7310995398625b8c3c9bbb181411c86469bb318143214dbf8c060f126d7c6b70c4216fa6d4c60f078d365608784d29b23166c027838290cb21943fb4d51858e06ca696c59d033534862cd85c49a3f50ac8e74d1b858e0a2268bc0e5093d341e03f8081062133ee2a5854907da0e6400e83c499ef00f40be4b8d815e0a5c13e8b8d02f9202601c82f5015607fc3fa87ef10121f6413e853f02f91fa60cc826910021fa265fc231068e06dc0df81bd05e21c5465f4cf3807e036466cc0250121335e6f982971b5d334e0dc91ce96170d1409b8b0a99971f8441b8ba5807a4fca5d1c231049236125cfc243068a35425cdc34528592e3640287d8971308dc69e47d3919e1f4a56fc0af15bd2c7e1a2813916171dac19b4adf8d1a10b2504c7671363161c36a48c587a617dc31741918462) (q (ReplayFast.packedGroup 6 0x52141e889dc95d3124463c4ae79cbe0f4471e43b992e200142b89435139a161c2918b330f5e358c573834d007a05ec3ec87e1106e0d9c1b48447290a1b4c34283b907a2114471e43b98ae205844ee8e430772224a573c5231ac6273429085251c0e3834a428e11096e2d8c5af84ab1c1d273623c942a92e3073c0024897858e0a1a1dcc5230a4e0ee41da8b528f5b15c40e78e028927148c29383c083170f9c002818b0926202c67c8d4519be1e3c2918527246233941e9867d0cd62f0a249c3e70926202c67c449387ce184c24987ad19bd124e1f385270a4633f49188ce5000a1e2c2c88ced0e2e1bf494384928f5b0f9c293852319fa48c467285f706a225c4002856d19a20f4c44b89cd0cd625b43d649cd8c26511244bc3e719fa184c4b880050ada1e3c33e85270a4648c467285f706a23344335896d275e16fa3d6c8970f5a490c41b86290d5a0d8a4b8c5250a461a1c3448ce926ce3352249ccf919fa1e14291852719b61dc43a58c6b190a0ecc62f43e79016062c09a85210a4614440c58e31000a1e3c290878b0a4e11fc38b897112ea19ec1f38e6b1cba393c37e946687cf062c4b883e7092525c623f813500821e14290852312e214543b8823d250e02442a4801d24c5124e3c5847f0e2e04d4002878f0f0a148429285230a4e25d433d8493072a152494386f98ee21452249ce231c6a38e471586690dfa30c21f3c78b031611fc38b813509aa00143c7837d12e20e0c24984911cf639dc4ba867b1ca60f9c33486f9186125d63c785210a4e19f420e43e79cee322c002878f0a42148c293867b1ca619a44e68c0d1856309408083e702910e0e3c785210a4a148c2938c211392302c60d8c1d0f3e040488883fd0cf60e0a4b8c47d07551d260b2856b1a91062e3c2880b03161dbc5148774831725c440580050f1e1e140ad852102a2148c4ba8c6117da062c119867d24060c443a48c510b1e143ca2c8b0f1d0635a46fe8d931b72092417a8ae709b62ba2587c1510f0a0c440ad878f24062c3c6d88df51b16358433582f504922baa587c15b0f1e480c29085230e9e351c5878d74831701140c5874918a12c3e124866b161e136c5894c519d2e3a1c3a78e008e9331443a4874d17da37f2628ce830e9637d45f6c23d158304cc19e4ab185120c4a4bac971101600143c7867d12ea2b045588e830cd62fda560c52317d92ac610c85250a462ac433592bd047a08cc6248dfd1b263924560816506a20d6c928947b18ce36e470c868505ea15bc6cd4ab18a42148c62849758f1e19f402280050f16062c4ba8719156219ac74b8ddb0dfe2fe2558cab10a42148c6418c5198a2321a558ce831d0e375433586ff191125d6022818b240e4ddc0c185690a9615342c881b718ce25d47438d611c2232f472f804d08aa368a4bac15b0f1e096c29085230a4e0f044ba8ac1156219ac628c4d918a12b0672484b71ccd25d65608c8304c22c424b8c80b000a1e1429285230a4e334467c8cf10ad64bec67e876f0e9248c467283510bee0f544b8897518aa12dc674925119aa1a2444b924319c54bee678880b19f200143c787850a42148c293923119ca0f54a32823d0eea19f43358c508b834ebc2e052f988e250b230ac6150b7d4bbe2ce859b19e94afe3a486b68fd309243f452bd8a4a149c2ce859b1cad1e9e02687a6a55736842878e1c9d2714842918e92a4c3164495f522d8eda1452028c3e500a13a4e09b85109d1f1adc31185c69cff167402681c9033139ce2b892609cc71494293804f009a395e71a92c71ad1144e09b85210a4611fc2894e458c0a0852718c473285538562fe88929bf316742cd8dc79a024b1c68c4a0988fe28226c6c6fd1b19338e335862899a31494293859d0b3633449638ce29b6b14842918c27185a305c26e80d5139d363e29285270b3a166c6a992c71c4134be29285270b3a166c67fcd4b258e381267bc04d255533d629285271aba4b1c7154cc183aa51f263fc5250a4e35b49638e3898cf14942919430989b1494291852718f2319c1d98c4c98e7011c97749dd8a4a149c2ce859b10c335849638e2c9093013465e4845896e2b7a287c697085b02d414544279bd20a5c6a98dc71b4e0b1c8e944258ed237721dec57d19ed0e0e2908525183a100c60f40cd884a224a028c0510b420e0a007d2d90e15002e08e946a800b312472280cd0bee31cc70a83d3001639fc2138e63096e1144424850f1d261a1c216800f000a0ef442288c88a1f109c731800b1cfe312472284b718e6385422880cd10922b7c6da850f19ea474c63f89dd1a5d21261e985f710c2218c4248835077a000c4644c7f8a1e33d498a815718770ba407c49dd8a1e33d46398e15001639fc2138e6308a2312472284b7019a15d41e985f7007a232441788332402217492183bd15be01bc6da8d8f0d2e02d414582fb1bf21d3c116862e8a1f31cc70a800b1cfe109c73184511892391425b80cd07a617dc01d80ad119220bc41c920110ba1f341de8adf018e01bc6da811d023e363c6fc823705f60cca213c00b1cfe03346248e4518e638541e985250a460d6c9288db5084e33d401d84690156232441c87cd018e032408f82a1053a37e47498a291a5d109e292852306b649446da800b1cfe03346398e150aea312472283d30bee50ac0688479088e111474986850a9a) (ReplayFast.packedGroup 6 0x1f7c44e92bf13ba11f46404b5b8a7a150c41c883510621f8c44e91f11d1e473a573c5250a4e2b9a19dc59b0b3a0cec67a488f83ba4a02314c1d502f515060c58844867716742cd8541067631fa2a0cbed0b36167429e85250a46150456089cd285a11d434a8cd11a5e337422245418f5e15022dcc49b0f89032601c80c88a832fb429e8d2f0a8216e423f8c2519a116e62a08d2f083e2fb42cd859d0a7a16d424280c3031621143f681d5131915066978bed18c214f42a085210a4616d460689dd184e062c0cb8845257a00f43f68b5d16b6223c1ee85b909b620cc9218628984f14f4612c0ad24ed30362908523286a300609a851097db166c2ce8447180231fca168bed1582112c6974c018b361674226845d15822774718943497db111c2cd859d285a2b042248d4513b92b9e6d292c71a7d2b0629285271ab24b1c7134a6ba8de498a4c6c5250a4e32b49638c96911f14f4291852706ce0f4c9188d8e86771a942cd859d0f1616d419d47f3807e149429392c724c6351c00e8db6884f14942938dc5258e350a19dc717286633d212ec1d528c5065e06683b9286a062c00285950b3a166c4228c7f032e353c69f92630096073ca268c96832f00fc00287850a4a054429392c7032e181411d8075042a36dc18741978b36369414f85231ac6363c2a185410f0a05441898d7d00de065c6f382f5044207fc3f987ef0fb2223a0cbc5210a46090c099833b0eda277410d8a87151213744c640cd800a03342ce83b90b3631fc2ca8427286a00fc0cb8a6b048604cc12e8d4f27be498a535c5710f0a054418893c3058e353c69d8d4724c60884158804b039e325c503c177006a16620cbc0050b3a166c63f85950ae218140cb823b00ea353c10a926305f6012c6a381cf192e0ac4486c035281503360028427286a0ee4066890d140e35b2529c23b04b64f5a503c1bf0a46358c72694611cd60d4c2b88161199200d402680670f6e126c40387db033234b48e78247057a086436b93d70d0a38546cb490d8a46358c72694611cd60d4c002857102c20634163819718fe1b5c6cb86850bfa224c66487b703aa1ee601a947c819b0ee4066825da86a0b1c36b854d0ab64f0c2938525258e02d4a3087850a420544291825d0622090c09991c70f7248b424147b98c861ee4a2083ac84bb50d40cbc23b14a64f5a066c427286a0ee40c580050f161c5c12e81cf019a18149eb8075048e085417d8ae7032e00d402688a380ce122e0cc81f5900e1eda0cbccb915823292066c5231ac600142b8816128c203346ac8d531a7635741a986870bfa3632066c5231ac600142b8816128c2033437e8d871c82397465c83510bfa1a1c01a804d09150336a3080050a4a148c2e2889f1146201c44e8a07057a0ba4696819713f6299c535890d193632d40fa80cc940f02d43c281510dae4f0c342855b0a9a0c4409991c7088e1adc3a0864684bb08ec0ad878f04ba00142918d630486073c0f48ae7140e0ac45f64a079aea37c412486fd140d2fb6291852714222ccc50b8a130dfa0ecc7204ae79a8e3574560c2b128651fb601e9398884f50d4a3083b9031600143c7815b1a6e348c2b68687084e21143f693d704b6294e03a803f016a05bc3c582c70dae1584017819f0e2e0bc2422c5250a4e37e23f6c5231ac6347468285fd02ca15b4a308d230d0e109c1a980b511261ed444f88c10ff21fb409991c7088e349c37e85bf0d6e19943a086488fdb34142918d631a3a1e140a88d1106224f0c1638d010a1f059410e824903f9109e2918d631a3a518469183530f0a0544121823b062234149e181650bfa0af41638d010b3a071412487b50fda065a1dcd435031600143c281510a4627341dc8d231ac6479ca428d1d1a2a34ac2b783d108a20d8c417885d108a3424287842714a62b0412193cc95831e140a893d706221da45604a53a3a60b1c3c7815b04b5109ea1a91d30d2e143c0b7818b007e00143c7878502ae05443c58d0d05b2109c1888605047601d41099395275a076448044278f162b9a1dcd435000a1e2c1dc8427290a294c6ea8291054636c46fa869715cf1c7493c4a53a3ce5214708803d139a397c2b885871cde112c1b4882f1072201c3f18a530ed222046ee8d8a94a752144ee878502a237d414b8db10a1e474c18882bd058e181411d8075042630346b04427877200142b894350a461ebc6b18ae714a6363c703803d08a20da441788391062201c3f191f117da30942138de9037e0a5c8e78da7043208848e98d81057a181403a8c01042530962918d630b0e1da44408ddd1b012fb66c7857103a60a4415185c51b4e37a437a93b495cf148c6b184d5000a15c44e68e0d15ce00f41b388390fc62fb2606c1bf1803091c0cb4bed939a001465a8e7317da089c6f64bed939a161c3b488811bba360a531c133238d294e3d784b703162fb460080050a421494291852707564b1c0f481cf14a6298c1e88a691c1e12ac2b88d2f1952352c0e7803519ed300629085250a4630446118c1b18020f442778e0f185212ac3648c2697db11445f64b0f8f82210a1dcd435000a0ee458786f50ae2161c8f38d2f039e171445387e302ee089c10d8de3084a35e25f6c4491c1d2c3e1dc86f5286a00142918d63039e2c3a5a9c45107a23982587c03d0ae205ec3f087db106e47c41b385c51b1e))))) (q (q (q (ReplayFast.packedGroup 6 0x389e0af93fa8fa30c6c3e84e2388c235b2668c5a319a1313605e8c4c939b13744e646298ae218a23a1c3450e8523162ba88c49c2b024c9bf4e03820e4d420c4c1690311236628c88d89b7315f46dc4c8781d6321a52ec44714b937f601a8e729bf3038c74c440b8caa102a6eec6e92829376e19094029b97057c9b448ad869a22b20fec16503f9372611d93d687cf030c1f34dc788f250926e2c09b24ad359629191dc8fe71fcc6b24db9807a0d9a6dac227043642326d3c8ff04be244a6d2c33d021a0c4a6cbc56f1185364e021931e9b1f16449434d8da7de072c0ec8eb89aeb118c1b44d6d8af20da26b4c4bd078d35669ab820e9aa7158c2b091e1005e0e2c2514d49816203626a1c6f1278134fe2d185a50f2934ee2c1921c99ff140c67f4d2f8dba0b0a696c1e50b0a07b2038c07500e2480a67fc42f19ed33e63d0862127e24f1a67bc10f099d339e3c487830d464b6a671c5570a9e17a266ec05b072d33462ff857f0acd33062d5839899171e443c4852501da128c644c05702b9321e0d182d8990b075c9f74c8399063d6414b8f4299070abc14c8fce9903025c0ae4c798b3a066263bcc77053e0a747bc4c779eae0ad48674c6d98da439c15a8f5a98db0a7c14e8f9098d7455c14f90be98d34c5492d858504f1314695a91cb036531360a8814f26f20a2a623c5270136057261ccc3907ba0f4c8994c39a2420f5488d4c2b84de0ae2613c68103d2194c0da4c25a4fa078c4058682983f19642b344bf80fe12fc1e34c1b80ea08525f6c7830edd29ae044808326c92976227846508c63874a168e0c939b04044bac15f024921161e783e5187119ee1a791ff11260ed46c845bf856a0a84684438389ba311a057c7af015d074e248844918d902be19d834f032e148c29385b517da15bca39818b286a0ee44e681d3015e349c73b8e5d1b5a058401e868d0706224c417836707a6124e9188e40870717d42fb84931c8102be0e985b528e650d44e6833b07722fb41be83ab0b6a062c19d834f07063424691867b09221a34057844b19cd0e0e2da9435031615bc01e8845105e20e4418885d0f8247c42df8383198232d464f86698922487a1c1c6f5286a116c33484a9026a0e0a422c5210a460da42238c010cd119ee6498d23089622b22dfc56f032e4a6c2df866b14d519a6225845b1cbd074e19d837d0b6a2fb4a39818b286a0ee44e687f323a60b1c1d5878b0b6a1c742b786691a4e39dc6e9803d03a619ec729884524d119ee2da89748cd316d44ba878f0a42149429385b50cf619a43818c21185a31a42488e4e8cd31e3c2da867b0a4a372c6ed8dc9092219a460f4a5b94b612ac52e4c158d2a1112606c8cf0e0d302e34b8d1a97db055c9918e0f06761e3c29285230b6a062ca1a83b91a2a273470c8e0d09222fb423f8e111892381c25b867d0cd631da5f6c5711c1e0cec1be85210a4a16d465483ab03aa00d460e8c0f095a4ab25adc039244605ea560d2311c0d29ae69981d5198927763cf93ec908b20c48f88e288fe7357419d88450fe6352c29285230a4e50d4a3d8c491ab2354c2488c0b18360ecc5ff47f3908a0cec0cb878b0b6a15bc4ee943514d63564a158e3108f2111c6b087170fe636d2535c49108960da441791ff070a013c64b49dd807600f40c58d00908b21149c3833a908b31246a9833b0f1616d44ee8d611a8a1c5c3f9884514bf4e9c64049dd808631246a989dd274e35a41ea878b0b6a0dec2a6858d256e1c5c6b687f31ab2113462149dd9892354c19d878b0b6a50d4a3d84811ab21c5c3f98491189921162378c4d092235623f9cd6d0dfa35723d6c2fb24050cee19d84270b6a2d6a213c5250a4e371a19dc33b18fe263401a8571032e16d442287f30f5a18a412e82b505562b9c06684268f5b0cec63f898d03aa15c40cb87db23e21eb42e24845806a15c47258229114e1f8c73947f38a4a149c72b433b8fe62b041a9898d006a07542b881970b6a51cca1a833b077221142408545115a20e441887c123e2392c7318064908b16d43c79473131a0754a1a833b077219f40b885250a4e211496391e71c6a0eac3358c14908b16d43c7867d03d235a43358a5e8fe71fcc63f89cd28691fce4c681d50a4a148c1ad925115ce518c3ef889d053e1a242b8833b0d761eb637e8cf48a8b14942938cfe867750d429085250a46149c223942b15820cec96385451c0a11446008e2c8a8b50d4223942b1582479c2a2433ba86a111ca158ac10676151663f844d19e90ceea1a844728562b0429085230676352c2288c011ac10cee223858d23910a4e2b881cf0f5a4dcc0bd41978b3a166c4c685b5032e07545ad8844832f0cec2cd859d0a8a2b9c0cb829305420a6414e8c7f1a8e28a442242938b2a16742cd81971a9e1514573833b0a7a16d40c59435108a00d414b87f314d608643f091ce832f16742cd854515ce0a4c21392ef17da0cec29e85250a4e16d49638b5b108a0a7414f8297286a065c63f8de7257a144c4ee91e71a5e0f74114941896b7055c2a0d32303150a4e19d85b505220a4c2a0454582ae03e40ab93230b36167429e85950b6a062ca1a8197108a4af401a854518fe474c1638d4f14d61f848e78219045a1fca535c5950f7e29aa2a2c5b50316211401a92bd286a4bbc5f6853d0a86151435286fd16b622b46978229239e) (ReplayFast.packedGroup 6 0x87485580751eae084c83b8661038228bc51e8a3b14721d1c3a286f7145a1dfc2008a7297a71e2438c8aa1222e46e22e0c5810b1e40fa0f3c007022a1e0c3b881e71cc6410c74c8115043a3f042a59205200a40fc2ef8bb700ea084c330878306521d3481d89b31836022409a920d0b8210747a3901b0a1213fc2368bd317760ecc5e44e99800e04543c1877103ce398c821903f0bba3a627bcc6710e16233c45b4e9f8132095274ccaa315421abc53f4e638f061dc42a585850302228410e90ab1a0f3a7c60d48a183023a7c4b641e78f061dc400381150a9e152c0f3821d24fa410c7e080751836084c330825123ba143e10e8fc100ea1e443c1878f04ca42fc0868a2d241a28f4517830f203602243a683b302ba40ec51a91e109a6140c22041e78f061dc4003811503ce410c54f9205200a40fc08a850f11423e9a53ac88b14e722e433848a193de070c75d450f9eae3f042a585690f0627bc55182631d7629e401b86610a1e2a843568369105e1fbc873901b11424a5468383c89143398c83c450f8bb62a420f3c58513de079c83b81c31e61079e2c28f57240e42ac7318a8f05ea439208ad1510b0a3fca003c54b0b6a001c08a866b0d5608ac10f850f0b1e3f647d7807503b2084c12781e713f1143e08a80070d56087c115866b0b6a152c3c187890ee21c642878ff51fb23ebc03a86ff03b2084c539824f03cd143e2da87890e32087c115866b0a1e0604450854f0a962fd459885c705c2425c5bb807518364d0464393929143143c10f822b0a9641fc30dc0751d32084a2e3cbf717ea1abc598450f8cd6143c0ec8a388a1f087c115866b20fe3d5c82681c514e90456003854b0a1e04542c6858f200a3fcc7ef821d03b23f0403a8213048e093c94d8fa6822b143c00385b50f121c6408a8ff31fbe410c10e81d90dfe3f0451d8bf503ce093c30d41158b6a1e2438c87830ee2045410e85c723ba09844508c5d98ba3a661278d2c98bb2b441928afe9143421485682a71141171e08a821d18ba28e40ec85c71eae421262ec7830ee2099492841158b6a1e2438c854f0a9a1e0c8aa90f30dfe076451d818116660a5415690bb1eda02d42168289190e00bc08a8311041625be5fa861b84c22bf2287c0070b6a1e242878fdf0e3a40d43818aa08a1f16d42a587890b1e1c64287861b1a5a1e0c3b8896d0f061dc453f8aa3064e263c84693da8a1f16d43c4858f0e32143a4b6ca7f112f2a3c18d8aa28c37455487986ff1541171e0e281d920a1143e54f89ef0b7a2a82003c5b50a96488c28786ab0456087c0038e991f5d170695680752212084a003d223036e143c35585910b1e07740c08e9f0f061dc410f822b0a96170400388971efa171c1e98c1b2115171e2a585c118363b347bc9044800f0f6400345c19836421a003c21f045619ac2b48c5d12da25bc5a7861b0b8e001c2e04e739fc60f4c1ec8fe724ae3fa2355c66b153d170689390530d561abc2ce85c08a1f488c2da854b0a1e39cc2c78ff3043a3f0474cc0750426093c0f44e738a1e488c2da854b0f061dc47398ff30b2608747e08c1b1efe07a2739c1811d3e07742c881b705ba152c739821d23ba098460d9047213a258c76a4e738b2206dc2a5912524163bf460d92632129225e60d8e608a1f488c2da850f112e07a42a6854b0a921e0c74c82c70512007c08881b5049e0c4244bc50f0b6a07a47f9854d0a9639cc7e0889720f341e47ea50d1826a33ca83cc2f5151d3e464098f909eff1e0c021908d2559143e2c781dd030249a454f866f20f2143c74fc54d0a961e0c3c792be8a1f153453f8f7f0a1e3cd414d82b31dca10b474f4f7d8a9615241f7929f0cc648fc1e2450f8a9a152c60d92571efa143c856829b056641f42168f4e8a1f092428791e51cfd3df68cb829b056643442168f7c9eff469414d82b321aa10b47bf50798f0615342a5878f20f24a0495fd2ad00ea084c0488251021a0c3c9ee82c9257b02e414452ad86224f6c08a8090a50329fc14d82b3209610b47a552698b2206dc16e912524163bf42a59263212a01d4109824712c5498e1248962a44749f4911866b13f2071454f822b043e3e647ab8fae93f3152c3c1926313f2295c3b8822b043e16347f18faf07a60f6460d8fe724d23fa2911d27d244649f47f9854b0f0627bc10e8fc11eae01d47d38213048e4a043b8858d200a4a6e75d8963806e01344b15281a4fa49447f952698f060fbc68383c492c739fc4b187eaa4c727e453aca570c4e29d292bc3ef2205494651e832514192d9e1508b66800f19bc2a585691ef2001c766824727a9171e337856920a6417c7608d97106247c42e386fd20ad001e2ce85c3113e22944038837000e0d9a911c1db1d75481e2a6854b0f063d5c74c8311058e02f414451dd97ee0c9459850e7848e093c0fe8fc0a19f39fc77e4f578a9615247ab50bf947a0ca44c14045808a060a846c24f27a93e4646587069ef300dc6cb8f5b809a35fa7abc24f036200741094e998f060c34187824f1d1f01f41094e73849e0842731c54d0a920b1c6a8801f05193986730822b043a429a730d13f043e42325c6c68d1719202614c88089b370d446cd408fa532023a72ec4ab27d1395e3c193d89aa71ba46a94e2f8ada38ba705c2b31c15392e2b58e4a83a30aa40e84e4f80b24e32714c79927c9)) (q (ReplayFast.packedGroup 6 0x45655982950a96152482881150cc61aac9ea840d25dd04568288ab3052a001c330854b1472488c5e18f57241a04543138bf7183601d419780910086164c3b586f78dee406c80283d12075045608a903ea5f70ffc52b52ef9496488e90381db244640fa902d20514714afe02e81b09d473a8c0e28eb8a0a32acc14a80070a9615247ee9293081a4144331529ba48a01aa828c26504c228b4312903f1d7641447d38e7f009a1fac3df8068a0a315243c1878f0f12420c82888eca1070164841529384ca28aa940ceb503863e82934d035043e3eea931d29108f24c12928d0330cd640d291fc66b2447087c7df520b843e3f0a74cc09d1d31481e75d821f1d4947767428ebca11b42348e0d027043e3eda559c0070a9615242c8858515660eac1d783f123810fbe0a683ef04a92ace55980070a9615248ee91c18cc647049784ab3a40e001c2c7927d030215342a585490f064794331809b05d23dfc9ea906f15660c4c3b781390665481e2a58549234a398a902c25f15f51476392851ca3d73bbc33151e58cc210728cfd19f0cd6468286ac66121a9477620886aaa38306040ee8bd2a34b02643309117883a029a88ac7890e39444e3cb86af0e0d4416908815c9ddf026c20680a6852b0a5454f4c5da7ba02247be461b882e1aaa14ac2950c3631747779104a20f3e3c55051058c36153c2a48acb21ff03ec07c803f01c23df407181b298bb07bc62e878913de29fc172871d154143e617d8c1a9f53070c7d4448ba8fa168424550e787a6230a872c01520dd43566608395003a027c645935705fe0952420c7eb10821ea2841c2cb03653f76841866d1fb9420e81f866f204d186e00387910f1e186c54885df0bb62b2c178809901c60574828d06f007e03d2475c3d31d61186e00382950a9a152c2a48a910c3607a4828903f1d7219b4812840d0cc6093c0ce8fbf20ee17e41b88741207e164c801876b006e40e41ee88eaa0a3186c0f4854d0a961524335866f1d76409c206866320a20dc62c683711ce541460db854b200a00dc828806aa0ef1534545461b959602642a587910f1e1e24841903f0c36400c2c683710e2e0bc40719076a10719ac75d81db13dd41e61f8805d073141de0ae906f80e604bc04850518f6e1fbc8739019a206406a7eec66b20493bbe2ef8a909d13013c6d14c5d9fbe19ac7ee46ab8a96152474443ef85fe01f49ab4295953e317414a866d0d5616142c78591000e414493e818114fe152c2a487910f120fbc7c78e8d1bf2038c9a08333033a0bf4623866287df152c2a4911521f2441435790191dde198c9ea803707de420c87f85f907a623aa828c5850b1e1e2438c8aa0a03315347398d2c9f1f0b845464f7f8f221e3c144828705fa02e40ae4c5da4fa06040ee854b0a922f4c331809b18ba029a7bec15323be3a6603a82549d1b04e45f6850e959727bc1318a788d571aac14a45c18dba1c1a14ac0070b82161456591130b1e47042a68a7f052a0ab48728f8f016a47441444acb8b0a49f479881dd20ee01340c081b70b1e47048f5854f0a9615a42a487830f1e2f4c331809b15961dbc6d1844708da43447c748d394e6234a2e0c5c1153d3a268848e63a672198a2e0c0070b821e242c2858f0e3219bc2a6854b0a9201049788d2d1542398c7398c5d0cc539ce3c1819d049e2a2c3b781390666341c0484e65809e1dfa731d1070dfe4692683c02500e62ac2545c24f0f061e3c3c48335067a043454588ec8b8349f40c081dd036e19bc2c785910a9615a42a485c117a6198c6838a7f15421acc548840d22c241bc7328f1a9a0f19bc8d28c5d881a2a42565c33515960cf25e9c54f0a961e3c74f8099183601d40488acba7524f72559c54d0a961e443c18335067a0434623808304262a2e95e831293f302ec2224747952a2a6c549874589c60ecc8ca45c18b1e16140e0c7890e2d04560ed9292800f152c3c18007022a17043a3822b043e2a2c7f88fd91f5e160403a87710426093c3a28d2d0456087c7d7854b00ea084c1278f99038227e2545c21f0456152c2c2909300ea084c1278d2d24f91d1669687448e8f001c08a8747153e1e0c5458ab2801f003c29a4ab38b821e0c7ee81e715461dc43638aa114fe0b940f789ee951716043b8850e914306746fc47478f06163c3b8850f153d17062e085810b1e3fc41158a9f0b8216042c78ff104561634801854b0c3719b4812925715260f4c80c45c18f061dc430d85c08def1bdc80083d51ff11bde1e983dd202d186e1158a9f0456143a2e0c5c10f061dc42a585691fe2160c7f1861b043e3ebc03a8213049e3e643a381b70bbe3aac02686f71866189c3bfc03728d91d1e3a28bf70e8a189c5e147458c46099451e461b9546160c0f3854b1ce62aca2e0c58524fa060430d822b043e170484946f78c4618945e3461b8f061dc493e88a10b0a454c3c4850f15962a2c3578717159117062a58d068a1f2a8c0f3c62115250456003854b022a17040f386f7207e143c2ee8745043a186c7e047459fbe410c55087012069143e00381150b82079c37b8fdf20861e0c3b8854f0a961d1410e8fc100ea306c7ab82131f4e198412881c10a1e28e23a2cfdf20860a9c53f46f78f061dc42c291c122260a9c37b8a7f23ba08741308c5d21551bde88987890e3247047448e8d0f061dc42a5864b17a6) (q (ReplayFast.packedGroup 6 0x2a2e10d8229044e093c0ce8a8b21293bb63d08a750a6939ce54f85510212001c0b88a910bbe07a42b481b71a3e153c2a6854b0a921e0c77786630132067c1278eed1de24a5c2c680431ce64ab43b8896d1dfa19ac77d4ef18aa2153c3c8878f23ee4c14039803f26c63522776c54f0a921e241b6859324c64a5a774c6b31f213b2e8fb93051d4301cc9e84e9d9e4e19ac7944e95817a057268fc0351a3d3a162a8854f26c923261e988c88887046408884429cc700d4a2f8dfc85b303bc16c4dcb807a05ea62cced5049e3b2a4e6c1e9049e429c33790aa916317e4451862c83cf00f40f348a9806a00f476748a3915222c43f787e323f2473a3a3c5a11d291aae365871683cf505c6dc4109800e079c084826511450426084850f8c3628aa084c1e718b6001c084850f0d561d1c451c17316611d1e00381e718b604242878a390d571984114822702e2152c3c1864b04ca4bbc51b89830f42057c8818a2d09e214cc443888b221a213445c89cd024a0f843388a3501fa0d742da84d10b261a943b58cf91479143e62d8661048e086c1148227212a3d5c03a905d037228e432592ef146e260c3d0815f1dfa143c26a85330122222c02188b9224a258c338450f8f061dd48a684f3147904260f38c5b0132001c10d8229044e153c3c8878f01060224084850f025e4ea40ae450f81120264123854f0a9a152c3c1878f212a3d5c60d905d27ba04340dc830f01723164025805b225a3bf42d08035114513f60b88e851d420a747734339a63a27320f3ca9f0672079c00389ef039a073c0e5854b1596198454a850f264e2a4c881898f0d5613f454d83b31dd1143e00389ef039607340f3850f1de10ce60f3800713de2a7c0e681b9039e072c5658a9d0cc21e8454a840306720c543a38129131e057c54984f10a663bb4443910d139a049c8468a9a825302642a785490f221e3c0418089025e0cbc0ae810902511d1e2a78aa31eba0cf219ccacb0cc22a5420187a10372073c0e5854f0c9641dc5518f5d1b96263a0f3ca9f2032001c4f781cd0372073c2a58acb0cc22a540f38f7d131e0ce4549910314fe1aac27e850715362a5c86883b3018a3a72355c7830ede16043668a9709ea3cb219cc98f062a2b2c3308a950a922a8c19c8a930c42239454d81191cc63b2a0f3c9ef1596198454a9019000e073c2a5878303ce2a8c3b887751526440c53f85810d9a13f42858a9721a22a6c4c780c507663dea0f3c00713de073c0e681b9039605c43a3898f1596198454a854b03ce0c8454786ab24ae2a4c3108ecb1e263d5c1d992951535079e0f393f68e8f1e645658661152a02642a7854b0f221e3c3258083011204245499103151a18842008671116e205c9fe8a9923c20574098810f0e8d406600389ef039e072c80c8a9f0a961e0c5658a9d0cc21e8454a840320ee0c547be898f02be2a4c88184f10a66221c886812712ea273407e8a9b09a242362808a7f018a2a5a83bcacb0cc22a5420187a10f061dc43ba86a50d9a1b1c26a8a97154212b4a215019800e27bc54f81b9039e072c2a78a9d15463d744c7864b1596198454a84030f42372e6e5888b117240627aecacb0cc22a5420187a10132192c3c48083011204245498a8d0c4213bc33888b7117a205c446885927fa14cc54c814123c23d72828d1f7255d04a69499356824f049c09e81289efb02642a785490f221e3c09780891cc63df40ae501983ce19c2084c7910f1e039c9ee815d26ae04240d3802e9ebb3d741f54f93818a4b8a7aec37d0945398e3c1878f0f12420c4764e2989e6372c9528e288fa31f4415a829d215a43e487447d19f263d3c14f8c1b05f63d721ecc4f31b96443c09442958f361f4208ad2c7247a0952003c115052a001c87f81b71a5a4bec2ef83d924ce152483c85850b0616042b4824f240e435483b804f1b4649a4828846124150f662ef85850b06152c2a4908d1cc606dc2a585690a9219840cf824f0732481c86a9077009e1dfc1ec83cb20314bee0f7858f008234b42a6854b0a921e44739866320de311c07080e3036943fe08a82950a9e152487f8c5aa5df28bc2018a3694b3296497d8a6ca52701640d94fcb947609945fa4f41a0263d041508fcaa1ab4a4c80250779f66087c8084ab3a1f60b6a08ac295000e2acc08a90770bbe43549335293843e3ec2933cbb3247f098457650d5800e0a54559811520ee07842ef81b71766152486a8ba70c4a414283bc3710bb61aac1d1854b0a92103433190770132186c3c88a3917ea2fbc91f83ef250212ac8fb8be0a47f1e249088f57094649a4902c4ab17c141de13290510c4a28b2828c5810ad2499c75d9043206a40442308e8898b7481413082651401315e6208b039496097c5814c4184c209945014371a5262eca08acab3052a001c08a81e90a96152497790510d561034331824f24d210342a5910303d21524331819d0c3615341b88593247e41dc37b86cd0d8e315c62d84ad18814c565e18bef07fe2f32977d051176548fe3b59076a0a307a42a585491fba41442068663049e48fc928840d0a96440c0f485490cc606742a683710b26401483b86cd0ed640ec37b845b177541461308aed1fba07a42a58661033a093c91f841d2206406c330854b22061e0c5d48ba707662ebc82884fd20ed488e08c8312a0a31bdc268804320dd) (ReplayFast.packedGroup 6 0x1b343b785012049421674d86dd16d141f626a84e917da1b345b78eed8dba1e7c352858f0e0e50fc0f4424b8ffa001c32a85d70cae15243c4824b095a12ac5d58f41176e2eb42ec90a70d5e0c9407284a325224c143418cfb1dda11dc2398479174e30e48aa424b87d61ff400386550bae15442a7854d0f221e3c3258789211a176485482dd05c234b40f7818d0302092c5bd80e32682321c842424b8f3e1abc192907d0a5a092c443809311661d645dc507d89d613cc27789b5177603545354cff8f3e1abc192905109aa13ac27984db09de2efc4da8bbb19fe33dc83e8bbca1532edc5d3832509de4142853c5d90cae162c850c675184e0ba40f7508d87d61ff43cf86f5000e195432b864b0f12317c51786af064a024c846824b20a2063416e88e723ad42362778a2c8f971b3498287cb25211ff600385d71521092e2968885110e1ff4459824b043e4a9a83ec41f1cb94146357879f20a13a6e3cf86b309d23a6a1f5d07d000d05e61748178827f1e7c36e870711aa232c4468859102614d40a0813f07d61d1c162508581e610b405a930aa0fb195c2eb8aeca0f3025c1ce413d91ba04f48e14ecb89de14b22ebc5d71d9610642c483aea0a314b43bec889110e233c45987070efa4a72476c8ed0a5d40965d38ba91c2a2eba7d2c0790425317e5518aff04be28f25a8cc5f0d662d427bfce031ef34e2c70a4f1984523de2606cf1924d11f5636e8c0c82471d543ea81229efb1ad45994f79a14e086c8134f5795f2097c51b4f5187fe2ea2613c0a7012e309a7a7c3b30e46238e3ab940f11c53d1651d825f15f93d06515825f15d93c6610d822921513bc675a81cf1e4d3bb61ca8399002a41bc6454ec9839e06e47644ee3a0f207a274dce9b0a593b2e20c85d70d053a860e690329ce7076c0e181cd1f491aae3c486aa8a0b141499847598f3e0c9431386af09de1d62714c0ef05b5330619383d898ef037424b4c5986463162636ce9926ad31663578e28912322442994acba21e14c23e8cc6d15961f4482048eda21e25d2420c04f28422c3c03244fd89fa47723e8c2a1056a3f4a30dc8410e8d143e1a086df27764ff2129ceb9053e3b8a094c79d1ef104262bf83ae800f143c1298a9f000e186c1b84007800e316428781090cc24c542878bef04a62a7c7e5879f147204243308bcd0132001c2c5857f0aa2153c2a5878f06e231dc3248bc324ae04a474f8e99183631745e186130a9a1e443c189bf0122057c2788015002e14cc3e88887109a0f7c1d988ed17d104a63308bcd153e161c2a8854f0f061e3c3c48f57198204a44df4cc18c26057c2788533110e44344268ecb07be2e441d98cc117d131de73981db039e3aca4e6c14b05b5177600a83988a1f094c2ee82650a1e1774132810904a62734330800725de28dc3d08c770cc23a7c9068a2f013215442a7854b0f1e3a6460d8c5d145a184c2a687910f06260c048815f09e2005400b85330fa2221c42683df076628d4476c11920a2134a2eec0070afe161c3c487170bba094c550879d13de16f40848661152a026400385890afe161c309864b153a31dc2018671117a22343248ea1095612b41d58a99152e0e2c3e841298112020c09491df0ee604c44764cc1a52a04643b684d0939b330408480990cc2001c2c4857f07564bcc4e692c69d97057c18e92fe9d43198454a84030aa21e0c3258eed1866057c26a898f02521dca739d025039a3c62660c25306e22a4263bd1a5021130c65fa8b3117de2f0c4df879f186131662bf85870381094e003857f0b0e1e2438b825298971e8429a4c338f4214b2565cc6d1e8909c663b8f4084a709c408480070b1615fc0f4819f04a616242c3854f0a92029c3248acb0fa23bc494b4c3182be13c419193250a692f4e58c8b7516d62dbc5b886b309d2312c9f14acb849e198420e851b264e2ed45918cf317561acc56580c513652b2e7a8821b1e9109c613885dd8c362a42138c2710212001c2c5857f03d2067c12985dd23c92a2ea2b93fc939b3bc43e8c5890afe15442a785490f223b2c94b45dd8b1215fc2a8854f0a921e4494b91f7260a3a8477842718212001c2c5857f03d2094c05341098212097662d8acb153d04262a480070b0e152c331858b0afe07bc0f487910f060ba40da8649002a007402c8091188e41bc0988772800f15440038e73043608a408481b702e209c42ef81e9031a177462c803500d6126c3ed822902e207a40c6821b18b2093c8558227212a067404c854d151600d431485510a9e15343c8878f1efe41f412e829d215a3d3c36c803f026635222eec2710a9615248f542718aa2001c0848e730452086c7be9085044e05c42a5827103d216042ee89cd18622d0c6198bd3007e1f42619c78322aa1dc43578c32939b05c40f485b505ba026411487910f061e3c3258bb505d2029c3ce8b6916460ff433886dd116e205c4678705053e1abc6978bb701b61dc433dc3ef02b909c6114821b210a02643308227036e05c40b0854d0a9615a40c681e1033e093c0ce8c59198242548558035214201ac2cd87b70f82126c45387db1bd618a44e68b6924ae3dfc852907d174e09c433d50858cc205c40f781e50b0206340cf824f215a31646609085281a013c8505077807a0daa80cc04f1f234aa46f54f7da4ce39ca7bdcb3711ca2cfa7aec30502b9)))) (q (q (ReplayFast.packedGroup 6 0x2a3c09e8d6515362a4c26b8e0307fe3de209eca8f0d662a8c44b84eb0e4a4a7409e93be85770aec54f8a970496001c3598655152a0b5c54686dd15260ffc74d42d79226194c32889170ace19543c480e305d20b5c350869705021ac46b283c1122a440215dca9f152e092c32a82bb05ca2a3439586dd1d362a4a15dca9705ca0b0c3cf86530caa1944003878314f2244c48b8a950ace1cac15d8a9309d23a6c29686db110a2a6442884371c2a2a6a15dc2e518be13ac82883150bf6225a125ca9f152e0b0c003824b14fe194c32887830f120aec16e8f8f2682470c6438917131e37e42b3877d21663e4c07f8a8e85771f544c786b30f3e0aec96b47d58ca619443c1878901c60ba416b91c304da263c359879f018a4b5c44489171022159c3be82b8849729fc3cf86b305ca27bc4c792d704960aee44487d51519092e359879f0ca20b0c0038783018a4b5c4448913122e204446792db04961df40e782ba85cb0b944f74e8f807e0dea5c3c1cd1d892a7e2a38a9e955f15542ad8662922b2a5454983b31535244693d8c2691434e9c1d74437886e3592395c72b15291df618a83190bf62a3a395c3ff15251ac619a889721e917ee140830d1d1e0c3a2e0c153014d16f62f2868289ef1a945f6443188621282091c4f7024514c63cb85308a8f16f4161866504ba001c3c4854705de322c38e80fb01f2168c9bb85b781c206d40f245478b82151c95d8913122e4ea22a3ca7f153a263c0af8aaf154222842db8c4b11121e842a391d11f1e49a22dbc5c105862a74332878909562a64548929125964c14777866308e611e42ff8bec8a8f0b0c332825d05d22a3436e834105ba263c4508741153a057c3d08519000e192c6258a79122224544448885119e214444c92630e161a9435486b10b6e1df454883331dde0bcc54a8b870bf6151c3958e151525228653f8a9d154613cc35792068b8317041618665114209722e0ca9d0b8229fa934c8cf05862a3436e866504ba1e443c1878f0e1616d40f692b5036a482e07080f88b832a5c55084ad0f421acc557920b11aa17041618aa124c64742905c88d241630ca2e0ca8d1f1e1702931c66504ba0b7417487070dba2a32450c8a11521234e3ce86af0c42234c382453182be14c291ec55d0cc5482e2748a92a40f0c9c67c8a92a3f303fc18c926e829303f40a451e58f0614348f0c6c50edd2abe1fe8403080a029c04d8aaea3bb17fc32051c382d605bc16a51c18c124f52874d2d904951df63c190e88a630c9c27986af0efa14c2887c5a30bd543fe2d185e8a1f300d42cc8dfca1d31dc486ac5ff0c85307e32e8c1e8587195c1618a9ea15314d43868888a14f006c0148090a11b0c9c4c74cf7886633da842c66b22e10b0e1618a911d97105c884470d919e1c3435293e285870b0c54e477ba4f607a230ece9d1a3e49422ddc5bb0c3a04a2161c2c30cae19843bd8099014e1074450c2ef1d951dee842930711421dea812c0d70121228655084ab15311dee3c480070cc2197c32d8657058640943d081b7048e2a545508267153222843ff8a8d100e190c549877b05c229fa3bdc64b027e1a94386877b111214b2812ca312049421604c86570cc2001c88b87890cbe196c518908501323212842cf190acd41f64899025922e159a24ec4a1093a03b41cc4f1986b60d5c24e46a182de0d6c35085669d971e242f3871c9d43026432f86610f221e248fb938f25860e6400a801d1d1b04c40484e858f12039438b869509410b0e16185bd8c8a2a42161c657153e195c51880990cb6197c00387830c961e2454880a707fa495c3218a93247216f44f78917153a4a643d08c8515323a143618c8b0e2e1c6c54685b505ba037436f8a7f0586206c40c888d117219c43bd86210a662a8c0af87711d1a263a3bdc4d509de2fb455142c3874a1e0c3c482c3058a09b40dc81c30d461bdc239877a8e1b1b7c06e87830f1221b440b870c9d0b17ac55084ab1d3a07349284d8da7524aea2dec0070cae026491c80a71526196c92b83fd1462197c3c189ef122e2a7454b92990f4213a46428a99094e30cc444886d119e16f46458a8d01ba1b7c24b841f08422a6c26984cb022650e494645bd8bd62a840bc85bd0db60b743854c8b81c60bb407c4c858f221e2494891f7260a10e4039803f1aa52dce1508fce96db3a84778477b874a1dec2444a3182da05ac74f477b8f6613f2386c4972766107c13686a28e1310c4948424b8e1a1dec3844181800e190a0bccc851b19001e003817907fa060412547cb95e6097c518412d8f120e541cc9291260a007c6458473025a03621f5c2e9036905e60bc80070cae152c3e586730b0a19dc9ea83eb0ffb3c648e047cb800e175c0bc824b214e1a0c20d8bb087d72e2c54e417982f2001c2eb824b0bb20fac5da424b800e195c12543eb8f120bbc38c858f03dd0ec63cd8eca82f305e400385d7164505e6003865702f206dc125c5d71e821ff20bcc0070cae175c3fe817907fa3d040c0c5d9214e1a0a0bcc0070bae1e0c3c4824b0c6e05e425684ab17561f2c5d64179800e195c3fe824b0c6e0fac32a85d70f3e15243c18f410bb205e416e82e11a5a07bc2c781810ede1354296888510a247445b58b6d036a2e1c70a801d07622dcc74285050a0233ca0bcc79f0f0605e45d3907d0a5a221442890851756) (q (ReplayFast.packedGroup 6 0x2fbc5ba894b17962cbc5f9879d0dba4a6428f82e10c461abc094841d190a2f045ef92df11a62f542da877b031a093c963850f18760eac391869508f6132c5f34129800e28c44a59299013204a46428bb0867304fc04c80a707fa004c395813d000e0d7c19c8b1916f62dac1d892a50eb10d7e04c80a707fa28c433084ad0956445c1af837f06c22caa1bfc78909ed0d865f28bd1128231646c689b886bf1e244a78bd717c21c2494c43398f3e026405383fd000e49ec518872b23ba04f43c1864b0a1a0ce41af8b3512422c94311929907623214444888b165622e4386867105ba16d416b435f8dba0ff43c182e119fe1ffc5ed8e9b178d0ce65988bf705c233fa09fc0070e56004c8ee85c7027a470457d8afd15a22bfc35786231ef230ec55786ce8027171c39580070f0604fc5fa895717e22de457e895316661e8494c86610cb62f3c201927b0c862bcc5f186df01ba2f1400984a717b21b648f28bed0ee2270426a8501062a057c19c8bea802704f43128661179e100c003895325321a144aa8951109e2f642748c331112221c436884d092e12641ef83e108460e041bf83b5076e0d841af8012909f196c09e87830db2303454f90350ee246ec17d829f21b504fe395813d000e192c54d86610cb6026451880a724ae49ec1fe864315e604fc5f78b7512962f2c597879d02524b7c5ea86d917822fb431284d50a022f9c1d983df232e213c37e88bd0ce104a6170872b17de1e745ef86db0cc22f2c003865b0132029c321813d0c962ec43ff81291dd22f5209fc0070e562a6c04c927b0cb6029c3218af307fa28c409e864b0f3e2f2409f8b7712562dc458c86db0a1a2dac3128bcd16de2f4c27482dd18660b5c44585b514e52f3636c87ff23760aac81a4bc98f3e1e0c25684ab17a2250436c929917da1dc48f284d50a020c544dc8bdd02be0ce2579c099014e28c43308789083a13de6428f19253104fe2e38a310132029c1fe80070e56196c321813f24f604f428684f705ba07941278c0c89ef026405386dd07fa198432587ff09ee187c0948b271772309c5e4461f95e62caa094c6dd07fa06dc9fe818d03d216d41d183a5025208a430f862520163ad47ff83810efd13de3cf881b1026223446584f695e72ef46138bd08fff0ff40db864b088e303412781e90b6a0e9409482290c4a3ad47ff94091f41143639591a4827f198439581b7027a001c3c4894f04d62f3494c87ff100e04fc25684ab17ae1c245f0413f96620b84325813f0d4a1acc5f68bd70a0214345f489bf020230c254dc5c70e5604f4003878915f62be47bc8a9b095a12ac5798af525224c1486a847908e62fb27bcceef247d2a6e39591c1027a001c54d90250cc52a6e00385a30b5a1dea2e3c4370e5604f41308bef21661cac09e8247240e1cac09e826117ee2cc419285c7000e47747bc80e52202156c3048f930d9e4c1495d8c3b26ee0cf454d50b3827a098439590b317dd470e2d185ad03d942ce395813d04c22ddc1238b312166470c88092079dde499a8e1c0e50f061e242ff8f9325224c149e784731b8e1dba880c2470f12198c2d5938ea1671cac09e826117ea2cc417086dd0f3e253c4a6800717c212ac7bc8eef183e026c87f870d014e22243bd83fd031a43549fe921709ed3de6395813d04c22fd45f084ab048e001c9338f790cc61824812c5ff24f630327c9c5ff0c12156c3958bf5027a001c5eb86d30d6630ec10f822924f63f0a7bcc5a30b5616b40f491e300920eaa395cb8b0e55309e2568e9a8e5710dc0038f930e5649ec33b86750cae194c3c887830f1e07a47bc81b5014a03840ae812f02621dd2395c0070cae1cac328813d0f221e0c3c7878924f6309c91590250caa389a7c9c6570ca2195409e80070f221e0c3c787891f260b5c91586770bca389c8124f93800e195c174872b027a19449ea86530caa1e443c786471c4e3e4c33b927b0ef63de40da808901060384640928d0f221e3c052815d215b04ac048507d814e41e60a980f8a04b4f547c945bd883216f27c9d27b0ff93e3e242848d0d2a1b3a7bcc1e927c206d27a8c6a109053bc635084889d8b19443234e2797623d445d34df9929624dc1ff893a9b6b00b405b8ce699ef36d47f4821d1f6d321e51783ff1459142e2858b92987704f40038c3a8e5717943954c5fa61e0b6a565c4f31596389a61dd0ad043649ec82142118c1208425b6c00721a92aae5d48ba711ca2eba54fcc1b18192a6e1148975843e3eba383c4f1222113de296870709aa13da162c15f0a6622244438817221a0b140a18974952b140c67b4a8f8a02046a4c7c94f04ca240209eca9f0ca6194409e800720fa2a443298655083217841d680a71d0a41e2488c789269d233e428934c912f168c2f647d58ca619543c4870901ca3c6425192db0efb00841cc472b88322442358c16b03d104f654f813d05ca2a422fdc39d074d177607182e901e64ddc0f74547831a4b1c9fe83ad10360ff49b7443781c630ea172c419014e054c04a92bb204a03d2161cb6d03b63bc209ec13d17160b0a096c5dd02590b0e161813c85af49ec0f742c38a8e1914555413d95422a5c09e84ad15390aee1d793a70d05092e0b5816903c904f654e8a7f04962a7c54b86530caa194416180070f120aec16e8f8f23864d0453c8917152a09b435085670502) (ReplayFast.packedGroup 6 0x34fc2ef8663073a157c1d393d106f5024e11780130116021416b8eef09ee1914046843704320ec4052826701262fc206ec4f7238603e4331855f23bd024e27b87910f1e2f3c5fa8be312a62f1457e8b791382024c3d091df06860374278814902b90ec60db80a723423c540a9809701ea03e429881e3204215dc68f4267810a3bbc24c84f7155e1914045808d086e06dc10c87910f1e192c052849706fa16ac96383a30cc60e740f681e90a1e1824025801f05ba08f407a815d051248240618d4901fa046c30e826717be2fbc5978b8f16ea2fcc3ce851c84cf1e7c3c1864b0b760ec474e86db00d21eec40082670a5a1354265841f092a21bc4348857110a4d3491b85348a5b14b48888885119e26da30ec7830a021dd22ddc9bf0e0e2f0a24bc0851dde13dc322808b036e086432585470a1e03d407c853105ba017c0ee849717be2fbc5e086db0b76187224bceef0116021424b854789ee1e443c1878f1a7e198c2af91df01ea03e405881e1156d125e77784f70c8a0214045808d086e06dc10c84971d3a143c07a80f90a62012c02f81dd24a2187487c85772371143e06f80e10ff5125e3cf8b31137e2ddc5f0894d02be0b848ef850f0a8e03d402f93d085af08bc3c482d7271e0ce409f875885af125c04d80a708220b5c30fcbb5109e2ec216bc4970136029c20886590cba1dec00980850116023411784370f221e3c2e380b105ae43fc671855123be00bc07c81e100bd0b5e0db80130432192c4988bb1174e26cc5918b69175a2ed45d9893305c21b7416b85bb0ace05fc30e45c7810a022c07a85c721fe338c2a891de8b8f03d407080df12661fea24bc77b0026022c046822f0f221e0c3c785c701c2025c02f80f501f2029c95a81dd083a198c6a492c30c12146c27d8245062a125c5d945c7845e1c340098085093213dc04687910f061e3c1da87fb02fe037c90e80f5016202cc06880b7014a134c90985110b8e462c8af919916a646722e3cbad176a12a45d54531876a05a49e892610a334a5c2d583aa845f19545c585bd1c4e08bc009450d816a1432117c5bd176a16f428c8b8b045e2ec228cc08d0ca619543c4930525224e3c05b8361238e029c3ea867702fe3b8a117c5bd010a022c5c584371266213c49891df01ea03e406182dd0b7a24cc3bd8085011a1e443c789310c3e007c04b805f238e05740f081dd0a324b6c117859308fa171c298422f9dda1b345bd822f163114663c185190d8a4b345f6886d865a2a3a30fc2dd0ca2194c30f85d902fe0ed230fcbb11266159c9e8884f26c6187a427c4ab1759187e3cf8bd30dba187c16b89b2902b16b40f447ffa62a1ffc5e5840117811ffe201840517711ff626a8bec8a1f2ddc5e18bef1662143c5eb43d982be0f623fdc3b502d24d1a3bdc5ab06720e523acc5ab06720d8488b47578afe43fa395cbf517e22f8c4e08b790f42057c545470d8f221e0c3c78d3f21fe1c262a586628db3030c0ae80fd222114c659189b3176e14c45d8467b8f221e0c3c7878924564282286c50d2809177627c84e7189d171e3668bec8aaf0f4c2ba877e845f08bc4d44519876226cc16b8b1905ae14c45bd450f8dba309a286c561051113de2ab923c876b1e443c1878f076904a63c887830f1e04a224cc6070789125e5db8aab13650ed60f781e905d204a21d8cbe5137214c4595438180e64b9a128c7910f1e093c128867a84231e443c782111f4a49321bfc0bd05fa0a121b0c05707310b1620c8f40857701cc74640138576191416280130cae0dc409e42c58c8a004c09e8b8b18ad0aee009813d0576199413282c506c228dc7e580990cb6029c92b80070cca190c1fe8a3106fe48e4777813d04ca1e3c4c78a2f146628b436d84ab0c4a30341278c1b070231744c143818f221e0c3c7815f09e2312c444888710da21341ef83b3146a04640ae84d301b6107c24b43618026199412e42c5857619948d28013188204f215dc2c505762fd40038013058a0aec12e809914620dfc5f7800700260b1415d923904ba28e404c80a707fa001c009910f02f204f45f086db09562f0c16e87910f1e2cc41788c2701c62f5c0ae92bb01fa30c2172c60904250aee00982e505750d7e2788a508577001c91c8419027a195c32893d50f061e443c787891dde0aec91587fd1eae321c12f8af107fe2bba162c2c5234a04f40098b028673026c1f880a6858b004c16242d78f3e057c85442c58cae3d0409e41f184be2bd209fc789271e04b609692c2802704fc003872b0026191487f877b049e063432d86431d42177409e82d724f60b745d98c0d175a2ed496184d50f3a12a45b48b23174e2eac9fe86250a3613ec40a8bb7175e22cc1928756827f004c395864524ce04f2096c5ab025904a695a81b4802710dc395813d000e192c009813f0cc2026451880a724f60ff40948bf512ae2fc45bc8b3317f24a6420e8c85178a2f8c27786df01ba0ce42538bd903e20b749d880fb0106030c4e0822f82be33020f8c3250c461e8432582c5031a3a7c0f481f10b6a19c445b88b5102e1fec45993b3045e0a7c95342c58dbe14643c1864b058a143c4e08723152a2faa19cc4ef0c461e841d88889110e222c436884d117212641f0867106fa0d749c24129827e026405383fd000e49ec32d925714621984395801323ba04f43c1864b0672))) (q (ReplayFast.packedGroup 6 0x1abc6214ee98b120dda771c09d04293b7e2d481b29d93484407a46918d261a443ca4ea383c24b726e9c7330625373e6e98dcf02b93a86990841b27553a6e2bf85e89d2b18ec3414e8d8dc61b842b34e738c76504a437c63510dd399697a86e10d821c62727c2ed11cd382e2e78e0a9c471b2438b4e0b8bb61cb21e3c027078d377620993389b331b0438b443b846234940df8e7080d71b9425140698876134a000c06b000201a219cc395067236362d787949aeb34fc2f44d1fa162096c33083388217034c067834925da05740859362982b123460a848499ff2a5c8ea8b288efb15643be4ce3952233665918325176d332e2a485530c8133061128ff0876305bc06f80e30761321e3008640990b1e0c33e4ab381de350c3eb8c21156531be3c087168ebb1e043ae871698bb17542e4872c98b3038c16d4c578b9a17643964c4b815e0012623c5e30d0122f62bf85530c0249742f54859809e19ac2b581db1f2119c61d9864d0f32188427187230ce222f44158859097605141f44c418b1218fa61ec7a10f362fda61dc9bd0bbb17745f94b03960628da619c0331ae930c62b98e0a970702e47274a518afa2e0a3cec61314a11cae3cf872a88631ba421845998f3a16623abc6730ead30b6327934c984f00dc7114629806a18a252fcd4514bd1416398850485b31bc416c4c218b664afa303c60724ad233e0748ddc8be70cbc2f94519919e146257fcc2715fe30b42538c20963319cc58c4aff984e12b457f4c279826305c2558c0e92ef10142008976983b237c7b9846308963e125efc57f0c852bb65158bb304c62bb2262c4e509e231ba03fc07f098a046a139c57d007a09ca0c3c58b030d29669778a5897bb2f7c5ee81d5037a41ca5fcc5ad035d29d63d08a750a652b362b88acc97d70e8c8084be584ca2f0a1f8c5ab07e2198a5f1c15f13050eee03783ba97bf3b1c75b81bf1e592f7681c81c91f452f6e124896297b339cc7648ea297af40740fe8fc297ab332c1de4bd396e240da5e8c57920811fd63fa81fc979b07340ba4a8d809a013c7ce42e385c62a325e4c0ad08ae49da3fac89d0fe9130e01a8063098605f25dcc03328952e0e2ba856f207d2dee2b885770afa45da5bcc099261d2dde2d681b096e300dc92949638392258a5b7c6870d123b7a55bc1bd156d2dae00b8cd896a71a1c35e4b3f967e3bec75581bf1d812cfe59f8ff103923e6259fc1bd03aa416a595c4f111db057c4764b198b4615fc2f64b0397de098c57c4aff895230721b0c5c12742029c6238360949b293452484ab14892bee283853895e715d47324ab7809a2432555c56b0aea45ba54fc5770ad640ca172c24f05c92a6e2bb890c952b112c2308f22951f230c01b929a95172a2c8b8917b089a45a2545ca8b089611848d94a8ba37611548d446d982de1b62539c04f009a419a528c57524b126de4d98a91063a2e0a3acc15f0eb126a626e8c3c887f1e443c780bb087d25e62bb87a6803300640138090893b1e242d5849d067125567c184551ee925465d88951176523ee47d84dd12f1079e2be81e692a3100c5d448d391a60f5c1e6911a91a744cc1e59120919f0d5c1aa83aa9173080c1968244913715341454827a79e1452298c1130a61206e3c4881a9023204461543b1851215848ef40798f221e3c3048217076201e40ae433f867e1b74170826f1136207441388b79a5e050c17c48b58a021dba3bdc5010ef522ce18c831b1385222e87590f307a643b2165c1ef059607a2444c5ff0c7d21be31e85668ea322cc3a846d98db200ba007c79f0db612ac007486981c613da1c7c38f00bd206e9c783f12425205605b8482870f0e1c02f47fb8e9e0caa3bdc78323c11d6607f88ec8e571e5c5f9470d86322e0a384c5870c7d1b663c8878f01723a521d8c07d076119ee2ac855f0cc519764de8b8f06422fca30fc4dd177d187689f866b227914c629884d28b8f1a5c14443f581360fd22ddcb3117220c644df45998f3e2fba2a3c3cb0efd14d62be87a68a63134421a85168a5b025c02f450f806a1e920bac0350b3205d227bc0590251125e8cf866f0cda46e224acb451682136c59f43b5a2e60a7c86143b18c12085a19cc5ab072903ae04b80eb00bd0b5e2a4870884cf3c649f541499242255c357895a81bb1a5c77840938026024c2ff80dd02923bbc33185a30b5a09040f441498026024c06e814907fa029c04b809b04821c341da41498026024c06e85ff086e1e443c78789011a09040a4865d01360ce4053938f0822366430f85c703de07a4061920f05ba063407e872b176208be4d9879f222213c45d341498cc61c3440a40dd848219ea049c09307fa029c04d9213045e1ffa049c22f00261e2416b8eef09ee024c965938f260a4a44331838b016e157c9a34093845e004c045808505ae3bbc06e82dd09ee2abc322808d086e1e443c780930292029c1d8850f01ea057406186d701fa099c5f88bf5178a27041a1c7a10e0d099e27b80f50a621e3c3c88d490932099c5978b7506862f021d8c3a30a8d0d0e57c8bdf17961e0c325834306fa16ac963934d0cc607a442a8609047a205c90493b304de2e3a1a1c05f0756063423b847d27fa132c40d8be710b23852133c7910f1e1e7c255893f177a26e48ef84f10db203d20a4ceef09ee1e443c1878f02a6025c05280f50a62) (q (ReplayFast.packedGroup 6 0x37bc17a874f171a4a247368e5b1c7e12f46e342919a9a09cc6c28223007a212473c857502aa0d140ac814f052e0a446f78dcf02662c7c19b8cbf1cda1d048e783dd215109ce5c48def06920d146678e3f07a608c48fd8d25052e06e4139485b8e2a079242bc345066d212642484551cb611b467580b708ce39b42239438909315d41188cb7108b0134410c1c31b4520769438dee90330ad414f8ceb278636aa409c5550a9a17ba406cc4b0d211ca6292938089774de414643e989ea47e20a0c54d0c7d041e1d98729020e380c25d887f0282215c1f445a1891a35a424441f5822610d4266419b809e070c2d0806503ea066a3e3c231038632423e2c4d9076612ee299939b09751f0e2b78da28f4b2fe495186808f2f026474f920302ba197c94940538636014a356cb490d5a2d423aac937126a00ba3a9c5e30d051c962af85510c8d1a3e5168aef04c62f0a333c5590aa217a2317cf190942057405b94048bd705c479f90c9053a3dda2a0c56f17a110962a9854b0bd50d9e8d1845523310d362ac85510bd50cfe2af85510c7d0be62ae854f0c7d0afe2a9854b0bd109de96d867c832b08c41a2834706920cfc1a68d7705f223446cf8367194e070c0ca823d1bc20bd456e89ff057e078c6e141958462329c0e1804d11a2367c13b8e17069a35dc2fc82f9067e08641a48d130aee00d48e787d90fde201c0fd819504de2b421b3c8d11b3e0d3417c82771c2e0d143c883470692384c33e866b15d62b8c1378ad8869b08c419f82331a2606e45c48de111a2367c14b821904ee385c2bb81770fc21efc653804d00c300d4030433f9a7a09dc70b8d7705f2087c1a48a7884ef0d2413b833f1a7235dc17c821d14f10cfe120833f04760be219fc277067e08ec6bb433f9a260d141a488d11b3e0bd414b8ace84ef37841218de1047235dc13b821b1016344a13bcde104720be45cd8e1b1016344c6a68345068e0d2453b93c304ed08e611c8d3885f308c41248d76856f038c1a3879505b60c1c62642358bf218ba0a3c9d3188a13cc61f406d80da0ff40a2c15b014d050e024907280db395415b833f1c22051c6958541031600ec00281970ade0d341b48235105e20d444e806d1ac2312c743814510b637540ee81431c8651dc9698d8b0e923a0a0a1c1471a560f4c9628e8280db0cfc708878f02b6148c293818d028601b41e18e4307a601bc7418a531b150ade0a38d2b0a82062c19f8e11088e0be422b84251d0d08d615b8cbc830f08d40c34143867e38440a38d2b0a82062c01d8143069a058c42487a2856f395419f8e110a8200142b781471a56062c01d83670a8200140a38d2b03160adc41c87c1067e384401d81db00cd15060a38d2b0a82202c74145419892390c19f8e11028e34ac65e80370b0a15d487388390f82150402091fc8a830adc6b34425a85a397a19fc1471a561644024815706ee0e942a04147867e25c40028147197a0adc87c433f867e38442cb84251c59165e2928527074244ca212c33f1c22312472191e91caa165c74184250a4e211419f8e1123d239542cb866d1d05165e19f8e1123d239542128c491c86055ca2393a7074238b473783e50b2e12446778e5e8b2f1484292852718c630dc2028c64884b056c21285770ae23a0c0028679014d10960a38667197a00d415b87a4867f32f415b857d007a051c0e687a485f3118473742b78a4a149c026804f10c109f62489420828f0adc13e81470b0e089c2128df4828f051c13ec21b1b15051e74382f9056a050c0a38145043201d42cb8db10d1e201413e82f3067d1a3e15a80390af61f640bd8667839a32f22cbc07504320bec19fce45056d0be60a3821919e201d417bc03f1b6d0ade1148e82828f089c6fa4143815a02ac0a141458d121a1c0a1cdb128c2397a082c4052015040e2c48d4081b715c40ea8dfd26e63482029c2e104de1b7439287970d5e204c40688cb11ba30ac15b91130e0a1d543a9803902c2117c2b584d501b6208c6ed82f905ee05140a18147020604142fc82231a5e0cfc40c881d0cce165c41081d5037e031c3e187c70f8a490c439862d09de12bc45b88930f461a3c2488052916f4b0c4a448218072473c3f0927f018d036e357872504de0b84409880d1856030c40b8d2f01b603d2409c813104222da435c87d10d51b2e36586c30acd44f696d8680a267169c1ca510588fe03d208bc1172209446e2ad86d480f701ec1e251178b0217a2887c1190e7a0c3a1b9c3a106e54416089802e878f0f1c2b3510181360fda87fc14d09a543b639884d2a1d704649a550db8e6a1ce42b343f981360fe21bcc04706f1430e2d286e90acd42ce30186431bba440a717c5530c85216e1568e2e908f216c42350a98bf2493a850c5f903f541ce2c88376a0cf1b949484cd38afa334a82dc035012208643d25025809247ba80ec1850b0a4ddc0f180faa0171e842994fcb868e1b9c3ca4fa58c664d22623c657188d3e8620d91089b5302046d44f9d8826026490c8f8380ba3e0a7c9c5d50b92159a7c8c00723b53d568e581b49e7f3cfc15a829f1ea93e0e2d983989efb1bb4251430186024f2279fcf3f05423f22771c65724323b8c12b4f798aa6152c2f74b178af62c5a778d10524313bb600e809d03664862356c6ad1ef91a7634e86990f29310e37487950d3a12925a4cc451692) (ReplayFast.packedGroup 6 0x238a3a2c95b122e198449d854f0aba253c320862302720b061ac8745126d09ce2b0802d26521e0c09c8273021a2ac2139c92f06b20d6c99487831b2a251404c8255031a4c8418a892b0cc224ec490833517fa208c412881710560b044ab82730d9224f449b84df1c0509ce2a7855d0c861dba11fc273047d1ad616681b282470d641ad8e68818b031435a8122893f127c4a044ff89fe043a53cc02d004600a400d8a7787661d52330c66106ae0d6405183fa94cf469c8b68455236d195632a83f2821f043c9dc4a53814647b2528c2b11f9d28762a485550b9209da198c4c702360cc493849ff9eda3fcc15a915493bf277c158823e93bf277c7a4829b1e71277e14c82b31fad26b63b08794904f209c28b497187da36fa4a4c4130d05249e0af84dd1121243e26c84f109d2277a46eca01185a28ba29bcf3f0a6d232e2ff86010f2922de45b825c918b15245bf481d8afa207245bc0130f6122c62c386950da9228e7c48f43053e3d6244ad2990ace1814901487f859e3d72439c5ff0c0a4ca2424d3b70932212230cc54b0c312186087873e90bf21446164849a41a095a41ec2a908c61f7a414cb7b14a240142b590028d8f1b043638566903b00f4a0b836890334e94232c4651ece11847b7446588c6119489347fba76e48323f8c327172918768e6861c8fdb12b42538a668dcb16bc372839c8fcf244434044398a6214521c4cbc109562ef203dc09b00f503a61ab838901d2128421c85668f27004c34042f58c7609120ffc2f50f2607fa3efc57d0fd91ec604c825a8e9f026c32a841307ed1c2e0af84dd0a6519c620086708cdb181411d8c1a8c5b10642f093108c2f038c9494615827a19f22f5c6f11c5114de2f590068413082439d831284df0c6c1378bfd27f24eca214c04f06a647fc3d1842928411166174942688770fb47c1432b8baa3a32147c5550a9a17a2008c4910b360d3c37e844d0d0e0a3c008800d070a20fc8ff883d113a227c44a86150d6d0a3e343859b0ae6124437e842b10be21748f888c11b5d09ce14f82b1056a3d4a11fc23f053a0abc85e423f9ede0a5c7af4239833a096a0fbc6e71c9d064e254870a82e303fc1908124826b152c88d411f83aa398a060c3490f2208c40608def02e239d4147832b1a4a15dc5c48d850446047c7368135258639c421d867d049219ac4518b130c5a13bc3154135823e39b40b88e75065634940608def1712361409a8195046247a472883db044615dc0dc82490cda22c208fc0c11bde04e408f4171818237bc09a819502e2349411f902482e303046f783451ade0d2473c827302e22b4c0608def04722e8a0b8c0c11bde05c45cf8e6c82e339e4139857b018237bc11c8d850462058c1a2834709aa4b0c22c853702e22a2453e890f14f613640fb8193031e2a1c0bb93c50fb24dc46d54171818205c46f7453788b213549618135032a16243c3814f06922b5c26c8ad52166134222cc0c1048637ba195c0c11bde04d46c78194851f0d141a485f90bee36146678e3e84e70d141a38818823f0d140608def066e1dac73c876d1cea15cc19982190e8204d40ca8231171208f46c28d250bf206e412488a30c5619ac3368e7123d23942060c135032a053c18a828f19d603041958273023e3514736432b9a8a04ea139c99701820a3c675829928a236aa0c8c997116626b2060c28f19d60d141a383491cf20acc1958d25007215ec13985370fb21f7c3f1889d08b239d43a58c311642249c58d8adb1cb603046d580ab0d120bd40c84459851e33ac73c82b30656349401c857b04e614dc3f0927f026a06541a293a708b21d34736846f1cb6489c1908b1c88b332ac6c2823106923a2a139c32b1a4a0a3c6758e7905660c5409a81950f0e1d043b987710b124724139846f1cb50cae73c8315026a06543c39025065609043b8432b851e33ac15982310692202c8fd8e7523ea3612147c135032a0a3c692859125ee0d141a393c31b560cac73c829b051e349418a87871cda1dcc3a68b2105ea47ec6c2432b826a479c0ca428f826a06548f3828e832306446c2428f9cf20d141a393c31b560a5c18a8135032a1e1c1478e6d290639d43b88c94851f0c5426a874d0ee62cd2139c68708b215ec01c86bd144a14da0b8c2390436361209ac1351cea202c09a8e7502e205f46a64269849209a20b8c28f1a4a05c46d58def026a39d41398587007a15f41a48d4d1b92361417a8221171a396c34a84790da90a3e69281711b5637bc14b8273007a15f409a8e7506921d046a68dc90a6e36143ef82f5044220a45c6832b1cb6047405b8479238d09ce73c8d2502e236ac14f81351cea08c41a283491a9a37246c2817d0f6237ba0bec3450486356a0b8c35d11a104d61a28347109239e409a8a1d1b5504d64248e79046205540ac814f04e6361409a87f10fce05c4692858f008228a46f7817d051e47f46e781e31ce232dc148c2491cfd05f65148def05ea08c41a28b1482e304d43f787d904e636142ba803d04460a440be413584e636144248e79026a34942c7881d0bf208c411282f50c2d04d61398d850aea00f41118d4d052205f43ef882902e2047409981351bde39b417a87fa82e309cc6c282230aea00f4148817d0fba490c0b88d4d007e212473c86130e9e08d446283dd1c7e39b403b8b0b1abd1d3e111874110ae)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x18b661789cb09ce308a0dfc59d0ae206fc2e2426f98222e6460c8c0f04de2df2014cf7311be3074014462780361cdc39d8f928c472dbc773868d1e45159614f8b168ac3118422691668893117422d844922d50c861908b348abb05bc0b6873d0625153e26984cd0e62145a297c57f0c7d0c0611b830087eb1b7c1fa451fa4020eea284c7830ee513fe399832d2599127e3c08772889f30e489b912507a245321fac42118ed0fa61ff802287bf106c33f435b8ea2221a1acd1c51eea113c8b3435788923dc21aac41d01360fea1a5c2ef01f50d060af84030c9a29d217cc3b324910b560e6947c858305443ca42738afa372a11cc10d061507ee91484ca830f1e6c56541719fda073477b414989121dac242412385d20a22087c57521cd041e94081b9170d03162be91ce805b40dc2bc8da280533e2422b91aa804713647bf401b805a008c014801b1266041c0628754820f0d5c1ac840d07e9031616a894b020e256c1ac835b1bf203144a290eb1aca048c280892f11ee135449e815f021e061c297410f820e256c087814b0246140449e82d512960d5c1ad84a7093d031616a8df91276252c083895b018a2474014855d09b20ecc70a8f7f10a62144497887d110a052447b9389011a084a0a4c8bf0ef21c2a087c35906b643b2083c10f020e23dc49b8627011a245a087c171129e052408783fd05f237e2087c149129624dc0b8894f020e23dc0fd810f128a09cc1ac82f9231a24ea0fdc149129624dc2778171129e031448e823905820be449d8e15076607ec42942f986ae0d6432a423984720b060b8894f04e710644994239928a041c47b835906b643ac09c808d005203142ae82170e82153c48b86471cc105c6062891d020e23dc0468261122d05260a484151265052608388f70292142449b8741129e0be4310893d0e8215842a7835506b61b545454149926e1d0429c8b93129e0be4310810711ee13fc4a284e306b246541d984111275041e16a81071296057c3cd893709f2031448e835906b624ec6fc8533110a221c428910d1c2a25148758171125d041e1ab835907ea103449940c59242041c11c895b11ee198449d85610a9e0d5c1ac832704e60b044a580c5080624cc4a7862d26320524367833d22720f9489740c58472041c47b835b06b209cc87589450202256c39182c112961e6c193815f018a24f42738891277a030c35292ce85833e8411c810706b60d6413990eb128a23dc4ad83270cc224ec01680230052006c4a788e50ea909ce11c810711ee256c19383370582429c083895b0cc224ec750893705f2253c310840104e644fa160c239020e24bc4ad88f70cc2252c6fc8294820f00a42ae835906b60b04083894521d60d044a793210c7608521a0c107128a048c49b835906b6140449e84d521d624bc11c88f705aa252c0af8105030f221c88683e91241041e49982c1020e1db416a86611276006c1ac89371bf20ecc1a0894f0cae4c8420c863b0d0217940c39131122e089c80a43418cc224ec49b83b305aa37e4160823911ee252c26e815f0c26041444381fb909a0f7a083c23911ee040416a894b09ba057c16086130cc224ec47782470a9e15741a5835506ae0d641ad8933126e37e41d9918d22b2463c8be8419129e190c32687a1043229d408387c50ade166c497868b0e4e080c3da90a30ff207ea160c2c105ab191449942c1847200a400d8091005a008c014801b0eaa252c499866112760ffc11c88f709e20b04497835906b60b549cb894f0c9a1e8408389450e624e8426942d58cc224ec1ff823911ee13c4160892f02be10644a7864d0f420414443910d020e25140918501127a47e449042c181321584016854f0036080c19688b904aa4b848fe819d051108e6046823884e7105c49942398cc224ec04c854f005215741ac835b122e09cc160895b05aa195c99082391f42085449b864725d6252c6fc90eb0c4e208c277879b128a0c547a742d58582256c13989170cc224ec04c854f0052157400d894f0c82188c3a2819d1d3e1ec49ab878923c6208c17d82d505d6004a160c54f0aba0b04321809906b214144a28273122e198449d83490052157432b92e9264208e410a893712024bac2f983b306810b0604c83590a0a251413989170cc224ec1a480290aba24dc1d982c10cae4ba49908239042a240497585f30683248443f81731a390b06330893b126e09cc48b80990052253c3128341065e263c0ce935684e7153c2ae827325d2159416086470b7a24ca160c2730052157499082150ac200b414485f284e709cc48b86611276153c2ae894f058224dc321862506830d642828945122e24dc1d9913706b2153c113927b20350b064a782731256153c2ae895b0c821d14330893b122e188c0db87990c9a0d0428f835506ae0d641ad8817063e24bc87589450e460b0426a893707661004338917f22b60f7c4258f13113200dc36f8840902f198449d80290aba0d641ad9137104a085499487831b2a205a412c661127600b4011802900360d641ad90eb14ee2512411c917005215741ac835b10463fcc89b821b104a4252411c35906b6089c18f901b104624ba412c215104743ac40bca7912891d164c7891684e70c5448b8661127600a42ae835906b609cc10a90eb065e25144ad87230e8a3e8449b894b1bf2189c27183b30f36) (ReplayFast.packedGroup 6 0x3eca2986e30dc21e2447794128fcf12b496b46c388321b0c3f347d39842350a3a5c5850fa507fe34485730e9617e435e88c10fde20140ff494f8b224dda4a5c47718e5216e0b4816b10b607a218dc5e30635251640480f492832cf45a084a7167524f602d8c888b9f176c2e7856692771e8499542138d8a10cc24140818102183c10942a19fea0a847e3493986260574126930c926f020c044880890ab073c2b880351023013c9548e248fa7078c92d472b88f250f236ec5590aa217ba20dc5590b52169c02f802e845f17543138929023504860958073029a03f401f80c30b6a178c2f293a11bba0ff420d86790cee236494182dd03c248641748121045e1e6c42f422f8e822cbc5e089bd17e22dd435784f9064e1cac36e81270fa61c12090c14f02a205346a482e903c20b742e685d90166052c0618121128e2cbc5e58af916ea2fcc017872d126e017c16086a508fe0df49c18c2d062a0cb442a8811171d04860a681e10bca178c059814b01fa030c117812090bf2e9c38389b28243270457e8953179e2f140af802f09e2017c090837d10be1f3a49bc4ff126b1ac408d493386060cda497c9290612046a46cc073215922563c487188d2b1a5423a92ae8e1f16a40b585810e1e1a4430685668b5700cc03344b98b563632210c4a90db6135c21093e711b10fd625c83f48037006c44a46c780361b1a437c01b10dd24ae00d8a1c8657006c19546cb80361b2a494c01b21b5248600d90c284ef006c13b41178036045a48ec01b2279246e00d91d8922f006c9c849138036315a480c01b1c1523ee00d8c5c91ef006c73248f380363a32085c01b021523be00d8fa491cb006c9ce48e380364d9236cc01b0db1238600d8c1e91bf006c53548d78036339a45fc01b19a122e600d9404811f006c04748b580364d8a44cc01b27a1224600d8dcc90fb006c94c486b8036395a429c01b268d212e00d933c904b006c97a482380364b6a40dc01b11ad203600d92648e5b006c39640e78036039a404c01b23bd00be00d802e8acf006c2b3402782d205ac0138bd88acb1a242b247f392ca2584255895e8f8f15d4470479984621fcc0ae45618f061a02160c14f058103762a680dc830f057c0c3445d88ba158217cc4e305f1049609288fe8e4b0c544ef470b84622032358c731116918fe01e8cd284a310647ce421184a208422a0c1110e15031601e80c48a1b391c3e3450b8afa15021b9c58306e501a608980688a0b1b846cc430180ea0c02273c01b048e205c97644c582be224206ec55501b904fe40d813e84231824108440f82de14321fbc1d521f10f1e2778cf8877b05946cd43878f3e397217ac4f50989063e0ea8acc822b02841c34105a612045207fc56300564abc014895c804f158c2a887150d9d008e07f818f00460ff49998105128e24d46ee83ff1271008e17a89131046253407f816f02da063c97080270abe142c6ee83c50a0a24b440b8935128e24e4011894285eb023407f42df92ee25ac2018966820b253449a8405128d03fe00c80ff020a0bd490982df02d215440b58559082e17a417781e485eb0bd447f831b82d21ac217ac019036e03fc082816902d62f6416fc5510ab20b7a11cc8f509e224d2092c81704c62532082c2f5031d03fe4a38239031e05a40b68019048a18ec47a894d126a03fc0af84f1020a221c88681250632247a11cc16f02da063c970892c831f205c0c7831b03e608e410c816d0e4a0ef484a431b863624b21dec16d02d2063c11c881703e608a47d7431b82de05b4185810d031e086400c423992b2063c10c816f02da0ca43cc823911e9063e0c7891306360ef417783c6877b05b40b48245077a0f1e48f8959102e158c2a8816b02da254c36786af20be092484b43bd8aa2157c94285e30c7d0c6e4898959011a23d4193891e831f063c4ac892d077a0c6c48f43bd91fe05a40b583bd1f32073476043bd902e05a40b6824903723eba16fc6450bd9063e4ac816f02da0c2c08688f5102e05bc0b6830b021a0b7c47f88251252063c2ae83271286139c1fb855d1286205c0b583bd1ac60f1c8348263129a1d3c49a83b312710f1e2a8855f0c7e2e2c28a43bd8aba0bcc0b781690aa205ac0b68fa72096411c83a83c720d617f4037928910121fbc7a587d925ee0ef483243f7922605b40b48ae0878f006c2b185510abe15641e342df902e0fdc16f818f11fd0fde412892885bf05ac0b48f9902de412441288ff07ee0b7c14f904d20be0bc438a8b3e87ef05bc0b6830b021a23cc00d816b02da05bc185810d029a0c343c1855d0ac615442af8559109641744299059128624d431f8515078e41541d98939081e0fda429c55d09f2139c4b4484b82d205b4570882b9b4e205a412c16f02d605b4186830b0f022732411c261102f28c448d47fb81ca01aa3fcc16902d62f623f4cdd306651f1622284868f6b23ec4bd47999226256418f892c897321ac25c477992ea3fca3b5d14f1fde0a7c85c475182de05b419692e085eb05a40b682f48abb04642ae47458036020c9b147278036029c04b93468e471fec74f470b84fe0c4a36fc57d156d0c3e187830b0c1a4f5202bc01b0b82029c07a8057012a4f42361c01b0b1a1a0c89e86c3274d1a2e00d809b075e374403b804323bd0c5e18b8a208cc3087c3f446558cea1a42326ca6514b5)) (q (ReplayFast.packedGroup 6 0x1b4289826d0bf202bc0368513026e12dc74b80af00da14842918229039a1ebc288416784da059c14f80af00da04dc25b851306a512de057806d0a42148c9164353800a065c74b82290bf237f49b98e4a82cf02bc03683e71c62059c691868d1a4e02bc036851307ce34dc00289591926076c057806d1c62348c1a981970dfa171444f88a5112620dc25b8c271a66520c68a418b8b72370466d891509b634443a5818a922b336c057806d08fe14842918c008fdb1fb45374881802a06c23f5cd230922109a3d7c0af00da111c23e881d1c3916e616e8c60819316e40644235844608d2370c5250a4e19be2d3839c8c3f124426e944f243d136e26d8e01052e36f22fcccc9053e327a2fbc5a90bd9170e3a583e68b7f14942939132819700eca4480ca8a5732e464b8cb509bb12443d444db853e0ac46ce44d783a6324c0dc8c9683a7070c0e68d0082c7148c292816326ce074c674445b8d0e1a2422d8d22896f17dc2fc8d1d28ee3412235c6892469116ea308d0884e709cc2be935520ed0f6e0e781c919250f361f28e408783187c4da43b99be2349c1588e7a815f02bc29183b90c3e0f021dcc3b9286a035405783c1177602bc29184d7177d0f062908bc0877302bc4da429184ee276c26d89d684ef13742798c5483a739ac15a8d2282c7058c67e8ccd053e33520b1c5bf1b7a0a7469b415182a213b44d4415193ae135c4e941458ab6153432140af8a42149c13b8c49015e05140a886e11c0e39241eb8e3b083a0e8c7108cb11c82013c01b845b00c61f0441c93f30cdd05460a280af189209dc29085250a4e165c7108151074a0f6c71d8e410a5651cc672894b1c7a1244631840118f9054669d80ae828b312413b85210a4e0f341e88145083a257c1ed414587a20f541e680af0f0a05440b181451c32382465483a31c0a013c0e98219048609046f183111a2a07340ba82af05620a5c9558cde83a70f440a280af079a382470783a31c0a0f5470c857f04ee149429186430ab60a4495b8e0d096e074a148c0af07aa0f440a28e190afe09dc321855b0c92149c26a852305221da44058de31a2a089c48a4291891a319c2414145815e0e940a2416387a20f54057827702b6058c1d280a682c738642bf86050476190a057cc4904ee148429380af079a0f4423581631c121074654800503b61e3c0ad85250a4e0eac1be92c70676096c0268dc91af209241488e7f077234520b1c46b04ee058c0a28005067606343c7815b0a42149c20e839f195a01340e4825b1b9235f414882491a3239fc1dcc18b07821faa0b1c46b189202bc3c7815b0a4a148c0b18cb90772312c5c0818d196a096c25b84911b922c341248c9a877332e4002878b19921c5c37e83b918a632d21dcc5250a4622020b1c46b189202bc00285c318960ee45c080330392058c027835100ca1edc8ff88071b2231e41db82470f4602b46e482491b05170e2358589189202bc00282770f1651cca1a818b1296256438b85c30f5e14942918d371a461bf4440c4b715d11ebe02781cf006a019442087c10922229c735874d8dfa34822e1cd27023e08646ec874c88d7312405783d107aa09dc26a87850a42149c1ed8e19083a0e7c73b8e350f5e1dbc4ad8c531ccd0f063df85aa815f001413b83c10dc2381c724856f1962076c0578d810c0a372411d82470c86258c2c3833b1c9a013c2338da2815f00140ed856f17b60a4419d80af1a3a013c726818b08d6368a1e0c2770a42149c1e0841d288e0f6a1e0c5c3078218146c08cb1000a0a44337c80b1a390f0600283db1c920e7c6588e210cd6076c1e045c3800a09dc2e1866f073e3884440866b1c91220665885890c86086408f82411a3919be3378e3a8b8732c4002819704ee220468e857103aa170c45387e31bfa08644b089678b12190a440c00504ee16440ed888112c30f6c1e0839f1c412206120864287830014724856b0782390213bc78f12c209dc33e43c1800a065c2e1889f23fe09f46298e3c84ef25843c786811102149c29182770782259ca208e0692cf2204293852304ee0f044b08005032e19942b78cb1006e076c2e188a50f7e01944b2c04d009e0cea4b0c8810a4e148c13b83c112c21b847038e4907ae19e471d496182b625768f480a691030f341ea83d112ba22044b086791a7638624b0c78f0cfe257ea238e08910325741e883cd0f1e19f400294471c1222044058d14910332a40ed81970cca15c401a82911af237241288e05009e387a148c0350436220408f87d905220cea4aec15b26012016715839f1c1d1d366c3821b1a4d09de0a282770c0a180c2a9855b0abe23bc41285210cf220146c0895d12be50d406183e702660ee468e8de91c9a086c3a68ac692bf148c27784d9083230a24aec5530abe156c13b88250a42148c4f484190c59256e29085250a46256a402c277288220124adc4b7092231ec2778c748523201c14849598ada15c469b480587a209dc33c800502b6181498b85530ab6157c41285f50cca35e420c816507a20d440cb85210a4a149c1ca8e051952076c4028249015e38742b68deb113e224c4abc6870d123834a308da0900b2c042778b0484ef31241ed82770dc239241e88e188dc30f741ea8e0687b71b841ed83d51c751b8672483cd1cb109de2a5855f0ab647a413b431b8bc61c7438f831b03de) (q (ReplayFast.packedGroup 6 0x32d401c8687015a002c2158491195a26342cb8005032e1bf41ed93748017111c02b80af00da1484291886710ba1f34460922700162d4a19dc0af00da332423f847b191e32a41368c930afa02bc0368cc925f232d402b8bc883a709b400283db189505ee630833b02f6074c033c26d00ae02bc03681570a4214942918b3301ea030c71883e705aa4aec23f847d1a6e39ac70e806717aa0df424883a716be2d844cf822707fa1e7c080c101124d0f9e02b85210a4a0f2625684a916c1074e630833b02f6015c057806d02ae2ccc37e800501ea355c292852100ae318419d817b16661bf400286a504da055c22d82d525760f240e983e703c228642558a1487cf1a9422d805707ce15ec55b842687cf345468080371eb6309a0e9c26d03a60c54292805702f62ccc0ab86a508b60b5495d80af00da03d471880c30df609b4293818d258e0e9c1fe83e7039a1faa1f3c057015e1484292852316be2d844cf810109890f26630833b02f6015c59986fd000a1a9422d852507ce15ec55b84af0792073450a44af80ae06dc0f084278fbe352a1e4c05718c20cec0bd8521166612ac37e80050d4a02bc03687850a460f2437c43e784da1a3468a43c980ae148450c826d0a4a149c1e4925f0cf20e9c96381d2879309b42d481d285ab015c290852503172d742558b5882f71bd402b818b0e2a176c1e48035084e116c16a857b07ce255c35d88c70fc607340bd42d580ae0b5470e445b815e01b452e845b1c3a33f42258e311cd5116e52e80af00da11842268cdf1c623832213c15701ea02bc97b806c879309b402b80af00da34dc22d9473199a38c4691844d16e21ebc68a418b8f16062c38b4353806a4dd219dc0af00da055c3c5842706a60cec1e491050e2d109e02b85210a4a111c4a0433b98c212dc19d804f084e12bc1f284d6895f09b425780570a42149c69d8e09083a19e45e682291c31135e29185271a762b0225bc0570a4e2ce2257cd3b1a29109e63083c90e2a1bd41368057006e0f9c69b845b24a50f9e02b82d48793015c290852507732cf45a084ab16650d4e02b8b3a867716fc13680571a3234ec70282d50b7e1484292844708c22bfc38a8e3885ab07343ef42b98af22d9a065c0ab019507f62aa86d2838b015c65492531991015e0ab8c6100ae170c07a41678cd619820b1c1c506a504de2928523193e4d9c65a40cd815e51c4036405783fa058c1dc80af00da055c07a83e7088e11f402b8137019a34dc6918d15192615e401b8369105e20e48ff87c109ba22b2066c15701ea02bc036847d088e059c6548e0d006a033429d82d510f103360278035019a0b5442140cd8772387437e800509220334630878f02b613741c28d4b0b2a0b1c0f081af0f5a4f0a0b3c15701ea111c06183b9019a0c540b385b9007a15f41b4882f106a47fc43a833b1cd60ae4664849104fa14ec407804f095e1e7c46683850b3e1c1219dc4470afa00f40ab80f506d220d443a882f23fe0334630878f02b60cec65a852b0a760b1c37e93c30dae001417d855503c2480c0d7433b888e15f401e836910720b563e082d4826f055c07a80af00da0f9c23e805703fa0ee40b38dbd1a1217e46d08035009e491c613405782ae03d4057806d07ce11f422381fd0772059c213806700ae17e46d083c915cd019e70e8cc9079231fa02bc16f02ae03d4057806d08fa019c6548e050a8a24543e088a7026e16fc1d1805680cf15ec2238c61007a0da441891f100ce12dc1e4833b000a1b843348d4e896f263465686e1026f001437e81be80cf111c01e836910721f8c3e0804b007a0334057806d026e12dc26b81cd00cd135e662898d045218fa213c15701ea02bc03683e708fa07f41dc85250a4e34dc68a8d191926109c01b92c7184e013441c87c109ad0f9e06680af00da055c74980f483fb0334057806d0a42148c69384db19da04dc2888cb9015e01b4223847d1c1e07f467a83c9806a0f9c9f941fd815e01b423e8e0f088e32e401a81671b5a033463085230a4e4fcc41788390fde1f04a3e8915036e07540b98d5d000a0b1c33493c30dae4a8c00e82fb0ab6091c6c383c903fa390226dc3b91cf60ad469343e7a48a24521dcc0cd015e01b42899434819b062c13680af00da0f9c1dc8d371c020abc67e8e7b019a089c66484db12b2355c70e49598896207226dc3b904da073469b40cd855e059c6de8cfd016a3184057806d000a50e4223847d1c3a33240ea80cd103a08b474b43b9877237c41dc826d1a220ad466d80af00da256426d8de292b30ee46528c2710721f041368d11006a149429389151a8e4b1c16a8de6922b00d402681bd00cd19a60f08e9087730ac413686691a2a0ee4346cc93184e20e43e080370d1a22b6213804f00c519a615882b3199a02bc03684db88fa297a1f3c26d02c6348c73582b11bd9058e057806d083e4be4718816286a73d6c456426d98c2170ca1a41678b72059c14d8299052e062c67e8d3709b60f9a0c5c0af00da1484291943508fe30020b3d47304da062ca1a85b902ce0d4c3348d0d114b161494346698b7202bc036851302ce0d4c26d874b0cd2349a3d7c0af1aae01b2334c0af00da1d2c3348d571a2919a664980af00da38c4691844d006e309c417883910ba1f0433484270d1b063402684d789ae019a26dcddf0e9634da1a9c29f015e) (ReplayFast.packedGroup 6 0x151e55788be85b309d410c81d90102075c40782d90452372477e9137055a3d040f2854723d244942be92670e9e3e0c896804f0efe368c0e883d1088e3db4868914c8a8f08640408dc9226e470489f91011f0644b428fc3e517510ab613a81ef1e8109d610c81d90102075c40782751fce3aac15681ef1b923fcc83e91e91fc60f4c18bc575151d09d610c81d903ae203c16c8229055a07bc0f282751b9241f405291e9224a451c07c883d00b20f347b642ad98b6106483e427f855a3fd20f9d3d500ea154c13f820e83b307cc0eb8faf043e3fcc18b81d903de21e493342e79fca371417386a71fcd0c5e0f981d71a1e076418b81ee85cf0f2c2b78e2507ca147c44f41f383b2075c4078023043608a46b9909503e615fc2a39447210e15f40f28ecd0b52499c339867919ee0b9c7c190b1284e1d3c919860307ce159a2a3c1f303ae086c6b9831703b10b9e1fc90890d4e013c2a3908a83e707bc0eccf4105ce075c7d7821f1fe6316c0ec8679101e008c2e593a1140207cc510886b90d60c420eccf4118b610640ec91150d010b9e0eb821b045242541738c5b10f319e483e42e79e82086c0eb8229212a316c0118219083207647c886810ca6194447b864683b3316c10c879283af075c0ec887903de179c93341d983ae087411382e71a0608ac7e080230432004c0ec887f0bca511c7d8889107ce135c7e28b22912319e47db85e50b9a15fc2b38ba70c060f2c7da487f8afe086443f8e2f0bd121fe68183178ba6079407c814b086e13120ecc1ef03af316c0eb81d905a717847a041d983ae316c10e822705ce0b647df81d9058a008c10c8f91123a1a0444a928b062e28320ebc227043a08ac1738fc118b621fc7df867905b23a949d081d705a6260c85f831d2542288243fcf4518b6089c10e822b05ce3f0416c81d90dfe0b4c7e18983217e1d9c5168b931f7a13c47ab48798bc607ba40fc2b903690b9e6e482e6901b0ae42b342e7843247041738c5b0bf30b1433f42e7843201d410793d50aa60b64113822b0bf2079475d880d002a00fc0da8f47057a0a94173881f10af1efc000480d843209fc04b805907b6024213fc023005e06d4088827f061d17e60eb8eba85b32034113821d04563eb46e48fde85a7316c01185f9068e215c16c88e70f020b4c20c841306720d1c0448083014a039c02f891702b90b4e01180890106039c16980a7117202d407b4867816a00ba42bc21918b620c498785a90f2520c61628c5a901f20340e581d71d5520367ec821b045241fc6e490f2900b441c53f47ed9252132a3f5c7890cfd13463c384d0807315ec01c932e8fc7289431747cd84be2bc23dcd02123460a7c869468787ce0a22117c01f004200742e4822e877b1a1c1de44c7898e0b020fbc1f70e5e17bc2d282b68f5f0c2410a47ad925213423cbc92902ad189e1a28627032d1e560cb876f10ad1e3e45182b5053a43723c5c1d7151d1e16a238d3b0d051d0e209921a8e5f0d1c071815c8e1f3694186470581320572150c23f05423cf237dc92104cd0efe1df873921fe0fea37cc05900aa057235dc2190d7640947f946bba25a1aec8a846e1a25a1ee477e46bb8086163410c86bb1dfa0dec01a884108ea12448a046bb836e073c93a8ff28d3b1f7c23191468d2345544ff846d0fbd1a360ed8f5a8d17124c095815c8cd311fca1c46558caa19a47c284671ee119a622884531eed19564aa8f8c8c170f141e1860b099d18fe23c88b08c5f15dc0bb45f9a3ae2832002c0051271170e002893c8b7f001438744b9800a12e22dcc0050ca9167e002868a8b2f00144654545800a26b2295c00510fd149e002862e8977001425d4525800a1e5a15bc005056d148e0028c428a4300146ba410b800a042a289c0051de10e06002838089b7001434e44d7800a1a4219cc005067113160028f54896f001445e44af800a3f2a249c0051a91116e0028c50885700146404427800a34fa20fc0050e850f9e002937887b700149ee43cd800a224205dc00501750cee002937a85ab001439742b9800a4ad2148c00524b909b6002880c83a700144b941c5800a483a058c0050161065e002879482bb00140ae417b8fda29820adc0050112020c404808d069202640ae93dd122e067c6364157800a1a744fc4137948228fc5018a4914460fa452340cd800a24f41cc40af80ba08cc020807502da0244052840d12364b1a036c9e90521019e2aa854d0bd9015e5a084ab1679002e22387de800b056c00580a700ce32e41368d2700ae01b47078805074a063c002406d997209b469380570afa2adc67a804f015d019e65c826d1a4e015c03380050b7e38ac027806d23d2383c2be80af839a2432036ce5304da349c65c8067000a16fc7158d3b1c1e01b4291852724620f345fd406d8a46149c1e5849280cf015c4b281d51741002e630817b00da332400585210a4a02bc0338afe815f09b464980570dea1c5400281d3032e4dd401e81c5195101b60ab80f50d4a002c057806d1c6232d4343844d019a04dc0e2c0af14be01b209bc26d192632a401e81c4819b02bc0368e31196a113416a400b84da324c02b80af00da111c19d857b001632a401e93f3106a227409b8e31196a2d4c0ab92bb019904de352800b1952323c244841f057204da005c26d192615ec2238057015e01b423e846f191e)))) (q (q (ReplayFast.packedGroup 6 0x3ebc026824903320e941d183871fca00dc24541999fd206647f183a1274e3bac7f283f30a863fb43248afb0c362c242558b068333013401b80650f6e1f044038839033214f446183cb1dd63f9a0b2c037079601943bf87c10af220e48218365088e50ea004c1d90432059400481a3043a08ac7e091c10cfa499a0d1c1d902ca08647f9821f1f5e4f542a580811fce3fc47558009243a3f8c1e980371b2e216434692671fca3e644a48f82801307640b28219052608741158fc127aa154c03a820f1a6200240eb827503d2106405283d503460b1c21183cd1faa09847a3829915a1108e052822b1a6208747e081a3058e2cc41e68fd505323d1a1eac1b5098a0b9e08693e0852707640b282191fe6087c7d793d50a9602047f38ff10cd63aac004827503d210643548bc31fca0f4c1ea88591fc63fbc01992f71e7900260ec816503ae086434193a1001208741158fc127aa01d41078553061e0a4c0f48c5a852734c416384c480134e840ec81651fba1a0c0eb82191fe23aac7f98fe90012076c10f8faf010201d41078fe7061e0f3c14981e914ad00260b281d904323fc47558ff31fd23f9410f88591f5e002421442d9843a08ac7e0416583b237240b29447070e021c173821d1f7e3a942b781db006e499c7a0866503d20b642098f8320323eca16cc1d9043a3a940ed8cf710220b647d942e783b237240b29447070e3fc47558faf0ade076c01b8bdb24ce3e6433282e708263e0c1a8d0191fc90b9e0ec8eab1b920594a2383871fe23ebc5ed8f9903b6021c67b82e705b316cc1b042ad80a23ed20b2cdc903b2075c10c82ad014a106413a8145036e07a40c6823102ca08747df8ea505b23ecc1a880430b124e9c7dd8643088e180495684231f7209f4248883f1082218c019921f1e6e1b7c7d54423929611d479b8bb91f850d460eb82ad04ea07a416c83aa82cb0ab410c827503d2063411881b7081a1a9c20c8145014a37240ec81d71fe23aac7d78fe702ca0d4403786a91fca108c7f180430b124e9c7f68643088e180495686c31fd609f4248883f1082218c019921f1e7a3f1c36fc0b1058e0a32361c94b08ea3cf45dc8ff48847013c2b780371082368c032848f088e1edc3d180a908464abc7f546a984ea11640eb42ad8046086415686c3075d17162a4855512390ab66e48cf703b21aa410e82190c920ab42e28fb08d53076401182190d520ab47f186c38d861e4a354cdc919ee076410c8649055a3f8c2e2c589274e190c86a8afb0c0644043ff440b9b92076462d840b0d4e0f5c2a1821d1f660f947da45439fce0f947f2451f86522eda214c0811fcd0f5e3e68a2e870f3f8c10e8fb084f701342ce81db006e15bc70f41d983ae0864113821b045207641c3827b212a37ec04091c127aa44dc2a9854b0ab618341488ea30bde41740db8efd009a0f5c8f491250afa24346d1877f088e0f44a1d914d21a227fa1ebc227045244fc77e804d006a086c84a821927aa154c04091371bf601943db91ff00a20d84896427b870e076410d822703ae3724a23908707ae0784766904524ce19e42f18cf704f62ed21ebc1d91e810e1e113822907ae45441c38efd03b200d42b893f724ce3d04332841303d23e0c80c912c87af086c1138dc921260764a2383871d9a15c40e788a924ce3d04332841303d23e0c80c9088870f07641c38dc90d06499a1c3c1d903ae3d040f48459070d0ede84181b107b64f821c3c21b044e33dc8498ecd10aa42220ecc2290436089c0eb821903b209d40db838703c2177c2f285e7074a0e8c1db8dc927aa3bf489291470ab629cc2be8da3088e11843699154876f42547669045210e423c0a2804d0afa368c22384610da6425a1c3c1d904ea06dc1fe8229044e05840eb82dd043207a420b83d7010237249ea91371dfa45442fa8351006a15c416c912d009e166c0c7884100ca1edc3e091ff1126229c6c885c51bd61aa41308af915de0e1c1db842887af105c13a81b70436089c8498ecd0ae200d416c9089009e166c42080650f82229c2e28deb04c22be4255908e85b3116413ac41918b50766114822703ae086413a82d9036e07842f283d70102372489b8efd227e417401a804d00ca1edc3e091ff1072014489683a103b244921ebc2290436089c10c909519ee3b348228035009a01943db87c123fe20e41eb90871dd60e84845805121110f5e6dc83cb1dd6422a16cc2750432316c2f080131e8a0b646e4867e85b3172c2f082290436089c84a8cf71d9a00d40e6930f208a013403287b723fe09ec84383a11b8a42243538051211509ee0e68035009a01943e088390afa1b7c4108db9088e1acc1eb9097286e424213ac2290436089c0eb821904ea07a49d0827b212a3bf489f915100ea2154107912d061e0a4e163942684f707a40db821b044e075c6e48cf721263b342b8803510aa4224a1382bd058e41ec16c87ab052624343ec8543001a09ea16cc29f053a425c7a691e7075d0ab61ae83ae84eb086c1138c5b0cca1a0c6e48cf721263b340e78571006a21548448c21208a01342ce8e1e83b30f2c6dc41d78432075c40781d9010209d416c8fe71d5637247f982ad107a079428f91e91fc60f4c43c874f1f062bcc7f2487984ea499a28fc83d03ca08640ec91c105b2075c0408fe704ea3fa48808f830a3e3f9241ec2751e81) (ReplayFast.packedGroup 6 0x4014414903503ae30ca084c009013208645b692030cda01c4011810903b3026404481d882130424206800904322db443986430afe01c4048803f07564c149634109801208644398108844f002c7a3822b1e79086e41681d7a48a0002084c1090c8507464d98323164506fe5b6825a806b01943bf87b70a7a4902006c57f0c0a075a005c0090432089c10d822900164254006803520ba06e404c81bf0132096c32f80751ab241749db8349048e15f401e8efd009a1dfc03287b71092201c89b8747079644b489f83a305cd00d60048099001a08a4113821b0016425401a81bf92ba449201ac24f01320d242be8efd27ee442415e82cf225a013c6d18447006a00fc1e680590d1500d62be8f6d006a07440df42cf8b52093c04c834904a201741e680350b7e445a15ec57d0746451c896804f1b461184231844b22aa3db48a085bf0e5506fe2df85811d4643ca006c229044e002c004824704324544006905d0132096c00986f5219e201c44f81be801b08a4113821b00164254004824d22a215c40e780750692008c10c800d224a010c0538091023a0af490e935b26fa152c2238c1b021a1be41e6802f1eda27fc0548b5a857b45442b8839f228e44b437086bb0f824554453874c801b09348a881cf06920032028c03f02c9003603a800d011201440b2c3cd11b21be2028cf6d006a1a74154829d21e642ec1638697050e0a2405c83da801b02445b5803f1eda00d4006869c806b1a447b6400d85520a748798c0b2175002e004802304320594302800d0cae19b4005857f006a48640a68050806b19e42bf866d0cae181401185a90ace4e8419d400b801a002415e944125d2002400682bd044e0ab400591231de600d42b8866504a2406488c423f8b0e00e4323400b844e08640b28075057a0ab4006866d0012195c302834900460b3c3238039083e1ccc3b985b10ace0f9c19d85f3023202447d0803f0a2208fc00542cf8b0e003431b82270432059403a82bd055a0ff433680091f42106416780fd060a043408c8091007e08fc3ef84951682266423288ec859f0af400684190012161c2a68165049a19b41a486f902ba0f34167852b25790b3e11f8b22857b002400692e90012059412680a6856b43d415a8f608303234c15e40398c6e16e43ad880c801b059430280090046086404c800d030200e42bf81d787aa190201cc00d288e059433680090132181411383490432192432182ad0a92161c167819f03de0f340eb8ef3224e3d9c01c88570fc1075e3998219028a089c0eb87730a0e20645d542cf870e052c94982cf25610f5e884800887ab0d2412785a905250036004809902ca181410c800d0303060412d400d82ca181410c8bdf02ca002404c8605044e0d2410c866d07aa06dc765819f03de192432183cd028a15a42c3858903ae3bcc8938f6700720ad43f0890d24fe003446d911e83af06dc0eb830502ba02e468d41d7a56217cc11f81190fbe111c221851103ae450a1eac1650cda002404c8605044e0d2410c86490c860ab42a48587070e052c949852b25610e1e03a8009069208641ed815d01220c1401f823f14190af689d83d122610ab60e781cd1df50a4e2f4827591e609b20ecc80907b5075e236865483370a4492f416580124c84004821910e6060499440518676159c2d2841f0c8d00260b28051001207640eb821904ea0a4c10e822b1f8234c404091c127aa01d4107860d05221d3c15685530a9617bc75d80371d463e9c02681b70ab634c403287b723fe074c173901103361ea415e848f0de50b9e74082e701990ab669d90048527076413a80510012075c10c8d0f1fe6087c7d7808123824f547f385530a96183414885ef1d4606dc7cc8eab009a155c69d8fe284eb0594028800903b2075c10c86791b92511c67b8387010e09d410e93a11d4a00dc7a081b703c217347ca804d00ca1edc8ff8293136e020c6ee83611b7e0ab47d94293804621aa13ac1d900a2511c0438dc9070e00240b2867903ae3ebc75580371e8206dc0f085cd1f32013412480650f6e201c3a383611fc90596933805180a2002420c82190bc2004c33f8051083200242f281d91b9233dc0b281990e9e0f5c13a821d1d4a3e547da81c307ca3ecc1d08387079628b213ac0510012179420c816503321d3c1eb8dc919ee07647558faf1f32070c1248a051fce0f2c7f183a10a85066677786a682cb014420c8dc919ee00242f29337184201542054051801207640eb821918b606dc0f085e7033209d410e822b1d763f047d38d3101024f5403a820f009a406c2ad8051074a0e8c0529005206a40440d180370dee01943db87c123fe20e43d484dd184e123c8169043017611c495740519d763e9c0268023204e17049d0830f02ca401402183a1202214b4028802f108602d43e085ab1e8d09d60cc800903b208647f9821f1f5e02047f38275074a3f8c1e981a284eb07640cc8ff3043e3ebc10c80811fce3fa41e781a28333076462d800903ae07840db82191b92066410e8ea51f2a013413a83a50c920e1c7dd8eeb034600dc7da83d100ca3ef43e087671072309c7e1427583b2316c0048dc90332087410c85e7002633dc13a8fb107424e9c77583f30c922bec3ff42759b9208647758fb50796068e5e1826115dd06660ec80091b9208642f3801303ae07840db8eab1f32)) (q (ReplayFast.packedGroup 6 0x6841a4800901324ca40c091f706020742113c6f3032d087e385927883a3065c0a286f28217091c40b834901e2042c0ae81a385fe0cca0c0c2ff00fa3912005c763032d00260058009043249f208ec58b10e6191a032cb6905c22ed201ad0d504b5002e08e8219001249ec2a5821f27aa16144059025036e002c01192670cca25240328ba7220634b466c80351f0607440c081a303be44b208ec219001249ec2a5821f27aa1614405902503ba047210fc219001249ec00380710a96010401187b12652067c60d802f022208761a488090e0905660ac80a68437029c0ac836083af075c10d91530e02451210dc6ff0e0645220f9c7910cf9077e01b856f2031076601b8858826323cc38c400b8012086493e81310016002410c8d2d24f5075e87a90f10dfa43ba098c219001240940f1800b24f6202c2a5800702621ec49ea41bf83c60eba098c00b023b06fc08e81a3030204c40e8d093043e45420dfc21d0456411c8558ed5026242720d1cefd043e3b320c0d087043e4492098c96304c209ea08ed045043e4172077c075061e083a065c895282502be2d886b480cb19f4003801310461b0444a4035843e421c1e9908a8017002410c80af001500365f28a2c801708640118035001610340048041014a0194812800c80cb01dc1e280910aa648bc02c400d8016106401a800903460294020840d001a0634118821900ca113c15d815d019603bc084d2c70755032e01a94270755031e4698181223900360048219001a02be0ef8184801b002410c927d0016029401a840d083200240ee8065001a020c057812b258102be0048041031a08c401180a990120572006c1a300120104115821d04324f8404881f300e601dc852800d04c22bc44ca80a907660ca494a92a11621003600689be81532b9418e899480cb202c0044059831a08c40ae80e7098900d610c8009001640940c6823100664ca405783aa8067001c93d400d86520c745fb92a11721002e0048219204a0eba004c0a907ae086400480990066096c003921d0c0e004c3c192e9001a002c1238371036e07a40f287150ee233647558ff31f323f9c7f183d3006900ce006821900120d241eb80990212031c028822708264834128800b00b23aac7f98fe51fce00cc02788591fe247a47f183d30f8d0166006821900120d241eb80990212031c0288227082648341288665049e01d4054800b048e008c1158ebb202200cc02781bf0b5247a40328059011205944db841f041a1ccc19587710b024b7202cd0050692024408e81d1003e01640d386f907b604c425d903b0dee3f542348299019507460d9891701ce0572032c1b700ca1eec400826a837f40fc0ed90190ad2487441440c787ae002404c800d021202a40058349018e47a41b881b7033e07841e68227037e3f647558ff31fc600cc2ba80010f161f041e983dd10723f9c7f783690c1e355422b8fea837f0034005822b018e002404c810901520d241b8819f03c20f347ef8227054a2c8a063c3d700120264006810900ea02a40058349004608640638eab1fe63fc40ed866b1496067c1e68227006621647f2843b21623f9c48d8091180a010c1e98fe2818f00240068109015208641b880c701120742063c075004600ee0ad8090801b002410c800d25d2031a006c0a90012008c10c83d7007615fc33c800d21aa4ca201dc3d70152511c0058009007606fc7558fe31fe200dc2b781db0cca09441a841bf801200ec1eb80a90cae01c41a4802304320264990887300a219b411f81d90cae0d2401181650c6e107c2d8801b07ce1c94591403b8152511c0058009069208645b6809910e64ca402881bf0c863cf47558fe31fe2161c01d81db1fea11b40eb8d6c837f002410c8b6d00e2008c994866d03b202a40e841658a3e26ca054c0a908320f5a087ca3b095628ca084c00b05b21de2054c0090046086405481090086026474f8c6d04b6029c1068789000e004c32f91e90e2e1b2c1bd4035806e013401a41098212002405493b70016091c10c809904b6004c3228723021e08ac7558fe31f323f9c02681c30aad043e8028ebb1f4e01340e1803712c6019481f87b70bce201c52c874717d6409a084c0a900120864063c099037d02a600580090692086404c80a9018e04247558ff3043e3ebc053805123d20e7c1138ff11fca00cc42c4109801202640058349043208741158fc11d76029c02891e9073e089c81f9011206a00cc0ed8841091e1244a25902d208602ec34a40c790e6259a054c0090132002c1a48219021202a47558ff31fc6087c2ba8faf07ae1034028920d1fce0f4c087878b10723f643e080c71d923fc2063c1db000102a608480090132002c1a48247043208741158fc11d764014127803701520f5c0288227018e0e8c81a9011009e018c3e08839184e30cc82185690b7e4b540f080fa818f08ac8028829207e076c1358803206a20dc61940a98016042411590051d7600dc10e8fc100ea002404c83490046086413282bd023a0224053840d241a05941138229074640d4808821b08c61bdca3e81310f7a1be4910802f0152031a15ec2650016042411590051d7600dc10e8fc100ea002410c809116d600fc1139109081a483411483a3206a404410d8463009e1bdca3e8da30f6e14f42bc91ff070a410c2478491205a11c46eb422984ca) (q (ReplayFast.packedGroup 6 0x86401985e3002619fc05283df06924c8497481e100a203ea1efc219001200cc2f180130cfe02948f485d9250e10dc1ef85cd0bca102c20f842302aa03c40728aff08761fcc214443b89ae136c24444298ace1bcc16a815b0669108e07a812102660cbc167441f886e16dc07c440b8432004c0048c0d01820c049ea941f032e156c17f91f70de50fce2cb864287cf0b3c1f1c03f11b10f461e8919287af1e5c0cb41d397c2098457a415b868a065c0e9815a87ab184449043b391e61c5a1cdc81704c225321c3cbef04c22be2197c34506650bae39e922285970e0404842c989ae4f2a162c6510d962442107c5c30739043626d92ae80b32edc59186af176900ce086805903e61a0c17580090106022409782cf006605a4404403380660434175805901060224004812f0d0607cc16782c503d205ac4044059821a01641d9810d05d637743538009027215849988219025e05642e0842b00b22e4c019880b105617140d88bd9041e1da419786810f26244409b420f84320e6a02cc00905d604bc04480331b92202c041810d043207a40f7816b031a08c437c802f0592029416780590596083c63842c9831a08c40b58033001208642b085c5098a0b242a0833485d7043417583870d060ece20c80331e810e6e3408f911d890e1e00482eb021a086419e882b0c6e0e1c48e85050f250e1e0198830847f0cf4199823f0c6208ac20f42eb8432002408693e1070e19f40039287066604340198009043207a40f7839b059a0bac19e8013083d0e6e094867c870f08649f080330012202c0f481ef031a08c419e87630592207a1b8c54909890d460f781ed0b1635aa19dc5c307350cae26b86d30a921bca0bdc64d02f50c4e0729305070222648e3430f8df206b2170c2cf0702046a107c18d04621d8c837820e8593002410c82c8821b00cc086926685931d8c187420f85721312086c03318b6002410c82e102d2010416481ed031a08c483792871b1e15240868083098a039c195410d84320b840048d8f006601048378c5b059207b40c68231021a083c1998dd317060caa164c10d00120b84514804102d200cc62d821903ba4a1c4058d8f0a920c4c1a3906f0592020c19781391dde039c968842b059e0b6c1d490fb0fae0e72164c00904320b84020906f06260d1c6c7810d041e0ccc6e982c906570b3c1d74329937e09844ca431385c20024943854d021a01040b4820f043241bc189808302662512189c33316d60a246e9410d84320024170833d1b1e020c19a810d191a01040b483af05cf202416742e18066316c00481e902d60b840198c5b03de0ba40198c5b03d20b9c0c6823100120864199873327c2207a187c18d04620b341758013032d0b9e0198c5b03d205ac0048219067a0b86041813310950b663b28196841f08640198c5b001201d469e93d5041e154c2a582ff250e07a40f782e909890b3e052815c857b105c29c41818456065a019c0330302091c40b800904324ca43c18007002621f4282833505021c3a019c219001200cc0c08283869202641418e9e85330d2412b920300aa00ea141c25921ca1492132c09f0347226407a41818346060498141a384320264004807504f602449f08043050609940d1872e850708640198099069200241f7825b23ee14641b8427b848e205c09780890439099601990fd043201d4048804307560dc20d9d0fd07550606019800903661d8c10c818104ca18dc12388170c0a0d2432b819704560d2422d92e884cb0d246ec8549000e0264382825b0e5e4a4a126ca0d04ca2cc20d9c219001206040198335067a082c3248c71048e205c1a4809925d2057437c81b30112039a10fc657048e205c1a488f3032d00ee15c81b280670934019803b23e64c5c02a809d02a6091c40b80090432087c199424d806600ec8f981a1262e053432b8247102e0d241268dd326060f9c412424d806600ec8f9931700aa02740a98247102e002410c833d043f22d407a415b8e6e159a085c7290dda159a054c8a30f1e2dcc81b403b807600cc405930280770a0c0f4824d033e06840c681ef0066195c12388170692002410c827b260618140c080a90ec620943b6876909b61ca4085803b242a4cd4014815b062a3e844e38aff182e304c4ee8c108077195c123881706924c0c10f88250eda00ea141c03308324c42054c657048e205c1a4863704e900ee26d84868067086401d80a900664ca20cec28306261cec2b340a98076002410c809904f60674199804101510676197819d250d09ee10c8247102e00240ad833c84d702ec957423f86660cf43438dd284571bbc37585668153091c40b834904160bfc0544229848e205c32f865b0d960702106c999168a2d0c7bd8b38833b152c60d403b807607bc10c82ef002500ee1238817043201c40ce8043007507463888196833b0024994830103d2067c0ce81a1031a07bc04c81d1048e205c1a4821904523b2c1e6820d02b60cf4199851b05fe065c5d591f70de61a643858028841b0c0412388170692065c96187110272164c199820d11e508a60049329060207a40cf819d034206340f78099036e091c40b83490432029c177815b02160ccc17d82ff23ee08a459190b1083a0f8c11581970e161bca115c4fd04e21f44000804f161e22ea114c3ab1dde4b1a0e8c1ef05de086400981e9033a) (ReplayFast.packedGroup 6 0x564221868284db178407b41f1883227c20c2c005030a072e20c8a90830b00140c28183037717945484185830630940f44183801a00144f740f78d02194c34182c5114100568468aa2802723cc711400d836e060c0098185037600342d4801501ee0f8c0d8c6170df21c140d8400d802606dc0c18185001a00140e591d105c5072e0e58ea903863e5a009c183001a06dc009818d0b5248441188015059a07c496e88131ef24b942c082150cee065c13693210132144c03a87ae84db063411885a9266e025c37c83b727c20aec4304215831a08c49d0830083e310645bc80a6802b05ac0c1800d036e3b7c9518015003a007c04b9321070e1064048821525b9004e0028a9109e60d1c0718183036e0614009878905b605bc0f840138832004c33f41f1870210649d0933f082a003400280f5020e00fc44c85270379004e20c81830b964cfc0db84f301c60d1c6ee831f105607c400985970de217ea0c1c1b709c2060c270818d046213cc07182cd07524c8432b8705260609b433643a989e6038c27081b718421474270818d04621064912831f075113ce00681b705e104f6002813c85db038c07a400d836e13cc17685c90c2e003407c42ed89e606dc006818382f24b149818182801b06dc27982ed001a106428ec0051521072e0dc81cd03963afa283c52d113113ce27080050bc22a42270c00517b206dc91c858b0c2913463c0810a897723cc1d9875b032d0aee00a86f9057641bc3bb43ef8106022401743db800e3b1c0dc8eb685a3001409e8680801b05ac3d293210cae0b44439931123b60fbc00642158a92152c776929307b60852256c79f0d6643a43f343d5954a2aa42568aac87331e041ea41bd837a0e6456284a915790e6626884a7157d06f655d84bb157104ae1188ca3037a343a066c5e10b920e6414880cd025608ba0e3c7e9067906ee11884e1038e06ec64842e385c62a82270c231194206f468544dd84620ae2268c4ad097712ac55a449599ba30849ff839489171c4c31344718fa617aa236ca4f149213cc4c24469829e1342220cfef1df207548a5431d863a265a183c44100510a3618380bd051911961a380e7005e057405e82da88c700bc6df8068889b293c5018a1f1482283c5118a49148a1e6c327851c88870ebc18fd3a700860c7a212c151189e30fc27089d882a3243c0a8442186be108452a442389ea262a1afc35f130e13a44c4435f89da0d7a210ca6909ca262a1f4ca111416284c50c89fd07d2285a203cbff080e301a20fc5231efa159a203c4ab18050fbe479862687370d140ae422d80461b1c3b84223873608b41cd8223212508861108eba87cb00fc249405b80b603941ce422184423b521e7c0b1017612221ddc3bb1d4a089475543bb844608b47664323879e0c8a1cdccc11f7d060e91c81830a922202192c42311c908861108efc86470f94203884707750c7e95d82ca86031c1498742ffa1323fec111916085f73e7c7e690092052407c226861e85a7163c38b4283814a03ec90583cc8393417477e81c922a109b6184819684bf17ac7c18d42831f3ca48dc9035031e4612097c083011204bc173425b8b4a1bca128c6b105c109365c2831f178d08fea138251188d08461918325138507c631886370e5a06020c9c6c7038100ce036862c8063162c93d40138afe191a007c1532422096a006c2151dc616a4776400985f60a1c2ad8c1a800f07340e18fa2800b0fbc10c8033001e0614004882b0326316c04c80050e2a0bb4221864b000e196c20f824d014e191414183fd23d20e8c03a824f0422306c006827b01e2202417d833d09fa09c401880a90a6e013c03187c11072309c0f88a370026190c3fe4013806616d400941f182e63ea2009ca3917c6189453a40058692004c21288b72652306c2d4921106020bfc17d80048327003c10c83ef00660024169867903e244240c941f18ce615fc41585c90e26189c19a833304da04cc6a6419380660b4c33c857f001e086441583ef05ba16d40048f45047e020c09c8133025e022429c839b10123d5c2e58eef25761e7c98286a70f9607c43d686db03262354446887108422bdc12f8a34847f003c1698dc9006619cc33c857f043220ac0048b6b047d0b4e1f7800f0066002410c82d30692026499086570a2601d422182ff042a0b4420c8f7885a7003c01982d30432003c00985f888af170407a444386924ca4180829081d3354c07488ce885342041d3440ba5ba4ffa1f7c00f0066002410c840b07de16a430b80f887df20ac1f78e99043a108e01f80fa883f001c44b440b801e08644158c5b073610640538097012a4d0c45a889919e507c60f88a328737003c7a0423fa7420ccc1a2823e870f22e405343298a6e0f7c0e9c5790afa1e7482140518b0a4dda007c0090432102c00780f1007e04cc19983450595003e028840b0066078410c82ef00261ec44b782dd073603d498285c107fa499c20b8387001e0ca4041884a801f00cc2da815f001e074a205c051073600cc004821901f600fc09988a503ca0634118840b033e02641e680b1265200bc3c48007002621f41998073251e1c6a205c009006622940f285a9083d0f7e13885371d1213f20cec5a90989014602880330cf244246e485cd0bca17049d080a70bb2002410c843701ea24c401f81331172103c0ce833280a3))))) (q (q (q (ReplayFast.packedGroup 6 0xaec42d81c08577178c0af41838982145207fc321163901ae0358b2681b722cc3f8406b964a2cd417c8b2c80a7036c77c403180d6008c003800d01fe0234042808b00a616f440480f51bba00c4052818303c60774119817f282232140f9868b113214b419c80a50162008c21893cf0726159c36b8187a4120b820c1c00700d603fc006808d010a022c0298031014a0ff4011880901ea030c6ee85bd05ba00140c180c102ba03f409081e91f06077c0c3811903222e9c5db879b0e0d060e006800700a637740358245241a03fc04680850116008c40480f50b7a14a416e80050306078469d8121039607c43c68787046206540438827268a15f403687a71975060e0068ddd0b7a0234294941103d23e0c9c783b9030608fe11f8327176d08fe4e484ab139d00c66ee8023101203d42de8529001a1a0c3c281e3019600c4906824483bf14a411f4053801a022c042808d01fe01ac0118007036e0b743328633048208ec9908295288e202407a8ddd2206014c01883fd0cf207a4a1381df030e4a54137d41b176d00c6294838701a200c43688517236e46448b6919d07961ab2029c00d01160214011880901ea030c120823b26420a54a2386390c660234294826f07fa19e4052867503d20634a138231083e0b3c34582c9077203f444c81a511de136c24184d50a2a4a54029814684df202407a80a702b20e1c20780b701a21b4400b88d704dd077e294851500da3c948b6918303be46d214ac4190bca0eb4a1381e884df1344948423f8a2a01b4116d1b52062460c08f8f2483eb0ff416780fd023201b447689c3138241444cb406b800e003412185bd047a0c5416e806b1bba32340c181e103e214a4713818683e316f40068ddd0116021429480cb014a072c982812123ed072e29491330fe6005c40485071289032e6ee80a70b82032c04b80f515fe1fcc44c41839bba16f4006808b010a0234341941103d20ff40b58f83128a4e3c0618187176e213c1ec89c0819717043f582e3094501ae00682372642001c12185bd047a023418a85e30ea6504c0f981e90ca2194c27b81c1059e05ac11f86cb01fa01ac0c180ca830f2edc5918ba709de41445da40ff85de001e006800701fe061c0c9c2f1004623ec38a92cc81ff0034042808d000e18ec3a18005065a08dc97882f12642064c2f087150baa34ec0dd80a50cee072c3be87fb01fe143448140ff80561c54389829105b21cc40ab811b0906071407f41cb857608c42868195010e15f43d38a01049232620ddc00d0116029c2e0939f012e03d44988853081e36d20c9c00d0c7619f45fc8bd911fe003431d815e830f003431d867d190a0bc432886530459057e495867d0ca2064a018c4d500da07d401840538f3e444409b89af13a2014c4d54147939e30d414a8b9c826f2ccc3cf9111133104c66048b97052a2712083c07d042d0336042808b128900c629489e3028d001e00382f0804b121405d8c14802f14a457f4007800e005c2f08930802f05a40b58bd911fd001e16e800d00621c542ea85c90e2637740c280070cee19e40ad8337014a47a4042808b101247f44a2824527864834012889901a2005c1a4821d125e065a00bd3c30e2617242f085292546017c1ca80cd279e209c286808700da005a012c5290a2e124c1a4850d010e11a41af801799ae0fa2003c1851bba17242ea85e10a52003439380a70b824e840ac8361002e009400f8099042a03d469d87fb23fa226420780b70a2e235c30587ad02b601b409b81071282001c790826e806300c407bd2c50cfa07040209422806303dc018867d0ca207cca08892b001a1c5c36580a5010a022c4a288090d1500c607b82dd0061032e5db8187136500c600686330c7223cc33a86130832104c1fe852907661a940c280a5010a022c121823b0d4e511c4a288092642474c31f9067026211fc0188721032e0c34286844c806306ec06587e50061032e4d98bb716464ef45d740318062032c5d34031888206440af8030837714a45f1844d252a01b4018c031176d04c629489b1238e145c34586930a6206540368130830b023400641839756129c5d640f78a520b7400680f70e4e377498886830ac21a0416880170c72208c8fe8e8527422f64121823b0622113206dd14b1fde036c8954147828e13ac27689da826308c465d8e7d17b6362208ec1cd2071032e27784f1138500e616991fc80631e6c1ad8532801b060c21b8183001a0614002803100722012018c005001a20140c281830bc607b40f7811d2826032c981886928a603ca006c005006206ec006800503e2001400689f1001a0c0400289fb030a23f401885b5082a442c0539343267e27dc4fa80950e8a12ac44c897f13da12b44f94031800a04c40c281ef039600c43414301801a001418085e30bc227c2180c185063604c208ec1ef18e204741a842d1a6221a0416281288263003400281f105a100e62f18301250a04c401c81ec82634a140f9813086031a0418086828263504449580cb05aa1b1a01cc18d046218dc318803902610c06329889511ee1da401142e3a67e3a020c2c00503960612085c10b032d0aee47d8290830b06140c68231058a0aec0f082e9014e158404c881e8577061415d85a92422085215dc005001a0aec4f842c5831a08c49d086f885730634118930f266e158415c42bb8b82) (ReplayFast.packedGroup 6 0x214c03c863b083200e40bc867701ce4f4c117407981d6008c003834701c609d416780a50832104c006808b011a00e407a825f0166214c34580790c6618e433a944704560b241608207030606ac1eb848280f300340758007068e038c13a82cf25060b7407e841907fa023401c821f190a01e4119830d04de056a03cc00d01d6001c07182750072087ca0882db082610647c1808d000a0a2c0f8800504ea03ac10f84130832001c071803928220b6c7c1800d048a008c1a382cf01ea02cc42981a7011a077c08c80790cf90a2e77b9129228a047c7f6421f801a03ac0118007068e038c13a82cf01ea02cc42980390832104c12f9283014a022c0bc8677226607d40fbc21f00bd056e0ad8bb083eb039c2c2824510263de401183090e7e07dc9e9811681d7001c1a380e304ea0294006808b011a00e40bc8243046e4c84075832d03ea5044642867d05b6181c5bb801f05c203d434582518d62140423c84ca83eb0034075832d0486001c1a380e304ea0b3c05284190116023401c817901ce16040ddc0f50166094434540eb801a090c18a8007068e038c13a82cf011a00e40bc80eb28224d0416e8337023207d451b8515187606ea075c00d046e4c84003834701c609d416784190826023401c81790dba03d494184710166125419b8853060603ac10fc2cd043d09d600380e3001a00e40bc826d00461c9c00f82750c6618e411d822b26420ae416d4275800e038c01c81790d061fac16d82158b520852136c00701c600e40bc800d048608dc34187eb26420b6c1629336845f07dc2c084fe843f19dc16041f79ef2039c0838585048907ce78b81cd2045056e079815b09e213bc4e8415b91da26644e89051139d04c601c8179000e1fac62f40f3966e04c460140e7881617ba01cc1f301e6056c00383470dce003404680a5010a05bc04580e702ba02f4429822f02f200e410f80bd03ed08be33b822f032d07de37394750e2d056e0798179000e0d1c00680e303e60ff4209841902b6050c0fb808d01160b3c11e91fd01fa04642c7923109fe4a340618ba70a2a113c13681f183e22fca136c9e9026e09a602c8baf13664ef45db41f781c60d1c04582cf017a226c8fe415b83e6001c07180f3068e003413480f302b650440f984190826001c071816f02f20d1c00682cf017a214c145855525060b1c97480eb15660e520adc1f3083203cc0bc8007001a19dc0ad858525ba02940fb415b81c60d1c0ad8269859e087e17e83050489056e0718347189a0b3a079c007001a02140b7808b01ce18e4319822b068e087c47380f3016a214c39381ab0cea056a10fc00d000e02140b7808b01ce18e4319822b058e07cc103c3470cea0adc16741f3800e0034042816f0116039c39380b501e907c65978327137906ee79281db2369064e269846f0f5905e621b8007801a001c0bc824b011602144724179800e06ec006808b010a05e40c984190dba23920e5c0bd02b9056e0cb80a5001a022c042808d02b624a440488e301620b820ddc179001a001c2f0808512620c920c9c00720f905e60bc8023001a0214003832482f300340038243047a48940bc8a2a830b008c45c415f809a167433040f7937a2cbc18c8b8e800f03dc5c5800702be16f45d8415f81ee00345c58007048208ec9908295176104a664181219ed23fb414e90b681ef003407b81210326048400680f71716001c002866505e217842e487130e2a175411b823d1a7606ec33b81f305aa251c13a4121801a03dc31d800705e2072c0af40f7800e003407b812100460614042808b128a49b40f88679014a19dc6af82f1001a022c0118085128a49b40c28b8b0b921c4c2ea81290692081c10e821f016224ba0f8c0f7001a04840458023010a25149368007014e4e840ac8099061e0bc413682ba82432e2c003800d024205ac0b4897d121225ac04688f909f20f6c28a855d066d048607b81f1000e00340c28085011608dc11e894526424a8c6468269057619dc09042bb830a2e2c006872701a2145c6098c031396292427a83da84d320244a280f70832175c2e5933f0fd64e8444c852706f610a20f8c24300190486178848b066d03de07b8b8b000e048432b8bf917b228da090c67d0242008c006808b010a02345c58007258a08ec6ee89450d4e07c420c8bb083e7143413441f1a642008c0068561274205643938311061e034421c865d17b231cc0638a54824300340458085011a2e2c0038237047a090c9908683129232140f992250242251405288090162124c33e885317f214b424e833908ee11e42c987d481ef03dc17841cb971605a409041298046178431394690c1a065c2868a48824305ac5ec89088063009c4844007800e0034018863b011602142de8743057604a40f081e305a202940f88023101225144898121259a1e34060872b0942072a0f8c00d0c7616f469d82d1014a0ff415d808d036e00143328315065a08dc13481f1024224b447a82390eb10486006808b010a20244a2812102b909a61188195010e36ec2be91cf0f4e1f7464c880104d10b46974800d0576024c9cf4129801a022c042863b1d2a32140f980a50252008c96687751012251423f868a8253003474a80a50c7619f498181f301160214046832d047a07a40b5812909ee251400f868b05c21dec35886cd10450aee31d8e730bc6)) (q (ReplayFast.packedGroup 6 0x90412182f50306022c0428635004625141408387238e124c05980b7014a01ec2a78511018e2e9a1c3c2430046022c04289450482034444c83871172107422e845f83d22f64515445d8c7a090c0118635002601745768453812606941fd886f03ea358a140c2430046022c04289450432090417a83af014a0a0424942f58462338468787a719450a061d586350c7a008c10c84470026034444c812b038a4bcc1c681e910de0bc40fa82810235060e984821d1d3d05460a8818305e9087612180230132022c042821d014e2514059841d25e6214a228c45903d111360f482e9103d0996437872d0d4508a677f91530f86449a0a9c22909ce480a04ec25502a602741324235846a4f2a214c34501b506462399290825704ac21440ff9fda1bf47fa40db81fe036c0c84449945602b459f40ff81fe0642193c3271479110e97094010222171a140c28125c1110604b88988663207420c881d066110ce62c82f0886335b42bc92fc8853065440e8d0e884b11846ff441f804618f4396877288333f8c85a829f224d0fd63568ff503ce449a1ddc4df07e90a262208fef103a448213dc27b05110c3e3b9881b0e2d09ee224827b08ce0eea13dc44904f645ca17ac15105ea1092085d0670fae0bc2072c0e502161282144ca6708ba45d422591ac8307109426f84f513cd042e3c08789021505e636b828901be03d2006c00d0ed502fe0d7830f030605e203fc0bf00fd0a6e75e829b1d4d0f8642683e081cf039c297441589121ecc150400d801a40f414b90e28817102c209c41305362942209d0dd052e40da205d149216e0a7c7f640bd817a0a221ddc45322c90e3e49484d284431cb43b8406580ca2c8a00ec01d023505960b28a9081db0eec11040a181da02841c740ad815a2c8a126c24d1525100e36286cd0acd1006020926a85d70bac28a43798b060de21e4c511021a153a0c5cb330792062a1ffc0b905110f5e28c83fe808f011c24943cb87ae0f2a1ffc3b707550f2e1e58007285241e490580f901c6096445b43f380b60eaa1f4d1810922466a1ebc3cb000e4a0c64583d687b304cc0fb43d781d609721e5c16d01f603e401f83bf80ea202219dc5a7067504063d081008317062c59943b7832e12e437943b3803a046c37c43a9806e018a1cdc73325590e4e182811a87131afc29f86b8856b0ad47ec43618d0e1ecc05a8486815b2edc19389b2815702ac05690d686b343647c3829d20610d5e8e2835908be0d5a13ac55b04e90d7e1da8ffe86a30d4480042f585ea27821adc40508022d521a9d163053e43021a8d175053e43121a0d01f08aa40a219cc5450f890c86190833185620a5c8644321a00e0a6c7e442af8c6a0aba150c72505410c7e3ad81808637180c25f4319822e134a0e5c0050395098e003825d027a1ec20e5c81711fa098c48c40b98172072a183c9a1134e26744d2867113350c0e16a8a0c83a3074436543018d121d22169c59705a50a1e244848d0b4212f4a3c40bd817a02e41cd828685f31d7436a42e38a2a305216acb3104c62b42169c6c90e110b4655784d6856f126415b42cd8c321c22164cb47169e100c5a642c196ca0ffc5ab4135826a1c2201dc4af00750aee4c08a1314360d0450c41d18c1a18240e842b9851a14ba0c0c34703010ade4418196855f18f425d426d84da26fa14ad309253e294a146c5530a9617b2145c41d07f60a0e6d4910f199d09ee22891aa84ef10cc3f642758a9a1902136c98304c62652134c58707e5097e2a48e2e8283156c0a04251888e0c1a11fc85d15bd08d638885970d9508be0ea835283ff0a6c0ff4131860604c200dca31003508460028bcc802b084400a4009846e002210fc08304f508563398546842715dc11a420789e209da0fbc023126d07d6280821281bb156c06e408f9462023a0efc659077d06ee1a4870483071a7c14640698e6a01a20bcc18d09b9051e206859e826302fc19840eb86921492008c56d0021039e2ff84b681970abc1588f6480f30e245e24039891212342818444800f2e2c003400d85620a6c7e84007800e00e47c08007068e0034046808b01c601e431d80cb0d06321433e80f5014a0b3c34586070166094417084ff065a060a065c00d00f218ec00380e3007205e407580e70832172c06540eb801a01e431d800701c6022c04683470a92160427f80eb014a06ec16740eb801a01e431d800701c6032e9cb813080f3001c071803902f2003406586330c7208ec1219321004608ac16d8c2101d601e420c83ac80f305e400380e30196003411d9321007218cc31c8243004608ac16d80eb00f211c4962808d149a0ee40ad823f03e103ae33c8214819701e400380e3001a023401c8179068e032c3418949244a32141fe82cf04be29341dc8bb101d608fc0ad8233061a213c0a3415b855a3aac0ed8ff081d70cdc08c82688197001c07180cb0832029c2e580990261032e00380e3001a022c01c8179068e039c2c280eb048a032c20980a5059e0a0c33b825f01ea07d40cb9133079a0b3402f40cb801a01e404280ca81d705e436e800701c600340468039068e08dc1369321082602941678471092a03d407c80b3066e214c18181f680f3001c0718347001a09d416780eb00f218ec07a80b302b6321496681838cd21dd20adc00d01d6008c003834701c609d416780f50166) (q (ReplayFast.packedGroup 6 0x2941d18945003614b444c868a805b43dc073801b832a10a406084250255005e142869f0621000e04680030486008c11d801700aa006c38a87130ee61424187890104ae2bb200dc2430046022c042924b24be17c440485a70b4a14b41d380a508ca0bc2001c23b002e01543b080030be22c64257829915d9000e3b0876709aa090c011808b010a08ec12080170c6a1d0402a857f0b6a0864309801b05e60d1405d9401061a4a5421392d527420c6c1638d5124761a84288886f0dea02fc206804b088e1a14123802d000605c40318fe3039a3bca001c06900c606640018fb11ffa3fe47fb806f022207e2001c2b1162e0e2400180991151018e0318113086215e400180370d6e3a9404cc8c10fde07e2031c03d174a10c441c88350f8221d403184b11e461244786406980d23ffc0e68f0280d301a404c8eb5206e00dc218409985620734795406997aa2f4c75a402d857601a40168181224e3f8c779857b20b500b6016911e80d301a40c0819905623ec47fe8ff901323fda0ccd16b22ae427c8ae80998a7601bc2fe80990401060640e8113086215e401b86b71d621fd47524113a05e404c5eb81118a76026643b87f680d300b40d9917305623ffa00dc635003601a42d191ea80d31d8412180230c6a15fc0c092a300d20564213819a80d3090c01187610afe18d40c087670116021420683a30d4e1bec17887130522173c6a688d100d211cc351401b8ec21d9c12180230116021411d86350afe0d2404c93291d3e109c00d87892422068c167811103ea0f3c170411186921a2c94640e9963217dc3d88aec802f01540f0801701770cb43a883450c6a15fc11d808501164a8474f814b029a4e840888853083614b41d183f10525005e046805503c6078410c80bb002e090c042808b0046044c3ab8e9b01d2169c2d285c102b20fe42968853046a008c13381b5033108d62bf875b0a4106d640a848c83332bfc4a881b482271c542e8841e81d3107405282430046022c04280550eae3a6c2d383fb1ac603a490a85a50b4e1554052808b010a099c089843510a6038420d411395fe030413540e98296044c20d4017817601542bf8761002e0564074401780aa02ec3b38761011602140f181b704320294177857f1d3614842d385a502aa08c40ca8d4d010e106c05b881d0afa2ec425284470f4e005c11a40e985de148205dc19900aa174c0f0857f01760e9c0ac8243004621bc11d8e9f0116021431a8eef0cc6135c24f80e9073a007c39340bb833201542e98243004621bc2bf872d03c208ec74f81e30c6a103405283a30cc602ec201841e836700b48b98fff1e0615ec486402d903a00b475a40bb8176038429640bb8486008c04580850432214c2318151017608c40ca8d290a6a32ea05dc4d7017602e424f86a2833306640d942359e56115478f41b5a0da408478a853522bd06ce02a85d30486008c437857f0e5a078411d8e9f011602140f181b70c6a08640d983a70df610343318069088e06d40e7c195103a021a0dac1f5014a1d9c1e7843b02360712034c51100d2118c296814b02aa0f220d9c0550ba6090c011886f03c208ec74f8635074605640d9851123d610ec0688726836701a439341a3874e03a4082414183662f6209fc19f005d04d60ed81cf1d6d02c67828bd51d6d023e7968211207101560588055011e1da419f8134819b14b4429408f81620154011808f019a05046a68a0925850336066808f8ece4b0a02ac243016208d402a8aed027e050446280550046022c0428809047602c474f80992652006c04786ab0346060e0d382f0827f0154011808b010a2024058851b011f03d413c868b014a484a02ac02301160214404808d048202c411a8219036e0ba40f4818d0462023c4628141015a04fc0da804b003e015468d8b2308320a84285868b088e0cc4140413f831a08c417491090132067c0c183ff05422c8a047c24103d20634118802301160214404823b0c7a146c04782db01e9023e40481bb01324ca40cf8117011e1e243c186d9027e10fc35142db8a364b0c9938761209e113209ac0cd026a0d1441d8336858b20741da4235882e0eba115cb45166e13e44cc421d8dfa3af20f8d3091b52294a058c23b011a02c205ac8b5128902c61208243016a02c40f48449048202c45ec81e9016a090c1d783ab07fa3a7c1be821d01b607c494a8c3d00da3bbc5f18533110a214446e421d8486008c1208219043a3534946808501160b9a10ec3fd018603c405282f502ba03f4581826d0d1e30f438340cd8282231411a8134816302d405888c50486008c0668bb1187a0874884930f058a0faa10ec0f10186063411883fd059e03f442f40b18486008c1d792f3031a08c4042808b014a214c05889448307008c07882cf0166214a05ac2410456117c0c1822b0c6a18f4121802304820634118821d010a022c4a28aed05de0ba4a13831f0e4e4e8406880b5016e1314072855515fe0b6c591431f8486008c0458085128a0634118841d014a02c4249845310a50b6e3698412845718d431e8243004609041d783ab070e07a45ec8e9f07e2021404580a5101225c44a2822b01b21a2c05a80b3016e1e1c043827909a628343b3842119ad08ae009889905e20e341a3822b05b60c7c2a28f50870f0eac10e845918410876984821c8503368c75541838432) (ReplayFast.packedGroup 6 0x3d406f80230086251403a8017054203846a68005048227b200bc01702f1002e0058030809303d407080df0156164402482a2815702ac1b78015019104ee79486fd1e69048610e8eb4819303d407080df26764a3439780a7074a032407481e90666024403a81c7170604f499440c985e231bc064833d0666024428280751a0d0326003812510a502ae07a80e101be4cec946872f1a9a4874021854d0aa20ffc429894500ea071a00ac481002a03ea018d1dd199607e2013c9a316c613945a64015a6fa11ec240858d01ea037c070802701560af400a83ef0ac600c41a586ce802b11ec15e80ab004e120407a80e1251a353423a80151ec6133c26687390b1a1b3c17787150062051c8814015815611ec15e806d004e120499d928d0e5e03d406f85c71a9a0dbc2c68007002a0bc48fe87150e220b4c0d68a1903fe048200ac2bd00da4cec946872f01ea037c2e380e10b1a001c1a582cd0546005407480c9169902ae0138481251a03d406f80e106de11ec23a86c90d8a485428d80ab128e0fba055d33b251a1cbc07a80df0b8e03849828d4d0b1a001c17882a301d209a40558bc1019303240028a888193032409086251539048681d8f8b053a4382055c0ab178103260028ac2815702ac0028992815713945f34027890203d407080df0b1a02ac064808d07de158c01386cf05de001447e40c981561204946836f08f611d40649407099a0cdc01180771289032605580c90a5212041b7847b0b1a1a94003806d02420bbc38a91fd035a28e45168983027628320d6d33b251a1cbc07a80df0b8e03846a6802717ba251430b845b035a49cc042820b067a0c2a09dca3d064e0f1a090c52900da4cec94680f50e5e037c2e3858d1666005607080df05e20a8c0748015067a070a055c0c9090203d406f80e10d9202ac4a983ee81571b24240928d26761cbc17880c90d9211ec240928d08ea485405580f501c2037c982836f0b1a0d7400382a301d208940908005159104865e284050a52099455082a9127502ae064852909020dbc23d84750b1a0a6499d928d0e5e03d406f85c701c2111c00380ab024204ec046821f07de158c36782ef04b90486946806d1ec6501c26786cf066e036c39c82ef0e2a008c77b856723fa45142ca8121045e3fb2055d33b251a1cbc07a80df0b8e3c9415282f123fa1c541ac9031236a075405542a581ea038406f834b05460d6459942998192120499d928d0e5e03d406f85c706de11ec23a858d0d92485459980f501c2037c15182a481930324240928d0dea1634367836f01ea038406f933b0e5e353417884d7054603a409e40c98dea120499d928d0e5e03d406f85c701c24c141b7847b08ea16341ae921505e206dc1518299019212ac07482a7127e24da153c4ab054e0aac2028bbc81d3038406f88530b8205ac07442ab89560acc1558bbc856700144c842ab92762a64154c8870c4a0f82153c2a707062752153c4f109b22792064c0f5088e0a9411280ab9f0e3c9481880ab01920002152c359044b038406f8225010624dc3aa84d91285089629483c109e2089214cd305000e481414c8b30854705a442991e285330d645f484d9178507fe5368a550c4229c20dccf9b1d5a06e476141c9839207fc1e98ef503b644d2149c7ed00d907fe0ff8f0903b645e20ffc1ff03b6431c149912283ff3c1c76b8ef303fe3b3a149d09b03fe45da133c58704cd0a16190841885033c0c7ff8ab720c509a612f86f304d109fe0cb827f076e096c979805e82130784084400b84be051486a86f3001509fe12d83d680df01bc3434275a00e3fdc7fe8ff91f62166c1de4267828a1b4a132c9c1137a12ac4dc425785d60cda103ceb71e5e0a7c770411d823a3cb20dfd261037d01b6103806d13b227ac27189e6848309645ec4225937a13644dd41c39ed63fbc14e90b882bf070c0af4163806e058a100c16d0401032e85780ca840f081c2ee41ff844a07fa11ac16f10cd089e003890a841f1e241cc41939252064a0afc66b02bd081601f868a840301f449741f984ea321c11341f5821207b20dacd4d034506ce280844483474a341d59305041d066e58e831d14fd06660028a828317062c002819882470a8409180ca833329f45428a8115062a1c1dd8a7a8303139c43e92028197032c0c0819904fe3cf20ccc2a7054a3d22065c2b501963f841598f3a83030aa415182ab1edd04fe102813e82e30eac1d784090739045e1f980f882274bdc07d411181720a12074c3a503d1039e5a584d909e2268205fc5990f422fd205dc6e92521028e24f8264813f1424444409986a63fea037c345050901a608b838e80ab0cdc1a2815d1266065a016c483036a111200dcd1f013e028c1cb4003811a090c02a80030a5e18042bf8889043200b415c82bf03c6006a031cf09053e3b5a001c0550afe000c01680e880070bbc04580850486008c016805503c606dc31a80030afe08642f487570aaa169c2d2857f25864d4c28d86fb0ece151421e8231032a021c060881d0afa1e9c54a402d8c8a000e02a857f0432000c1208243011a14bc4448601005a0afc00dc71500360a42016c003118a0234121824100aa08640168055000614bc300857f1a82023404580850486008c11d8241043206dc0f085e70c32018c9d0872726da10e406d80c7036a0fd2031c0231012)))) (q (q (ReplayFast.packedGroup 6 0x84a04fd28d260a027c05140ab829206cc01240a39a9a0cf4199873308b6098a04fc333068a0cf4006800701ea4a34017814901be03846e9816d128a0104053809f081a48340128501027a055a04fc16d0a360bbc20e809f01460b941fd8081050e183c0d08402814707a49db82bf27a9027ea0e801b08a1023e858913303d100ce01981910eed01be1ff8aaf00dd00b628a802c804f0344019805f05e210cc3978027060a43ec28081fa803b0cb43648e2304f21ac4372801d038901f664e8cc70aca324202fce2300671e049c1847f0ee100c613a9002805f03d407180dd02f1009698d8024802b0514134400d801a4d8400a4027868e1cbc05c807c802b010c01391ef0029009e00680f901c2037c0a5800710a6157c2a8921d0b823bbc07d91e9082e044c88180c308ee13340084015801a0f2c00680f90b8247a40f7400d801a020c04480d501ea25142e0881702d205ac04691e903d22f64113826111f9003600a80070062030c07880d701a211f423b800d0a72029c9d08159012a025c04d88b9046a05ac2af855102d2008c88184cd06ee0b2c10c824300220e8468b802700660f6c003802f03f20fa449240338472251a017c16902d605b410380ff009e00bc17d903b1f7a405c16f8322805f143c0518577237d009e017802703f24672017c1690f7202ac16f87b48023008c18a816902d607a45ec8909044e23c452c8032801b00c406880f100220e7c0178023001a253c44780cc801b00c406b80d1005e008c45c8011073e0e9423e836d01e20054003808f038a0e04165800d046a017c16393c3060a091404f8360814715ec287408f84624d6413c400d8062035c068802f004622e4008839f074a3bbc23e82bd06da0ff423b80f10186005400381c507020b2c07e88990432017c073800d045a023c09081350239023e006804b0046001c0db82ef034a2ccc04786a70476028c3f681871881039e011800701ce154c0d281a90b5a06ac08187771abe01b4a0394688207001c08182af05e1039e07387771abe01b4100920d0995039e01180a3020500be008839f0062034406b80f101ce00bc0528e3702de0e049e18235058e017a073c23d129d00be0188011073e0e9423e82bd06da0ff406880d701e2030c00a8007014a039c13c81c507020b2c07e802f02422f640b5889917b208dc00382d502a6060a090ca191422286c1a18980805f0b2c0178237000e047c10381db028d00be1c083fd0242012c0178909044e23c41a1890482430b2c12182370432001c029811f80ae03cc080c26d0d1e13c458140f394624ca40c0865f0c0e09da073c03101ae034423e847700220af477783a5073e0db40788015088e06dc17781e902d6063411883810596226410c8243009606940738b3301e6023c01394070fda0cdc88187410bea04040a1811f042215ec799411f828640fc2b990408203040408f8f331e623ae431187e30d79047e00081750f7a3f4c235904082031bf408086231e1a048409d834f0b3605849fa862e811f047c37e808e823f3cbc81e8a9b237d03ce116818f004e2a7ca0387ed066e440c3a085f501e640cc1088f2681cf090c11b821900a6015c25a94070fda0cdc88187410bea039c08f853d028606b40cd80010f6e47fc1c28491236215cc8d741438ae215b42b59042823f047c0d6800120b61edc7e9823f2055047e0808193020e19ac315935d1bd5041e7728ebb053e3cd2080c00120b61edc3dd91ff24861f24808827d2059039e0738a9f01e606b482d903281e719ac31588af11561efc8f880011bd63c2a02bc2e1065a01b2029c207028e03fc00083f7069e166c08f40338202241a008c03108ee11f406880d701e23ba40ff80231172050c0088e370386091416540118062035c06881ff004648742a58549028647a445c801508fa3ba43bb847701e200cc13c81c507020b2c6af8899002203cc68b822b0432001c11692c304320ee402b81c100a6036c996830281e7017408383db141d004690e854b0a92050c8f4877707fa102c0068107258600343bb806d08da501c13780f3055a4fdc7f28feb1fea00447f84107800e0174105841d00da4edca0381068067035c0688023117203c40f4818d046207141c082cb1abe04fc083940716461ddc00692c3006507fe01880d71dd211f423b80f1002a47a46c7921d0a92152c2a6855103fe09e41658237000e4b0c10ec41d26122bb2105c41102160e520ffc0a501e210dc17781e9031a08c40e283811132067c02e8d170de64b0c052800703fe10720c9c1931d5d07fe04983fb1fb613243ca41f985920d6c1604103918a040c149411f9fa23ef481d903d06021eda073d1b91e5240d408f9184804f039c013416f868a05bc17e81d5917207120e1ce370386071403ec07d0725070ea03842d0a9a0dda0d6c2531e65066e8079189053e43320c9ced9053e3c320a3d039237a0a7c86f40ffa196403414f9186815743648db829f206101268388f250f4e40c2018c03101ea037c024802301c2214a018d33b12ba01240118043128a01d46c980f501be4cec946872f260a353400a8007006206dc1a59025002e0a841858b3303362c8c1b680c9015619240a290d504be1bcc0c9833881930a8453f40ab81da000424d87db0156088c8a840ab8c5203fa018c049002a49d4946933b0e5e) (q (ReplayFast.packedGroup 6 0x17409f828300da11fc03180ad0a361b34362841d11c20a2a036cb2300670cc4142809300663aaa035cef31fc602e450340658e1a26ca031c44f174d01861828110803f007c296839105c20fb43f6405788864a2c36740558eee4b8428082e080a7448c779905302be421a017c01100460034017910b01f64a0ca1483cb064a014c777805703e9014e008802f01f6035ca14907924160f34029802f285203ec94183cb0022008c1928077001a015402bc05103ca067409e807080ab0f2c0f7880b28ca1c7c0eb80651116301a029c9b707360592017c011004600bc2e080a702b203d41c0844080670a6c14b82b11dcd00be006802f0a3a4f844748262805f02940088023001a111c0178041203a202ca3291e303ba152428e8eef075606d45b593e107c6016c1ce83130f3200cc0ca84291946058c6fb402f836e00340299305005d014e22380f101ae014c165402f8a3a0034777810903d2174c2ef841705de029400880071a9a00bc5b5805500ae0b8c989910f18da0b4202bc0230d8a1cb412d813d032d015620a800514fd014e0ca8087000a2072008c011000e014c042832504960492029c05306660d1419e8011001a482c83c9283079a071c3d983ff23a6120c34d813d05b1014e07d8011801a001c0088003013e03c406b817d059500c678e8eb3053e3b72008c09f01a201cc11e808b0432001c018801100aa1434029405581a200342238007039e014e0e281251171013607881bb003b001c5764013839e240c0ea4011813e00c417880d101e201cc11b823d01160214006814d029e4e841bf80130c8a3bbc047801102821c4c38a841b0bb60e8c15b804d0dee2c9411b823d088e0074029803706ca20e43e083a9009609645464053846e08f404583510372015c07992a2809b08f40a0823701160864223804d17aa06e492c92a311d203cc0258057098602c2026c1cd003b08dc11e808b000e047c1034011810a08dc0688645011e3bbc9d083fd029e053407e80f1018608f40458219001a111c003812100221c4c38a841b0bb60e8c15b801d0dee28b200ec81d00fe01b2008ceef0c8a4e840a7814d01a203c40618237047a022c0428219001a111c003882902a60eac00e83370232004402b83c31132012c02686f70d1d013640e850f1e09004e04f837f00e64e840a6803105e21bd406880f1046e08f4045808504320c540068447000e014c009828d0e261c5420d85ed0ad2154444c804b009a14a428d8411258613ec19b8055220611cc17982d7093a091c106806300c201ac049c3a9006e36ca030cffd1fee3ffc248806080c7018c5d2882f107220d43f787c110ea0ea42598f2921423b4a031c1cd00c5004e0a682f117b2054c0b581af17f215242a986e300260152029c031145501361788715000e0a341bf93a1029e1074047930909064a8c098852d007b0fc41484031813e03440788073046e08f40458085043200342238007036e0bbc01881e1007a014c77781cf038a0b3c04b840f1172157c40b807b009a11fc29c87ff012620748b08f0112f24182049cfb704923e7a026c0d1001a111c00380932426095c48f87410ffe495404c80a3103a3c3c7cf804d24aa368c7594093888e001c29c891f0126207437b875481271ffc04c405381a203c404580850432003422380070cce226445c87270a5a071420d8231032a36ec04385e9018a15f467d87e10f4e20dc66188c9195d00f611b8e9f006206dc068823d010a0034003814d029e4e841bf803d082e10341d1852d1132158c33d808f00a611e4989875f1a2e09fa047c86d04ad014e44c80d1088e014c49a833680ff31ac027806280db02ac40e925880a70864196811900da247c07f8207009e0d44103881d1b461e7481d403d8062021404580d1029a106c1bf93a1036e08f410c800d088e001c33385e9113215a42a68581009614b467d803d066e046c28d85010e62132c217805301561bdc203809280a70ee403f403d810a001c01886671132012c9d0837f046e16d40db80c3047a086418a800d088e0bcc196811900a61044047848f25861354239803d00c2368c035cebb1d620f4c5d3403d800e00f418381270f9e21ec03540619ffa3fe47d88fc92512219490f403d8172031401e87d90fc221743df883700c2041c4648f11243e3b6a03fc04900fe1bdc75a80cd1ffd01fe0bb87e10f7e0184781827307ba0f42029c41d014200b2018c1b701a208dc11e8085043200340f4816b031a2264393823100961be4979819f034a01741bf807f066e0bcc08c805308220f0c018847f258500c60068829088e2c8c9618473174e02ac0188da311d63aea055c81d0171024e1af82c51b463ad2029c337023203f41fe81b70186001c12b806d00a618647ed809306a9014e0298137165d01fe0688727010a0034003851b065a107408d850100fe11e40ef840280ff001c2418bed00fe0d5204fc0730116021404f8945000e049204fd305001a01cc11e8d4d046e022c042800705de4cec07a928d128a00bc05380df02d6157c2a8856303d2199c20b840d220602ac12b8f8e80e701cc0a68095012e027c06b840f113205b40e3409fa67601ce04f807301ba0cbc0e240dd813e01cc0068075005e071a04fc2f7013d033601b8d7f06d502e62878062814702641b18a8f10663c6c7598ed12486) (ReplayFast.packedGroup 6 0x249ad804324c20dec074854d0b1a02440bc8075038e00140644009801a02941f280550a3a003421b80a507ca015401e80f501be4a3498282ef036e001c20b840d021200640f485df074600243248035028a00546e4800b042a4a84135825b0246151490a818a801300341f280f50012003c07a80df251a4c140178005002e013a004c00d07ca03d4004800f827a003a004c333067a1ccc00683e501ea037c9469305000e01048e093d501020024010855b003e009c135827b006501061f280f501be4a3498281c70b8e09440028a96807b0f9407a80e1251a4c141778169203a519493d81dd101601042a4854d128a05e413580750052071c1858cff000a00f455281710379015607a80e101be4c1405282ef036e00340038003010a022c42983b102d615440b4856303d21b4c1358667004e00a41d183df1245014e147943a809f29fc0de8128803f144400f854e80730dc40f44037832a08c46708087039e079c3d380391975000601b80010f82126c41c87db06d203141a0404d8ab215442f6403f807e0b2a01cc4e9084500ce1ef8198805f4f54077855b017900969d18024805b0bfc7fd8f010f4e4182013c1d324b1004e29b84fd002609c2012d14d22423be4063831680430cac0cb401f84d62abc086401b8a9207f2008c01b03e1003600880d5000e0224041808d128a072c00880d50112020c4a292bb01be003498281f7027230542ae8563007215640718d4d251a4cec046834b066a1bcc012875f032e181c0534013809e024a008c01101c60d1c1c08007003e322c017808b00260bb41a685f10186034444c88b90e5e03f499f83fd082e0e8c29681a70065004e017808b0022322c00f80e3068e0e04006800700260eac07a83af01860ff4167840d082e03f4016802125e6009c119809d00672c0c1368101017e4442013c00d00260eac00880e3068e0e0400f802f011603d41d7840d005a0e2c9798021059e03f420b80a507fa030c07c80070006322c5ec8a37006609149068027145a30f4383898280670c5411b809d0d1e09b40878b2a805b226411a8559146211c41ce40138022038c07c802d01a200bc045801f0022038c1a38381000e004c0b48233113222e457681a704a9004e01680d1005e022c10c801f001a111c01993a10e4e1fe40094033806600b400f801101c60d1c1c08007082204945768899034e1ec4096852c806700b4003802f01a2007c0198169046608743934033800e00b4008801f01c60d1c1c08a2b17b205ac44c81a715d900be00880e3068e00b406b82ca805b0bb4008401f886e00460088023001a001c01780850116202400f8325128a0b7400180d111321c9c01683a30e9614b412281e1254635c40dd805f05e100b600f802f0022008c0458085128a0344393841707fa226402588b90186001c00683250006202410c844707560e34029802d046620a40a081cf02ba03f4030812100660744178402d80a600bc04280110046022c00f8945113200341d5838b01a21c9c20b8007064a000c404824524b6508c634854d0dae015401680db001a0044017801f0046022c042894501a222641928053000e000c122942324b6153436b8eef0a960f1402e92f30096111c02681c90d1d014e01780850022008c045801f128a226400683ab071a0e2c97980d10e4e105c1fe804b0186001c19280031dde111c0db82ef03d205fc119804d00a611fc23c805701b616ec201872d2572184430580fd00b201c474e809315561f0c8dc405981ee1e8403c870704c9014e223800d0022007c003802f0046021419280030116251444c804b25e606dc0f48233009a0eac1c5838d020a05fc0688727082e22e4777805311a201ba029c06d005a036a026c04d00a6368c3e1857522a1014e7608efb1d9a3bf42ce8166809b014c892403da11e451c77b905702be4512016d295061a1cdc016401f805e02140088023011620240068007064a251400180d111321c9c00f805924d617c4146804d048a1c4c719805f0a5a00f410b82e1279e006a01ec309040600f202fc7150e264a8c101824f07660a4426384c10905016600f802f0022008c0458085128a034444c804b1172001c00683250006202410c80590466018c178805f0159018e414844702560574030815b147e2614035847f0512113c27884f91b5229249b58a4e80b3007c01780850022008c045894501a2001c00683250006091402e818900b101760a982f080b300440038023003e0274576401f805e021400880230116251444c80d10e4e001c006832500062024177805d02fe08cc0ee805908fe11e402b801f083a146c0568619078a018a00fc52d00460fb400f80630f0e1dd40564059805e021400880230116251444c8809064a01740ee852d02fe03443938007001a000c02c80ad0a3610741c8806c80e342148b74059805e021400880230116251444c8809064a01740ee852d0e9605fc17781b7009603443938007001a000c223822900b2146c02584470452001c20e839100b201b6011822080bb0044011802f010a0c9417781b70116251444c804b01a222e4003800d0006202410c8447048a073c0ae806100ba0afc147841b0ace15a42c0806c80d701ac40e80931d550176003800d004602141928003048a06dc04589451132012c06887271172086422381e91052))) (q (ReplayFast.packedGroup 6 0x50e41338774800b004401181b70002002c0678003046206340aa8787068a0d1c00680070012023469e943907de01443b9804b0a5a19241b98027010e0014065890d194603b44b6400580020234008800300160034067943902aa08c40c6802307de14b400482ef01824b0c0ac800507460f52004c003046206340f48003046206340f68015001600040469377204a001c00880030f0e003406794390ee619240aa8231031a008c1f7852d06920bbc004801319f6338c22740158016000404693770a9a152c81280070022000c3c3800d019e50e43b9864902aa08c40c6802307de14b408a838b22064acca1487870ee60d14177801304f633fc2274013868a09343568dfe80230004099800b9a9a000e000800d0112005407d8001001a005c00080830112000c01189448007002c00080830112000c003894500320bbc333400b8002002c008935f0045004600580110001002e00080830112003400580130033000404680830112001c09981cb1289002e00080830112003400580138046004c4a280190409002e0018eef0002003404485df06f60ba40f185e70ba606dc0468083000e04cc09c80f5260a251406f83b100b6158c00592af0da6247c13d83288033000404a8097116a4cea009c1f700010026000808d043635ec2284003800202340418089001a000c06783d907c6298c21580230169000e22b80a50002003400980030002020c0448007128a05a40118a3100122bb2009c3d90409000e000800d0006005c22b4003800600042068019003603c400982ce80371c7c8f38117075616bc38e4019881a000400680f5011224dc2ac855106f606d2001c001001a000c00bc0d3002b033c1ec80188007000c00b9343014d000e000800d00060f6400a40178002003400b80f101a6033c00cc20514c6061200bc457001a000c0788015814a0812001c001001a0224041800306f615444a240038002020c044840d0006001c00a40038002000c942801180221d14070842b002702341f1401191be0002001c2e9000600040069109274202241d7926100720dea001c00301e20f9c007c08d0001000e000800d01ea07dc0019261001300040f4816b025d000e00080f5081a06d42ac8936800300240ac8013001e00042c18009001a029c747933a8003002483e800f00120034003800100060a340269213010a022c200894501b2124c05b80b3013601ec2a789510a2205440f98a2a8007001c004800d086e0bbc0f18667051e029c393943b02f2025c04d933b016e3a0468b921315fe25443dc8b228003000400483a7001e002400680a70006022c99d802b01b1000e00480a71dde4cfc393933b002219ba000c00f00120e9c2d380070006086400681b7086e022c17781e303c2177c05385c127423bbc99f933b081e19bc8e3802b016e149c07280bb04121b4c90980172592009c004800d000e006400d81f9165200b40008a948037002400387ff004e00b400080308033009c00c81f916520d9c14040198ffe1ee200bc78100d2083c2888151046e1dbc06d8024801f003c009c00d19e6002422b400f801241f400780130012001c8848aec8027003c00483af075a00340538eef267e4cec74785490aa20e743938011816e042a007c009001a001c21b808b05de029c88493a12676103c06c80b7001e0dd4001801108a2345c0038bb3092e484c57f4011847a004c30e8bb2801f06fc22883ac801300246a6800f001a33ca007c007001a00240aa80111a9a03e43a5800f002e006c00182190031006e07c8715003643da00ccd4d02aa03e43a581951b7638dc0608231004e006437a801d08c2211403e401d8462331c3d38d3480330d1c1784017832a353410c80c1046200340db91c7016e021c2be87a71966112c0e740118012055407c8d4d002231a410c80c10462143400c8417002e0e7c0ca8ce1010e073c01b87a708c2112c6638cb3016e19a200cc3490039005e3c6938f1a9a03040068417075605ec8f38a26802300240aa80f91a9a38dc118818d01821e3400682ef238e07a4827880b010a022c93080b7047a4a44008801715fe10441cb401780561e1c20b840d073a154c00d83c50ee20c64214843902a237ca008c195029e0eac0098dfb194637dc0ec8de4801f0e941bc4009801241e407d800d07c900260528011001e0034004804701ea4a3400b8247102e038c0758043077d005e003825c802702b495880168023001c00c8009002217c4645806702f2003c38a800d0026413c76f826280274074982933b251a0cec135802916762a946078013148602a429b827102e612442bc902e8023029400c800f001249f400893e1003e0034982928d00424b0c006813d04c606c4057803b0a92155417c8716804300145d589f1155a2a9c25482c28023003c00880f1007d0046004800f00324c1407a80e1000e04f4131825d216202bc20e80110fca0a5200fc0f107c6057200cc00f003200240068cf301ea48441314019803200340078cf280330024007840d0032105c0068007260a4cec0d185530aaa097c135882901ea038c1d59305258e4a3400681412206153c2888151000a01241ab89f28033011491c85490345004e0098b3a802f01945914015928a15641a681b4801f001c004800d014a021404583e5024a2512004c00d086e02941f280f5251a) (q (ReplayFast.packedGroup 1 0x400580cf0022008c1f7852d00120014006800705de014c1d181588013002c002800f28a6004400080cf000608c40c68787001a001c0f582ef0da2) (ReplayFast.packedGroup 0 0x50002000c118818d011a098a002c0032852000c0aa8231031a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38239 : (runProg 6 (evenMask 217) (s38239,get4 s38239 0) p38239).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1.H1 := by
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
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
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
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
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
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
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
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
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
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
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
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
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
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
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
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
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
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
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
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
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
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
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
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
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
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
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
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2516 := (m.upC 48 0 [50, 32] (by decide))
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
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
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
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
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
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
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
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2980 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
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
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3083 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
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
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3345 := (m.bitC 2 3 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3930 := (m.poolC true [31] [16, 32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4259 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4269 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4271 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4398 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4545 := (m.poolC true [31, 59] [16] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4581 := (m.poolC true [35, 59] [16] 0 0 (by decide))
  have Z4582 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4609 := (m.poolC true [37, 55] [16] 0 0 (by decide))
  have Z4611 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4617 := (m.poolC true [37, 61] [16] 0 0 (by decide))
  have Z4619 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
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
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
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
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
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
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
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
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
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
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5934 := (m.poolC false [43] [30, 46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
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
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [18, 34] [30] 1 0 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6473 := (m.poolC false [27, 43] [30] 0 0 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6475 := (m.poolC false [27, 43] [46] 0 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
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
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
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
  have Z6582 := (m.poolC false [34, 43] [30] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6634 := (m.poolC false [39, 43] [30] 1 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6701 := (m.poolC false [51, 53] [30] 0 0 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [18, 36, 45] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [20, 36, 45] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [24, 40, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 45] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h24 h32 h36 h68 h70 h72 h76 h88 h90 h96 h102 h108 h128
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := (R u70 Z247 70)
  have u8 := (R u72 Z353 72)
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u80 := (R u79 (R u76 (R u72 Z789 72) 76) 79)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s38239 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3547,Z7253,(R u1 Z3 1)⟩,⟨Z1049,(R (R Z5211 u32 32) u96 96),Z1049,Z1049⟩,⟨Z2033,(R (R Z5756 u36 36) u102 102),Z2033,Z2033⟩,⟨(R u113 Z2731 113),Z6532,(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3739,(R Z7429 u108 108),(R u65 Z239 65)⟩,⟨Z1274,(R (R Z5331 u90 90) u102 102),Z1274,Z1274⟩,⟨Z2182,Z5865,Z2182,Z2182⟩,⟨(R (R Z2910 u88 88) u128 128),Z6694,(R (R Z2910 u88 88) u128 128),(R (R Z2910 u88 88) u128 128)⟩⟩,⟨⟨(R u15 Z622 15),(R (R Z4212 u32 32) u96 96),Z7666,(R u15 Z622 15)⟩,⟨Z1482,(R Z5469 u36 36),Z1482,Z1482⟩,⟨Z2380,Z6172,Z2380,Z2380⟩,⟨Z3087,(R Z6841 u68 68),Z3087,Z3087⟩⟩,⟨⟨Z906,(R Z5059 u90 90),Z7778,Z906⟩,⟨Z1783,Z5641,Z1783,Z1783⟩,⟨(R u113 Z2569 113),Z6320,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨(R u127 Z3253 127),(R Z7158 u108 108),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3589,(R Z7273 u108 108),(R u65 Z26 65)⟩,⟨Z1081,(R (R Z5247 u32 32) u96 96),Z1081,Z1081⟩,⟨Z2084,(R Z5777 u36 36),Z2084,Z2084⟩,⟨Z2767,Z6572,Z2767,Z2767⟩⟩,⟨⟨(R u79 Z344 79),Z3794,Z7459,(R u79 Z344 79)⟩,⟨Z1298,(R (R Z5371 u32 32) u96 96),Z1298,Z1298⟩,⟨(R Z2238 u108 108),(R Z5982 u68 68),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u113 Z2958 113),(R Z6747 u68 68),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R Z693 u6 6),(R (R (R Z4380 u32 32) u90 90) u96 96),Z7693,(R Z693 u6 6)⟩,⟨Z1510,(R Z5531 u90 90),Z1510,Z1510⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6210,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3124,(R Z6870 u68 68),Z3124,Z3124⟩⟩,⟨⟨Z950,(R Z5110 u90 90),(R Z7825 u108 108),Z950⟩,⟨Z1847,Z5696,Z1847,Z1847⟩,⟨(R u49 Z2610 49),Z6412,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨(R u63 Z3272 63),(R Z7183 u108 108),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3649,Z7291,(R u70 (R u65 Z67 65) 70)⟩,⟨(R u70 Z1121 70),(R Z5269 u36 36),(R u70 Z1121 70),(R u70 Z1121 70)⟩,⟨Z2133,(R Z5799 u102 102),Z2133,Z2133⟩,⟨Z2801,(R Z6612 u108 108),Z2801,Z2801⟩⟩,⟨⟨(R u65 Z452 65),Z3842,Z7590,(R u65 Z452 65)⟩,⟨Z1363,Z5411,Z1363,Z1363⟩,⟨Z2331,(R Z6020 u68 68),Z2331,Z2331⟩,⟨Z2992,(R Z6768 u68 68),Z2992,Z2992⟩⟩,⟨⟨(R u15 Z728 15),(R (R Z4532 u32 32) u96 96),Z7721,(R u15 Z728 15)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z5547 u36 36) u90 90),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2514 49),Z6246,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3177,Z7044,Z3177,Z3177⟩⟩,⟨⟨(R u24 Z975 24),(R (R Z5146 u32 32) u96 96),Z7852,(R u24 Z975 24)⟩,⟨(R Z1918 u102 102),(R (R (R Z5721 u32 32) u96 96) u102 102),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨Z2669,Z6452,Z2669,Z2669⟩,⟨Z3359,Z7200,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R (R Z162 u8 8) u12 12),Z3701,Z7355,(R (R Z162 u8 8) u12 12)⟩,⟨(R u24 Z1186 24),Z5296,(R u24 Z1186 24),(R u24 Z1186 24)⟩,⟨Z2150,Z5823,Z2150,Z2150⟩,⟨(R u127 Z2852 127),Z6662,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),Z3875,Z7628,(R u79 (R u76 Z543 76) 79)⟩,⟨Z1398,(R Z5434 u102 102),Z1398,Z1398⟩,⟨Z2355,Z6134,Z2355,Z2355⟩,⟨(R u127 Z3045 127),(R Z6814 u68 68),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z4574 u36 36),Z7752,(R u49 (R u1 Z821 1) 49)⟩,⟨Z1730,(R Z5573 u90 90),Z1730,Z1730⟩,⟨(R u113 Z2537 113),Z6280,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3211,Z7107,Z3211,Z3211⟩⟩,⟨⟨Z1005,Z5174,Z1005,Z1005⟩,⟨(R Z1950 u6 6),(R (R Z5740 u32 32) u96 96),(R Z1950 u6 6),(R Z1950 u6 6)⟩,⟨Z2690,Z6494,Z2690,Z2690⟩,⟨Z3495,Z7237,Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3559,Z7258,(R u1 Z7 1)⟩,⟨Z1058,(R Z5222 u90 90),Z1058,Z1058⟩,⟨Z2061,(R (R Z5760 u36 36) u102 102),Z2061,Z2061⟩,⟨(R u113 Z2739 113),Z6544,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u72 (R u70 Z284 70) 72),Z3760,Z7435,(R u72 (R u70 Z284 70) 72)⟩,⟨(R Z1285 u90 90),(R Z5336 u90 90),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨(R Z2186 u108 108),Z5872,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R u49 Z2921 49),Z6701,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u79 Z645 79),Z4238,(R Z7673 u108 108),(R u79 Z645 79)⟩,⟨Z1493,Z5486,Z1493,Z1493⟩,⟨Z2387,Z6184,Z2387,Z2387⟩,⟨Z3095,(R Z6847 u68 68),Z3095,Z3095⟩⟩,⟨⟨(R Z914 u90 90),Z5066,Z7795,(R Z914 u90 90)⟩,⟨Z1799,(R (R Z5656 u32 32) u96 96),Z1799,Z1799⟩,⟨(R u113 Z2573 113),Z6334,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨(R u127 Z3257 127),(R Z7166 u108 108),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3602,Z7277,(R u65 Z30 65)⟩,⟨(R u24 Z1089 24),Z5257,(R u24 Z1089 24),(R u24 Z1089 24)⟩,⟨Z2099,(R Z5782 u36 36),Z2099,Z2099⟩,⟨Z2774,(R Z6582 u108 108),Z2774,Z2774⟩⟩,⟨⟨Z406,Z3810,(R Z7481 u108 108),Z406⟩,⟨Z1302,(R Z5378 u36 36),Z1302,Z1302⟩,⟨Z2245,(R Z5992 u68 68),Z2245,Z2245⟩,⟨Z2969,(R Z6752 u68 68),Z2969,Z2969⟩⟩,⟨⟨(R Z697 u6 6),(R (R Z4426 u32 32) u96 96),(R Z7700 u108 108),(R Z697 u6 6)⟩,⟨Z1520,(R (R (R Z5535 u32 32) u90 90) u96 96),Z1520,Z1520⟩,⟨Z2454,Z6218,Z2454,Z2454⟩,⟨(R u63 Z3140 63),(R (R Z6876 u68 68) u108 108),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z962,(R (R Z5116 u32 32) u96 96),(R Z7835 u108 108),Z962⟩,⟨(R Z1867 u68 68),(R (R (R Z5709 u32 32) u36 36) u96 96),(R Z1867 u68 68),(R Z1867 u68 68)⟩,⟨(R u113 Z2624 113),Z6426,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3322,Z7187,Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3665,Z7321,(R u65 Z71 65)⟩,⟨(R u24 Z1130 24),(R Z5273 u36 36),(R u24 Z1130 24),(R u24 Z1130 24)⟩,⟨Z2137,(R Z5803 u102 102),Z2137,Z2137⟩,⟨(R Z2805 u102 102),Z6624,(R Z2805 u102 102),(R Z2805 u102 102)⟩⟩,⟨⟨(R Z483 u12 12),Z3854,Z7596,(R Z483 u12 12)⟩,⟨Z1370,Z5415,Z1370,Z1370⟩,⟨Z2341,(R Z6028 u68 68),Z2341,Z2341⟩,⟨Z3003,(R Z6776 u68 68),Z3003,Z3003⟩⟩,⟨⟨(R u15 Z741 15),(R (R Z4539 u32 32) u96 96),(R Z7726 u108 108),(R u15 Z741 15)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R Z5552 u90 90) u102 102),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2525 113),Z6254,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3194,Z7052,Z3194,Z3194⟩⟩,⟨⟨Z980,(R Z5151 u36 36),Z980,Z980⟩,⟨Z1923,(R (R Z5725 u32 32) u96 96),Z1923,Z1923⟩,⟨Z2678,Z6468,Z2678,Z2678⟩,⟨Z3417,Z7217,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R (R (R Z166 u8 8) u12 12) u36 36),Z3716,Z7373,(R (R (R Z166 u8 8) u12 12) u36 36)⟩,⟨(R u24 (R Z1205 u8 8) 24),Z5303,(R u24 (R Z1205 u8 8) 24),(R u24 (R Z1205 u8 8) 24)⟩,⟨Z2154,Z5835,Z2154,Z2154⟩,⟨Z2871,Z6670,Z2871,Z2871⟩⟩,⟨⟨(R u79 Z551 79),Z3881,Z7632,(R u79 Z551 79)⟩,⟨(R u76 Z1428 76),Z5450,(R u76 Z1428 76),(R u76 Z1428 76)⟩,⟨Z2359,Z6148,Z2359,Z2359⟩,⟨(R u127 Z3056 127),(R Z6821 u68 68),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u113 (R u65 Z847 65) 113),(R Z4602 u102 102),Z7757,(R u113 (R u65 Z847 65) 113)⟩,⟨(R Z1736 u36 36),(R (R (R Z5598 u32 32) u36 36) u96 96),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨Z2541,Z6288,Z2541,Z2541⟩,⟨Z3221,(R Z7123 u108 108),Z3221,Z3221⟩⟩,⟨⟨(R (R Z1019 u68 68) u88 88),Z5186,(R (R Z1019 u68 68) u88 88),(R (R Z1019 u68 68) u88 88)⟩,⟨Z2001,(R (R Z5744 u32 32) u96 96),Z2001,Z2001⟩,⟨Z2694,Z6504,Z2694,Z2694⟩,⟨Z3501,Z7241,Z3501,Z3501⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3566,Z7263,(R u1 Z15 1)⟩,⟨Z1071,(R (R Z5226 u90 90) u102 102),Z1071,Z1071⟩,⟨(R u72 Z2065 72),(R Z5769 u36 36),(R u72 Z2065 72),(R u72 Z2065 72)⟩,⟨Z2750,Z6556,Z2750,Z2750⟩⟩,⟨⟨(R (R u70 Z298 70) u102 102),Z3764,Z7440,(R (R u70 Z298 70) u102 102)⟩,⟨Z1290,(R (R (R Z5363 u32 32) u36 36) u96 96),Z1290,Z1290⟩,⟨Z2191,(R Z5962 u68 68),Z2191,Z2191⟩,⟨(R u113 Z2940 113),Z6706,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u79 Z656 79),(R (R Z4269 u32 32) u96 96),(R Z7681 u108 108),(R u79 Z656 79)⟩,⟨Z1497,Z5502,Z1497,Z1497⟩,⟨(R Z2396 u102 102),Z6192,(R Z2396 u102 102),(R Z2396 u102 102)⟩,⟨Z3101,(R Z6857 u68 68),Z3101,Z3101⟩⟩,⟨⟨Z934,Z5082,(R Z7808 u108 108),Z934⟩,⟨Z1810,(R (R Z5660 u32 32) u96 96),Z1810,Z1810⟩,⟨(R u113 Z2577 113),Z6342,(R u113 Z2577 113),(R u113 Z2577 113)⟩,⟨(R u127 Z3261 127),Z7171,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩⟩,⟨⟨⟨Z35,Z3633,(R Z7283 u108 108),Z35⟩,⟨Z1107,(R (R Z5261 u32 32) u96 96),Z1107,Z1107⟩,⟨Z2112,(R Z5786 u36 36),Z2112,Z2112⟩,⟨Z2781,Z6592,Z2781,Z2781⟩⟩,⟨⟨(R u65 Z434 65),Z3817,(R Z7573 u108 108),(R u65 Z434 65)⟩,⟨Z1306,(R Z5386 u102 102),Z1306,Z1306⟩,⟨(R (R Z2266 u12 12) u36 36),(R Z6000 u68 68),(R (R Z2266 u12 12) u36 36),(R (R Z2266 u12 12) u36 36)⟩,⟨Z2980,(R Z6756 u68 68),Z2980,Z2980⟩⟩,⟨⟨(R u70 Z706 70),(R (R (R Z4514 u32 32) u36 36) u96 96),Z7705,(R u70 Z706 70)⟩,⟨Z1546,(R (R (R Z5539 u32 32) u90 90) u96 96),Z1546,Z1546⟩,⟨Z2477,Z6226,Z2477,Z2477⟩,⟨(R u127 Z3153 127),(R Z6881 u68 68),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z966,Z5137,Z7841,Z966⟩,⟨Z1871,(R (R (R Z5713 u32 32) u36 36) u96 96),Z1871,Z1871⟩,⟨(R u113 Z2635 113),Z6436,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3328,Z7192,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3680,Z7341,(R u1 Z104 1)⟩,⟨Z1171,(R Z5278 u102 102),Z1171,Z1171⟩,⟨Z2141,(R Z5808 u102 102),Z2141,Z2141⟩,⟨(R u127 Z2834 127),(R Z6634 u108 108),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u76 Z489 76),Z3861,Z7610,(R u76 Z489 76)⟩,⟨Z1382,(R (R (R Z5420 u32 32) u90 90) u96 96),Z1382,Z1382⟩,⟨Z2345,Z6108,Z2345,Z2345⟩,⟨(R Z3014 u90 90),(R Z6786 u68 68),(R Z3014 u90 90),(R Z3014 u90 90)⟩⟩,⟨⟨(R u79 Z750 79),(R (R Z4545 u32 32) u96 96),Z7730,(R u79 Z750 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5558 u90 90) u102 102),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2529 113),Z6262,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3198,Z7081,Z3198,Z3198⟩⟩,⟨⟨Z984,(R Z5156 u36 36),Z984,Z984⟩,⟨Z1929,(R (R Z5732 u32 32) u96 96),Z1929,Z1929⟩,⟨Z2682,(R Z6475 u108 108),Z2682,Z2682⟩,⟨Z3452,Z7223,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z221 65) 70),Z3722,(R Z7388 u108 108),(R u70 (R u65 Z221 65) 70)⟩,⟨Z1239,Z5309,Z1239,Z1239⟩,⟨Z2168,Z5845,Z2168,Z2168⟩,⟨Z2880,(R Z6678 u108 108),Z2880,Z2880⟩⟩,⟨⟨(R u76 Z594 76),Z4122,Z7640,(R u76 Z594 76)⟩,⟨(R (R Z1442 u90 90) u96 96),(R (R Z5456 u32 32) u96 96),(R (R Z1442 u90 90) u96 96),(R (R Z1442 u90 90) u96 96)⟩,⟨Z2363,Z6156,Z2363,Z2363⟩,⟨(R u127 Z3063 127),(R Z6827 u68 68),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z864,(R Z4617 u102 102),(R Z7761 u108 108),Z864⟩,⟨Z1754,(R (R Z5602 u32 32) u96 96),Z1754,Z1754⟩,⟨(R u49 Z2545 49),Z6302,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨(R Z3225 u128 128),Z7131,(R Z3225 u128 128),(R Z3225 u128 128)⟩⟩,⟨⟨Z1023,(R Z5198 u36 36),Z1023,Z1023⟩,⟨Z2009,(R (R Z5748 u32 32) u96 96),Z2009,Z2009⟩,⟨Z2698,(R Z6516 u108 108),Z2698,Z2698⟩,⟨Z3519,Z7245,Z3519,Z3519⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3577,Z7269,(R u65 Z22 65)⟩,⟨Z1076,(R Z5231 u90 90),Z1076,Z1076⟩,⟨(R u72 Z2075 72),(R Z5773 u36 36),(R u72 Z2075 72),(R u72 Z2075 72)⟩,⟨Z2761,Z6564,Z2761,Z2761⟩⟩,⟨⟨(R u79 (R u72 Z334 72) 79),Z3771,Z7446,(R u79 (R u72 Z334 72) 79)⟩,⟨Z1294,(R (R Z5367 u32 32) u96 96),Z1294,Z1294⟩,⟨Z2214,(R Z5970 u68 68),Z2214,Z2214⟩,⟨(R u113 Z2952 113),(R Z6731 u68 68),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u79 Z660 79),Z4302,Z7688,(R u79 Z660 79)⟩,⟨Z1506,(R (R (R Z5510 u32 32) u90 90) u96 96),Z1506,Z1506⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6200,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R Z3119 u128 128),(R Z6866 u68 68),(R Z3119 u128 128),(R Z3119 u128 128)⟩⟩,⟨⟨Z940,(R (R Z5105 u36 36) u90 90),(R Z7818 u108 108),Z940⟩,⟨Z1814,(R Z5665 u36 36),Z1814,Z1814⟩,⟨(R u49 Z2596 49),Z6402,(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨(R u63 Z3266 63),Z7177,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3641,Z7287,(R u1 Z43 1)⟩,⟨Z1111,(R (R Z5265 u32 32) u96 96),Z1111,Z1111⟩,⟨Z2125,(R Z5793 u102 102),Z2125,Z2125⟩,⟨Z2792,Z6600,Z2792,Z2792⟩⟩,⟨⟨(R u65 Z446 65),Z3829,Z7584,(R u65 Z446 65)⟩,⟨Z1311,Z5399,Z1311,Z1311⟩,⟨Z2318,(R (R Z6012 u68 68) u108 108),Z2318,Z2318⟩,⟨Z2988,(R Z6761 u68 68),Z2988,Z2988⟩⟩,⟨⟨(R u70 Z717 70),(R (R Z4522 u32 32) u96 96),Z7711,(R u70 Z717 70)⟩,⟨(R Z1550 u96 96),(R (R Z5543 u36 36) u90 90),(R Z1550 u96 96),(R Z1550 u96 96)⟩,⟨(R (R Z2504 u80 80) u128 128),Z6234,(R (R Z2504 u80 80) u128 128),(R (R Z2504 u80 80) u128 128)⟩,⟨(R u127 Z3164 127),Z7040,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u24 Z971 24),(R (R Z5142 u32 32) u96 96),(R Z7846 u108 108),(R u24 Z971 24)⟩,⟨Z1879,(R (R (R Z5717 u32 32) u96 96) u102 102),Z1879,Z1879⟩,⟨Z2654,Z6444,Z2654,Z2654⟩,⟨Z3352,Z7196,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3686,Z7349,(R u65 Z128 65)⟩,⟨(R Z1179 u88 88),Z5289,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2146,(R Z5813 u102 102),Z2146,Z2146⟩,⟨(R u127 Z2846 127),Z6648,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R Z510 u90 90),Z3868,(R Z7623 u108 108),(R Z510 u90 90)⟩,⟨Z1392,(R Z5428 u90 90),Z1392,Z1392⟩,⟨Z2350,Z6126,Z2350,Z2350⟩,⟨Z3018,(R Z6809 u68 68),Z3018,Z3018⟩⟩,⟨⟨(R u79 Z754 79),(R (R Z4550 u32 32) u96 96),Z7744,(R u79 Z754 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5566 u90 90),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2533 113),Z6272,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3203,(R Z7102 u108 108),Z3203,Z3203⟩⟩,⟨⟨(R u24 Z988 24),(R Z5161 u102 102),(R u24 Z988 24),(R u24 Z988 24)⟩,⟨Z1936,(R (R Z5736 u32 32) u96 96),Z1936,Z1936⟩,⟨Z2686,Z6486,Z2686,Z2686⟩,⟨Z3488,Z7227,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3732,Z7397,(R u65 Z232 65)⟩,⟨Z1254,(R (R Z5316 u32 32) u96 96),Z1254,Z1254⟩,⟨Z2172,Z5855,Z2172,Z2172⟩,⟨Z2897,(R Z6686 u108 108),Z2897,Z2897⟩⟩,⟨⟨(R (R (R u76 (R Z616 u68 68) 76) u80 80) u108 108),Z4174,Z7649,(R (R (R u76 (R Z616 u68 68) 76) u80 80) u108 108)⟩,⟨Z1470,(R (R Z5460 u32 32) u96 96),Z1470,Z1470⟩,⟨Z2368,Z6164,Z2368,Z2368⟩,⟨Z3082,(R Z6835 u68 68),Z3082,Z3082⟩⟩,⟨⟨Z887,Z4698,Z7767,Z887⟩,⟨Z1762,(R (R Z5606 u32 32) u96 96),Z1762,Z1762⟩,⟨(R u49 Z2549 49),Z6312,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨(R u63 Z3232 63),Z7144,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z1044,Z5205,Z1044,Z1044⟩,⟨Z2028,(R (R Z5752 u32 32) u96 96),Z2028,Z2028⟩,⟨(R u49 Z2707 49),Z6524,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3525,Z7249,Z3525,Z3525⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3550,Z7254,(R u1 Z4 1)⟩,⟨Z1051,(R Z5212 u36 36),Z1051,Z1051⟩,⟨Z2038,(R (R Z5757 u36 36) u102 102),Z2038,Z2038⟩,⟨(R u113 Z2732 113),Z6534,(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨(R u72 (R u70 Z275 70) 72),Z3756,Z7431,(R u72 (R u70 Z275 70) 72)⟩,⟨Z1280,(R Z5333 u90 90),Z1280,Z1280⟩,⟨(R Z2183 u108 108),Z5867,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R (R Z2911 u88 88) u128 128),Z6696,(R (R Z2911 u88 88) u128 128),(R (R Z2911 u88 88) u128 128)⟩⟩,⟨⟨(R u15 Z630 15),(R Z4214 u36 36),(R Z7668 u108 108),(R u15 Z630 15)⟩,⟨Z1483,(R Z5470 u36 36),Z1483,Z1483⟩,⟨Z2381,Z6174,Z2381,Z2381⟩,⟨Z3091,(R (R Z6843 u68 68) u108 108),Z3091,Z3091⟩⟩,⟨⟨(R Z911 u90 90),(R (R Z5062 u32 32) u96 96),(R Z7787 u108 108),(R Z911 u90 90)⟩,⟨(R Z1788 u36 36),(R (R (R Z5653 u32 32) u36 36) u96 96),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u113 Z2570 113),Z6328,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨(R u127 Z3254 127),Z7159,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3593,Z7274,(R u65 Z27 65)⟩,⟨Z1083,(R Z5248 u36 36),Z1083,Z1083⟩,⟨Z2087,(R Z5779 u36 36),Z2087,Z2087⟩,⟨Z2768,Z6576,Z2768,Z2768⟩⟩,⟨⟨(R u79 Z346 79),Z3797,Z7464,(R u79 Z346 79)⟩,⟨Z1299,(R (R Z5372 u32 32) u96 96),Z1299,Z1299⟩,⟨(R Z2240 u108 108),(R Z5986 u68 68),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z2961,(R Z6748 u68 68),Z2961,Z2961⟩⟩,⟨⟨Z694,(R Z4394 u90 90),Z7694,Z694⟩,⟨Z1517,(R (R (R (R Z5532 u32 32) u36 36) u90 90) u96 96),Z1517,Z1517⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6212,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u63 Z3127 63),(R Z6873 u68 68),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z951,(R Z5111 u90 90),(R Z7826 u108 108),Z951⟩,⟨Z1850,Z5701,Z1850,Z1850⟩,⟨(R u113 Z2621 113),Z6414,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3317,Z7184,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3651,Z7292,(R u70 (R u65 Z68 65) 70)⟩,⟨(R u70 Z1122 70),(R Z5270 u36 36),(R u70 Z1122 70),(R u70 Z1122 70)⟩,⟨Z2134,(R Z5800 u102 102),Z2134,Z2134⟩,⟨(R Z2802 u102 102),Z6616,(R Z2802 u102 102),(R Z2802 u102 102)⟩⟩,⟨⟨Z459,Z3847,(R Z7592 u108 108),Z459⟩,⟨Z1364,Z5412,Z1364,Z1364⟩,⟨Z2338,(R Z6022 u68 68),Z2338,Z2338⟩,⟨Z2994,(R Z6769 u68 68),Z2994,Z2994⟩⟩,⟨⟨(R u15 Z731 15),(R (R Z4534 u32 32) u96 96),Z7722,(R u15 Z731 15)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z5548 u36 36) u90 90),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2515 49),Z6248,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3182,(R Z7048 u108 108),Z3182,Z3182⟩⟩,⟨⟨(R u24 Z976 24),(R (R Z5147 u32 32) u96 96),(R u24 Z976 24),(R u24 Z976 24)⟩,⟨(R Z1919 u102 102),(R (R (R Z5722 u32 32) u96 96) u102 102),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R Z2670 u36 36),Z6454,(R Z2670 u36 36),(R Z2670 u36 36)⟩,⟨Z3412,Z7201,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R (R (R Z163 u8 8) u12 12) u36 36),Z3703,(R Z7357 u108 108),(R (R (R Z163 u8 8) u12 12) u36 36)⟩,⟨(R u24 Z1189 24),Z5298,(R u24 Z1189 24),(R u24 Z1189 24)⟩,⟨Z2151,Z5824,Z2151,Z2151⟩,⟨Z2855,Z6664,Z2855,Z2855⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),Z3878,Z7629,(R u79 (R u76 Z544 76) 79)⟩,⟨Z1403,Z5440,Z1403,Z1403⟩,⟨Z2356,Z6136,Z2356,Z2356⟩,⟨(R u127 Z3049 127),(R Z6815 u68 68),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z4581 u36 36),Z7753,(R u49 (R u1 Z827 1) 49)⟩,⟨(R Z1733 u36 36),(R Z5577 u90 90),(R Z1733 u36 36),(R Z1733 u36 36)⟩,⟨(R u113 Z2538 113),Z6282,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3212,(R Z7113 u108 108),Z3212,Z3212⟩⟩,⟨⟨Z1011,Z5177,Z1011,Z1011⟩,⟨Z1977,(R (R Z5741 u32 32) u96 96),Z1977,Z1977⟩,⟨Z2691,Z6496,Z2691,Z2691⟩,⟨Z3496,Z7238,Z3496,Z3496⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3560,(R Z7260 u108 108),(R u1 Z8 1)⟩,⟨Z1063,(R Z5223 u90 90),Z1063,Z1063⟩,⟨Z2062,(R Z5762 u36 36),Z2062,Z2062⟩,⟨(R u113 Z2743 113),Z6546,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u72 (R u70 Z285 70) 72),Z3761,Z7436,(R u72 (R u70 Z285 70) 72)⟩,⟨(R Z1286 u90 90),(R Z5337 u90 90),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2187,(R Z5934 u108 108),Z2187,Z2187⟩,⟨(R u49 Z2929 49),Z6702,(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R u79 Z646 79),Z4242,(R Z7678 u108 108),(R u79 Z646 79)⟩,⟨Z1494,Z5489,Z1494,Z1494⟩,⟨Z2390,Z6186,Z2390,Z2390⟩,⟨Z3096,(R (R Z6851 u68 68) u108 108),Z3096,Z3096⟩⟩,⟨⟨(R Z915 u90 90),Z5069,(R Z7798 u108 108),(R Z915 u90 90)⟩,⟨Z1800,(R (R Z5657 u32 32) u96 96),Z1800,Z1800⟩,⟨(R u113 Z2574 113),Z6336,(R u113 Z2574 113),(R u113 Z2574 113)⟩,⟨(R u127 Z3258 127),Z7168,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3613,Z7280,(R u65 Z31 65)⟩,⟨(R u24 Z1091 24),(R (R (R Z5258 u32 32) u36 36) u96 96),(R u24 Z1091 24),(R u24 Z1091 24)⟩,⟨Z2107,(R Z5783 u36 36),Z2107,Z2107⟩,⟨Z2775,(R Z6584 u108 108),Z2775,Z2775⟩⟩,⟨⟨(R u1 Z414 1),Z3811,Z7486,(R u1 Z414 1)⟩,⟨Z1303,(R Z5379 u36 36),Z1303,Z1303⟩,⟨Z2248,(R Z5994 u68 68),Z2248,Z2248⟩,⟨Z2972,(R Z6753 u68 68),Z2972,Z2972⟩⟩,⟨⟨(R u70 Z702 70),(R (R Z4428 u32 32) u96 96),Z7701,(R u70 Z702 70)⟩,⟨Z1525,(R (R (R Z5536 u32 32) u90 90) u96 96),Z1525,Z1525⟩,⟨Z2465,Z6220,Z2465,Z2465⟩,⟨Z3149,(R (R Z6877 u68 68) u108 108),Z3149,Z3149⟩⟩,⟨⟨Z963,(R Z5117 u36 36),(R Z7836 u108 108),Z963⟩,⟨(R (R Z1868 u68 68) u108 108),(R (R (R Z5710 u32 32) u36 36) u96 96),(R (R Z1868 u68 68) u108 108),(R (R Z1868 u68 68) u108 108)⟩,⟨(R u113 Z2632 113),(R Z6430 u108 108),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3324,Z7189,Z3324,Z3324⟩⟩⟩,⟨⟨⟨Z88,Z3671,Z7330,Z88⟩,⟨Z1155,(R Z5274 u36 36),Z1155,Z1155⟩,⟨Z2138,(R Z5804 u102 102),Z2138,Z2138⟩,⟨Z2806,Z6626,Z2806,Z2806⟩⟩,⟨⟨Z484,Z3858,Z7601,Z484⟩,⟨Z1375,Z5416,Z1375,Z1375⟩,⟨Z2342,Z6102,Z2342,Z2342⟩,⟨Z3005,(R Z6777 u68 68),Z3005,Z3005⟩⟩,⟨⟨(R u79 Z747 79),(R (R Z4540 u32 32) u96 96),Z7727,(R u79 Z747 79)⟩,⟨Z1659,(R (R Z5554 u90 90) u102 102),Z1659,Z1659⟩,⟨(R u113 Z2526 113),Z6256,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3195,Z7066,Z3195,Z3195⟩⟩,⟨⟨(R u24 Z981 24),(R Z5153 u36 36),(R u24 Z981 24),(R u24 Z981 24)⟩,⟨Z1925,(R (R Z5728 u32 32) u96 96),Z1925,Z1925⟩,⟨Z2679,Z6472,Z2679,Z2679⟩,⟨Z3418,Z7218,Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R (R (R Z167 u8 8) u12 12) u36 36),Z3718,Z7375,(R (R (R Z167 u8 8) u12 12) u36 36)⟩,⟨(R (R u24 (R Z1207 u8 8) 24) u32 32),Z5305,(R (R u24 (R Z1207 u8 8) 24) u32 32),(R (R u24 (R Z1207 u8 8) 24) u32 32)⟩,⟨Z2155,Z5837,Z2155,Z2155⟩,⟨(R u24 Z2872 24),Z6672,(R u24 Z2872 24),(R u24 Z2872 24)⟩⟩,⟨⟨(R u79 Z555 79),Z3884,Z7633,(R u79 Z555 79)⟩,⟨Z1429,Z5451,Z1429,Z1429⟩,⟨Z2360,(R Z6150 u108 108),Z2360,Z2360⟩,⟨(R u127 Z3057 127),(R (R Z6824 u68 68) u108 108),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z4606 u102 102),Z7758,(R u113 (R u65 Z853 65) 113)⟩,⟨Z1737,(R (R (R Z5599 u32 32) u96 96) u102 102),Z1737,Z1737⟩,⟨(R u49 Z2542 49),Z6290,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3222,Z7124,Z3222,Z3222⟩⟩,⟨⟨(R Z1020 u68 68),Z5189,(R Z1020 u68 68),(R Z1020 u68 68)⟩,⟨Z2002,(R (R Z5745 u32 32) u96 96),Z2002,Z2002⟩,⟨Z2695,Z6510,Z2695,Z2695⟩,⟨Z3505,Z7242,Z3505,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3572,Z7264,(R u1 Z18 1)⟩,⟨Z1072,(R Z5227 u90 90),Z1072,Z1072⟩,⟨(R u72 Z2066 72),(R Z5770 u36 36),(R u72 Z2066 72),(R u72 Z2066 72)⟩,⟨Z2753,Z6558,Z2753,Z2753⟩⟩,⟨⟨(R u15 Z320 15),Z3765,Z7441,(R u15 Z320 15)⟩,⟨Z1291,(R (R (R Z5364 u32 32) u96 96) u102 102),Z1291,Z1291⟩,⟨Z2204,(R Z5964 u68 68),Z2204,Z2204⟩,⟨(R u113 Z2943 113),Z6708,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u79 Z657 79),(R (R Z4270 u32 32) u96 96),Z7685,(R u79 Z657 79)⟩,⟨Z1499,Z5503,Z1499,Z1499⟩,⟨Z2397,Z6194,Z2397,Z2397⟩,⟨Z3106,(R Z6861 u68 68),Z3106,Z3106⟩⟩,⟨⟨Z935,Z5084,(R Z7810 u108 108),Z935⟩,⟨Z1811,(R (R Z5661 u32 32) u96 96),Z1811,Z1811⟩,⟨Z2593,Z6344,Z2593,Z2593⟩,⟨(R u127 Z3262 127),Z7172,(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3635,(R Z7284 u108 108),(R u1 Z37 1)⟩,⟨(R u70 Z1108 70),(R (R Z5262 u32 32) u96 96),(R u70 Z1108 70),(R u70 Z1108 70)⟩,⟨Z2115,(R Z5787 u36 36),Z2115,Z2115⟩,⟨Z2783,Z6594,Z2783,Z2783⟩⟩,⟨⟨(R u65 Z437 65),Z3823,Z7577,(R u65 Z437 65)⟩,⟨Z1307,(R Z5387 u102 102),Z1307,Z1307⟩,⟨(R (R Z2268 u12 12) u36 36),(R Z6006 u68 68),(R (R Z2268 u12 12) u36 36),(R (R Z2268 u12 12) u36 36)⟩,⟨Z2981,(R Z6757 u68 68),Z2981,Z2981⟩⟩,⟨⟨(R u70 Z714 70),(R (R (R Z4516 u32 32) u36 36) u96 96),Z7708,(R u70 Z714 70)⟩,⟨(R (R Z1547 u90 90) u96 96),(R (R (R Z5540 u32 32) u90 90) u96 96),(R (R Z1547 u90 90) u96 96),(R (R Z1547 u90 90) u96 96)⟩,⟨Z2478,Z6228,Z2478,Z2478⟩,⟨(R u127 Z3154 127),(R Z6882 u68 68),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z967,(R (R (R Z5138 u32 32) u36 36) u96 96),Z7842,Z967⟩,⟨Z1873,(R (R (R Z5714 u32 32) u36 36) u96 96),Z1873,Z1873⟩,⟨(R u113 Z2636 113),Z6438,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3341,Z7193,Z3341,Z3341⟩⟩⟩,⟨⟨⟨Z113,Z3682,Z7343,Z113⟩,⟨Z1174,(R Z5280 u102 102),Z1174,Z1174⟩,⟨Z2142,(R Z5809 u102 102),Z2142,Z2142⟩,⟨(R u127 Z2837 127),(R Z6636 u108 108),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u76 Z496 76),Z3862,(R Z7613 u108 108),(R u76 Z496 76)⟩,⟨Z1388,(R (R Z5422 u90 90) u102 102),Z1388,Z1388⟩,⟨Z2347,Z6110,Z2347,Z2347⟩,⟨(R Z3015 u90 90),(R (R Z6788 u68 68) u108 108),(R Z3015 u90 90),(R Z3015 u90 90)⟩⟩,⟨⟨(R u79 Z751 79),(R (R Z4546 u32 32) u96 96),Z7731,(R u79 Z751 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5561 u90 90),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2530 113),Z6264,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3199,Z7096,Z3199,Z3199⟩⟩,⟨⟨Z985,(R Z5158 u102 102),Z985,Z985⟩,⟨Z1930,(R (R Z5733 u32 32) u96 96),Z1930,Z1930⟩,⟨Z2683,(R Z6476 u108 108),Z2683,Z2683⟩,⟨Z3454,Z7224,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z225 65) 70),Z3726,Z7392,(R u70 (R u65 Z225 65) 70)⟩,⟨Z1242,Z5310,Z1242,Z1242⟩,⟨Z2169,Z5846,Z2169,Z2169⟩,⟨Z2886,(R Z6680 u108 108),Z2886,Z2886⟩⟩,⟨⟨(R (R u76 (R Z612 u68 68) 76) u80 80),(R Z4134 u90 90),Z7641,(R (R u76 (R Z612 u68 68) 76) u80 80)⟩,⟨Z1447,(R (R Z5457 u32 32) u96 96),Z1447,Z1447⟩,⟨Z2364,Z6158,Z2364,Z2364⟩,⟨Z3068,(R Z6829 u68 68),Z3068,Z3068⟩⟩,⟨⟨Z875,(R Z4619 u102 102),(R Z7762 u108 108),Z875⟩,⟨(R Z1759 u102 102),(R (R Z5603 u32 32) u96 96),(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨(R u49 Z2546 49),Z6306,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨(R Z3226 u128 128),(R Z7132 u108 108),(R Z3226 u128 128),(R Z3226 u128 128)⟩⟩,⟨⟨Z1025,Z5201,Z1025,Z1025⟩,⟨Z2024,(R (R Z5749 u32 32) u96 96),Z2024,Z2024⟩,⟨Z2699,Z6518,Z2699,Z2699⟩,⟨Z3521,Z7246,Z3521,Z3521⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3578,Z7270,(R u65 Z23 65)⟩,⟨(R u24 Z1077 24),(R Z5232 u90 90),(R u24 Z1077 24),(R u24 Z1077 24)⟩,⟨(R u72 Z2076 72),(R Z5774 u36 36),(R u72 Z2076 72),(R u72 Z2076 72)⟩,⟨Z2762,Z6566,Z2762,Z2762⟩⟩,⟨⟨(R u79 (R u72 Z335 72) 79),Z3773,Z7450,(R u79 (R u72 Z335 72) 79)⟩,⟨Z1295,(R (R Z5368 u32 32) u96 96),Z1295,Z1295⟩,⟨Z2230,(R Z5972 u68 68),Z2230,Z2230⟩,⟨(R u113 Z2953 113),(R Z6735 u68 68),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z669,(R (R Z4326 u32 32) u96 96),Z7689,Z669⟩,⟨Z1507,(R Z5520 u90 90),Z1507,Z1507⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6202,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R (R Z3120 u108 108) u128 128),(R Z6867 u68 68),(R (R Z3120 u108 108) u128 128),(R (R Z3120 u108 108) u128 128)⟩⟩,⟨⟨Z941,(R (R Z5106 u90 90) u102 102),Z7819,Z941⟩,⟨Z1815,(R Z5669 u36 36),Z1815,Z1815⟩,⟨(R u49 Z2597 49),Z6406,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨(R u63 Z3267 63),Z7178,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3642,Z7288,(R u1 Z44 1)⟩,⟨(R u70 Z1112 70),(R (R Z5266 u32 32) u96 96),(R u70 Z1112 70),(R u70 Z1112 70)⟩,⟨Z2128,(R Z5796 u102 102),Z2128,Z2128⟩,⟨Z2794,Z6604,Z2794,Z2794⟩⟩,⟨⟨(R u65 Z447 65),Z3830,Z7586,(R u65 Z447 65)⟩,⟨Z1314,Z5401,Z1314,Z1314⟩,⟨Z2319,(R Z6014 u68 68),Z2319,Z2319⟩,⟨Z2989,(R Z6762 u68 68),Z2989,Z2989⟩⟩,⟨⟨(R Z720 u80 80),(R (R Z4524 u32 32) u96 96),Z7714,(R Z720 u80 80)⟩,⟨(R Z1551 u90 90),(R (R Z5544 u36 36) u90 90),(R Z1551 u90 90),(R Z1551 u90 90)⟩,⟨(R (R (R Z2505 u80 80) u108 108) u128 128),Z6236,(R (R (R Z2505 u80 80) u108 108) u128 128),(R (R (R Z2505 u80 80) u108 108) u128 128)⟩,⟨(R u127 Z3165 127),Z7041,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z972,(R (R Z5143 u32 32) u96 96),(R Z7848 u108 108),Z972⟩,⟨Z1894,(R (R (R Z5718 u32 32) u96 96) u102 102),Z1894,Z1894⟩,⟨Z2658,Z6446,Z2658,Z2658⟩,⟨Z3353,(R Z7197 u108 108),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3690,Z7350,(R u65 Z129 65)⟩,⟨(R Z1180 u88 88),Z5292,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2147,(R Z5814 u102 102),Z2147,Z2147⟩,⟨(R u127 Z2847 127),(R Z6654 u108 108),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨Z512,Z3870,(R Z7625 u108 108),Z512⟩,⟨Z1393,(R Z5430 u90 90),Z1393,Z1393⟩,⟨Z2351,Z6128,Z2351,Z2351⟩,⟨(R u63 Z3024 63),(R Z6810 u68 68),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u79 Z755 79),(R (R Z4552 u32 32) u96 96),Z7746,(R u79 Z755 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5567 u90 90),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2534 113),(R Z6274 u108 108),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3208,Z7104,Z3208,Z3208⟩⟩,⟨⟨(R u24 Z989 24),(R Z5164 u102 102),(R u24 Z989 24),(R u24 Z989 24)⟩,⟨Z1938,(R (R Z5737 u32 32) u96 96),Z1938,Z1938⟩,⟨Z2687,Z6488,Z2687,Z2687⟩,⟨Z3489,(R Z7233 u108 108),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3733,Z7412,(R u65 Z233 65)⟩,⟨Z1259,(R Z5327 u90 90),Z1259,Z1259⟩,⟨Z2179,Z5856,Z2179,Z2179⟩,⟨(R Z2906 u128 128),(R Z6688 u108 108),(R Z2906 u128 128),(R Z2906 u128 128)⟩⟩,⟨⟨(R (R (R u76 (R Z617 u68 68) 76) u80 80) u108 108),Z4178,(R Z7655 u108 108),(R (R (R u76 (R Z617 u68 68) 76) u80 80) u108 108)⟩,⟨Z1478,(R (R Z5461 u32 32) u96 96),Z1478,Z1478⟩,⟨Z2375,Z6166,Z2375,Z2375⟩,⟨Z3083,(R Z6836 u68 68),Z3083,Z3083⟩⟩,⟨⟨Z888,Z4710,Z7768,Z888⟩,⟨(R Z1763 u102 102),(R (R Z5607 u32 32) u96 96),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u49 Z2550 49),Z6314,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨(R u63 Z3233 63),Z7149,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z1045,Z5206,Z1045,Z1045⟩,⟨Z2029,(R (R Z5753 u36 36) u102 102),Z2029,Z2029⟩,⟨(R u49 Z2717 49),Z6526,(R u49 Z2717 49),(R u49 Z2717 49)⟩,⟨Z3528,Z7250,Z3528,Z3528⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3553,Z7255,(R u1 Z5 1)⟩,⟨Z1052,(R Z5213 u102 102),Z1052,Z1052⟩,⟨Z2044,(R (R Z5758 u36 36) u102 102),Z2044,Z2044⟩,⟨(R u113 Z2733 113),Z6536,(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨(R u72 (R u70 Z276 70) 72),Z3758,Z7432,(R u72 (R u70 Z276 70) 72)⟩,⟨(R Z1282 u90 90),(R Z5334 u90 90),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R Z2184 u108 108),Z5868,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨Z2912,Z6698,Z2912,Z2912⟩⟩,⟨⟨(R u15 Z632 15),(R Z4218 u102 102),Z7670,(R u15 Z632 15)⟩,⟨Z1490,(R Z5472 u36 36),Z1490,Z1490⟩,⟨Z2384,Z6176,Z2384,Z2384⟩,⟨Z3093,(R Z6844 u68 68),Z3093,Z3093⟩⟩,⟨⟨(R Z912 u90 90),(R Z5063 u36 36),(R Z7789 u108 108),(R Z912 u90 90)⟩,⟨(R Z1789 u36 36),(R (R (R Z5654 u32 32) u96 96) u102 102),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u113 Z2571 113),(R Z6330 u108 108),(R u113 Z2571 113),(R u113 Z2571 113)⟩,⟨(R u127 Z3255 127),Z7162,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3595,Z7275,(R u65 Z28 65)⟩,⟨Z1085,Z5251,Z1085,Z1085⟩,⟨Z2095,(R Z5780 u36 36),Z2095,Z2095⟩,⟨Z2769,Z6578,Z2769,Z2769⟩⟩,⟨⟨(R u72 (R u70 Z383 70) 72),Z3799,Z7466,(R u72 (R u70 Z383 70) 72)⟩,⟨Z1300,(R Z5375 u36 36),Z1300,Z1300⟩,⟨Z2241,(R Z5988 u68 68),Z2241,Z2241⟩,⟨Z2965,(R Z6749 u68 68),Z2965,Z2965⟩⟩,⟨⟨(R Z695 u6 6),(R Z4398 u90 90),Z7695,(R Z695 u6 6)⟩,⟨Z1518,(R (R (R (R Z5533 u32 32) u90 90) u96 96) u102 102),Z1518,Z1518⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6214 u108 108),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u63 Z3128 63),(R (R Z6874 u68 68) u108 108),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z953,(R Z5112 u90 90),Z7832,Z953⟩,⟨Z1856,Z5704,Z1856,Z1856⟩,⟨(R u113 Z2622 113),Z6416,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3318,Z7185,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3661,Z7296,(R u65 Z69 65)⟩,⟨(R Z1124 u88 88),(R Z5271 u36 36),(R Z1124 u88 88),(R Z1124 u88 88)⟩,⟨Z2135,(R Z5801 u102 102),Z2135,Z2135⟩,⟨(R Z2803 u102 102),Z6620,(R Z2803 u102 102),(R Z2803 u102 102)⟩⟩,⟨⟨Z478,Z3848,Z7593,Z478⟩,⟨Z1366,Z5413,Z1366,Z1366⟩,⟨Z2339,(R Z6024 u68 68),Z2339,Z2339⟩,⟨Z2997,(R (R Z6774 u68 68) u108 108),Z2997,Z2997⟩⟩,⟨⟨(R u15 Z732 15),(R (R Z4536 u32 32) u96 96),(R Z7724 u108 108),(R u15 Z732 15)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z5550 u36 36) u90 90),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2516 49),Z6250,(R u49 Z2516 49),(R u49 Z2516 49)⟩,⟨Z3184,Z7050,Z3184,Z3184⟩⟩,⟨⟨(R u24 Z977 24),(R (R Z5148 u36 36) u102 102),(R u24 Z977 24),(R u24 Z977 24)⟩,⟨(R Z1920 u102 102),(R (R (R Z5723 u32 32) u96 96) u102 102),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R Z2671 u36 36),Z6460,(R Z2671 u36 36),(R Z2671 u36 36)⟩,⟨Z3413,Z7215,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),Z3704,Z7360,(R (R Z164 u8 8) u36 36)⟩,⟨(R u24 Z1195 24),Z5299,(R u24 Z1195 24),(R u24 Z1195 24)⟩,⟨Z2152,Z5825,Z2152,Z2152⟩,⟨Z2859,Z6666,Z2859,Z2859⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),Z3879,Z7630,(R u79 (R u76 Z545 76) 79)⟩,⟨Z1409,(R (R Z5443 u32 32) u96 96),Z1409,Z1409⟩,⟨Z2357,Z6140,Z2357,Z2357⟩,⟨(R u127 Z3050 127),(R Z6816 u68 68),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z4582 u36 36),(R Z7754 u108 108),(R u49 (R u1 Z830 1) 49)⟩,⟨(R Z1734 u36 36),(R Z5581 u90 90),(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R u113 Z2539 113),Z6284,(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨Z3213,Z7117,Z3213,Z3213⟩⟩,⟨⟨(R (R Z1017 u68 68) u88 88),Z5178,(R (R Z1017 u68 68) u88 88),(R (R Z1017 u68 68) u88 88)⟩,⟨Z1978,(R (R Z5742 u32 32) u96 96),Z1978,Z1978⟩,⟨Z2692,Z6498,Z2692,Z2692⟩,⟨Z3498,Z7239,Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3563,Z7261,(R u1 Z9 1)⟩,⟨Z1064,(R (R (R Z5224 u32 32) u90 90) u96 96),Z1064,Z1064⟩,⟨(R u72 Z2063 72),(R Z5765 u36 36),(R u72 Z2063 72),(R u72 Z2063 72)⟩,⟨(R u113 Z2744 113),Z6548,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u72 (R u70 Z287 70) 72),Z3762,Z7437,(R u72 (R u70 Z287 70) 72)⟩,⟨Z1287,(R (R Z5341 u32 32) u96 96),Z1287,Z1287⟩,⟨(R Z2188 u108 108),(R Z5958 u68 68),(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R u49 Z2932 49),Z6703,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u79 Z647 79),Z4247,(R Z7679 u108 108),(R u79 Z647 79)⟩,⟨Z1495,Z5494,Z1495,Z1495⟩,⟨Z2393,Z6188,Z2393,Z2393⟩,⟨Z3097,(R Z6855 u68 68),Z3097,Z3097⟩⟩,⟨⟨Z917,(R Z5074 u90 90),Z7799,Z917⟩,⟨Z1801,(R (R Z5658 u32 32) u96 96),Z1801,Z1801⟩,⟨(R u113 Z2575 113),Z6338,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨(R u127 Z3259 127),Z7169,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3620,Z7281,(R u65 Z32 65)⟩,⟨Z1094,(R (R (R Z5259 u32 32) u96 96) u102 102),Z1094,Z1094⟩,⟨Z2108,(R Z5784 u36 36),Z2108,Z2108⟩,⟨Z2776,Z6588,Z2776,Z2776⟩⟩,⟨⟨(R u1 Z415 1),Z3813,Z7488,(R u1 Z415 1)⟩,⟨Z1304,(R Z5380 u36 36),Z1304,Z1304⟩,⟨Z2254,(R Z5996 u68 68),Z2254,Z2254⟩,⟨Z2977,(R Z6754 u68 68),Z2977,Z2977⟩⟩,⟨⟨Z704,(R (R Z4470 u32 32) u96 96),Z7703,Z704⟩,⟨Z1535,(R (R (R Z5537 u32 32) u90 90) u96 96),Z1535,Z1535⟩,⟨Z2475,Z6222,Z2475,Z2475⟩,⟨(R u127 Z3151 127),(R Z6878 u68 68),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z964,(R (R Z5127 u32 32) u96 96),Z7839,Z964⟩,⟨(R (R Z1869 u68 68) u108 108),(R (R (R Z5711 u32 32) u36 36) u96 96),(R (R Z1869 u68 68) u108 108),(R (R Z1869 u68 68) u108 108)⟩,⟨(R u113 Z2633 113),(R Z6432 u108 108),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3325,Z7190,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3672,Z7332,(R u1 Z91 1)⟩,⟨Z1167,(R Z5275 u36 36),Z1167,Z1167⟩,⟨Z2139,(R Z5805 u102 102),Z2139,Z2139⟩,⟨(R u63 Z2814 63),Z6628,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R Z485 u12 12),Z3859,Z7602,(R Z485 u12 12)⟩,⟨Z1376,(R Z5418 u90 90),Z1376,Z1376⟩,⟨Z2343,Z6104,Z2343,Z2343⟩,⟨Z3008,(R Z6782 u68 68),Z3008,Z3008⟩⟩,⟨⟨(R u79 Z748 79),(R (R Z4542 u32 32) u96 96),Z7728,(R u79 Z748 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5555 u90 90) u102 102),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2527 113),Z6258,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3196,Z7071,Z3196,Z3196⟩⟩,⟨⟨(R u24 Z982 24),(R Z5154 u36 36),(R u24 Z982 24),(R u24 Z982 24)⟩,⟨Z1926,(R (R Z5729 u32 32) u96 96),Z1926,Z1926⟩,⟨Z2680,(R Z6473 u108 108),Z2680,Z2680⟩,⟨Z3420,Z7220,Z3420,Z3420⟩⟩⟩,⟨⟨⟨Z194,Z3719,(R Z7378 u108 108),Z194⟩,⟨Z1235,Z5307,Z1235,Z1235⟩,⟨Z2156,Z5838,Z2156,Z2156⟩,⟨(R u24 Z2875 24),(R Z6674 u108 108),(R u24 Z2875 24),(R u24 Z2875 24)⟩⟩,⟨⟨(R u79 Z556 79),Z3886,Z7635,(R u79 Z556 79)⟩,⟨(R u76 Z1430 76),(R (R (R Z5454 u32 32) u36 36) u96 96),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2361,(R Z6152 u108 108),Z2361,Z2361⟩,⟨(R u127 Z3061 127),(R Z6825 u68 68),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z4609 u102 102),(R Z7759 u108 108),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1752,(R (R Z5600 u32 32) u96 96),Z1752,Z1752⟩,⟨(R u49 Z2543 49),Z6292,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3223,Z7126,Z3223,Z3223⟩⟩,⟨⟨(R (R Z1021 u68 68) u88 88),(R Z5194 u90 90),(R (R Z1021 u68 68) u88 88),(R (R Z1021 u68 68) u88 88)⟩,⟨Z2004,(R (R Z5746 u32 32) u96 96),Z2004,Z2004⟩,⟨Z2696,Z6512,Z2696,Z2696⟩,⟨Z3506,(R Z7243 u108 108),Z3506,Z3506⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3574,Z7265,(R u65 Z19 65)⟩,⟨Z1074,(R Z5229 u90 90),Z1074,Z1074⟩,⟨Z2073,(R Z5771 u36 36),Z2073,Z2073⟩,⟨Z2755,Z6560,Z2755,Z2755⟩⟩,⟨⟨(R u79 (R u72 Z328 72) 79),Z3767,Z7442,(R u79 (R u72 Z328 72) 79)⟩,⟨Z1292,(R (R Z5365 u32 32) u96 96),Z1292,Z1292⟩,⟨Z2210,(R Z5966 u68 68),Z2210,Z2210⟩,⟨(R u113 Z2946 113),Z6710,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u79 Z658 79),(R (R Z4271 u32 32) u96 96),Z7686,(R u79 Z658 79)⟩,⟨Z1500,Z5507,Z1500,Z1500⟩,⟨(R Z2398 u102 102),Z6196,(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨Z3112,(R (R Z6864 u68 68) u108 108),Z3112,Z3112⟩⟩,⟨⟨Z938,(R (R Z5091 u32 32) u96 96),Z7813,Z938⟩,⟨Z1812,(R (R Z5662 u32 32) u96 96),Z1812,Z1812⟩,⟨Z2594,Z6346,Z2594,Z2594⟩,⟨(R (R u127 Z3263 127) u128 128),Z7173,(R (R u127 Z3263 127) u128 128),(R (R u127 Z3263 127) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3637,(R Z7285 u108 108),(R u1 Z38 1)⟩,⟨Z1109,(R (R Z5263 u32 32) u96 96),Z1109,Z1109⟩,⟨Z2116,(R Z5788 u36 36),Z2116,Z2116⟩,⟨Z2788,Z6596,Z2788,Z2788⟩⟩,⟨⟨(R u65 Z440 65),Z3827,Z7578,(R u65 Z440 65)⟩,⟨Z1308,Z5397,Z1308,Z1308⟩,⟨Z2295,(R Z6008 u68 68),Z2295,Z2295⟩,⟨Z2984,(R (R Z6759 u68 68) u108 108),Z2984,Z2984⟩⟩,⟨⟨(R u70 Z715 70),(R (R (R Z4518 u32 32) u96 96) u102 102),Z7709,(R u70 Z715 70)⟩,⟨(R (R Z1548 u90 90) u96 96),(R (R (R Z5541 u32 32) u90 90) u96 96),(R (R Z1548 u90 90) u96 96),(R (R Z1548 u90 90) u96 96)⟩,⟨Z2479,Z6230,Z2479,Z2479⟩,⟨(R u127 Z3162 127),(R Z6883 u68 68),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z969,(R (R (R Z5139 u32 32) u96 96) u102 102),(R Z7843 u108 108),Z969⟩,⟨Z1874,(R (R (R Z5715 u32 32) u36 36) u96 96),Z1874,Z1874⟩,⟨Z2647,Z6440,Z2647,Z2647⟩,⟨Z3345,Z7194,Z3345,Z3345⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3683,Z7345,(R u65 Z126 65)⟩,⟨(R Z1176 u88 88),(R Z5281 u102 102),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2144,(R Z5810 u102 102),Z2144,Z2144⟩,⟨(R u127 Z2840 127),Z6640,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u76 Z498 76),Z3863,Z7616,(R u76 Z498 76)⟩,⟨Z1389,(R Z5426 u90 90),Z1389,Z1389⟩,⟨Z2348,Z6120,Z2348,Z2348⟩,⟨(R Z3016 u90 90),(R Z6791 u68 68),(R Z3016 u90 90),(R Z3016 u90 90)⟩⟩,⟨⟨(R u79 Z752 79),(R (R Z4547 u32 32) u96 96),Z7732,(R u79 Z752 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5562 u90 90),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2531 113),Z6266,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3200,Z7097,Z3200,Z3200⟩⟩,⟨⟨Z986,(R Z5159 u102 102),Z986,Z986⟩,⟨Z1932,(R (R Z5734 u32 32) u96 96),Z1932,Z1932⟩,⟨Z2684,Z6480,Z2684,Z2684⟩,⟨Z3458,Z7225,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z226 65) 70),Z3729,Z7393,(R u70 (R u65 Z226 65) 70)⟩,⟨Z1248,Z5311,Z1248,Z1248⟩,⟨Z2170,Z5853,Z2170,Z2170⟩,⟨Z2888,(R Z6682 u108 108),Z2888,Z2888⟩⟩,⟨⟨(R (R (R u76 (R Z613 u68 68) 76) u80 80) u108 108),(R (R Z4146 u32 32) u96 96),Z7642,(R (R (R u76 (R Z613 u68 68) 76) u80 80) u108 108)⟩,⟨Z1452,(R (R Z5458 u32 32) u96 96),Z1452,Z1452⟩,⟨Z2366,Z6160,Z2366,Z2366⟩,⟨Z3071,(R Z6831 u68 68),Z3071,Z3071⟩⟩,⟨⟨Z885,(R Z4620 u102 102),Z7765,Z885⟩,⟨(R Z1760 u102 102),(R (R Z5604 u32 32) u96 96),(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R u49 Z2547 49),Z6308,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨(R Z3227 u128 128),Z7133,(R Z3227 u128 128),(R Z3227 u128 128)⟩⟩,⟨⟨Z1027,Z5202,Z1027,Z1027⟩,⟨Z2025,(R (R Z5750 u32 32) u96 96),Z2025,Z2025⟩,⟨Z2700,Z6520,Z2700,Z2700⟩,⟨Z3522,Z7247,Z3522,Z3522⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3579,Z7271,(R u65 Z24 65)⟩,⟨(R u24 Z1078 24),(R (R Z5236 u32 32) u96 96),(R u24 Z1078 24),(R u24 Z1078 24)⟩,⟨(R Z2077 u102 102),(R Z5775 u36 36),(R Z2077 u102 102),(R Z2077 u102 102)⟩,⟨Z2765,Z6568,Z2765,Z2765⟩⟩,⟨⟨(R u79 Z340 79),Z3774,Z7451,(R u79 Z340 79)⟩,⟨Z1296,(R (R Z5369 u32 32) u96 96),Z1296,Z1296⟩,⟨(R Z2236 u108 108),(R Z5978 u68 68),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u113 Z2955 113),(R Z6740 u68 68),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z671,(R (R Z4328 u32 32) u96 96),Z7690,Z671⟩,⟨Z1508,(R (R (R Z5521 u32 32) u90 90) u96 96),Z1508,Z1508⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6204,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R (R Z3122 u108 108) u128 128),(R Z6868 u68 68),(R (R Z3122 u108 108) u128 128),(R (R Z3122 u108 108) u128 128)⟩⟩,⟨⟨Z948,(R Z5107 u90 90),(R Z7823 u108 108),Z948⟩,⟨Z1817,(R Z5670 u36 36),Z1817,Z1817⟩,⟨(R u49 Z2598 49),Z6408,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨(R u63 Z3269 63),Z7179,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3644,Z7289,(R u1 Z45 1)⟩,⟨(R u70 Z1119 70),(R (R Z5267 u32 32) u96 96),(R u70 Z1119 70),(R u70 Z1119 70)⟩,⟨Z2130,(R Z5797 u102 102),Z2130,Z2130⟩,⟨Z2797,Z6608,Z2797,Z2797⟩⟩,⟨⟨(R u65 Z449 65),Z3831,Z7587,(R u65 Z449 65)⟩,⟨Z1341,Z5404,Z1341,Z1341⟩,⟨Z2326,(R Z6016 u68 68),Z2326,Z2326⟩,⟨Z2990,(R Z6763 u68 68),Z2990,Z2990⟩⟩,⟨⟨(R u15 Z726 15),(R (R Z4528 u32 32) u96 96),Z7715,(R u15 Z726 15)⟩,⟨(R (R Z1552 u90 90) u96 96),(R (R Z5545 u36 36) u90 90),(R (R Z1552 u90 90) u96 96),(R (R Z1552 u90 90) u96 96)⟩,⟨(R u49 Z2509 49),Z6242,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3166 127),Z7042,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z973,(R (R Z5144 u32 32) u96 96),Z7850,Z973⟩,⟨Z1896,(R (R (R Z5719 u32 32) u96 96) u102 102),Z1896,Z1896⟩,⟨Z2665,Z6448,Z2665,Z2665⟩,⟨Z3355,Z7198,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3697,Z7351,(R u65 Z130 65)⟩,⟨Z1181,Z5294,Z1181,Z1181⟩,⟨Z2148,(R Z5815 u102 102),Z2148,Z2148⟩,⟨(R u127 Z2849 127),(R Z6656 u108 108),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u15 Z531 15),Z3873,(R Z7626 u108 108),(R u15 Z531 15)⟩,⟨Z1394,Z5431,Z1394,Z1394⟩,⟨Z2352,Z6130,Z2352,Z2352⟩,⟨(R u63 Z3025 63),(R Z6811 u68 68),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R (R u79 Z757 79) u80 80),(R Z4562 u36 36),Z7747,(R (R u79 Z757 79) u80 80)⟩,⟨Z1712,(R Z5568 u90 90),Z1712,Z1712⟩,⟨(R u113 Z2535 113),(R Z6276 u108 108),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3209,Z7105,Z3209,Z3209⟩⟩,⟨⟨Z998,Z5166,Z998,Z998⟩,⟨Z1941,(R (R Z5738 u32 32) u96 96),Z1941,Z1941⟩,⟨Z2688,Z6490,Z2688,Z2688⟩,⟨Z3491,Z7235,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3735,Z7421,(R u65 Z237 65)⟩,⟨Z1260,(R Z5328 u90 90),Z1260,Z1260⟩,⟨Z2180,Z5857,Z2180,Z2180⟩,⟨(R (R Z2907 u88 88) u128 128),Z6690,(R (R Z2907 u88 88) u128 128),(R (R Z2907 u88 88) u128 128)⟩⟩,⟨⟨Z618,Z4190,(R Z7662 u108 108),Z618⟩,⟨Z1479,(R (R Z5462 u32 32) u96 96),Z1479,Z1479⟩,⟨Z2377,Z6168,Z2377,Z2377⟩,⟨Z3085,(R Z6837 u68 68),Z3085,Z3085⟩⟩,⟨⟨Z889,Z4718,Z7772,Z889⟩,⟨Z1765,(R Z5610 u36 36),Z1765,Z1765⟩,⟨(R u49 Z2551 49),Z6316,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨(R u63 Z3237 63),Z7150,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z1046,(R Z5208 u90 90),Z1046,Z1046⟩,⟨Z2030,(R (R Z5754 u36 36) u102 102),Z2030,Z2030⟩,⟨(R u49 Z2719 49),Z6528,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3536,Z7251,Z3536,Z3536⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3557,Z7256,(R u1 Z6 1)⟩,⟨Z1053,Z5220,Z1053,Z1053⟩,⟨(R (R Z2053 u8 8) u36 36),(R (R Z5759 u36 36) u102 102),(R (R Z2053 u8 8) u36 36),(R (R Z2053 u8 8) u36 36)⟩,⟨(R u113 Z2738 113),Z6540,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u70 Z281 70),Z3759,Z7434,(R u70 Z281 70)⟩,⟨(R Z1283 u90 90),(R Z5335 u90 90),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨(R Z2185 u108 108),Z5870,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R u49 Z2920 49),Z6700,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u15 Z634 15),Z4234,Z7671,(R u15 Z634 15)⟩,⟨Z1492,Z5484,Z1492,Z1492⟩,⟨Z2386,Z6182,Z2386,Z2386⟩,⟨Z3094,(R Z6846 u68 68),Z3094,Z3094⟩⟩,⟨⟨Z913,(R Z5064 u102 102),Z7793,Z913⟩,⟨Z1798,(R (R Z5655 u32 32) u96 96),Z1798,Z1798⟩,⟨(R u113 Z2572 113),(R Z6332 u108 108),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨(R u127 Z3256 127),(R Z7163 u108 108),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3596,Z7276,(R u65 Z29 65)⟩,⟨(R u24 Z1087 24),Z5254,(R u24 Z1087 24),(R u24 Z1087 24)⟩,⟨Z2096,(R Z5781 u36 36),Z2096,Z2096⟩,⟨Z2773,Z6580,Z2773,Z2773⟩⟩,⟨⟨(R (R (R u72 (R Z404 u68 68) 72) u80 80) u88 88),Z3800,Z7472,(R (R (R u72 (R Z404 u68 68) 72) u80 80) u88 88)⟩,⟨Z1301,(R Z5376 u36 36),Z1301,Z1301⟩,⟨Z2243,(R Z5990 u68 68),Z2243,Z2243⟩,⟨Z2968,(R Z6751 u68 68),Z2968,Z2968⟩⟩,⟨⟨(R Z696 u6 6),(R Z4419 u90 90),Z7696,(R Z696 u6 6)⟩,⟨Z1519,(R (R (R Z5534 u32 32) u90 90) u96 96),Z1519,Z1519⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6216 u108 108),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u63 Z3138 63),(R (R Z6875 u68 68) u108 108),(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩,⟨⟨Z960,(R Z5114 u90 90),(R Z7833 u108 108),Z960⟩,⟨(R (R Z1866 u68 68) u108 108),(R (R (R (R Z5708 u32 32) u36 36) u96 96) u102 102),(R (R Z1866 u68 68) u108 108),(R (R Z1866 u68 68) u108 108)⟩,⟨(R u113 Z2623 113),Z6420,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3320,Z7186,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3663,Z7305,(R u65 Z70 65)⟩,⟨Z1129,(R Z5272 u36 36),Z1129,Z1129⟩,⟨Z2136,(R Z5802 u102 102),Z2136,Z2136⟩,⟨(R Z2804 u102 102),Z6622,(R Z2804 u102 102),(R Z2804 u102 102)⟩⟩,⟨⟨(R Z481 u12 12),Z3849,Z7594,(R Z481 u12 12)⟩,⟨Z1369,Z5414,Z1369,Z1369⟩,⟨Z2340,(R Z6026 u68 68),Z2340,Z2340⟩,⟨Z3002,(R Z6775 u68 68),Z3002,Z3002⟩⟩,⟨⟨(R u15 Z734 15),(R (R Z4538 u32 32) u96 96),(R Z7725 u108 108),(R u15 Z734 15)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z5551 u90 90) u102 102),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2524 49),Z6252,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3190,Z7051,Z3190,Z3190⟩⟩,⟨⟨Z978,(R Z5150 u36 36),Z978,Z978⟩,⟨(R Z1922 u102 102),(R (R (R Z5724 u32 32) u96 96) u102 102),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R Z2673 u36 36),Z6464,(R Z2673 u36 36),(R Z2673 u36 36)⟩,⟨Z3415,Z7216,Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u36 36),Z3706,Z7368,(R (R Z165 u12 12) u36 36)⟩,⟨(R (R u24 (R Z1203 u8 8) 24) u32 32),Z5301,(R (R u24 (R Z1203 u8 8) 24) u32 32),(R (R u24 (R Z1203 u8 8) 24) u32 32)⟩,⟨Z2153,Z5826,Z2153,Z2153⟩,⟨Z2860,Z6668,Z2860,Z2860⟩⟩,⟨⟨(R u79 Z550 79),Z3880,Z7631,(R u79 Z550 79)⟩,⟨(R (R Z1415 u12 12) u32 32),Z5449,(R (R Z1415 u12 12) u32 32),(R (R Z1415 u12 12) u32 32)⟩,⟨Z2358,Z6146,Z2358,Z2358⟩,⟨(R u127 Z3051 127),(R Z6817 u68 68),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z4590 u102 102),Z7755,(R u49 (R u1 Z831 1) 49)⟩,⟨(R Z1735 u36 36),(R Z5589 u102 102),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u113 Z2540 113),Z6286,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3220,Z7118,Z3220,Z3220⟩⟩,⟨⟨(R Z1018 u88 88),Z5183,(R Z1018 u88 88),(R Z1018 u88 88)⟩,⟨Z1984,(R (R Z5743 u32 32) u96 96),Z1984,Z1984⟩,⟨Z2693,Z6500,Z2693,Z2693⟩,⟨Z3500,Z7240,Z3500,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3564,Z7262,(R u1 Z12 1)⟩,⟨Z1070,(R (R Z5225 u36 36) u90 90),Z1070,Z1070⟩,⟨Z2064,(R Z5768 u36 36),Z2064,Z2064⟩,⟨(R u113 Z2745 113),(R Z6552 u108 108),(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u70 Z290 70),Z3763,(R Z7439 u108 108),(R u70 Z290 70)⟩,⟨Z1289,(R (R Z5352 u32 32) u96 96),Z1289,Z1289⟩,⟨Z2189,(R Z5960 u68 68),Z2189,Z2189⟩,⟨Z2935,Z6704,Z2935,Z2935⟩⟩,⟨⟨(R u79 Z648 79),(R Z4259 u90 90),(R Z7680 u108 108),(R u79 Z648 79)⟩,⟨Z1496,Z5500,Z1496,Z1496⟩,⟨(R Z2395 u102 102),Z6190,(R Z2395 u102 102),(R Z2395 u102 102)⟩,⟨Z3099,(R Z6856 u68 68),Z3099,Z3099⟩⟩,⟨⟨Z922,(R (R Z5077 u32 32) u96 96),Z7804,Z922⟩,⟨Z1809,(R (R Z5659 u32 32) u96 96),Z1809,Z1809⟩,⟨(R u113 Z2576 113),Z6340,(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨(R u127 Z3260 127),Z7170,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3632,Z7282,(R u65 Z34 65)⟩,⟨(R Z1101 u6 6),(R (R Z5260 u32 32) u96 96),(R Z1101 u6 6),(R Z1101 u6 6)⟩,⟨Z2110,(R Z5785 u36 36),Z2110,Z2110⟩,⟨Z2778,Z6590,Z2778,Z2778⟩⟩,⟨⟨(R u1 Z426 1),Z3816,Z7567,(R u1 Z426 1)⟩,⟨Z1305,(R Z5382 u102 102),Z1305,Z1305⟩,⟨(R (R Z2264 u12 12) u36 36),(R Z5998 u68 68),(R (R Z2264 u12 12) u36 36),(R (R Z2264 u12 12) u36 36)⟩,⟨Z2978,(R Z6755 u68 68),Z2978,Z2978⟩⟩,⟨⟨(R u70 Z705 70),(R (R Z4472 u32 32) u96 96),Z7704,(R u70 Z705 70)⟩,⟨Z1536,(R (R (R Z5538 u32 32) u90 90) u96 96),Z1536,Z1536⟩,⟨Z2476,Z6224,Z2476,Z2476⟩,⟨(R u127 Z3152 127),(R Z6880 u68 68),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z965,(R Z5128 u36 36),Z7840,Z965⟩,⟨(R (R Z1870 u68 68) u108 108),(R (R (R Z5712 u32 32) u36 36) u96 96),(R (R Z1870 u68 68) u108 108),(R (R Z1870 u68 68) u108 108)⟩,⟨(R u113 Z2634 113),Z6434,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3326,Z7191,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3677,(R Z7338 u108 108),(R u1 Z92 1)⟩,⟨Z1168,(R Z5276 u36 36),Z1168,Z1168⟩,⟨Z2140,(R Z5807 u102 102),Z2140,Z2140⟩,⟨(R u63 Z2826 63),Z6632,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u76 Z486 76),Z3860,Z7604,(R u76 Z486 76)⟩,⟨Z1381,(R Z5419 u90 90),Z1381,Z1381⟩,⟨Z2344,Z6106,Z2344,Z2344⟩,⟨(R Z3013 u90 90),(R Z6783 u68 68),(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨(R u79 Z749 79),(R (R Z4544 u32 32) u96 96),Z7729,(R u79 Z749 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5556 u90 90) u102 102),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2528 113),Z6260,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3197,Z7080,Z3197,Z3197⟩⟩,⟨⟨(R u24 Z983 24),(R Z5155 u36 36),(R u24 Z983 24),(R u24 Z983 24)⟩,⟨Z1927,(R (R Z5730 u32 32) u96 96),Z1927,Z1927⟩,⟨Z2681,(R Z6474 u108 108),Z2681,Z2681⟩,⟨Z3451,(R Z7222 u108 108),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3721,Z7381,(R u1 Z213 1)⟩,⟨Z1236,Z5308,Z1236,Z1236⟩,⟨Z2167,Z5843,Z2167,Z2167⟩,⟨(R u24 Z2878 24),(R Z6676 u108 108),(R u24 Z2878 24),(R u24 Z2878 24)⟩⟩,⟨⟨(R u79 Z557 79),(R (R Z3930 u32 32) u96 96),(R Z7638 u108 108),(R u79 Z557 79)⟩,⟨(R u76 Z1440 76),(R (R (R Z5455 u32 32) u96 96) u102 102),(R u76 Z1440 76),(R u76 Z1440 76)⟩,⟨Z2362,Z6154,Z2362,Z2362⟩,⟨(R u127 Z3062 127),(R Z6826 u68 68),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z4611 u102 102),(R Z7760 u108 108),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1753,(R (R Z5601 u32 32) u96 96),Z1753,Z1753⟩,⟨(R u49 Z2544 49),Z6298,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨(R Z3224 u128 128),Z7127,(R Z3224 u128 128),(R Z3224 u128 128)⟩⟩,⟨⟨(R (R Z1022 u68 68) u88 88),(R (R Z5197 u32 32) u96 96),(R (R Z1022 u68 68) u88 88),(R (R Z1022 u68 68) u88 88)⟩,⟨Z2006,(R (R Z5747 u32 32) u96 96),Z2006,Z2006⟩,⟨Z2697,(R Z6514 u108 108),Z2697,Z2697⟩,⟨Z3517,Z7244,Z3517,Z3517⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3575,Z7268,(R u65 Z21 65)⟩,⟨Z1075,(R Z5230 u90 90),Z1075,Z1075⟩,⟨(R u72 Z2074 72),(R Z5772 u36 36),(R u72 Z2074 72),(R u72 Z2074 72)⟩,⟨Z2756,Z6562,Z2756,Z2756⟩⟩,⟨⟨(R u79 (R u72 Z331 72) 79),Z3769,Z7443,(R u79 (R u72 Z331 72) 79)⟩,⟨Z1293,(R (R Z5366 u32 32) u96 96),Z1293,Z1293⟩,⟨Z2212,(R Z5968 u68 68),Z2212,Z2212⟩,⟨(R u113 Z2947 113),Z6712,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u79 Z659 79),(R (R Z4272 u32 32) u96 96),Z7687,(R u79 Z659 79)⟩,⟨Z1505,(R Z5509 u90 90),Z1505,Z1505⟩,⟨(R Z2400 u102 102),Z6198,(R Z2400 u102 102),(R Z2400 u102 102)⟩,⟨(R (R Z3118 u108 108) u128 128),(R Z6865 u68 68),(R (R Z3118 u108 108) u128 128),(R (R Z3118 u108 108) u128 128)⟩⟩,⟨⟨Z939,(R (R (R Z5104 u32 32) u90 90) u96 96),Z7817,Z939⟩,⟨Z1813,(R (R Z5663 u36 36) u102 102),Z1813,Z1813⟩,⟨(R u49 Z2595 49),Z6348,(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨(R u63 Z3265 63),Z7176,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3639,(R Z7286 u108 108),(R u1 Z39 1)⟩,⟨(R u70 Z1110 70),(R (R Z5264 u32 32) u96 96),(R u70 Z1110 70),(R u70 Z1110 70)⟩,⟨Z2121,(R Z5790 u102 102),Z2121,Z2121⟩,⟨Z2790,Z6598,Z2790,Z2790⟩⟩,⟨⟨(R u65 Z441 65),Z3828,(R Z7583 u108 108),(R u65 Z441 65)⟩,⟨Z1310,Z5398,Z1310,Z1310⟩,⟨Z2300,(R (R Z6010 u68 68) u108 108),Z2300,Z2300⟩,⟨Z2986,(R Z6760 u68 68),Z2986,Z2986⟩⟩,⟨⟨Z716,(R (R (R Z4520 u32 32) u96 96) u102 102),Z7710,Z716⟩,⟨(R (R Z1549 u90 90) u96 96),(R (R (R Z5542 u36 36) u90 90) u102 102),(R (R Z1549 u90 90) u96 96),(R (R Z1549 u90 90) u96 96)⟩,⟨(R (R (R Z2503 u80 80) u108 108) u128 128),Z6232,(R (R (R Z2503 u80 80) u108 108) u128 128),(R (R (R Z2503 u80 80) u108 108) u128 128)⟩,⟨(R u127 Z3163 127),Z7038,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z970,(R (R Z5140 u32 32) u96 96),(R Z7845 u108 108),Z970⟩,⟨Z1875,(R (R (R Z5716 u32 32) u36 36) u96 96),Z1875,Z1875⟩,⟨Z2652,Z6442,Z2652,Z2652⟩,⟨Z3351,Z7195,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3684,(R Z7348 u108 108),(R u65 Z127 65)⟩,⟨(R Z1177 u88 88),(R Z5282 u102 102),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2145,(R Z5811 u102 102),Z2145,Z2145⟩,⟨(R u127 Z2841 127),Z6644,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u76 Z500 76),Z3866,(R Z7618 u108 108),(R u76 Z500 76)⟩,⟨Z1390,(R Z5427 u90 90),Z1390,Z1390⟩,⟨Z2349,Z6122,Z2349,Z2349⟩,⟨(R Z3017 u90 90),(R Z6808 u68 68),(R Z3017 u90 90),(R Z3017 u90 90)⟩⟩,⟨⟨(R u79 Z753 79),(R (R Z4548 u32 32) u96 96),Z7740,(R u79 Z753 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5563 u90 90),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2532 113),Z6270,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3201,Z7098,Z3201,Z3201⟩⟩,⟨⟨(R u24 Z987 24),(R Z5160 u102 102),(R u24 Z987 24),(R u24 Z987 24)⟩,⟨Z1935,(R (R Z5735 u32 32) u96 96),Z1935,Z1935⟩,⟨Z2685,Z6482,Z2685,Z2685⟩,⟨Z3460,Z7226,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z227 65) 70),Z3730,Z7395,(R u70 (R u65 Z227 65) 70)⟩,⟨Z1251,(R Z5313 u90 90),Z1251,Z1251⟩,⟨Z2171,Z5854,Z2171,Z2171⟩,⟨Z2891,(R Z6684 u108 108),Z2891,Z2891⟩⟩,⟨⟨(R (R u76 (R Z615 u68 68) 76) u108 108),(R (R Z4148 u32 32) u96 96),(R Z7647 u108 108),(R (R u76 (R Z615 u68 68) 76) u108 108)⟩,⟨Z1469,(R (R Z5459 u32 32) u96 96),Z1469,Z1469⟩,⟨Z2367,Z6162,Z2367,Z2367⟩,⟨Z3075,(R (R Z6834 u68 68) u108 108),Z3075,Z3075⟩⟩,⟨⟨Z886,Z4634,Z7766,Z886⟩,⟨(R Z1761 u102 102),(R (R Z5605 u32 32) u96 96),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u49 Z2548 49),Z6310,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨(R Z3229 u128 128),Z7136,(R Z3229 u128 128),(R Z3229 u128 128)⟩⟩,⟨⟨Z1038,Z5204,Z1038,Z1038⟩,⟨Z2027,(R (R Z5751 u32 32) u96 96),Z2027,Z2027⟩,⟨(R u49 Z2706 49),Z6522,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3524,Z7248,Z3524,Z3524⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3586,Z7272,(R u65 Z25 65)⟩,⟨(R u24 Z1080 24),(R Z5237 u36 36),(R u24 Z1080 24),(R u24 Z1080 24)⟩,⟨Z2083,(R Z5776 u36 36),Z2083,Z2083⟩,⟨Z2766,Z6570,Z2766,Z2766⟩⟩,⟨⟨(R u79 Z343 79),Z3793,Z7452,(R u79 Z343 79)⟩,⟨Z1297,(R (R Z5370 u32 32) u96 96),Z1297,Z1297⟩,⟨(R Z2237 u108 108),(R Z5980 u68 68),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u113 Z2956 113),(R Z6746 u68 68),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z690,(R (R (R Z4378 u32 32) u90 90) u96 96),(R Z7692 u108 108),Z690⟩,⟨Z1509,(R (R Z5522 u36 36) u90 90),Z1509,Z1509⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6206,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R (R Z3123 u108 108) u128 128),(R (R Z6869 u68 68) u108 108),(R (R Z3123 u108 108) u128 128),(R (R Z3123 u108 108) u128 128)⟩⟩,⟨⟨Z949,(R Z5109 u90 90),(R Z7824 u108 108),Z949⟩,⟨Z1845,Z5688,Z1845,Z1845⟩,⟨(R u49 Z2608 49),Z6410,(R u49 Z2608 49),(R u49 Z2608 49)⟩,⟨(R u63 Z3270 63),Z7181,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3647,Z7290,(R u70 (R u65 Z66 65) 70)⟩,⟨Z1120,(R (R Z5268 u36 36) u102 102),Z1120,Z1120⟩,⟨Z2131,(R Z5798 u102 102),Z2131,Z2131⟩,⟨(R Z2800 u102 102),(R Z6610 u108 108),(R Z2800 u102 102),(R Z2800 u102 102)⟩⟩,⟨⟨(R u65 Z450 65),Z3841,Z7588,(R u65 Z450 65)⟩,⟨Z1343,Z5406,Z1343,Z1343⟩,⟨Z2330,(R Z6018 u68 68),Z2330,Z2330⟩,⟨Z2991,(R Z6767 u68 68),Z2991,Z2991⟩⟩,⟨⟨(R u15 Z727 15),(R (R Z4530 u32 32) u96 96),Z7716,(R u15 Z727 15)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z5546 u36 36) u90 90),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2511 49),Z6244,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3175,Z7043,Z3175,Z3175⟩⟩,⟨⟨Z974,(R (R Z5145 u32 32) u96 96),Z7851,Z974⟩,⟨Z1911,(R (R (R Z5720 u32 32) u96 96) u102 102),Z1911,Z1911⟩,⟨(R Z2668 u36 36),Z6450,(R Z2668 u36 36),(R Z2668 u36 36)⟩,⟨Z3357,Z7199,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R Z139 u68 68),Z3699,Z7352,(R Z139 u68 68)⟩,⟨(R u24 Z1183 24),Z5295,(R u24 Z1183 24),(R u24 Z1183 24)⟩,⟨Z2149,(R Z5816 u102 102),Z2149,Z2149⟩,⟨(R u127 Z2850 127),Z6660,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),Z3874,Z7627,(R u79 (R u76 Z539 76) 79)⟩,⟨Z1396,(R (R Z5432 u32 32) u96 96),Z1396,Z1396⟩,⟨Z2353,Z6132,Z2353,Z2353⟩,⟨(R u63 Z3037 63),(R Z6812 u68 68),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u15 Z762 15),(R Z4566 u36 36),(R Z7749 u108 108),(R u15 Z762 15)⟩,⟨Z1729,(R Z5572 u90 90),Z1729,Z1729⟩,⟨(R u113 Z2536 113),Z6278,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3210,Z7106,Z3210,Z3210⟩⟩,⟨⟨Z1000,Z5173,Z1000,Z1000⟩,⟨(R Z1948 u6 6),(R (R Z5739 u32 32) u96 96),(R Z1948 u6 6),(R Z1948 u6 6)⟩,⟨Z2689,Z6492,Z2689,Z2689⟩,⟨Z3493,Z7236,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3738,Z7423,(R u65 Z238 65)⟩,⟨Z1273,(R (R (R Z5329 u32 32) u90 90) u96 96),Z1273,Z1273⟩,⟨Z2181,Z5864,Z2181,Z2181⟩,⟨(R (R Z2909 u88 88) u128 128),Z6692,(R (R Z2909 u88 88) u128 128),(R (R Z2909 u88 88) u128 128)⟩⟩,⟨⟨(R u15 Z621 15),(R (R Z4210 u32 32) u96 96),Z7664,(R u15 Z621 15)⟩,⟨Z1481,(R (R Z5463 u32 32) u96 96),Z1481,Z1481⟩,⟨Z2378,Z6170,Z2378,Z2378⟩,⟨Z3086,(R Z6838 u68 68),Z3086,Z3086⟩⟩,⟨⟨Z903,Z5057,Z7774,Z903⟩,⟨Z1782,(R Z5615 u36 36),Z1782,Z1782⟩,⟨(R u113 Z2568 113),Z6318,(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨(R u63 Z3247 63),Z7156,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z1048,Z5210,Z1048,Z1048⟩,⟨Z2032,(R (R Z5755 u36 36) u102 102),Z2032,Z2032⟩,⟨(R u113 Z2727 113),Z6530,(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3545,(R Z7252 u108 108),Z3545,Z3545⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38239 ok38239)
