import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H4_R1_H1_R1_H3_R1_H1_R1_H2_R1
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
private def s27946 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3539287) (lf 8560118002699601379364) (lf 57349)) (node (lf 2214797329) (lf 92369177608216) (lf 2214797329) (lf 2214797329)) (node (lf 1630405) (lf 16912449600) (lf 1630405) (lf 1630405)) (node (lf 16846250187) (lf 122607895183416) (lf 16846250187) (lf 16846250187))) (node (node (lf 92918464454791) (lf 107212048072720) (lf 882798990822244394) (lf 92918464454791)) (node (lf 7046897705) (lf 8264916049926136627228) (lf 7046897705) (lf 7046897705)) (node (lf 7583965201) (lf 1080987063388209236) (lf 7583965201) (lf 7583965201)) (node (lf 2023543) (lf 127556167467088) (lf 2023543) (lf 2023543))) (node (node (lf 79724190736521) (lf 13087752250) (lf 909834882237677636) (lf 79724190736521)) (node (lf 4362461225) (lf 119858042454056) (lf 4362461225) (lf 4362461225)) (node (lf 6510321755) (lf 891817738975625228) (lf 6510321755) (lf 6510321755)) (node (lf 114852675792886373586534460) (lf 828737102253850632) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 12416393353) (lf 8855121781696298680336) (lf 12416393353) (lf 12416393353)) (node (lf 11511308765289750265880) (lf 1080958476085788716) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 1990819) (lf 1004400584578973734) (lf 1990819) (lf 1990819)) (node (lf 3424537) (lf 76973062357004) (lf 3424537) (lf 3424537)))) (node (node (node (lf 1597587) (lf 3195235) (lf 8117477209723059650596) (lf 1597587)) (node (lf 1368227) (lf 1008889885857529880) (lf 1368227) (lf 1368227)) (node (lf 58829979607051) (lf 138554572243056) (lf 58829979607051) (lf 58829979607051)) (node (lf 16040943823) (lf 120959097602108) (lf 16040943823) (lf 16040943823))) (node (node (lf 5033271307) (lf 1116999920173121560) (lf 1044932977333436466) (lf 5033271307)) (node (lf 8560118005452542083208) (lf 123155772080156) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 1089990970752647314) (lf 860264503768612872) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 66528306077753) (lf 1098999268176199772) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 12013723795) (lf 1135014320695902262) (lf 9003056050843736145988) (lf 12013723795)) (node (lf 11216124825265393434640) (lf 8265069178910537269288) (lf 11216124825265393434640) (lf 11216124825265393434640)) (node (lf 68725718556701) (lf 860278798225293332) (lf 68725718556701) (lf 68725718556701)) (node (lf 2105567) (lf 990866690986868744) (lf 2105567) (lf 2105567))) (node (node (lf 8043618171440365453450) (lf 94567664025616) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 855786745484361882) (lf 102260219002926) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 16443547845) (lf 1044957720237375526) (lf 16443547845) (lf 16443547845)) (node (lf 3162407) (lf 7305739396888977145876) (lf 3162407) (lf 3162407)))) (node (node (node (lf 13221568645) (lf 3309941) (lf 828753596270444582) (lf 13221568645)) (node (lf 1026915284114751620) (lf 837753097870065688) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 7315480589) (lf 927843783054721082) (lf 7315480589) (lf 7315480589)) (node (lf 7852679251) (lf 1004418178778546244) (lf 7852679251) (lf 7852679251))) (node (node (lf 3020136461) (lf 927848736896958504) (lf 945857082321141816) (lf 3020136461)) (node (lf 3020251173) (lf 1134992876326518812) (lf 3020251173) (lf 3020251173)) (node (lf 12618104422856248672278) (lf 882810539452432392) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 16712114409) (lf 6051198663690790535176) (lf 16712114409) (lf 16712114409))) (node (node (lf 83572884127876) (lf 131954482479168) (lf 9003002010946742485066) (lf 83572884127876)) (node (lf 8929061901273685835922) (lf 837764092583591980) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 778319) (lf 1044940126843371540) (lf 778319) (lf 778319)) (node (lf 8658067553) (lf 747674507984289804) (lf 8658067553) (lf 8658067553))) (node (node (lf 121506572181645) (lf 131951059927056) (lf 121506572181645) (lf 121506572181645)) (node (lf 11658900736126696767532) (lf 123151745450030) (lf 11658900736126696767532) (lf 11658900736126696767532)) (node (lf 16577781959) (lf 1004423674591936554) (lf 16577781959) (lf 16577781959)) (node (lf 3522875) (lf 8560172037099036901396) (lf 3522875) (lf 3522875)))) (node (node (node (lf 13355786375) (lf 3383707) (lf 9002956955159259398182) (lf 13355786375)) (node (lf 31338833174565) (lf 8855401009271242670104) (lf 31338833174565) (lf 31338833174565)) (node (lf 61028197556295) (lf 1135026961187029056) (lf 61028197556295) (lf 61028197556295)) (node (lf 2007157) (lf 108864469827654) (lf 2007157) (lf 2007157))) (node (node (lf 5301739535) (lf 1008900885470511148) (lf 107759387836476) (lf 5301739535)) (node (lf 59927477723173) (lf 9150359772062875484200) (lf 59927477723173) (lf 59927477723173)) (node (lf 67626072694859) (lf 1099000913752653832) (lf 67626072694859) (lf 67626072694859)) (node (lf 16980598971) (lf 6272640657369000624136) (lf 16980598971) (lf 16980598971))) (node (node (lf 13745439023113) (lf 1008923977362178134) (lf 13745439023113) (lf 13745439023113)) (node (lf 9076653869361651925158) (lf 131952938975276) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 843843) (lf 891817740586237988) (lf 843843) (lf 843843)) (node (lf 3187075) (lf 909804095509331980) (lf 3187075) (lf 3187075))) (node (node (lf 1826977) (lf 1008885487811330064) (lf 1826977) (lf 1826977)) (node (lf 614467) (lf 131953610063926) (lf 614467) (lf 614467)) (node (lf 136905372803301) (lf 945860937054306354) (lf 136905372803301) (lf 136905372803301)) (node (lf 3162439) (lf 9002956945263654748180) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 1106053) (lf 3473755) (lf 90165322678308) (lf 1106053)) (node (lf 6510092321) (lf 8264898033328603856920) (lf 6510092321) (lf 6510092321)) (node (lf 15637995657) (lf 123159127523406) (lf 15637995657) (lf 15637995657)) (node (lf 7584194667) (lf 1044940129259290680) (lf 7584194667) (lf 7584194667))) (node (node (lf 84122371432581) (lf 1080953530431176720) (lf 990885382684540970) (lf 84122371432581)) (node (lf 92919941079177) (lf 837755296490569756) (lf 92919941079177) (lf 92919941079177)) (node (lf 63227757764691) (lf 9298239996915272777818) (lf 63227757764691) (lf 63227757764691)) (node (lf 16712130791) (lf 134155384815696) (lf 16712130791) (lf 16712130791))) (node (node (lf 79724123619464) (lf 14631329882) (lf 9002920942854914785348) (lf 79724123619464)) (node (lf 7583834159) (lf 138549740404776) (lf 7583834159) (lf 7583834159)) (node (lf 51133398294557) (lf 122604942393356) (lf 51133398294557) (lf 51133398294557)) (node (lf 140754468946164) (lf 74772159889416) (lf 140754468946164) (lf 140754468946164))) (node (node (lf 3959660571) (lf 9297861653864642740240) (lf 3959660571) (lf 3959660571)) (node (lf 136901614297241) (lf 9298239971626505338924) (lf 136901614297241) (lf 136901614297241)) (node (lf 7852597349) (lf 122606687060006) (lf 7852597349) (lf 7852597349)) (node (lf 3490077) (lf 6789140490831622602772) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1409359877) (lf 3178857) (lf 1044925280483409956) (lf 1409359877)) (node (lf 10773096719422698307588) (lf 10201071640) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 1053955576127045770) (lf 100061195796534) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 62129722695761) (lf 12818677820) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 9597722763) (lf 13087506460) (lf 101162318004280) (lf 9597722763)) (node (lf 32438747504683) (lf 8855256896282189807644) (lf 32438747504683) (lf 32438747504683)) (node (lf 51132995624981) (lf 860277697908342792) (lf 51132995624981) (lf 51132995624981)) (node (lf 13872496543863466164280) (lf 1099005865245966440) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 1220629) (lf 102265520816186) (lf 990900775847329862) (lf 1220629)) (node (lf 11289668611578869858322) (lf 1008898681950863400) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 139103053766813) (lf 1004403881905946644) (lf 139103053766813) (lf 139103053766813)) (node (lf 2056415) (lf 9002956938666584981512) (lf 2056415) (lf 2056415))) (node (node (lf 51129237020685) (lf 8855211853688846254096) (lf 51129237020685) (lf 51129237020685)) (node (lf 9224227823600260169882) (lf 1135009369000722478) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1892455) (lf 1099000915765919782) (lf 1892455) (lf 1892455)) (node (lf 3244331) (lf 828743702544842772) (lf 3244331) (lf 3244331)))) (node (node (node (lf 11074183301) (lf 3449251) (lf 91264834306086) (lf 11074183301)) (node (lf 88859811084653856798556166) (lf 1008889885857677336) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 7315628113) (lf 9298167921729048674362) (lf 7315628113) (lf 7315628113)) (node (lf 8255332403) (lf 1044957722250641476) (lf 8255332403) (lf 8255332403))) (node (node (lf 95118293049483) (lf 981891932425502760) (lf 1098979471933440056) (lf 95118293049483)) (node (lf 24741897609229) (lf 8855446047466539712540) (lf 24741897609229) (lf 24741897609229)) (node (lf 9076798001593970114710) (lf 909832137216704520) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 141303956185273) (lf 7231790284410349322248) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 3691192343) (lf 113262784577614) (lf 1098993765584617552) (lf 3691192343)) (node (lf 31339772698647) (lf 1008900880973807660) (lf 31339772698647) (lf 31339772698647)) (node (lf 1827023) (lf 1099000914557960212) (lf 1827023) (lf 1827023)) (node (lf 8658034753) (lf 747674511205515276) (lf 8658034753) (lf 8658034753))) (node (node (lf 990879889489084556) (lf 837748699823554576) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 532543) (lf 1080983764853276718) (lf 532543) (lf 532543)) (node (lf 1908841) (lf 1098983323848310826) (lf 1908841) (lf 1908841)) (node (lf 3375425) (lf 909808493958610964) (lf 3375425) (lf 3375425)))) (node (node (node (lf 13355901063) (lf 3506559) (lf 801734199408476202) (lf 13355901063)) (node (lf 2751782921) (lf 9150593950447406153752) (lf 2751782921) (lf 2751782921)) (node (lf 999912930287337614) (lf 1117024657037197376) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 13724936103172250681444) (lf 122609103142986) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 5301985295) (lf 102265520603182) (lf 990902974870536252) (lf 5301985295)) (node (lf 95119165653132) (lf 837761893560336424) (lf 95119165653132) (lf 95119165653132)) (node (lf 104576584825608357357895706) (lf 1004392886252634124) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 16846250171) (lf 7453232278088559411208) (lf 16846250171) (lf 16846250171))) (node (node (lf 31337759285257) (lf 1080983770423492698) (lf 31337759285257) (lf 31337759285257)) (node (lf 1515577) (lf 9150404810258172526636) (lf 1515577) (lf 1515577)) (node (lf 1925349) (lf 105014366961700) (lf 1925349) (lf 1925349)) (node (lf 3293443) (lf 76973062193164) (lf 3293443) (lf 3293443))) (node (node (lf 1826971) (lf 8855446040869469945872) (lf 1826971) (lf 1826971)) (node (lf 1663171) (lf 12482936890) (lf 1663171) (lf 1663171)) (node (lf 15638241449) (lf 1044940128856637490) (lf 15638241449) (lf 15638241449)) (node (lf 3375437) (lf 9003056024455457079316) (lf 3375437) (lf 3375437))))) (node (node (node (node (lf 1597573) (lf 3375457) (lf 882795692287361060) (lf 1597573)) (node (lf 10805780625) (lf 774702701878804504) (lf 10805780625) (lf 10805780625)) (node (lf 127556637982856) (lf 16912449620) (lf 127556637982856) (lf 127556637982856)) (node (lf 110016824881924623630630956) (lf 1099000916973879352) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 11342520453) (lf 13087473688) (lf 1098971775352274986) (lf 11342520453)) (node (lf 128104447402121) (lf 1080949679992455196) (lf 128104447402121) (lf 128104447402121)) (node (lf 102158438020455122562727954) (lf 122604673818632) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16577781975) (lf 115461539594322) (lf 16577781975) (lf 16577781975))) (node (node (lf 1204243) (lf 107214598045750) (lf 1098986069003206724) (lf 1204243)) (node (lf 7583670313) (lf 9297996775047603634216) (lf 7583670313) (lf 7583670313)) (node (lf 6510321749) (lf 1044940126306500620) (lf 6510321749) (lf 6510321749)) (node (lf 140754468896988) (lf 882780299124572168) (lf 140754468896988) (lf 140754468896988))) (node (node (lf 10537361547) (lf 6715371526736136437776) (lf 10537361547) (lf 10537361547)) (node (lf 136351858475160) (lf 688174) (lf 136351858475160) (lf 136351858475160)) (node (lf 7315693637) (lf 1004411579695415334) (lf 7315693637) (lf 7315693637)) (node (lf 3490079) (lf 7231871355800711905300) (lf 3490079) (lf 3490079)))) (node (node (node (lf 2483134469) (lf 3178861) (lf 990882085223497764) (lf 2483134469)) (node (lf 10773348923200854310916) (lf 131951596797976) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 6241787979) (lf 1135007169977516086) (lf 6241787979) (lf 6241787979)) (node (lf 111225898279995991999184976) (lf 134155384815676) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 11476787339) (lf 927848736091652124) (lf 8117450199120411656248) (lf 11476787339)) (node (lf 129205167038635) (lf 927827290380304412) (lf 129205167038635) (lf 129205167038635)) (node (lf 64327672045637) (lf 860280996443275272) (lf 64327672045637) (lf 64327672045637)) (node (lf 16712130805) (lf 5460866824533992112136) (lf 16712130805) (lf 16712130805))) (node (node (lf 83418980732527781374738436) (lf 1008908582051905594) (lf 945866977925791818) (lf 83418980732527781374738436)) (node (lf 102816619585683) (lf 9298140890235679752232) (lf 102816619585683) (lf 102816619585683)) (node (lf 1135030266232520860) (lf 891817739512496148) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 2023615) (lf 6051198665889813790732) (lf 2023615) (lf 2023615))) (node (node (lf 85837127663780156267462668) (lf 79169132544016) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 33539064438813) (lf 123151745286190) (lf 33539064438813) (lf 33539064438813)) (node (lf 7047274535) (lf 122606955495466) (lf 7047274535) (lf 7047274535)) (node (lf 3227955) (lf 81369229656084) (lf 3227955) (lf 3227955)))) (node (node (node (lf 1006706695) (lf 3219847) (lf 7748515307749944885286) (lf 1006706695)) (node (lf 127004935774343) (lf 7896134288639582126104) (lf 127004935774343) (lf 127004935774343)) (node (lf 6241689613) (lf 1117005965339246656) (lf 6241689613) (lf 6241689613)) (node (lf 16443662547) (lf 1099000917779185732) (lf 16443662547) (lf 16443662547))) (node (node (lf 95118293049477) (lf 94568939110444) (lf 990893080339775544) (lf 95118293049477)) (node (lf 59926403964941) (lf 774711497971826728) (lf 59926403964941) (lf 59926403964941)) (node (lf 1761433) (lf 945860934235734024) (lf 1761433) (lf 1761433)) (node (lf 2056315) (lf 9002677715489687502856) (lf 2056315) (lf 2056315))) (node (node (lf 10268893319) (lf 1080977173353726030) (lf 1099005860212703312) (lf 10268893319)) (node (lf 93696104730989123407757334) (lf 100067101294636) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 12987084341976450695200) (lf 860285396368900132) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 17249050873) (lf 765688907835981836) (lf 17249050873) (lf 17249050873))) (node (node (lf 270359) (lf 1116971880478670864) (lf 270359) (lf 270359)) (node (lf 1564855) (lf 1135030259721961518) (lf 1564855) (lf 1564855)) (node (lf 13282160193960349040680) (lf 882810542271004722) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3522881) (lf 9002920916466635718676) (lf 3522881) (lf 3522881)))) (node (node (node (lf 22541666230281) (lf 774708755769425936) (lf 828755795293700138) (lf 22541666230281)) (node (lf 57727112241161) (lf 6862945485923151052828) (lf 57727112241161) (lf 57727112241161)) (node (lf 6510223439) (lf 1008919572671791182) (lf 6510223439) (lf 6510223439)) (node (lf 139104933028083) (lf 1044957722653294666) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 13892706443) (lf 113262784528430) (lf 134148203872316) (lf 13892706443)) (node (lf 3154468903) (lf 1008898681950552104) (lf 3154468903) (lf 3154468903)) (node (lf 138003542139035) (lf 1004396184787566604) (lf 138003542139035) (lf 138003542139035)) (node (lf 68727732084797) (lf 8560036922513145774088) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 10268893333) (lf 1135030264486920288) (lf 10268893333) (lf 10268893333)) (node (lf 31339772715033) (lf 927836086473326636) (lf 31339772715033) (lf 31339772715033)) (node (lf 1925351) (lf 990896932388569124) (lf 1925351) (lf 1925351)) (node (lf 3260681) (lf 882782500026875916) (lf 3260681) (lf 3260681))) (node (node (lf 1564815) (lf 85772107743256) (lf 1564815) (lf 1564815)) (node (lf 125357547602052) (lf 138550948364346) (lf 125357547602052) (lf 125357547602052)) (node (lf 16712016041) (lf 1099000916571226162) (lf 16712016041) (lf 16712016041)) (node (lf 3408207) (lf 8560036937906308562980) (lf 3408207) (lf 3408207))))) (node (node (node (node (lf 1597575) (lf 3490145) (lf 9002893903664964468772) (lf 1597575)) (node (lf 319523) (lf 8855211858086892765208) (lf 319523) (lf 319523)) (node (lf 5302214667) (lf 131956025983066) (lf 5302214667) (lf 5302214667)) (node (lf 7449731119) (lf 122608834625596) (lf 7449731119) (lf 7449731119))) (node (node (lf 11342651529) (lf 927848735823216664) (lf 891810588123512882) (lf 11342651529)) (node (lf 128105521160329) (lf 102265050841116) (lf 128105521160329) (lf 128105521160329)) (node (lf 133605361344659) (lf 105014367084580) (lf 133605361344659) (lf 133605361344659)) (node (lf 2039929) (lf 1044956072647655516) (lf 2039929) (lf 2039929))) (node (node (lf 10134659219) (lf 981891933365026870) (lf 8560280149878373056580) (lf 10134659219)) (node (lf 4362412049) (lf 1080956277062369320) (lf 4362412049) (lf 4362412049)) (node (lf 6510321693) (lf 1098983321835044876) (lf 6510321693) (lf 6510321693)) (node (lf 115457138689183988937637950) (lf 9002893888271801679880) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 14698111123) (lf 8855193839290336739344) (lf 14698111123) (lf 14698111123)) (node (lf 33539064487979) (lf 16912449582) (lf 33539064487979) (lf 33539064487979)) (node (lf 6778560549) (lf 945860936248999974) (lf 6778560549) (lf 6778560549)) (node (lf 3227941) (lf 765693304540315668) (lf 3227941) (lf 3227941)))) (node (node (node (lf 4630814725) (lf 3457393) (lf 765703200144965670) (lf 4630814725)) (node (lf 774711505958748292) (lf 819738700702728216) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 7315480645) (lf 8855446061760190873654) (lf 7315480645) (lf 7315480645)) (node (lf 17181843694) (lf 1004413780731969604) (lf 17181843694) (lf 17181843694))) (node (node (lf 7453250302387237781643) (lf 1135014318951071772) (lf 891813886658396216) (lf 7453250302387237781643)) (node (lf 1053936882281627786) (lf 8265069172313467502620) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 12544308438262509764628) (lf 860288693024784392) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 16712130745) (lf 630578718649188360) (lf 16712130745) (lf 16712130745))) (node (node (lf 86321931657349) (lf 113260637044800) (lf 1098989367538090058) (lf 86321931657349)) (node (lf 837769598262853778) (lf 9150666016837537234984) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 1826911) (lf 105013293219860) (lf 1826911) (lf 1826911)) (node (lf 9445859000902036996286) (lf 738667308729532428) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 121506572230797) (lf 1134986279256440848) (lf 121506572230797) (lf 121506572230797)) (node (lf 68723839311917) (lf 113255335444526) (lf 68723839311917) (lf 68723839311917)) (node (lf 15638257863) (lf 1004411579963850794) (lf 15638257863) (lf 15638257863)) (node (lf 3506487) (lf 7453367392674450538516) (lf 3506487) (lf 3506487)))) (node (node (node (lf 4765048839) (lf 3441021) (lf 891803991053746214) (lf 4765048839)) (node (lf 8486322021408760414342) (lf 9150512885654113337368) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 12249124504285399777292) (lf 138546787287104) (lf 12249124504285399777292) (lf 12249124504285399777292)) (node (lf 16846315731) (lf 122608834707526) (lf 16846315731) (lf 16846315731))) (node (node (lf 774704907278172292) (lf 878304193461829676) (lf 107757508788284) (lf 774704907278172292)) (node (lf 4094009357) (lf 7600833269868454576168) (lf 4094009357) (lf 4094009357)) (node (lf 2039961) (lf 1044940126038065160) (lf 2039961) (lf 2039961)) (node (lf 8255135803) (lf 738665111048454152) (lf 8255135803) (lf 8255135803))) (node (node (lf 12282159239) (lf 123158389325908) (lf 1044956067077619804) (lf 12282159239)) (node (lf 135802102669479) (lf 11543412780) (lf 135802102669479) (lf 135802102669479)) (node (lf 15101304993) (lf 105014366797860) (lf 15101304993) (lf 15101304993)) (node (lf 17249018081) (lf 828739302619283468) (lf 17249018081) (lf 17249018081))) (node (node (lf 1319067) (lf 8043708236831480463376) (lf 1319067) (lf 1319067)) (node (lf 4362543137) (lf 12214337590) (lf 4362543137) (lf 4362543137)) (node (lf 16175145191) (lf 909832140035276850) (lf 16175145191) (lf 16175145191)) (node (lf 3227973) (lf 81371108868116) (lf 3227973) (lf 3227973)))) (node (node (node (lf 9740061028098481635332) (lf 837759150552727568) (lf 93463857561642) (lf 9740061028098481635332)) (node (lf 31338833158153) (lf 8264898035527627112476) (lf 31338833158153) (lf 31338833158153)) (node (lf 53331750412305) (lf 9150593980134220103758) (lf 53331750412305) (lf 53331750412305)) (node (lf 138555110105330) (lf 1099000918181838922) (lf 138555110105330) (lf 138555110105330))) (node (node (lf 1140957193) (lf 123158389325870) (lf 127550597431356) (lf 1140957193)) (node (lf 3154485289) (lf 100066832859176) (lf 3154485289) (lf 3154485289)) (node (lf 9224371956933029609626) (lf 105012756185100) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 68726792364093) (lf 765686708812726280) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 10805780629) (lf 83572547584016) (lf 10805780629) (lf 10805780629)) (node (lf 66524816023593) (lf 1116987273641459756) (lf 66524816023593) (lf 66524816023593)) (node (lf 1990891) (lf 122606553235492) (lf 1990891) (lf 1990891)) (node (lf 3277077) (lf 909804097791148044) (lf 3277077) (lf 3277077))) (node (node (lf 2214830105) (lf 9150287705672744402968) (lf 2214830105) (lf 2214830105)) (node (lf 15503843527) (lf 14630469696) (lf 15503843527) (lf 15503843527)) (node (lf 7315742763) (lf 891817741928415288) (lf 7315742763) (lf 7315742763)) (node (lf 3359063) (lf 765702103854563364) (lf 3359063) (lf 3359063)))))) (node (node (node (node (node (lf 286727) (lf 3359067) (lf 828752498637864996) (lf 286727)) (node (lf 4362346521) (lf 6715371531134182948888) (lf 4362346521) (lf 4362346521)) (node (lf 15637995717) (lf 13825114190) (lf 15637995717) (lf 15637995717)) (node (lf 16846250155) (lf 945860937456959544) (lf 16846250155) (lf 16846250155))) (node (node (lf 9731907719) (lf 963877532305375248) (lf 8117450191423830261802) (lf 9731907719)) (node (lf 7046766601) (lf 8855211860285916020764) (lf 7046766601) (lf 7046766601)) (node (lf 62128917192721) (lf 1135030259721961556) (lf 62128917192721) (lf 62128917192721)) (node (lf 8121147479) (lf 12818677840) (lf 8121147479) (lf 8121147479))) (node (node (lf 88520417976457) (lf 1597504) (lf 7748542345840383574084) (lf 88520417976457)) (node (lf 3154452497) (lf 123156577386536) (lf 3154452497) (lf 3154452497)) (node (lf 68725987057755) (lf 1004411577950584844) (lf 68725987057755) (lf 68725987057755)) (node (lf 139105067245789) (lf 828737103596027912) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 6789122479188201341064) (lf 85771570872336) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 11511308769138242289688) (lf 1135001672419541036) (lf 11511308769138242289688) (lf 11511308769138242289688)) (node (lf 8929278100447367282850) (lf 860288695038050342) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3490073) (lf 1098955282677628940) (lf 3490073) (lf 3490073)))) (node (node (node (lf 7158066364012550996100) (lf 3260771) (lf 909817291930681380) (lf 7158066364012550996100)) (node (lf 1400995) (lf 1080947480969199640) (lf 1400995) (lf 1400995)) (node (lf 129207314800843) (lf 837769590544482358) (lf 129207314800843) (lf 129207314800843)) (node (lf 16040911055) (lf 122610311200828) (lf 16040911055) (lf 16040911055))) (node (node (lf 5033287691) (lf 1135014318682636312) (lf 882806686598266936) (lf 5033287691)) (node (lf 1044936279962468488) (lf 131951865233436) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 8929206034056095482002) (lf 1004379691844468744) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 70926621024313) (lf 1099000919389798492) (lf 70926621024313) (lf 70926621024313))) (node (node (lf 12013756563) (lf 102265520652346) (lf 1098986069003436100) (lf 12013756563)) (node (lf 11216124835160998084624) (lf 8855364989270316662824) (lf 11216124835160998084624) (lf 11216124835160998084624)) (node (lf 8389369885) (lf 1004393986301149204) (lf 8389369885) (lf 8389369885)) (node (lf 2105535) (lf 1044909887320621064) (lf 2105535) (lf 2105535))) (node (node (lf 1286173) (lf 774698305040252944) (lf 1286173) (lf 1286173)) (node (lf 1126004372998078634) (lf 981886979388424238) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 16443547813) (lf 105014501408806) (lf 16443547813) (lf 16443547813)) (node (lf 3211559) (lf 7453313349478921994260) (lf 3211559) (lf 3211559)))) (node (node (node (lf 10000375941) (lf 3252619) (lf 8560118003799113007142) (lf 10000375941)) (node (lf 1368103) (lf 9150422813661565763608) (lf 1368103) (lf 1368103)) (node (lf 6241787973) (lf 1008908577555349562) (lf 6241787973) (lf 6241787973)) (node (lf 7852679219) (lf 990899682979577924) (lf 7852679219) (lf 7852679219))) (node (node (lf 80999653353768227677749252) (lf 92364614205475) (lf 990893079265935416) (lf 80999653353768227677749252)) (node (lf 4094009387) (lf 8265123215508996046876) (lf 4094009387) (lf 4094009387)) (node (lf 12618104422856248573974) (lf 1004410478170505224) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 136905641238713) (lf 6124985639985762959368) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 85771907383428) (lf 136352529055808) (lf 990907372917112912) (lf 85771907383428)) (node (lf 1499191) (lf 94562295332908) (lf 1499191) (lf 1499191)) (node (lf 1843423) (lf 105013293449236) (lf 1843423) (lf 1843423)) (node (lf 8658067521) (lf 7231871351402665394188) (lf 8658067521) (lf 8658067521))) (node (node (lf 720662262378037388) (lf 138548129792016) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 11658900734477227884572) (lf 131948912214062) (lf 11658900734477227884572) (lf 11658900734477227884572)) (node (lf 16577781927) (lf 1044940128319766570) (lf 16577781927) (lf 16577781927)) (node (lf 3277117) (lf 882786898073387028) (lf 3277117) (lf 3277117)))) (node (node (node (lf 11208351879) (lf 3408255) (lf 8560280133385698639910) (lf 11208351879)) (node (lf 22542605918217) (lf 8265123213309972791320) (lf 22542605918217) (lf 22542605918217)) (node (lf 43435743043599) (lf 1080987063388209216) (lf 43435743043599) (lf 43435743043599)) (node (lf 66528306159701) (lf 122608834936902) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 3154239499) (lf 1080958479508570156) (lf 1098986069003108412) (lf 3154239499)) (node (lf 59927477723149) (lf 9297933724652820332584) (lf 59927477723149) (lf 59927477723149)) (node (lf 50033349713947) (lf 860268902083624972) (lf 50033349713947) (lf 50033349713947)) (node (lf 16846315739) (lf 6789149491433807593480) (lf 16846315739) (lf 16846315739))) (node (node (lf 31337759301653) (lf 1080981571400237142) (lf 31337759301653) (lf 31337759301653)) (node (lf 9076653869361651925142) (lf 138550008840236) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 843811) (lf 1004411579561197604) (lf 843811) (lf 843811)) (node (lf 3195139) (lf 76971183144972) (lf 3195139) (lf 3195139))) (node (node (lf 1269911) (lf 1080943082922999824) (lf 1269911) (lf 1269911)) (node (lf 680003) (lf 136351656640566) (lf 680003) (lf 680003)) (node (lf 16175145189) (lf 1004418177570586674) (lf 16175145189) (lf 16175145189)) (node (lf 3211591) (lf 990873289130475540) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 1138821) (lf 3490139) (lf 1044925280483246116) (lf 1138821)) (node (lf 10805813401) (lf 8855193843688383250456) (lf 10805813401) (lf 10805813401)) (node (lf 1908933) (lf 131955220676686) (lf 1908933) (lf 1908933)) (node (lf 8389501035) (lf 105015709368376) (lf 8389501035) (lf 8389501035))) (node (node (lf 92918464454789) (lf 1080971122617221136) (lf 93465736773674) (lf 92918464454789)) (node (lf 128104447402149) (lf 85766202310684) (lf 128104447402149) (lf 128104447402149)) (node (lf 63228026200147) (lf 9150666047623862812768) (lf 63228026200147) (lf 63228026200147)) (node (lf 16712130743) (lf 1004423677276291154) (lf 16712130743) (lf 16712130743))) (node (node (lf 87970662170764) (lf 15033983072) (lf 990899676335702084) (lf 87970662170764)) (node (lf 7583686673) (lf 819747495453573160) (lf 7583686673) (lf 7583686673)) (node (lf 8389369947) (lf 945860934504169484) (lf 8389369947) (lf 8389369947)) (node (lf 1153060609606975708) (lf 1044909887320457224) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 6107144219) (lf 6346436645261274316816) (lf 6107144219) (lf 6107144219)) (node (lf 136901614182553) (lf 12214255662) (lf 136901614182553) (lf 136901614182553)) (node (lf 7047258181) (lf 882810541465698342) (lf 7047258181) (lf 7047258181)) (node (lf 3522845) (lf 738671708118220820) (lf 3522845) (lf 3522845)))) (node (node (node (lf 2483101701) (lf 3211625) (lf 90167201890340) (lf 2483101701)) (node (lf 10773348923201055662114) (lf 113259898847256) (lf 10773348923201055662114) (lf 10773348923201055662114)) (node (lf 1053962173196812426) (lf 1008906378532094006) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 7584194665) (lf 7248535612) (lf 7584194665) (lf 7584194665))) (node (node (lf 10403029131) (lf 878301993364799516) (lf 7453367412465659838520) (lf 10403029131)) (node (lf 90068884532267570048622626) (lf 9150404801462079504412) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 64327135158341) (lf 1004392885984198664) (lf 64327135158341) (lf 64327135158341)) (node (lf 13872528070710259417144) (lf 1099005867393450088) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 46730922074131) (lf 963877535123947578) (lf 1044943972181082182) (lf 46730922074131)) (node (lf 11289920815357227327522) (lf 1080956277062533160) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 139103322218653) (lf 105013293056020) (lf 139103322218653) (lf 139103322218653)) (node (lf 2056383) (lf 8560280116893024223240) (lf 2056383) (lf 2056383))) (node (node (lf 85837127537679366701088780) (lf 9150359758868735950864) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 35738222026797) (lf 113254932676654) (lf 35738222026797) (lf 35738222026797)) (node (lf 7449944167) (lf 860285396771553322) (lf 7449944167) (lf 7449944167)) (node (lf 3244337) (lf 9002839851673342902292) (lf 3244337) (lf 3244337)))) (node (node (node (lf 13221666949) (lf 3506553) (lf 1044926379994873894) (lf 13221666949)) (node (lf 88859811120682653817520134) (lf 1080947480969347096) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 6241787917) (lf 113255335444544) (lf 6241787917) (lf 6241787917)) (node (lf 7718199347) (lf 107764958199876) (lf 7718199347) (lf 7718199347))) (node (node (lf 86321394720901) (lf 1008913530189774888) (lf 8560235107285029503032) (lf 86321394720901)) (node (lf 59926403964965) (lf 9298167905236374257692) (lf 59926403964965) (lf 59926403964965)) (node (lf 1843415) (lf 1004413776705437704) (lf 1843415) (lf 1843415)) (node (lf 17249018041) (lf 666607517010395144) (lf 17249018041) (lf 17249018041))) (node (node (lf 5838675991) (lf 963883583041880142) (lf 1044956066809086032) (lf 5838675991)) (node (lf 30239992635415) (lf 1080958476085477420) (lf 30239992635415) (lf 30239992635415)) (node (lf 1843297) (lf 860278799299035172) (lf 1843297) (lf 1843297)) (node (lf 8657969249) (lf 9002758782482003574796) (lf 8657969249) (lf 8657969249))) (node (node (lf 990878240020267148) (lf 79170474868752) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 516155) (lf 1135026961187029038) (lf 516155) (lf 516155)) (node (lf 66528037642343) (lf 1099000916034355242) (lf 66528037642343) (lf 66528037642343)) (node (lf 3408193) (lf 7748542319452104507412) (lf 3408193) (lf 3408193)))) (node (node (node (lf 13356032135) (lf 3539327) (lf 828755793951522858) (lf 13356032135)) (node (lf 7046766631) (lf 9150666008041444212760) (lf 7046766631) (lf 7046766631)) (node (lf 1071978770998050958) (lf 1135039055815114816) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 13724918087124272316500) (lf 1004418179181199434) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 9731956875) (lf 107214866432046) (lf 111057922768956) (lf 9731956875)) (node (lf 11611226252) (lf 92363272077352) (lf 11611226252) (lf 11611226252)) (node (lf 121510733439179) (lf 860278797688422412) (lf 121510733439179) (lf 121510733439179)) (node (lf 16846119099) (lf 747672310303211528) (lf 16846119099) (lf 16846119099))) (node (node (lf 10330428900450345598996) (lf 1135026965952036954) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 35737953558569) (lf 837764092986343468) (lf 35737953558569) (lf 35737953558569)) (node (lf 1990885) (lf 122606553006116) (lf 1990885) (lf 1990885)) (node (lf 3326211) (lf 7453367388276404027404) (lf 3326211) (lf 3326211))) (node (node (lf 1237135) (lf 9150593946049359642640) (lf 1237135) (lf 1237135)) (node (lf 1728707) (lf 117660227125306) (lf 1728707) (lf 1728707)) (node (lf 16712081641) (lf 105015306715186) (lf 16712081641) (lf 16712081641)) (node (lf 3391821) (lf 6789149506826970382372) (lf 3391821) (lf 3391821))))) (node (node (node (node (lf 1138823) (lf 3408225) (lf 8117450188125295378468) (lf 1138823)) (node (lf 15100813465) (lf 94568200896536) (lf 15100813465) (lf 15100813465)) (node (lf 1663051) (lf 119861129461846) (lf 1663051) (lf 1663051)) (node (lf 1957999) (lf 107764957872188) (lf 1957999) (lf 1957999))) (node (node (lf 92919001391241) (lf 878301993096364056) (lf 97863783120946) (lf 92919001391241)) (node (lf 101716168319113) (lf 1116978477548290076) (lf 101716168319113) (lf 101716168319113)) (node (lf 133605361377491) (lf 122604942254092) (lf 133605361377491) (lf 133605361377491)) (node (lf 16577781943) (lf 122609640243282) (lf 16577781943) (lf 16577781943))) (node (node (lf 3422724115) (lf 927848737836482614) (lf 8117513256112264724548) (lf 3422724115)) (node (lf 4362444817) (lf 927833887450071080) (lf 4362444817) (lf 4362444817)) (node (lf 68725987057749) (lf 1044957718492545036) (lf 68725987057749) (lf 68725987057749)) (node (lf 1056887) (lf 7748515291257270468616) (lf 1056887) (lf 1056887))) (node (node (lf 12550643867) (lf 756683906530738192) (lf 12550643867) (lf 12550643867)) (node (lf 1116994424628641944) (lf 15033172014) (lf 1116994424628641944) (lf 1116994424628641944)) (node (lf 7315693605) (lf 1004413778718703654) (lf 7315693605) (lf 7315693605)) (node (lf 3522847) (lf 7748380189865518874644) (lf 3522847) (lf 3522847)))) (node (node (node (lf 4630618117) (lf 3244397) (lf 1044925280752042020) (lf 4630618117)) (node (lf 95119098552453) (lf 136349643374616) (lf 95119098552453) (lf 95119098552453)) (node (lf 7315529803) (lf 927841584434233398) (lf 7315529803) (lf 7315529803)) (node (lf 140753663541480) (lf 891820491177246788) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 11476885643) (lf 107212853379100) (lf 8560172056890246201400) (lf 11476885643)) (node (lf 129205167022219) (lf 1008892084880932892) (lf 129205167022219) (lf 129205167022219)) (node (lf 51132995510293) (lf 1004396184519131144) (lf 51132995510293) (lf 51132995510293)) (node (lf 136905775554745) (lf 6051162634893771505672) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 10182981044251920580612) (lf 1008913531397734458) (lf 990902974870585418) (lf 10182981044251920580612)) (node (lf 133603213631667) (lf 8855446054063609479208) (lf 133603213631667) (lf 133603213631667)) (node (lf 1135030266232520860) (lf 1004411578487455764) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 1958111) (lf 666609714691473420) (lf 1958111) (lf 1958111))) (node (node (lf 85837127663781805736230924) (lf 1008885487811018768) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 68723570860077) (lf 131948912050222) (lf 68723570860077) (lf 68723570860077)) (node (lf 6912794663) (lf 882810541734133802) (lf 6912794663) (lf 6912794663)) (node (lf 3277107) (lf 1044916484390223892) (lf 3277107) (lf 3277107)))) (node (node (node (lf 1543577607) (lf 3375485) (lf 8560172046994641551398) (lf 1543577607)) (node (lf 819747502366670982) (lf 8043708241229526974488) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 7315431437) (lf 1135020364117164096) (lf 7315431437) (lf 7315431437)) (node (lf 16443662515) (lf 909835989198389318) (lf 16443662515) (lf 16443662515))) (node (node (lf 702640716170477700) (lf 11544059948) (lf 1044936275868319800) (lf 702640716170477700)) (node (lf 4094009381) (lf 94569274638376) (lf 4094009381) (lf 4094009381)) (node (lf 16711868569) (lf 1004418174752014344) (lf 16711868569) (lf 16711868569)) (node (lf 8389615707) (lf 6125057697579801018376) (lf 8389615707) (lf 8389615707))) (node (node (lf 12282175639) (lf 1135020368882270286) (lf 134148204101712) (lf 12282175639)) (node (lf 101717107957927) (lf 102266124582956) (lf 101717107957927) (lf 101717107957927)) (node (lf 106390194929471084095471648) (lf 1004400584444756004) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 17249050865) (lf 765688909715030028) (lf 17249050865) (lf 17249050865))) (node (node (lf 270351) (lf 1134986279256588304) (lf 270351) (lf 270351)) (node (lf 4362575929) (lf 1117024657037197358) (lf 4362575929) (lf 4362575929)) (node (lf 13282196222757368004648) (lf 1004410480989077554) (lf 13282196222757368004648) (lf 13282196222757368004648)) (node (lf 3547567) (lf 945837291111841812) (lf 3547567) (lf 3547567)))) (node (node (node (lf 79790579942186610048679940) (lf 107212047761424) (lf 828755797172748330) (lf 79790579942186610048679940)) (node (lf 3825541157) (lf 756690503600504860) (lf 3825541157) (lf 3825541157)) (node (lf 7583965263) (lf 1080977167783460942) (lf 7583965263) (lf 7583965263)) (node (lf 139104933028069) (lf 111063493083210) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 13892706439) (lf 13086916654) (lf 115455969345596) (lf 13892706439)) (node (lf 7449468971) (lf 1080956277062221864) (lf 7449468971) (lf 7449468971)) (node (lf 9224371956933029675210) (lf 860285394758287372) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 68727329366109) (lf 747672312182259720) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 10268893321) (lf 1117024662070427760) (lf 10268893321) (lf 10268893321)) (node (lf 66524279136297) (lf 94563637657644) (lf 66524279136297) (lf 66524279136297)) (node (lf 1990887) (lf 1004423674189283364) (lf 1990887) (lf 1990887)) (node (lf 3293449) (lf 909804095912099852) (lf 3293449) (lf 3293449))) (node (node (lf 1826959) (lf 6715317487938654404632) (lf 1826959) (lf 1826959)) (node (lf 12027736546106338197510) (lf 13825065024) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 9150666052579048063144) (lf 105015708975160) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3457359) (lf 747687705345048612) (lf 3457359) (lf 3457359))))) (node (node (node (node (lf 1204363) (lf 3514795) (lf 891802891542118436) (lf 1204363)) (node (lf 352291) (lf 9150359763266782461976) (lf 352291) (lf 352291)) (node (lf 7181393995) (lf 131956428636256) (lf 7181393995) (lf 7181393995)) (node (lf 16175194347) (lf 122609103093820) (lf 16175194347) (lf 16175194347))) (node (node (lf 6198790635083801870468) (lf 963859940656201752) (lf 990889780731052082) (lf 6198790635083801870468)) (node (lf 828755251310133384) (lf 10469507100) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 1089990970954113218) (lf 122606687084582) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 66528440393833) (lf 1044957723861254236) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 10403094675) (lf 1008913531129298998) (lf 990899677409542212) (lf 10403094675)) (node (lf 7583834153) (lf 1116985074618204200) (lf 7583834153) (lf 7583834153)) (node (lf 68725987057693) (lf 1099000914021089292) (lf 68725987057693) (lf 68725987057693)) (node (lf 2105595) (lf 909801896888844296) (lf 2105595) (lf 2105595))) (node (node (lf 12550627467) (lf 9150341744470226436112) (lf 12550627467) (lf 12550627467)) (node (lf 67624059232307) (lf 837769590141796398) (lf 67624059232307) (lf 67624059232307)) (node (lf 16443580645) (lf 1004418176765280294) (lf 16443580645) (lf 16443580645)) (node (lf 3260709) (lf 765693307761541140) (lf 3260709) (lf 3260709)))) (node (node (node (lf 9463472261) (lf 3482023) (lf 765703203366191142) (lf 9463472261)) (node (lf 1026915284316102818) (lf 8264961083723387158552) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 5033730061) (lf 9150593966940080570422) (lf 5033730061) (lf 5033730061)) (node (lf 140753663541480) (lf 107764957970500) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 1155085) (lf 107213658374184) (lf 909828285167910968) (lf 1155085)) (node (lf 8633913990596238000266) (lf 8855364982673246896156) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 1761367) (lf 1004403881100640264) (lf 1761367) (lf 1761367)) (node (lf 141303956283625) (lf 630578719991365640) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 702645114753925252) (lf 119857706909760) (lf 8117513259410799607882) (lf 702645114753925252)) (node (lf 1089973376620322978) (lf 9298239969427482083368) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 794719) (lf 122605479264276) (lf 794719) (lf 794719)) (node (lf 2105473) (lf 7231862344203410636812) (lf 2105473) (lf 2105473))) (node (node (lf 88521223348365) (lf 9664200720) (lf 88521223348365) (lf 88521223348365)) (node (lf 68723839311901) (lf 1080977167783411758) (lf 68723839311901) (lf 68723839311901)) (node (lf 15638257831) (lf 909832139498405930) (lf 15638257831) (lf 15638257831)) (node (lf 3522871) (lf 882786896194338836) (lf 3522871) (lf 3522871)))) (node (node (node (lf 9597689991) (lf 3506557) (lf 909818391442309158) (lf 9597689991)) (node (lf 1035927981061849222) (lf 1080947480969510936) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 12249124504285802430476) (lf 1080981565829988416) (lf 12249124504285802430476) (lf 12249124504285802430476)) (node (lf 16846315699) (lf 945864786217418822) (lf 16846315699) (lf 16846315699))) (node (node (lf 774704907479523460) (lf 94568939257900) (lf 945863679390810172) (lf 774704907479523460)) (node (lf 7315365933) (lf 774711500521963560) (lf 7315365933) (lf 7315365933)) (node (lf 136354475983000) (lf 105012488142856) (lf 136354475983000) (lf 136354475983000)) (node (lf 16980599027) (lf 8117306057544056471560) (lf 16980599027) (lf 16980599027))) (node (node (lf 14429642887) (lf 131954482479188) (lf 1098999263142969436) (lf 14429642887)) (node (lf 100617327796375) (lf 117659287601196) (lf 100617327796375) (lf 100617327796375)) (node (lf 1153045214564941984) (lf 122606552842276) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 17248952545) (lf 828739304498331660) (lf 17248952545) (lf 17248952545))) (node (node (lf 1319063) (lf 8265069165716397735952) (lf 1319063) (lf 1319063)) (node (lf 96718788228421268288241696) (lf 113261912113206) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 132506789404841) (lf 1004413779524010034) (lf 132506789404841) (lf 132506789404841)) (node (lf 3260741) (lf 1098959680724140052) (lf 3260741) (lf 3260741)))) (node (node (node (lf 9740061028098951421958) (lf 89619861864464) (lf 1044928579018129450) (lf 9740061028098951421958)) (node (lf 57728185999397) (lf 8855193845887406506012) (lf 57728185999397) (lf 57728185999397)) (node (lf 62127843434513) (lf 9150666037728258162766) (lf 62127843434513) (lf 62127843434513)) (node (lf 136355885498596) (lf 122609640030288) (lf 136355885498596) (lf 136355885498596))) (node (node (lf 44531361882121) (lf 131954482479150) (lf 134148204101692) (lf 44531361882121)) (node (lf 4362461229) (lf 11274813480) (lf 4362461229) (lf 4362461229)) (node (lf 9224371956382669815962) (lf 122604942229516) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 114852675792889672658419804) (lf 8560054936911655288840) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 10268876937) (lf 684626312492679184) (lf 10268876937) (lf 10268876937)) (node (lf 66524816023577) (lf 1135001672419377196) (lf 66524816023577) (lf 66524816023577)) (node (lf 1925315) (lf 1098983323445657636) (lf 1925315) (lf 1925315)) (node (lf 3293461) (lf 9002920912068589207564) (lf 3293461) (lf 3293461))) (node (node (lf 2214830097) (lf 9297861658262689251352) (lf 2214830097) (lf 2214830097)) (node (lf 13893165191) (lf 15033172032) (lf 13893165191) (lf 13893165191)) (node (lf 7181262891) (lf 1004411580903374904) (lf 7181262891) (lf 7181262891)) (node (lf 3408215) (lf 801730898994544676) (lf 3408215) (lf 3408215)))))) (node (node (node (node (node (lf 155659) (lf 3391835) (lf 882795691481989156) (lf 155659)) (node (lf 6509830169) (lf 756688304577249304) (lf 6509830169) (lf 6509830169)) (node (lf 1908935) (lf 117661569302606) (lf 1908935) (lf 1908935)) (node (lf 15772246187) (lf 1004418177973239864) (lf 15772246187) (lf 15772246187))) (node (node (lf 92919001325703) (lf 981891930814890000) (lf 882798992701292586) (lf 92919001325703)) (node (lf 57728185999369) (lf 9297933718055750565916) (lf 57728185999369) (lf 57728185999369)) (node (lf 1728595) (lf 1135039055815114836) (lf 1728595) (lf 1728595)) (node (lf 8121147447) (lf 14966161488) (lf 8121147447) (lf 8121147447))) (node (node (lf 720655664502898824) (lf 1597524) (lf 8117477227315245695044) (lf 720655664502898824)) (node (lf 7583686697) (lf 131952670539816) (lf 7583686697) (lf 7583686697)) (node (lf 6241869909) (lf 909832137485139980) (lf 6241869909) (lf 6241869909)) (node (lf 141304224719069) (lf 8560117987306438590472) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 1269787) (lf 702640711002193936) (lf 1269787) (lf 1269787)) (node (lf 101717107875993) (lf 8855446056262632734764) (lf 101717107875993) (lf 101717107875993)) (node (lf 1876069) (lf 1004403883113906214) (lf 1876069) (lf 1876069)) (node (lf 3375389) (lf 990868891083964428) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1089541) (lf 3309923) (lf 945846087204864036) (lf 1089541)) (node (lf 1466531) (lf 1116976278525034520) (lf 1466531) (lf 1466531)) (node (lf 1053962173398212802) (lf 9150422830154240180278) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 1080995317913796814) (lf 127556167467068) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 2885902347) (lf 89620667023388) (lf 909828284765143096) (lf 2885902347)) (node (lf 1044936279962452104) (lf 138548935098396) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 51132995625029) (lf 860268901815189512) (lf 51132995625029) (lf 51132995625029)) (node (lf 13872528070710259515496) (lf 127556167499880) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 14161436819) (lf 927843788759089210) (lf 909835981749305414) (lf 14161436819)) (node (lf 1466419) (lf 963862685006069800) (lf 1466419) (lf 1466419)) (node (lf 139103322218715) (lf 860280997248581652) (lf 139103322218715) (lf 139103322218715)) (node (lf 2056439) (lf 74774039101448) (lf 2056439) (lf 2056439))) (node (node (lf 33537319477269) (lf 774698306382430224) (lf 33537319477269) (lf 33537319477269)) (node (lf 1126004372998078618) (lf 1008908577555300398) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 15369543845) (lf 122606687453222) (lf 15369543845) (lf 15369543845)) (node (lf 3227943) (lf 828743700665794580) (lf 3227943) (lf 3227943)))) (node (node (node (lf 11074117765) (lf 3375481) (lf 828753598149492774) (lf 11074117765)) (node (lf 30239724216359) (lf 927825091357048856) (lf 30239724216359) (lf 30239724216359)) (node (lf 7315529797) (lf 1080966172667019322) (lf 7315529797) (lf 7315529797)) (node (lf 7986896947) (lf 1004423676336767044) (lf 7986896947) (lf 7986896947))) (node (node (lf 86321394720907) (lf 107213658685480) (lf 1044936275599687736) (lf 86321394720907)) (node (lf 3020251149) (lf 8855419025868775440412) (lf 3020251149) (lf 3020251149)) (node (lf 14430134471) (lf 891817738707189768) (lf 14430134471) (lf 14430134471)) (node (lf 16712114361) (lf 6789068426640514777096) (lf 16712114361) (lf 16712114361))) (node (node (lf 85772108734596) (lf 138549404860480) (lf 1044950569250865232) (lf 85772108734596)) (node (lf 31339772796967) (lf 927836086473179180) (lf 31339772796967) (lf 31339772796967)) (node (lf 1827035) (lf 122605479493652) (lf 1827035) (lf 1827035)) (node (lf 8658034801) (lf 747674509326467084) (lf 8658034801) (lf 8658034801))) (node (node (lf 8117288054694580748428) (lf 819734301314039824) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 11658900736126696652828) (lf 138546787287086) (lf 11658900736126696652828) (lf 11658900736126696652828)) (node (lf 15503777959) (lf 105014769844266) (lf 15503777959) (lf 15503777959)) (node (lf 3326269) (lf 9002893894868871446548) (lf 3326269) (lf 3326269)))) (node (node (node (lf 13355835527) (lf 3441023) (lf 1044926380263669798) (lf 13355835527)) (node (lf 57727112241189) (lf 8855419023669752184856) (lf 57727112241189) (lf 57727112241189)) (node (lf 100949364644900102929465358) (lf 1117015860944044096) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 68727597867093) (lf 1098987173548294214) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 5301723147) (lf 1597486) (lf 108858899480636) (lf 5301723147)) (node (lf 95119232770189) (lf 11274666024) (lf 95119232770189) (lf 95119232770189)) (node (lf 67626072694811) (lf 1004384090159480844) (lf 67626072694811) (lf 67626072694811)) (node (lf 16846315707) (lf 747672308961034248) (lf 16846315707) (lf 16846315707))) (node (node (lf 18143619751945) (lf 1135024766928781398) (lf 18143619751945) (lf 18143619751945)) (node (lf 9076653869361651826838) (lf 819749694476828716) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 106994141370981130044981282) (lf 909832139095752740) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3219847) (lf 945832893065166860) (lf 3219847) (lf 3219847))) (node (node (lf 1269903) (lf 8855401004873196158992) (lf 1269903) (lf 1269903)) (node (lf 1614019) (lf 138550679928886) (lf 1614019) (lf 1614019)) (node (lf 132506789388457) (lf 990896933328093234) (lf 132506789388457) (lf 132506789388457)) (node (lf 3293511) (lf 9003001981259928535060) (lf 3293511) (lf 3293511))))) (node (node (node (node (lf 1204357) (lf 3539291) (lf 90167201726500) (lf 1204357)) (node (lf 10805813393) (lf 9150341748868272947224) (lf 10805813393) (lf 10805813393)) (node (lf 1613961) (lf 14630469716) (lf 1613961) (lf 1613961)) (node (lf 8389533805) (lf 122607895412792) (lf 8389533805) (lf 8389533805))) (node (node (lf 9731907717) (lf 878294296514854936) (lf 9002956957358282653738) (lf 9731907717)) (node (lf 101716168335497) (lf 85767544487964) (lf 101716168335497) (lf 101716168335497)) (node (lf 63228026216531) (lf 9298240000213807661152) (lf 63228026216531) (lf 63228026216531)) (node (lf 16577880279) (lf 1044950575089516626) (lf 16577880279) (lf 16577880279))) (node (node (lf 87970662170760) (lf 16107724912) (lf 1044942872669454404) (lf 87970662170760)) (node (lf 4362444841) (lf 9150404808059149271080) (lf 4362444841) (lf 4362444841)) (node (lf 6241869853) (lf 1004418175020449804) (lf 6241869853) (lf 6241869853)) (node (lf 140754468946140) (lf 74774038937608) (lf 140754468946140) (lf 140754468946140))) (node (node (lf 6107389979) (lf 756683905322778640) (lf 6107389979) (lf 6107389979)) (node (lf 101717040758936) (lf 12482723886) (lf 101717040758936) (lf 101717040758936)) (node (lf 7047258149) (lf 1004410480183771174) (lf 7047258149) (lf 7047258149)) (node (lf 3359007) (lf 738671709997269012) (lf 3359007) (lf 3359007)))) (node (node (node (lf 4630585349) (lf 3309929) (lf 1098968476817162276) (lf 4630585349)) (node (lf 88255274378863047984037892) (lf 10201235480) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 8634058124478159274122) (lf 1080963973643763766) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 7584194641) (lf 14966161468) (lf 7584194641) (lf 7584194641))) (node (node (lf 11476770955) (lf 878304192388087836) (lf 882806687403638840) (lf 11476770955)) (node (lf 90068884532266470469812234) (lf 8264979100320919928860) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 46734814781461) (lf 860278797419986952) (lf 46734814781461) (lf 46734814781461)) (node (lf 13872528070710125199416) (lf 134153237332076) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 46731190542357) (lf 981886984287633466) (lf 108858899562566) (lf 46731190542357)) (node (lf 11289920813158002606098) (lf 1134999473396285480) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 138553499295962) (lf 882810540257738772) (lf 138553499295962) (lf 138553499295962)) (node (lf 2023663) (lf 1044909887589253128) (lf 2023663) (lf 2023663))) (node (node (lf 85837127663781805736280084) (lf 9664053264) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 35738222026781) (lf 5637668910) (lf 35738222026781) (lf 35738222026781)) (node (lf 7986815079) (lf 860288695306485802) (lf 7986815079) (lf 7986815079)) (node (lf 3162419) (lf 882786895388966932) (lf 3162419) (lf 3162419)))) (node (node (node (lf 13221798021) (lf 3539321) (lf 91266713354278) (lf 13221798021)) (node (lf 100616656707719) (lf 1116976278525181976) (lf 100616656707719) (lf 100616656707719)) (node (lf 7315529741) (lf 1008919572671742016) (lf 7315529741) (lf 7315529741)) (node (lf 16577896691) (lf 122608700719172) (lf 16577896691) (lf 16577896691))) (node (node (lf 95117487743109) (lf 1080971124227833896) (lf 945857084065988664) (lf 95117487743109)) (node (lf 33538124898317) (lf 9150666010240467468316) (lf 33538124898317) (lf 33538124898317)) (node (lf 15101255833) (lf 105012487913480) (lf 15101255833) (lf 15101255833)) (node (lf 16712016057) (lf 7748299118475156291592) (lf 16712016057) (lf 16712016057))) (node (node (lf 5838921751) (lf 981897981551394894) (lf 120953527566416) (lf 5838921751)) (node (lf 93696104730989123407855654) (lf 1116987273641312300) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 12987084341976450695248) (lf 1004393987374891044) (lf 12987084341976450695248) (lf 12987084341976450695248)) (node (lf 8657969217) (lf 765688906493804556) (lf 8657969217) (lf 8657969217))) (node (node (lf 990879889489035404) (lf 1008885487811166224) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 516151) (lf 1080987063388209198) (lf 516151) (lf 516151)) (node (lf 66527500754985) (lf 860288695843356722) (lf 66527500754985) (lf 66527500754985)) (node (lf 3440961) (lf 8117477200926966628372) (lf 3440961) (lf 3440961)))) (node (node (node (lf 7305658333200028598407) (lf 878285499884830736) (lf 7231952432688632627242) (lf 7305658333200028598407)) (node (lf 31338833174537) (lf 756690502392545308) (lf 31338833174537) (lf 31338833174537)) (node (lf 1071978770998018190) (lf 963883575726997582) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 13724936101522781798484) (lf 1004423676739420234) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 9731956871) (lf 10939269166) (lf 127550328799292) (lf 9731956871)) (node (lf 95119165653132) (lf 927833887449923624) (lf 95119165653132) (lf 95119165653132)) (node (lf 138003542139083) (lf 1004393985764278284) (lf 138003542139083) (lf 138003542139083)) (node (lf 9298289549712696230074) (lf 7748380183268449107976) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 10330428900450345598984) (lf 1080987068958376032) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 35737953558553) (lf 8264979109117012951084) (lf 35737953558553) (lf 35737953558553)) (node (lf 1876163) (lf 945860936114782244) (lf 1876163) (lf 1876163)) (node (lf 3178761) (lf 882782498147827724) (lf 3178761) (lf 3178761))) (node (node (lf 1564823) (lf 9150666003643397701648) (lf 1564823) (lf 1564823)) (node (lf 1613893) (lf 123157785346106) (lf 1613893) (lf 1613893)) (node (lf 136905372803241) (lf 122607492759602) (lf 136905372803241) (lf 136905372803241)) (node (lf 3457357) (lf 747687702123823140) (lf 3457357) (lf 3457357))))) (node (node (node (node (lf 1204359) (lf 3440993) (lf 8560172045895129923620) (lf 1204359)) (node (lf 15100813457) (lf 6715389545532692463640) (lf 15100813457) (lf 15100813457)) (node (lf 6107553867) (lf 123159664394326) (lf 6107553867) (lf 6107553867)) (node (lf 7584211023) (lf 122608700391484) (lf 7584211023) (lf 7584211023))) (node (node (lf 10268844169) (lf 878304192119652376) (lf 882803388868755506) (lf 10268844169)) (node (lf 128105521160357) (lf 1134992876326207516) (lf 128105521160357) (lf 128105521160357)) (node (lf 120410953375891) (lf 105012756471820) (lf 120410953375891) (lf 120410953375891)) (node (lf 16577650871) (lf 1098993770618060882) (lf 16577650871) (lf 16577650871))) (node (node (lf 5570207763) (lf 107214598209590) (lf 8560235113882099269700) (lf 5570207763)) (node (lf 7583834157) (lf 92364614402088) (lf 7583834157) (lf 7583834157)) (node (lf 53332555767837) (lf 105012756578316) (lf 53332555767837) (lf 53332555767837)) (node (lf 1056879) (lf 8560172030501967134728) (lf 1056879) (lf 1056879))) (node (node (lf 14698127515) (lf 7600815242275805528080) (lf 14698127515) (lf 14698127515)) (node (lf 136351858360472) (lf 16107044910) (lf 136351858360472) (lf 136351858360472)) (node (lf 7852564549) (lf 105014501179430) (lf 7852564549) (lf 7852564549)) (node (lf 3178789) (lf 8560036929110215540756) (lf 3178789) (lf 3178789)))) (node (node (node (lf 2483200005) (lf 3260781) (lf 9003056033251550101540) (lf 2483200005)) (node (lf 125905692598437) (lf 6863008534118911098904) (lf 125905692598437) (lf 125905692598437)) (node (lf 5436432397) (lf 1116992771199762486) (lf 5436432397) (lf 5436432397)) (node (lf 140753663541480) (lf 1004411581708681284) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 13624369291) (lf 963877533110681628) (lf 882806689282687032) (lf 13624369291)) (node (lf 837764100167843978) (lf 1080949679992602652) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 64327672045589) (lf 860285394489851912) (lf 64327672045589) (lf 64327672045589)) (node (lf 16712130793) (lf 6124949611188743929864) (lf 16712130793) (lf 16712130793))) (node (node (lf 10182981046450943836164) (lf 1080966176089964602) (lf 1044946171204337738) (lf 10182981046450943836164)) (node (lf 133602945163411) (lf 9150593959243499175976) (lf 133602945163411) (lf 133602945163411)) (node (lf 138553297944732) (lf 909832138022010900) (lf 138553297944732) (lf 138553297944732)) (node (lf 1958079) (lf 666609717912698892) (lf 1958079) (lf 1958079))) (node (node (lf 86322065875085) (lf 1080943082922688528) (lf 86322065875085) (lf 86322065875085)) (node (lf 68723570860061) (lf 136347495432238) (lf 68723570860061) (lf 68723570860061)) (node (lf 16040927463) (lf 1004410480452206634) (lf 16040927463) (lf 16040927463)) (node (lf 3359031) (lf 81371108704276) (lf 3359031) (lf 3359031)))) (node (node (node (lf 2617319431) (lf 3391869) (lf 882796793678037030) (lf 2617319431)) (node (lf 1035927981128999074) (lf 8265069170114444247064) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 7315628045) (lf 131948912214080) (lf 7315628045) (lf 7315628045)) (node (lf 16577880275) (lf 1004413780866187334) (lf 16577880275) (lf 16577880275))) (node (node (lf 774698310208405636) (lf 13087637548) (lf 1098979471933669432) (lf 774698310208405636)) (node (lf 3020201997) (lf 6862963506918730334248) (lf 3020201997) (lf 3020201997)) (node (lf 2040033) (lf 990896930509520904) (lf 2040033) (lf 2040033)) (node (lf 8389615675) (lf 6789140484234552836104) (lf 8389615675) (lf 8389615675))) (node (node (lf 12282159251) (lf 117660831105108) (lf 9003002015344788996178) (lf 12282159251)) (node (lf 135802102669491) (lf 11543248940) (lf 135802102669491) (lf 135802102669491)) (node (lf 12987084341976450596896) (lf 860288694903832612) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 17249050849) (lf 828739301277106188) (lf 17249050849) (lf 17249050849))) (node (node (lf 221207) (lf 927820693713305616) (lf 221207) (lf 221207)) (node (lf 4362575905) (lf 1135039055815114798) (lf 4362575905) (lf 4362575905)) (node (lf 13282196226605860028456) (lf 891817741525762098) (lf 13282196226605860028456) (lf 13282196226605860028456)) (node (lf 3178821) (lf 990873288056635412) (lf 3178821) (lf 3178821)))) (node (node (node (lf 9739988966106397196292) (lf 13087408144) (lf 882798990016872490) (lf 9739988966106397196292)) (node (lf 2751766537) (lf 756690504942682140) (lf 2751766537) (lf 2751766537)) (node (lf 5436465169) (lf 8855401038958056620110) (lf 5436465169) (lf 5436465169)) (node (lf 1135043461982863588) (lf 122609103372362) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 927820697673220230) (lf 117660831105070) (lf 1098993765584617532) (lf 927820697673220230)) (node (lf 25841409253391) (lf 1116985074618056744) (lf 25841409253391) (lf 25841409253391)) (node (lf 8191345281055680184474) (lf 860288693293219852) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 68727329366077) (lf 9002758780282980319240) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 12416393367) (lf 1135039060579942512) (lf 12416393367) (lf 12416393367)) (node (lf 66524279136281) (lf 1008900880973955116) (lf 66524279136281) (lf 66524279136281)) (node (lf 1892547) (lf 1044940127917113380) (lf 1892547) (lf 1892547)) (node (lf 3326217) (lf 7748542315054057996300) (lf 3326217) (lf 3326217))) (node (node (lf 8191210140627507527822) (lf 702645109048705048) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 12027736550504384708614) (lf 688192) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 1925227) (lf 882810542673657912) (lf 1925227) (lf 1925227)) (node (lf 3162451) (lf 765702100633337892) (lf 3162451) (lf 3162451))))) (node (node (node (node (lf 1335435) (lf 3539297) (lf 891802893421166628) (lf 1335435)) (node (lf 417827) (lf 10200924184) (lf 417827) (lf 417827)) (node (lf 58829979639883) (lf 138553498501216) (lf 58829979639883) (lf 58829979639883)) (node (lf 16175194343) (lf 12818448444) (lf 16175194343) (lf 16175194343))) (node (node (lf 1138699) (lf 963877532842246168) (lf 1044932977064804402) (lf 1138699)) (node (lf 1044936279962468516) (lf 10469670940) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 981902380672499858) (lf 107764958093380) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 70926621122665) (lf 120959097733212) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 12013707411) (lf 1080971125167358006) (lf 9003002007648207601732) (lf 12013707411)) (node (lf 7583637521) (lf 1134999473396121640) (lf 7583637521) (lf 7583637521)) (node (lf 8389369941) (lf 860277698713649172) (lf 8389369941) (lf 8389369941)) (node (lf 2105591) (lf 909801898767892488) (lf 2105591) (lf 2105591))) (node (node (lf 14698111115) (lf 9297915697060171284496) (lf 14698111115) (lf 14698111115)) (node (lf 94905178124558541550600218) (lf 100059853537326) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 15638241477) (lf 1004423674323501094) (lf 15638241477) (lf 15638241477)) (node (lf 3309861) (lf 828743699323617300) (lf 3309861) (lf 3309861)))) (node (node (node (lf 10000343173) (lf 3178869) (lf 828753594928267302) (lf 10000343173)) (node (lf 8412490009117514285188) (lf 8855256894083166552088) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 7315628107) (lf 9150666024534118629430) (lf 7315628107) (lf 7315628107)) (node (lf 17181843688) (lf 122608700489796) (lf 17181843688) (lf 17181843688))) (node (node (lf 1946296333) (lf 13087604776) (lf 909828287046959160) (lf 1946296333)) (node (lf 1053944578863022218) (lf 981870486714220572) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 65426781003847) (lf 105012487749640) (lf 65426781003847) (lf 65426781003847)) (node (lf 17249018101) (lf 8559919828922833928200) (lf 17249018101) (lf 17249018101))) (node (node (lf 702645114753925252) (lf 123156241842240) (lf 9002956974950468698186) (lf 702645114753925252)) (node (lf 1089971177395601554) (lf 11543101484) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 778331) (lf 945860935041040404) (lf 778331) (lf 778331)) (node (lf 8658067577) (lf 738667310071709708) (lf 8658067577) (lf 8658067577))) (node (node (lf 121506840682645) (lf 9664364560) (lf 121506840682645) (lf 121506840682645)) (node (lf 68723570745373) (lf 1117005965339246638) (lf 68723570745373) (lf 68723570745373)) (node (lf 16040911047) (lf 945860936517435434) (lf 16040911047) (lf 16040911047)) (node (lf 3277113) (lf 7748515297854340235284) (lf 3277113) (lf 3277113)))) (node (node (node (lf 10134560903) (lf 3539325) (lf 1044926379995037734) (lf 10134560903)) (node (lf 1384489) (lf 1116976278525345816) (lf 1384489) (lf 1384489)) (node (lf 1695823) (lf 1117010363385823296) (lf 1695823) (lf 1695823)) (node (lf 16309182643) (lf 1004418178912763974) (lf 16309182643) (lf 16309182643))) (node (node (lf 1171471) (lf 927836092177694764) (lf 990899676335603772) (lf 1171471)) (node (lf 7315234829) (lf 8264916056523206393896) (lf 7315234829) (lf 7315234829)) (node (lf 1794139) (lf 122604674187272) (lf 1794139) (lf 1794139)) (node (lf 16980599019) (lf 8560027915313891016712) (lf 16980599019) (lf 16980599019))) (node (node (lf 14429905047) (lf 138551552344148) (lf 1099005860212736104) (lf 14429905047)) (node (lf 135801968418983) (lf 119858310889516) (lf 135801968418983) (lf 135801968418983)) (node (lf 843877) (lf 882810541331480612) (lf 843877) (lf 843877)) (node (lf 1157563659344281824) (lf 9002839847275296391180) (lf 1157563659344281824) (lf 1157563659344281824))) (node (node (lf 1319055) (lf 8855364976076177129488) (lf 1319055) (lf 1319055)) (node (lf 565315) (lf 12214501430) (lf 565315) (lf 565315)) (node (lf 16712016103) (lf 105015306485810) (lf 16712016103) (lf 16712016103)) (node (lf 3293509) (lf 8117513229723985657876) (lf 3293509) (lf 3293509)))) (node (node (node (lf 9740061028098951421956) (lf 107212047908880) (lf 93465736609834) (lf 9740061028098951421956)) (node (lf 57727112224777) (lf 9297915703657241051164) (lf 57727112224777) (lf 57727112224777)) (node (lf 7584096337) (lf 1008926169741606996) (lf 7584096337) (lf 7584096337)) (node (lf 138554908754148) (lf 120959097602128) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 5435957261) (lf 138549404860462) (lf 891820483728162884) (lf 5435957261)) (node (lf 3154485265) (lf 113260972589096) (lf 3154485265) (lf 3154485265)) (node (lf 1810525) (lf 882810539720867852) (lf 1810525) (lf 1810525)) (node (lf 114852675792889672658288700) (lf 765686710691774472) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 12416393365) (lf 7600743184681767469072) (lf 12416393365) (lf 12416393365)) (node (lf 66524279021593) (lf 8265069181109560524844) (lf 66524279021593) (lf 66524279021593)) (node (lf 1925283) (lf 1099000915631702052) (lf 1925283) (lf 1925283)) (node (lf 3326229) (lf 945832893065330700) (lf 3326229) (lf 3326229))) (node (node (lf 4362346525) (lf 6346436649659320827928) (lf 4362346525) (lf 4362346525)) (node (lf 14430036103) (lf 16107044928) (lf 14430036103) (lf 14430036103)) (node (lf 16040943819) (lf 909832140437930040) (lf 16040943819) (lf 16040943819)) (node (lf 3424599) (lf 828752495416639524) (lf 3424599) (lf 3424599)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3440987) (lf 909817289648865316) (lf 77978150488493595035746308)) (node (lf 6509830161) (lf 7600815246673852039192) (lf 6509830161) (lf 6509830161)) (node (lf 1630345) (lf 119860592590926) (lf 1630345) (lf 1630345)) (node (lf 1126030764498567338) (lf 1004423675531460664) (lf 1126030764498567338) (lf 1126030764498567338))) (node (node (lf 11342520455) (lf 1008913528579162128) (lf 909820590465564714) (lf 11342520455)) (node (lf 101716168335525) (lf 10469359644) (lf 101716168335525) (lf 101716168335525)) (node (lf 50033618231379) (lf 9298167939321234718810) (lf 50033618231379) (lf 50033618231379)) (node (lf 7986667575) (lf 134153237332048) (lf 7986667575) (lf 7986667575))) (node (node (lf 720655664502898824) (lf 14630469667) (lf 909834884116725828) (lf 720655664502898824)) (node (lf 4362461201) (lf 136350717116456) (lf 4362461201) (lf 4362461201)) (node (lf 68725718605909) (lf 1004413776973873164) (lf 68725718605909) (lf 68725718605909)) (node (lf 1153060609606975708) (lf 882780298319200264) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 1946378251) (lf 702640712344371216) (lf 1946378251) (lf 1946378251)) (node (lf 136901614297257) (lf 9150666019036560490540) (lf 136901614297257) (lf 136901614297257)) (node (lf 7315726437) (lf 105014501015590) (lf 7315726437) (lf 7315726437)) (node (lf 3391773) (lf 1044912086612508684) (lf 3391773) (lf 3391773)))) (node (node (node (lf 872488965) (lf 3342691) (lf 990882084149657636) (lf 872488965)) (node (lf 1351717) (lf 100065759117336) (lf 1351717) (lf 1351717)) (node (lf 981897982089117834) (lf 927841584031465526) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 1974385) (lf 7248273468) (lf 1974385) (lf 1974385))) (node (node (lf 5033517067) (lf 107212853067804) (lf 101160438956088) (lf 5033517067)) (node (lf 1400875) (lf 819740898383806492) (lf 1400875) (lf 1400875)) (node (lf 64327672045651) (lf 1004384089891045384) (lf 64327672045651) (lf 64327672045651)) (node (lf 13872528070710259515448) (lf 127558314983528) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 7748434236364146507923) (lf 927848738104918074) (lf 945864778902536262) (lf 7748434236364146507923)) (node (lf 63225878437907) (lf 981877083783987240) (lf 63225878437907) (lf 63225878437907)) (node (lf 123709890977949) (lf 860288693830090772) (lf 123709890977949) (lf 123709890977949)) (node (lf 2056431) (lf 1098953083654373384) (lf 2056431) (lf 2056431))) (node (node (lf 33537050976269) (lf 8264916043329066860560) (lf 33537050976269) (lf 33537050976269)) (node (lf 1126004372998013082) (lf 1080966172666970158) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 1099005867796758692) (lf 1098983323579875366) (lf 1099005867796758692) (lf 1099005867796758692)) (node (lf 3162411) (lf 8560117993903508357140) (lf 3162411) (lf 3162411)))) (node (node (node (lf 13221601413) (lf 3424633) (lf 882796790993616934) (lf 13221601413)) (node (lf 56628540203047) (lf 83568521379864) (lf 56628540203047) (lf 56628540203047)) (node (lf 5436383245) (lf 1116994970222854202) (lf 5436383245) (lf 5436383245)) (node (lf 8255332435) (lf 1044942878508122180) (lf 8255332435) (lf 8255332435))) (node (node (lf 95117487743115) (lf 963877533915988008) (lf 101162318168120) (lf 95117487743115)) (node (lf 7315234859) (lf 9298140883638609985564) (lf 7315234859) (lf 7315234859)) (node (lf 14430134423) (lf 1004411577682149384) (lf 14430134423) (lf 14430134423)) (node (lf 17249018089) (lf 666607515668217864) (lf 17249018089) (lf 17249018089))) (node (node (lf 1237015) (lf 113255335444515) (lf 115455969345616) (lf 1237015)) (node (lf 65424767508531) (lf 94563637510188) (lf 65424767508531) (lf 65424767508531)) (node (lf 1827031) (lf 1098983322371915796) (lf 1827031) (lf 1827031)) (node (lf 8658034785) (lf 8560036924712169029644) (lf 8658034785) (lf 8658034785))) (node (node (lf 990879889489084564) (lf 8855256889685120040976) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 1564735) (lf 1080981565829988398) (lf 1564735) (lf 1564735)) (node (lf 9076870068535266164902) (lf 122606955888682) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3350935) (lf 891794095449096212) (lf 3350935) (lf 3350935)))) (node (node (node (lf 11208417415) (lf 3473791) (lf 9003056034351061729318) (lf 11208417415)) (node (lf 3825541159) (lf 8855446045267516456984) (lf 3825541159) (lf 3825541159)) (node (lf 1071978770998051014) (lf 1135030259721961536) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 112434676557187077582389332) (lf 1099000917913403462) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 5301723143) (lf 107214597963822) (lf 111056043720764) (lf 5301723143)) (node (lf 11611226276) (lf 819747494782418984) (lf 11611226276) (lf 11611226276)) (node (lf 104576584825608357357961242) (lf 860277698176778252) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 16846250203) (lf 7231871349203642138632) (lf 16846250203) (lf 16846250203))) (node (node (lf 31338296188949) (lf 1008926176385433690) (lf 31338296188949) (lf 31338296188949)) (node (lf 9076653868811560468630) (lf 8855256905078282829868) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1892581) (lf 1004413778584485924) (lf 1892581) (lf 1892581)) (node (lf 3285391) (lf 1044912086343712780) (lf 3285391) (lf 3285391))) (node (node (lf 1564827) (lf 8855419019271705673744) (lf 1564827) (lf 1564827)) (node (lf 1630403) (lf 12482773050) (lf 1630403) (lf 1630403)) (node (lf 16712016101) (lf 1004423675128807474) (lf 16712016101) (lf 16712016101)) (node (lf 3342663) (lf 1044916484659019796) (lf 3342663) (lf 3342663))))) (node (node (node (node (lf 1335429) (lf 3318163) (lf 7453367401470543560740) (lf 1335429)) (node (lf 15100813469) (lf 9297915701458217795608) (lf 15100813469) (lf 15100813469)) (node (lf 1908873) (lf 16107044948) (lf 1908873) (lf 1908873)) (node (lf 8389500973) (lf 1098983324787834936) (lf 8389500973) (lf 8389500973))) (node (node (lf 92919001325701) (lf 107212584632344) (lf 1044928579286925354) (lf 92919001325701)) (node (lf 128105521160359) (lf 1008892084880785436) (lf 128105521160359) (lf 128105521160359)) (node (lf 102158438002440724053245970) (lf 9298276037806919712880) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16577880247) (lf 1044957723190165586) (lf 16577880247) (lf 16577880247))) (node (node (lf 87970662154376) (lf 16912449603) (lf 107759387934788) (lf 87970662154376)) (node (lf 3020234769) (lf 837761893963087912) (lf 3020234769) (lf 3020234769)) (node (lf 68725718605853) (lf 1004423672578670604) (lf 68725718605853) (lf 68725718605853)) (node (lf 139105000128732) (lf 7453367386077380771848) (lf 139105000128732) (lf 139105000128732))) (node (node (lf 10537361555) (lf 92368640737296) (lf 10537361555) (lf 10537361555)) (node (lf 136351858475176) (lf 524334) (lf 136351858475176) (lf 136351858475176)) (node (lf 7852630117) (lf 891817740720455718) (lf 7852630117) (lf 7852630117)) (node (lf 3440927) (lf 747678906030800916) (lf 3440927) (lf 3440927)))) (node (node (node (lf 1409392645) (lf 3342697) (lf 8560280132286187012132) (lf 1409392645)) (node (lf 10773348921001831055364) (lf 123155503644696) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 5436432453) (lf 1116992771199598646) (lf 5436432453) (lf 5436432453)) (node (lf 7584161873) (lf 134153237332028) (lf 7584161873) (lf 7584161873))) (node (node (lf 13624254603) (lf 89620667170844) (lf 7748515317645549535288) (lf 13624254603)) (node (lf 102815948431499) (lf 8855274910680699322396) (lf 102815948431499) (lf 102815948431499)) (node (lf 64327135158293) (lf 1004393985495842824) (lf 64327135158293) (lf 64327135158293)) (node (lf 136905775554793) (lf 134155384815724) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 10182728842672787832836) (lf 981891933633462330) (lf 1098987168514834502) (lf 10182728842672787832836)) (node (lf 11289920815357025861650) (lf 8265123222106065813544) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 123160135155868) (lf 1004410478975811604) (lf 123160135155868) (lf 123160135155868)) (node (lf 2023647) (lf 9003056017858387312648) (lf 2023647) (lf 2023647))) (node (node (lf 85837127663781805736280076) (lf 819734300642885648) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 68723839311931) (lf 119852807749678) (lf 68723839311931) (lf 68723839311931)) (node (lf 7047274567) (lf 105014769451050) (lf 7047274567) (lf 7047274567)) (node (lf 3195187) (lf 909808493555843092) (lf 3195187) (lf 3195187)))) (node (node (node (lf 1105927) (lf 3187075) (lf 882796791798988838) (lf 1105927)) (node (lf 127005875314855) (lf 927825091759816728) (lf 127005875314855) (lf 127005875314855)) (node (lf 7315628101) (lf 1080977167783411776) (lf 7315628101) (lf 7315628101)) (node (lf 16846332147) (lf 1098986074036666436) (lf 16846332147) (lf 16846332147))) (node (node (lf 95118293082253) (lf 1135014319756378152) (lf 9002956965054864048184) (lf 95118293082253)) (node (lf 59927477723179) (lf 9298239962830412316700) (lf 59927477723179) (lf 59927477723179)) (node (lf 2040023) (lf 122604673957896) (lf 2040023) (lf 2040023)) (node (lf 9445854497302812360888) (lf 8559955857719852957704) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 10268893331) (lf 1008919579315667022) (lf 1098999263142838352) (lf 10268893331)) (node (lf 93696104730989123407855638) (lf 1135001672419229740) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 12986944728738600452128) (lf 860280998322323492) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 8657838145) (lf 7231889365801174908940) (lf 8657838145) (lf 8657838145))) (node (node (lf 270363) (lf 1080943082922835984) (lf 270363) (lf 270363)) (node (lf 1564859) (lf 1117015860944044078) (lf 1564859) (lf 1564859)) (node (lf 108807751488355205487820840) (lf 105015306321970) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3506497) (lf 909808495837659156) (lf 3506497) (lf 3506497)))) (node (node (node (lf 1122313) (lf 878287698908119056) (lf 7453313361573549899818) (lf 1122313)) (node (lf 57728185999399) (lf 92369446043676) (lf 57728185999399) (lf 57728185999399)) (node (lf 8781650092016033906830) (lf 981897974504915022) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 13724936103172250566740) (lf 1044946177043005514) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 13892722831) (lf 13086752814) (lf 7248412732) (lf 13892722831)) (node (lf 11611177100) (lf 92364614254632) (lf 11611177100) (lf 11611177100)) (node (lf 121510733373595) (lf 860280996711710732) (lf 121510733373595) (lf 121510733373595)) (node (lf 2072701) (lf 8117315064743311228936) (lf 2072701) (lf 2072701))) (node (node (lf 84122774184073) (lf 1117015865977405536) (lf 84122774184073) (lf 84122774184073)) (node (lf 66524816023607) (lf 8855274919476792344620) (lf 66524816023607) (lf 66524816023607)) (node (lf 1876131) (lf 1004418176631062564) (lf 1876131) (lf 1876131)) (node (lf 3211529) (lf 8117450174931155845132) (lf 3211529) (lf 3211529))) (node (node (lf 1826967) (lf 9298239956233342550032) (lf 1826967) (lf 1826967)) (node (lf 11953940565910645915652) (lf 131953878499386) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 16175145129) (lf 1098983324385181746) (lf 16175145129) (lf 16175145129)) (node (lf 3359055) (lf 747687703466000420) (lf 3359055) (lf 3359055))))) (node (node (node (node (lf 1335431) (lf 3473761) (lf 882795694166409252) (lf 1335431)) (node (lf 303139) (lf 774702703086764056) (lf 303139) (lf 303139)) (node (lf 7181295691) (lf 131955757547606) (lf 7181295691) (lf 7181295691)) (node (lf 7584210991) (lf 108864469516348) (lf 7584210991) (lf 7584210991))) (node (node (lf 11342585993) (lf 107212584779800) (lf 8117450195821876772914) (lf 11342585993)) (node (lf 128104447385737) (lf 100066027552796) (lf 128104447385737) (lf 128104447385737)) (node (lf 133605092909203) (lf 122606552866852) (lf 133605092909203) (lf 133605092909203)) (node (lf 9150697582724241866934) (lf 1099000918718709842) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 5570453523) (lf 963877534855512118) (lf 9002956971651933814852) (lf 5570453523)) (node (lf 7583670289) (lf 1008898681950699560) (lf 7583670289) (lf 7583670289)) (node (lf 8389402717) (lf 122604942622732) (lf 8389402717) (lf 8389402717)) (node (lf 1007735) (lf 882780301003620360) (lf 1007735) (lf 1007735))) (node (node (lf 12550627475) (lf 8264898028930557345808) (lf 12550627475) (lf 12550627475)) (node (lf 1531963) (lf 16643981358) (lf 1531963) (lf 1531963)) (node (lf 7852564517) (lf 122606687223846) (lf 7852564517) (lf 7852564517)) (node (lf 3195173) (lf 9002758786880050085908) (lf 3195173) (lf 3195173)))) (node (node (node (lf 4630683653) (lf 3285391) (lf 1098968476817391652) (lf 4630683653)) (node (lf 125905424130181) (lf 819738699360550936) (lf 125905424130181) (lf 125905424130181)) (node (lf 6241738821) (lf 8855401025763917086774) (lf 6241738821) (lf 6241738821)) (node (lf 16175186152) (lf 909834889686761540) (lf 16175186152) (lf 16175186152))) (node (node (lf 13624500363) (lf 1080971123422527516) (lf 9002893914660080746552) (lf 13624500363)) (node (lf 1053944578930204834) (lf 1116978477548437532) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 64327135043605) (lf 1004400582565707784) (lf 64327135043605) (lf 64327135043605)) (node (lf 136905775456441) (lf 6789032397843495747592) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 86321931657363) (lf 1135014320964337722) (lf 111057922818122) (lf 86321931657363)) (node (lf 133603213598867) (lf 9298167911833444024360) (lf 133603213598867) (lf 133603213598867)) (node (lf 138553499295900) (lf 1004413777510744084) (lf 138553499295900) (lf 138553499295900)) (node (lf 1827007) (lf 6272631652368769122316) (lf 1827007) (lf 1827007))) (node (node (lf 121506572230805) (lf 1116971880478523408) (lf 121506572230805) (lf 121506572230805)) (node (lf 35738221912093) (lf 138546787123246) (lf 35738221912093) (lf 35738221912093)) (node (lf 16577798375) (lf 891817740988891178) (lf 16577798375) (lf 16577798375)) (node (lf 3424567) (lf 1098959680723976212) (lf 3424567) (lf 3424567)))) (node (node (node (lf 4764803079) (lf 3416479) (lf 9002893904764476096550) (lf 4764803079)) (node (lf 1035920284480454790) (lf 8855364980474223640600) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 12249052440094292082700) (lf 136347495596096) (lf 12249052440094292082700) (lf 12249052440094292082700)) (node (lf 16577880243) (lf 108864469598278) (lf 16577880243) (lf 16577880243))) (node (node (lf 774704907479523466) (lf 837764099630121004) (lf 909834881834975292) (lf 774704907479523466)) (node (lf 7315234853) (lf 774711499179786280) (lf 7315234853) (lf 7315234853)) (node (lf 1843353) (lf 1004423672310235144) (lf 1843353) (lf 1843353)) (node (lf 8255266907) (lf 738665109706276872) (lf 8255266907) (lf 8255266907))) (node (node (lf 14429642899) (lf 119859854393428) (lf 9003056058540317540434) (lf 14429642899)) (node (lf 101717107859607) (lf 113261241024556) (lf 101717107859607) (lf 101717107859607)) (node (lf 17248821469) (lf 1004403882979688484) (lf 17248821469) (lf 17248821469)) (node (lf 17249018097) (lf 7231952416195958210572) (lf 17249018097) (lf 17249018097))) (node (node (lf 86441664369572614215221262) (lf 7896134284241535614992) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 8657575997) (lf 102266795671606) (lf 8657575997) (lf 8657575997)) (node (lf 136905372803303) (lf 1004411580500721714) (lf 136905372803303) (lf 136905372803303)) (node (lf 3195205) (lf 1044916484390387732) (lf 3195205) (lf 3195205)))) (node (node (node (lf 9740061023700435124228) (lf 878301992559493136) (lf 891806189405831210) (lf 9740061023700435124228)) (node (lf 7046766629) (lf 8043537106642709839900) (lf 7046766629) (lf 7046766629)) (node (lf 62128917192783) (lf 8855446074954330406990) (lf 62128917192783) (lf 62128917192783)) (node (lf 1135043461982863588) (lf 1098989372571549770) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 1187857) (lf 119859854393390) (lf 120953527566396) (lf 1187857)) (node (lf 61026049810471) (lf 1134999473395974184) (lf 61026049810471) (lf 61026049810471)) (node (lf 9224371956933029675162) (lf 1004403881369075724) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 68727329235005) (lf 765686707470549000) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 88520954912905) (lf 684626311284719632) (lf 88520954912905) (lf 88520954912905)) (node (lf 35737953443865) (lf 1080958476085624876) (lf 35737953443865) (lf 35737953443865)) (node (lf 1892515) (lf 105014367191076) (lf 1892515) (lf 1892515)) (node (lf 3293453) (lf 8117477196528920117260) (lf 3293453) (lf 3293453))) (node (node (lf 1318945) (lf 8264843990133075312664) (lf 1318945) (lf 1318945)) (node (lf 14430101703) (lf 14362001472) (lf 14430101703) (lf 14430101703)) (node (lf 7315742795) (lf 1004410481391730744) (lf 7315742795) (lf 7315742795)) (node (lf 3424597) (lf 765702101975515172) (lf 3424597) (lf 3424597))))) (node (node (node (node (lf 1597579) (lf 3162467) (lf 909817290051633188) (lf 1597579)) (node (lf 1351843) (lf 83567179055128) (lf 1351843) (lf 1351843)) (node (lf 58829174300683) (lf 136355548954736) (lf 58829174300683) (lf 58829174300683)) (node (lf 16175194319) (lf 115461539381308) (lf 16175194319) (lf 16175194319))) (node (node (lf 2885787659) (lf 1080971123154092056) (lf 97863783284786) (lf 2885787659)) (node (lf 1044928033423917192) (lf 117658213859356) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 1089988771729391762) (lf 122608834625599) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 70926621122617) (lf 122610311331932) (lf 70926621122617) (lf 70926621122617))) (node (node (lf 14161191059) (lf 1116999922186387510) (lf 1044942872938086468) (lf 14161191059)) (node (lf 7583834129) (lf 927833887852838952) (lf 7583834129) (lf 7583834129)) (node (lf 6241820701) (lf 1004392886789505044) (lf 6241820701) (lf 6241820701)) (node (lf 2105583) (lf 945830694042075144) (lf 2105583) (lf 2105583))) (node (node (lf 14698373275) (lf 774698303832293392) (lf 14698373275) (lf 14698373275)) (node (lf 102816351084699) (lf 1080963973643681838) (lf 102816351084699) (lf 102816351084699)) (node (lf 15638241445) (lf 1044940128051331110) (lf 15638241445) (lf 15638241445)) (node (lf 3326245) (lf 7231952420594004721684) (lf 3326245) (lf 3326245)))) (node (node (node (lf 11074084997) (lf 3277173) (lf 7231952430489609371686) (lf 11074084997)) (node (lf 1026913085091496068) (lf 9150404799263056248856) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 6241738765) (lf 9298239977124063477814) (lf 6241738765) (lf 6241738765)) (node (lf 1990771) (lf 945863686705791044) (lf 1990771) (lf 1990771))) (node (node (lf 3020038157) (lf 878301994170105896) (lf 9002920936257845018680) (lf 3020038157)) (node (lf 1417261) (lf 1008892084881096732) (lf 1417261) (lf 1417261)) (node (lf 47834326425623) (lf 122604673794056) (lf 47834326425623) (lf 47834326425623)) (node (lf 141303956283577) (lf 630578721870413832) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 85772108734610) (lf 131952334995520) (lf 990902975944425546) (lf 85772108734610)) (node (lf 1089973376418857106) (lf 819749693805674540) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 778327) (lf 1004423673115541524) (lf 778327) (lf 778327)) (node (lf 8658067569) (lf 738667311950757900) (lf 8658067569) (lf 8658067569))) (node (node (lf 121506840682637) (lf 123154966773776) (lf 121506840682637) (lf 121506840682637)) (node (lf 11658630518499585654812) (lf 119852807913518) (lf 11658630518499585654812) (lf 11658630518499585654812)) (node (lf 16040911015) (lf 990896932791222314) (lf 16040911015) (lf 16040911015)) (node (lf 3309881) (lf 8117450179329202356244) (lf 3309881) (lf 3309881)))) (node (node (node (lf 11208302727) (lf 3359103) (lf 91266713518118) (lf 11208302727)) (node (lf 2751782949) (lf 8265105198911463276568) (lf 2751782949) (lf 2751782949)) (node (lf 44535523139655) (lf 1080983764853276736) (lf 44535523139655) (lf 44535523139655)) (node (lf 9224480056519836713138) (lf 1044943978019749958) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 3154255887) (lf 981879287706239020) (lf 1044942872669356092) (lf 3154255887)) (node (lf 33538124849165) (lf 8855211866882985787432) (lf 33538124849165) (lf 33538124849165)) (node (lf 51133398278219) (lf 1098983321566609416) (lf 51133398278219) (lf 51133398278219)) (node (lf 16980599003) (lf 738665112927502344) (lf 16980599003) (lf 16980599003))) (node (node (lf 1253401) (lf 981902379597906006) (lf 1253401) (lf 1253401)) (node (lf 7010591510958326464662) (lf 123156845821996) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 942183) (lf 1004410480049553444) (lf 942183) (lf 942183)) (node (lf 3162371) (lf 882782497342455820) (lf 3162371) (lf 3162371))) (node (node (lf 1564833) (lf 9150512881256066826256) (lf 1564833) (lf 1564833)) (node (lf 581699) (lf 123157516910646) (lf 581699) (lf 581699)) (node (lf 15638257833) (lf 122607492530226) (lf 15638257833) (lf 15638257833)) (node (lf 3342661) (lf 8560235087493820203028) (lf 3342661) (lf 3342661)))) (node (node (node (lf 84122371432583) (lf 927848735286345744) (lf 1098971775351881770) (lf 84122371432583)) (node (lf 3825541129) (lf 94568469331996) (lf 3825541129) (lf 3825541129)) (node (lf 6510223377) (lf 1135026961187029076) (lf 6510223377) (lf 6510223377)) (node (lf 138555110105316) (lf 122610311200848) (lf 138555110105316) (lf 138555110105316))) (node (node (lf 5435957257) (lf 138551552344110) (lf 9002902928456405270596) (lf 5435957257)) (node (lf 7583686701) (lf 117659019165736) (lf 7583686701) (lf 7583686701)) (node (lf 53332555817045) (lf 1004410478438940684) (lf 53332555817045) (lf 53332555817045)) (node (lf 114852675792889672121417788) (lf 801715505831755784) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 12416458905) (lf 684626313834856464) (lf 12416458905) (lf 12416458905)) (node (lf 11511056563710617518104) (lf 8855364991469339918380) (lf 11511056563710617518104) (lf 11511056563710617518104)) (node (lf 1990851) (lf 860285396503117862) (lf 1990851) (lf 1990851)) (node (lf 3375385) (lf 990868890010124300) (lf 3375385) (lf 3375385))) (node (node (lf 6509830173) (lf 756688303369289752) (lf 6509830173) (lf 6509830173)) (node (lf 8486466157489704943750) (lf 16643981376) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16040943787) (lf 105015709139000) (lf 16040943787) (lf 16040943787)) (node (lf 3490135) (lf 828752496758816804) (lf 3490135) (lf 3490135)))))))
set_option maxRecDepth 524288 in
private def p27946 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x49462b98676a49f1ee43ffc81b0ffd1ede42487b6a49b018c0fa524b84220432924c25304aa00242b3823ea48f19ac922c3ef0fba21027cbc11316193e467c88f96a4871dec420524180c6095a91fc06b0b8a0ffa1f7c3dd07dd48f62ba801904ad48ee1e8868b02a60d8a91bc53b0e9e1542828c74f0a2a04b451b91c7246d3e4e36f85290e15127e1f5849e9f233e447c984b720a13e4625784ab1f2148e62b380daa46f07f41d68189035948d62579112a22b12dc25791148ff71d1c29f84e7090e200c402886110ae20443fd855103a21302919c81d035a1e2e3e9878a89cf063436c848709cd48c604a8211030548be37083a28aab14ec2aa522d8c3a186c2c1522b8a761d1c2a892298d4a489e40a88479092211a51bc53b03fe14542a84a03946e489c502836f1405489e1bd8375161528de1be837306f228da62fc0cf0395316e62a8c5b090e317a912c5bb0be5477e2d291dea4473f9488e84ad22a92c361ee8037026647841f7449f8cba127a506cb0d141948860c880c9038541863a987089f2f3e5c83084ad20ad35266a48e97095a394287acfb721ea12b4871449f824a127a90fc753235e483c2c14f659eca3ccc2568f5e874b0f3c1d2521d83b2078c0c14b0da43a0ddc1b68b0ca43b2c6c1b88c2ea43707840f78182947f01341f84a0d947e28341b58a4ca433047c25052178022006404d52158a8e150c26d521380be0962908c5450a8e126a907c5c30b7e1ce2196c21d065948361058182a4170f4c4e88c6924130c2c5da52078dc20e928d7c753235d48161f5849ea40716bc02b85d300f248064168773901e1dca87fd0ff2212117c88851ff844216ec12a43a7879e0e9a8fec3cf0dc20e9a8fdc193039147e630280b70575090610f85a304813d4e7a98f4d058e3da27a9c2db05863d4a8bac2d922e947de2c585d2a3e3086c04f82ac9eef3ddc8f88f6f08723e128f8cf7723e210dc7b851f58b160fba8f9c21f050e0d8c12d51f1887a3dde7bc8f77089e3daa75bc44b088e10d48824be381fa03fc75b4a33946647c45ec837b17c547c61b6837517fd28ce5198a2706de28a28f7c04902753d1e14182691e8d3bce779826b1e5947b621f843b223547ae10d80a705591f7640787dca3d31694026823ea3cf045401a84af231e4624099477b901e1dea8f2c0450471478e0228240a3c31f7c3bec7c70ef9477e02680da8ddb15a42b586ec8e871d0c1ed432b8436190c1cc832b0f520aaa3d6c6db0ea21ce2364c3e70a92151c1ff46b78d6e1b2439c410f909e1eb2084c10f03ba04228eec21f009208fa8edc305063626c28ecc0ef020d406680c85970b26448a80cd0170b1e40628ebd1d7221e16548a951d78b1e164488851d5824a128a1a7c3cd069d474e3b787d6a3a3167c06d51b987ce15248dc8d96a39f008c8bd833506c5473602280daa39702bc21351c98a76154c0d591c790261e1e42b87868db71b7436d8582847b17f431240db843e08f206bc0d70016036a12bc22104ad46f605784289ee73dcc88791bd22013dce7b9843b08723e027b9d13708a63dca8e2c6010852109400e86e30b05470e7888f2508723c6a8e0c59b0d8617ca8dfc6df0a521c328dec44108723db28ddc0af085546e603583fea36f14a43874ebb9e223c942298ebaa36b46d488784511f0146d622784551ed946ce7bf914d08a6442a8d8c7cf1033206c40c51af8c361ce28d6c65d024a0cf20e6c64d0b061a2433d41cb839607640e651ab8b1a08ba8d4c5b300b20fd28d3c263234b08b48d1c07710a31e5c3b7c8510edd468602b815f00f1467e10b8795045d46763fc88610efd466e13e822ca33309dc160822c8fb31f64419c8431065465e37a866c8ecf1d9c41f866c82ef1a540ae836282df05dc0b781f4a32b15fc2b583f0a327196c375833ea32312bc08a8134a31f165c118518d83fe075c2a8878d10c220428c5c13523131e6c3bcc8370ef11aee35786bb0e71461e0a5868302da1aac3c1c7831036212a8c2c61f0c711b1e1e681490d0a0d4435587b510c2211211dc6df09ed05162cf823a827f0514006813e8d6b1ad436387388c7b0fa48c246378c6e1c7c31e51858c0a02dc2145181a1520a1c8265171823604640fa47a1843e0a1c11c4711a3021e82387c70f0e361c423f2c22522e111ae2a4846a8fc3203c3f247618ec21f828c0c84f10511fb641d87ec90570f948c047a7909e1e9a3f1c5af07e51d963b2882a8f671d9c3d947af8eca1f8a3d1c7a310a21eba8c1c8510f4546062d083f08f63213c3d047a98f62210c3d4517f843e09028bec11f0285055e0ab815b004545ee0ac81550045053e0a8814f004545e636f819509ed19fe040808b004519e633f856b0cf145de16b82d505823d4a8bac2dd058a41f2869c62f0c5a434a8b9c44f1e4145c608e8653067945be0ed81e3039145b61f483e522da43ac22990d6a2db110421d90e0a2d7064c0c89166a2d3088400c857504b5458e0ee81e5039125061a98390845b085c11648ef844215cc199825a90fb458c4a0887d061623ba8b1d16311f60c1c4455167823a008c2bf833ea2cb18b431790f8a2c70c2418f8872a2c3018c03381f49e630c2418f89b69d83011c1f84eb38086050a758ceb31d62009c0158f309d633acc76080311d613ace014802f006a3aca8afc20907b5) (ReplayFast.packedGroup 6 0x20643ff855503a21302982d1f9044613ec0598199057615ec011530382ba1322980c20502d94bfe34186a6831f063c0e1513f9eee21948828453227d4bf628b85190a022b1a4fdc5170a3227ea97dc5170a3214445605257840a495a63cc009002603624f5cc7913d611c44ef4c7988fe11d463c52f9879e064c0fa52f78a4e156a97ac193074d4bce38d8638a5e311cc63c52eda5da322a96dc14d25b54bbe15c80b1015a042a976c47118f54bae0c99206a5d3194c33d424b80aa092a8c9c33f2326197427b52e78e4a464c1b152e582aa0d7a971c46525c31fcc40b52df8a26081443151c9823a0ce2431d26323921bf23ddc7bb10c54b761f583e909e94b6e343834ea5b3005409d52d7a2ce160a96ac789035949f60c486d524fa06ba969c17d027d4b460f284f8a59f174c966c7650fad4b2e1079298a5931ba495fc2b1074d026e02e809a983f07940864bff81d6042a5cbc5690af219ea583cbff257e307c31b8b97060217bc58352c1855e4b02963cff705c2422a775cf231db2099477541ab825a06aa962c80510254a4694883eea587057c90152c18662008a95fcbff06122e5a95ec06f02d94aee0c7819100451fc640287f0a573064c8fe52b78e3a1c9438652b58ea64ace2f78634a5631b8438652af8d1a1ce2956c4152557186423246578cae1ce2954c04922fd4a9e2e992a58eca1e5a951c60305794a8636f85250e194a7e3ca8230a53b06241d681aea53701240c152998eb6156a94bc8250ffa130a935c75524d5495e2aa925702d94a560d787871026153a949c22f25231e7c3ef528581260844942928f83d6060a946c6d9082a13a2045c08b019a0422945d17b06c94a2637584faa50f03340638022a50b024c1088104a507054c1b152818086034a93fc0ed021949f637f885d8f16217293dc097021149e62f78636a4ef0cc41af527582a60d92939c095249549c602f8256a4df03bc236863b08131024086526d8b76095a935c20f0a56156a934c19509f1499e36984e8a4cb1f3c90fc8190aa947d601f823ea3e7471c0d751ed831606ba8f3c0af01b1476e0d791c70aa5473e01f91b4a39320fc40951c58fba1e428dcc049236b167c11f51b387fe104202ec05b00ba07d28d7c1d7104d46ae30f846ca34f1654923519f807e08e28ccc1250cba0cfa8c7c221243d46362ca919ea2d747cc12b516787a2473a8afc53b23191fee34187fa941b07fc8e44a038056469a2a8c7470aa11b1e1ba86c690d746d48d94869844a45aa433c22522cd139e29e84e690cb11048f64861805a47d242bc6dd235d0fc61f483f090ab280c506484f863a476a3a1c3c90e85212610b91e69087151c8dc47e387be1f8a41dc035231d206e10b91aa901f0fa48e2480b8b1a4662194c21d065108a610b82288557086c15542ad84360ab22a9c53b0aa50fd61ef83f486a30f341a8424b8432092a124c21904910d361e6834c845f085c117422b842e08aa118c21704610cbe10e832e8fa70f248af43db87920f6a247c3e3091d0fce1ef83f289d314f427444658a8211923c7c7d30f1d1f463e987d08f831f4c3e047bb8fa61eea0ebc81b03ad1e2640d87888f8f206c40540078f8e001a3e2c7c70f891e7e3e3879e8eeb1f1c3ba4769901e1da23bbc80f0eed20e641d88388fe720ec3f947f790921fda3fec8490ff920fe42b8854900b215c40247eb90ae1faa411c86110451dae430876a9007218440147f990c21fe23f7c8610fdd1ed643087b4906f20dc41f47c3906e1f0a3dec8370f791eae42187aa903f213c40f475f909e1d7a3fac84f0fe91c66433871890c721ac38c485f90c61c62413c8690e31209643287189047217c38c456590461592410c8210ac9207e40f85648f27209c2b24791904a15920ebc79103ad1e3e3c981d68f1b1e3c0eb476b8f1a075a003c76b000d1da63b480068ec71d8c003475f8ebe001a1cec3cb0739130629f84c0898714fc261449187c61242931c53b0aa1153629d854c8a9f14ec2a75237841248da917c3cf245d08ee2a2823aa42708849094ec187ca3b0251fc3e5147d481e1e79206a4330fac90c51e3843e478a8f2c21f23c947ae2fd91eaa3970fa48e551d58cba47528ddc3e92375464e1129192828b087c0a251bd87d246f28d4c3df235146560239194a2f314a48bc47a180921e8211fc21f047d08e610f823888df152423742b584460ad215cc22305710ade11182b6a4c30fa476044f38a8a13ca91fc3e507e110b61f4842c884f0fa4213442587d21092234c54908d1119e2a4846688db1524236436187a20d821b2c3d106c90d9e1e8836689370fac24d43a9879e0ea21d1c3cf07450e861e783a084b3088412c42558442095212dc22104b50aee11182ba8673089419c433d844a0cf2251c3eb094512761f5849c84a7088412944c98a8e13221afc3d106bd0d8e1e88362868308941a0433b844a0cea19fc225067d0af611182bc87ff0f9c1ff442987d210a2215c3e9085512861f584a089f7151427d44f78a8a13da27ac54509e913e62a284f88ab7150c2ad523b87ce48fa1c4c389247548461f59210a3f3088c8fc525f8b4647728f4c21f23d146b611291ac82ef0f440bb525d809620aa92dc59b0ced4906920810ca4b305ac92bc8150f0321243c05255806e0fba8f0c13523c20fba929c59b0be6)) (q (ReplayFast.packedGroup 6 0x206a9b7c3cf26db181405b82bca6cb08b4729c7971bdf1d946ecc62b0ba10106269935b079e0f4402085670b0a15a42b585a50b3a168412a825b04ba013c009801500be0af41a093651bb239947548def1af63ab46e483df0b5e087401585f9059608b43ca8761103e0fd432584bb240a3a526ecc3cf07a20d0415e8e531baa35446f48dab1bd60f7c2d78217005617e4165822d0f2a1d8440f83f50c823762729c73503e2394c9b68ea508da3a0421484331cdd4db61ef8643043a0f3c15e85af26da1d8440f93690fc6371422e85f7085236ea9b6c795105217449b58d770c5235a29b5c02b10354da62d783df26d1394e39a81f11cae398423684290866394a9b4c761103e1f8c2fd85f908ba4d9e2148e72a6cb337c66d8cc519b232a46588cb50bf20f7c2d782170596190c40f879504554d8e2fc881ea6c31dec09a535f850e477290fc00d247d1ee690f87b8a6bb15cc1a040418082134a953c58d254e206a995c85100f13786428822c8ed335d41438e0885930ad46d540bf856e36aa020c76926b60f3c39a81f107a228fc91f800900160034012804b0082011c129825b04ba15c42b985a90bbe0af405f846d085102fe1e783d106824d7416483e1014234e46668e571ad2015c1e783d10682085c05f87610ebe0fd408a81131bb312ec9028de0817f1db43ca8077017e4caa3b4d35b079e1cd40f883d108da28fc91f800900160034012804b0082011c129825b04ba15c42b985df057a10a41a0935d086a0b2669a8e531b7633246b28dd907be086c164809f00ae044c3b4932aa6bb34446718d0119e634146508ce719de0f7c10e811300ae029c40d87698ed21e729adc3d126b31714035825aa6af0f44212842726ab15c4009825aa6a7004c0695351a52208c29a7c4eb23754d0625b83eea66f16847604da38c5618426cfc1a30279362e0be83929b0f0f445ce8375143d360e32886749a970f3c1e881250cba0d02690cc6906ea30b2675c3cf269932b61e88b6996f20db45b44aff86de0db409992430cd5134e1e787350e46362c6d18d8719d60b6c2698d9f0c6a4d043158b6117fa2fbc06783ad1545134e6c58d211b0e2bfc6a584d3052a0a5c6c1933719594d066d187350e46367c31a9350a66f07b40ef836907a605a40c18a2899d733ac6d18aff1a96134c39a8723266e03e465682971b3e18d4315933f97fa0c1c5ca5337a66e360c6d18aff1a96134c39a872307a24cfc14b8d9f0c6a18ac5f08bfd13820db40498a30a67f4cdc6c18d2103da07c40ef8cad030604140b48978a66f33ac6d18aff1a96134c39a81f10e46077c1498295195a04146cf863501f218ac4e04da78ca60cea6cac3ad17e1362e6c58da715fe352c269872b0e6a1c8c6d187091b0e1bd46008b9907a60c246c18c21052a18d26c5cda324ba362c2228d949b330f4c5f34c1587a205f4362839095ff305499b934109a6305414c8cad005609742cc822f0f3a1dec1e886cd0722057c0be8d2115fe04cc25684b71b32369c3288d8f8b3619ea60ad341044e134c12e8d9f0b1a4d3c6c5803910361e743cb87730eca362c1b484d304ba0f446c7839102be0264656807900fa014c02b84d31b3e09741e88d95090211fc26b84d10ba22f7c60a85ad267d493e92793189b1f367c269825d0d324d246c78407053d4d3e6cf934109a61cd41e88da3269e32b404c80970722196c9a8c62b17fa2e5418389c0a69f368c6cf858d2682134c12e83d10056206c3ce87970ee61d949a786990722057c03c80570802363a9a7c5d50c52365254cca9b15320ebc552534d815a0ad29a5c5af00ae0fd29a2c035026646241175341a682134c0f681df268a02640c153498b5e47da9a2c4d32682089c0bd829aa683360c1e88a3326821b049a25347823e05029a2c227053a134a9a1c5a11afd4d066c183d114661c8c39886cf0be2134a99ec3cf07a20cec19c93398ad6003411f44d389a60f445ec8af906022e2a99bc40b1b1535fe020923e95ff0f3c1e8811102260ce46bf44d387a24cf41c6815f06d24cdc6a593390d3205f4366818109a634846cf8cad006a163413e920315fe1a1c0a6933fa632493c261533d9b064cec26c9338a6774cec1b5837114514cee500836d15f54cde99c81ed03be4cdc92f85a31a4208fc01f8cad0d8a4cec6c15337a6720f4499b84d907194cde99b8d21267207b439181df0e62360c367859f047e00fc656933b830605a4500836b14514ce61e88b07071e360c1b7837315f54cde6d383d1009208fc2cf8d9f266e2c1c1c786a11b054cde39183d10e621b3c0be838ca66b00fc999c5a3047d4cc61e8805f04a51f263da87c8892f125c264532f890e1054282913a8cb71d5c2f686348caf196c32b532d937611fc5fd46ff8daa1bfa995c03504514ca63ad9327842a156a955c0e925554c9638e872d0c694c8e341814b09854b8e10380e125c61552990c02b04f2165c98fc07910a208ba431c74110c54c7607580ed00450226044807f00454c6e280841508e244ca98cc687029a0d4298bc51b035d4c560a5868309814c4e80682751e194c463cf87928e3318c441c8718a61f16641f7527d876a49f2986c28104e640ca800d30d050609d4800530d9e0a09dc76a530b80120362984c0ad01b147ce8f99262a60f0dd40a4868506a1074634192ff1096) (ReplayFast.packedGroup 6 0x97414387691bea38cc6608057195a20b43b98cd9004a012403c81691a5933666d98df50e6a1c8c39882411c9e1b3c3508e4b0c6a18ac1638b86995b4d6c71985af04ba4cc42e8862b1c951da63d0828704ba4d6c3b48cd9005a34c46568df919ea015c03b80f701aa02bc6fe84391c1532b69ad87690f420a1c66c8d31005a09749aa83d11b0e36dc656807900fa013c07c825b1a02159c8f14cad8e461cc412086cf1cca1a8465682c31c2d361e391873100ae395c03b8d8704821b3a6c3c15f07a2361c6568e5f86ea0dec5b24d8786260bf46c38bb49a6300b49ad87a1050e0974024804519ea34c407c8ce31ca63402698c07700fa015c0b48d3099eb37e467a80570c151e861e8825300121e8266cccd91cbe0902737c39916d5397e6ba9355196207c40ef8045194204141628d9993422cf41838b5499b335d439187310d9e366458347a187a248e412a47698eea20bc6ba8769004a00b401b937b194a1e8465c82411b320a048fb47698eea20bc3ef935b07de33643b4825d050e38243b4828704ba1dd44178d751cbe4d2434c81ed03be0f447374e5f8ed20a1c6ba81ed03be0f4472f86991cdf45fc94d8a329cbf4d6c3b4825d0baa18ac7304cd99aea4d6c0f6872303be0f4439885670b46095412d825d050e08dc00a86cf1c1228cc0c1814319b239bc2298ead1cbe3982737cd011a32397e35093489c13382c6fc85af1bb133660f681df07a228cc0c181c119b23ab42588e9c99b3113c3158ea10d4217523b4c3d104a6002406d46639d4a4cc472393711b86086c9ad8e5f1aea336402b83dd07a217e43b48e0904ba094c12a8663002615c42d48de9087239bc214842b08ba0fcc3d788210c96113c74684eb1d311da672393711b864d6c72f8d7519b2015c11383d10eda1d8422984391a2239bc9b28e2504aa1da49c286091bd138269ad8e5f1aea336402b802d00f201dc07b93751a22011422784391d3239bc9ae80af1c12034c0b481c11a814dd66ba80f919b14dc69b78e6f08723a929aac3cf07a20adc9aa82b4a6634cc472385911d494d7611083d1050e4922998c5870b16392a6bac289266102fe02080bf1aea16342c58d5c9aeb391c2cc8d74817f010405f84d2a6772b441838ad68f071e0c0b54f9789d6126a741d33b15f1396e25b8f968fc700e43f1822e9caf015c03c4d9999be1a8465c4cd18d422c1a662c03502d209e498f460b81f201da304c3cf073236622e7c5790ced0b260048015028102fe05f935b059238cc7238d5d1c9616bc2e78cc104fa00ac66245cfa6b638cc2d79331051a09746fa82d70c561a8411592a50b9d0b2605f935b0592395c74186091aee00e43058cdb26620a3412e8e0b045e1a843f1c7970eca4d22305c0390b5e190c10e83dd00ae09f49b893750ec2207c1f783f3096212ac22e84171d3a3a4473984eb26ad18267418609088a35a2304c643079e0f44304825d04fa094c12a93310fc6004c2b885f9057a32c2164c0bf059235d46f480391a96198c746825d26b90b261ee935b059235846ea8e61042e00e46a586631cb6097432084ab045e1e543ce879b0fba20dc430866d26f6182c40f42c98592352c331825d19a235dc748803926bb12ac8c6d291045d3346331825d1a9616bc1ee83cf07a218246b686410956334412d85710ae60d0400d811d057a34746a78037043617e48e283ee99a30f741e783d1009e004c00a805f068232a42bc8861057a1f546a7821b26d1198e1e783d104a6095400a935c8c1300e410b85af07ba08bc8c6879d0f2e1f743b283ef269217443318609103d02fe66880bf26f1394e02b816900f137be2569290859700dc1f78def0fad0b269ad83d11ba237546a88deb00724e1c129825d1ca6206a05fd35b079e0f449bf9381270a35446f58039059215c49c3825304ba394c11682bf059602fa729c25d1ca54e1e164857100720f3c009805f057a32d46d5827d1ca60b2c11642c980720f3c1e8825504b609740098e53045a0afc16582c8a70b0f3c1e8833b067215cc9c1c01504b54e061e783d11c9e369c6e8537f879e0f446ea8da71cc94de61e783d11d52369c6f44cd199a23a0c7235377815a0af29b2c5710b5246f422e83f29d073a942228e8099a30f449bc937726f633447278cc11c964cc402f825d04b60b5c31585670ae215cc11587990f2e20cc3b285cf0d32392c33a86ef26ca18442fc8db299a34dec01c8cd119b64cc412e881b0f2e1d942e8862f1d054d961e782b7057a02b41774cd180724dec21c937f26de33442fc82d726ca32c2668c43926fe1f8c3258cd0a6ff00e49bd8cc905ae4d96998825d26c94df63b285d099a30f449be825d04a6095499880130ae2334421584eb089e33529bec03926f6331616b93648fc710e401c83dd26f6087441087930f5e1e7c3f1825d05ae08b23f1d35b07a2094c12a9331009e004c2b88cc5199210a422e87e2a6f74d6c1e885a90b5e096c02f8cc4a6ef4de49ad83d11aba32a46b08d772662017c2d7825d04b618ac2b985d110524ddc21c8d64a6ef0f7410e936f1a9e17e49bb881e9caf39849ad84451cad4de6037935b08214dde3258d6d07a2113c2298d7119ce13ac05784a1085600542b8825aa6eb00ac2d780570fbe1f5c3ba879f0eca01dc11683170ba14dce40d8e538b5e394a9b8c02b0f2a))) (q (q (ReplayFast.packedGroup 6 0x174223dc5af00ae174403b847b07e50f162d786290ba10efe2d783478c5e1742164c2fd06262eca050ccef26de341204fc5af0ba101ce328920480830db459f402589a60f44020802523fe0a2c148802700e6027c05082c9007200b465442c987a216ec12d8013001247fc148828b059235ec3f28d511ab20f4c1a383bf01ee034c0e083c4877f0f448ff828b052216ec12d80091ab232a4009804f04ba01dc3b887c3077e077c1e891ff03e20a4408643c59ae2113c6bb43bf81a603540d181c1057e0f146b8851d13950d1e1e98ca9193217241e781f1078e077c1e881051942339c4e289b113920d1c2f785f10736114c223920b139e1d1430b8718859316641e891ff04ba08bc16482bf05a60b049aa8dae85931e743b983d10b76096c02791ff04ba0b2403c83d123fe0a441458cdf0fca32d465e83d3197a0f3c1df8cb107320b9c5b543bfa6de332421c8cda8593057c1e885bb0592096a050c09f00e6009c1e885bb04b60054009800923fe0974148828b26b60f3c7198d5d1982393c015859b0fca374405082290f3a1e6c3b987c31cae057c360813d0346384c1e983bf078a0e643778db30cea0c9e2bc82bc813f01cc01383d10b76096c02791ff04ba0a44145809f1aba3304696802b02d201e43b787970452028615f82c126aa36ca04fc3d123fe0a4414785bb04b6013c12e80a10b3200e404f8ca5045e1e743b98326813f166466281ed03be060c1e8809f19bd02861e891ff052207b40ef828f03060a2c6bd809f8d8228ca039c02707a216ec12d8013009e00248ff825d05220a2c9ad809f00e616540508d61195234740168169096e395c05fd1d307dd02862ca8039045e1e743b980bf014205a4193c07701fe34e205fc595007208bc3ce877300f2028665284b70ed101ce6ae8cc11a5a165c0158169045e1e743bd877300e603dc07c8cfd01aa034c15f81a3109204bc71f81131a96374204fc02707a216ec12d8013009e00248ff825d05220a2c05f8d5d1982165c015822f0f3a1dcc04f807701ee03e467e81c101a5027e2cb8cc1005608bc3cd87c30f3a1dcc00a8013009e0024721809f014201cc07b80d501a60afc0d187911c25028672180a11c260b4c3c840a182be367a04fc597198200ac117879d0eee1dcc00a804f001233f416a80f900e6057c04f8d9f0185027e04f80a11b664dbc71b40bf87a216ec12d80150026013c00491ff04ba0a4414580bf0f4212c46b88cd5064e4c823d0c5950ed200b41f7845d0fbe03dc3cf87c50f4208bc650c0f919cd1e8606a80d3057e068c1168d591ae21e461e986f707891da62ca8253195102fe1e885bb04b60054027800923fe0974148828b017d198e01c860ba52208b222ec02d07de474c03b42538072463205fc595017e094c01c822f0f3a1dcc22e8ca1197a0b541e982ef16a9117603c832782be0502129c1f103be04146548ce71ab203e41e989ba817f07040a1402787a247fc1478df507a247fc147829119720a2c6aa803904ba16ec12d804f0b3202fc11680270f3902fe15f82c126aa36b2013c77300ee03fc6ff40258082134c9ad83d1017e35d49988663004a0afc013876904ba0a1c6fa8cb91bf24e141ee85af00ae373410e860b0ec20fd425d82530bea15c42bc881f04b6192c00a879084a74d6c6fc8cb900ae1d841fa84bb043a37d401683dd07a21e846fc876107e611743d3821d079e0af412984291b5a207c6fe80a723d60c9c3af47a1813a004c00d825b0ae61d7c08b8791a40a380a305c8291c1118260af8b0c84a70f3c15e8df91b5a0fcc2fd845d085237f2128c7e10f21009e11083d1249235d40138025270a094465a825319420b9465886091979094e2298cda84a300949c2935b1aea198c39a81f10e46077c1288dd50c6a39843158253020a340420cc0f91381094e1728db70c12385a128d3850cc6094439a87230c6a37ac6e7862b07a62ff2128c027005a4cc46ba866304ba009402b85af046a0f74129821d08320b94305825101ee01dc3b687750f4220bc33d869923ed182e1b4872307a21cc43678a3302be480c3508e2f0c123722128c21d005a097402b85af270a0f7430586992692480c414815f02d21d841f983f508ba12ec3d0867d04a232b404e801b0ebe050490281171a7932b6391872b0e1a0f448b4822103da079c01180d3038246fc24d812684a30f448b482210e561cd439b8013002a094406992050b0645e49ab86068f4316bc3b083f308ba0f442b9863f0af2096c40f91bd0026105c9b48dba8c170da40f6872b0e46077c1e88a330cf619e40c185730e1a096c0e09352883300b43058cad00ae16bc01683dd07a2106434c8a330cf6057c31f80790eda1dd43b0881f105e0fcc20b85d108ba18ac3d0441980ae16bc01683dd07a24d24901882902be05a43b08ce307e6050422e8111003600543af825b083215c42148d04995b0da439183d10e621b3c68c8a330d424b0a305c0570b5e00b41e8860b23ee174434c86a11466057c03c876d0ec20fcc22e847308a610ec74387a187a219ec2b9857904b6004c9b3460b80ae00b441687730c15009e01286631aea4d6c7198cc100ae0a143b48cad270a20b46e887730f4233f4013860a8f430b9470986091b651da611083d12491094e1e880090466094a012c663266235d49ad93550f42) (ReplayFast.packedGroup 6 0x342e42386aa9a03168c8f14cf58a8e151457f4cf3823a0502530d2430cd9297e024824094a3150c2a3854914a2297c23b8a6099cf1ca4390925d0e11338e39987210c75337e6f0807c99b30bc41244cd58a8e151431f86411a1a332608f84a297af151c2a28bd6998b04748f74cb582262c34658c15f2429327625b84ad1a3634345f8c65124212fa60e1852e97af047c24e4aff87d64752560cd03247633b254bcac10a062af2487c6eb033e0e9a420c5170d4e489c931480b8442087c14e47c58a76144c3328551244e1a9a3d5c2831bb10b7e16f87aa8f871b7c27947ab834e462c11847a58c0a10aa3c9c587078a4a94116476382be136a0bfc17f02ea07d23a6c52d032a14da324c19509f519162d7805707e50f1e1a98258849716c412543c38b5e174a1e0d1830ec50d2e34a9302865300e4118432184920c843d587a485ef006c06c42f584be08b2155c01b01a9091e2cb8643045e0cb40878794814b10e468a40a18142384c71484451c39028648780a3014a33f467980390b32091c11887951a2a1e9c15584390141091e1708d14814b243c05188411a5a028c6e88025079e02944e48db2814b044c01a936f0f8a38dc72585f50ad215e41f0859310161e543cf810f048e1bbc0524247804a086433e8e4f0c861bd43c9832d048e2e62155c025073217e454b40a5806a32742c982e110161e543cd87990f4e043c3e18833014a36cc0d2d36f1c6e10cc71d40a5822600941e383990bf20aac156832f07820f0c194861105ee0bd405286450c921d340d2834b235d0016002832e952f0bc4155480b90160092420c8410b3200e41e78be917ea0eac9a84841908237ac2228ddc908300941e88a9715fe12b425b84b317ae0d144204bd797e210e45eb4ca5875e2d525ebcead1c163a446e286510d8a2f5c3e24bf197e24dbc3e28e771bfa15a42bc8c958d8a19ea5f8cdc91b7a36b46df8dbb0ca24d3c3628bd78ad219ea59fc6c50cf12bfe692936f1a6a10e46a14a97804a0f3c4e449cb8fa221324e4c3991391243e1e78d59014635446ae890f1a9e0e6401289c985e22e32487d36f1aca10e46bb4849a48a19b2420c3d317b1173e2b485ce86470f3c1e88bd717b20eb454b40a381460c8c6a583cf07a20ce48e4833b00360f3c2bc82bd1a9e35b46ae8d1d095a009434fc2f117210c8e1918d4b004a08641e783d113920a9c34f833906764cf400d863f0af20af44208b3f1a8e3a546e483dd095a17e471782f10ed2383c149829519be2124754484193920a9c34f83d1079e0cec2bc833900360af44e58bf10c7e04441918d4b0e561c8c384890f1b6636f44208dae921f00942fc890f0dea384c17884b7006e0f445c58aff171d243e012821907a22e646008be5121e091c1b7881f107a19a25f8c0250e561c8c692870917e234aa4e5c3cf07a20ce419d857900360af499e869f054e2724012872b0e6a1c8c4e58d271a4a0a543848d2b1a8218d437a82f10c562f524e5c3cf07a20ce419d857900360af431f8111267a1a7c15383231a9600943958723139636cc3848bf11c25272e012872b0e461c244e58e1f1b7a2fc617886f51731272e25b83dd004a086439587230e1221046f98daf05260a542fc8cbd1c4a212643085b12389210625b8037079e1bd44e58bf1180221041d693608d3f0a9c75689c91c96350c68a84b70d3e21247054c2985ca33aa424c025079e0f4419d85790f8a371471482f10ed30f4c5c7469f87ba00941e783d106764cf42bc825d05260a543e28cdb1d4a371402a88610b620bc43ea87b10491182e0b48b0c83af075c0124323864616542c78e4a86472cfc2c882a71d59075e16188488147028c2cc85931c95028e4e481d70c161a7c0eb89c90ed2182c6718d4b1a1612b408a8c9500721904191822f01461e743cd877b106e04cc614866a8c17182c6a58ca5095a12dc1538e94995b004c06a4ca58646094a650c00d0036034a305c3cf07a2182c19d4c9980aa098c98f460b9a9634f41538d47095615e43e28d250072009412f82c10c1530a61e88b6b86ea0dec614469f854e3462287c4451c15028e051822e8647097c01242a7879e0f446d341d793921da46a580251c8e327467e8e3f1a5a00d41538b3f0646202c051c641095e04541f1802504320f1c3ca879d0f361fd43bd8837091e12448c881330cd619b4341814b0da6143c0c581f90e7a1aac8c3884b00aa1f1c0eb875f014613a2191c641095e03dc01a8115004a0f3c1e88261045e1e543ce879b0f321fd43bd88370f5612448c881330cd619b4287816706ea1a7c1bd8c231c7649f416b8322967f0c949c043238c5a0c8a153c3cf07a20a9c6d987c50af20cea4e5c4af0c82465a153c9cb044e0a9c17349cb804a097c6758db305820bc44cf8ad116860c7c2f78b4a93930f3c1e891c890930bc440dc3d31685202e12f822e8f8b0f3c9bb47a18956380a3b4c3cf07a247243b4479180ee134c12447698ed2352c1e783d10f2234f43d084ab1b4e351a3d0c039079e0f4419c833b003615e415e8d2507de1f7c3cf880a8f231da401c802504ca206c3ce87dd268200e401282651036352c1e783d11bde369c74a47699a9638fc1f180250b62099410c83cf07a20ce48e4833b003634b431f8579006a0af440d8db30f2a207c2fc8e4a8e330bc46d944d38616)) (q (ReplayFast.packedGroup 6 0x32bc0b48bc6870716c42d78a0304f6157411787970eca1e6c3de879d0ee62f245e58d2303de1cbc1b18c5b177605a490a86990baa0e0c18f807c98b716c42d78d910b52017c12d4bcb83de1cbc1b185af0b6216a490d84071b2202649094bc983de1cbc1b185b10b5e280c2ae85a90b9204a423086f704f62e940af817b177600ac117879d0ee62f1c6c88079009e0a9412c4bc78d92013c03c4bbb8a8e1524663923b195d2e962d885af1406172409484610dee09ec0198833242a1a643bb8ba3007200ac6a88401081a331a5d1c5af0aba08bc3cb87650baa18a45d18d51080239625d1c5450a9210e48e58d5895831b3c26d4a038a8e15246fd923b1b0920ce2a3854915811e6614692128e6f1ec43b646f984ca09f465746f78a8e15246b046f3815a0ae2281c6c51ac9138e1698e14883749741eac3d51a89105e2a285490836105c60343478b1a09dc1a343d5806633942a2854907aa10cc69d44e18a8a1524057842c87ab472c69b424188c20f541208d45266e34bc2a28549239610e469b42419a620902230c24107aa10fe0e085430a8a14ba1ebc7090a650f56120803319ca34c42818d03087e345c5eb8d0d192612fc39981f30e42151c0f085390a8a152492f8a5f052633ec31a810505d618ac62d89e714c60f541eb83071a0e2eec5e38bc909c613842304503887e345c5eb8d0d097e1ccc0f987210a8e07842a285031a36497c1498635020a18ac62d89e7060e2f1c5e184871791140e2a48547247633b42c38bd71a1a0f8c66a85030de620f437b86670d32359237bc6f519f51bce2d882190b0e207c10d85f719e2298c68345038956100467f44df82f6485221fccf71a2e12fc39987210c6a18ac5eb8d0d0a8e151462d83d319f5086e10d858726c5090639487210e1a10fc01984bf0e661ca4390854303d2151426f87370f3209041728635074e1bcc37b85a31a864d7c37c8e9f1b4a38b46e38ded05e20e645d1850317491be60f48729074e1be46f38e231b823674315839905e22e9a37cc5430a8a1be46c48db105e218ac5e4850317991cde39b87999a1e345c37c8cfa8e6f1cbc39085430a8a152412088330d9e168c39b867d1afe05ec2bc813f019e10943cc8e0d1c5a3a141e9932c8f331e6437c8e451cfe10bc73647999c46113c70a4241809209043cc48338de619e437b47378e6e0a8c379925f0ded1cde3cc86790b4619f42b9865309b2012439b81ef0e5e050400a916a8f331bcc37bceaf1d461be471846f38f321bcc37b8e2c8f333a7c37a8e2289bf10fc01984bf0e661c8431a879909be3a7c3158c208f3315146448bcb18c1137e3cc862b1a2e34f45eb84de8f33150c2808c8c89bf39d426f8e92887f34fc6a2803319ca15142a491cb087a34da07ec62901f6279a019c033087e3464229844d1c7900ce21f84bf0066162c68c8e4c806712fc21f8d45006235e462c8e9314c6371c3bb80bb0a8a152421285f50ad23464726803301fa1f541f784ab1a4e3aba07ec21b01fa0afc954432185e20c823bbc5470a9216c42d78d6c872f006c09d40fd87c61e9c40f91f10c9619041cb8ded1a863aba061c055140500c621f80311a32030c74f84511c99030e22984551c8900c625f8da70f3220cc3ce877705aa00c42c685430a8a1524213852f0a5a109404e81a30dde17d406180fd1b463a1221fc43f1a5636ec73a87290e4229943848be91ae936ee25f858d1b4e1e5c3b282770c5611046ac85d09b6f047409d4da78062163416a82770459367e2d28a3e93cf151c2a289e687e7117c1f94d2b9a56369c73a8d790092367c6ba4da79a5611046b380491b3e114c71c4d9f8b4a48fa6c3c0bb03e6151c0f085451cd2042c07e89e69af716c402a82710491279e4f189e7090e27926bac43b1c9935c62c6919a9adb398c91d8da49ac316c42d78d479a9a48ec6b14d2b9a5610fa691c5470a9216c42d78d23247634ca4ecc45f01f6276221fcd47087e35826b2c17d242935862258e689ab3151c2a485b10b5e364c91d8e549aa3151c2a485b10b5e353e6c6923b1c69352e2a385491b5248ec7334cc98a8e15146644d479cda110474f4d438ca6350608e833e865316641944d3d8a8a15248e54d39908e20925f4d3370a8607840f4854524ba2fa269ac65319290fce02c85b307e529863208a61232134b624e9211002a15cc36449d98a8e15142a489d7090e2762689c15f0ecd1e363fe878c8ecf1a6490a44bf897e39c4753876708723922030c0610d911d9e39487210a8615143b38d2d1a2534c639487210a861514696c7090a59344e6898e8f0ece3aac75384bf1ce21ca439085451d361c1c2538c7f89be1bcc63f4d138a8a151c24e92110ad6487a3b3c4bf1ce23a9c22093371a2507163b387da835302ec0f081e90a8a04a40d481c509be12a455e4d2b817632162a181e103d215145f44c598a8e15142a48427084a006c2bc84a2897f15142a484bf2396344a5e5c30917952f1662c8c8506122f12693c2eb14bd29962a185450a59298e2a28549016e181421649878ca60cfa25fcea708a63464724446381f6261a230c4bf097a118c23091ae94a729945314a4f8a8a15245298487149d349607d845f12f9299623b8a649a3b4cdc3844d198a8a15242138425001615a491f4d1588fa295a38ac7150aa5039e07280e70ebd) (ReplayFast.packedGroup 6 0x9f422f936b0c8a1f843ce40e59c0e335c0148e5280a7070c1eb40518e42150c2a3872f24362b02018c4a30abe00c42c58381009a161491f40318b92128c2af82410062014402984c301ca0e02261c2411b2204a45dd87210a86151c39785451cb2338c2b08a03243605a426d8a510d9e2fc4400848714a6293a029c4a30abe367c1c083dd00622eec43087d70eca013c2a1854700a6136c34c828323ed014e2e484a30abe0904029860880a31724251855f048200c45dd813110020f8c0288d4b0b46130c2bb8009009a1b241c0857310c21f5c3b285630cf515de251855f0b9209040288d4b0b46130c098880107c600c45dd8029247e0e0443087df0fae1dd43b28563242a057c11f867b04ba15cc5e3456380622eec02786990d8a47dc1428a02898704c440084ad0ac5014609888010b92128c2af8241095e04c4400803117760a0c02841318a8e1514696405187ce130c2e484a30abe09040298031177600a45d2853907c615dc34c869b242a057c200838110c21f543ef87f50efa1dd424784910262062c028457780622eec02785d3105a1f74430856388020e022afc5470a92351a251c0311776013c251855d805616343d582d7105e1e7c6b844a38a8e15246b6441d8bea17dc2708d928703151c2a48d4e83f704740a14053822a044c25188010cba014a030c15f01cd00c62038e59080e386431787210b921ccc31d8d91070201842b8804f01fa358c2c6803104ee0b4c41984e11caa10741ea803503f510761f082170a8e15142a48bd71002302c60b8c1904561074246931083f7013c0fd40318b9200c2251c5470a8a044408a84a310010e0603085751a96130c20383808987151c2a286410c8620048ea8052870315746b182171b22017c6a5858900c215dc2ba85730ae2013c2e4855f070200cc1ea8277106600f466484e1100239541f1881f0bf636e40568023023a130c02943818aba358c01a83808abf1e542c48277045e00e42af455d9b2201842b3828923e901860308d910aba358c14492708abb01842ae855f881a38d22aec5c90aba00c4419455d80c215142a491cb1caa10bc72c44c3843a298c72a83e11c320b4c1158795103e17dc731428d851a49c21c0c04f1cb207ee2c68277068e4a9411740fd85124cd2029c5470a920e02028c07d00f207ec02980510f1a130a073c5430a8e1b1426d404f8b5e16c42a185470b92039c0278d51081a2eec07e803304820f5441986f702fa09f401584db0eee1a645d140fd8b5e16c407e8d4b0b52013c6a884011b22039c5d285ad0b5615742af85470a72151401485630dee0d343ca879d0f36043c3fa877b106e1754305880127061272305c115095e123c09984910cd619b40a5869d0da64a5a2b1c04f1b3e354207ec04f1aa216bc2d880e70aba1b145f89343242a20045dd815f080204540148d9101fa04cc3bc879b069a1bdc2b0c28723d10d3613e822e81fb013c6a8934301f9013e2d785b10c16013c072c4b7095a352c5f88800809f182c01b85af0b62039c5d285ad0aba157c2b085630b52151c29c8549069a352c36283ef0faa1f7c3fa877d0de248ec3648407009e2eec65a8d8119ea200408a8491091e2c3409a875f0316052c261816518c203943c646f18c1600dc2ae80e70b5e16c41a68d4b0d8a0fbc3ef879f0faa043c2af85a91b22175465a8dd70ca60cf458380150b9a096411782870ded17561a183531bae044c196434d8c1600dc2ea86f70b5e16c407385ad0b5615742af85a9248e1a742e6834d1b221b242038843009e2eec07f845c869b00dc1f787db106e19b49238369174a151c29c854924760a1c37888250f6e2f246eb834d06a62be25e4c03707de1f540878113065a4c1c58646f18a92151c91d86f11c312e962a38549193e48ec64d45d58aba157c2ea460b8b5e16c4073855d0abe172412083d50dee2f5c28180391002352c25585d5a48e0fbc2e692928707070429743819bae48ec6c040e78b6216bc501855d070633d40738bbb0baa0e040948169243620043058d51145a03f620080fc8c170454256860a9003151c2a48d9b247639721c0c5d50b6216bc50180e717760a141c1855d0e521c842e4803304820f5441986f7174a04743f280430056057c1a18143045e07043cd87bd07021a6438686788bab16c42d78a0301ce2eec14285c91a961a842ea8033048220cc37b802b17461dda2eac7210e5e172436780e702cf150c2a381292436136a073c3830b5e2f2469185b1140610346a88cf50b5e101c72e8bcb0baa045464f85ad0aba157c2b085630a720fbc58687d50fbe059c0b187f50efa124424781350986062c400878f01ce31862a48c02979716bc2d884ad095e35449a18d4a979305ec5d245d5806e10346a843838b6216bc50185a903de1cbc1b18bc91a4617546c88383006a00a437b8c5b198d0e0e2d885af14062f2469185d51b2207bc39783630b520e0c37b8bcb18b70a249094bcb8b6216bc5018bc91a462eec0b48bcb0baa1c8439785c9242a1b3c51680fd8b5e2fc472e85b117761ccc0f9872103c217242568d51266e396468181070eee18cc07e45d58b6215742d485470a8a152491d86c9080e36046578401002a044c0b48d51161a12b424e8d9a87072f2469185b10b5e280c2ae85a90a8e152413d822f0f3a1dcc1c1923b080e)))) (q (q (q (ReplayFast.packedGroup 6 0x1984003804f0b923434019802f00c20fbc3ea87df0fae1d843ba879f0eca091c15085d30ba21d146d38d6f01fa334c02b8e5707ea4c5497f87f910890a865f882a104ee35ba150c0fd0506334a123c5c9006600bc018858b00c20fbc3ef879f0eea001c123827b050a35bc07e8cd2848f00bc7298cd3045e03f46b740038062000c12380370b1601841f787d70eca2fc4003804f0542334c07e8d6f068e39ea150c58b07de1f5c3b287df0eea1f543b0828308f639ea123c58b0b9209041ea8bd70a063a4c6b78e05007209ec9b9400380621724001824705960f542818d791c1a09ec15042cb848e000c16582771af10b2e2c5803700c20fbc3ef879f045e35e2150c58b0a86151c2e483d51af200e411787e30f3a1a643b984db02be05ec72b8cdc848f000c018858b000e17241208061006e0fbc3ef8775008a039c2d180fd047e097466e8e531c19039e2d18287047d000e2e480030a060f5408a85c90a060f5401b858b00c20fbc3ef877d0d8a150c2a387630265000e001828101cb001c1418277197603f46ab40038b16013c2e480030482018416540038062162c02785c90006039416583d481cb162c12980e7089e0392073c58b07de1f5c3b283c51ad5000e01885c900c212941ea800301cb00b401c8cab1ae605ec0e0813e800712942c583df009e151407280e70ec2091c40f800307ea121c48342478a8e1514244848b1825039e2a185450f2a08bc1c18d7281cb162c2fa85f709c24dcc6b3400780620f7c02781ef0e5e1724003803304820f546768d4d17ae085c2c68d9b01ce091c2818d8506ca09ec3f28d810c960a846c680e5045e36943ca841d103d0a862e4800707aa00cc6768bd71b36039c99b82479b52129c6988d9c81cf172400383d5006633b40738da917ae366c39487210a8a34f46988d931b3a36943838c7e81cf172400383d5048235342c685031b0a09ec0738d8d01ca4632073c5c9000e09046a683d50a06361413d87330e424d0c6cb86331b4a0a843148b2a800f018407380071b1a162c58682471b52018401880071b1a1724072858b07de1f5c3b281ef0e5e057c90a86990d8a4d246c2836506e22f72123c061000e36342e480e50b160fbc3ed8837048e366c0738641161a344c3354007848e366c07380610062107c9a18caf1b2e00a468c8d93000e161c6d2400780ae0f7c02785470a8a152422f894718da31bc322848d0fce1ebc00384211041107e1238d9b00c200c41ef804f0a9236a42c486411b2e34646c9845f128e1034657841f0c8a17d4128441f805200c402b82471b3619042c480e700c20f7c02785450a92251c3228c6f0fce1ebc0038821013a10842168d92848f0184094803103de151c39785450a9217241f5848523aa0d9c1238d8d081a365c5f89211093a01442bc801b06d210b46c9845f18da30cc343814d249e1302123c54701ce01842a185c90b1603945f892111b5218fc9238b0d0d321d8a073c5470a8a04540898d9b15fe3602072c037007209046a64061848e128c01a858d00c200c42a18547083e0394661827d069a1e7407387730d8a1d8c72b40e597e200d42c685430a8e12b466980e504fa0d34362879d09b61dcc8d0441f848e2fc425180350b1a00c402785430a8e152420f84ad0302381413d822f0fc61e5c34c876509b6174404c8e7b0abf11f42398b20883f091c25180350b1a01840c08df704f608bc3cb8765009e174420bce3d0c5239320c0c5430a8e1b140c084da848f128c01a80610062013c2a385450a92105c6c68e51095e39041f591d5093a48446e98111003615cc31f8579085a38e420f8cc30abe1e641a18277048d157e72887210e5e17243678cd11bed105e25180350b1a085c030812900620f7c02785430a8e15142a484b71a9236a41f591d5093a48446f88111003600542b9863f0af210b473c8417065a0d0c12c825d0fc61a6426d841f0132338220fc58d042e0f7c02b834d0f2a1d843af881f083e191220bc7b3082e1592251c0610b92128c2af85631abe12dc6be45638252151c2a285630b5612dc6a485771b5116ae2a385451b1a39042bbc287093a4ce49084563825207bc2a3872f0a8a15dc6c685631c8115de09481ef0a8e1cbc2a284b71a9236a42b1c3eb23aa484402883630ae6316a2afc4a300c200c45f88e411ade366c2c580370abe03f4072ce050252334c90d80e48abf2fc42d18287047e011474984c388a63272251c061006212b42578d5f1b1a39442d180fd01ce0a1c1c0823f0ae60f5e004825681cf039c2c38e4c8703168c64a40e7998600a4094921b1bee039690a828502d21a64901406180c215ac90885a11a620f5a030cd7f0062151c2a28a3f00c23b04072921f093903960728cd3095e2fa467040e582523ac468c81f303c203946748d671ade041c4ec8d6a81cb163413e80e51cae1dbc3cb834c81cb09f42c6804f02be08bc3cb87650ece174a030c38107ae01842548d6f19a639ec13e802b00ae039403c815f02d2039c70240e58eda1d84322845f1a3239aa030c3d7009e35cc66b8e7f0b1a09f401580610eda1dd43b0882f0c8a11cc2e8406199ae015c072806100f10f5e1eb8ea3095e3a2a1ebc4b509523a5a1c0c5470a8a15245f8849d2422006c2bc842d07ae12d46be8ce11cf20e0474443d79ae6335c73f8e6d0703) (ReplayFast.packedGroup 6 0x1ebe2b384451e0e49c4823469d8d3a2b7a196c3410c5e1c9c38f85a30e120cb43d58b60865b18bc11c85a30b4a161487090fb1f6a00dc25b832d07de41343eb85b104d64df21a0c7270e3e168c38485a5068218ac3d782db15a62e2436b826b0dea1bdc82b845323ca3d2a3d7c3410c561c9c38f85a30e120f1c16e869d04d6412438391e51ea51a763078b3a878f18ac5b043418e4e1c7c2d18709078e43bc1a083110f550d063d5831515f50cb62d290e104723ed401b85850b4643ec25b83ef0fb620dc3ea810f1c56389c30982430dee0d04849864302260cb21e3d0ef15a60a0c2e483c7233e3bca1e3c7270e3e168c3848ad30e0e1bdc1a083c6865b469c197832d0cda1a743428bc90daa1eea3c8c26b05061e447f946f78ad615a439387070dee0e9c1a9812306791eae61083b917f91e663cc82db05b23cfa3cccf3905ba4032383c5690ace1c1a3c9cb1d077a29ca11cc04904711e462b392711dbd1e361068104805f044c017477b80aa1f543ef87d70f621dd43b287908eef4b3432347678ece0b6c16c8f808ecf3d8c16e90ee8e0f095c00982b88def1c9c378c3a3074a02cc15c43c7878e18ac36bcb8916de0ebc5bb43c7a13e422c1cc8b6f0c560c6c737909e868315ac2b38353078e00541a046c98d920b6c161908a8d9343bc16390788d3712bc530468d8e4e4bca33bc57f22cd19ae39e87c48c8f161c3d5447988f24b8a322c58b0fc5182e0ff93168c131d0496f434d8b1a0d322fdc035045d17562c592548b5b03a495645ab831a4a322a8c53b0aa115de3a386c6883b056420e4565805635c22b1d3371a61092e138824a892f1a3424b420f841e4bda1eec3dd10c1158610b883a8abb1d3c3e94539852e473a231c03f08c5118609484608a0703bc8d544e58a8a45e2003c0071b4113860ec81e5021512f602391e681cf12bc07344a3a00209cc1408edc891b13ac215448ba2e2050a244c5b50b6e1ce2241c29b0b3e0a8a23dc5272595118e14b91d0883f065427b406580ca07d220ec24d06c9106e13f900087eb083407681f4878b16c412443838a9203bc0fa4347913622742c142df85be113c21c90e885bf437421e90d685972a6c5fa82bb825a28a2150c3ad15410a161d68a9e84f7181405b85290855091e31d829f0c3a096a0d4c6210b05059605a84ef0855058605682ba826b07f494e413386de0db453440e7806a2982030ce7914c6372a017c6430659000e0018061005e3932072c6530ced00be00180611c7a000c03085450a921724017803319fe10cc8e58e38805f000c07280611abe00c4017803505ae1e4a030c0e5005e00c439987210a8615242e480e700ae04d4030802902c2161c3198133078a18a44168c7319021dcc23c80768267013c0994161826a039c2d0934301ca00bc5f88e8500c200c40f981e11d82041c0b0845f1a321ccc39085430b92341c73580fb13c211dc31d8d8682c3013c2a185490c8a31c44ea876101f6120c4148ce90b1a174209ac5c9083504ce2ae8d6a81cf172420d8bf12686334c2d0923f008e328c5f48d1919ae06a466540e597e2001c0f9854303c215242e482410252018407293430ac2486c67180e70266334c667810d0c5e279c6398479190104ce2e4824102d2381470081f303c2043431780ff13cd039e0f981e114b60434523831f12fd03962e4824100c200bc0018bf1000e00c4720811501fa330c01480e51bee05a472987710ef204ca072c24101ce0a1c0228cff025207840f48e150386069c53a402f8006001c01780e501fa0a0c66140e584ba47a205fca97157d00be001802f017e17241ea850301c902fe0018061017e09dc99b8d5e817f02fc2c6827d006a2fc409a93431c82385467f811505bd04d66698115059502fe0f081e90252070c0f98d5f1ab633a49a181a71956041c2318d6a805f09ec1428d5f268632aa001c5c90b16000c1238161017e09ec09a8d5b19d200cc01781a700c204548f04135850a162c00385c90482018401b8115026902fe0b082470006162c00385c902ca09040308037022a02fc09ac3ef0fbe1df407e8cbf026a328a0b2c247000600c42c585c902ca00cc6748d1700724dca0b2c58b00c200dc08a83ef0fbe1df43cf822f054102fe01680310b16018405f8e5282c3091c2e481650a060f5408a80610d8a05842c5825d0c120e52165ccbf05be328a150cce9026a356a0b2c161000e05946ab80fd050632ea0b2c27702c3000c2c585c902c200e40b28cf7006601841f787df0f3e369a0b2c1610072162c2e4850307aa01848c64161800600c42c580070b920584674824101fa018401b8ca307de1f7c3eb87750eca0a820b0c0070b9200cc03081611aae059407e8cba826b069c09a4165809e162c2e48033005e0fbc3eb87650ba61a64094806f243648520b0c031009e162c2e48033005e01841f787d70eca174c2e887450fbe1dd43ea87f50ec2091c08a86610a720b2c64b81811956015c3228e5707ea117430a816102ca12f497f80e1108a21343c7882309ca191c24842cb8062013c2c585c9006600bc03083ef0fae1d942e985d10fbe1dd43ea8247022a198400383df01fa0a1c1508c9105961d142a385390a922c7c5928615097a34e497f42cb8fea191c24886d71186207a150c04f0ba61a646588e56848f000c018858b17e2)) (q (ReplayFast.packedGroup 6 0x2bea5a6c6f3057202c40824ae195c22de41808b4c96932d241808b74999309dc12f8ef0998f2d541bd8a12995f19945ac4a11998e0c0465749fd93fa0c0450848418bc618da38bc73d0a2e081443187171081331e56e847115b132d69389240995f2d142388b48994b2b743048ada98270a0c13482751fe125ee39e86651825217606083bd025a21724a3d177128d1826102866b0cca1c5c304497792ee0bec4bd4c9f85fa2e3a4d8c12d0361268e29492688f071e0c353485d8c1e148c0d8885d0e01267e3a38554861f0c3c64f899f061a0be44d8499f93460c044cf4c9f861e262c4c682fb13250c3e64f830f06320c0c5a14c9fa6760c4c17e8aea993705741b34bcb812a2f2a64bc14d09813256551812d181d324e53f8c91825a2d62644d1c724c531fe3a0851324c530f61bd836d187931be106838298db46740b64c618a360eec2ae483986de20e2627cc4f050609dc76c4c5b89fa1c2a627d02904ea3c8a61bc74b0aa91ee63dc93189867285c508830914311cde39b82ff062a287a39bca4b05f6288a0b0c1610366073c04b881f05820b5c16985690e6e04221cfc39f03e918c63a586310aa9304e28e8700979703bc9254bc98056337a5e3c12303e92eee1848b48974b067c0cb84a0974715a42b38624964b05741b24b238e8a1b1a590c039045d20a616b82c120f91cde379907c865b1c9c38f870c839f0b24196873716ed06ce1888828836306c40e781b295af07540d64ad5862a0c5c4e84ad1832e19fa164c2c9062a0c5c17f89b0904b20943d54ac1a1a6431c31590c4953f2c8c2388b32952f0df45254a4f949e3c141358ee2949f0a0c1349042942b09fc1338ed2928f285452747918f22405c2238f3e86230c444a34a6198c611c462748339066408c80b84372061251e4a38b1905f62bca529c06b04ad2946769826b1db9293e7fc82c51e7d28fe2d88d7b0e231c442e84a1585ba0b1c79b47c98e92080c3e449dd93ba11c44f449e7a0560b1c7fb49e197fa20ec60d49d998aa157464049ab9496157453349a98296052461b49a18d0a19aa4bfcc6305f62f32164c2c9139e0bec4da4947861a0be45d949078c56443a461c2cb027e226e44d862f0c5a3f9a44dcfd90c563f5a3d7c4710f5d1f6e3ed862d11351f6e3ed9032913b135c26a8390913718ac814486180ae11723e4d3070f920f6a426c36f14291f8610a85690ace1f82422c3db1a161f323d7c2030f5d20ee10487ae827745c409d482183d604123f0c10d01de18922aed237236215723d7c74f24ca15723b3d20100ed1bde18f89aa865b0cb4185830913450cb65a1831f133d08de1418ef282c30cb40b086f681330264152416182c2166c2d1900b05b62d840b0859b0b4618b481441618e4e1c7c3848161046e0b6c3d7876717121bd43f047678e4e1c7c3848161046e208437a876690731a1435548339066404c21e900e906710e422790208ecf0b6c393871f0e121d9a410c7af0fc317a481a47af85b620e416d860d0f5d08de0b0823720151ebe571831b16f508de2ce87ae82c31c9c38f87090b3e20cc11b87e105b60b1c83d82dd02c23d9a3f0c7270e3e1c243f047678ece2dea3f0cb6110420c243068b4e82c315a43f081609067167c41982dd05b647947b34833907621144198ade908b0c6c3068ae29087419c1348f2e90772ddc410c60d16f51bde19688210dee20ec2f49032907715a42cf881f05b20b0c7c386f3211d1bde19688210ad220a4161883b0dee1e6241dc2d90b3e47947c34829905220e656f8b7710670c045a5482990520c6c1848ad08c63205c41c863090532b5c1828b42904343e42cf900c865b0cb41e3c3c70c561eae5fe82fb17291cde4d4830716950cb62b4881f0e6e207c196871f0e4e1c2441087ab104b0c5417f8b8e86230c5417f831115d520862e4872d0e3e1b3c87d90a90d42208463482fb17a5208618a82ff1769207e5b087d796aa1d9e1848b3c8e0f2b5c57183af15a90cb62b48707078e0b6c163832d0f321bcc7fa432d8e0e0cb41e385690e4e169411b87670fad1f4e7b084391ebd1d9e16d82dd0fa61d9c2228f5e8faf0b1c16d82dd0ad21f5c222881e8faf41d40b08f5e8f2311142268f3a8e0f15a43c887070e6f168c39b900c8e0f1e4419685c90ad21c9c38f87090e0e40343cc85a705863fe43eb81608e0f0a1c14988210e0d1a7634e90e09043169412e872710421eac317831705fe443c79286d720bd208611b85a50ad2438487784470fa63da2383c569103e0a4c2d2825d06d215a431787ab21c24604786870701fe41f417886d6903f1b240b087668fcf4e0c19e4791865a1e445b087db8c5e40aa3ebc727008e1f4a3c8c2370b460a4c3c88b610c5e1f5c39387da8fc707640f281048fc315a439387d28fb715a479287d31f02042407c89a08faf1c9c38f87090f651f4e37987ba8f8b048419e47bb874e4bd40cd80d88f672d8c6528b528f2343bc3178b608e0f05848fc869d9ed210ec875432d865a1e44315869d04d62d8416d82c71fda1c1c7fa469d8e4e1c7c34e8adf0e120b6c2d087afa00a11148044791865a1e44196900d0ad22b4c39bc79905861bde3798ff88daf00b402a8d7b0e6e01da1a0c20d03850cb6393871f0b4a168c38483410c5e0cb434e826b050611143d782db17121b5c37a86f720ad) (ReplayFast.packedGroup 6 0x1d241bd81f9076e0f6c3e787890f9a4ca427e8525031604b45df80c123d91f361bd874910d22f023d1c37b02d60edc3d14717914a229c916420f82d6083c93c8cd48d53076c6ac420f8e2e186c42e861f13fa05ac38f8a13041e080c1bd8ce50f9a211c31b85c919da1aa2107cbab17622a2c10a860f041e4bbc2128baf082a421c16190ea942705ac5c7837b0772145c2ae485d82d61c5c42e92791a05217639e866510b925de4bb82fd0626287a4fec16b13fa284c1898b8e942726b44fec16b05f634b24dbc9fd136e0c4c5da49fd85fa0bec4e849cb81de025c0864247812e17bc1238108934b1cd439982b9015a03ac0fa8105028e4af2488c51923b5182e28d8c890c1523563138825904a05aa434c3b7025a147c0c54805900a0b6c1619072900b41ac16390a88faf0b1c7fa466ba2ea3d4a304c5191419128e44b83751221124e2f6863682d7207c0b5839b8bd618da123d1e319c505ae12384d702d5091e1238b06864b088410f829a848f207c12392791691091e0b5881f0c12187430d816109462d546cc88d3167a23541cd820906022b4c3eb8b510d0a091c1b7866b16c5091e5a881610c3618741cd8b3d0e8e187c12385110a9a0c944088b5b0fde124c68547d78126082c39a87330e5a054c1c28363241a107419a813910d2316a3c1c0931a9a17bc15244a38e8e05ac40f86090c3a186c0b0872d0e862d546cc839b14fe08440498515146e205442384a306d20dbc5a881532506060c19a8eb30211128e53f87470e4e1c7c630855d16c62d4c5a8868509451d0e5aa8b3d06022b4a304d279142505ae0b587d71432285c93c89fc8aab07f41dd874313961c4a0b5c16b0fae18220b5ccaf0aaa05ac40f8d9902c24ca42958679170649e41ca90c921aa11142268433216e3d7493090be8de315cc2bc862483ab15042d586d91009062e0fc878307b505ae53f8c93027e331c3788555103e187c30d816b072236649948525084a3e8c5ab841516b905ae66386f10aaa207c0b0816b03f2324c99484fd0a4a2d543a48b5307b62d743e7818b25a905ae0fc8c93103e05844d28b550e922d4c1ed87cd0f9e1e043c4816b03aa147c0d646f1903e187430d81610e4e1bc2509ccf115b526965b98b47060e2692378ccc7027e324c33c8b831f6e3eac3d986f1072128460968203077614843a187838f9a1f3c3c0878915ad155650987d70aaa18265c3927915c115562aa8b5e848f187c0b0871f142217bc04b865f048d1556304855516aa207c30f81610f062b8c32884e5194a08144cf88110fde342c59e4ca5a4f22842571c6090aaa207c30f8747040a1c9c38f8f930e1613f493188110fde2cf45ab84711a151e0e30e861b0735124e24984e4807f473406d803f021115563048cc715c61d1c10287270e3e324c5a881490d0a05ac3c187810cc220542aa4b53994a29fc1d68b52994b187430d87270de12d6639a87270e661cb4916918f0446089469f4ae38fae05845aa8b610c3a186c3938ae30de31bc41cd4ae396b229fc8288b528f4714642ae46098c122d7a38bd27915c51c1e1b1836102b2095a378c3330de1182638b86ad0fae2d8430d8d990e4e0e4433c8b830e0e0834977927925ea1822383c13f19263eaa304c20515c6182438387a319e11826652860919e333c45b947a38cca144c2a88815108e1aa42e486368e2f1f5c5b0861b1b3205843938cc717061e8c5b187171a9e1eca3d1cb830cf2331c3a387a3027e324c3d98fab072a025c2f7810923c61bcc14f83530745356e0f5810c9ab307ac0854d5188e22d5a69fcd3f06cd353e30d872703264bd41d2822305720ccc00f922c9a9b478c954928496e3096c1514b45968a2dc26a3c57b0c4934fe0f183a8995f057c66344a389461a9a5c1ccaf16c52a162de84108f4734fc5c187a3150934fe3048b58968b0c245a24d39844208941b04c918bfe1bca56bcad702d52016402885e98b74c740fa4c37812e0a925b4cb4706122dca3d1c2051922121428a8a3703aa48ca0d4c62303510c9610483248aab316c93143258e9e0dbc2aa832510291c4e39e86650d4d0f16008801f01b10c9642383250cc24bfa1cdc8d511a6160a1a7c043027904ae342814906f6080c1e48815102220743c087b7108e208c3e8816b02da0d441a7883907b604ac02a839b078a1e8c19747018e4e1c7c3844631986e204c41f874b0c1a145c31886a10e011ab672f8b688cbf478c08444c1844a0fac32e8582864b1a1c0a687270e5a1ff43db8324890b08140969259146d0c9626092db090a0c9432f46a98d5a1c4c35444a38cc21c2220dc41b0945340e68182f905f62c52678c301168d2d265a48adc93cf33c44f34d238e82348a698cb8f1a5b0bf44dd4d2b875e1b5433286fc9a4f03d40fa4d238a2e153268dc0950211058642081609a1b02c415c4ae395c6343417d82f9163934365db830d15ed2b8e5a78ae306022dea3f8c5ab0fe216b2685cb570b5a2d72678c2d719e1341e0968a869a072eb41868aee99f70bec17c8afa99db33b45834cf1a1160b048154ced8cca2e42123c109048e338c0048013041a036266bcced05f2335a676cbb1061a2bc2672c3b906f61d0a671c10d01da091a66fccdf061a0be450f4cdf93fe0bec5024cd785f62c5a66accd5061a0be45da4cd595ea0bec58d4cd186f6))) (q (q (ReplayFast.packedGroup 6 0x1f24067886724f21cb41738235050e183c662889b00da1bc42bb8995059501b6311862101de2b6c036897b13411f261728ae106a60a7a3dcc30917a115de393871f07021c2224bc4970c5e18ac79244979e4618b4796423d82560424063823d0516125c56682e6892f49e4202897b047a0a3c11087af10ce042409587270e3e1cb42bb8783002a125c38492070a37194c19e44978e5a04ac0848867047a08841479279080a25ec2bb828b0486031c06787af0bd21c7c39a87330e4e12242e48151092e146a2bbc41d06c60cc4943451b848604ac08480cf14661e0c076810d042a1ee44d589e70f922ff42bb855d1552146c61f47b994661554853449792f604ac04587270e5a0b9c1d285ff0c4a22442608583139613244fe8215154626545148497164621a423e87b892f70fa44bd883b81de11a224bcc2b169211f4863423d8256042406787af10ce101420585e90e3e1cd43998727091249e40a8872d168e28dc10f829505ca0d941d38a33092e08f441d8ae30c5a2d445a9c97f17f92d4621990a495c742d421790bc892f04ac07789cb08d208541f492870352125c26d49e793ce31a24cac309132928de095871f0e6a1ccc393848924f22b8c51b4b4d8e8e1d246314ab988e62ae2422c74910892d263068c30968f03b40364ae3853604ac0848867080a17a438f87350e661c9c24481510e5a1884077846900da0fa41c889a106cd2b8639383a515992b6e2de83e70c420fec4d04a8597fa2a145834ad780ae28f601591a4944b2b5c5128a3d06de292a56bcc3d1a4108a601591a304512b160338782949b25fc5264a138a32140456249e790d2279c6308c8e93f7082456b47c998c61f2461c49ab942627ec4d54ad783fe08144fa4aa395462ff41dd8c20959b17fc15e49a5934a2aca549c941053d2a3e10680cf020920860ed8820944b28945354a4d98d62ad41da8c4493cf279c55b4a25949a0c245124a6194c228a2542c37b14c328c41848a1c94433f247ec84391f75284e5338a49061228824fec41d0ced22465198891083a4b5a448c903160e0dec44849a1844a160c19a928690cf076c6ad4631949207e4559460f87220a1c1b34477846a169a174c223043e0ba21ecc2eb074a0af20bac11d02e905465e584d724f2054418683d925da0c245e7847717790f665e584d724f2054418683d910b9155631690a887b32f2c38f84d724f204ac0848151061a084408680ed0e5a0334063897b0e6a1ccc393860f091218942be81eb263a219c2f486f10cf61c2423e820917c23084607836f13410c36530847d08e631320a8d279179625ec378812b0212031c475871f09ae033410887350e4e1ccc3968151091217a42058625021a15f42ff81eb01da4c744338555160e1c7c09587270c260c3441d836f07b20f4c33d870917ca21743188be090cf0e14941833110ce48c22aad279179625ec0958109019a08440a8810d0e3e1cd43998727091218942be931d03d607942ff80c711d6135c06785552462047c27d852f17f62fcc98d8bf88aab04ac186c29505cd0546583812b021249e418687350e662f2c37884d10e3e135c3938a8f04221cb40678a1302a227f41b4871f0e4e0e043848554861b0c34583460f9796084408680ed0c1e367c54288a4861b1c7c26b8bcb0de21cd43938733061a2a3e14f920f146f18942ff82e6861b084439680cf142605444fe83690e3e1c9c1c08709061a2fea509c38502a64a0c0c1811d1d6527f60c182a30f06005475949e795260c2456647b998d2319462e8ab7185e1d2c0ff87b8934b2b241848a8e82eb05d498e483ba18e42b4412c43921750c365fa8a9b180220945ec41758afe0cf20a8c15102ea0c322aac5550612265441d885c932b2a1c1dd8b988aab305c6078aa318421a0c2aa497f95460eb45f7497b8aea351a307c7350e4e1ccc38f860e8f071cd439387330e3e1e0a475c5fd085123560ff8a9a90d3322c6328309179d217660d83091725183e152829f070a1e0a186c85d16e10be605580a903e9091e23f8471132904ae123830f025602540b582f905f60c340958211048e183c0d98cd70c3e186c5768b4d10d211c44f342f98256135c17c460f89ae04aa17cc2470366091c09581611a3647340b58211012a186c5a68bcb13ce335c30782f908e22eaa452c41109a20ffa434c2110c362d340b58161239a19aa3c1d20f04b5091e3c1816b062a0bec1238b948f071e0c5c7485d8b6a16fc1514783848e05ac17f87aa848f27f409581610f0604ac108871f02c20e141234737836a0362095c16b02561cdc095816b24f2337a412c1ff13411ebe0ec8c1e8f4717f48de412b8256209238bc043072e0362307c471162504ae0b5812b24f233ea095c8d513fa05ac0958bd30e2e2a4430787a324d625fa3d1cbc317660dec101820d0a2215442ae881507561e045d392b9032617fc4d2460f825623545e9816b17aa183c5d98203077233943e5883f12f62f0a38bc12b11aa2f4c0b58bc317661d241bd8868841f11c42a7412b960e083c4fe87a302562a1c3e68b92825705ac5c7830d0f46187c0b087af075604ac38b885d2572088c472922c90bb23ac474922c8257184c31f8a8710ba2e4429d82030e921444095926290bb2e2c6a78b8c8f5f0dec2ae87af0a222ee23e6c52b26511e8e0b58b8f0f46) (ReplayFast.packedGroup 6 0x2a4057846a985b1e7c2b242f58b320bd2612c02b01b2034c15f80f72349013602685a522fd308637a858f0c21307e33886730351301e1e8868b0e711e9605b87a4980b1c7c2364c038eb6187c2ad81dd08d90aae00682aa95e7458412d4aeb9fc63f0c21b8fce8cab196432a87388e2316c4388464d8c9e193439c49d18b4619f24dcc3a5024e1bac372849a9333151c2a28549180a301c2438c02893317742f386da8813187c3a9820d24dd01f607784090a0501ee24c84fa800301f4000807a931b26345798999060e2c622e0c5c10e71264e4e889b8931b264c18f83091319264e575830b1325305e0a98182982700d41178bf9a31204ba5c3c9ed06262e1a54fca9f22412de65bc8ad518d12fbe393871b0c692f962ec85e30db52f8e05d82ea8bc317842eb86da8bcb054c1ca45db8bb6179436d4b49800612fa587c599095a04549a249bd981e2fd418f89bc94db29b453d830914e529c61d78a7095632ac462083b518a52aae5398b1d076a2c3a11ecaab04791d063a5874118d528165a48a0497a712dc5d740e78b2e039a3fdc4ff0ff518962ff8624972716645c94b5183822d425a6c74516990d36015834c93471b7c4d14b258d2a2c92529c5c514a510d67b98435088a11342198f6a979f2f3c5e8cbd1088a11347ab4bd19eb2114c8564bcfa18e42d42238f5a979b10cc8554bcb881e18da5e1c5fd084910d65e18435088e441a5e1cf71085e3de25d0c50d0a3231f2546cba1175a0eb45464a9fa2ae12b47f4466f8b2a00dc25b92450cdd157e2af8a9e97830c0418d8bc294d30de45344bbf842a47625dec5bf04a92d265a4830106362f32559c5ff05d528165598b1693ff282c502830913fd2a062c680571435062e096818a93f32a044fc4b77938a2dda5dcc223043e0b9a5dac2f10dad29466098cc914a118962df862495df2bbc58a830916552ebe194859900724a42114c27504512eae3668410973f04542568b0c973b12ac8d34b99a38610bc2228f1c972716442c59032970716342c98599223d2dce217905a96e316fc12b4b6fa05610e480f4b6d84ca4a9a5aec02d234d1b5e13886d696b72d6c25b84ad219d2d6e85b84af215d2d5e5ab8ec91d9a12ac7684b5796ae12dc2568f2896af3c642578f129477098c51d4b518086054217bc00d05ed2bb617d8aec943f0c1450f4b4998c60c145d84ab396660c245784aaf81560362556c621237620ea541ceeb150609c413e8fee950740a4131905c9477015450dc02b234608ba50bc037096e469a4e3c6410cd1197632e89c693f7164480c49f993f22aca318c05700aa4162101c2030c611ab63568a1693f3310c1d88b74908b07f4422484d8d5a213450d485d90ba27e2318c9fb0c610b367c090ef059a422a4e2cb5115060eac557485d86f62172007c00f003a0362099c133138a0dec51d46238946188a3e4cfdd09563efa251c7c906f6128a540cb49155a0eac5404b51876e0eb45b74b49876e0eb45b6420393f6080c0fe89f695572aac1d783bb15592aae62483ad159527e6555836d13f1298604b829a9487034417749c5826630ea488ca4306da3092450c47d25d9188e31188a0846708cc04782a490cb298418f89c490c7081c48845ad8cca144c43144519eee44fc432845508a2441a107c5ad25c2083a488c0bd12212c8e472830712052b8e5f18f5901f23c0a56dd1990695270e11982ee8dff183437f49af938626ba568c50503a92b161528357053d2aa623a8c7695471bc45d1867a94c327141838bd493e702b4173499f840e267a4f0c4c909b501b603689f30c6d26ae4d589d2907f20fc37d406d93a201b24e1c9c3063e2782036c06d1371290623e89ce946f1cd43998ac5249a096a51ad37705cd27ce2f789d113e5284e8fe8c4493e701b42f789b893d3103c14d49c7824a12824bccb0713760dec4bc49c3938630b24e2cc6b06162eda422c68506de21124d7c9c5135e271a4e1c30b1739260e4e183bb1305225e44b8307111d279e3a48745139d27861838b9e935f0c244d749b9937226b24e8d33f063e0c2c5c749b993820c244dd49ab93720c244f749a18f1206c24bdc97b13560c7c4d0497b92f627a24d5cc63060e2f324a1c943135631a41838bd293573cc49044943928627b24d0c30b176125ee4d983091399250e79889d0923f00249a9406d812e01b2449d2a5045521764fa836f13e51f86520836f14691f26251836f1125188e4a1836d123d066e0cd8ad08c1f18b48ac45778e920f6a2aec3e712f508f65598c43076a319a0a8c11f027901b693c815102561c9c11e86230212022c43387af019e031c03682a510160a8c542823505ca0e9c5a990a7215215744758b508abb1cb42ae841d0cee0d8c0d48021067d15763c183fb1b3e1042036c3690256042406380cf24f208f43f087af10ce188c0a887270e5a0e443e4857713c2268411a82870c1e0e9c0369199061a23ac27d885d142615724d0c1090f5e031c1c887c905cd15de393871f0e5a0e9c1738a4d0c1e1c2432985768c4708f493c815102561cb40848867092e033c31182a5158228cc1b18cc5113605a453047e18f5e219c0848735042a1f84265810d07063b040768411132b16f41ff46238c4608f48b28623047a21a2448c2cb113521a6877862b21d9188e095823d02121ebc06381510722)) (q (ReplayFast.packedGroup 6 0x1e1c40187cb0b56139c2bb836f11cd074e56880dd11ee1d544818639060201b446440dd81ba074c58389670e8e20fc4ab89030a2248dc40a884724f218dc46485c906f21aaa0e9c0dd03a6240c28092371022200c2d58ce50db214f43a983cb160e25243fd88e70d0a20720e9c0dd12062c1c3a48ce5129e074c30c88f8903b1d1c91b88151022211c41188390c2634b2103c487192d052634186851229037e1f283e71a2103766c28b0707ce0fac06e895b12da25a447d888b0ff614ec0c680df08fe081c4b1899f0696207448e814909a2227a06ecd891b0222144af818d0db214f44b783cb160e0f9c1f4850108fa153440e881910ee209c309861708de23cc43980dd0ff6081c44b88f50292134444748778d061a1444b830b10ed36264b78d890c2a074c442c8f7061622126c4c96d12d223ec6c3c4710fe136166938d811b0a185430c88fa9b0b25bc0e98ad192d223dc1848902907f0f9c1f586830d0a20fa0e9cad10a0211c40e94ad187962c1c6818ad112b136064b783cb160e25244a78951129a14ec3fd847d09fe1b64473854d0d0a2064413861711e135fe1f483eb09f61d342794d759fb612ac7dd4d73896e3dd40e08fca9ae312ac7c14d6d87d20fac9974d618b1228fa2d7c58b0baa16bc8e24d5d80da119a6a7c3e707d2353a6adc309111d058e1f383eb0d06058a6acc4e10681340e1f383eb0d061a14681495f91f20c2c44349138eb618e2473c3e707d6244c1a5894a90ef0f9c1f5887682c71a140b1489787ce0fac473834b11e91fb61f383eb0d061a143f6486d912e21b241fc95f06962462325c83f1025045e32581169a9f03bc2374b21875e240a3d4c59916410cbe3458360822f045c1cc832f0f5247aa664c19307410f261e683c906fd085e10b85930bee4c441184cc1999233026a6c3d3120508b62cc822c9a8f1b3c69fc7250e1134b62e4863482c724841a58964828f15fc2b6857b0aea0f9c1f5814702c613241a347f18a021fc2693c3e707d220ea624c3e907d63122107c505041d34861f384669a2b0af41754ce587ce0fa46724d11812e1042687c5250f85342e1ac82589a07246c1a5896091070f941f4843490ef21dc1a5888292e71d1c2a6496f9a0625bc3a589729a071d143a3896c99fb0fa44a9896b263625c267dd14d2216205e21c91328fdb22ac1a588b48f870fa41f587c28fd311fc23a894e8e2b4b2c06944658fd21fb43f788170e2a1192293c527032933c63ab86cf0e5a196a676c5eb0821339630f8466832b065496e4ce38a3a14144b5495587ca0fa42284915922a0d2c4aa45d78ace15cc2eb83c099af082c97c4cc987762a62660cd95153116b61d785ac995f3e9c85984ad219532964cb8af1060e2c5a64dd1111fb612b48a44c939d4a114c6884abd8a0214642888abc991f114c21d8e7298ab145c2888b2c97c32bec582830915c92f0617c8d2697672bec4c7830715c9198e2cc866293130edc4c449ef93de0c64635439f86b60e7a5c9cc9514612e1e95d820d03ea042c062917a97072f84518836d17f92de65c18b93202e161c80a4ad58ce219cc2c14907983611fc4e0462d8c5a18bc483462da21a18b488f46f796f22e1c56a86f690d345944344bad96322cec6308a6c939f11347a149b597822eb41828c54909f213c4da83030602273a4dac9b506322eca636c0ef01d610a24f9c9f305dd0ab617286f2800b0e6400282ac98d30bc45a0c3991681094e2cc82529853052c636932294cf03bc30f846a86e70dcc5ec4a5585a61e62374c695193513b6275865c87530ac437483a888571804276842a84930bc4124480995b605da18ec31b063a274a3f9cc29014113a62a392ae83a7105436c818d0b5613a440481d30fe61192431c20d038d05261e681490f1d154e2a98a6708e629522a9c4711a2913a62a992c509d11cfe23f88628dff1cfc37f4be39f5212b485a4bc78cba0d2a426c44b08923dc2245c44509151ab642686ac974f16442c5859522b92e6e223845320552a5e1bc8a9694d729ac1bb8c6895d315c42b485f28e330f440aa8bc70a731a2c1b14441a576070a1e0d22d0c6909261e08248834b00941e783d1034a36cc38c8be3014637445d38539198209a42208e1307322e6c5748345052a37d25d3cbe3014637440d287191b66392c1e787350e46391c31a862b174e0e6470945398a72110622081a505cd14e629c8be3014637440d287191b660f3c14b8e1307322ba229cc02504be09ac29c4be3834a2f8c22045399aba14e472341a5834a392a50cc36d143111061e78e4b191e47e46758cfd088238da647ce4b1b661c641638e13079e2d045a1872b0e460ebc1cc8b4f1ba20a9c38447198e320092245c3ed10d6111c2218f8482df45c401e848b028206dc0b74c8b9cfe322c69e8d0f089a3a7a645ce6d1d3e10cc73f4b7d88fa2df22b2c115095e190424843c38b1a09f42b292a5078531f628384e698b707fc8f9419d833a316a3acc7590eaa19e263bcd2b18c70dbc42c88470e251bae36f870c833f067c37583a498bb076c0e1456f8ade160433a4c5b8332008a629c46708d21cb40f584c8989b079427d4c498dbe13ea621c46708d21c9c9684c41833e4a2261fc6e30dce160a61ec0ef08d90e5e005839698771314275848d0af2126a61cc4cb07fd30c615f80d6985f) (ReplayFast.packedGroup 6 0x3d3c22d82cf035d037658380bd07d60fa41098c4112661d1c482857f0ada0f9433a8d7f126e1b4433280dd2221084e0fe8ce503fa02f42bf856d04260b7c493894d05e614b433d83478dc24182179cb070e8e24142bf856d07ca0bcc33a89530cca1b4c06e911c85e702f449381fd0ea64ac216fc4151211084e4b38415129d07f60a3890c83ab0fa41f5913d085e45220e9c43b222106561f283eb0f0905260ea851d029222e20c6c4d70279058e288850512cd051e481830911c904d6370857f0ada19ec83040bd817a241206ec517085e10e43258d22817b2c1c09a851d02c602f448181471a061cf40a38d2b18c6246a05ecb07017a037409a8163032a149c2bf856d0cea06340e98902831b1474332873d0daa0f941f383e907d61a0c342883f122e063410990ff18a6239a0e9c51d0cca1cf46958859108e1c4c1b784a3123213340e98916832b147439e87ed115631dc481416382c607f41f383eb069604d428e8b070e7a1b5406e83cb05be149c45a853f032a208c30983e707d2119c4588619114d0b7e0fe83e707d60d2c09a851d160e199439e80bd004235fc26d81531206051c695896110b2211c97f836925cd058e0fe8135160e03743f6852702c6340a109c3e90426499c40188532272111437d4213887210bc8a941fd826a147458386650afe15b405e867507ca0fa40fe9141223a10e48ad41fd87d604d458386650afe15b405e867507ca14d444181c1164243d20cac73d10a606520e9c51d0daa0f941f483eb090e31f488b913d100610e442986fa832b34ac48141639206051e36a82090b5904d605e83e707d6051c1a5896501ba22e4583895d029204d44b587fb09ce121c4b888070ffa4c540fe4135817a257406e88b902920f9c1f581470696259429f8135160e058c1e5852705be25c44a9874705e5052627e819519c5051e06e80bd117225740a389710a4e338c05e80dd1172051c4b8852712d62c1c1e5895d026a24840a4895302c616ac40387fd03a5052629e816307ce0fa41f58ce511fe25d41098745104e1ffc1038c5312c9051e05e80dd117204d4583816312ba0f2c1f383e90a761d1c1a3896b09fe1fec4b281471022208c309814908ce254a0a4c4ff0ff625940a3814910210d1e58387470a7602f406e88b9026a058c1e5819505be13f44a982f388e2153440888230c3223fa16fc0bd01ba22e41f483eb0c921c9c69042138c32185c4a98ce512e9074e10381ac8293200c2d541478aa2081426888a2826b0fa41f586d10db219244b540dd828e0ed436a80bd0346052429a81d50afe15b433a8b07003e00440e980dd0426220c069813526521e244ad885b0dfd084e05d888281bb051c1da8b070e7a06244ac81ff0c1602ec06e41d38e7a0f941f483eb0cca45048aa911d0dfa10ec25689a110b506b626589648293074c36a8147920606b40a380bd12ba0754583814903fb135c45141d58a46147c4ae41d3835a2c1c1f383e907d6084c0e987250e5a13ec27981e509fa07540a3846f03fa1382109c3e907d61c6c2ab84f283a70fa41f581d325ba13ec39381d509fa051c6a78b07110607f605d863903fa1cf409a878910b61bf437f866512b507f605e83cb160e058c4a989750a821d1430a885f0f0e04d609a890283a7074c0eac01f0022068c069888283a7079c2a281d309e21ce42ae8bcb0f5d074e0ec855b035b068c05e8537028e0f941f4814385be43ac870843721ed037605e81a30a6e255205ec14301ba1f0c27e8c49030a343c58380bd0176240c3a483ad18b6242a05ec0bd01ba1384624418b83ca49ca05ec0bd02870fac06e84e5115102f606e8c4903ca343c1f383e9017a11a43f4888708e221fa05ec0dd00220fac27280211206050c1d681fd0316007c06e801107d6139406987c309fa31240c28d0f017a221c8b69294817b0f941f580bd1ec9062e06e8c49030a343c583895911021d1c39f8147875a240a06ec1d301ba1d5400f801107ce0fa493581470ab64c9c0ee821301a611a40c588b3116221bc282841508ea44ca0c5c50d031622044a480bd08ea3dfa0c5c903075a1434583857f0ada15ec2ba83db02920d1c6b6889882931d241bd818a828f189c27e80dd24d6074c1f283e9028e23ec4538ce511e216ac406878b120604d405d8434828f189c27e80dd24d6074c1e58b07028e22dc3f68ce5116218643e581d4828f052431384fd01ba074c0c6853d07962c1c481874903fa0eb440e8ce507b60bcc4a585ab0c3203a440681d50f1e1e2c3e88681035a15dc26b814685e71d240c686d90a7a0f2c34184e7101a1f1c3e0882705e60e721edc903075a07f45838749031a0f9c1f5834b099a188c1ed87cf0f121f1c0d685ab025a226240ec9030e920f2c1f383e910fa20ec4a8861903aa1a0c26589628293189c27e81d30db214f41e58b0712b6052467289490b561f1c4798619104e1f2e3a489028c4f13f40e98b0707ce0fa43a2862702921f2c309861508ce25220a4cb0707ce0fac0a447cb87960f9c1f481d5129220ec479830b1101189e583874509fa037493581d30db214f41e583e707d20fac31387ed0f96209c0ea87c71162139c62988b48f970f9c1f486130c2a119c45846278c4e240a3c2cf6d1ae23df2313c62710fa0f9c1f4883b075a07f427e81d3160e220c05d81350f0a))))) (q (q (q (q (ReplayFast.packedGroup 6 0x442c141ff80720bd20fec0ad15c106be2c081ae835b16040d64199807208b203dc19900f507563a7874083a70fb45cc41d1955a30f20d7c68f13f905d61128174835b1a3c33b41958a3e2e820c2c27d150100762df8a36801f02240ea81d3030a003c0ca801d0afa0bf417d887b03fa24f420484291272268c6c3893a830b06b40e8800f030a099447141ad835e06b20eac2250446065491781fe835f003c1128223032a48bc0d7820724d6083c0ea83ab040a102412241d5835e003c0ca820724d6075449e840908e224e2122c93108e22492107c00f032a081c935824511c206bc23e847111c6102446e4207848a083c103826581120c2446d420f840e0bfc0444207835e003c1128223032a48bc00e857d24d6081c1548409041e10a44d182651246082449842a98112087c111893505524b1a107c207001e065493581af044a088c9178089003a15f42048429134609944988925125a083c494426581120eac49e89390fe224ea103c245035e003c1128223032a48bc044801d0afa235c47187cd0812238446e842913461fc41034245835e0614007421381de11aa102c93508fa24c20eac93f08fa24f20d7c205035e0752103cbb911bd08160ea808917720bf446d41fd832a49ac00741d583aa087c111887b07560b9c43841d5844a088c0ca922f10f20224183892283a307440448307061222220e8c08910f60c2c49f41af860e02220c6c7552541003e5dc800f11a60b0c16081d0801f087c11182e711a608941118195245e07f4111821f035e0ec47fa82bf001e06320d7c08905f622ba0cac08903a6065415481af0446075483e4195832a07fe0e981fd81120bec49141d58446087c0e981af01120aa416b8ff4832b065411282230742064c0e982bf001d06560d7819503a506be0ea81d3057e089411183b9077a06bc66488ae83ab074c04482fb1289074e5dc88d283a3022410f822104463fd41788fec835f236c4a283b3124502260448bb911a206b61118829043e088c0d5c7d72019065610f8223031a3ce41628ff4831b0b0416a8f4c81132ee446888ed07560ee4474808911f9062e3a986ea830b033c1744089844a088c917407f802208440c2807f01124a1c5ff41858022042492580ed250d05b61d283a10c061bca0b1c6b10d7a1ce20a6c0af2501052e1638320829316c42c682650ba5051e2b0803517f104f634485c6826b07740f281c681d309c47c840df8a12148428a8c8681bb0ed460040c1909e263205ec4fb09ea1b7c29b407198220eec54e406f965229d458a8c6116590086240847312f900460a38010803f16541f7401181ba04d400f801100de01c406f891d0042030426a8963113e25b40a6820502da1dfc3da9319048a23ea038c01109b204d403788cd117e01c490b813c80e30f3400f801107ce140c46088bb0a8203a401080c109aa231c44688cb02961a1c9808205118a1dfc3c087f90ed62054103818518fe232462488ce80df004426c806f026a007c008802109aa04f40388d27017a254444f891d12c6256c4b689a90d0e081423885110a9e20543db826906a101c60a4889f00e2222a0a4c06f017904f600883e507ce33b44664135802204d43668637121904d61f383eb0696037c4b180c1113e052c06e88cd1206007c00884d512b625b43a78319090a222c45b8d2712a204d409e806f08e2495a09ac01103d604d209ec20d021904d691e801881bf0e6c00840dd921a124c008401f803e037406f8903012e030405e8d5b113d037e00884d9003e21b206ec903003e03044468301111d030626c8010817b00441f283e719d900862678010803f240c1bb8b23117a21d400885f101bd00663458364802302f4583857f004215b41f2801107ce0fa41f5890503fa006467281350cea062c00f8c410a4e24dc493866521fe10bc0ea84d7095a04f47e8401f920a07f400c857f0ada04d433a81490316007c58383e907d614d406080dd088e063489e81631ef506361f483eb095635ca06ec3e507d20fac88191090cca25ac24381ac818304d448281fd003215fc2b6867519ca2c1c1f2842f086603743329122803f007c1f2801107d23adc0609329259610bc0698f6e8317241409a81490afe15b433a81fd0032339405e8b0707ca0fa41f5818b188214b467e80c10cca10bc88e418b926611c44934163895a07047e841358ada15fc33d81fd017a0d1c48040c187ca0fa41f59105227612ac8a04019803224142bf856d026a19ec060413587ca0fa41f59101095644c2060c3e92271006648280bd160e15fc010856d07ca00441f483eb003203046208d0f0a4e19d449b866522224524256818d1fb5030600c81fd19ca2414583857f0ada030433a80dd0cca04d400f801102c64ca438a416387ca0fac29a81c1193504d61f281d3032903764b5841512a5030605e81fd19ca030409a81fc818324bc20a89268033241400c84fd02c61f0c0a44019920a02f458383e907d6084c62089330e8e1534409878701ba139462488ad030a07fc00c843b035606bc5068895095a12dc268892b1a9a074200cc3eb07d2310405e84e5115a07fc62481850dbe2c1c3a3854d10261fac3c388150fee07f4482801920c2198425c812d112a007c2bd82bd003e0044175818b01a500661f583e9188222b400c83e50022236498283c50182) (ReplayFast.packedGroup 6 0x1ccc39085430a8e1524097863b082248ec528829f0abd04be2188c8b0ac6000c202842f1986357c71a805701fe138c1144115800632ac6618039084103ee00184bf0a962d2204ec56b0be501e66b78bd71a3d01d66a58e510b32038a029c0751976000c6ab80791bee014c03c8df7025214fc70884b704ea094a029c129097e014c02840798862322c20584010ac612fc6fd8e0119ee03ec0c240758006355c65d802b0a86151c694807909b6057c04e8df700ea384405384051bf6045413a8e56822b1dbc3cb82750f51038e0158c98814f12fc5a485ad069902762188c8b0816158c0198cf680eb10c46458bd71c0a190401585430a8a12ac00f84cd0b4a1f7c3778a030eea14c402b81c10ada01d203ccd2917ae3814015869900f21b042058e111bee19045ce40798056018625f804f04fa4a9a02cc18309b5001e6708cd30956330a001c5bf000612fc00381f303c214fc92f85ef021a264a001c0070b92090423080530862322c0018be91bed000e0f081ef000e172423081830482014c02c8bf10006367c7204003800609c42e4824102d200c401480790eda1ec412583450486150c2a380610b0e37b409e84da80c304541f18169000609c401880290432013c218854300f21db43b887750f621d7c3bc87bd105e092c6bd80e3025e0f242e9834906de061c351915f1491016600385c90482118402984310afe322a029c1e103de060c001804f17e2150c2a380370b16014c65d8cd304de12b42d584da80a700dc0f081ef0306013c2a18547006209c426d869923ee20b43b987dd00f20f740b484ad1c09001e02c8bf100a60a541208287000e051425f854500c2334c2568999181a2e441788cb314c61054665406197e2162c01b804f0a8a15241ef84ad070215e47498425087239aa02cc05304ba0a541208287000e051425f858b006e0fb4027840900b200c41ef84b70a7a35240309211193a31642bc82ad1cf2029c6e5405984ba0da467084b700b233842c5809d0c86396c6898a1680b3190408a858b006e013c1ef83ef00b22c3450b87d50fbe1fd43be848f232207e461441459b3e0512053c3e10432029c124414580a61ccc1438295000e12fc39081450c6a105c5ca82f10af636d20a2c053052a1062029c0530aa210b40a28241097e10240f081e923d22d240e18cff1c2a069c66140538aa2014a20cccc319fe12fc39981f30e4207840828635082e10622a8c7290e421542216c7290e4210b42a8c045266616f2089c113022a154421c8e9289870b948f2442d885a33742298ca2885b130c68b842d087639d2216c42d00a710242188c8b0e521c842a181e103d21514029442d8a8a15249998381001615e421641a784e2069c53744c3828a09042618145097e013c3bb83dc8437190410d45c18862321464545bf8e421ca42dec7090862299464545af9a5e34dc21c8d448b03165472d45778ae619ea210ccc3234e33820a2c1e10b3e08fc022840903d2070c0f983e9020a00340a2821f03de1cbc366838f06ce108419f8577040a17644c944218862322c39485430a8a15cc32985f320c214c21f4c59f047e002493643df84d6160204ec5470a8a32dc57f8cd280b3016410c8115009e0f7c2a285490baa16bc3ea877b0bea1fd43af83e9013a10842168cca8b4b00ac98791d30b4916b642885a48b571a6496783ee8b4b00ac02a826300f1160e3158b528b031dec1ee457f97d2330a2bdc04505ca45fc2b482ac8aef1ca40f492be81f310c45f48c8a80c303e45da843b00c115d600492d8887f10c421f8c8a827b168c39781ef06ca087c399872903d2194c4e8833d067600341d3917f047e0ac41e282a3080e04f22b6ccf701f638022b0c561006e00b465345619a5e00a46614409881211822aec6cd1b15153e32086430a9e35ba2a8c5470a8a376c57f8e6a8a9f33d46a9454b84861be41388caa8a8300d45b6453f83de07843609215081e060a29ec5470a8a044408a849d1d2d14ee31f86410c8648446f1444b825200ca218c44b086100c602a80570061149e0048cac88ab19043218e4119ea374a218c431089210f473444319cea10c4742444b8a8a15248e5844b08921154684444b9a2e112c7424521867e0d9a28ac2650c7114263a9863889e71494993409b8076026a278c54b1141139e183831915e110262cf8408800b190c2c786f50bf219b441e87a7021e0012272c5a52551123e08a84ad091d13362cc80390956212225cc59b0d860392251d1ad188112662f2836689271ba41c840698b3619f2032c06900c912462f385dd04090ae605b86050571121e179870c890b082c90e81c288d703cc011445b81a203240ab444184ee163401583bf80ae03fc3b383be88130a548ee43eba37a15a493043e9822a12421f3c6df0e110f96055873687b71d5c2f682a51a0218d41e6c72d0e3e1b3a1e5c5bd0b8100460088b86878b004456a43c18022175a1dac011187d0ece00883c0833b00440ce43ab802211021cec01125750d4600885da868f004424c43218022178217dc01125150bd60088c1e85e700445f242e980224b020cdc011033506a600881a885bf00445ac42c580224c72154c011250d0996008922c848b00443d641cd80220732116c0110db5083e008917a829f00440a741578022055a103c0110cfd008e0088022840b)) (q (ReplayFast.packedGroup 6 0xb6c169902314aa0f4c15f808101da0934035806708de407404980a701b1024e108902b08be3144613837514890206007802304b6065c198816c807702b415a86f3001e00ec0498081033605b41598a32827b042c1e98d308207196c164865b05b60b4c6bb8a550216059c00782a50206040404982070fb604f45c1401182160b4c16d834d06520c44008875702ce18d21a6c26704fe4c347f980331dbd0ca615f830e8023042c1e98011062214243c9410b86520b4c16d9002802301941a68010811b0e740034011801e33541e8820d011a032c062820f06be042c08680830021042e08082c5023a305c6688cde811b083400786a902121384085835f010602340e180eb073f0474011434d841a0c4465a85bb0c6d0d26194827304ce09fc1408fed1dae00cc80543299ffa0b5c85442b386620acc01143198c3211e217cc19d09ed0ab638e872d0c7109c61818319171d09be4d98301139903e607c833c84a70ed427c4107820e31e2124c155024d09161db8c0084830774947422f87a2054c003422ba2321034795421988461b9c626846e83f3019c031800683eb11cc5be41f38b2a49520f7c4b71f6a12ac25890f316a243da0f4c01b028107860f081e91fc212c47de41e9894a129c7e241e18f923f920d3c429084e180427b406595f22c1c1b78afa8007000c032409b8006026a0c3c0030795058e00181628277000c09d418180062f020bfc00319ad05be001839e8023000c008416780061ad20a4c00302fd0516001816e827b000c38c413180060be2097c0030ca904a6001864c822b000c57941138006301a083c00307e903ee001848881f3000c32b40a780064be202ec00300b901e6001885680eb000c907406180061ada02cc0030489014e00186ba80a3000c8b8404f80061ce2003c1f50007001c0018445085e39d40038003088e111469e8d168007001c0288699000639ec5f88bd719ea3a2403a8d3a8007014434c8003081e12fc02784071cb2001c0298e8903022d24700826f0c8a47dc6b5882d04821f7425685d480a7014434c8003081e001c2558641142e469c12080391ad501460038003081e12fc2c585430a8e137c69d8763027900ce02f829124d9001e003840d000500c627892f0800f38f40038e3908663932003ce3d1a7a39342268cfe800701440298003006209cc0288059198600cc00182530876001c62c8cca80b30184028803106d210c46458563242a328c205844b243500ce0288059025200cc0288cdd0816330c2228cce80c30144001869900c21b0425f8b4901f632fc2c6814919ba20bc170879f0455018634c805100620da4390872f19c21b3c2058cc300c22f5c67a8ca700eb14ec50b406180a2338466980070c820452019c03300a704bc651405180a600c41b484311916150c2a2852d00c2102c673805080c3014c018800304f200ac1b480790f521e743b98061014e057c72b8074814f1c842a1872f0a92485436785f10bd6157c74440618062000c13c87a90f3620dc12985990a8a150c2188c8b0a5a1bbc02983690e421cbc2a48061096e029c0af92150d321b3c2f885eb0cd2157c31f92111cf5029e3d4879d0ee6166401580e31cae20045eb81311a6501e62a285430862322c29686ef00a600c400182790056151c72884550b2e08bc3ce879b0ee620dc33486990d42136c25f815f080a395c71a40618c821332029c05301f204a421f8061006633fc68b84451a1101862a28053087e03e42a486c11b1e15e4212843480a710c46458be900a501660f081ef00620da40c180030a7e485425f8b4907aa1a64027854080a710c46458bf10062000c13c854303c207a42a280530b3214bc0d181c31a7a16bc0b481131825014e001803106d234bc29f8169014d000e0018cab00620da42188c8b03e607bc0f0854900a6016409481690306018420085631a32358c67481071ace34946b540618d32357c0c384bf0d8235f42a78a1680b3014c34c80031956347c03c8061097e1b042058d7d1abe153c2558b5c80a7000c02c84bf028a347c2058d5f1ad6111c029414580620da40b3405980620da40f785430a8e078402c806180061724094803300a710fc6744031800601840298d5f081600c467481a70065014e018800300c233a46558053028a1a6436686c5006635f42a784b716b90516018800300c233a40298d6503f216446bc40618062014c2188c8b028a01846b28c8483f348540af8447027a34ea030c02b0d321b3403041a7825217020a2c0310862322c0a28129190905160188ca300a6329c019817d0d9a4852018c031025f10c46458563198610fc653812f000632ac65f81450f3a0b4c194414580721f74987412f896e12b46708bf119a500c60018053025e051425f804f0862322c2b185430a8e00c421f856107aa069c13e84db0d324a9a0d3cd5f0862322c2a185470a8a136c29686990d8a1bbc3378d7c806312fc01880530006057c0be856107aa061c13e932b0699061e6af858b173e35bc5f88cf51afa16046a941459ad610c464585631c7a16643668d651a7632c409ecb9f1cf62fc467a8e890b02377a097cd3d0862322c2b18003025e332c71c8d670b3204f425f804f006209f41a68a1b0f2e12049be413d825e34f466580031ace101472a805701fe08a41698e1a825f10c464585630006) (ReplayFast.packedGroup 6 0x42142c0909085c70b8c1678f5085a33d8c168907887b7190c816437394d2292206dc425084e15a400580da80cb0194583837906e50ef62db8696848b0ef412243d785120d8a0f6c28906cd060e0ef81ed03050d361a6829a87ab03ec8e04083810649fa1e5c59f23990f263a286aa877f341c50e43b18b2a16644fd903686ff167c954434d8b76045219fc04307c90ca60b48b0e862b05a47ec43138e4a181c14442ff8ea618d217ec13101b104160ef81f102090b7603a811485b701248be831085b30a2402742c98822133c4ca41138ea2044a163c4b303c10b0e0f084b724450b0627486910409042e615810b18c90ad61e283cc85131a4c347820484b7053c003417188fa05c20bcc601009d05c623f89dc82cf1acc35f804e82c31ae4365804e82170dd452440d783be07c40864091956a0ec462240818e461cd431a403f82e205e4003401181020044048859f057e00fc18740918216020600882bf01ae020412d859f08c606ac9548160810302440408011057e478c2cf81670905096e04880810546059e04b8166837b41bc836842f20e104ae59284da8123004415f82950526013404882bf00220134149829523c615a4379812a82c31f8c1a0413d8822131426d4091810204f416081bd056a0b7487c809121c104ae040828904b60584095809120f60b1c87c428985860b6c81d908f1dfa024484240d7857e035c0d582bf01ae0044103c4630b3e197a0b0cf0d058e3bda095d075058e438206bc011001e0afc026816101ae0a4c618866b040e0ae409540d782c20afc008804d0102035c14442c19e1a0b7475c42b78c7a10d215acf6701223d7a0b0c2bf0022013412e8081012e49e40b082898cd60ae41bf813d85b60b6475f8f871e923dc4048c13d05fe02420b0c2bf002201140268d0123c615a437980d9015e02a417b8c7902c2159c55786c9082230bc939810d07fe0d3c10a833705120c34387831505910a26040825b22ca0a2483e8ef71f3241ec83f858f005202441df9075080241da144c2c705e243e47868d6121f5096e81c82c7209906f67a082dd20990356056816d0569020600882bf07960202055c00f0ea60bcc384408181020afc18782c10156020400882bf050e0a2433580d5039e0ae40268451037a12144bb82fd069a0c4a0dec243004a4aa40db81bd0ace15a40b081f904b60adc686863502de1c6c1d243139f6a05a478642fd85b60b6479a81691d7d0b0604082c106510b4e2e18d0a85830afc055866b05720044143804d0102003c0e7812b82560b041bf412b8ea618d40b0812b04ca19c41e642c185820c4c17e8bb7077a2a2a160c2d3058103561e482db05b23d6a055c081057e0c3c008804501020afc143828923c6159c2b4856b02c21bcc40281cf07b618d406a82ab136e1c7438d801301560e9c12d833f250625dc4bc837b193d020600882bf01020f2e2cf828b0b760f5c06d43c99eaa0b74854437f8d3a0d3616e87d28693131c188408180220afc1a48097010204221a4d1df007e294c2b39271082102060088d9f01010cde2628311817a14ba040c097082200440228311057e01ac04086c922ca18dc3d5431180220afc188859f051600fa18bc7510e110c4631b82070022367c0088109008a1ebc31b82db05860afc2088a5300d60a1c04086c9211e201431783d306222ad410689cb2476132c1864311877a0ec45098c6a85af1c9438d86ce85ab06fc0dc800685a70ee44c442c987720edc56742c1930a0ef44e942b3898a48ea09ec091062e1b5a03bc337040900460088077057e04f416182db1ff20ae4811902b085e102c80b41ab861e17bc0e74011835601dc3cc8011057e18dc0b387af027a0b0c16d8ff90de602b415a857102da0acc14f8310856735dc1a9811504b60834985413d80ee0afc8069009058e3fd4219813c840f0b2404b8310827b0ae4803409180aa16c4141802d0b160242053c56704b5024651f85d105fa1d9a03bc2d705a6004415f80a7081e024412e828f0bde0b2407b8207057243ac78690ef209a00ac02a80770eda1d841f990e50806066a048c0a7081e0b5c16982bf061e0c4410382b921d6299c8779313027a0242103c2d705820b4c83e40a785ae0b041698011057e029c0d5810b053e059c3d7907d1e1a43bc87c80ad08820ad4872816d06a64d620b3c2bf02cd06ae15f810b012e059e31b81ce821718dc18840a785aa0b5c1698f68810f1b941d24011810e0044053900d057e0ae480384332011021e04382bf014e0ae4008834905ae042c0b382a521d60b5c877840b033710bc870416780220d24053808705ae0afc15c831114ce0244875863721de04f622f840521c9042e16b82bf0572025c188840714ce024487590e508be43ba048caed1625021e19481670652042c15f80a7027a0ca40488087053a02043cc413d865204f40b3c10b054904f6194810b0652021c04880a7057e0a7409e80818de602b42b88081056904f616a82d700223da2085c5ef0591029e05380110355040e34683a6814f004441440938be230da008c2d305860b6c0088ff8807701d412d4011857e0b6c1698a551aee3244379860300220afc52a80ad056a1bcc30185711922042c16982db069a0ae41e98103027a03dc01d829b1dbe024c004804304b63e341a1816906fe1efc3b980008127))) (q (q (ReplayFast.packedGroup 6 0x11f44df44098352119a06fc0df0a261022038c07117e90c9e19382ec891721ac24585c08b87120455445c1909a446c2268f6e8b7f11cc24089d4832b065455f45bd88e631c22dac47d08e630221edc3db1ff516be8a190892266045c84d457f8f2215fa2d6c1e318b905863768ba302c108f623e823c8b57067427d43138e5a0c4a2a1c5430b4b00cc18244b595822c1218dcbc709b50b0e4ff831b14460c04525422f88e22dfa0d9c033036502464e2809116ed078616181e1096a08ba18dc31b143d163e39887230d9d0c161828be08b0f004413b866280c317f4300806115d115fe8088b9b1e7915b65e9912e8a93325452d43e787ce14da182c54906360c145c74563972615866ba8fd28aa31d44367454f88fa2e0a2a5c6f1025105e62fe817889f323ac27c449d89d612722a4cbfd06022e522a3cc1b08e2302a210c42114022bec1bd8b068227044c1c645458c0617fc0b342d987a20b6227cc80f009d13ce27c84f3063629b22a1cbcb01810ade15b82ea89db14a40e5434b89b605dc276834a816f02dc17545218a86282c2908b188a872a5c5354541936a2bba29fc7a5033e4db227cc4f9156902762b9809c8a7b0c2457b453183be070a18ec31d13dd14ae0d4846c8a430dec59c450389f20eec5ea8301167513e65368301152113ce53683051515133637484da89830a2417d44a982a614821d5c00f075508a600882288433188410c415582aa49da252c75509e500e601c930e83ff00440ff407b8dc601ea03ac24300e9065e0cb89b882df0f440b742e9844a0ba223cc033061d091e1238ca488cb133428e8aca88bf4bec2668abe884703d400343d787ae111441243d7a17a10bc86340ad815a4ddc0118077832e01da099c13309f10e6e4878afe811343c486c84b71f6101f68568fa5096e4322019c4a500661d6c10a932900fa14ac31b85090816461415685b51796043408487af10ce03b426a84d724f2210409f8395196a0d9442a8089055209941cd81278ca6049a1cdc07d0d1a418203ec6370066085499484a50bde17642f1807d081e043408487af01d6033c066853512261a3430d88eb09f613040fe91b505cd040e60e8bfb07762a82019c6370bd60e6c0818153006649e431b82ad06ce16ec23c43af88ca115a1cdc103094a108c06680c700660ab493c839506e70d8c69c820e86670dcc28142c787ae08841af4033873600ca117c4a9058e445a019d2790c6e00cc252822500fe003408191b50036048c68d8153042204741178101081600541e88383019e0ab4936836506d2049419a868d0bc6363c13285090a6e13dc0d3845f075d00ce08180330c6e129411280cd24f217642f1823f0a620ccc102853b85620b9a221cf0304ea3ffa099c1330886112485a4531820614c431b84051012136a019c53102061aa408482ad0c6e00cc1b24531a4f20e521d7c53300de0ebc161437986f20ddc52c437386e60ddc1be8c648a072c5c59a837b141113fe7ff8663215913c6203810885f734e417d44e989d22c1c4b988110fde13841b78bdb25562e2a270cbf325562e3a258c7d90c2104ce86390ad089e430a081d2790205042e099810a875b2fec517836d17bd040e1d684a5084618dc081840b23fe033406380cf0ea6461425885d91082103c20285090d1a219c30d88eb047e2d1c2418089040a008c03d852f086213e2044c2230111040e08183ad87360192081c1030c6e47fc2528423019a031c06784b1081606f4270868d001e12942ec8841081e10143d78867168e01dc01141bda152429c22290a280ef003c03b83a682071294211863709e20b948ff80cf0962103c20287af09c606f42818103075906f67818269208102262be8089237a06f227cd0d12162111486144f18c6e47fc258840f0905138e7808269207906f60de82f120824114222903e88472f2c08443afa5fa108a0a5c0550b62052a1d6c23d08e22ac41d683ae89c3138c27044e997f62f7c583884515410a865fd82a117d90eb618083bb075a2ea21d7c30115120ebc54a44e395560eec1d68b1089c329f45388a7289bf1b341c744cd8a3e148c64144c7966e28245948b17142229e225fc70f07cf0f9c29744b1a4f212c203bc2b100ee0e9206ec0dd17cd0ef62bc8603077a013a190c00f06421b0c83040b381660af2258c4b1071d0b0e91182c3246a0782258c4d907360e4a257c275205d0f066638b06810317b4405875301024c941e08cf100f20f12253cf2102d23f52160c2c1009d017e121802500be1ebc0fc44a58c6e123e2f7848980221d0a21fcb63087e2d52241c4631daa09a47f54479842232d2237c7530e19049e328812688c7097c13a82731dc502d605a842688c307e412b40cb818a032c011445f8a6e20cc13a83df87be470c0e984331e1d11566a88b5e82d700440b5444b8252363a220ca53082110fe1dd8a7e84db12dc25790da84c3009421f826d04c232a221fc0251972098c6aa42558486095403ac02500e9085e32183e1042d10ee0ce84f48173078c05c820e87732a6c1dc8aa48863108c216c5190a2229d2211cb2f0a1a29e2210cb0706fa0de45144419801e0f1438444178ea618cc3938d1c881313fc56344038b1a28ea1fac57107fd0fce2b3925087cb417c5b9905487bf074c78b42e3888a10cc86b42d185c60b421eecf9b20d2) (ReplayFast.packedGroup 6 0x160488f40a7814e0a7a18ecbf5063a303a31dcbc702ed0d361a682a48c2f0044019881e8bff2da45c04185a2963c848948185204d0ec61d890188b6b088403580228b57159c91f45978f42383a2bbc5670aed0b0616084c88b2b2ae4564443f887e4382277cf2d04d2419221fd0df1e0e411c0a59074848b091421f40b589de02d20e2c5950389151e2cb8a3c845f16d42a341f583ea08bc5c2430185e62fba138c271060107e6007820f03f20d9a168c045047d0b3616882cc84c31c241308182877318ec141826b1ddd0aae22784391f99091612283b884973e441da87110495070e15585fe81f3070c07c40a9815203d2074cb5701d20ed2221c3730e4a16aa139c273088517fe02181408a4f1004234451989b219e2232c40f02550fce16c838e859f3c2c134904a829b0fcc6c1814c817f0b3c05f4307860e2b9a22fc45f25f61192138c27117650c064c789bb060226b2283c657160d0fe61fc852a883316c42c688930ba50f0e09f8070873f44a479090270786452a0a5c2690295041e0838526859f146430b4005859e0012112c225073d02b611180ac866f132c19b434983c60d221dec5ff0779052e315814a81bf1d4420c40bf817e037c28343fb8bbe08121abc357053d03c61fd80f08cff101c33ec405054919de1ab82a2817302e41b1447f88fe290219dc9a7170a0c7c5ba4123867a0cec09191fc8cdf15cc347870689ff13fc23cc479219119b612189e90539196632c8b068cd7101415142c18e3a0b02334c5c708fe25e2332c5db08bd198e7fe8baf2145197e205840d0549196e036846c8cb32e3c1bd8a1c8caf2a6c1bd89f08cab2ff41bd8a308c2f148c30b462388ce11a438f862281c7402478490f101c64122326c3870f060a7a079ca5301e51206326848108ea31ea326c9ed08e6277a325c64b090211d463a464b93ca11cc4eb4649881a0a7a142cbeb050a2fda071c59701c519161e1915086733c7c812912707864512144c289071d07861c881e115b6136a078c0f108d9070e1e78338833b06740a64145828a070a04bc0970a85190e3aa9326863b0c245c8430b863a2bdc59d830b133918fe43289aa8c773cac13490628c4f40148718f07208e165c07f80c28393198c0e4462383ba156a30cc4730612312a2dfc5bf13c611d463946178a1a321a251c4a30675185697484928c27045414f461184d60a0c77a4277850609dc76d442f8e8e1a9a0e4c42f200d02ce0e491fb01650e8626a83948237010c1a78db702360e82305ca8d06122fd22eac54b0cf5065655e85d50329181e1848b91143a2e348288a8688d73e647d68fb31d8e2ed47c744238f723232144c289093103ce234846701e62dc21abd359082107e60fc8357084505c60b8846a83c30e141c3849280e301c406e83a303c1124e24984da8c03173c0f683908bfb07940ee81c28beb0a7c1c381148b8707a40a0820f023a0d9a06eccc101ba2a62235c5c313b611cc4ee423d847a2932078c0f108d5126624c838e84972d5c1da824b1f2107a600581e88bc3083c1b3412f898a04ba08bd0972106444c08b91048bb7147c28e8a7c832b2af40ca43a3921e19741d183a10cb22e922eac5050a3e2b0a289d143229e12ac88544cd899a0e4a283cacb0a0e2b0a27dc65d121e4662160c7250e5a1cc416044e38a26241a242c243004a06fc0dc81f903010df65838a2b06f62fca1bcc37918a20df42ed4181837e06e40c043b5953e44547ef84ab1f8105361da84fa825704ac26c814c89072fbc830437586ea1212014c0290d3511e685684ab218105360a6863687b32c1c5fd836f17bd02c65838bf506de2f7201fc0b1007d091e2ea899a830708b4384414d8bde04ac0a6824700c90536095814d0bc211e412391b52372002c006921d030612145718033131e1a341568ae30066138c241807920c2146c1ec45e189620536095829b048e01940a68bce848f0ab493a414d848e00cc0a6424782560a6c2f0800f06ea0f5c09984d70bb2178c20282468bc30a6c23c437581a203240a7920c86db0dd4611412b8c6e17ac2f78421179e17bc258829b084204ac3ad8639230a186c8de83d6865f30d41b68c56856b4db4175412b8bc20a8c095875700664c9431a86cf056a17d41b5832f0ca6274420d8bb28beb17841518033149e2eca15ac00f0c36187415a45e18bd604aa1e5d0d921ce10e4877412b87961784151812a8bc317bc1e5812b825621521e5c3cb0c6d027e2f0809e89f3070494043cb979e17bc1e54483930626ea1e5c3cb0bb2178c20282ad001e04cc1eb80af09b6091c22d84c9091a13ac30d85090a59091e05782ad0066034c29b80450ea6091c8c284f887972f3c2f783cb0906004456945ed82d618e22f3c85d154e27d41ba8ab6817307ac05c45c7960e2fec1bd8a2e84c31c942e34247806607c41308dff2356091a2f2cbe321990c665838afd15ca2c0c4c7874706311786616882e8bbb034406482fa825f04bc24d45db86f229122ebc7472452267a2eacb1b060e2bd2139c27304fe3b62258c04523690fbe2c884b107dd05360a68bcf038204ca0a6c3d7029a2f3a2e8c52b08510dae1b58e8287af0f5c85a8bcd2159118e241846314290ebe07d820481c3105407083ae86e301441a7436b86e228a41b58a2686e30ddc1b88bd88b8307e493645138902)) (q (ReplayFast.packedGroup 6 0xc32020c13706120102052cc8f014a341209bc071006628645b34107a21e440421e910a81eb113c40b40d78a1e37fa06ac28b052e04aa01fc139026e088c011839d007d016e02d80f4818b08dc277407f859e0a0c1358ee480970314366807f01aa012c38781c10211012e08480c50d721b2c03f80d5036a07040678043041a003c02583870066219c086810707060b140ba8199023e05b421d835702c245fa025c10900fe031406a804b019e139410683870b56035a06ac07f00e204fa062c0c5021100ee0278359007503160f788670f5e0a3c03f800f008601c40e48717020e083406281c1044a032c1c180d5023e069c2f4839106260d9a0f7c07f008601c40e48717067e03140e08867020e08940b6870f006600443d982a0839301fc0afc071010f033c09f407f80fe1b34084861700fe021c063800f019a01c41c8820f052a0b9c1478405168e057a043c07f010e185a0cbc00f0eaa060a043c5df0bd20a3c14a825d00e20e4406687af042a020c04380cf05ce4ddc301806901ba022431e82bf032d021e173800f0a760ba40438204832f01c420583cb0c4e0b8c0e481ef21f504f60088b7517762e12044c21501de043203fc109022e185c044819700fe0b9c18b86dd0dc24dda03fc29f04421ebc045807107222504126824f240e0aa4124807f048a04f203fc75503fa01fa122c0710802136c24a81d10a5e06541304197848a065c0448c7905ee0a141c386cb0c9a03e2142c197011201c4549424581120a7c0cb83530116091491f8356848b159c2b587e683fb48fc0cfc5691469065e0448033048a02b4007808b05ce0a7c56287af03fa14fc1268213055209241598411247e15a49bb819f032e14d4265845f04c10916142824500660044150c86916c10a16044835705ce01c41c886cb050a22741f34285a64e117c13080ef0a7e149a130c03301ee08bc200818484a70edc186424b80da30f2120cb4f16f60c245c4415782ae0ff45a342118c5e183a0d9c0ed01de0fd4636412f8846319a044c109008a0a1c3d7812f0e1e218c0d9804d22fe15a404441b38f5e218c387807105ca367c1e181b2825f0424143812f0422185a044c2450de60222108c0cf05ca14d46cf890f01ba06ce038803301ee21a40d9412f825e185a044c071006603dc108808922ca06ce5c9846a825f0a1c38087af0212087c12e8071019e08d417291fd1b3e09043aa852504c204bc26a8391068606cc0198b5301ee195c305849711363e441da84b7095a2ed484641b381ee195c434846b174e092c0d9424189fa219c1b4807100660f9c38e875107220d0c1b384fb04820a845a9860711210906019865710d22e9c12589d8842300cc0f041fb802201c40198c3283c300442ff41b380e200cc2a4419982f231b20afc49307220ba40f041438ece174a091c6c101c501c60388d1b022f033c30b40e3813a363a06bc7af0c2502c606781b2815b004440f40a798e611c464040958dc201a63aa870880a701a4381805280ff003c2d3818280e3025406b807080f72dbc8084077845e0612038c5a500e201dc6cf865e80ef185c93980eb012a08440418071064a022c12081fb22fa1ebc4e5825d09ae0afc0af80f700ee01fc1a682e70c7a110c297807a80ff01dc04a86170422272c041807100fe17a42e49273011609040fd917d0f5e042426c84d7057e00cc172828b014e14646c785d50af21c1463684f5032a050c11785ae814f0254433835f24e609043d784d909ae00cc1178b07169a029c05883d90a221534289881105b61fbc20984e107a613a2053d0c9218212ac18e4077812a185c10889cb010601c403f840524e603ac04587af04ba136426b82bf014e01dc1a681ad1b1d029e04a86170422272c041807100fe49cc045824103f645f43d7810909b2135c15f8033046a0b9414580a70a32363c2ea85790e0a31b427a8195022d029e117904f215a443c88890d9210242541a282f10bf20caa03fc677114a093c151403180624bb203bc03301ee08bc788911121fa404402b854680e3084430b808324e6272c04a80a707da01dc038863d18da0b9c2b88295114901c61f68617012a097415f815f01ee01ec0be8617012a084408480831396136414a82e5114a15dc3878071028501ee1f681d310660004428819880ef029c1c283690c2e025410881090106022c4e584d109b2135c0af803309fa14bc29b86df001e01fc09185c9052a0a3c2f485df05ce01dc31e80ad00f60ef433d873b045e2c1c071828505422d4c341854d244e0f22091c3ed070a05f430b80950422042404192731396097426c815f01ee1044452835726b215c42b985a90aee0b94636812303a600043ba882f04a6111421c86472269094e1f683e50b022ed41ee40a78c2e02543d782111396135c01980a708160a542f485df0762003c173863d04a60654117910a8763029c2f48405051e0a54205861724e603ac04a82110212022c4e5825d09b2135c019852f001e0b9c03f863d00f619ec1d8822f1e2240443188c24814f0e1430b80950422020c045843f1b3e029c91f443f870a05f430b80950422042404192731396136426b80f7082222941ab93590ae215cc2bb82e518da128c3878071087d128e29784a3033e195e01980f70c5a2d4c21f4117822e437205ec495017916068508fe722ba) (ReplayFast.packedGroup 6 0x4fc0e0855b081a100423681c301ee033c026822f031d070e39a81f1039a102c0f1838b027e100423681df0e4607042ad869904ba00946cf81c302e20afc74084191ad1078e20680250486102c15141cd8e6a1c8c31a85ef004a090c1e8840f08161574095409b8e6a1c8c31c809b14be057c4c9409b839a079c06081e3039a1cac391925d0135079e0e68071010e12220f1c543039b30543368024839717841b380cd104106a602485a319e6136497441a38a02142c59b419380e2012c1ca4191866611f4290418f804a35a474084031999060e02582a48303025c3354137826e157a07cc71d06aa03e20bfc751097d05be25b81f282c7004413a8a3c82bb09e4194414788e6281a0a2c5b103fe1e5c3b287950f62166412f80111af6134c061409f8b1a09f404f41118d161542087c28b07d1039e14a91b481c713ac3d240e18526150a06bc07100662e0a05cc293009502ce53783bb15f500be308884280570a1c1ca4019804e0064017802b17a102060278163172e0732015c02b0032009c09983d70a521c0c8dd91cb172e18840b180d7034900be00c802f004e2f3a017c0cf0032007493590c70c6e138a015c0e1019e356407080cf236e49ac00e81530aa2136c106802b010200bc391870f0166038c8d6934724324bac05c40e3819e136c27884c8816707ac0598a8e81c300bc3a989928173012419340b3801e078c0ed81eb08b60512040d26b003a054c2a884db005e1d4c8db8019004e05dc31d865d07ee101c0408171218242b486484ab137902060678108805f1c2437086dd005e007438080658c6a264a017c20d019e3454015c1e92441006600e801914661d446a38019146600ac36e87510e1a0dac0408027005e0bac13d843480570064519836b010200ac017c0cf132500ae00c8a3306d60204017819103d200aa017c01914660bac1b58081057a4bac0c987e500570d044c9401987a2009c93580190842136c0bb815d0d2a1074015852906360fdc01a82b680570064210926b09b62c941278695083a05dc007870f172e194c10285a300564ae452182e880571c3c0078019084249ac26d8b25049e05dc3298b97040a168c01485c7004e20246a1817f07ee317c8de86690a2233ea00cc01d001e1d4434586cf0ce619c401586e10dba1c0c1168019049e00bc0f48d4124be0dcc068820e80331a2c2ee916f003100be0e5937705a20b9a015c01d0ea21a2c36786710ce646fc1e88027001e1c34027826503522f0c0158625257200bc29c8987002a0bac01ac0cf030100be1ad802f01a203241b9402f801e02e417680490b5900ae34583d10bba00640f181db03d605640a282c8805328b4583837b17e9009e01480270b420192014cd9f05de1c3c27e8d9f02a646dc38083ed003a0afc93586ef0346033c0e08065232a16142b491bb0166105c200840d08ce05c401784db09361a6419c802900563b2c0738f26805700ac118879b106e271c322912e805340b476c80291f1500be06781710176003c15f81a30976133c22d84c90cba12840888b0701c200bc814901f20563b641ed901b1ff6172c1f085f726960874128402f805e3c8c78d8ecb1dfe3c9c79285cb006a085a017c02b005e4a7a070c1711382302c60c8c1b14620804070402f821e1d843a280e322a23f5c895909d028e00bc8d486c681c700ac2e5934b225e44b48928217213102ce00780d10192053c8db80650ad246ec38780cf1b3e1c0400e84170166103426c8485236e033c9358171003a2a0c14f83191602105457e40b38802119a00ec01d01661c3c175827b081610d2059c01d02de45bc0e592b701c60bac2f8818305160a541b287e525d62e5c0594183803a0bba0bfcb97041d05be071801d05d614a43d289c3105610d400ec0cf003a264a0a9c71d1a7d038e07180cf003a0302071c0e30b3e0bba071c2ef081e46e42d685fd003a038c105920d02fe063c36685f3244a02742db84a9071d038e8dc801d001e46d400680e302a616e42f9822d062d038e07181e70a61038e00e80e30d5e072c3818705001e013c07d8ab30789054e0a98751001e0d1c38441538b5a13b400e926b0be602742db84a113c10356382870302520eba032c0d1247d007600782f320c2007499b80279b3e0bba00ec00f05e641842f185ef0bd601945cb8753001e007401383f280cb019400782f320c2178c2ec85ef0bd603541028653236a12c48fa80090b5a054c936828882a70b1c12c812a81ab186c28440658ea6003c179870d20c217bc0e0806481370f4460a82550255019692f82ee80b70a5406a4027803a00cc007872d0e6a0cb4380861f0c3618741e2838f072a054c10582ef0372034406482d5090a07e402d86531b1e29445d9401d801e009c39a832d0c3e187400e82ef006606fc0dc80d101921184095809b00b6096a00ec00f0e02186c30e83c5065a187c01982e705de27cc15e81bf03724bac3298d8f054a0a7402d816f0039009e3a992b305fe178c17f8753001e1764116806505b2009a032c753001e0bfc2ec81830d822e5a013c753001e060c1e2844b00ca009c232420f83960bb4059c0b3057a082c0f441fd95d60aac7df843d1f7107be082804a83930f8c10d419983820dc20bac28f05a505b693d8543021105862a1810c8273413c4e79054826f01c4019855306ee)))) (q (q (q (ReplayFast.packedGroup 6 0xe012800281c300940c340c5804a04ea05ec025029102e60128130815b009409440a7804a0e0a052c02501f50176012805c80f3009403c4059804a0162027c025009d001e012800680a30094105813100a102860198136811b430c8a7839f0d42452a03fc02504160232006c00d06620dca017c25d0a8600ba028c20b075500be028802f0142114c7794051814200bc141826908a64192017c0a114a2097403f80a700a209ac0528eb5096e0114999802e80a3029c050807f14a2097475e8045266600bc02884b71d9d029e050807f14a209747a3828304d20114999802f00a212dc7ca40a194a20974050828304d247a482940a194a20974050826b23d23b9a050ca5104ba47a478a407f814201fa052c07f14a209741358eb51d8608e40c784c3018a00cc03880cf0c56046c5a940a181420044528825d014a09ac75a804509860b4406293331dc215a43158439089e00bc2fc8c211dd20ee437a81c9015e123477640a58142294412e8ef11d7a130c34f8efa81430a0c1349065088a417202dc2e9049a016a04dc0f1226e10dc8a64051804a010c0c78071005a050409f81bb00a1021e0508fad01363ec42e486371f6a18ac04380a51d8e03fc4e040a5814210347d640a385164892050c0a11f69021e7da80871f5a02862228fb0810f021c04dc40b1f65021e7da80871f5e10cc7d840879f6a021c799844d1f61021e04380c7019a026c214856907e1026e7da8fb108924cdc7da8fb10c52021c06780bb00e200cc04b8ec701120a0c101809b163229ec59981b10e9e322204dc0250b92367c0c14087812e00947da8fb10212219c3d78433088a3ebc7d684bd18de0faa032c0970111016e15882af098101360268045005a087c16281eb03ca049c1c0404d804a0114073802d043e0b14076810101de079402591e5047e47a406785670ad231b4026841118720ffc05e8337032a33ea026c0250096077465a80ed01de00cc2088c3907fe157c26280e9014d00b6026802d00e2021c52f404d804a0134012821f008a0b1408e810101d60774038804b047208fc2b38cb5071a064c34581ca809b168c097402d80e2021c01281dd043e0114162811d01da040407781e5009a478c1bf802d0ace04540bb91b2808301045b58a3906de291a020c32f14b900b608091e523c6167c01280b90545009602d802d004a090c03280410c91019639a81f10e46077c0b086390181016e6cf802c8083102c016c05b0b921cd439186351326029405d809b0142019439a872300b61724020863501c2009413581a5079e0f4407b8071019e0e4434c802d19b6160c65e40658e6a1c8c02d85c90c6a02b2020c04100b6172439a872300c9010605280bb014608f402d803300e20104067813d0209010601980a5047a004402d85c9004a01046d682f11bfe18bc5a5410587a237cc714862b170502961e7810526da02940d2404183f601c4008802507a208c435680410b1e2d0c15382f11b5504160d2810519de114c6e24105804a0bc400882eb1679016e0d2805b1926016c0e68025079e02ec11e80a31b8627246f4405b820a06941e7805b056a029202dc1cd020a02ec04d823d014602840a181d70386016a0ebc143019e04f601281c31b5604f46d641cd804a0f4471281cd0176026c11e80a3014236bc6e7814305e208dc6f941cd834a33e42298e28820b075c71281050176026c05180a11b9e050c0e682311be5075e01283cf048a02ec04d934d0146028400881d71b8631a46f441d7828607340eb8dab046236b20ebc025079e075c1788b411b9909160d28c93020b04140d5423d8176026c3f94237868a2e2a0e1c02505e20f3c3b481c31b99016e0a18dab00b636b20e6c1cd0911016e01283d104ce0d144d7805b16160c1c4c8423183f6004401283d1068a01045b24143852a08c2016c055005a162c2d8814284630f4426f41c9906a20dc41885890c8207242e6866684471c0c3828074825f012410f817d0d8a020409740f981f2194c25c851b130e1c14381804f05be0f5210bc4c5042d007e01b84b7003d087602282e52611086e02b85b304d2336210bc49d003630ea0e2c26d21e9007e0e2801e823347bc66281190a7103d6116870c81e3111407a4017802e03c207cc72d01f1082610488d4841f039430042018bea0a920ffc4cb069103c600480f0814f029c23e85bc83f3165423e8471157507ce2f483fa83d32c7429e8b3a816702cc58441e791de0814127833c820b025c08241e3853e0e52033c3970449018e1218025123e018c03382d4839b016c0e7418f831e264a0e0c91f24d9063e31b859f0bde0b42097c391072a0a1c2e140818e3a1c9439680808137026c1e8889d025d026e0e0812f031e06940e6809b07a2010c9a381e309aa28ca0f1c5970639070626b812f825e070404d872307cd04f61a28322825f026c097818f039a388405d80a31bca3a84391872b0e16078c09e863f0dea3a7209ec0cf0279078e6758dbf1d3a1bd40f1413d9c421c8c395870b079e08f473e412f8e46026c395870b039a079c0f4813d025e033c29189a483d30734391809b0e561c2c28b85111789079e4bd85170c7d078e01283cf05e20e645d441c387322e320c7c18f039a03040c781f103be05820c7c1e307a2063c0be8390831f078c1c581cd0e6a07c439181df0816) (ReplayFast.packedGroup 6 0x61e239837c830b1b04929401580662ff2001c0150342000a0bec3bf172105ee1e582e3033643aa082c17b001605ec0be8105030a061c28e847b0615061e0bd8105030a11ec2a04185830a2cb42828b30830b14742858b2682fb00cc0be851d0a81060e0448b1e82fb00cc0f4417b82f6176c53a8523165905ee27e842d02f610c458b817d132e062c18f8b3282fb00cc502417b82f6143428f818d164d05ee53a850514ee10b40c68a7882f3011c208415da5962eac26d401b8ace0572006c01b0019028e2cf80a2802f005400b41738442079a0abc00902ad05362b7814c81ab166c06a405380a6363a0aec57307f1056e2028c02829f01c4210406780ce00cc123406796722c6c1848af4809315d4033804900860bba0a3c0110481050e20f857505f105069368b710c6504d634582fa823b004419d41178ae615ac12b81ec82230afc15c894681fb05f409f800b167d03c609f82cb013d03b616b86e70dc61242060c2a9104102fe5c88a5b0612291a058c0dd0cc502365198391013d01be023840d0211011e206840b0c6e01bc20580471b3e0a92023c0c11b3e01c4019806f008e20ac205813d0836023425a842102220daa046c40b008e20ac09e848900de102c20d8047105604f4058807100661004067808d0abe30f41e68191140a2b045d6408d819e0afc037840b0836011c415813d016210040828537011902c604c840b008e20ac6cf813d00de13540388421083601c4019848905862b040678b2b14f62cec5088b188133011c415800b1b3e085443380f11d8202540cf406f822e01bc26a8047105604ea03bc071072901be023882b022e012c0378077016214da03bc117008e01dc415804b00e21b7c38080fc80df011c415870f013201dc023882b022e012c8f48369081602ec20083ed10ce1ebc037845f04ee12bc115406f806603dc332806f0abe0612037c66500e200cc62180a7082607dc263806f03aa498c40987870fd6115c22c847d01da29ec58c850313610266023882b022e012c0584077808e20ac08b804b00e20e84023882b022e012c8f4840b08020264005852f032a01da04cc117008e20ac02580b10802045c023882b00963b042058567013247a429980768133026405f802f041a32d208bc40b0c6e264a089c353049102660d18099166101de07b803303a201da083cad908e62b7a082cc55166e147459440fd82260e52074c1471415034607480d08043008452b8475130103b6507860d1415027e7d280ed1f3e102c076809f1f3d03b62228fa8813f027c2068ec4813f00447d38fa50c5e10047d0809f1b3e3e22075c0ed01d6367c7c482e11f3903b60758d9f1f12102c20684011f4e3b147d281431f4103ae7cf84451f4903a63f0837b06d903464888c46819305041378996816f496c2cd87530a29026e025829a8133145c5974085806609c2040c44f088a409a03fc09b020d01d60388d350b3619cc2d1809700bb25040f1405186aa0d7414d403f80ea095a01dd1472056431c7ec910f02ba3c9201aca53005d009e180846e8017009c0058488804f009c95a815a804f05ac005c01d00160064013809901a1009e0058019022e003c013925f266a0dd2013c00b003200741198027022e03ac00780350ea21c1405b8135029e01fc1ba8b97031e00fa01ac00b0032082c013811701d6003c8df803501fa0dd40c781a905d61e942288703036e03b401f8389172d00d60058019003a08cc08b85a30416003c1518085073a05ec0b980510756071c01180810e06049c027867b05ea00d2005c11700760e0400580c9022e1c14338806d0159002e01d81170b4603243818705003a03ac99982d100160bac074805d0cf64ba405692eb159903a6382800f0ae60ecc060403b80760346075801d0c6e030201dc2e7022e0324381870509fa0da400e866101d649ac01d805d00da0bfc027897b12861a042178b4d109620642a6923708fd017608280de807727cc00782ef01a203240dc81bf003a00ec14f805d00460b9c08b87030ace15c42b982bd25d60cc43e292e9006a0bd4074403b81920bbc0df81b9022e1c0c382801d01d6088c0318257051a00ec08e806c826b458c01681348193007419682ff02b502de06480b708a100fe08b82ef05d606a497582bd007e0baa0bbc22506e5045e0ad8753022e003c24183510e11056e075899282a328d41774117822e03ac187411781d6007424180c081d7045c0388d59012e1e34075861700320bbc175804919e64bac15e8569047e07bc0828b96805b00b40c7411f8cde2ef409540cb8b3602b41024007823e010c0388151001e06d40dd80cb058a056c003416796a201c427c416589d6472c10b81d08283139c58b8303176100d60df81b900ba00d209cc1410271023e0088454807f004c01f407f801e023c042807e82c3008c24a82f88293082491541438c52027a0a0c141088e114c82f41419e9211147a240f983ca02d40b285790a55009601280f881030094040413d804a060a09dc025032504de0128198806b009401a40d5804a0352025c025009500ee012803a807f009401f4131804a1752029c02500a504be012834c82530094230411d804a080208dc0250895045601285c080c300940304105804a1512080c02502f103ee012854a81e3009417e40ed804a0b72074c02502cd)) (q (ReplayFast.packedGroup 6 0x106029804080af1ebc0974043807e40442a18f1104ea00cc582862d007e404402180538b26443a021c03f2022150c78880f70083058c02b8052807f00fc0058097021203347888033008242b4073910d0c5a0a0c5824041806609fc58284b10c5900fe00580970212436406787af10ce01c40198235007e0a1c14590ad0c5a035c5428b53049a14e434592c9001a05ca01fc00b012e042486c82e521023c4488780f7209e052c178910d052a1da4856400b8082122400885ef16c2443c306803f0016051a01fc03f09120a4414790ad0bde073c0fd807102da1c5c0214053880a43f201fc489008217bc01f81cf012e001c04d40418082443a01fc29500a600fc8874053a15a413c008908105e2206c86c403f808200fc2cf91e28083443431b83c6807f0ae421a403980222d12018c00f06c613ec02d919880430214182401d86f22c4a004c2f500b1001e3608405001e008401880070012007429b852f0e061c142758219014a032c30f806d02450076360800b0cf1002620280070062008400786c10b36032420484690ca207940058310800f008400e80070062166c36080c90e0a04c2003c0310042166c36080c90e061c140528007081610d420785ef0016247c12b8008803b00c40108039008200fc029852d2396007406d811108a900fe01880390246008429b87050bda00c401085370d82001c02089eb0072048c31e86610b920bac27e91bd00f21a0401f4041806200e409185d90c7a02d40038021081e102c360804100a601cc175891f0152095c095818f017a1332039c031004214dc38285ed0245014e01880390c7a1b0429485cf237a0bac2444041806200e4091863d000e0084207840b0d8219842e4852d0a5e10948e58427003a01e475d82cd0026036c340857f008209e41318bcf02ea04e2020c06715ba175c4c54039806200e48de87a30af2014a01cc0310072002c31e800f05d601040b580d4808300c400382eb0e0a17bc27e80210d8219842e481010d0204740a486f6807300842f786c10b3619d43ae80fa80631b0433c800f00620bcc23740318042001c202840b0d82048c018807f1aba05c2018c40b0246122c2ef800f080a1b042cd8031007208148dd86510476079432d40398816122c00381ab003a02bc06980450c0a0b9a018c00703560074205848b0c7a001c05780d3008a0b9c0d54021800e003c202840b09ae00c401c804108a2188c039926b0eaa328403f834f03fa121c01085bf025a13ca039c40b00720104228803109ae132c003800f081e1014360859b015a061433a80e50b9e0e4c0ae9299123e076c08b4041807200c426b8007081e102c3608123086a19e42ab926b123e050402040398062135c007840f080a102c360859b0072156409180f90bb204a4020c395025500e601884cb000e003c202840b0d82166c24580af007249ac3aa8ca10ab601cc0ec81dd034e46ac04e403980621b040c285cf02b646f2018c40508161b042cd8031091600e402080ab1b0619d42e7864f237613dc0ec81e5180a156a055c0310bbe003c2cd875501e901068e591bd031a173a01cc0070356001c01886c1081601fc26b840f07be00e407f82e7052a25e409940398bde001c01884050c461b04205807f0902132c325868309ae008420783df091619842e482e5106603fc4f386a510961ffc9918057045100c62ab86c100da046a012c1d12395001e0038033081e1b042cd80890eb204c2003c40f0212047c20286c10496047c2ef8071080a1b042cd8007004a2e5c8de80c9001607fc00782c10ca20812003c59b0d82102c202840f023e177c05b803300e200c4055804100fe18f440791bd239615f40038039221602fc038851f0a22173c00589f68073103c05d80391faa113c7ec40bba2e63c9201cc40b00fe02bc12e807101ee103c000876d0eea1dbc3d887df0f2e00e42c885fb01020a2c02284db02ae058201cc405225a453484584b3007240ac145821b20bd0106020807f101e46f48e5857d000e129c021844f062a3c92021cf1102d23eea003c07109b6010c0038142808301c402083df019205a40058a210a5e003c2ba804316a20672020c0bb00e200cc31e91bd239602d41a585cf0a522894085804123fa179c3a5812d01a2062430440318aa60c34018837b015702ac1eb40b7816e047e0198122815b103c20586c10b36061433a80e50eb6047c05640df861205f2031c2210b76005c1169061044216ec00b822d062e489200bc0170b3e15a40a840178b3e08842b4856b03e649b417785bb0dc2037c380859d002e46f40318071029e0e541eb40638b3e08842b4856b03e649b417780630e1d0026004812a818b05e4084403d81de08540388137018a00f45df4191827e2e4c04f404f80da013a0c7c1230b3634d4095414da35a4664592839a813b027457485d0828b18ac0a2905e81931d340a6852c816f101414c85f10bde042402580b7107603243ac8aa3023503262f8828f0532012c03885e90c2902de0368c3d01572e5c8de4027950a11f42e340258d82136a004c025091e00cc005800905de17bc0e04025891e0024177800b0066328400780270156178c19085ef055a009424c403f82920322004c0ab01ce00243a9800f0bde166c36182ad0d1a02dc03c803f0ca60a2209dc0970275062e22a825303f1) (ReplayFast.packedGroup 6 0x1152004c489000f001400080710066001c0b680cd019e031c00482e50016064423e81030aa9002e002800100e200cc005854f0759002e002801d0016025c3d7886700e204d408c8539002e00640e8801b0b6a0cc402c401d800200cc117401b88be00040388033021e08445c94019843e243c8cc919309ee0cd44e880ec802f001429b400980120014005800d81261692005c00100e200cc013400980de05b40678007000a14dc09940078086001400080710066009c0388751000a0004003836b01421a2c69c802b01de006c0798101078a018c3674007899e01c400c8005012e17c41518325021205e415285c5247608d40bf86b10011001604b810900de135400280970066001c051841100d602240294007800a025c10a806f001a1044086802d008a087c16288670996167c00384d500e2081c11f857b019e177c0cb800b093e0e8c1af80dd146606f2005c0970112001c03784d5000201c4019801702aa016406e8b9302fa002c30c4017800201c4019808d14662e4c0be8b5b0c3100360028045042a025c2658181047e159c044808307fd001600e8097054a102c002801109aa0092002c4d5042a007404b805702da011c002805f018e022c0d68221054a001c04487af019e0afc038800d0e3a014434a932703e60ea40a9813f01ba007c7cb817a801b085400e809700ae05b4023810d000a088404582c5054a001c2dd805f0112219c06380cf057e05dc1b1800d024a007c3aa8017045a013a00fc071006603740058b07016219540008071030d00760028215012e1ebc5298115012e0312002c0050062000404b8033053602240088106800b135404b810900e200c401a8a61000a215404b80c70112011c01b83d6800b00cc582800100e200ac38e872d0d1e1a2c993800500ce11cc0b680cf018e007c03280e906f6007200fc00100662c140b6804707ae00dc01e8c3d080a007a01bc033160a00042148ae921a500ae69c802a806b00cc60780310002025c239829b030500c604b84628057025c1b0836502b204840604029812e05e2012c0710782025c10a803316c205b409983d7021a0224636803923962b040f0857908e61294275925b08f1007e2f28629195d005668083cc8003000430b400b838a021a002cb25093e4b94902400180e20afc04b816d019e031c0008f250f5e005476c82e51e123be42fc80251e3e01bc00583df017610ac1d380dd0dde0014793801f027e3b2a00fcf25006e12b41f78007092d001603886410956001477f8cc5003e3b2a012c097000205b400a8ed9004a367c0054025812e074c0b280ba802b00540b68001018e033415f8025005220ac00540298002025c00a822703a602ec07182e6804b025c7938047001602ec5e981671d95005604b800102da0afc78f8015004a011c00540259e4e12ac5d74015812e000478f816d0002025c023800700163c8c2c384ad02be3b2a000c16d019e01c409f802b002a00a40b6806f018e0afc0188001000e002c01984050d9a2ba40128275205601ec2468080804b475c00580f7020a009401a934f00f62b5c2b6403581ee409c56b9128804b28842468fd4800300c40158015005205b4037800b012e0afc1398105000e475c000840500b6129c0b48a2109d60092018c0150052025c03782bf006a09cc003800b012e00ec2c880f709fe00040b48405006100d600a86cd00ee00ae02e8097002a010412e802900de002c07b82bf0056475c202805b000205a4018cf8b15ae3f1a000c0f700022f243ba8f8b205a1f7c0b7402b800e0056014806f012e005409e82a501fa00c200ac06f0016005401487db16f20afc07b80c30056025c220402b828a4172014c01500de05b4014802b007e00d443480cf019a01c401f9333072a0e840bf80b2807f21a4067803e805705b400a802910d2033c0158287007f2b041e98071118500ae04b802b054500a60b682e5012e219c00a806f0016031c06780cd00e2167c073803f047e0a2c2f880550a0e28cc32c81af06be0c24024814d005201c415d867b0ac1015603880f7218e41c4820859105e2015422e83bf027e03aa01fc16d019a09748da401582da033404b8033002a2c140308273236a00fa030c05d00660054582806f001605b404b8275006a313c7c5807b205601840038081237640b49a784dd02de40943ea87f50ac900d6066809701ce00d42084015802a01760af816c802b01bc00a803182da025c0208411018e0334015829f05ce16d4020829f00961b143d7807107220174089806d0a7e084c159402b801e012c362886700e208d4015804d041e043403a8215092500560b680970f5e219c03780c7019e03340388033064a00540038411054a0a8c2da85c5046a049c10292c916a62e4c0434015812e219c037816d019e03340388033002a17c40c88c0f1706158c3458477006100560b680cf00de025c3d780c700e200cc039867f05ca2a141eb8133037a005421583a712fd01ce03791d704ba016c03880331509016e00580f7217201f4430405981ba021a021c071003200cc0c8813f01e2037c04f4041800e012a01fc03f04fe0a04791403f9e060a0c862400b807e002c138403fa4f2264c005c043007e404407b80971e22002c02082a48017025c0058109019e010c03880330096001c31692d317263eea029c5c51871))) (q (q (ReplayFast.packedGroup 3 0x343628076801b025403492a305cd00263d783a4800f1354002867902750016003803302da00240228015001e087406c80af185e1c9c3dd800501220032002c00702da0024022800f043a005406c8c2f0e4e1eec0578005000211f44fc800d808e05ea004c017002a0024006824a802f002404b867c802b001c002808f0001003e1068009000e001400080330022272c0fa400d8012025c2f882a5012e0024006820d02da17c40bc84cf001e06cc086400f800a007400485f102da001c00a400d801217c40b6800f000e0014000803305ee31e40068045004602bc6cf817b0316005600a82128017219c3d78011014e) (ReplayFast.packedGroup 2 0x141ca80050d9a001c0b6802f14a600a2004c001012e002a003c00100662c1423e8b030007025c0848007094a190c3aa8215000a025c04c800d00960104381800f01c200240328c390026000a004c0070c86025c002800d00961c0c03a8008801f025c208400d800e12240028097042a043402688670172)) (q (ReplayFast.packedGroup 1 0x33c044801116c211cc01c4005812e0424001820d019e0022001c001000600cc0388005012e001c025804102da4cdc00786c509b60fdc117400780e2) (ReplayFast.packedGroup 0 0x9279004100064c9800502da000c00080970066))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27946 : (runProg 6 (evenMask 217) (s27946,get4 s27946 0) p27946).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H4_R1_H1_R1_H3_R1_H1_R1_H2_R1.H1 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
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
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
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
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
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
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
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
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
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
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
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
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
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
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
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
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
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
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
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
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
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
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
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
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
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
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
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
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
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
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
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
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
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
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2516 := (m.upC 48 0 [50, 32] (by decide))
  have Z2517 := (m.upC 48 0 [50, 16] (by decide))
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
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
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
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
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
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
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
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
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
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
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
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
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
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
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
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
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
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4225 := (m.poolC true [19, 41] [16] 0 0 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4401 := (m.poolC true [25, 44] [16] 0 0 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4419 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4621 := (m.poolC true [38, 41] [16] 0 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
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
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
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
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [30, 46] 0 1 (by decide))
  have Z5878 := (m.poolC false [5] [30, 46] 0 1 (by decide))
  have Z5879 := (m.poolC false [5] [30, 46] 1 0 (by decide))
  have Z5886 := (m.poolC false [17] [30, 46] 0 1 (by decide))
  have Z5887 := (m.poolC false [17] [30, 46] 1 0 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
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
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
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
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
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
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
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
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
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
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6506 := (m.poolC false [29, 39] [30] 1 0 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6525 := (m.poolC false [29, 53] [30] 0 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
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
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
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
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [39, 45] [30] 1 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6646 := (m.poolC false [39, 53] [30] 1 0 (by decide))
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
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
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
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [24, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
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
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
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
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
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
  have Z7769 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h24 h26 h38 h87 h88 h90 h94 h96 h100 h102 h104 h106 h108 h118
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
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
  have u36 := (R u100 Z1818 100)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s27946 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3724,Z7235,(R u1 Z3 1)⟩,⟨(R u15 Z763 15),(R (R Z4923 u26 26) u90 90),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u108 (R u100 Z1846 100) 108),(R (R (R Z5541 u26 26) u90 90) u96 96),(R u108 (R u100 Z1846 100) 108),(R u108 (R u100 Z1846 100) 108)⟩,⟨(R u113 Z2743 113),(R Z6468 u104 104),(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨Z173,(R Z4024 u106 106),(R Z7446 u104 104),Z173⟩,⟨(R u24 Z988 24),Z5084,(R u24 Z988 24),(R u24 Z988 24)⟩,⟨(R u38 Z2046 38),(R Z5847 u106 106),(R u38 Z2046 38),(R u38 Z2046 38)⟩,⟨Z3018,(R Z6642 u104 104),Z3018,Z3018⟩⟩,⟨⟨Z380,(R (R Z4376 u26 26) u90 90),(R Z7741 u104 104),Z380⟩,⟨(R u24 Z1187 24),(R (R Z5230 u26 26) u90 90),(R u24 Z1187 24),(R u24 Z1187 24)⟩,⟨(R u38 Z2350 38),Z6066,(R u38 Z2350 38),(R u38 Z2350 38)⟩,⟨Z3203,(R Z6818 u94 94),Z3203,Z3203⟩⟩,⟨⟨(R u108 Z611 108),Z4748,(R u108 Z611 108),(R u108 Z611 108)⟩,⟨(R Z1418 u26 26),(R Z5400 u106 106),(R Z1418 u26 26),(R Z1418 u26 26)⟩,⟨(R u113 Z2538 113),Z6244,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3434,(R (R Z7020 u104 104) u118 118),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3767,Z7268,(R u65 Z32 65)⟩,⟨(R u113 (R u65 Z853 65) 113),(R Z4962 u87 87),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1891,(R (R Z5585 u26 26) u90 90),Z1891,Z1891⟩,⟨(R u127 Z2846 127),(R Z6518 u94 94),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u1 Z201 1),Z4116,(R Z7630 u118 118),(R u1 Z201 1)⟩,⟨Z1020,(R (R Z5111 u26 26) u90 90),Z1020,Z1020⟩,⟨(R Z2134 u106 106),Z5954,(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨Z3086,Z6698,Z3086,Z3086⟩⟩,⟨⟨(R u65 Z446 65),Z4468,Z7767,(R u65 Z446 65)⟩,⟨(R u24 Z1205 24),Z5288,(R u24 Z1205 24),(R u24 Z1205 24)⟩,⟨Z2367,Z6106,Z2367,Z2367⟩,⟨(R u127 Z3251 127),(R Z6865 u104 104),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z669,(R (R Z4785 u26 26) u90 90),Z669,Z669⟩,⟨(R Z1494 u94 94),(R (R Z5447 u87 87) u106 106),(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨(R u113 Z2575 113),Z6284,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3498,Z7109,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3848,(R Z7336 u104 104),(R u65 Z65 65)⟩,⟨(R Z915 u90 90),(R Z4991 u96 96),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R u38 Z1934 38),(R Z5655 u96 96),(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨(R u49 Z2920 49),Z6548,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u38 Z267 38),Z4224,(R Z7667 u104 104),(R u38 Z267 38)⟩,⟨(R u24 Z1077 24),(R Z5177 u106 106),(R u24 Z1077 24),(R u24 Z1077 24)⟩,⟨(R Z2212 u44 44),Z5990,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u108 Z3111 108),Z6731,(R u108 Z3111 108),(R u108 Z3111 108)⟩⟩,⟨⟨(R (R Z509 u90 90) u106 106),(R Z4544 u96 96),Z7814,(R (R Z509 u90 90) u106 106)⟩,⟨Z1287,(R Z5315 u87 87),Z1287,Z1287⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6158,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u63 Z3267 63),(R Z6921 u94 94),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨Z715,(R (R Z4823 u26 26) u90 90),Z715,Z715⟩,⟨(R Z1522 u26 26),(R (R Z5490 u87 87) u106 106),(R Z1522 u26 26),(R Z1522 u26 26)⟩,⟨(R u113 Z2634 113),Z6336,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3596,Z7134,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3881,Z7387,(R u65 Z118 65)⟩,⟨Z972,Z5044,Z972,Z972⟩,⟨Z1989,(R Z5746 u96 96),Z1989,Z1989⟩,⟨Z2965,(R Z6594 u118 118),Z2965,Z2965⟩⟩,⟨⟨(R u15 Z309 15),Z4298,(R (R Z7695 u94 94) u118 118),(R u15 Z309 15)⟩,⟨Z1094,Z5206,Z1094,Z1094⟩,⟨Z2312,Z6028,Z2312,Z2312⟩,⟨(R u127 Z3154 127),Z6764,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z567,Z4680,Z567,Z567⟩,⟨Z1389,(R (R Z5337 u26 26) u90 90),Z1389,Z1389⟩,⟨(R u49 Z2516 49),Z6198,(R u49 Z2516 49),(R u49 Z2516 49)⟩,⟨Z3318,(R Z6984 u94 94),Z3318,Z3318⟩⟩,⟨⟨(R u79 Z746 79),(R Z4885 u106 106),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5518 u26 26) u90 90),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2684,Z6426,Z2684,Z2684⟩,⟨Z3642,Z7162,Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3738,(R (R Z7241 u94 94) u104 104),(R u65 Z19 65)⟩,⟨(R u15 Z768 15),Z4933,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R u100 Z1854 100),(R (R Z5562 u26 26) u90 90),(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨(R u38 Z2756 38),Z6482,(R u38 Z2756 38),(R u38 Z2756 38)⟩⟩,⟨⟨Z178,Z4038,(R Z7470 u104 104),Z178⟩,⟨Z999,(R Z5090 u87 87),Z999,Z999⟩,⟨Z2086,Z5867,Z2086,Z2086⟩,⟨(R u127 Z3049 127),(R Z6652 u104 104),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),(R (R Z4404 u26 26) u90 90),Z7747,(R (R Z402 u88 88) u104 104)⟩,⟨(R u24 Z1191 24),(R (R Z5234 u26 26) u90 90),(R u24 Z1191 24),(R u24 Z1191 24)⟩,⟨Z2355,(R Z6076 u104 104),Z2355,Z2355⟩,⟨(R (R Z3225 u94 94) u118 118),(R (R Z6832 u94 94) u104 104),(R (R Z3225 u94 94) u118 118),(R (R Z3225 u94 94) u118 118)⟩⟩,⟨⟨(R u15 Z621 15),Z4767,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1430,Z5416,Z1430,Z1430⟩,⟨(R u49 Z2543 49),(R Z6252 u94 94),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3456,Z7041,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3793,(R Z7275 u104 104),(R u1 Z37 1)⟩,⟨(R Z885 u26 26),(R (R (R Z4968 u26 26) u90 90) u96 96),(R Z885 u26 26),(R Z885 u26 26)⟩,⟨(R Z1920 u102 102),(R (R Z5601 u96 96) u106 106),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨Z2871,(R (R Z6526 u94 94) u118 118),Z2871,Z2871⟩⟩,⟨⟨(R u65 Z221 65),(R (R Z4136 u26 26) u90 90),(R (R Z7641 u94 94) u118 118),(R u65 Z221 65)⟩,⟨Z1025,Z5124,Z1025,Z1025⟩,⟨Z2143,Z5962,Z2143,Z2143⟩,⟨(R Z3095 u44 44),Z6706,(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨Z459,(R Z4486 u106 106),(R Z7778 u104 104),Z459⟩,⟨(R Z1256 u26 26),(R Z5294 u106 106),(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨Z2384,Z6124,Z2384,Z2384⟩,⟨(R u127 Z3255 127),Z6873,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z689,Z4796,Z689,Z689⟩,⟨Z1499,(R Z5453 u87 87),Z1499,Z1499⟩,⟨Z2594,Z6292,Z2594,Z2594⟩,⟨Z3521,(R Z7116 u118 118),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3861,(R (R Z7346 u94 94) u104 104),(R u65 Z69 65)⟩,⟨Z940,(R Z5008 u96 96),Z940,Z940⟩,⟨(R u38 Z1938 38),Z5704,(R u38 Z1938 38),(R u38 Z1938 38)⟩,⟨(R u49 Z2930 49),Z6560,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨Z281,Z4236,(R Z7672 u104 104),Z281⟩,⟨Z1082,Z5187,Z1082,Z1082⟩,⟨Z2241,Z5998,Z2241,Z2241⟩,⟨Z3115,Z6738,Z3115,Z3115⟩⟩,⟨⟨(R u15 Z518 15),(R Z4624 u106 106),(R Z7822 u104 104),(R u15 Z518 15)⟩,⟨Z1349,(R Z5323 u87 87),Z1349,Z1349⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6168,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u63 Z3271 63),(R Z6930 u118 118),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R Z721 u94 94),(R Z4838 u96 96),(R Z721 u94 94),(R Z721 u94 94)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5500 u87 87),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨Z2647,Z6346,Z2647,Z2647⟩,⟨Z3614,(R Z7145 u104 104),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3885,(R Z7421 u118 118),(R u65 Z129 65)⟩,⟨(R u24 Z976 24),Z5052,(R u24 Z976 24),(R u24 Z976 24)⟩,⟨(R Z2025 u104 104),(R Z5750 u96 96),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R Z2987 u26 26),(R Z6604 u104 104),(R Z2987 u26 26),(R Z2987 u26 26)⟩⟩,⟨⟨(R u15 Z320 15),(R Z4322 u87 87),(R Z7708 u94 94),(R u15 Z320 15)⟩,⟨(R (R Z1125 u88 88) u118 118),(R Z5210 u87 87),(R (R Z1125 u88 88) u118 118),(R (R Z1125 u88 88) u118 118)⟩,⟨Z2319,Z6036,Z2319,Z2319⟩,⟨(R u127 Z3165 127),Z6771,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z579,Z4700,Z579,Z579⟩,⟨Z1394,Z5350,Z1394,Z1394⟩,⟨(R u113 Z2526 113),(R Z6206 u104 104),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3325,(R (R Z6990 u94 94) u118 118),Z3325,Z3325⟩⟩,⟨⟨(R u79 Z750 79),Z4898,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R (R Z5525 u26 26) u90 90) u106 106),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u100 Z2689 100),Z6438,(R u100 Z2689 100),(R u100 Z2689 100)⟩,⟨Z3671,Z7171,Z3671,Z3671⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3758,(R Z7250 u104 104),(R u65 Z23 65)⟩,⟨(R u79 Z789 79),(R Z4937 u87 87),(R u79 Z789 79),(R u79 Z789 79)⟩,⟨(R (R u100 Z1867 100) u104 104),(R (R (R Z5571 u26 26) u90 90) u106 106),(R (R u100 Z1867 100) u104 104),(R (R u100 Z1867 100) u104 104)⟩,⟨Z2775,Z6492,Z2775,Z2775⟩⟩,⟨⟨(R u100 Z183 100),(R (R Z4068 u26 26) u90 90),(R Z7488 u118 118),(R u100 Z183 100)⟩,⟨Z1006,(R Z5099 u87 87),Z1006,Z1006⟩,⟨Z2108,Z5874,Z2108,Z2108⟩,⟨(R u127 Z3061 127),(R Z6666 u118 118),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z406,(R Z4428 u96 96),(R Z7753 u104 104),Z406⟩,⟨(R u24 Z1195 24),Z5257,(R u24 Z1195 24),(R u24 Z1195 24)⟩,⟨(R u38 Z2359 38),Z6090,(R u38 Z2359 38),(R u38 Z2359 38)⟩,⟨(R (R Z3229 u94 94) u118 118),(R Z6841 u104 104),(R (R Z3229 u94 94) u118 118),(R (R Z3229 u94 94) u118 118)⟩⟩,⟨⟨(R u79 Z646 79),Z4771,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R (R Z1443 u90 90) u96 96),(R (R (R (R Z5424 u26 26) u87 87) u90 90) u106 106),(R (R Z1443 u90 90) u96 96),(R (R Z1443 u90 90) u96 96)⟩,⟨(R u49 Z2547 49),Z6260,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3465,Z7058,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3810,(R Z7288 u118 118),(R u1 Z41 1)⟩,⟨(R Z889 u26 26),(R (R Z4976 u26 26) u90 90),(R Z889 u26 26),(R Z889 u26 26)⟩,⟨(R u38 Z1926 38),(R Z5607 u96 96),(R u38 Z1926 38),(R u38 Z1926 38)⟩,⟨Z2880,(R Z6532 u94 94),Z2880,Z2880⟩⟩,⟨⟨(R u65 Z232 65),Z4160,Z7648,(R u65 Z232 65)⟩,⟨Z1058,(R Z5140 u96 96),Z1058,Z1058⟩,⟨Z2153,Z5970,Z2153,Z2153⟩,⟨(R u108 Z3100 108),Z6713,(R u108 Z3100 108),(R u108 Z3100 108)⟩⟩,⟨⟨Z481,Z4498,(R Z7797 u104 104),Z481⟩,⟨Z1273,Z5306,Z1273,Z1273⟩,⟨(R Z2397 u106 106),Z6134,(R Z2397 u106 106),(R Z2397 u106 106)⟩,⟨(R u127 Z3259 127),Z6884,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z696,(R (R Z4802 u87 87) u96 96),Z696,Z696⟩,⟨Z1508,(R (R Z5460 u87 87) u96 96),Z1508,Z1508⟩,⟨(R u49 Z2598 49),(R Z6308 u94 94),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3557,(R (R Z7121 u94 94) u104 104),Z3557,Z3557⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3868,Z7356,(R u1 Z89 1)⟩,⟨Z953,Z5030,Z953,Z953⟩,⟨(R u38 Z1942 38),(R Z5730 u96 96),(R u38 Z1942 38),(R u38 Z1942 38)⟩,⟨(R u113 Z2946 113),Z6568,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨Z290,(R Z4254 u87 87),(R Z7683 u118 118),Z290⟩,⟨Z1086,(R Z5193 u87 87),Z1086,Z1086⟩,⟨(R u108 (R u100 Z2277 100) 108),Z6006,(R u108 (R u100 Z2277 100) 108),(R u108 (R u100 Z2277 100) 108)⟩,⟨Z3124,Z6747,Z3124,Z3124⟩⟩,⟨⟨(R u79 Z543 79),Z4640,(R Z7831 u104 104),(R u79 Z543 79)⟩,⟨Z1366,(R (R Z5327 u26 26) u90 90),Z1366,Z1366⟩,⟨(R Z2477 u44 44),Z6182,(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨(R u127 Z3291 127),(R Z6939 u104 104),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u15 Z727 15),(R Z4857 u96 96),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5505 u87 87),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R Z2670 u36 36),Z6410,(R Z2670 u36 36),(R Z2670 u36 36)⟩,⟨Z3619,Z7151,Z3619,Z3619⟩⟩⟩,⟨⟨⟨Z158,Z3986,(R Z7427 u104 104),Z158⟩,⟨Z980,Z5061,Z980,Z980⟩,⟨(R u38 Z2032 38),(R Z5819 u106 106),(R u38 Z2032 38),(R u38 Z2032 38)⟩,⟨Z2992,Z6620,Z2992,Z2992⟩⟩,⟨⟨(R u79 Z341 79),(R Z4340 u87 87),(R (R Z7717 u94 94) u104 104),(R u79 Z341 79)⟩,⟨(R u24 Z1130 24),(R Z5218 u87 87),(R u24 Z1130 24),(R u24 Z1130 24)⟩,⟨Z2331,Z6044,Z2331,Z2331⟩,⟨Z3184,Z6776,Z3184,Z3184⟩⟩,⟨⟨(R u108 Z595 108),Z4720,(R u108 Z595 108),(R u108 Z595 108)⟩,⟨Z1402,(R Z5365 u96 96),Z1402,Z1402⟩,⟨(R u113 Z2530 113),Z6218,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3355,(R Z6999 u118 118),Z3355,Z3355⟩⟩,⟨⟨(R u79 Z754 79),(R (R Z4907 u26 26) u90 90),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R (R Z1763 u102 102) u106 106),(R (R Z5531 u26 26) u90 90),(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,⟨(R u100 Z2693 100),Z6448,(R u100 Z2693 100),(R u100 Z2693 100)⟩,⟨Z3682,Z7185,Z3682,Z3682⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3762,Z7256,(R u65 Z27 65)⟩,⟨(R u49 (R u1 Z827 1) 49),Z4949,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u38 Z1875 38),(R (R Z5578 u26 26) u90 90),(R u38 Z1875 38),(R u38 Z1875 38)⟩,⟨(R u63 Z2826 63),(R Z6500 u94 94),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u100 Z187 100),Z4092,(R Z7598 u104 104),(R u100 Z187 100)⟩,⟨Z1016,(R (R Z5103 u26 26) u90 90),Z1016,Z1016⟩,⟨Z2128,Z5887,Z2128,Z2128⟩,⟨Z3071,Z6690,Z3071,Z3071⟩⟩,⟨⟨(R u65 Z434 65),Z4452,Z7763,(R u65 Z434 65)⟩,⟨(R u24 Z1199 24),(R Z5265 u96 96),(R u24 Z1199 24),(R u24 Z1199 24)⟩,⟨(R u38 Z2363 38),Z6098,(R u38 Z2363 38),(R u38 Z2363 38)⟩,⟨(R u63 Z3247 63),Z6847,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u79 Z657 79),Z4781,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1452,(R (R (R Z5430 u26 26) u87 87) u90 90),Z1452,Z1452⟩,⟨(R u49 Z2551 49),Z6270,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3491,(R Z7071 u94 94),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3829,(R Z7296 u94 94),(R u1 Z45 1)⟩,⟨(R Z911 u90 90),(R Z4984 u106 106),(R Z911 u90 90),(R Z911 u90 90)⟩,⟨(R u38 Z1930 38),Z5647,(R u38 Z1930 38),(R u38 Z1930 38)⟩,⟨(R (R (R Z2909 u88 88) u104 104) u118 118),Z6540,(R (R (R Z2909 u88 88) u104 104) u118 118),(R (R (R Z2909 u88 88) u104 104) u118 118)⟩⟩,⟨⟨Z244,Z4188,(R Z7653 u104 104),Z244⟩,⟨(R Z1072 u87 87),Z5168,(R Z1072 u87 87),(R Z1072 u87 87)⟩,⟨(R Z2162 u44 44),Z5982,(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨(R u108 Z3107 108),(R Z6720 u94 94),(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨Z496,(R Z4522 u96 96),(R Z7802 u104 104),Z496⟩,⟨(R Z1282 u90 90),Z5310,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2401,(R Z6142 u104 104),Z2401,Z2401⟩,⟨(R u127 Z3263 127),(R Z6906 u94 94),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨Z706,(R Z4812 u87 87),Z706,Z706⟩,⟨Z1515,(R (R Z5481 u87 87) u106 106),Z1515,Z1515⟩,⟨(R u113 Z2623 113),Z6316,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3578,Z7129,Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3876,(R Z7363 u104 104),(R u1 Z104 1)⟩,⟨Z967,Z5034,Z967,Z967⟩,⟨(R u38 Z1949 38),(R (R Z5737 u96 96) u106 106),(R u38 Z1949 38),(R u38 Z1949 38)⟩,⟨(R u113 Z2955 113),(R Z6576 u104 104),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R Z298 u102 102),Z4268,(R (R Z7690 u94 94) u104 104),(R Z298 u102 102)⟩,⟨(R u24 Z1090 24),Z5200,(R u24 Z1090 24),(R u24 Z1090 24)⟩,⟨(R u108 (R u100 Z2288 100) 108),Z6018,(R u108 (R u100 Z2288 100) 108),(R u108 (R u100 Z2288 100) 108)⟩,⟨(R u63 Z3140 63),(R Z6757 u104 104),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u79 Z555 79),(R Z4660 u106 106),(R Z7849 u118 118),(R u79 Z555 79)⟩,⟨Z1376,(R (R (R Z5333 u26 26) u90 90) u106 106),Z1376,Z1376⟩,⟨(R u108 Z2493 108),(R Z6190 u94 94),(R u108 Z2493 108),(R u108 Z2493 108)⟩,⟨(R u127 Z3296 127),(R Z6975 u104 104),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨(R u79 Z742 79),Z4878,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u24 Z1623 24),(R (R (R Z5510 u26 26) u90 90) u96 96),(R u24 Z1623 24),(R u24 Z1623 24)⟩,⟨(R u100 Z2679 100),Z6418,(R u100 Z2679 100),(R u100 Z2679 100)⟩,⟨Z3635,(R (R Z7156 u104 104) u118 118),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R Z165 u36 36),Z4002,(R (R Z7437 u94 94) u104 104),(R Z165 u36 36)⟩,⟨Z984,Z5069,Z984,Z984⟩,⟨Z2039,Z5833,Z2039,Z2039⟩,⟨(R (R Z3014 u90 90) u106 106),Z6628,(R (R Z3014 u90 90) u106 106),(R (R Z3014 u90 90) u106 106)⟩⟩,⟨⟨(R u24 Z365 24),(R Z4356 u87 87),(R (R Z7730 u94 94) u118 118),(R u24 Z365 24)⟩,⟨(R u24 Z1183 24),(R (R Z5222 u26 26) u90 90),(R u24 Z1183 24),(R u24 Z1183 24)⟩,⟨Z2345,(R Z6058 u94 94),Z2345,Z2345⟩,⟨Z3197,(R Z6786 u104 104),Z3197,Z3197⟩⟩,⟨⟨(R u108 Z604 108),(R (R Z4737 u26 26) u90 90),(R u108 Z604 108),(R u108 Z604 108)⟩,⟨Z1412,(R Z5371 u96 96),Z1412,Z1412⟩,⟨(R u113 Z2534 113),(R Z6228 u118 118),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3417,(R Z7014 u118 118),Z3417,Z3417⟩⟩,⟨⟨(R u15 Z759 15),Z4919,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u100 Z1797 100),(R (R (R Z5537 u26 26) u90 90) u96 96),(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R u49 Z2707 49),Z6458,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3716,(R Z7200 u118 118),Z3716,Z3716⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3733,(R Z7236 u118 118),(R u1 Z10 1)⟩,⟨(R u15 Z764 15),Z4924,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R u100 Z1847 100),(R (R (R Z5559 u26 26) u90 90) u106 106),(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨(R u113 Z2744 113),Z6470,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u100 Z174 100),Z4028,Z7449,(R u100 Z174 100)⟩,⟨(R u24 Z989 24),Z5085,(R u24 Z989 24),(R u24 Z989 24)⟩,⟨Z2050,(R Z5849 u106 106),Z2050,Z2050⟩,⟨(R u63 Z3024 63),(R (R Z6646 u104 104) u118 118),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z390,(R (R (R Z4380 u26 26) u90 90) u96 96),Z7742,Z390⟩,⟨(R u24 Z1188 24),(R (R Z5231 u26 26) u90 90),(R u24 Z1188 24),(R u24 Z1188 24)⟩,⟨Z2351,Z6068,Z2351,Z2351⟩,⟨Z3209,(R Z6822 u104 104),Z3209,Z3209⟩⟩,⟨⟨Z612,(R (R Z4754 u26 26) u90 90),Z612,Z612⟩,⟨(R Z1420 u26 26),(R Z5402 u106 106),(R Z1420 u26 26),(R Z1420 u26 26)⟩,⟨(R u113 Z2540 113),Z6246,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3437,(R Z7021 u104 104),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3771,(R Z7270 u118 118),(R u65 Z34 65)⟩,⟨(R u113 (R u65 Z856 65) 113),(R Z4963 u87 87),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1911,(R Z5587 u96 96),Z1911,Z1911⟩,⟨(R u127 Z2849 127),(R Z6520 u94 94),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u1 Z207 1),Z4120,(R Z7633 u94 94),(R u1 Z207 1)⟩,⟨(R Z1021 u88 88),(R (R Z5112 u26 26) u90 90),(R Z1021 u88 88),(R Z1021 u88 88)⟩,⟨Z2135,Z5956,Z2135,Z2135⟩,⟨Z3089,Z6700,Z3089,Z3089⟩⟩,⟨⟨(R u65 Z449 65),(R Z4470 u96 96),(R Z7768 u118 118),(R u65 Z449 65)⟩,⟨(R u24 Z1208 24),Z5289,(R u24 Z1208 24),(R u24 Z1208 24)⟩,⟨(R u38 Z2368 38),Z6108,(R u38 Z2368 38),(R u38 Z2368 38)⟩,⟨(R u127 Z3252 127),(R Z6866 u104 104),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z671,(R Z4788 u96 96),Z671,Z671⟩,⟨(R Z1495 u94 94),(R Z5449 u87 87),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u113 Z2576 113),(R Z6286 u118 118),(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨Z3500,Z7110,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3854,Z7340,(R u65 Z66 65)⟩,⟨Z917,Z5000,Z917,Z917⟩,⟨(R u38 Z1935 38),(R Z5659 u96 96),(R u38 Z1935 38),(R u38 Z1935 38)⟩,⟨(R u49 Z2921 49),Z6554,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨Z268,(R Z4225 u106 106),(R Z7669 u104 104),Z268⟩,⟨(R u24 Z1078 24),Z5183,(R u24 Z1078 24),(R u24 Z1078 24)⟩,⟨(R Z2214 u44 44),Z5992,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3112,Z6732,Z3112,Z3112⟩⟩,⟨⟨(R (R Z510 u90 90) u106 106),(R Z4548 u96 96),(R Z7819 u104 104),(R (R Z510 u90 90) u106 106)⟩,⟨Z1341,(R (R Z5316 u87 87) u96 96),Z1341,Z1341⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z6162 u118 118),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u63 Z3268 63),Z6922,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R Z718 u94 94),(R (R Z4825 u26 26) u90 90),(R Z718 u94 94),(R Z718 u94 94)⟩,⟨(R Z1525 u26 26),(R (R Z5491 u87 87) u106 106),(R Z1525 u26 26),(R Z1525 u26 26)⟩,⟨(R u113 Z2635 113),Z6338,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3602,(R Z7135 u118 118),Z3602,Z3602⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3882,Z7392,(R u65 Z126 65)⟩,⟨Z973,Z5047,Z973,Z973⟩,⟨Z1990,(R Z5747 u96 96),Z1990,Z1990⟩,⟨Z2968,(R Z6596 u118 118),Z2968,Z2968⟩⟩,⟨⟨(R u15 Z314 15),Z4302,(R Z7696 u94 94),(R u15 Z314 15)⟩,⟨Z1096,Z5207,Z1096,Z1096⟩,⟨Z2313,Z6030,Z2313,Z2313⟩,⟨(R u127 Z3162 127),Z6767,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z568,Z4684,Z568,Z568⟩,⟨Z1390,(R (R Z5339 u26 26) u90 90),Z1390,Z1390⟩,⟨(R u49 Z2517 49),Z6200,(R u49 Z2517 49),(R u49 Z2517 49)⟩,⟨Z3319,(R (R Z6985 u94 94) u104 104),Z3319,Z3319⟩⟩,⟨⟨(R u79 Z747 79),(R Z4886 u106 106),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5519 u26 26) u90 90),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u100 Z2685 100),Z6428,(R u100 Z2685 100),(R u100 Z2685 100)⟩,⟨Z3644,(R Z7168 u118 118),Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3739,(R Z7245 u94 94),(R u65 Z20 65)⟩,⟨(R u79 Z785 79),Z4934,(R u79 Z785 79),(R u79 Z785 79)⟩,⟨(R u108 (R u100 Z1858 100) 108),(R (R Z5563 u26 26) u90 90),(R u108 (R u100 Z1858 100) 108),(R u108 (R u100 Z1858 100) 108)⟩,⟨(R u38 Z2761 38),(R Z6486 u118 118),(R u38 Z2761 38),(R u38 Z2761 38)⟩⟩,⟨⟨Z179,Z4040,(R (R Z7472 u104 104) u118 118),Z179⟩,⟨Z1000,(R (R Z5091 u87 87) u96 96),Z1000,Z1000⟩,⟨Z2089,Z5869,Z2089,Z2089⟩,⟨(R u127 Z3051 127),Z6660,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R (R Z403 u88 88) u104 104),(R (R Z4408 u26 26) u90 90),(R Z7750 u104 104),(R (R Z403 u88 88) u104 104)⟩,⟨(R u24 Z1192 24),(R Z5236 u96 96),(R u24 Z1192 24),(R u24 Z1192 24)⟩,⟨(R u38 Z2356 38),Z6078,(R u38 Z2356 38),(R u38 Z2356 38)⟩,⟨(R Z3226 u94 94),(R Z6836 u94 94),(R Z3226 u94 94),(R Z3226 u94 94)⟩⟩,⟨⟨(R u15 Z622 15),Z4768,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1440,(R (R (R Z5418 u26 26) u87 87) u90 90),Z1440,Z1440⟩,⟨(R u49 Z2544 49),Z6254,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3458,(R Z7046 u104 104),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3794,(R (R Z7276 u104 104) u118 118),(R u1 Z38 1)⟩,⟨(R Z886 u26 26),(R (R Z4971 u26 26) u90 90),(R Z886 u26 26),(R Z886 u26 26)⟩,⟨(R Z1922 u102 102),(R Z5604 u96 96),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u24 Z2872 24),(R (R Z6527 u94 94) u118 118),(R u24 Z2872 24),(R u24 Z2872 24)⟩⟩,⟨⟨(R u65 Z225 65),Z4140,Z7644,(R u65 Z225 65)⟩,⟨Z1045,Z5125,Z1045,Z1045⟩,⟨Z2144,Z5964,Z2144,Z2144⟩,⟨(R Z3096 u44 44),Z6708,(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨Z463,Z4492,(R Z7779 u104 104),Z463⟩,⟨(R Z1257 u26 26),(R Z5295 u106 106),(R Z1257 u26 26),(R Z1257 u26 26)⟩,⟨Z2390,(R Z6126 u94 94),Z2390,Z2390⟩,⟨(R u127 Z3256 127),Z6878,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z693,Z4797,Z693,Z693⟩,⟨Z1502,(R (R Z5456 u87 87) u96 96),Z1502,Z1502⟩,⟨(R u49 Z2595 49),Z6298,(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3547,Z7117,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3863,(R Z7350 u94 94),(R u65 Z70 65)⟩,⟨Z941,(R Z5009 u96 96),Z941,Z941⟩,⟨(R u38 Z1939 38),(R (R Z5725 u96 96) u106 106),(R u38 Z1939 38),(R u38 Z1939 38)⟩,⟨(R u49 Z2932 49),(R Z6562 u118 118),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z284,Z4240,Z7675,Z284⟩,⟨Z1083,Z5189,Z1083,Z1083⟩,⟨(R u108 (R u100 Z2273 100) 108),Z6000,(R u108 (R u100 Z2273 100) 108),(R u108 (R u100 Z2273 100) 108)⟩,⟨(R u108 Z3116 108),(R Z6741 u104 104),(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨(R u15 Z519 15),Z4628,(R Z7827 u104 104),(R u15 Z519 15)⟩,⟨Z1355,(R Z5324 u87 87),Z1355,Z1355⟩,⟨Z2454,Z6170,Z2454,Z2454⟩,⟨(R u63 Z3272 63),Z6931,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R Z722 u94 94),(R (R Z4852 u96 96) u106 106),(R Z722 u94 94),(R Z722 u94 94)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5502 u87 87),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2652,Z6348,Z2652,Z2652⟩,⟨Z3615,Z7146,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3886,(R Z7423 u94 94),(R u65 Z130 65)⟩,⟨(R u24 Z977 24),Z5054,(R u24 Z977 24),(R u24 Z977 24)⟩,⟨(R Z2027 u104 104),(R Z5751 u96 96),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R Z2989 u26 26),Z6608,(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨(R u79 Z328 79),(R Z4324 u87 87),(R (R Z7710 u94 94) u118 118),(R u79 Z328 79)⟩,⟨(R (R (R Z1126 u88 88) u94 94) u118 118),(R (R Z5211 u87 87) u96 96),(R (R (R Z1126 u88 88) u94 94) u118 118),(R (R (R Z1126 u88 88) u94 94) u118 118)⟩,⟨Z2326,Z6038,Z2326,Z2326⟩,⟨(R u127 Z3166 127),(R Z6772 u104 104),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R Z588 u44 44),Z4708,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨Z1399,(R Z5352 u96 96),Z1399,Z1399⟩,⟨(R u113 Z2527 113),(R Z6208 u104 104),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3327,Z6993,Z3327,Z3327⟩⟩,⟨⟨(R u79 Z751 79),Z4899,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5526 u26 26) u90 90),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u100 Z2690 100),(R Z6442 u118 118),(R u100 Z2690 100),(R u100 Z2690 100)⟩,⟨Z3672,Z7176,Z3672,Z3672⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3759,Z7253,(R u65 Z24 65)⟩,⟨(R u79 Z791 79),(R (R Z4938 u26 26) u90 90),(R u79 Z791 79),(R u79 Z791 79)⟩,⟨Z1871,(R (R Z5572 u26 26) u90 90),Z1871,Z1871⟩,⟨Z2806,(R Z6494 u94 94),Z2806,Z2806⟩⟩,⟨⟨Z184,Z4072,(R (R Z7586 u94 94) u118 118),Z184⟩,⟨Z1010,(R Z5100 u87 87),Z1010,Z1010⟩,⟨Z2121,Z5878,Z2121,Z2121⟩,⟨(R u127 Z3062 127),(R Z6668 u118 118),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u1 Z414 1),Z4440,Z7755,(R u1 Z414 1)⟩,⟨(R u24 Z1196 24),(R Z5260 u96 96),(R u24 Z1196 24),(R u24 Z1196 24)⟩,⟨Z2360,Z6092,Z2360,Z2360⟩,⟨(R u63 Z3233 63),Z6842,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u79 Z647 79),(R Z4773 u96 96),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R Z1445 u96 96),(R (R (R Z5427 u26 26) u87 87) u90 90),(R Z1445 u96 96),(R Z1445 u96 96)⟩,⟨(R u49 Z2548 49),Z6264,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3467,Z7062,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3813,(R Z7290 u118 118),(R u1 Z42 1)⟩,⟨Z902,(R (R Z4977 u26 26) u90 90),Z902,Z902⟩,⟨(R u38 Z1927 38),(R Z5625 u106 106),(R u38 Z1927 38),(R u38 Z1927 38)⟩,⟨(R (R Z2906 u104 104) u118 118),Z6534,(R (R Z2906 u104 104) u118 118),(R (R Z2906 u104 104) u118 118)⟩⟩,⟨⟨(R u65 Z237 65),(R Z4164 u106 106),Z7649,(R u65 Z237 65)⟩,⟨Z1069,(R Z5144 u96 96),Z1069,Z1069⟩,⟨Z2154,Z5972,Z2154,Z2154⟩,⟨Z3101,Z6714,Z3101,Z3101⟩⟩,⟨⟨(R Z483 u26 26),Z4500,(R Z7799 u104 104),(R Z483 u26 26)⟩,⟨Z1274,Z5307,Z1274,Z1274⟩,⟨(R Z2398 u102 102),Z6136,(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨(R u127 Z3260 127),(R Z6890 u94 94),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨Z697,(R Z4809 u87 87),Z697,Z697⟩,⟨Z1509,(R (R Z5461 u87 87) u96 96),Z1509,Z1509⟩,⟨(R u49 Z2610 49),Z6310,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3559,(R Z7125 u94 94),Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3873,Z7359,(R u1 Z90 1)⟩,⟨(R Z964 u87 87),Z5031,(R Z964 u87 87),(R Z964 u87 87)⟩,⟨(R u38 Z1943 38),(R Z5731 u96 96),(R u38 Z1943 38),(R u38 Z1943 38)⟩,⟨(R u113 Z2947 113),Z6570,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R Z295 u102 102),(R (R Z4258 u26 26) u90 90),(R Z7685 u118 118),(R Z295 u102 102)⟩,⟨(R u24 Z1087 24),(R (R Z5194 u26 26) u90 90),(R u24 Z1087 24),(R u24 Z1087 24)⟩,⟨(R u108 Z2278 108),Z6008,(R u108 Z2278 108),(R u108 Z2278 108)⟩,⟨(R u63 Z3127 63),Z6748,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u79 Z544 79),Z4648,(R (R Z7832 u104 104) u118 118),(R u79 Z544 79)⟩,⟨Z1369,(R (R Z5328 u26 26) u90 90),Z1369,Z1369⟩,⟨Z2478,Z6184,Z2478,Z2478⟩,⟨(R u127 Z3292 127),(R Z6944 u118 118),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u15 Z728 15),(R Z4858 u96 96),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u24 Z1617 24),(R Z5506 u87 87),(R u24 Z1617 24),(R u24 Z1617 24)⟩,⟨(R Z2671 u36 36),Z6412,(R Z2671 u36 36),(R Z2671 u36 36)⟩,⟨Z3620,(R Z7152 u104 104),Z3620,Z3620⟩⟩⟩,⟨⟨⟨Z162,(R Z3992 u87 87),(R Z7432 u118 118),Z162⟩,⟨(R u24 Z981 24),(R Z5062 u96 96),(R u24 Z981 24),(R u24 Z981 24)⟩,⟨(R u38 Z2033 38),(R Z5820 u106 106),(R u38 Z2033 38),(R u38 Z2033 38)⟩,⟨Z3002,(R Z6622 u118 118),Z3002,Z3002⟩⟩,⟨⟨(R u79 Z344 79),(R (R Z4344 u87 87) u106 106),(R (R Z7721 u94 94) u118 118),(R u79 Z344 79)⟩,⟨(R u24 Z1133 24),(R Z5219 u87 87),(R u24 Z1133 24),(R u24 Z1133 24)⟩,⟨Z2342,Z6050,Z2342,Z2342⟩,⟨Z3194,(R Z6777 u118 118),Z3194,Z3194⟩⟩,⟨⟨(R u108 Z600 108),Z4724,(R u108 Z600 108),(R u108 Z600 108)⟩,⟨Z1403,(R (R Z5366 u96 96) u106 106),Z1403,Z1403⟩,⟨(R u113 Z2531 113),Z6220,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3357,(R Z7009 u104 104),Z3357,Z3357⟩⟩,⟨⟨(R u79 Z755 79),Z4908,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R Z1788 u36 36),(R (R (R Z5534 u26 26) u90 90) u96 96),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2695,(R Z6450 u94 94),Z2695,Z2695⟩,⟨Z3684,(R Z7186 u118 118),Z3684,Z3684⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3763,(R Z7258 u104 104),(R u65 Z28 65)⟩,⟨(R u49 (R u1 Z830 1) 49),Z4950,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u38 Z1879 38),(R (R Z5581 u26 26) u90 90),(R u38 Z1879 38),(R u38 Z1879 38)⟩,⟨(R u127 Z2834 127),(R Z6504 u94 94),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨Z188,Z4098,(R Z7614 u104 104),Z188⟩,⟨(R Z1017 u88 88),(R (R (R Z5104 u26 26) u90 90) u96 96),(R Z1017 u88 88),(R Z1017 u88 88)⟩,⟨(R Z2130 u106 106),Z5890,(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨Z3073,Z6692,Z3073,Z3073⟩⟩,⟨⟨(R u65 Z437 65),Z4456,(R Z7764 u118 118),(R u65 Z437 65)⟩,⟨(R u24 Z1200 24),(R Z5266 u96 96),(R u24 Z1200 24),(R u24 Z1200 24)⟩,⟨Z2364,Z6100,Z2364,Z2364⟩,⟨(R u127 Z3248 127),(R Z6856 u104 104),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u79 Z658 79),Z4782,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1454,(R Z5431 u87 87),Z1454,Z1454⟩,⟨(R u113 Z2569 113),Z6272,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3493,(R Z7080 u118 118),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3830,(R Z7305 u118 118),(R u65 Z62 65)⟩,⟨(R Z912 u90 90),Z4987,(R Z912 u90 90),(R Z912 u90 90)⟩,⟨(R u38 Z1931 38),Z5648,(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨(R (R Z2910 u88 88) u104 104),(R Z6542 u104 104),(R (R Z2910 u88 88) u104 104),(R (R Z2910 u88 88) u104 104)⟩⟩,⟨⟨Z247,(R Z4196 u87 87),(R Z7660 u104 104),Z247⟩,⟨Z1074,Z5169,Z1074,Z1074⟩,⟨Z2189,Z5984,Z2189,Z2189⟩,⟨Z3108,(R Z6724 u104 104),Z3108,Z3108⟩⟩,⟨⟨(R Z506 u90 90),(R Z4534 u96 96),Z7804,(R Z506 u90 90)⟩,⟨(R Z1283 u90 90),Z5311,(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z6144 u104 104),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3264,Z6907,Z3264,Z3264⟩⟩,⟨⟨Z708,(R (R (R Z4815 u26 26) u90 90) u96 96),Z708,Z708⟩,⟨Z1516,(R Z5485 u87 87),Z1516,Z1516⟩,⟨(R u113 Z2624 113),Z6318,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3579,(R Z7130 u104 104),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3878,(R Z7375 u118 118),(R u65 Z115 65)⟩,⟨(R Z969 u87 87),(R Z5039 u106 106),(R Z969 u87 87),(R Z969 u87 87)⟩,⟨(R u38 Z1950 38),(R Z5740 u96 96),(R u38 Z1950 38),(R u38 Z1950 38)⟩,⟨(R u113 Z2956 113),Z6578,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R Z299 u102 102),(R Z4270 u96 96),(R Z7691 u94 94),(R Z299 u102 102)⟩,⟨(R u24 Z1091 24),(R Z5201 u106 106),(R u24 Z1091 24),(R u24 Z1091 24)⟩,⟨(R u108 (R Z2291 u106 106) 108),(R Z6022 u118 118),(R u108 (R Z2291 u106 106) 108),(R u108 (R Z2291 u106 106) 108)⟩,⟨(R u127 Z3151 127),Z6760,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u79 Z556 79),(R Z4664 u106 106),(R Z7851 u118 118),(R u79 Z556 79)⟩,⟨Z1381,(R (R Z5334 u26 26) u90 90),Z1381,Z1381⟩,⟨(R Z2504 u104 104),(R Z6192 u94 94),(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨(R u127 Z3298 127),(R Z6980 u118 118),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R u79 Z743 79),Z4879,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1629,(R (R Z5513 u26 26) u90 90),Z1629,Z1629⟩,⟨Z2680,Z6420,Z2680,Z2680⟩,⟨Z3637,(R Z7157 u104 104),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R Z166 u36 36),(R Z4006 u96 96),(R Z7441 u94 94),(R Z166 u36 36)⟩,⟨Z985,Z5070,Z985,Z985⟩,⟨Z2040,Z5835,Z2040,Z2040⟩,⟨(R (R Z3015 u90 90) u106 106),(R Z6632 u104 104),(R (R Z3015 u90 90) u106 106),(R (R Z3015 u90 90) u106 106)⟩⟩,⟨⟨Z366,(R Z4360 u87 87),(R (R Z7732 u94 94) u118 118),Z366⟩,⟨(R u24 Z1184 24),(R (R (R Z5224 u26 26) u90 90) u96 96),(R u24 Z1184 24),(R u24 Z1184 24)⟩,⟨Z2347,(R Z6060 u94 94),Z2347,Z2347⟩,⟨Z3198,Z6790,Z3198,Z3198⟩⟩,⟨⟨(R u108 Z606 108),(R Z4740 u96 96),(R u108 Z606 108),(R u108 Z606 108)⟩,⟨Z1413,(R Z5372 u96 96),Z1413,Z1413⟩,⟨(R u113 Z2535 113),Z6230,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3418,Z7015,Z3418,Z3418⟩⟩,⟨⟨(R u15 Z760 15),Z4920,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u100 Z1798 100),(R (R (R Z5538 u26 26) u90 90) u96 96),(R u100 Z1798 100),(R u100 Z1798 100)⟩,⟨(R u49 Z2719 49),Z6460,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3718,(R Z7220 u104 104),Z3718,Z3718⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3735,(R Z7238 u94 94),(R u1 Z12 1)⟩,⟨(R u15 Z765 15),(R Z4926 u96 96),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u108 (R u100 Z1852 100) 108),(R (R Z5560 u26 26) u90 90),(R u108 (R u100 Z1852 100) 108),(R u108 (R u100 Z1852 100) 108)⟩,⟨(R u113 Z2745 113),Z6472,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨Z175,Z4032,(R Z7451 u118 118),Z175⟩,⟨Z990,Z5087,Z990,Z990⟩,⟨Z2083,(R Z5851 u106 106),Z2083,Z2083⟩,⟨(R u63 Z3025 63),(R (R Z6648 u104 104) u118 118),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R Z400 u88 88),(R (R (R Z4396 u26 26) u90 90) u106 106),Z7744,(R Z400 u88 88)⟩,⟨(R u24 Z1189 24),(R (R Z5232 u26 26) u90 90),(R u24 Z1189 24),(R u24 Z1189 24)⟩,⟨(R u38 Z2353 38),Z6070,(R u38 Z2353 38),(R u38 Z2353 38)⟩,⟨Z3215,Z6826,Z3215,Z3215⟩⟩,⟨⟨Z618,(R Z4757 u96 96),Z618,Z618⟩,⟨Z1428,Z5412,Z1428,Z1428⟩,⟨Z2541,Z6248,Z2541,Z2541⟩,⟨Z3451,(R Z7032 u118 118),Z3451,Z3451⟩⟩⟩,⟨⟨⟨Z35,Z3773,(R Z7272 u104 104),Z35⟩,⟨(R u113 (R u65 Z857 65) 113),(R Z4964 u87 87),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R Z1918 u102 102),Z5596,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R Z2855 u87 87),(R Z6522 u94 94),(R Z2855 u87 87),(R Z2855 u87 87)⟩⟩,⟨⟨(R u1 Z211 1),(R Z4130 u87 87),(R Z7635 u94 94),(R u1 Z211 1)⟩,⟨(R Z1022 u88 88),(R (R Z5114 u26 26) u90 90),(R Z1022 u88 88),(R Z1022 u88 88)⟩,⟨Z2141,Z5958,Z2141,Z2141⟩,⟨(R Z3092 u44 44),(R Z6702 u118 118),(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨(R u65 Z452 65),Z4482,(R Z7769 u104 104),(R u65 Z452 65)⟩,⟨Z1235,(R Z5292 u106 106),Z1235,Z1235⟩,⟨Z2377,Z6110,Z2377,Z2377⟩,⟨(R u127 Z3253 127),(R (R Z6867 u104 104) u118 118),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z683,(R Z4792 u106 106),Z683,Z683⟩,⟨(R Z1496 u94 94),(R Z5450 u87 87),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u113 Z2577 113),(R Z6288 u118 118),(R u113 Z2577 113),(R u113 Z2577 113)⟩,⟨Z3501,(R Z7111 u104 104),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3858,(R Z7341 u118 118),(R u65 Z67 65)⟩,⟨Z922,(R Z5004 u96 96),Z922,Z922⟩,⟨(R u38 Z1936 38),(R Z5660 u96 96),(R u38 Z1936 38),(R u38 Z1936 38)⟩,⟨(R u49 Z2927 49),Z6556,(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨Z275,(R Z4228 u106 106),(R Z7670 u104 104),Z275⟩,⟨(R u24 Z1079 24),Z5184,(R u24 Z1079 24),(R u24 Z1079 24)⟩,⟨(R u108 Z2217 108),Z5994,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R u108 Z3113 108),Z6736,(R u108 Z3113 108),(R u108 Z3113 108)⟩⟩,⟨⟨(R (R Z511 u90 90) u106 106),(R Z4550 u96 96),(R Z7820 u104 104),(R (R Z511 u90 90) u106 106)⟩,⟨Z1343,(R Z5319 u87 87),Z1343,Z1343⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6164 u118 118),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u63 Z3269 63),(R Z6925 u104 104),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨Z719,(R Z4827 u96 96),Z719,Z719⟩,⟨(R Z1526 u26 26),(R (R Z5493 u87 87) u106 106),(R Z1526 u26 26),(R Z1526 u26 26)⟩,⟨(R u113 Z2636 113),(R Z6342 u118 118),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3604,Z7136,Z3604,Z3604⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3883,(R Z7395 u118 118),(R u65 Z127 65)⟩,⟨Z974,Z5048,Z974,Z974⟩,⟨Z2001,(R Z5748 u96 96),Z2001,Z2001⟩,⟨Z2977,Z6598,Z2977,Z2977⟩⟩,⟨⟨(R u15 Z315 15),(R (R (R Z4316 u26 26) u87 87) u90 90),(R (R Z7703 u94 94) u118 118),(R u15 Z315 15)⟩,⟨Z1108,(R (R (R Z5208 u26 26) u87 87) u90 90),Z1108,Z1108⟩,⟨Z2314,Z6032,Z2314,Z2314⟩,⟨(R u127 Z3163 127),(R Z6768 u94 94),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z576,Z4692,Z576,Z576⟩,⟨Z1392,(R Z5341 u96 96),Z1392,Z1392⟩,⟨(R u49 Z2524 49),Z6202,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3320,(R Z6986 u94 94),Z3320,Z3320⟩⟩,⟨⟨(R u79 Z748 79),Z4891,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5520 u26 26) u90 90),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2686,Z6434,Z2686,Z2686⟩,⟨Z3649,Z7169,Z3649,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3741,(R (R Z7246 u94 94) u118 118),(R u65 Z21 65)⟩,⟨(R u79 Z786 79),Z4935,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u108 (R u100 Z1859 100) 108),(R (R (R Z5567 u26 26) u90 90) u106 106),(R u108 (R u100 Z1859 100) 108),(R u108 (R u100 Z1859 100) 108)⟩,⟨(R u38 Z2767 38),(R Z6488 u118 118),(R u38 Z2767 38),(R u38 Z2767 38)⟩⟩,⟨⟨(R u100 Z180 100),Z4056,Z7478,(R u100 Z180 100)⟩,⟨Z1004,(R (R Z5095 u87 87) u106 106),Z1004,Z1004⟩,⟨Z2095,Z5870,Z2095,Z2095⟩,⟨(R u127 Z3056 127),Z6662,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R (R Z404 u88 88) u104 104),(R (R Z4412 u26 26) u90 90),(R Z7751 u104 104),(R (R Z404 u88 88) u104 104)⟩,⟨(R u24 Z1193 24),Z5245,(R u24 Z1193 24),(R u24 Z1193 24)⟩,⟨(R u38 Z2357 38),Z6080,(R u38 Z2357 38),(R u38 Z2357 38)⟩,⟨(R (R Z3227 u94 94) u118 118),(R (R Z6837 u94 94) u118 118),(R (R Z3227 u94 94) u118 118),(R (R Z3227 u94 94) u118 118)⟩⟩,⟨⟨(R u15 Z634 15),(R Z4769 u87 87),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R (R Z1441 u90 90) u96 96),(R (R (R Z5419 u26 26) u87 87) u90 90),(R (R Z1441 u90 90) u96 96),(R (R Z1441 u90 90) u96 96)⟩,⟨(R u49 Z2545 49),Z6256,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3460,(R Z7051 u118 118),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3799,(R Z7277 u104 104),(R u1 Z39 1)⟩,⟨Z887,(R (R (R Z4972 u26 26) u90 90) u106 106),Z887,Z887⟩,⟨Z1923,(R Z5605 u96 96),Z1923,Z1923⟩,⟨(R u24 Z2875 24),(R (R Z6528 u94 94) u118 118),(R u24 Z2875 24),(R u24 Z2875 24)⟩⟩,⟨⟨(R u65 Z226 65),Z4144,(R Z7645 u104 104),(R u65 Z226 65)⟩,⟨Z1048,Z5134,Z1048,Z1048⟩,⟨Z2145,Z5966,Z2145,Z2145⟩,⟨(R Z3097 u44 44),(R Z6710 u118 118),(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨Z472,Z4494,(R (R Z7780 u104 104) u118 118),Z472⟩,⟨(R Z1259 u26 26),(R Z5297 u106 106),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨(R (R Z2395 u102 102) u106 106),Z6130,(R (R Z2395 u102 102) u106 106),(R (R Z2395 u102 102) u106 106)⟩,⟨(R u127 Z3257 127),(R Z6881 u118 118),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z694,(R (R (R Z4799 u26 26) u87 87) u90 90),Z694,Z694⟩,⟨Z1503,(R (R (R Z5457 u87 87) u96 96) u106 106),Z1503,Z1503⟩,⟨(R u49 Z2596 49),Z6302,(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3553,(R Z7118 u94 94),Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3864,(R (R Z7351 u94 94) u118 118),(R u65 Z71 65)⟩,⟨Z951,(R Z5010 u96 96),Z951,Z951⟩,⟨(R u38 Z1940 38),(R Z5728 u96 96),(R u38 Z1940 38),(R u38 Z1940 38)⟩,⟨(R u113 Z2940 113),(R Z6564 u118 118),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨Z285,Z4244,(R Z7676 u118 118),Z285⟩,⟨Z1084,Z5190,Z1084,Z1084⟩,⟨(R u108 Z2275 108),(R Z6002 u104 104),(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨(R u108 Z3117 108),Z6742,(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩,⟨⟨(R u15 Z531 15),Z4632,(R (R Z7828 u104 104) u118 118),(R u15 Z531 15)⟩,⟨Z1363,(R Z5325 u87 87),Z1363,Z1363⟩,⟨(R Z2475 u44 44),Z6172,(R Z2475 u44 44),(R Z2475 u44 44)⟩,⟨(R u63 Z3273 63),(R Z6935 u94 94),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R Z723 u94 94),(R Z4855 u96 96),(R Z723 u94 94),(R Z723 u94 94)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5503 u87 87),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2656,Z6402,Z2656,Z2656⟩,⟨Z3616,Z7148,Z3616,Z3616⟩⟩⟩,⟨⟨⟨Z139,Z3976,Z7424,Z139⟩,⟨Z978,(R Z5058 u87 87),Z978,Z978⟩,⟨(R Z2028 u104 104),(R Z5817 u106 106),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R Z2990 u26 26),Z6616,(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨(R u79 Z331 79),(R (R Z4326 u87 87) u96 96),(R (R Z7715 u94 94) u104 104),(R u79 Z331 79)⟩,⟨(R (R Z1127 u94 94) u118 118),(R Z5214 u87 87),(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,⟨Z2329,Z6040,Z2329,Z2329⟩,⟨Z3175,Z6773,Z3175,Z3175⟩⟩,⟨⟨(R Z590 u44 44),Z4712,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨Z1400,Z5359,Z1400,Z1400⟩,⟨(R u113 Z2528 113),Z6210,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3351,(R Z6994 u104 104),Z3351,Z3351⟩⟩,⟨⟨(R u79 Z752 79),Z4901,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1712,(R (R Z5528 u26 26) u90 90),Z1712,Z1712⟩,⟨Z2691,(R Z6444 u118 118),Z2691,Z2691⟩,⟨Z3675,(R Z7177 u94 94),Z3675,Z3675⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3760,Z7254,(R u65 Z25 65)⟩,⟨(R u79 Z793 79),Z4939,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R u38 Z1873 38),(R (R Z5573 u26 26) u90 90),(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨(R u63 Z2814 63),(R Z6496 u94 94),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u100 Z185 100),Z4076,(R Z7590 u104 104),(R u100 Z185 100)⟩,⟨Z1011,(R Z5101 u87 87),Z1011,Z1011⟩,⟨Z2122,Z5879,Z2122,Z2122⟩,⟨(R u127 Z3063 127),Z6670,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u1 Z415 1),(R Z4444 u106 106),Z7756,(R u1 Z415 1)⟩,⟨(R u24 Z1197 24),(R (R Z5261 u96 96) u106 106),(R u24 Z1197 24),(R u24 Z1197 24)⟩,⟨Z2361,(R Z6094 u118 118),Z2361,Z2361⟩,⟨(R u63 Z3234 63),Z6845,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u79 Z648 79),Z4776,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R (R Z1446 u90 90) u96 96),(R (R (R Z5428 u26 26) u87 87) u90 90),(R (R Z1446 u90 90) u96 96),(R (R Z1446 u90 90) u96 96)⟩,⟨(R u49 Z2549 49),(R Z6266 u104 104),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3488,Z7065,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3814,Z7291,(R u1 Z43 1)⟩,⟨Z903,Z4979,Z903,Z903⟩,⟨(R u38 Z1928 38),(R Z5636 u106 106),(R u38 Z1928 38),(R u38 Z1928 38)⟩,⟨(R (R Z2907 u88 88) u118 118),Z6536,(R (R Z2907 u88 88) u118 118),(R (R Z2907 u88 88) u118 118)⟩⟩,⟨⟨(R u65 Z238 65),Z4168,(R Z7650 u118 118),(R u65 Z238 65)⟩,⟨(R Z1070 u87 87),(R Z5145 u96 96),(R Z1070 u87 87),(R Z1070 u87 87)⟩,⟨Z2155,Z5978,Z2155,Z2155⟩,⟨(R u108 Z3105 108),Z6715,(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩,⟨⟨(R Z484 u26 26),Z4502,(R Z7800 u104 104),(R Z484 u26 26)⟩,⟨Z1277,Z5308,Z1277,Z1277⟩,⟨(R (R Z2399 u102 102) u106 106),Z6138,(R (R Z2399 u102 102) u106 106),(R (R Z2399 u102 102) u106 106)⟩,⟨(R u127 Z3261 127),(R Z6899 u118 118),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨Z702,(R Z4810 u87 87),Z702,Z702⟩,⟨Z1510,(R (R Z5462 u87 87) u96 96),Z1510,Z1510⟩,⟨(R u113 Z2621 113),Z6312,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3572,(R (R Z7126 u94 94) u118 118),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3874,(R Z7360 u118 118),(R u1 Z91 1)⟩,⟨(R Z965 u87 87),Z5032,(R Z965 u87 87),(R Z965 u87 87)⟩,⟨(R u38 Z1944 38),(R (R Z5735 u96 96) u106 106),(R u38 Z1944 38),(R u38 Z1944 38)⟩,⟨(R u113 Z2952 113),Z6572,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R Z296 u102 102),(R (R Z4260 u26 26) u90 90),(R Z7687 u118 118),(R Z296 u102 102)⟩,⟨(R u24 Z1088 24),Z5196,(R u24 Z1088 24),(R u24 Z1088 24)⟩,⟨(R u108 (R u100 Z2285 100) 108),Z6014,(R u108 (R u100 Z2285 100) 108),(R u108 (R u100 Z2285 100) 108)⟩,⟨(R u63 Z3128 63),Z6752,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u79 Z550 79),(R Z4652 u106 106),Z7839,(R u79 Z550 79)⟩,⟨Z1371,(R (R (R Z5329 u26 26) u90 90) u96 96),Z1371,Z1371⟩,⟨(R Z2479 u44 44),Z6186,(R Z2479 u44 44),(R Z2479 u44 44)⟩,⟨(R u127 Z3293 127),(R Z6971 u94 94),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u15 Z731 15),(R Z4876 u106 106),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u24 Z1620 24),(R Z5507 u87 87),(R u24 Z1620 24),(R u24 Z1620 24)⟩,⟨(R Z2673 u36 36),Z6414,(R Z2673 u36 36),(R Z2673 u36 36)⟩,⟨Z3632,(R Z7154 u104 104),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),(R (R Z3996 u26 26) u90 90),(R Z7434 u94 94),(R Z163 u36 36)⟩,⟨(R u24 Z982 24),(R Z5066 u106 106),(R u24 Z982 24),(R u24 Z982 24)⟩,⟨(R u38 Z2034 38),Z5825,(R u38 Z2034 38),(R u38 Z2034 38)⟩,⟨(R Z3012 u106 106),(R Z6624 u118 118),(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨(R Z349 u87 87),(R Z4348 u87 87),(R Z7722 u94 94),(R Z349 u87 87)⟩,⟨Z1141,(R Z5220 u87 87),Z1141,Z1141⟩,⟨Z2343,Z6054,Z2343,Z2343⟩,⟨Z3195,Z6778,Z3195,Z3195⟩⟩,⟨⟨(R u108 Z601 108),Z4728,(R u108 Z601 108),(R u108 Z601 108)⟩,⟨Z1404,(R Z5369 u96 96),Z1404,Z1404⟩,⟨(R u113 Z2532 113),Z6222,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3359,Z7010,Z3359,Z3359⟩⟩,⟨⟨(R u79 Z757 79),(R Z4910 u96 96),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R Z1789 u36 36),(R (R (R (R Z5535 u26 26) u90 90) u96 96) u106 106),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2700,Z6454,Z2700,Z2700⟩,⟨Z3697,(R Z7191 u94 94),Z3697,Z3697⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3764,(R Z7263 u118 118),(R u65 Z29 65)⟩,⟨(R u49 (R u1 Z831 1) 49),(R (R (R Z4952 u26 26) u87 87) u90 90),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1885,(R (R Z5583 u26 26) u90 90),Z1885,Z1885⟩,⟨(R u127 Z2837 127),(R (R Z6506 u94 94) u104 104),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨Z194,Z4100,(R Z7615 u104 104),Z194⟩,⟨(R Z1018 u88 88),(R (R (R Z5108 u26 26) u90 90) u106 106),(R Z1018 u88 88),(R Z1018 u88 88)⟩,⟨(R Z2131 u106 106),Z5915,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨Z3082,(R Z6694 u118 118),Z3082,Z3082⟩⟩,⟨⟨(R u65 Z440 65),Z4460,Z7765,(R u65 Z440 65)⟩,⟨(R u24 Z1201 24),(R Z5267 u96 96),(R u24 Z1201 24),(R u24 Z1201 24)⟩,⟨(R u38 Z2365 38),Z6102,(R u38 Z2365 38),(R u38 Z2365 38)⟩,⟨(R u127 Z3249 127),(R Z6861 u118 118),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u79 Z659 79),Z4783,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1471,(R (R Z5432 u87 87) u96 96),Z1471,Z1471⟩,⟨(R u113 Z2570 113),Z6280,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3495,(R Z7107 u94 94),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3842,(R Z7332 u94 94),(R u65 Z63 65)⟩,⟨Z913,Z4988,Z913,Z913⟩,⟨(R u38 Z1932 38),Z5650,(R u38 Z1932 38),(R u38 Z1932 38)⟩,⟨(R (R (R Z2911 u88 88) u104 104) u118 118),(R Z6544 u104 104),(R (R (R Z2911 u88 88) u104 104) u118 118),(R (R (R Z2911 u88 88) u104 104) u118 118)⟩⟩,⟨⟨(R u38 Z262 38),(R (R Z4200 u26 26) u90 90),(R Z7665 u118 118),(R u38 Z262 38)⟩,⟨(R Z1075 u87 87),(R Z5173 u106 106),(R Z1075 u87 87),(R Z1075 u87 87)⟩,⟨Z2203,(R Z5986 u94 94),Z2203,Z2203⟩,⟨(R u108 Z3109 108),Z6728,(R u108 Z3109 108),(R u108 Z3109 108)⟩⟩,⟨⟨(R Z507 u106 106),(R Z4538 u96 96),Z7807,(R Z507 u106 106)⟩,⟨(R Z1285 u90 90),(R (R (R Z5313 u26 26) u87 87) u90 90),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6146,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 Z3265 63),(R Z6910 u104 104),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨Z710,(R (R (R Z4819 u26 26) u90 90) u106 106),Z710,Z710⟩,⟨Z1520,(R Z5486 u87 87),Z1520,Z1520⟩,⟨(R u113 Z2632 113),Z6326,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3585,Z7131,Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3879,(R Z7380 u104 104),(R u65 Z116 65)⟩,⟨Z970,(R Z5040 u106 106),Z970,Z970⟩,⟨Z1977,(R Z5741 u96 96),Z1977,Z1977⟩,⟨(R u113 Z2958 113),Z6580,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z300,Z4282,(R Z7693 u94 94),Z300⟩,⟨(R u24 Z1092 24),Z5204,(R u24 Z1092 24),(R u24 Z1092 24)⟩,⟨Z2295,(R Z6024 u118 118),Z2295,Z2295⟩,⟨(R u127 Z3152 127),Z6761,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u79 Z557 79),(R Z4672 u106 106),(R Z7852 u118 118),(R u79 Z557 79)⟩,⟨Z1382,(R (R Z5335 u26 26) u90 90),Z1382,Z1382⟩,⟨(R u49 Z2509 49),Z6194,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R Z3316 u96 96),Z6981,(R Z3316 u96 96),(R Z3316 u96 96)⟩⟩,⟨⟨(R u79 Z744 79),Z4880,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R (R Z5514 u26 26) u90 90) u106 106),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u100 Z2681 100),(R Z6422 u104 104),(R u100 Z2681 100),(R u100 Z2681 100)⟩,⟨Z3639,Z7159,Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R Z167 u36 36),(R Z4008 u96 96),(R (R Z7442 u94 94) u118 118),(R Z167 u36 36)⟩,⟨Z986,Z5072,Z986,Z986⟩,⟨(R u38 Z2044 38),(R Z5843 u106 106),(R u38 Z2044 38),(R u38 Z2044 38)⟩,⟨(R (R Z3016 u90 90) u106 106),(R Z6638 u104 104),(R (R Z3016 u90 90) u106 106),(R (R Z3016 u90 90) u106 106)⟩⟩,⟨⟨(R u24 Z369 24),(R Z4366 u87 87),(R Z7734 u104 104),(R u24 Z369 24)⟩,⟨(R u24 Z1185 24),(R (R Z5227 u26 26) u90 90),(R u24 Z1185 24),(R u24 Z1185 24)⟩,⟨Z2348,Z6062,Z2348,Z2348⟩,⟨Z3200,(R Z6791 u118 118),Z3200,Z3200⟩⟩,⟨⟨(R u108 Z607 108),Z4743,(R u108 Z607 108),(R u108 Z607 108)⟩,⟨Z1414,Z5393,Z1414,Z1414⟩,⟨(R u113 Z2536 113),Z6232,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3420,(R Z7016 u104 104),Z3420,Z3420⟩⟩,⟨⟨(R u15 Z761 15),Z4921,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u100 Z1800 100),(R (R (R Z5539 u26 26) u90 90) u96 96),(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨(R u113 Z2738 113),Z6462,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3719,(R Z7227 u94 94),Z3719,Z3719⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3737,(R Z7240 u94 94),(R u1 Z18 1)⟩,⟨(R u15 Z767 15),Z4929,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u108 (R u100 Z1853 100) 108),(R (R Z5561 u26 26) u90 90),(R u108 (R u100 Z1853 100) 108),(R u108 (R u100 Z1853 100) 108)⟩,⟨(R Z2750 u118 118),Z6480,(R Z2750 u118 118),(R Z2750 u118 118)⟩⟩,⟨⟨(R u100 Z177 100),Z4036,(R Z7466 u118 118),(R u100 Z177 100)⟩,⟨Z998,(R (R (R Z5088 u26 26) u87 87) u90 90),Z998,Z998⟩,⟨Z2084,Z5865,Z2084,Z2084⟩,⟨(R u63 Z3037 63),(R Z6650 u104 104),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R Z401 u104 104),(R (R Z4401 u26 26) u90 90),(R Z7746 u118 118),(R Z401 u104 104)⟩,⟨(R u24 Z1190 24),(R (R Z5233 u26 26) u90 90),(R u24 Z1190 24),(R u24 Z1190 24)⟩,⟨Z2354,Z6072,Z2354,Z2354⟩,⟨(R Z3224 u118 118),(R Z6829 u94 94),(R Z3224 u118 118),(R Z3224 u118 118)⟩⟩,⟨⟨(R u15 Z620 15),(R Z4761 u106 106),(R u15 Z620 15),(R u15 Z620 15)⟩,⟨Z1429,Z5415,Z1429,Z1429⟩,⟨(R u49 Z2542 49),(R Z6250 u94 94),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3452,(R Z7034 u118 118),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3774,(R Z7274 u104 104),(R u1 Z36 1)⟩,⟨Z864,(R (R Z4966 u26 26) u90 90),Z864,Z864⟩,⟨(R Z1919 u102 102),(R Z5600 u96 96),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨Z2859,(R (R Z6525 u94 94) u118 118),Z2859,Z2859⟩⟩,⟨⟨(R u1 Z213 1),(R Z4132 u87 87),(R (R Z7636 u94 94) u104 104),(R u1 Z213 1)⟩,⟨Z1023,(R Z5116 u96 96),Z1023,Z1023⟩,⟨Z2142,Z5960,Z2142,Z2142⟩,⟨(R Z3094 u44 44),(R Z6704 u118 118),(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨Z455,Z4484,(R Z7776 u104 104),Z455⟩,⟨Z1254,(R Z5293 u106 106),Z1254,Z1254⟩,⟨Z2378,Z6122,Z2378,Z2378⟩,⟨(R u127 Z3254 127),(R Z6868 u104 104),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z688,Z4795,Z688,Z688⟩,⟨(R Z1497 u94 94),(R Z5451 u87 87),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R Z2593 u118 118),Z6290,(R Z2593 u118 118),(R Z2593 u118 118)⟩,⟨Z3517,Z7115,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3860,(R Z7343 u94 94),(R u65 Z68 65)⟩,⟨Z935,(R (R Z5005 u96 96) u106 106),Z935,Z935⟩,⟨(R u38 Z1937 38),(R Z5661 u96 96),(R u38 Z1937 38),(R u38 Z1937 38)⟩,⟨(R u49 Z2929 49),Z6558,(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨Z276,Z4232,(R (R Z7671 u104 104) u118 118),Z276⟩,⟨(R u24 Z1080 24),Z5186,(R u24 Z1080 24),(R u24 Z1080 24)⟩,⟨(R u108 Z2219 108),Z5996,(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨(R u108 Z3114 108),(R Z6737 u94 94),(R u108 Z3114 108),(R u108 Z3114 108)⟩⟩,⟨⟨Z512,(R Z4621 u106 106),(R (R Z7821 u104 104) u118 118),Z512⟩,⟨Z1345,(R (R Z5320 u87 87) u106 106),Z1345,Z1345⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6166,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u63 Z3270 63),Z6929,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R Z720 u94 94),Z4835,(R Z720 u94 94),(R Z720 u94 94)⟩,⟨Z1553,(R Z5496 u87 87),Z1553,Z1553⟩,⟨Z2645,(R Z6344 u118 118),Z2645,Z2645⟩,⟨Z3613,(R Z7138 u104 104),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3884,Z7396,(R u65 Z128 65)⟩,⟨(R u24 Z975 24),Z5051,(R u24 Z975 24),(R u24 Z975 24)⟩,⟨(R Z2024 u104 104),(R Z5749 u96 96),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨Z2986,Z6600,Z2986,Z2986⟩⟩,⟨⟨(R u15 Z318 15),(R Z4320 u87 87),(R (R Z7705 u94 94) u104 104),(R u15 Z318 15)⟩,⟨(R (R (R Z1124 u88 88) u94 94) u118 118),(R Z5209 u87 87),(R (R (R Z1124 u88 88) u94 94) u118 118),(R (R (R Z1124 u88 88) u94 94) u118 118)⟩,⟨Z2318,Z6034,Z2318,Z2318⟩,⟨(R u127 Z3164 127),Z6769,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z577,Z4696,Z577,Z577⟩,⟨Z1393,Z5349,Z1393,Z1393⟩,⟨(R u113 Z2525 113),Z6204,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3324,(R Z6989 u94 94),Z3324,Z3324⟩⟩,⟨⟨(R u79 Z749 79),Z4895,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R (R Z5521 u26 26) u90 90) u96 96),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u100 Z2687 100),Z6436,(R u100 Z2687 100),(R u100 Z2687 100)⟩,⟨Z3651,(R Z7170 u118 118),Z3651,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3756,Z7249,(R u65 Z22 65)⟩,⟨(R u79 Z788 79),Z4936,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R u108 (R u100 Z1864 100) 108),(R (R (R Z5569 u26 26) u90 90) u106 106),(R u108 (R u100 Z1864 100) 108),(R u108 (R u100 Z1864 100) 108)⟩,⟨(R u38 Z2773 38),Z6490,(R u38 Z2773 38),(R u38 Z2773 38)⟩⟩,⟨⟨Z181,(R Z4064 u87 87),(R Z7486 u118 118),Z181⟩,⟨Z1005,(R Z5098 u87 87),Z1005,Z1005⟩,⟨Z2107,Z5872,Z2107,Z2107⟩,⟨(R u127 Z3057 127),Z6664,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R (R Z405 u88 88) u104 104),(R (R Z4419 u26 26) u90 90),(R (R Z7752 u104 104) u118 118),(R (R Z405 u88 88) u104 104)⟩,⟨(R u24 Z1194 24),(R Z5247 u96 96),(R u24 Z1194 24),(R u24 Z1194 24)⟩,⟨Z2358,Z6088,Z2358,Z2358⟩,⟨(R (R Z3228 u94 94) u118 118),Z6840,(R (R Z3228 u94 94) u118 118),(R (R Z3228 u94 94) u118 118)⟩⟩,⟨⟨(R u79 Z645 79),(R (R Z4770 u26 26) u90 90),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R (R Z1442 u90 90) u96 96),(R (R (R (R Z5420 u26 26) u87 87) u90 90) u96 96),(R (R Z1442 u90 90) u96 96),(R (R Z1442 u90 90) u96 96)⟩,⟨(R u49 Z2546 49),Z6258,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3463,(R Z7057 u94 94),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3800,Z7287,(R u1 Z40 1)⟩,⟨(R Z888 u26 26),(R (R Z4975 u26 26) u90 90),(R Z888 u26 26),(R Z888 u26 26)⟩,⟨(R u38 Z1925 38),(R Z5606 u96 96),(R u38 Z1925 38),(R u38 Z1925 38)⟩,⟨(R u24 Z2878 24),(R Z6530 u94 94),(R u24 Z2878 24),(R u24 Z2878 24)⟩⟩,⟨⟨(R u65 Z227 65),(R Z4146 u96 96),Z7646,(R u65 Z227 65)⟩,⟨Z1057,Z5135,Z1057,Z1057⟩,⟨Z2146,Z5968,Z2146,Z2146⟩,⟨Z3099,(R Z6712 u118 118),Z3099,Z3099⟩⟩,⟨⟨(R Z480 u26 26),Z4496,(R Z7781 u104 104),(R Z480 u26 26)⟩,⟨(R Z1260 u26 26),Z5303,(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨(R (R Z2396 u102 102) u106 106),Z6132,(R (R Z2396 u102 102) u106 106),(R (R Z2396 u102 102) u106 106)⟩,⟨(R u127 Z3258 127),Z6882,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨Z695,(R Z4800 u87 87),Z695,Z695⟩,⟨Z1504,(R (R Z5459 u87 87) u96 96),Z1504,Z1504⟩,⟨(R u49 Z2597 49),(R Z6306 u94 94),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3555,(R Z7120 u94 94),Z3555,Z3555⟩⟩⟩,⟨⟨⟨Z88,Z3866,(R Z7355 u104 104),Z88⟩,⟨Z952,(R Z5029 u106 106),Z952,Z952⟩,⟨(R u38 Z1941 38),(R Z5729 u96 96),(R u38 Z1941 38),(R u38 Z1941 38)⟩,⟨(R u113 Z2943 113),Z6566,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨Z287,Z4252,Z7677,Z287⟩,⟨Z1085,Z5191,Z1085,Z1085⟩,⟨(R u108 (R u100 Z2276 100) 108),(R Z6004 u104 104),(R u108 (R u100 Z2276 100) 108),(R u108 (R u100 Z2276 100) 108)⟩,⟨Z3119,Z6745,Z3119,Z3119⟩⟩,⟨⟨(R u79 Z539 79),Z4636,(R Z7829 u104 104),(R u79 Z539 79)⟩,⟨Z1364,(R Z5326 u87 87),Z1364,Z1364⟩,⟨(R Z2476 u44 44),Z6174,(R Z2476 u44 44),(R Z2476 u44 44)⟩,⟨(R u63 Z3274 63),Z6936,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u15 Z726 15),(R Z4856 u96 96),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5504 u87 87),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2669,(R Z6406 u94 94),Z2669,Z2669⟩,⟨Z3618,(R Z7150 u118 118),Z3618,Z3618⟩⟩⟩,⟨⟨⟨Z141,Z3980,Z7426,Z141⟩,⟨Z979,(R (R Z5059 u26 26) u90 90),Z979,Z979⟩,⟨Z2029,(R Z5818 u106 106),Z2029,Z2029⟩,⟨(R Z2991 u26 26),Z6618,(R Z2991 u26 26),(R Z2991 u26 26)⟩⟩,⟨⟨(R u79 Z335 79),(R (R Z4328 u87 87) u96 96),(R (R (R Z7716 u94 94) u104 104) u118 118),(R u79 Z335 79)⟩,⟨(R (R (R Z1128 u88 88) u94 94) u118 118),(R (R Z5215 u87 87) u106 106),(R (R (R Z1128 u88 88) u94 94) u118 118),(R (R (R Z1128 u88 88) u94 94) u118 118)⟩,⟨Z2330,Z6042,Z2330,Z2330⟩,⟨Z3177,Z6775,Z3177,Z3177⟩⟩,⟨⟨Z593,Z4716,Z593,Z593⟩,⟨Z1401,Z5360,Z1401,Z1401⟩,⟨(R u113 Z2529 113),Z6212,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3352,Z6997,Z3352,Z3352⟩⟩,⟨⟨(R u79 Z753 79),Z4902,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R Z1736 u36 36),(R (R Z5529 u26 26) u90 90),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u100 Z2692 100),Z6446,(R u100 Z2692 100),(R u100 Z2692 100)⟩,⟨Z3680,(R Z7181 u104 104),Z3680,Z3680⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3761,(R Z7255 u118 118),(R u65 Z26 65)⟩,⟨(R u49 (R u1 Z821 1) 49),(R Z4941 u96 96),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u38 Z1874 38),(R (R Z5574 u26 26) u90 90),(R u38 Z1874 38),(R u38 Z1874 38)⟩,⟨(R u63 Z2815 63),(R Z6498 u94 94),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u100 Z186 100),(R Z4080 u96 96),Z7593,(R u100 Z186 100)⟩,⟨Z1012,(R (R Z5102 u26 26) u90 90),Z1012,Z1012⟩,⟨Z2125,Z5886,Z2125,Z2125⟩,⟨Z3068,Z6672,Z3068,Z3068⟩⟩,⟨⟨(R u1 Z426 1),Z4448,Z7758,(R u1 Z426 1)⟩,⟨(R u24 Z1198 24),(R Z5264 u96 96),(R u24 Z1198 24),(R u24 Z1198 24)⟩,⟨(R u38 Z2362 38),(R Z6096 u118 118),(R u38 Z2362 38),(R u38 Z2362 38)⟩,⟨(R u63 Z3237 63),(R Z6846 u118 118),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u79 Z656 79),Z4780,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1447,(R (R (R Z5429 u26 26) u87 87) u90 90),Z1447,Z1447⟩,⟨(R u49 Z2550 49),(R Z6268 u104 104),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3489,Z7067,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3823,(R Z7292 u118 118),(R u1 Z44 1)⟩,⟨Z906,(R Z4980 u96 96),Z906,Z906⟩,⟨(R u38 Z1929 38),Z5640,(R u38 Z1929 38),(R u38 Z1929 38)⟩,⟨(R (R (R Z2908 u88 88) u104 104) u118 118),Z6538,(R (R (R Z2908 u88 88) u104 104) u118 118),(R (R (R Z2908 u88 88) u104 104) u118 118)⟩⟩,⟨⟨(R u65 Z239 65),Z4180,Z7651,(R u65 Z239 65)⟩,⟨(R Z1071 u87 87),(R Z5146 u96 96),(R Z1071 u87 87),(R Z1071 u87 87)⟩,⟨Z2156,Z5980,Z2156,Z2156⟩,⟨Z3106,Z6719,Z3106,Z3106⟩⟩,⟨⟨Z486,Z4512,(R (R Z7801 u104 104) u118 118),Z486⟩,⟨Z1280,Z5309,Z1280,Z1280⟩,⟨(R (R Z2400 u102 102) u106 106),Z6140,(R (R Z2400 u102 102) u106 106),(R (R Z2400 u102 102) u106 106)⟩,⟨(R u127 Z3262 127),Z6902,(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩,⟨⟨Z704,(R Z4811 u87 87),Z704,Z704⟩,⟨Z1514,(R (R Z5463 u87 87) u96 96),Z1514,Z1514⟩,⟨(R u113 Z2622 113),Z6314,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3575,(R Z7127 u94 94),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3875,Z7361,(R u1 Z92 1)⟩,⟨(R Z966 u87 87),Z5033,(R Z966 u87 87),(R Z966 u87 87)⟩,⟨(R u38 Z1946 38),(R (R Z5736 u96 96) u106 106),(R u38 Z1946 38),(R u38 Z1946 38)⟩,⟨(R u113 Z2953 113),(R Z6574 u104 104),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R Z297 u102 102),Z4266,(R Z7689 u94 94),(R Z297 u102 102)⟩,⟨(R u24 Z1089 24),(R Z5197 u96 96),(R u24 Z1089 24),(R u24 Z1089 24)⟩,⟨(R u108 (R u100 Z2286 100) 108),Z6016,(R u108 (R u100 Z2286 100) 108),(R u108 (R u100 Z2286 100) 108)⟩,⟨(R u63 Z3138 63),(R Z6753 u94 94),(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩,⟨⟨(R u79 Z551 79),(R Z4656 u106 106),Z7841,(R u79 Z551 79)⟩,⟨Z1375,(R (R Z5332 u26 26) u90 90),Z1375,Z1375⟩,⟨(R u108 Z2492 108),Z6188,(R u108 Z2492 108),(R u108 Z2492 108)⟩,⟨(R u127 Z3295 127),Z6972,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u15 Z741 15),Z4877,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u24 Z1621 24),(R (R Z5509 u26 26) u90 90),(R u24 Z1621 24),(R u24 Z1621 24)⟩,⟨Z2678,Z6416,Z2678,Z2678⟩,⟨Z3633,(R Z7155 u104 104),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),Z4000,(R Z7435 u94 94),(R Z164 u36 36)⟩,⟨(R u24 Z983 24),Z5068,(R u24 Z983 24),(R u24 Z983 24)⟩,⟨Z2038,Z5832,Z2038,Z2038⟩,⟨(R Z3013 u90 90),Z6626,(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨Z353,(R Z4352 u87 87),(R (R Z7728 u94 94) u118 118),Z353⟩,⟨Z1142,(R Z5221 u87 87),Z1142,Z1142⟩,⟨Z2344,Z6056,Z2344,Z2344⟩,⟨Z3196,(R Z6782 u94 94),Z3196,Z3196⟩⟩,⟨⟨Z602,(R Z4736 u87 87),Z602,Z602⟩,⟨Z1411,(R Z5370 u96 96),Z1411,Z1411⟩,⟨(R u113 Z2533 113),(R Z6226 u118 118),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3378,Z7012,Z3378,Z3378⟩⟩,⟨⟨Z758,Z4917,Z758,Z758⟩,⟨(R u100 Z1796 100),(R (R (R Z5536 u26 26) u90 90) u96 96),(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R u49 Z2706 49),Z6456,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3710,(R Z7195 u104 104),Z3710,Z3710⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3765,(R Z7265 u104 104),(R u65 Z30 65)⟩,⟨(R u113 (R u65 Z847 65) 113),(R (R Z4955 u87 87) u96 96),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨Z1887,(R (R Z5584 u26 26) u90 90),Z1887,Z1887⟩,⟨(R u127 Z2840 127),(R Z6510 u94 94),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u1 Z200 1),Z4112,(R (R Z7616 u104 104) u118 118),(R u1 Z200 1)⟩,⟨(R Z1019 u88 88),(R (R Z5109 u26 26) u90 90),(R Z1019 u88 88),(R Z1019 u88 88)⟩,⟨(R Z2133 u106 106),Z5918,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨Z3084,(R Z6696 u118 118),Z3084,Z3084⟩⟩,⟨⟨(R u65 Z441 65),Z4464,(R Z7766 u118 118),(R u65 Z441 65)⟩,⟨(R u24 Z1202 24),(R Z5285 u106 106),(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨(R u38 Z2366 38),Z6104,(R u38 Z2366 38),(R u38 Z2366 38)⟩,⟨(R u127 Z3250 127),(R Z6863 u104 104),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u79 Z660 79),(R Z4784 u87 87),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1490,(R Z5440 u87 87),Z1490,Z1490⟩,⟨(R u113 Z2571 113),Z6282,(R u113 Z2571 113),(R u113 Z2571 113)⟩,⟨Z3496,Z7108,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3847,Z7333,(R u65 Z64 65)⟩,⟨(R Z914 u90 90),Z4989,(R Z914 u90 90),(R Z914 u90 90)⟩,⟨(R u38 Z1933 38),Z5651,(R u38 Z1933 38),(R u38 Z1933 38)⟩,⟨Z2912,Z6546,Z2912,Z2912⟩⟩,⟨⟨(R u38 Z263 38),Z4204,Z7666,(R u38 Z263 38)⟩,⟨Z1076,(R Z5174 u106 106),Z1076,Z1076⟩,⟨Z2204,(R Z5988 u94 94),Z2204,Z2204⟩,⟨Z3110,(R Z6729 u118 118),Z3110,Z3110⟩⟩,⟨⟨(R (R Z508 u90 90) u106 106),(R Z4542 u96 96),(R Z7813 u118 118),(R (R Z508 u90 90) u106 106)⟩,⟨(R Z1286 u90 90),(R Z5314 u87 87),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6156,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u63 Z3266 63),(R Z6915 u118 118),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z712,(R (R Z4822 u26 26) u90 90),Z712,Z712⟩,⟨(R Z1521 u26 26),(R (R Z5489 u87 87) u106 106),(R Z1521 u26 26),(R Z1521 u26 26)⟩,⟨(R u113 Z2633 113),Z6334,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3586,Z7133,Z3586,Z3586⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3880,(R (R Z7381 u104 104) u118 118),(R u65 Z117 65)⟩,⟨(R u24 Z971 24),Z5043,(R u24 Z971 24),(R u24 Z971 24)⟩,⟨Z1978,(R Z5744 u96 96),Z1978,Z1978⟩,⟨Z2961,Z6590,Z2961,Z2961⟩⟩,⟨⟨(R u15 Z308 15),Z4294,(R Z7694 u94 94),(R u15 Z308 15)⟩,⟨Z1093,Z5205,Z1093,Z1093⟩,⟨Z2300,Z6026,Z2300,Z2300⟩,⟨(R u127 Z3153 127),(R Z6762 u118 118),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z565,Z4676,Z565,Z565⟩,⟨Z1388,(R (R Z5336 u26 26) u90 90),Z1388,Z1388⟩,⟨(R u49 Z2515 49),Z6196,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3317,(R Z6982 u94 94),Z3317,Z3317⟩⟩,⟨⟨(R u79 Z745 79),Z4881,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5517 u26 26) u90 90),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u100 Z2683 100),(R Z6424 u104 104),(R u100 Z2683 100),(R u100 Z2683 100)⟩,⟨Z3641,Z7160,Z3641,Z3641⟩⟩⟩,⟨⟨⟨Z172,Z4020,(R Z7443 u94 94),Z172⟩,⟨(R u24 Z987 24),(R (R Z5074 u26 26) u90 90),(R u24 Z987 24),(R u24 Z987 24)⟩,⟨(R u38 Z2045 38),(R Z5846 u106 106),(R u38 Z2045 38),(R u38 Z2045 38)⟩,⟨(R (R Z3017 u90 90) u106 106),(R Z6640 u104 104),(R (R Z3017 u90 90) u106 106),(R (R Z3017 u90 90) u106 106)⟩⟩,⟨⟨(R u24 Z372 24),(R Z4368 u87 87),Z7740,(R u24 Z372 24)⟩,⟨(R u24 Z1186 24),(R (R Z5229 u26 26) u90 90),(R u24 Z1186 24),(R u24 Z1186 24)⟩,⟨Z2349,Z6064,Z2349,Z2349⟩,⟨Z3201,(R Z6811 u104 104),Z3201,Z3201⟩⟩,⟨⟨(R u108 Z610 108),(R Z4744 u106 106),(R u108 Z610 108),(R u108 Z610 108)⟩,⟨(R Z1415 u26 26),Z5394,(R Z1415 u26 26),(R Z1415 u26 26)⟩,⟨(R u113 Z2537 113),Z6242,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3432,(R Z7018 u104 104),Z3432,Z3432⟩⟩,⟨⟨(R u15 Z762 15),(R Z4922 u87 87),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1817,(R (R (R Z5540 u26 26) u90 90) u96 96),Z1817,Z1817⟩,⟨(R u113 Z2739 113),(R Z6466 u104 104),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3722,(R Z7231 u104 104),Z3722,Z3722⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27946 ok27946)
