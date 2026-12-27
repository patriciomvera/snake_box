import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1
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
private def s31938 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3473723) (lf 9002839868166017318962) (lf 57349)) (node (lf 1400995) (lf 918813493921415184) (lf 1400995) (lf 1400995)) (node (lf 12027664488512300269574) (lf 131953073193006) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 7449731119) (lf 7969741112153366380552) (lf 7449731119) (lf 7449731119))) (node (node (lf 9739988966106397196292) (lf 3342691) (lf 945864778902454332) (lf 9739988966106397196292)) (node (lf 11745452199) (lf 918839882200645656) (lf 11745452199) (lf 11745452199)) (node (lf 100949364644899552838074382) (lf 9298086860234290741312) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 8121147495) (lf 6789149498030877360148) (lf 8121147495) (lf 8121147495))) (node (node (lf 1543675923) (lf 107214463729688) (lf 1543675923) (lf 1543675923)) (node (lf 134702322458773) (lf 1135017067730141212) (lf 134702322458773) (lf 134702322458773)) (node (lf 1126020867820241098) (lf 9150666042126304673878) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 114852675792889672121417788) (lf 747687702123823140) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 10537361547) (lf 837769597188259894) (lf 10537361547) (lf 10537361547)) (node (lf 1126004372998078618) (lf 13825065000) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 7047258181) (lf 972885278027612228) (lf 7047258181) (lf 7047258181)) (node (lf 3178773) (lf 9002776811174164250662) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1204359) (lf 3293509) (lf 9002893911361545863218) (lf 1204359)) (node (lf 30239321546759) (lf 13422952464) (lf 30239321546759) (lf 30239321546759)) (node (lf 110514274869385) (lf 113261777895476) (lf 110514274869385) (lf 110514274869385)) (node (lf 70926084186217) (lf 801715507442368520) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 5033517067) (lf 3408241) (lf 120953259130940) (lf 5033517067)) (node (lf 1466419) (lf 1135019264605519896) (lf 1466419) (lf 1466419)) (node (lf 184725470298128) (lf 13826064462) (lf 184725470298128) (lf 184725470298128)) (node (lf 70926621122665) (lf 7231925398996240449556) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 1220629) (lf 981874339434151964) (lf 1220629) (lf 1220629)) (node (lf 101717107859607) (lf 113254932512808) (lf 101717107859607) (lf 101717107859607)) (node (lf 16980353243) (lf 81368088805396) (lf 16980353243) (lf 16980353243)) (node (lf 974943) (lf 801730900605157412) (lf 974943) (lf 974943))) (node (node (lf 10478164998020239958042) (lf 1135009371618508858) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 35738221912093) (lf 109962840096812) (lf 35738221912093) (lf 35738221912093)) (node (lf 6912794663) (lf 1098989367538212938) (lf 6912794663) (lf 6912794663)) (node (lf 3522845) (lf 1098969576328626214) (lf 3522845) (lf 3522845)))) (node (node (node (lf 10000343173) (lf 3260753) (lf 891813885987225656) (lf 10000343173)) (node (lf 57727112241161) (lf 100059182333976) (lf 57727112241161) (lf 57727112241161)) (node (lf 99740291233317385788735498) (lf 1117002670965456950) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16846332147) (lf 1098953083654209544) (lf 16846332147) (lf 16846332147))) (node (node (lf 918820095555354756) (lf 3539321) (lf 990899677141106756) (lf 918820095555354756)) (node (lf 8929061901273685835922) (lf 819740897712603164) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 103367511432038939215151126) (lf 9150512914241415659596) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 141303956054201) (lf 909808493555843092) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 98966516703364) (lf 119857706909736) (lf 98966516703364) (lf 98966516703364)) (node (lf 66524279136297) (lf 1080962874132037672) (lf 66524279136297) (lf 66524279136297)) (node (lf 140752254075040) (lf 990882084351082532) (lf 140752254075040) (lf 140752254075040)) (node (lf 8658034801) (lf 90167201726500) (lf 8658034801) (lf 8658034801))) (node (node (lf 778267) (lf 1080976073842098252) (lf 778267) (lf 778267)) (node (lf 1564847) (lf 109964048203820) (lf 1564847) (lf 1564847)) (node (lf 13282196226605860028456) (lf 134148204101727) (lf 13282196226605860028456) (lf 13282196226605860028456)) (node (lf 3424553) (lf 828755796904312874) (lf 3424553) (lf 3424553)))) (node (node (node (lf 10134560903) (lf 3342681) (lf 972878681561825336) (lf 10134560903)) (node (lf 1053944578863022218) (lf 138546786959384) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 7315497035) (lf 136351925076026) (lf 7315497035) (lf 7315497035)) (node (lf 13724936101522781798452) (lf 9003001974662858768392) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 13892722831) (lf 734172510832263184) (lf 1098989367538319434) (lf 13892722831)) (node (lf 64325255864357) (lf 7084360458003596869660) (lf 64325255864357) (lf 64325255864357)) (node (lf 14564384969) (lf 136353267253326) (lf 14564384969) (lf 14564384969)) (node (lf 16846315707) (lf 8117477200926966628372) (lf 16846315707) (lf 16846315707))) (node (node (lf 48929945329673) (lf 119857706909740) (lf 48929945329673) (lf 48929945329673)) (node (lf 105565532897460) (lf 1080969471201902632) (lf 105565532897460) (lf 105565532897460)) (node (lf 1990885) (lf 882806688410271800) (lf 1990885) (lf 1990885)) (node (lf 3227907) (lf 972867686445547556) (lf 3227907) (lf 3227907))) (node (node (lf 4362346525) (lf 1135039058432458864) (lf 4362346525) (lf 4362346525)) (node (lf 1663171) (lf 16107044908) (lf 1663171) (lf 1663171)) (node (lf 62129722662957) (lf 6567779555349635563528) (lf 62129722662957) (lf 62129722662957)) (node (lf 3522863) (lf 891806191687614506) (lf 3522863) (lf 3522863))))) (node (node (node (node (lf 548869) (lf 3350935) (lf 972875381952970802) (lf 548869)) (node (lf 24741763391493) (lf 7527082309176361648144) (lf 24741763391493) (lf 24741763391493)) (node (lf 127007486189767) (lf 900819993112264756) (lf 127007486189767) (lf 127007486189767)) (node (lf 16175194319) (lf 6567806576947399835656) (lf 16175194319) (lf 16175194319))) (node (node (lf 110510650499207) (lf 3260777) (lf 1098987168514752572) (lf 110510650499207)) (node (lf 16040452263) (lf 1135012667535654936) (lf 16040452263) (lf 16040452263)) (node (lf 130855776895174) (lf 138551351017536) (lf 130855776895174) (lf 130855776895174)) (node (lf 16712130803) (lf 747678909252026388) (lf 16712130803) (lf 16712130803))) (node (node (lf 5570256915) (lf 136352529055768) (lf 5570256915) (lf 5570256915)) (node (lf 9002839869819446395028) (lf 9150512887853136592924) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1126020317460381850) (lf 12818677855) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 140754468946164) (lf 9002758795676143108132) (lf 140754468946164) (lf 140754468946164))) (node (node (lf 14698111123) (lf 981884785264377910) (lf 14698111123) (lf 14698111123)) (node (lf 35738222026797) (lf 1135020364117164072) (lf 35738222026797) (lf 35738222026797)) (node (lf 7315693605) (lf 1098986069003329604) (lf 7315693605) (lf 7315693605)) (node (lf 3326229) (lf 9002812839971183280166) (lf 3326229) (lf 3326229)))) (node (node (node (lf 1335435) (lf 3227975) (lf 9002920932959310135346) (lf 1335435)) (node (lf 100617059360903) (lf 113259361976336) (lf 100617059360903) (lf 100617059360903)) (node (lf 972888033719779464) (lf 131953475846196) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 13577380161132323242088) (lf 7969822176946659196936) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 1663115) (lf 3539313) (lf 134148204068924) (lf 1663115)) (node (lf 92487031319406406334308386) (lf 14630469656) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 12470404365078690807826) (lf 14362935382) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 66527500640313) (lf 9002812830075578630164) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 83417800140907063963435012) (lf 10939105320) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 9076653869361651925158) (lf 138546786959400) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 16980353229) (lf 945837291984273428) (lf 16980353229) (lf 16980353229)) (node (lf 2105591) (lf 7969822192339821985828) (lf 2105591) (lf 2105591))) (node (node (lf 121506572230805) (lf 981890282822516800) (lf 121506572230805) (lf 121506572230805)) (node (lf 68723570810925) (lf 918833285130780716) (lf 68723570810925) (lf 68723570810925)) (node (lf 16577781927) (lf 115455969452114) (lf 16577781927) (lf 16577781927)) (node (lf 3490079) (lf 9002893904764476096550) (lf 3490079) (lf 3490079)))) (node (node (node (lf 1351813) (lf 3195219) (lf 101162049568824) (lf 1351813)) (node (lf 57728185999369) (lf 113254932480024) (lf 57728185999369) (lf 57728185999369)) (node (lf 129207314784459) (lf 131953610063926) (lf 129207314784459) (lf 129207314784459)) (node (lf 16577880243) (lf 882780300735184904) (lf 16577880243) (lf 16577880243))) (node (node (lf 112160656195716) (lf 3391869) (lf 1098986069003403332) (lf 112160656195716)) (node (lf 31339638579221) (lf 927827290380107804) (lf 31339638579221) (lf 31339638579221)) (node (lf 135804250415303) (lf 131955086458956) (lf 135804250415303) (lf 135804250415303)) (node (lf 2056315) (lf 81370840268820) (lf 2056315) (lf 2056315))) (node (node (lf 3691192343) (lf 138549404860456) (lf 3691192343) (lf 3691192343)) (node (lf 66524816023605) (lf 918834384642424872) (lf 66524816023605) (lf 66524816023605)) (node (lf 876645) (lf 882796792805621798) (lf 876645) (lf 876645)) (node (lf 17249050865) (lf 882795693897973796) (lf 17249050865) (lf 17249050865))) (node (node (lf 86441664369572614215221262) (lf 1135020368882270286) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 96718788228421268288241696) (lf 113263120072748) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 7315742763) (lf 6567707497755597504520) (lf 7315742763) (lf 7315742763)) (node (lf 3244331) (lf 945849385739583530) (lf 3244331) (lf 3244331)))) (node (node (node (lf 13355835527) (lf 3178845) (lf 990893080339775544) (lf 13355835527)) (node (lf 59927477723179) (lf 12080021528) (lf 59927477723179) (lf 59927477723179)) (node (lf 6241755205) (lf 927851487286640704) (lf 6241755205) (lf 6241755205)) (node (lf 139104664576181) (lf 6125057704176870785044) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 13892706439) (lf 927848735286345744) (lf 9003002018643323879512) (lf 13892706439)) (node (lf 64325524299797) (lf 900822190524940316) (lf 64325524299797) (lf 64325524299797)) (node (lf 136354006221000) (lf 9298276019115222040654) (lf 136354006221000) (lf 136354006221000)) (node (lf 9298289549712696230074) (lf 945837292588253204) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 84628054252200188107210772) (lf 136352529055788) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 136352328261812) (lf 113263120072744) (lf 136352328261812) (lf 136352328261812)) (node (lf 1990887) (lf 111057050353724) (lf 1990887) (lf 1990887)) (node (lf 3293443) (lf 90167202086948) (lf 3293443) (lf 3293443))) (node (node (lf 10805813393) (lf 864770297587499024) (lf 10805813393) (lf 10805813393)) (node (lf 1459208065340948484) (lf 1135039055815114796) (lf 1459208065340948484) (lf 1459208065340948484)) (node (lf 68726792233005) (lf 7305649318299359805448) (lf 68726792233005) (lf 68726792233005)) (node (lf 3309875) (lf 945849387484594218) (lf 3309875) (lf 3309875))))) (node (node (node (node (lf 548875) (lf 3473729) (lf 1098976173398392882) (lf 548875)) (node (lf 88255274414894044026257412) (lf 7084369458605781860368) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 127008023109831) (lf 927851486481334324) (lf 127008023109831) (lf 127008023109831)) (node (lf 16040911055) (lf 7305676339897124077576) (lf 16040911055) (lf 16040911055))) (node (node (lf 109960357789828) (lf 3195245) (lf 111057922768956) (lf 109960357789828)) (node (lf 16174817455) (lf 119860189937688) (lf 16174817455) (lf 16174817455)) (node (lf 1071970524325265550) (lf 9298276011418640646208) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 16577880247) (lf 765693304540315668) (lf 16577880247) (lf 16577880247))) (node (node (lf 12013707411) (lf 89620667007004) (lf 12013707411) (lf 12013707411)) (node (lf 31339772796967) (lf 138548935098396) (lf 31339772796967) (lf 31339772796967)) (node (lf 68725718605853) (lf 909801897895477256) (lf 68725718605853) (lf 68725718605853)) (node (lf 1056891) (lf 7305676355290286866468) (lf 1056891) (lf 1056891))) (node (node (lf 8043618171440365453450) (lf 1135014320695902262) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 33539064504349) (lf 16643981352) (lf 33539064504349) (lf 33539064504349)) (node (lf 16443547845) (lf 108858899685446) (lf 16443547845) (lf 16443547845)) (node (lf 3473689) (lf 828753597881057318) (lf 3473689) (lf 3473689)))) (node (node (node (lf 1089541) (lf 3162443) (lf 9002983983354093436978) (lf 1089541)) (node (lf 1035923583015338118) (lf 136349106503696) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 118760746287240) (lf 900825490804703286) (lf 118760746287240) (lf 118760746287240)) (node (lf 8255348851) (lf 882780298319200264) (lf 8255348851) (lf 8255348851))) (node (node (lf 13624500363) (lf 3277173) (lf 9002902928456405270596) (lf 13624500363)) (node (lf 100617462112403) (lf 981902372551442456) (lf 100617462112403) (lf 100617462112403)) (node (lf 133605361377491) (lf 16913072252) (lf 133605361377491) (lf 133605361377491)) (node (lf 113643749955258445145505848) (lf 7453313349478921994260) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 10182836931263069331460) (lf 105564055535656) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 1515577) (lf 927837185984806952) (lf 1515577) (lf 1515577)) (node (lf 1135028616763637916) (lf 81371108990996) (lf 1135028616763637916) (lf 1135028616763637916)) (node (lf 2056431) (lf 9002839860469435924516) (lf 2056431) (lf 2056431))) (node (node (lf 14832345237) (lf 113263120769102) (lf 14832345237) (lf 14832345237)) (node (lf 95509714816837451367415836) (lf 1080962874132037676) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 66527500754985) (lf 118754504335448) (lf 66527500754985) (lf 66527500754985)) (node (lf 3227941) (lf 1098969576328986662) (lf 3227941) (lf 3227941)))) (node (node (node (lf 13221798021) (lf 3342675) (lf 7969876246530466807864) (lf 13221798021)) (node (lf 32438747504683) (lf 138546786926616) (lf 32438747504683) (lf 32438747504683)) (node (lf 8634058124478226456770) (lf 9298023806540972556346) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 2007157) (lf 909801898499457032) (lf 2007157) (lf 2007157))) (node (node (lf 5301739535) (lf 3539325) (lf 1098987168515031110) (lf 5301739535)) (node (lf 64325524299827) (lf 1134992876326158364) (lf 64325524299827) (lf 64325524299827)) (node (lf 1108004270019068054) (lf 8855401037858544992332) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 8255266907) (lf 7748515297854340235284) (lf 8255266907) (lf 8255266907))) (node (node (lf 14429642899) (lf 107214597963820) (lf 14429642899) (lf 14429642899)) (node (lf 35737953443865) (lf 109963645501480) (lf 35737953443865) (lf 35737953443865)) (node (lf 843843) (lf 93465468461098) (lf 843843) (lf 843843)) (node (lf 2105593) (lf 9002902910864219226148) (lf 2105593) (lf 2105593))) (node (node (lf 1564833) (lf 16107044931) (lf 1564833) (lf 1564833)) (node (lf 17248559289) (lf 131954818023468) (lf 17248559289) (lf 17248559289)) (node (lf 16040943819) (lf 7453151213295266594824) (lf 16040943819) (lf 16040943819)) (node (lf 3391789) (lf 93465736609834) (lf 3391789) (lf 3391789)))) (node (node (node (lf 7305658333200028598407) (lf 3293533) (lf 891820483057057852) (lf 7305658333200028598407)) (node (lf 1351139265865949226) (lf 12214255640) (lf 1351139265865949226) (lf 1351139265865949226)) (node (lf 121509793849541) (lf 1135017070146060352) (lf 121509793849541) (lf 121509793849541)) (node (lf 1135043461982863588) (lf 738671706776043540) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 1140973577) (lf 1080971122617221136) (lf 1098999263142969436) (lf 1140973577)) (node (lf 101716973740181) (lf 105563585773596) (lf 101716973740181) (lf 101716973740181)) (node (lf 104576584825608357357961242) (lf 138552827412566) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 70926889558125) (lf 990873288862040084) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 1269787) (lf 138551552344108) (lf 1269787) (lf 1269787)) (node (lf 94905178124558541550665754) (lf 136352864600104) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1925315) (lf 6980100156) (lf 1925315) (lf 1925315)) (node (lf 3178761) (lf 6789167522324991524902) (lf 3178761) (lf 3178761))) (node (node (lf 1319057) (lf 85771570872336) (lf 1319057) (lf 1319057)) (node (lf 125907840344261) (lf 105564793733166) (lf 125907840344261) (lf 125907840344261)) (node (lf 110016824881924623630434348) (lf 738665112659066888) (lf 110016824881924623630434348) (lf 110016824881924623630434348)) (node (lf 3408183) (lf 990885383758381098) (lf 3408183) (lf 3408183))))) (node (node (node (node (lf 1204357) (lf 3178821) (lf 7969876243231931924530) (lf 1204357)) (node (lf 1026919682161262724) (lf 9150449830861283524624) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 8486430125394151096454) (lf 7600977391653600460852) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1974385) (lf 765686710691774472) (lf 1974385) (lf 1974385))) (node (node (lf 2885804043) (lf 3342701) (lf 1098993765584617532) (lf 2885804043)) (node (lf 16107700398) (lf 13690830872) (lf 16107700398) (lf 16107700398)) (node (lf 7583932433) (lf 981896882375311436) (lf 7583932433) (lf 7583932433)) (node (lf 9150697582724241866934) (lf 765693307493105684) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 12013756563) (lf 864780749122306076) (lf 12013756563) (lf 12013756563)) (node (lf 93696104730989123407757334) (lf 102258474057768) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 12839492372788972978204) (lf 74773770788872) (lf 12839492372788972978204) (lf 12839492372788972978204)) (node (lf 1007735) (lf 765702103586127908) (lf 1007735) (lf 1007735))) (node (node (lf 51131384569877) (lf 12483584058) (lf 51131384569877) (lf 51131384569877)) (node (lf 68723570860061) (lf 1117012562409111592) (lf 68723570860061) (lf 68723570860061)) (node (lf 1892455) (lf 990902975072010314) (lf 1892455) (lf 1892455)) (node (lf 3391773) (lf 909818389160493094) (lf 3391773) (lf 3391773)))) (node (node (node (lf 2483200005) (lf 3490127) (lf 97863783481394) (lf 2483200005)) (node (lf 22542605918217) (lf 109961631989784) (lf 22542605918217) (lf 22542605918217)) (node (lf 99740291233317385855918146) (lf 9150449851752004452406) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 8255332435) (lf 972852292208787464) (lf 8255332435) (lf 8255332435))) (node (node (lf 13758505093) (lf 3408249) (lf 945863680867319876) (lf 13758505093)) (node (lf 6863008549520194945170) (lf 1135043453861691416) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 1089988771729391762) (lf 1135039060915486832) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 136905775325369) (lf 828743702544842772) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 85771907383428) (lf 327715) (lf 85771907383428) (lf 85771907383428)) (node (lf 35737953558569) (lf 918833285130780712) (lf 35737953558569) (lf 35737953558569)) (node (lf 17248788697) (lf 891802892548751396) (lf 17248788697) (lf 17248788697)) (node (lf 2105473) (lf 945846087204700196) (lf 2105473) (lf 2105473))) (node (node (lf 270351) (lf 131954818441328) (lf 270351) (lf 270351)) (node (lf 516143) (lf 1116992771199516716) (lf 516143) (lf 516143)) (node (lf 13282196226605860044900) (lf 1098999263142862940) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3162407) (lf 9002812842170206535722) (lf 3162407) (lf 3162407)))) (node (node (node (lf 4764803079) (lf 3178841) (lf 7969903268128231079992) (lf 4764803079)) (node (lf 90068884532267569981440010) (lf 13422133272) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 8634058124478159274122) (lf 1080973874214862906) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 68727597867061) (lf 945830695786921992) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 5301985295) (lf 3441023) (lf 990902975675990090) (lf 5301985295)) (node (lf 33538930286629) (lf 10469343260) (lf 33538930286629) (lf 33538930286629)) (node (lf 66526426882073) (lf 9298239989218691383372) (lf 66526426882073) (lf 66526426882073)) (node (lf 16980599019) (lf 9002893894868871446548) (lf 16980599019) (lf 16980599019))) (node (node (lf 963870385950048390) (lf 113262784528428) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 106115288719541) (lf 1135009369000722472) (lf 106115288719541) (lf 106115288719541)) (node (lf 942115) (lf 97863514710066) (lf 942115) (lf 942115)) (node (lf 2105537) (lf 909817291930681380) (lf 2105537) (lf 2105537))) (node (node (lf 1237135) (lf 981902379597906006) (lf 1237135) (lf 1237135)) (node (lf 614467) (lf 1135019264605519916) (lf 614467) (lf 614467)) (node (lf 15772246187) (lf 666607518889443336) (lf 15772246187) (lf 15772246187)) (node (lf 3359023) (lf 8117450191423830261802) (lf 3359023) (lf 3359023)))) (node (node (node (lf 22541666164743) (lf 3195235) (lf 107759119401020) (lf 22541666164743)) (node (lf 11142112669538808283150) (lf 918836583665713176) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 120960038027460) (lf 9150503900445091135552) (lf 120960038027460) (lf 120960038027460)) (node (lf 1135041812513980596) (lf 738671709997269012) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 1187977) (lf 107212852920344) (lf 1187977) (lf 1187977)) (node (lf 134702322573461) (lf 13423050780) (lf 134702322573461) (lf 134702322573461)) (node (lf 138003542139083) (lf 138554572243056) (lf 138003542139083) (lf 138003542139083)) (node (lf 68726792364093) (lf 1098959680724369428) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 3959644179) (lf 109964250480692) (lf 3959644179) (lf 3959644179)) (node (lf 138001260109979) (lf 963882476215304232) (lf 138001260109979) (lf 138001260109979)) (node (lf 8929278100447367282850) (lf 134148203995196) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3375377) (lf 7453250308979743342630) (lf 3375377) (lf 3375377))) (node (node (lf 352291) (lf 927820693310341136) (lf 352291) (lf 352291)) (node (lf 1026930679425286276) (lf 112161863598126) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 7584211051) (lf 6789149491433807593480) (lf 7584211051) (lf 7584211051)) (node (lf 3522871) (lf 1098971775352274986) (lf 3522871) (lf 3522871)))))) (node (node (node (node (node (lf 90117) (lf 3506491) (lf 882803388063383602) (lf 90117)) (node (lf 1466531) (lf 9664036880) (lf 1466531) (lf 1466531)) (node (lf 12027736546106338197510) (lf 136351119769646) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 110620845065368920025317422) (lf 747672311913824264) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 9740061023700435124228) (lf 3178857) (lf 990900775847247932) (lf 9740061023700435124228)) (node (lf 11745452175) (lf 12885426200) (lf 11745452175) (lf 11745452175)) (node (lf 131405532717255) (lf 117660629778496) (lf 131405532717255) (lf 131405532717255)) (node (lf 8121147479) (lf 747678906030800916) (lf 8121147479) (lf 8121147479))) (node (node (lf 1812111379) (lf 107214597963800) (lf 1812111379) (lf 1812111379)) (node (lf 828761849185206420) (lf 112160655638556) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 990912328639266970) (lf 9298276037806919712880) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 139105067245789) (lf 7969741127546529169444) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 12550643867) (lf 864791194952532022) (lf 12550643867) (lf 12550643867)) (node (lf 1126004372998013082) (lf 981897974504865832) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 7047258149) (lf 990899676537126980) (lf 7047258149) (lf 7047258149)) (node (lf 3195157) (lf 801731997163995174) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1335431) (lf 3342661) (lf 891810590002561074) (lf 1335431)) (node (lf 88858040197222780681601030) (lf 981894679593959440) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 119310502125705) (lf 8855364995867386429492) (lf 119310502125705) (lf 119310502125705)) (node (lf 7584194665) (lf 801715507710803976) (lf 7584194665) (lf 7584194665))) (node (node (lf 1171595) (lf 3441009) (lf 120953527566396) (lf 1171595)) (node (lf 32439284441139) (lf 13825064984) (lf 32439284441139) (lf 32439284441139)) (node (lf 184725470281744) (lf 981897981886939214) (lf 184725470281744) (lf 184725470281744)) (node (lf 66528306077785) (lf 7453286327881157722132) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 15944596496403) (lf 1080953531236483100) (lf 15944596496403) (lf 15944596496403)) (node (lf 135802102669479) (lf 360488) (lf 135802102669479) (lf 135802102669479)) (node (lf 14832853149) (lf 105013293056020) (lf 14832853149) (lf 14832853149)) (node (lf 909407) (lf 9002812838871671652388) (lf 909407) (lf 909407))) (node (node (lf 10478164998020038606868) (lf 109964250579008) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 68723839311917) (lf 11677319212) (lf 68723839311917) (lf 68723839311917)) (node (lf 16040911047) (lf 972892974609006674) (lf 16040911047) (lf 16040911047)) (node (lf 3359007) (lf 7453367402570055188518) (lf 3359007) (lf 3359007)))) (node (node (node (lf 11074084997) (lf 3293521) (lf 909828284765143096) (lf 11074084997)) (node (lf 31338833158153) (lf 105557411561496) (lf 31338833158153) (lf 31338833158153)) (node (lf 120410416455883) (lf 112162400469046) (lf 120410416455883) (lf 120410416455883)) (node (lf 16443662547) (lf 7305793433487435923464) (lf 16443662547) (lf 16443662547))) (node (node (lf 112159850840196) (lf 3187075) (lf 990899677409542212) (lf 112159850840196)) (node (lf 1482805) (lf 864776894657396764) (lf 1482805) (lf 1482805)) (node (lf 103367511432038939215052822) (lf 9298086866831360507980) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 1153058410315284696) (lf 945837291111677972) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 1237015) (lf 131952334995496) (lf 1237015) (lf 1237015)) (node (lf 66524279136281) (lf 1135006070465789992) (lf 66524279136281) (lf 66524279136281)) (node (lf 17181671584) (lf 90166933577764) (lf 17181671584) (lf 17181671584)) (node (lf 8658034753) (lf 1098968476816998436) (lf 8658034753) (lf 8658034753))) (node (node (lf 188431) (lf 1135019264605519939) (lf 188431) (lf 188431)) (node (lf 1581121) (lf 12885426220) (lf 1581121) (lf 1581121)) (node (lf 1925227) (lf 6051198663690790535176) (lf 1925227) (lf 1925227)) (node (lf 3457321) (lf 882798990016872490) (lf 3457321) (lf 3457321)))) (node (node (node (lf 11208302727) (lf 3359067) (lf 972878681830260792) (lf 11208302727)) (node (lf 8633913991695749628042) (lf 11677319192) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 51132458688581) (lf 9298239979323086733370) (lf 51132458688581) (lf 51132458688581)) (node (lf 13724936103172250566708) (lf 74774039298056) (lf 13724936103172250566708) (lf 13724936103172250566708))) (node (node (lf 11745222795) (lf 864780748316999696) (lf 115455969525842) (lf 11745222795)) (node (lf 64325255864341) (lf 98966515908636) (lf 64325255864341) (lf 64325255864341)) (node (lf 16711885015) (lf 138552290541646) (lf 16711885015) (lf 16711885015)) (node (lf 16846250203) (lf 909808495569223700) (lf 16846250203) (lf 16846250203))) (node (node (lf 48932092846101) (lf 131952334995500) (lf 48932092846101) (lf 48932092846101)) (node (lf 1116998273120780468) (lf 1116998268757737512) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 1876163) (lf 972882535221231672) (lf 1876163) (lf 1876163)) (node (lf 3252619) (lf 972867686713983012) (lf 3252619) (lf 3252619))) (node (node (lf 2214797329) (lf 1135039060579942512) (lf 2214797329) (lf 2214797329)) (node (lf 1728707) (lf 16643981356) (lf 1728707) (lf 1728707)) (node (lf 68727060930637) (lf 6789140484234552836104) (lf 68727060930637) (lf 68727060930637)) (node (lf 3162419) (lf 891806191956049962) (lf 3162419) (lf 3162419))))) (node (node (node (node (lf 90119) (lf 3375425) (lf 990889780730888242) (lf 90119)) (node (lf 88255274414894044227608610) (lf 7600869285471334072336) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 113812943986823) (lf 7084387492795500675124) (lf 113812943986823) (lf 113812943986823)) (node (lf 16175194287) (lf 6789167505832317108232) (lf 16175194287) (lf 16175194287))) (node (node (lf 79174032212100) (lf 3309929) (lf 945866977925742652) (lf 79174032212100)) (node (lf 131403384971407) (lf 112163608428568) (lf 131403384971407) (lf 131403384971407)) (node (lf 113813011087502) (lf 8043744292016778559552) (lf 113813011087502) (lf 113813011087502)) (node (lf 16712130775) (lf 9002758786880050085908) (lf 16712130775) (lf 16712130775))) (node (node (lf 5570453523) (lf 138551552344088) (lf 5570453523) (lf 5570453523)) (node (lf 1098977826827436180) (lf 117658213859356) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 1810525) (lf 738665112055087112) (lf 1810525) (lf 1810525)) (node (lf 140754468946140) (lf 6789167521225479897124) (lf 140754468946140) (lf 140754468946140))) (node (node (lf 12550627467) (lf 1080963977066709046) (lf 12550627467) (lf 12550627467)) (node (lf 35738222026781) (lf 14362001448) (lf 35738222026781) (lf 35738222026781)) (node (lf 7852564549) (lf 909835982755938374) (lf 7852564549) (lf 7852564549)) (node (lf 3375385) (lf 828753594928267302) (lf 3375385) (lf 3375385)))) (node (node (node (lf 1597579) (lf 3260743) (lf 945853785262669874) (lf 1597579)) (node (lf 127005875364007) (lf 117657408552976) (lf 127005875364007) (lf 127005875364007)) (node (lf 110514207752328) (lf 136351522422836) (lf 110514207752328) (lf 110514207752328)) (node (lf 17181843694) (lf 8117396129536604045320) (lf 17181843694) (lf 17181843694))) (node (node (lf 11476787339) (lf 3178869) (lf 134148204101692) (lf 11476787339)) (node (lf 92487031301390908245950482) (lf 16107044888) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 12470512451469747699730) (lf 14631370842) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 113643749955258445950943288) (lf 828743699323617300) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 10182836931263069331474) (lf 100066497314856) (lf 10182836931263069331474) (lf 10182836931263069331474)) (node (lf 9076653869361651925142) (lf 810743593928343592) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 14832738461) (lf 972858889748545556) (lf 14832738461) (lf 14832738461)) (node (lf 2105583) (lf 8117396144929766834212) (lf 2105583) (lf 2105583))) (node (node (lf 14832345243) (lf 1080969474624847936) (lf 14832345243) (lf 14832345243)) (node (lf 68723570810909) (lf 927840484519739436) (lf 68723570810909) (lf 68723570810909)) (node (lf 15503777959) (lf 1098993765584617535) (lf 15503777959) (lf 15503777959)) (node (lf 3522847) (lf 909818391442309158) (lf 3522847) (lf 3522847)))) (node (node (node (lf 1613957) (lf 3227987) (lf 101162318004280) (lf 1613957)) (node (lf 10920724715757726105608) (lf 327704) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 120410282221707) (lf 9150666024534118629430) (lf 120410282221707) (lf 120410282221707)) (node (lf 16846315731) (lf 882780301003620360) (lf 16846315731) (lf 16846315731))) (node (node (lf 1171471) (lf 3416479) (lf 1098986069003436100) (lf 1171471)) (node (lf 64325255864371) (lf 10469310492) (lf 64325255864371) (lf 64325255864371)) (node (lf 119311441649815) (lf 136353133035596) (lf 119311441649815) (lf 119311441649815)) (node (lf 8389615723) (lf 81371108704276) (lf 8389615723) (lf 8389615723))) (node (node (lf 5838675991) (lf 138551552344104) (lf 5838675991) (lf 5838675991)) (node (lf 31339638497305) (lf 927841584031383592) (lf 31339638497305) (lf 31339638497305)) (node (lf 942181) (lf 91266445205542) (lf 942181) (lf 942181)) (node (lf 2105597) (lf 882795694166409252) (lf 2105597) (lf 2105597))) (node (node (lf 1319067) (lf 14362894422) (lf 1319067) (lf 1319067)) (node (lf 11806492703664705601568) (lf 1638444) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 7449960523) (lf 6789068426640514777096) (lf 7449960523) (lf 7449960523)) (node (lf 3309867) (lf 972870983906459690) (lf 3309867) (lf 3309867)))) (node (node (node (lf 11208417415) (lf 3195229) (lf 9003002001051137835064) (lf 11208417415)) (node (lf 59927477723173) (lf 864791188308672536) (lf 59927477723173) (lf 59927477723173)) (node (lf 7315497029) (lf 13423345728) (lf 7315497029) (lf 7315497029)) (node (lf 139104933028069) (lf 6272631656766815633428) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 13892968591) (lf 9663963152) (lf 118754504409176) (lf 13892968591)) (node (lf 64324987297813) (lf 9150422815860589019164) (lf 64324987297813) (lf 64324987297813)) (node (lf 1794139) (lf 119861129461846) (lf 1794139) (lf 1794139)) (node (lf 2072701) (lf 945837292856688660) (lf 2072701) (lf 2072701))) (node (node (lf 84628054252196339615170568) (lf 138546786959395) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 1531963) (lf 1638440) (lf 1531963) (lf 1531963)) (node (lf 1892547) (lf 118753631862844) (lf 1892547) (lf 1892547)) (node (lf 3318163) (lf 1098968476817358884) (lf 3318163) (lf 3318163))) (node (node (lf 12953329821) (lf 9663873040) (lf 12953329821) (lf 12953329821)) (node (lf 11953940561512599404548) (lf 1135043453861691436) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 110016824881924623630630988) (lf 7453223270889304653832) (lf 110016824881924623630630988) (lf 110016824881924623630630988)) (node (lf 3326259) (lf 9002956957358282653738) (lf 3326259) (lf 3326259))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3506497) (lf 7305793456577180106802) (lf 77978150488493595035746308)) (node (lf 125906229436549) (lf 9150404794865009737744) (lf 125906229436549) (lf 125906229436549)) (node (lf 118211393151111) (lf 13423247412) (lf 118211393151111) (lf 118211393151111)) (node (lf 16040911023) (lf 7453250292487068925960) (lf 16040911023) (lf 16040911023))) (node (node (lf 109960827576454) (lf 3244397) (lf 1098989367538040892) (lf 109960827576454)) (node (lf 16174669969) (lf 131954818023448) (lf 16174669969) (lf 16174669969)) (node (lf 7583948877) (lf 927853686846767180) (lf 7583948877) (lf 7583948877)) (node (lf 16577781975) (lf 7231889370199221420052) (lf 16577781975) (lf 16577781975))) (node (node (lf 14161191059) (lf 107212853051420) (lf 14161191059) (lf 14161191059)) (node (lf 65424633258023) (lf 9298275991627431346204) (lf 65424633258023) (lf 65424633258023)) (node (lf 68725718491165) (lf 945830694914506760) (lf 68725718491165) (lf 68725718491165)) (node (lf 1056887) (lf 7453250307880231714852) (lf 1056887) (lf 1056887))) (node (node (lf 1286173) (lf 864793393975787578) (lf 1286173) (lf 1286173)) (node (lf 68723570860085) (lf 16912449576) (lf 68723570860085) (lf 68723570860085)) (node (lf 16443547813) (lf 1098987168514957382) (lf 16443547813) (lf 16443547813)) (node (lf 3490073) (lf 828753598149492774) (lf 3490073) (lf 3490073)))) (node (node (node (lf 1409359877) (lf 3195211) (lf 990889781536456754) (lf 1409359877)) (node (lf 1035927981061849222) (lf 138548129792016) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1663051) (lf 7527136373262611120182) (lf 1663051) (lf 1663051)) (node (lf 7852679251) (lf 891787497708158984) (lf 7852679251) (lf 7852679251))) (node (node (lf 10537279627) (lf 3309941) (lf 909834883848290372) (lf 10537279627)) (node (lf 133602945179827) (lf 1117012562409111576) (lf 133602945179827) (lf 133602945179827)) (node (lf 120410953375891) (lf 1080983770759037018) (lf 120410953375891) (lf 120410953375891)) (node (lf 113643749955257345633878072) (lf 7969822183543728963604) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 99516339626131) (lf 112161125400616) (lf 99516339626131) (lf 99516339626131)) (node (lf 31339772813353) (lf 11677319208) (lf 31339772813353) (lf 31339772813353)) (node (lf 778331) (lf 1098983322371915796) (lf 778331) (lf 778331)) (node (lf 2023663) (lf 882795691481989156) (lf 2023663) (lf 2023663))) (node (node (lf 990879889489084564) (lf 1638435) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 532543) (lf 1135006070465789996) (lf 532543) (lf 532543)) (node (lf 66528037642341) (lf 1098997064119607384) (lf 66528037642341) (lf 66528037642341)) (node (lf 3260709) (lf 1098969576329019430) (lf 3260709) (lf 3260709)))) (node (node (node (lf 1105927) (lf 3359063) (lf 882806689282687032) (lf 1105927)) (node (lf 32438613270539) (lf 100059182366744) (lf 32438613270539) (lf 32438613270539)) (node (lf 8043708269824413548682) (lf 918844287629230138) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 68727597867123) (lf 909801898767892488) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 3154239499) (lf 3359103) (lf 1098987168515063878) (lf 3154239499)) (node (lf 29140480991253) (lf 810733698323677212) (lf 29140480991253) (lf 29140480991253)) (node (lf 1108004270018969750) (lf 9298122895628379537484) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 8255266875) (lf 8117450179329202356244) (lf 8255266875) (lf 8255266875))) (node (node (lf 12282159239) (lf 102265520603180) (lf 12282159239) (lf 12282159239)) (node (lf 66524816023593) (lf 918836583665713192) (lf 66524816023593) (lf 66524816023593)) (node (lf 942187) (lf 93465736896554) (lf 942187) (lf 942187)) (node (lf 17249018049) (lf 7748542328248197529636) (lf 17249018049) (lf 17249018049))) (node (node (lf 1269911) (lf 16107724912) (lf 1269911) (lf 1269911)) (node (lf 1153027620231119008) (lf 136352864600108) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 16040943787) (lf 7748299118475156291592) (lf 16040943787) (lf 16040943787)) (node (lf 3440941) (lf 7305793452179133595690) (lf 3440941) (lf 3440941)))) (node (node (node (lf 1122313) (lf 3318163) (lf 909834881834975292) (lf 1122313)) (node (lf 1351139265865949220) (lf 1080963973643681816) (lf 1351139265865949220) (lf 1351139265865949220)) (node (lf 13758980293) (lf 7600977398250670227520) (lf 13758980293) (lf 13758980293)) (node (lf 9298276040563618513076) (lf 7231862348601457147924) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 1224996691971784712) (lf 1116999919636250640) (lf 134148204101736) (lf 1224996691971784712)) (node (lf 134702591025331) (lf 9298023790048298139676) (lf 134702591025331) (lf 134702591025331)) (node (lf 104576584825608357357895706) (lf 131956025983066) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 68727329366109) (lf 990873289130475540) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 1946378251) (lf 11678277678) (lf 1946378251) (lf 1946378251)) (node (lf 94905178124558541550600218) (lf 138551887888424) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1925283) (lf 7248273468) (lf 1925283) (lf 1925283)) (node (lf 3211529) (lf 765703200144965670) (lf 3211529) (lf 3211529))) (node (node (lf 1581217) (lf 79167790317584) (lf 1581217) (lf 1581217)) (node (lf 1026932878649893058) (lf 918844286823923758) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 110016824868412175078228012) (lf 738665112927502344) (lf 110016824868412175078228012) (lf 110016824868412175078228012)) (node (lf 3424567) (lf 9003001993354556440618) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 1335429) (lf 3195205) (lf 8117450195821876772914) (lf 1335429)) (node (lf 1026919682161262724) (lf 9298023783451228373008) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 8486466154191170060422) (lf 112162266251316) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 62129856946281) (lf 9002776794681489833992) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 5033287691) (lf 3211631) (lf 118754235842620) (lf 5033287691)) (node (lf 16107552912) (lf 963882476215304216) (lf 16107552912) (lf 16107552912)) (node (lf 184725470298188) (lf 1080976074177642572) (lf 184725470298188) (lf 184725470298188)) (node (lf 2039929) (lf 765693307761541140) (lf 2039929) (lf 2039929))) (node (node (lf 14161240211) (lf 927831143905607708) (lf 14161240211) (lf 14161240211)) (node (lf 101717107957927) (lf 105557411594280) (lf 101717107957927) (lf 101717107957927)) (node (lf 12839492372788972978204) (lf 74774039224328) (lf 12839492372788972978204) (lf 12839492372788972978204)) (node (lf 1007727) (lf 765702103854563364) (lf 1007727) (lf 1007727))) (node (node (lf 10478020867438799962132) (lf 13087752250) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 35738221977645) (lf 1117024657037197352) (lf 35738221977645) (lf 35738221977645)) (node (lf 7449944167) (lf 111063493050442) (lf 7449944167) (lf 7449944167)) (node (lf 3440925) (lf 990883183661121574) (lf 3440925) (lf 3440925)))) (node (node (node (lf 4630683653) (lf 3178833) (lf 1098976173398753330) (lf 4630683653)) (node (lf 57727112241189) (lf 10469212184) (lf 57727112241189) (lf 57727112241189)) (node (lf 99739700883462732043010058) (lf 9298023804341949300790) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 8255332403) (lf 990866690986704904) (lf 8255332403) (lf 8255332403))) (node (node (lf 13758603409) (lf 3424633) (lf 945863681135755332) (lf 13758603409)) (node (lf 8929061901273753084066) (lf 85764860084252) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 1089990970752647314) (lf 1135043458961997944) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 141303956283609) (lf 9002839851673342902292) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 98966516703378) (lf 1335336) (lf 98966516703378) (lf 98966516703378)) (node (lf 35737953558553) (lf 927840484519739432) (lf 35737953558553) (lf 35737953558553)) (node (lf 14832836769) (lf 909817291058266148) (lf 14832836769) (lf 14832836769)) (node (lf 8658067577) (lf 972867685371576356) (lf 8658067577) (lf 8658067577))) (node (node (lf 778273) (lf 13691543628) (lf 778273) (lf 778273)) (node (lf 1581247) (lf 109963645501484) (lf 1581247) (lf 1581247)) (node (lf 13282160193960349040680) (lf 7248609375) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3260711) (lf 828755793951522858) (lf 3260711) (lf 3260711)))) (node (node (node (lf 2617368583) (lf 3211609) (lf 7969939296925250109496) (lf 2617368583)) (node (lf 837765199679471754) (lf 112155286667288) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 1679437) (lf 1135017069743407162) (lf 1679437) (lf 1679437)) (node (lf 112434676557187077582389300) (lf 9002956938666584981512) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 9731956875) (lf 3473791) (lf 9003002010946742485066) (lf 9731956875)) (node (lf 33538930286613) (lf 963856087935975452) (lf 33538930286613) (lf 33538930286613)) (node (lf 189124053770326) (lf 117661569302606) (lf 189124053770326) (lf 189124053770326)) (node (lf 16980599003) (lf 7453376399873705295892) (lf 16980599003) (lf 16980599003))) (node (node (lf 13745439023113) (lf 1335340) (lf 13745439023113) (lf 13745439023113)) (node (lf 136901614297269) (lf 109964048203816) (lf 136901614297269) (lf 136901614297269)) (node (lf 106994141370981130044981282) (lf 97863783145522) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3162371) (lf 9002920925262728740900) (lf 3162371) (lf 3162371))) (node (node (lf 855771900466610318) (lf 1135024766928781398) (lf 855771900466610318) (lf 855771900466610318)) (node (lf 680003) (lf 13825065004) (lf 680003) (lf 680003)) (node (lf 62129722712141) (lf 9002677715489687502856) (lf 62129722712141) (lf 62129722712141)) (node (lf 3408175) (lf 882798992432857130) (lf 3408175) (lf 3408175)))) (node (node (node (lf 13745036271621) (lf 3228003) (lf 107759387836476) (lf 13745036271621)) (node (lf 11142328850567594852390) (lf 12482723864) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 1695823) (lf 9298077853035035983936) (lf 1695823) (lf 1695823)) (node (lf 1135043461982748852) (lf 9002749779680795328532) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 1319057) (lf 13086556184) (lf 1319057) (lf 1319057)) (node (lf 101716973625493) (lf 981894680399265820) (lf 101716973625493) (lf 101716973625493)) (node (lf 121510733373595) (lf 138555109113976) (lf 121510733373595) (lf 121510733373595)) (node (lf 114852675792889672658419804) (lf 6272640672762163413028) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 6107389979) (lf 12080021539) (lf 6107389979) (lf 6107389979)) (node (lf 138001260044443) (lf 1080976068271767592) (lf 138001260044443) (lf 138001260044443)) (node (lf 1876069) (lf 891820484734795844) (lf 1876069) (lf 1876069)) (node (lf 3440913) (lf 8117333095634495160358) (lf 3440913) (lf 3440913))) (node (node (lf 417827) (lf 9664004112) (lf 417827) (lf 417827)) (node (lf 1026932878448541828) (lf 113261375242286) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 7584211047) (lf 747672308961034248) (lf 7584211047) (lf 7584211047)) (node (lf 3359035) (lf 828760191998033970) (lf 3359035) (lf 3359035)))))) (node (node (node (node (node (lf 155653) (lf 3178813) (lf 909824986230259762) (lf 155653)) (node (lf 1351717) (lf 1134986279256424464) (lf 1351717) (lf 1351717)) (node (lf 12027736550504384708614) (lf 138550143057966) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16175194347) (lf 747672312182259720) (lf 16175194347) (lf 16175194347))) (node (node (lf 9740061028098481635332) (lf 3211625) (lf 108858631045180) (lf 9740061028098481635332)) (node (lf 16040452267) (lf 1080969471201902616) (lf 16040452267) (lf 16040452267)) (node (lf 113813078204559) (lf 131954281152576) (lf 113813078204559) (lf 113813078204559)) (node (lf 8121147447) (lf 7231871355800711905300) (lf 8121147447) (lf 8121147447))) (node (node (lf 3422724115) (lf 1335320) (lf 3422724115) (lf 3422724115)) (node (lf 1098979476296319140) (lf 7896125283639350624284) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 1126020867820241050) (lf 107764958093380) (lf 1126020867820241050) (lf 1126020867820241050)) (node (lf 141304224719069) (lf 747687705076613156) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 14698127515) (lf 927848737836482614) (lf 14698127515) (lf 14698127515)) (node (lf 9224227823600260169882) (lf 1080977167783411752) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 7852630117) (lf 107759119622212) (lf 7852630117) (lf 7852630117)) (node (lf 3277077) (lf 7231925408891845099558) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1597575) (lf 3162439) (lf 9002902918560800620594) (lf 1597575)) (node (lf 88859811084653856798556166) (lf 1135017066924834832) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 119310502109321) (lf 117659824472116) (lf 119310502109321) (lf 119310502109321)) (node (lf 8657969261) (lf 9002812823478508863496) (lf 8657969261) (lf 8657969261))) (node (node (lf 1269899) (lf 3457393) (lf 1098999263142838332) (lf 1269899)) (node (lf 63225878470707) (lf 1117005965339246616) (lf 63225878470707) (lf 63225878470707)) (node (lf 1728595) (lf 1080977173689270350) (lf 1728595) (lf 1728595)) (node (lf 66528306077753) (lf 801722104512135188) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 15944596496389) (lf 1080971123422527516) (lf 15944596496389) (lf 15944596496389)) (node (lf 100617327796375) (lf 131948911886376) (lf 100617327796375) (lf 100617327796375)) (node (lf 121510733389981) (lf 81370236289044) (lf 121510733389981) (lf 121510733389981)) (node (lf 115457138689183988937637950) (lf 828752495416639524) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 10478164998020239958036) (lf 927847087293972544) (lf 10478164998020239958036) (lf 10478164998020239958036)) (node (lf 68723839311901) (lf 837768490630152236) (lf 68723839311901) (lf 68723839311901)) (node (lf 16040911015) (lf 990907373118521426) (lf 16040911015) (lf 16040911015)) (node (lf 3408159) (lf 882796793409601574) (lf 3408159) (lf 3408159)))) (node (node (node (lf 13221568645) (lf 3342673) (lf 972878680487854136) (lf 13221568645)) (node (lf 57728185999397) (lf 13422100504) (lf 57728185999397) (lf 57728185999397)) (node (lf 129206509478091) (lf 113261912113206) (lf 129206509478091) (lf 129206509478091)) (node (lf 16443662515) (lf 7453367386077380771848) (lf 16443662515) (lf 16443662515))) (node (node (lf 112160656195722) (lf 3219847) (lf 9003002007648207601732) (lf 112160656195722)) (node (lf 33538930286643) (lf 109961632088092) (lf 33538930286643) (lf 33538930286643)) (node (lf 119311441748167) (lf 117661435084876) (lf 119311441748167) (lf 119311441748167)) (node (lf 1153058410315284664) (lf 972858889278554132) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 1677910035) (lf 131954482479144) (lf 1677910035) (lf 1677910035)) (node (lf 35737953542185) (lf 864791188308672552) (lf 35737953542185) (lf 35737953542185)) (node (lf 17181638816) (lf 90167202013220) (lf 17181638816) (lf 17181638816)) (node (lf 8657969217) (lf 7453367401470543560740) (lf 8657969217) (lf 8657969217))) (node (node (lf 778263) (lf 13825761358) (lf 778263) (lf 778263)) (node (lf 11806208975238779568160) (lf 1116998268757737516) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 7449976939) (lf 6124985639985762959368) (lf 7449976939) (lf 7449976939)) (node (lf 3522857) (lf 891806189405831210) (lf 3522857) (lf 3522857)))) (node (node (node (lf 13355786375) (lf 3391835) (lf 9002983986652628320312) (lf 13355786375)) (node (lf 33538124898341) (lf 864790088797028376) (lf 33538124898341) (lf 33538124898341)) (node (lf 59928551710789) (lf 9298276008120105762874) (lf 59928551710789) (lf 59928551710789)) (node (lf 139104933028083) (lf 1098953083654569992) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 13892706443) (lf 109962102702096) (lf 1098993765584797778) (lf 13892706443)) (node (lf 33538661720085) (lf 100066027552796) (lf 33538661720085) (lf 33538661720085)) (node (lf 136903762043081) (lf 8043744299713359953998) (lf 136903762043081) (lf 136903762043081)) (node (lf 16846250171) (lf 909808495837659156) (lf 16846250171) (lf 16846250171))) (node (node (lf 48932092846089) (lf 131954482479148) (lf 48932092846089) (lf 48932092846089)) (node (lf 136351858475188) (lf 1135012667535654952) (lf 136351858475188) (lf 136351858475188)) (node (lf 1876131) (lf 101162318291000) (lf 1876131) (lf 1876131)) (node (lf 3260675) (lf 990882084955062308) (lf 3260675) (lf 3260675))) (node (node (lf 4362346521) (lf 1135043458626453624) (lf 4362346521) (lf 4362346521)) (node (lf 1613893) (lf 16912449580) (lf 1613893) (lf 1613893)) (node (lf 68727060930605) (lf 738665109706276872) (lf 68727060930605) (lf 68727060930605)) (node (lf 3227955) (lf 909820590197129258) (lf 3227955) (lf 3227955))))) (node (node (node (node (lf 155655) (lf 3408193) (lf 97863514685490) (lf 155655)) (node (lf 88255274378863047984037892) (lf 98965710602256) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 127008023060679) (lf 105565196386356) (lf 127008023060679) (lf 127008023060679)) (node (lf 16040943823) (lf 765686707470549000) (lf 16040943823) (lf 16040943823))) (node (node (lf 900799099506311300) (lf 3342697) (lf 990902974870536252) (lf 900799099506311300)) (node (lf 8781505959233624260750) (lf 113263120072728) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 130855776895118) (lf 9298140903429819285568) (lf 130855776895118) (lf 130855776895118)) (node (lf 16712130743) (lf 6567806583544469602324) (lf 16712130743) (lf 16712130743))) (node (node (lf 10134659219) (lf 89620666974236) (lf 10134659219) (lf 10134659219)) (node (lf 1098979476296204436) (lf 131951865233436) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 68725718605901) (lf 74773166522376) (lf 68725718605901) (lf 68725718605901)) (node (lf 139105000128732) (lf 765702100633337892) (lf 139105000128732) (lf 139105000128732))) (node (node (lf 14698111115) (lf 1080971125167358006) (lf 14698111115) (lf 14698111115)) (node (lf 68723839311931) (lf 14630469672) (lf 68723839311931) (lf 68723839311931)) (node (lf 7852564517) (lf 972886377539240006) (lf 7852564517) (lf 7852564517)) (node (lf 3408153) (lf 7305739406784581795878) (lf 3408153) (lf 3408153)))) (node (node (node (lf 1335443) (lf 3293511) (lf 945853785531105330) (lf 1335443)) (node (lf 819750800901554310) (lf 119856431841296) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 972888033719779464) (lf 138550545711156) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 1990771) (lf 828737105206640648) (lf 1990771) (lf 1990771))) (node (node (lf 11476885643) (lf 3195253) (lf 7453376426261984362564) (lf 11476885643)) (node (lf 92487031319405306755432466) (lf 16643981336) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 12470512453668770955282) (lf 16107765872) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 113643749955258445950812216) (lf 7231952420594004721684) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 10182836929063844724740) (lf 107214597963816) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 9076653869361651826838) (lf 109962840096808) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 16980353181) (lf 81370840555540) (lf 16980353181) (lf 16980353181)) (node (lf 2105535) (lf 828752498369429540) (lf 2105535) (lf 2105535))) (node (node (lf 10805813397) (lf 1135012670153392192) (lf 10805813397) (lf 10805813397)) (node (lf 68723570745373) (lf 12080021548) (lf 68723570745373) (lf 68723570745373)) (node (lf 66528037642343) (lf 1098993765584724050) (lf 66528037642343) (lf 66528037642343)) (node (lf 3178789) (lf 972868785957175334) (lf 3178789) (lf 3178789)))) (node (node (node (lf 11074183301) (lf 3277139) (lf 1098979471933276216) (lf 11074183301)) (node (lf 10920940896786378440740) (lf 131948911853592) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 129207314800843) (lf 900825491073138746) (lf 129207314800843) (lf 129207314800843)) (node (lf 16846315699) (lf 9002893888271801679880) (lf 16846315699) (lf 16846315699))) (node (node (lf 1140973575) (lf 3441021) (lf 9002920943954426413126) (lf 1140973575)) (node (lf 33538661834789) (lf 981870486713860124) (lf 33538661834789) (lf 33538661834789)) (node (lf 1108004270019068102) (lf 138552156323916) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 8389615707) (lf 1098959680723976212) (lf 8389615707) (lf 8389615707))) (node (node (lf 5838921751) (lf 98966985670700) (lf 5838921751) (lf 5838921751)) (node (lf 66524279119913) (lf 12214255656) (lf 66524279119913) (lf 66524279119913)) (node (lf 876647) (lf 91266713640998) (lf 876647) (lf 876647)) (node (lf 17249050817) (lf 9002893903664964468772) (lf 17249050817) (lf 17249050817))) (node (node (lf 1319063) (lf 14631329882) (lf 1319063) (lf 1319063)) (node (lf 11806492703664705568800) (lf 117661166649388) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 7449960491) (lf 666607515668217864) (lf 7449960491) (lf 7449960491)) (node (lf 3326251) (lf 990885382684377130) (lf 3326251) (lf 3326251)))) (node (node (node (lf 13355901063) (lf 3244381) (lf 101162318364728) (lf 13355901063)) (node (lf 11068532865973856059428) (lf 109963377033240) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 7315628109) (lf 981894682815184960) (lf 7315628109) (lf 7315628109)) (node (lf 136905641205941) (lf 6567779561946705330196) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 7600842263877932630150) (lf 10939924496) (lf 1098997064119713880) (lf 7600842263877932630150)) (node (lf 93091568025198314593337380) (lf 9297996768450533867548) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 51133398278219) (lf 131955757547606) (lf 51133398278219) (lf 51133398278219)) (node (lf 68727732084845) (lf 9002956945263654748180) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 84628054252200188107210760) (lf 138549404860460) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 33539064487979) (lf 119860189937704) (lf 33539064487979) (lf 33539064487979)) (node (lf 1892515) (lf 120952655151164) (lf 1892515) (lf 1892515)) (node (lf 3326211) (lf 1098968476817391652) (lf 3326211) (lf 3326211))) (node (node (lf 1319069) (lf 1116971880478343184) (lf 1319069) (lf 1319069)) (node (lf 1459221259480481796) (lf 98967723868206) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 110016824881924623630630956) (lf 7969732104954111623176) (lf 110016824881924623630630956) (lf 110016824881924623630630956)) (node (lf 3375413) (lf 972870985248866346) (lf 3375413) (lf 3375413))))) (node (node (node (node (lf 1106053) (lf 3522881) (lf 7453367409167124955186) (lf 1106053)) (node (lf 98967120789636) (lf 900822189719633936) (lf 98967120789636) (lf 98967120789636)) (node (lf 8486466157489772093634) (lf 1080973873812209716) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 16040714415) (lf 8117333079141820743688) (lf 16040714415) (lf 16040714415))) (node (node (lf 109960827576452) (lf 3260781) (lf 115455700910140) (lf 109960827576452)) (node (lf 16174817425) (lf 136352864600088) (lf 16174817425) (lf 16174817425)) (node (lf 5302231057) (lf 13691846732) (lf 5302231057) (lf 5302231057)) (node (lf 16577781943) (lf 7453250299084138692628) (lf 16577781943) (lf 16577781943))) (node (node (lf 12013723795) (lf 819744752848519196) (lf 12013723795) (lf 12013723795)) (node (lf 93696104730989123407855654) (lf 98959536521256) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1567320846287716428) (lf 972852292678778888) (lf 1567320846287716428) (lf 1567320846287716428)) (node (lf 1056879) (lf 7969759141945038684196) (lf 1056879) (lf 1056879))) (node (node (lf 33537051025429) (lf 918836589504331834) (lf 33537051025429) (lf 33537051025429)) (node (lf 33539064438813) (lf 981902372551442472) (lf 33539064438813) (lf 33539064438813)) (node (lf 15369543845) (lf 945866978798223434) (lf 15369543845) (lf 15369543845)) (node (lf 3244315) (lf 882796790993616934) (lf 3244315) (lf 3244315)))) (node (node (node (lf 2483101701) (lf 3244363) (lf 990889781804892210) (lf 2483101701)) (node (lf 8486322024707295297670) (lf 9298239956233342550032) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 50033081294923) (lf 7600923349557583544374) (lf 50033081294923) (lf 50033081294923)) (node (lf 7852679219) (lf 909801896486076424) (lf 7852679219) (lf 7852679219))) (node (node (lf 13758505099) (lf 3252619) (lf 909834884116725828) (lf 13758505099)) (node (lf 102816485367955) (lf 1117024657037197336) (lf 102816485367955) (lf 102816485367955)) (node (lf 1089990970954113218) (lf 1117012567778066522) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 136905775554777) (lf 8117396136133673811988) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 99516339626117) (lf 113260637044776) (lf 99516339626117) (lf 99516339626117)) (node (lf 31339772813337) (lf 864790088797028392) (lf 31339772813337) (lf 31339772813337)) (node (lf 778327) (lf 1098959680724262932) (lf 778327) (lf 778327)) (node (lf 1958079) (lf 891802890870947876) (lf 1958079) (lf 1958079))) (node (node (lf 270363) (lf 1638467) (lf 270363) (lf 270363)) (node (lf 516155) (lf 864791188308672556) (lf 516155) (lf 516155)) (node (lf 66527500738601) (lf 120953259155548) (lf 66527500738601) (lf 66527500738601)) (node (lf 3309861) (lf 7231925411090868355114) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1006706695) (lf 3424599) (lf 7969885253729721565240) (lf 1006706695)) (node (lf 90068884478223274941366282) (lf 102258474057752) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 8634004080183119200394) (lf 927851486883987514) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 66528306159669) (lf 9002920909869565952008) (lf 66528306159669) (lf 66528306159669))) (node (node (lf 5301723147) (lf 3383707) (lf 945866979670638666) (lf 5301723147)) (node (lf 64324987412517) (lf 837755296490553372) (lf 64324987412517) (lf 64324987412517)) (node (lf 1108003719927611542) (lf 9298140910026889052236) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 8255135803) (lf 882786897804951572) (lf 8255135803) (lf 8255135803))) (node (node (lf 14429642887) (lf 105564055535660) (lf 14429642887) (lf 14429642887)) (node (lf 66524816023577) (lf 927843783054671912) (lf 66524816023577) (lf 66524816023577)) (node (lf 876611) (lf 1098971775352168490) (lf 876611) (lf 876611)) (node (lf 2105585) (lf 8117477209723059650596) (lf 2105585) (lf 2105585))) (node (node (lf 1269903) (lf 16644595832) (lf 1269903) (lf 1269903)) (node (lf 565315) (lf 138551887888428) (lf 565315) (lf 565315)) (node (lf 16846250187) (lf 8117233999950018412552) (lf 16846250187) (lf 16846250187)) (node (lf 3457325) (lf 7453367404769078444074) (lf 3457325) (lf 3457325)))) (node (node (node (lf 13745036271623) (lf 3514795) (lf 945863679390810172) (lf 13745036271623)) (node (lf 1433647) (lf 1116992771199516696) (lf 1433647) (lf 1433647)) (node (lf 14832738507) (lf 112163071557696) (lf 14832738507) (lf 14832738507)) (node (lf 1135043461982863540) (lf 7453223277486374420500) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 1187983) (lf 1134996725959720976) (lf 1187983) (lf 1187983)) (node (lf 99517816152213) (lf 918844285615964188) (lf 99517816152213) (lf 99517816152213)) (node (lf 121510733439179) (lf 136354072559706) (lf 121510733439179) (lf 121510733439179)) (node (lf 68727329366077) (lf 81371109064724) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 3959660571) (lf 13087653934) (lf 3959660571) (lf 3959660571)) (node (lf 102816351084699) (lf 927853678659469352) (lf 102816351084699) (lf 102816351084699)) (node (lf 1990851) (lf 7248535612) (lf 1990851) (lf 1990851)) (node (lf 3293449) (lf 7231889380094826070054) (lf 3293449) (lf 3293449))) (node (node (lf 303139) (lf 109960826781712) (lf 303139) (lf 303139)) (node (lf 918844288368394372) (lf 927851486078681134) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 110016824881924623227781164) (lf 9002749773083725561864) (lf 110016824881924623227781164) (lf 110016824881924623227781164)) (node (lf 3473719) (lf 93465736970282) (lf 3473719) (lf 3473719))))) (node (node (node (node (lf 1597573) (lf 3227973) (lf 882803390479368242) (lf 1597573)) (node (lf 1368103) (lf 918844284810657808) (lf 1368103) (lf 1368103)) (node (lf 8486466157489704943750) (lf 8855355988668131672116) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7584211053) (lf 801715504489578504) (lf 7584211053) (lf 7584211053))) (node (node (lf 2885902347) (lf 3285391) (lf 118754504278076) (lf 2885902347)) (node (lf 131954281660560) (lf 1080976068271767576) (lf 131954281660560) (lf 131954281660560)) (node (lf 184723188580368) (lf 1117004871196672076) (lf 184723188580368) (lf 184723188580368)) (node (lf 66528440393833) (lf 9002776801278559600660) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 14161436819) (lf 927848736091652124) (lf 14161436819) (lf 14161436819)) (node (lf 101717107957911) (lf 13422133288) (lf 101717107957911) (lf 101717107957911)) (node (lf 1567320846287601692) (lf 1098953083654496264) (lf 1567320846287601692) (lf 1567320846287601692)) (node (lf 1007711) (lf 6789203550022498926628) (lf 1007711) (lf 1007711))) (node (node (lf 10478164982626875818004) (lf 981886984287633466) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 35738221977629) (lf 1135039055815114792) (lf 35738221977629) (lf 35738221977629)) (node (lf 7047274567) (lf 111057654505546) (lf 7047274567) (lf 7047274567)) (node (lf 3473693) (lf 91266444918822) (lf 3473693) (lf 3473693)))) (node (node (node (lf 4630814725) (lf 3211601) (lf 1098976173398786098) (lf 4630814725)) (node (lf 31338833174537) (lf 2953117720) (lf 31338833174537) (lf 31338833174537)) (node (lf 99740291179273090748661770) (lf 918844287360794678) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 7718199347) (lf 74773770502152) (lf 7718199347) (lf 7718199347))) (node (node (lf 13758603397) (lf 3449251) (lf 9002956971651933814852) (lf 13758603397)) (node (lf 8929043885775664726162) (lf 783712100156768284) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 8929206034056095482002) (lf 113263388508236) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 141303956283577) (lf 882786895388966932) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 98966046916740) (lf 548904) (lf 98966046916740) (lf 98966046916740)) (node (lf 66524816023607) (lf 12080021544) (lf 66524816023607) (lf 66524816023607)) (node (lf 17181671640) (lf 945846088077295652) (lf 17181671640) (lf 17181671640)) (node (lf 8658067569) (lf 990882084149493796) (lf 8658067569) (lf 8658067569))) (node (node (lf 221207) (lf 13691805772) (lf 221207) (lf 221207)) (node (lf 1564859) (lf 918836583665713196) (lf 1564859) (lf 1564859)) (node (lf 13282196222757368004648) (lf 134148204068959) (lf 13282196222757368004648) (lf 13282196222757368004648)) (node (lf 3309863) (lf 7231952432688632627242) (lf 3309863) (lf 3309863)))) (node (node (node (lf 4765048839) (lf 3227993) (lf 9002956965054864048184) (lf 4765048839)) (node (lf 1053944579064422562) (lf 360472) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 5167996997) (lf 9298077849736501100602) (lf 5167996997) (lf 5167996997)) (node (lf 13724936103172250681396) (lf 972852293282758664) (lf 13724936103172250681396) (lf 13724936103172250681396))) (node (node (lf 9731956871) (lf 3506559) (lf 111057923014730) (lf 9731956871)) (node (lf 64325524332597) (lf 95667980976156) (lf 64325524332597) (lf 64325524332597)) (node (lf 189121973370904) (lf 119860592590926) (lf 189121973370904) (lf 189121973370904)) (node (lf 16980598971) (lf 891794097328144404) (lf 16980598971) (lf 16980598971))) (node (node (lf 18143619751945) (lf 1597484) (lf 18143619751945) (lf 18143619751945)) (node (lf 136902151184567) (lf 918839882200645672) (lf 136902151184567) (lf 136902151184567)) (node (lf 1892581) (lf 97863783407666) (lf 1892581) (lf 1892581)) (node (lf 3187075) (lf 945846088681275428) (lf 3187075) (lf 3187075))) (node (node (lf 2214830105) (lf 1080983768276009050) (lf 2214830105) (lf 2214830105)) (node (lf 1614019) (lf 14362001452) (lf 1614019) (lf 1614019)) (node (lf 62129722712109) (lf 6125057697579801018376) (lf 62129722712109) (lf 62129722712109)) (node (lf 3440943) (lf 882798992701292586) (lf 3440943) (lf 3440943)))) (node (node (node (lf 22541666164741) (lf 3260771) (lf 1098986069003108412) (lf 22541666164741)) (node (lf 11142328850567594852366) (lf 1135009369000722456) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 5302214727) (lf 113262583201856) (lf 5302214727) (lf 5302214727)) (node (lf 2023543) (lf 6272640663966070390804) (lf 2023543) (lf 2023543))) (node (node (lf 10805715081) (lf 10939105304) (lf 10805715081) (lf 10805715081)) (node (lf 134702591025317) (lf 1080973872201596956) (lf 134702591025317) (lf 134702591025317)) (node (lf 138003407855819) (lf 8855419057754612645974) (lf 138003407855819) (lf 138003407855819)) (node (lf 114852675792889672658419772) (lf 6567788577942053109796) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 85232590957988797898440714) (lf 12080144436) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 855786745484361882) (lf 1117004865827602472) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 7315726437) (lf 909834883244310596) (lf 7315726437) (lf 7315726437)) (node (lf 3457297) (lf 765703203097755686) (lf 3457297) (lf 3457297))) (node (node (lf 1351843) (lf 837748699420786704) (lf 1351843) (lf 1351843)) (node (lf 1630279) (lf 117659421818926) (lf 1630279) (lf 1630279)) (node (lf 7584211023) (lf 7231871349203642138632) (lf 7584211023) (lf 7584211023)) (node (lf 3391803) (lf 7969822200036403380274) (lf 3391803) (lf 3391803)))))) (node (node (node (node (node (lf 286725) (lf 3277117) (lf 945853783786094642) (lf 286725)) (node (lf 29140078370853) (lf 95667175669776) (lf 29140078370853) (lf 29140078370853)) (node (lf 118211393167559) (lf 9298239972726016966702) (lf 118211393167559) (lf 118211393167559)) (node (lf 16175194343) (lf 9002758780282980319240) (lf 16175194343) (lf 16175194343))) (node (node (lf 9740061028098951421956) (lf 3228009) (lf 108858899480636) (lf 9740061028098951421956)) (node (lf 11745419407) (lf 1116998268757737496) (lf 11745419407) (lf 11745419407)) (node (lf 131405532717199) (lf 136352327729216) (lf 131405532717199) (lf 131405532717199)) (node (lf 7986667575) (lf 747678908983590932) (lf 7986667575) (lf 7986667575))) (node (node (lf 5570207763) (lf 1597464) (lf 5570207763) (lf 5570207763)) (node (lf 1098979476296319124) (lf 113260167282716) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 1126020867820175514) (lf 12818645087) (lf 1126020867820175514) (lf 1126020867820175514)) (node (lf 1153060609606975708) (lf 747687705345048612) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 12550627475) (lf 13087719478) (lf 12550627475) (lf 12550627475)) (node (lf 35738222026805) (lf 1117005965339246632) (lf 35738222026805) (lf 35738222026805)) (node (lf 7315693637) (lf 107759388057668) (lf 7315693637) (lf 7315693637)) (node (lf 3293461) (lf 801732000385220646) (lf 3293461) (lf 3293461)))) (node (node (node (lf 1204363) (lf 3211591) (lf 909824988512075826) (lf 1204363)) (node (lf 88859811120682653817520134) (lf 112159850332176) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 118760746303684) (lf 119858847760436) (lf 118760746303684) (lf 118760746303684)) (node (lf 8657969257) (lf 828737102253850632) (lf 8657969257) (lf 8657969257))) (node (node (lf 1400971) (lf 3482023) (lf 7248609340) (lf 1400971)) (node (lf 92484965266054652776169490) (lf 14362001432) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 12470512453668972421186) (lf 1135020369217814606) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 66528305946681) (lf 801722104780570644) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 29139004497941) (lf 1134996726765027356) (lf 29139004497941) (lf 29139004497941)) (node (lf 135801968320663) (lf 136347495268392) (lf 135801968320663) (lf 135801968320663)) (node (lf 139103053766813) (lf 882786897200971796) (lf 139103053766813) (lf 139103053766813)) (node (lf 2105595) (lf 7231952429390097743908) (lf 2105595) (lf 2105595))) (node (node (lf 10537361557) (lf 13087801408) (lf 10537361557) (lf 10537361557)) (node (lf 33538661785629) (lf 864790088797028396) (lf 33538661785629) (lf 33538661785629)) (node (lf 16577781959) (lf 115455701016658) (lf 16577781959) (lf 16577781959)) (node (lf 3440927) (lf 882796793678037030) (lf 3440927) (lf 3440927)))) (node (node (node (lf 1220741) (lf 3162451) (lf 990893079265771576) (lf 1220741)) (node (lf 57727112224777) (lf 112155286634520) (lf 57727112224777) (lf 57727112224777)) (node (lf 113813212455051) (lf 9150512902146787754038) (lf 113813212455051) (lf 113813212455051)) (node (lf 16577880275) (lf 8117450172732132589576) (lf 16577880275) (lf 16577880275))) (node (node (lf 112160656146564) (lf 3375485) (lf 107759388131396) (lf 112160656146564)) (node (lf 31339638579237) (lf 918820090991149084) (lf 31339638579237) (lf 31339638579237)) (node (lf 119311441748119) (lf 119860458373196) (lf 119311441748119) (lf 119311441748119)) (node (lf 1153058410315055288) (lf 990873288056471572) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 1677910023) (lf 136352529055784) (lf 1677910023) (lf 1677910023)) (node (lf 35737953542169) (lf 109963377033256) (lf 35737953542169) (lf 35737953542169)) (node (lf 843877) (lf 1098968476817285156) (lf 843877) (lf 843877)) (node (lf 17249050873) (lf 8117450188125295378468) (lf 17249050873) (lf 17249050873))) (node (node (lf 778255) (lf 13826023502) (lf 778255) (lf 778255)) (node (lf 11806492703664705601592) (lf 112163608428588) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 7315742795) (lf 6272559592575707807752) (lf 7315742795) (lf 7315742795)) (node (lf 3162411) (lf 909820588183748650) (lf 3162411) (lf 3162411)))) (node (node (node (lf 11208351879) (lf 3490139) (lf 990893080071340088) (lf 11208351879)) (node (lf 59926403964965) (lf 109963242799128) (lf 59926403964965) (lf 59926403964965)) (node (lf 59929625469003) (lf 918844288031883328) (lf 59929625469003) (lf 59929625469003)) (node (lf 136905641320629) (lf 1098953083654602760) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 11745222791) (lf 918841536031588368) (lf 1098993765584830546) (lf 11745222791)) (node (lf 64325524299813) (lf 7084387479601361141788) (lf 64325524299813) (lf 64325524299813)) (node (lf 16711885001) (lf 9150666037728258162766) (lf 16711885001) (lf 16711885001)) (node (lf 16846119099) (lf 9002920916466635718676) (lf 16846119099) (lf 16846119099))) (node (node (lf 84626873552489231146975240) (lf 136350381572140) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 136352328261814) (lf 112163608428584) (lf 136352328261814) (lf 136352328261814)) (node (lf 1925351) (lf 107758515421244) (lf 1925351) (lf 1925351)) (node (lf 3285391) (lf 990882085223497764) (lf 3285391) (lf 3285391))) (node (node (lf 4362346513) (lf 819734300642705424) (lf 4362346513) (lf 4362346513)) (node (lf 1459221259950268482) (lf 1135024762163740716) (lf 1459221259950268482) (lf 1459221259950268482)) (node (lf 62129722466349) (lf 7231862342004387381256) (lf 62129722466349) (lf 62129722466349)) (node (lf 3277107) (lf 909820590465564714) (lf 3277107) (lf 3277107))))) (node (node (node (node (lf 155659) (lf 3440961) (lf 97863783120946) (lf 155659)) (node (lf 88255274414891845003001860) (lf 8855247882485865283600) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 118210990497927) (lf 918844287226576948) (lf 118210990497927) (lf 118210990497927)) (node (lf 16040943791) (lf 7231889363602151653384) (lf 16040943791) (lf 16040943791))) (node (node (lf 900799099506311300) (lf 3178861) (lf 111057654333500) (lf 900799099506311300)) (node (lf 12953444497) (lf 1638424) (lf 12953444497) (lf 12953444497)) (node (lf 130855776862350) (lf 9150666030031676768320) (lf 130855776862350) (lf 130855776862350)) (node (lf 16577880279) (lf 6789167512429386874900) (lf 16577880279) (lf 16577880279))) (node (node (lf 10403094675) (lf 107212853018652) (lf 10403094675) (lf 10403094675)) (node (lf 1499191) (lf 136349911810076) (lf 1499191) (lf 1499191)) (node (lf 51133398229021) (lf 891787499385962504) (lf 51133398229021) (lf 51133398229021)) (node (lf 140754468896988) (lf 7231889378995314442276) (lf 140754468896988) (lf 140754468896988))) (node (node (lf 14698373275) (lf 1135007172595253302) (lf 14698373275) (lf 14698373275)) (node (lf 33539064504365) (lf 16107044904) (lf 33539064504365) (lf 33539064504365)) (node (lf 6778560549) (lf 108858631249990) (lf 6778560549) (lf 6778560549)) (node (lf 3424537) (lf 7969822193439333613606) (lf 3424537) (lf 3424537)))) (node (node (node (lf 7158066364012550996100) (lf 3342663) (lf 972875383295377458) (lf 7158066364012550996100)) (node (lf 1035927981531652258) (lf 131951059927056) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 118760746303624) (lf 9298239976024551850036) (lf 118760746303624) (lf 118760746303624)) (node (lf 7986913395) (lf 828737105475076104) (lf 7986913395) (lf 7986913395))) (node (node (lf 13624369291) (lf 3228021) (lf 891820485607211076) (lf 13624369291)) (node (lf 102816619602099) (lf 16912449560) (lf 102816619602099) (lf 102816619602099)) (node (lf 102158438020456222074355730) (lf 16644636792) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 113643491687329514818043960) (lf 7305739396888977145876) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 10182836931262867980292) (lf 102265520603176) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 9076653868811560468630) (lf 918829986595848232) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 139103053652125) (lf 105013293449236) (lf 139103053652125) (lf 139103053652125)) (node (lf 2056439) (lf 828752498637864996) (lf 2056439) (lf 2056439))) (node (node (lf 14832378013) (lf 113263120072739) (lf 14832378013) (lf 14832378013)) (node (lf 95509714830349899919687724) (lf 963869282075574316) (lf 95509714830349899919687724) (lf 95509714830349899919687724)) (node (lf 62129454243881) (lf 990910671653404760) (lf 62129454243881) (lf 62129454243881)) (node (lf 3195173) (lf 91266713714726) (lf 3195173) (lf 3195173)))) (node (node (node (lf 13221666949) (lf 3293523) (lf 7305793459875714990136) (lf 13221666949)) (node (lf 1400875) (lf 136347495235608) (lf 1400875) (lf 1400875)) (node (lf 120410416439435) (lf 7527136375461634375738) (lf 120410416439435) (lf 120410416439435)) (node (lf 16309182643) (lf 9002902895471056437256) (lf 16309182643) (lf 16309182643))) (node (node (lf 3154255887) (lf 3473789) (lf 945864780647383110) (lf 3154255887)) (node (lf 33538661834773) (lf 1116978477548240924) (lf 33538661834773) (lf 33538661834773)) (node (lf 972895731106496662) (lf 8043744298613848326220) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 8389615675) (lf 7453367392674450538516) (lf 8389615675) (lf 8389615675))) (node (node (lf 12282159251) (lf 100066497314860) (lf 12282159251) (lf 12282159251)) (node (lf 66524279119897) (lf 1116992771199516712) (lf 66524279119897) (lf 66524279119897)) (node (lf 942183) (lf 909820589593149482) (lf 942183) (lf 942183)) (node (lf 17249018097) (lf 891802893421166628) (lf 17249018097) (lf 17249018097))) (node (node (lf 1319055) (lf 16107044899) (lf 1319055) (lf 1319055)) (node (lf 12953526433) (lf 119860189937708) (lf 12953526433) (lf 12953526433)) (node (lf 7181262891) (lf 7231790284410349322248) (lf 7181262891) (lf 7181262891)) (node (lf 3375405) (lf 93465468174378) (lf 3375405) (lf 3375405)))) (node (node (node (lf 13356032135) (lf 3277149) (lf 1098979471933669432) (lf 13356032135)) (node (lf 1351139264859291684) (lf 918834384642424856) (lf 1351139264859291684) (lf 1351139264859291684)) (node (lf 59929625468997) (lf 1117002671636545600) (lf 59929625468997) (lf 59929625468997)) (node (lf 139104664461493) (lf 6789140490831622602772) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 1187857) (lf 13087408144) (lf 1098999263142936668) (lf 1187857)) (node (lf 101716973740197) (lf 900825489059872796) (lf 101716973740197) (lf 101716973740197)) (node (lf 67626072694811) (lf 136353804124246) (lf 67626072694811) (lf 67626072694811)) (node (lf 68727732084829) (lf 972858890620960788) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 84628054252200188107194376) (lf 138546787147820) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 67623924883483) (lf 131954818023464) (lf 67623924883483) (lf 67623924883483)) (node (lf 1990891) (lf 6979838012) (lf 1990891) (lf 1990891)) (node (lf 3350935) (lf 6567806593440074252326) (lf 3350935) (lf 3350935))) (node (node (lf 12953329809) (lf 900805697044971536) (lf 12953329809) (lf 12953329809)) (node (lf 11953940561512599404548) (lf 100067235512366) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 110016382146554406048989228) (lf 8117306057544056471560) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (node (lf 3359031) (lf 9002983978956046925866) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 1138821) (lf 3547567) (lf 7748515314347014651954) (lf 1138821)) (node (lf 125355399856260) (lf 900825488254566416) (lf 125355399856260) (lf 125355399856260)) (node (lf 7896134315035445444742) (lf 1135017069340753972) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 8855513644349823500462) (lf 765686710423339016) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 1138699) (lf 3309933) (lf 115455969345596) (lf 1138699)) (node (lf 12886327440) (lf 138551887888408) (lf 12886327440) (lf 12886327440)) (node (lf 7583948817) (lf 963882483865796684) (lf 7583948817) (lf 7583948817)) (node (lf 16577650871) (lf 8117333085738890510356) (lf 16577650871) (lf 16577650871))) (node (node (lf 14161207443) (lf 837759151358033948) (lf 14161207443) (lf 14161207443)) (node (lf 93696104730989123407855638) (lf 100059182366760) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1567303803656044572) (lf 990866691188293640) (lf 1567303803656044572) (lf 1567303803656044572)) (node (lf 1056863) (lf 8117333094534983532580) (lf 1056863) (lf 1056863))) (node (node (lf 33537319477269) (lf 927843788759089210) (lf 33537319477269) (lf 33537319477269)) (node (lf 68723570860077) (lf 1080981565829988392) (lf 68723570860077) (lf 68723570860077)) (node (lf 134155788124324) (lf 972888576562495562) (lf 134155788124324) (lf 134155788124324)) (node (lf 3375389) (lf 891803990382575654) (lf 3375389) (lf 3375389)))) (node (node (node (lf 4630585349) (lf 3260747) (lf 9003001997752602951730) (lf 4630585349)) (node (lf 31338833174565) (lf 85764859985944) (lf 31338833174565) (lf 31338833174565)) (node (lf 50032947060747) (lf 8855301946572114755638) (lf 50032947060747) (lf 50032947060747)) (node (lf 7986896947) (lf 945830694041911304) (lf 7986896947) (lf 7986896947))) (node (node (lf 10537279621) (lf 3375481) (lf 9002920942854914785348) (lf 10537279621)) (node (lf 102816619585683) (lf 1135039055815114776) (lf 102816619585683) (lf 102816619585683)) (node (lf 981902380672499858) (lf 1117024662405972080) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 136905775554745) (lf 828743702276407316) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 810733704834072708) (lf 113262784528424) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 66524279136309) (lf 109963242799144) (lf 66524279136309) (lf 66524279136309)) (node (lf 778319) (lf 882795693293994020) (lf 778319) (lf 778319)) (node (lf 1153058960071049406) (lf 909817289648865316) (lf 1153058960071049406) (lf 1153058960071049406))) (node (node (lf 270359) (lf 1638595) (lf 270359) (lf 270359)) (node (lf 516151) (lf 12214255660) (lf 516151) (lf 516151)) (node (lf 66528037642281) (lf 120953527591004) (lf 66528037642281) (lf 66528037642281)) (node (lf 3326245) (lf 801734199140040746) (lf 3326245) (lf 3326245)))) (node (node (node (lf 2617319431) (lf 3490135) (lf 891813888269008952) (lf 2617319431)) (node (lf 90068884532266470469812234) (lf 105557411594264) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 8634058123378647646346) (lf 13423296570) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 68727597867109) (lf 945830695518486536) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 5301723143) (lf 3408255) (lf 9002983996548232970314) (lf 5301723143)) (node (lf 64324987412501) (lf 109961632120860) (lf 64324987412501) (lf 64324987412501)) (node (lf 1777753) (lf 9150666036628746534988) (lf 1777753) (lf 1777753)) (node (lf 16980599027) (lf 882786898073387028) (lf 16980599027) (lf 16980599027))) (node (node (lf 14429905047) (lf 112163272884268) (lf 14429905047) (lf 14429905047)) (node (lf 66524279021593) (lf 12482723880) (lf 66524279021593) (lf 66524279021593)) (node (lf 942147) (lf 882803389875388466) (lf 942147) (lf 942147)) (node (lf 17248952513) (lf 909817291662245924) (lf 17248952513) (lf 17248952513))) (node (node (lf 1564827) (lf 16913031292) (lf 1564827) (lf 1564827)) (node (lf 581699) (lf 13690830892) (lf 581699) (lf 581699)) (node (lf 16846250155) (lf 666607518621007880) (lf 16846250155) (lf 16846250155)) (node (lf 3522861) (lf 7748515309948968140842) (lf 3522861) (lf 3522861)))) (node (node (node (lf 22541129293831) (lf 3162467) (lf 990899676335603772) (lf 22541129293831)) (node (lf 61026049777679) (lf 864793387331960856) (lf 61026049777679) (lf 61026049777679)) (node (lf 14832738501) (lf 7896125303430559924288) (lf 14832738501) (lf 14832738501)) (node (lf 1117027414004498612) (lf 738671709728833556) (lf 1117027414004498612) (lf 1117027414004498612))) (node (node (lf 10805715081) (lf 89620666875928) (lf 10805715081) (lf 10805715081)) (node (lf 134702322573477) (lf 927851484870721564) (lf 134702322573477) (lf 134702322573477)) (node (lf 121510733439131) (lf 136355548954736) (lf 121510733439131) (lf 121510733439131)) (node (lf 68727329235005) (lf 1098959680724336660) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 6107144219) (lf 837768497676632116) (lf 6107144219) (lf 6107144219)) (node (lf 138001260109995) (lf 13690830888) (lf 138001260109995) (lf 138001260109995)) (node (lf 1990819) (lf 134153237332028) (lf 1990819) (lf 1990819)) (node (lf 3326217) (lf 7305676356389798494246) (lf 3326217) (lf 3326217))) (node (node (lf 319523) (lf 918813493921382416) (lf 319523) (lf 319523)) (node (lf 8412634141899923931268) (lf 13423198254) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1957999) (lf 6272640657369000624136) (lf 1957999) (lf 1957999)) (node (lf 3506487) (lf 1098971775352242218) (lf 3506487) (lf 3506487))))) (node (node (node (node (lf 1138823) (lf 3260741) (lf 882803390747803698) (lf 1138823)) (node (lf 30239724216359) (lf 927851484065415184) (lf 30239724216359) (lf 30239724216359)) (node (lf 119310502125765) (lf 9298077846437966217268) (lf 119310502125765) (lf 119310502125765)) (node (lf 7584211049) (lf 7231925392399170682888) (lf 7584211049) (lf 7584211049))) (node (node (lf 5033385995) (lf 3375473) (lf 1098997064119550012) (lf 5033385995)) (node (lf 16107700368) (lf 1117004865827602456) (lf 16107700368) (lf 16107700368)) (node (lf 1513271052682756112) (lf 1135019269706186828) (lf 1513271052682756112) (lf 1513271052682756112)) (node (lf 66528440295481) (lf 801722101559345172) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 7748434236364146507923) (lf 13087506460) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 135802102669491) (lf 112155286667304) (lf 135802102669491) (lf 135802102669491)) (node (lf 14832853197) (lf 860280997248581652) (lf 14832853197) (lf 14832853197)) (node (lf 974959) (lf 801730897652367396) (lf 974959) (lf 974959))) (node (node (lf 85837127663781805736280084) (lf 1080966176089964602) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 68723839311925) (lf 1135043453861691432) (lf 68723839311925) (lf 68723839311925)) (node (lf 7047274535) (lf 111057922941002) (lf 7047274535) (lf 7047274535)) (node (lf 3490077) (lf 91266713354278) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1122437) (lf 3244369) (lf 882806686598266936) (lf 1122437)) (node (lf 57728185999399) (lf 98959536488472) (lf 57728185999399) (lf 57728185999399)) (node (lf 99740291233316286277107722) (lf 13423263798) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 16577896691) (lf 74774038937608) (lf 16577896691) (lf 16577896691))) (node (node (lf 85771571773572) (lf 3506553) (lf 9002983993249698086980) (lf 85771571773572)) (node (lf 8929061900174174208146) (lf 810733698323644444) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 1761367) (lf 8855365009061525962828) (lf 1761367) (lf 1761367)) (node (lf 136905641107641) (lf 891794094777925652) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 810733704834072708) (lf 1597480) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 31339772715033) (lf 981883680853491752) (lf 31339772715033) (lf 31339772715033)) (node (lf 14765719712) (lf 972867685841567780) (lf 14765719712) (lf 14765719712)) (node (lf 8658067521) (lf 90166933291044) (lf 8658067521) (lf 8658067521))) (node (node (lf 221199) (lf 1080976068271767619) (lf 221199) (lf 221199)) (node (lf 1564855) (lf 1135009369000722476) (lf 1564855) (lf 1564855)) (node (lf 13282196226605860044840) (lf 134148204101695) (lf 13282196226605860044840) (lf 13282196226605860044840)) (node (lf 3326247) (lf 7969822195638356869162) (lf 3326247) (lf 3326247)))) (node (node (node (lf 9597689991) (lf 3277145) (lf 8117540271112959230008) (lf 9597689991)) (node (lf 1053937981793255562) (lf 136347495268376) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 6241755211) (lf 131953878499386) (lf 6241755211) (lf 6241755211)) (node (lf 13724918087124272316468) (lf 990866691792273416) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 11745239183) (lf 3539327) (lf 1098989367538286666) (lf 11745239183)) (node (lf 31339638464533) (lf 6862999529118679597084) (lf 31339638464533) (lf 31339638464533)) (node (lf 189124053770264) (lf 131955220676686) (lf 189124053770264) (lf 189124053770264)) (node (lf 16846315739) (lf 9002902902068126203924) (lf 16846315739) (lf 16846315739))) (node (node (lf 31337759285257) (lf 117658683621420) (lf 31337759285257) (lf 31337759285257)) (node (lf 136902151184565) (lf 12885426216) (lf 136902151184565) (lf 136902151184565)) (node (lf 1925349) (lf 1098983324385181746) (lf 1925349) (lf 1925349)) (node (lf 3219847) (lf 945846088949710884) (lf 3219847) (lf 3219847))) (node (node (lf 2214830097) (lf 1135026963804553306) (lf 2214830097) (lf 2214830097)) (node (lf 1630403) (lf 14630469676) (lf 1630403) (lf 1630403)) (node (lf 59930564993069) (lf 6272631650169745866760) (lf 59930564993069) (lf 59930564993069)) (node (lf 3457327) (lf 9002893906963499352106) (lf 3457327) (lf 3457327)))) (node (node (node (lf 22541666230281) (lf 3309923) (lf 909835981346619452) (lf 22541666230281)) (node (lf 11142328850567594819598) (lf 109964048203800) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 5302181903) (lf 9150512907644345892928) (lf 5302181903) (lf 5302181903)) (node (lf 8121147507) (lf 6567788569145960087572) (lf 8121147507) (lf 8121147507))) (node (node (lf 1204243) (lf 13086588952) (lf 1204243) (lf 1204243)) (node (lf 134702591025301) (lf 1117002669220626460) (lf 134702591025301) (lf 134702591025301)) (node (lf 138003407855771) (lf 9150566962934502342742) (lf 138003407855771) (lf 138003407855771)) (node (lf 114852675792889672658288700) (lf 6789149506826970382372) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 10537361555) (lf 1135006073083625524) (lf 10537361555) (lf 10537361555)) (node (lf 1126004372998078634) (lf 1135019264605519912) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 7852597349) (lf 945863680263340100) (lf 7852597349) (lf 7852597349)) (node (lf 3490065) (lf 765703203366191142) (lf 3490065) (lf 3490065))) (node (node (lf 1368227) (lf 109960826814480) (lf 1368227) (lf 1368227)) (node (lf 12027736550504854511682) (lf 119858445107246) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 7584210991) (lf 7453232278088559411208) (lf 7584210991) (lf 7584210991)) (node (lf 3440955) (lf 828760195219259442) (lf 3440955) (lf 3440955)))))))
set_option maxRecDepth 524288 in
private def p31938 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3efc13a85c904ce08443d687b30eba1d9c3e388b104aa4624050905f109b4164238884ca38f18cc31a905b023a3ff21fad1b91e524684759803901fa41948ca91c303ea15ec10787b30ece22c48de905120c60fd48c4847720bd4626379866087eb46e479491a11d6600e407e9065232a470c0fa857b041e1eb43ae88770f661d9c2b191bd20a2011483191891f7e17248e3905907b2156c2ce83f520a9471e2bd85630abe21364268456a31346542b2855d2311468607e9065232a46e479491c30aca158c8de9051008a00bc0888ffd0c6a15ec83191a1238e47221fac42107e947260fa919d041546868dc8f29232a15942ae8d6304763e3c11882872341471e3d987671162469482251c58b8e17ba8e1c5650ac60bac16a8eb31ffa0104088802ea37b46f422d91c1807e03e406151bd807e46e4794803d03ea465407e90650af615942b1802f07de20843b587b523823efc8c5820f05d646f28e0c03d237e41128dec2d5237a3aca8dfc1f505ce099410851bd82223ff21f7c3d507dd46e68ca80f90086022a8cfc2c30429465682280631f1e07dc07e90650af64654794823b05ce418c8cf826b041546568ca806100be00546b1859520a200ec75980f9235302fc0d381ad03b546560318f8f00c2017c00a80fd20ca15ec2b2855f1ac646a4106905120c646e47df825f04c209d4822919503b6060c07c8094a32b1bd4032905500c63e3c0fb859d07ae014c00a80f7018602fc22d81ad07d63acc40c881d103e0ba43ae87630ece46543dc8893116217ac11285b70cc546ee37a9044a37346a40318f8f041a414483185c900ca41541eb80fd20ca15ec82282690dea11ac8dbc3eb0be646d640e91b3916a224a8d7c27501de186414d5191a322083a106c1f70af6165479490630476467410651a980ca41548d79051235246c62ca8f28a3530084029806520aa46bc82890630f5a1d7443b87c70f72018c7c781f70b3a0f5c00a80fd20ca15ec2b285610476089c18791a91f7e1724133855b0c6a3ff4160836b04ae028482c80f908e6030a8d7c7b50ed620841eb91ad8af60fb28d5c4b920b546a603290550b3a018c7c787ad0eba1ee402981f70476089413a91a78aca157c12f519f80c63e3c11d857b233d469617391a38dea19828cfc7af0ebe22140329055232f167489bc6230b7503f68319197226e164c794859120a200f40fa857b0aca158c2ae8d63233e084487f823b048e3e3c7148063046608c414391a11d660b4c7fe8325007e00bc08c80fd03b546368c687c6a34315942b18041005e455c07ec0fd0115467e2c98f2920c646761359044a31715942ae823b231544de2c98f290b22414401e83d520c615ec8cd83eb0b263ca48319187012e007c2c89051007a07d42bd85650aba2064410875d0ed61f1c3da90ff04763e3c118828104ea44dc7df519b88ca46660549058a32f1ed43b588210b263ca42c89051007a0f542bd846b07d5213642688b122e21984379905ea32b171c82c85550aa6116c23a917d20be207c37991938ece22c4330519185ce41128c7c69702ae0caa8c6c8c31031462e7c79189850208c28c2d0630b2a3ca48c390610af6157404b83d90c4646142f791230879461e13380a71f7d4616015801f08f611f420c9054a307007c00b808ea3030f541f3517f836204e28bec58b00760fba8bdc5750ac245e623b83faa2ef041c09751758b1a0bac10851738d2e055c268517189d613d482d916f87b618cc08384aca2db04bc8b5c7b30f0b22743c2516982961a0c8b3c16d0d6245963c98875117d457e1db81490d0a0c6435891298fde235445b41418db6141209dc141003204ea04ac0a7017d024e04a8015012517d623091288be30f848af45498bea15242f85163a2ae04da8b0c5c708ce17ca8afc5d9016211528a7cecd05fa3aaa003c007000a453a8aec0a722b70a0412f5159826e009c8ab80fb017d455e087810d03b545563f188c3115544fe89f87b8a2a7185424651518c2a124278bc2691e2d3c4e78982691e6d1c3e1ee83f48e1b1c34393870ea20b01b401742f984060be488251298012000c894514f8c6a0aaa8a6c26922711efe3b787be905b21cc416514b85020a6a890d1210f8d452646a889ea28f230c418514587ba0fea412c75d1049450e00380010b3e0892895c007000a0b44895514187ba16541fd513f9186220a88ec3dd223944f646187c6a277209c4195139800e000c89bc5c904a944d62e485c71fa944ce3b3884ca2630024000912f8b3a100a896c75f110944ae1b6863505591f9e3b387e6904f1d7c41351298b8e10f2893c1fd05f60852892c3dd07f1448e41891219186223a88fc595218d44762c883faa23707f410a5119822204fa88bc7410d59085e0fe8216a22b230c3dc51138fca1f2645a87c8a22307f410d477d914e1df2887c15102aa00ba886c153029e00ba885c1850a094426037823287970ecc1e5510785e219ee08882bc8ceb19ec2b08674a20b044432282bca20306040c28456a1ff07d410650fda1fe43f48808f43058e404287fd0ff05ba0b1416c8f22a2071cb439381830701440616582e11e3d43f687e90ffa1fe0b441738f1ca1ff3cc41669000a1fb3c947fd82d5209943ee8248623209543e6033806b03b543d602590f4a1ef011c09f43e987aa0fa287ac47307f5) (ReplayFast.packedGroup 6 0x2528bcc04b22f10e061de8380a3c3010c61cc06301151f3640487cc969f30e41a8833b169d30e65b1833f18710fee02883fa94eb29d45278339150d477e08984baa3bb0074012808aa3b7008404551d980c608ca8ebc5a90b4a1cda155c1fb055547561f181130971474e36e8380a3a31d341e951cf87c612e28a4c88b0eeb21cc3ba50b1a16211f485b47d9a2921f621c1c3bd070547361de86dd0705472e2ec80b104c1472639d86590dfd471e2c085bc8c1f184c3078578a3871d542a251bd8b020fb28ddc1f90142095a10dc1fd043520864398820843316540288218a373164c33951b7820e00e4175917522d604b23c3c8730f0d46c61ab865e8437012410d51ad90461e264048788a357014410b51a183da1c9c8cfc52b0a8538a62d58e28a33b0384246519b87761d640f983d2a3331d642a151918bfe0ee4067827ca31f232446588a0a2131cfc1e4430183fa0c04884518b87aa11ac1f5c58707d508362c280350419461e2c286f50be546163f18780a2e303243a38736a0cb1d64832515b82c204b28a9c0a104a9448e31a81050cc2455415647e391861f8a884c04d043141960f985449e9b3d342c6858921953d367a585851e990c5e1db8316a0c300dc1f5808120bf13f440d505b806e0faa118c1ff00de0a241185059863638a282ac0a908a541460c2818108a53ff6887802f02fe076a7dfc80b1f1f23543ec479991961e62442c6851109032636c86d70af10316062801701913ca60ff82309d6702a422a4e2983fe44226b1c5ff043e09fa619c0eb22a526fe05484569127012410b4885876e087c2ff827f03860c623e3c04722ae00ba3dcc3bd0dca181439b47738ab6462c2f9476f85ae0414097476786a20cfc61947638b06083a3afc2390ebb43fc33dc0830ab31ebc27ec8c50ee503f607e906087cf03e4045420d83ea04fe173826b042103f62bd85650ac203f483283e71c5213f409f905907b2156479481f5048e1f1c7c7859f00ae083482887670eba1ee4113830f0ebe083c16182eb05aa3acc33d8ffc8ebf1ebc3af8773110a1dba106c3e71c521564794824709fa04fc82c80fd20ca15ec83185c7041a43fc3d890450ec61bd444984610be5083683183e71c521f1c7c780570b3e1564794824703ea13f42b2855f04ce461c7df820d04be1eb413a875d0f7208923e3c3e71c521564794824709fa15ec83187c721fe1ec43b18893027e416407e9065237626fa4e1c1f10eb215124dfc5c70c4617b2426c19309d61bac29847c78aca157c133918722b63efa3b3c81907d915661f38e2909fa04fc82c83d901fa15ec2ca905120c611941f5881910361d743af87b910ee1dcc44285590ece1dbc7c7884d138641542ce89bf0f8d270e2b1855d00de10c420d49bf8aca157c2ae81f903f63efc7fe828104ba0abc117484da0ca158c2b08633238e46aa3b7c1f70b3e090402b8225010646bc2dd47678aca08522acc5650ab2085602482148ab303f483283e71c5213f409f905907b21654828857b20c611941f588190eba211c25f876f109a207c3b388b1103a1d8c44987b90b8e15942b1855f0586084c82286f50bd646dc330866304d2153c2ac85b71f7e029c12f915d005e09d47c780530449213607f91c7023a12ac82d476f87ce38a42ca905109fa04fc82c83d90af6418c23283eb10321d7443b80fd20ca15942ae8d631ffa463c0fd86350f8e16742cf905522123e3a383c6dd0e6d13f601b80352362414209fc0a901fa41942b1855f027e0f541ed905120b6418c239845709ea13f482f86f308da188c4e189bf0e921c1a09fc3e71c5215ec09f90510b2a3ca4831824708e6012c89187b70ede21444265123a33a43fa426c6230ac6157c054845508f6115c275857b0aca1ebc3af883d110a16ec2a7859d0b3e41547c7806f005e03fc426846d20be13d4256905a909b127c418c0ef01851dae8d987b0827f02a407e90650af615942b1855f235a207440f88210ec61d9c3b5889311621ed409f905f1062115c22d884d20c61bcc31180490bd6154c8cf8660909b0f9c71480fd20ca15ec79481f5048e4642418c13f01fa0f9c1f2905f20ca418c37984310c4632c465687490db61c1a2abc85311aa1e2a09fc0fd20ca0f9c8d688190eba211c1f2855709d613d48b8905b1d6618cc25680ff02163ff409f8431192a11ac831413f8a4a165c02682f5027d155e05485630abe11d422b43f5848e43fa1f3c3f523320fd4418905120c61654794918701fa41941f3863320b6155c2a98097004e15ec2b18561097613ac2308623087e448c2f7483187ea466422e83f501fa41941f3863320b6155c2a98097004e15ec2b18561230220643ae8831087e13ac25d43e7a0c60fd48cc85c707ea2134794859520a2466c07e90650af6188c1f391bb0bd50f9e1ea857b11261d8c40e83e6909b0fd407e857b03ea08148c38597109a0f642e391850842415423086230b3a17bc8cac55b2317223c4618876a30b171c2309184909b46641fac0fd20ca15ec2b285630abe46548dc8f2903ea470c8de9051008a418c01791a11d6600e48e383f51f1e167c10687ad0f661d743b388771162462482f884d0f8f0f642e3855a87eb03f483291950aca158c8dc8f29238646f48288045005e471c8d08eb30072418c0fa857b0abe15741fa918b0462)) (q (ReplayFast.packedGroup 6 0x51c0a282ab0fce1d9292ec17524b906060bf8181005d49761cc925ca4cf164433b46498c921cda932c60104f948b61d2922ca4c71ccc14652618e620e0a92fc17524bb1b3c1b9525b8eaa150a92cc5912249495e39f92558796494e380925191622032927c25106e549368968890a497012c38752498e9614a490752478f6e208a922c6d5086a13ca921c3c9237a05b2920d10d065948fe3738508a47b1a1c91dc14d098548e60c78506a46f1c04468c7a111a148d60bd86d506e548ce0bd84f2a463018c794522f829605b2916c73f079548ae0c28506a45316ac20d522782ee144436684f2a44b1dac2f95223888630ca8dbc89f1f1e1fec8db827ca33f07b48cf5221831e1b9c283521f880e123c39984d2a43b078490dc745079548662918542a42f182c31551bf8a5a46fa90ac1750341484e05480c6a4232054454520f83e2150a900c7990f1946fe0f68542a37b1e4c40951b7837e0dca8d4c60104fd4696899881ea31322c4440517583da15128b4c8210f4d1f363e687a8a2bf017c03081daa2bb1da43d347d58faa09ca8adc1c910fd4566304848ea2a700fc05f912f803e022a891c58b24014426304862aa0c3101c269505b8086446a53ac04722b1290602391a891bf07ec89148dd87aa4182442c34111091d7e01a875e91b713648b448d98066456a46bc34322bd23562c2918891a716348d248cb83be03ca464c037237923165208a7491870ecc88448bd83ea46da1f5c3d507d522d61ea905a914f173c8a9487587ae44ba439c03922e9219e2c691be8ec707d43b1476f80761dba40bc20122b90a9e0fd82a6879b0ecc1e6427d877209f212bc1f904ad09660fc825884ab07e412a444187b211021ffc3d707fd10161eb840486330edc18c422783ee089a112c1f70449088e0fb822284ff0ee413f4279877209e221ec3d908790c561db831484f70ee413d420f83ea083a105c1f5041508460fa8210855b07ec15642a983f60aa21e4c3b307910f1e1d983c6878b0ecc1e244ab87b612aa200c3d70801100e1eb8402894f0f6c25344af87b612ba254c3db095113ce29984f28f47205c3d14815902e20523fcc8170ff11f8640b87e08faf205c3eb47c5902e1f120e4c87503911e7e43a879e907321d441c480990ea219a3bfc8750efd1e4e43a87928027202400947b790121eda3bbc8090eed1fae40487ea8ed321cc3b4487190e621c2421c8731085213e439884e914b229c45247df914e1f7a3eac8a70fa91f0e45387c290ab22f442a48b191962322432c8cb10c91ff646587fc8fa3232c3e8487b91aa21ea3b6c8d50ed9218e46a886290a7235442947fb91aa1fea3f7c8d50fdd227644e88b090df2274437485f913a217a403c89d100d05f645a817c90db22d4436483f916a20fa41ac8b51069180e462860290b7231442d483d918a20f23d5c8c30f551d6e461875a908f230c423472591b61c9244dc8df0e49220646b872490ff2374392487d91b21c9243dc8d30e49180e44d86028ab721f42ad487990f6156a43bc8790ab51eae43b855a8f5322042ad47a790fe156a0e4c7a903911e8e3d581c88f2b1e9c0e4476d8f4607220bec79502f9004e3b680128ed31da400947658eca004a3b0c76100251d6e3ad8012827f07d42c2813ea41b013c8a24371876a0dc21b9c3b506e513c629984f0898314d426044c38a6a130a240c537090110ee1ec843a887f0f6421f443987b210e2256c3db095947e610091f8a3d70ef48f543f987ba0fe28e8c3bb23a147660ff91d8a2f30f748bc43fb87ba0fea8e9c3bd23a5477e1f191dea0b316ac82c421583fa08528ddc5cf237541461f09050a0ab0f8482a49bf87c226fa8bec3d522f93ace1f08eb2a2f7012c8bd5127809a449a146c3c10519096e100825a84bf080412f425d8402097287ac3e121e90fde1ee83f687e70f741f9445987c21162229c3e108a511461f08450a20f080c8834329877e0ca2196c3bf06590cbe1df832e896b0f8c25a4385877a0e121bfc3bd06fd0df61de837c846707fc119422f83fe08ba11ac1ff0469098610082608573080c15c42bd84060af225ec3e3097912de1f184b6845b07fc116441b87be106a195c3bf06550b0610182c08577080c15d42bf84060afa131c20104c510761ef841c88330f7c20c441587be105220bc3df082d11561f0845488af0f8422b44bb87c612ea1e9c3bb07a544061f09100a3eb0f7c8fa51cb8402472a180c593060108660fe8218a417013c88e5185820a0aac8c2812e8f1f22f43c7520983be03cc0df819a885b38a421642318b5608c23d2c7a50391481e01d83eca40b04bc901d1ad07d91f0645e87c090af21d442b47f3917a1fca900c65f23ff0fb48fec821116547ee0828b4ea3f30a0c055825ea3ef1e1c45951f580de16ac20e40e784061b7436b82c081c7039c071802e87db0f541f651f3803a158c10b51f1968a18aa25cc3e3097147be0fe804323b2157410b51ed83c20e2c0ba819e8f43205c3d051eb8dba0dfa1fcc04507f12d1630386050af129ae0bf802e917722f445d4a4194d62d14521833d14812d161aa8343168929ae1ab834106a629aa8f4c041011546ae2ca91aaa3cf1f8c40c4b4f87aa00ec09691ad07d912e632784b894eb2d3c53a51e58d26103426944b9823a12e2479c947121201fc47951e3808e) (ReplayFast.packedGroup 6 0x504e053825ea8231ddc417540f80c600fc1f3540d80964492a05c8770b75502623e8ca4a80f171c3d5533583f215f499a540580924c22a01c10b0c7a1faaa00c027002e04e23d0c7a111354ffe94991c6a7fb4a4c1f753fb809a446a3afc0570ebd4fe6161813aa7ef042c15653f588fa4f9a9cac39127294fce2d787aa844b167c02b824104490fd62c183f4a7e3160c87f53ef8c4617aa9f6c78b02d94e6e2c7939aa7d722ec43e53e985fa086a9f3c05d0b42100a9f2c63323ee45da46dc35711b54f8e2af8260a7c3464c40f53df84ea03bc14b539da73a208a9eec0b10bb211629edc645057d035e00f80be81ab035406b875aa7b3494437e52eb807a4bac1f7413d822204f28fbd1f70cc14f5e3228678a4cb036493253d590b6206a9e9c745078d021e2ac80868227044c25b53d185d6083a9e7c6e7031e0e0a92ac73f0d9a49529e6c63b0d9e0ab2914c06f24511c1e3a48706a7974a4c2dd53c98d5208fc2de53c7a57e473a98cc57f26314f161b58260909f1e1c427812d09b212aa9e1c05d04494a8634292a08c7318e416a82d71b8518e66e482eb1bc10dc631c863d06e14f062b78260a77f213c3f453bd8e9e1b0c9ddc7330c554ee627391c2a76f1a8c26d53b58d2615e29d9c25f2763159c79453af8bb2115a9d6c5390e6d4eae27d84850a76076a99cc5c70c464ce29d4c59d00b2100a89dc59d22754e9e18d8232a74b1b7438453a38b3e4aaa9d0c59d0b794e7e2f18caca73b1e24096466f8cde1c22961c69725854e6e01e8210a733009c0635397855a1dbc9cac3990cc149b60f0926ca72722ec3cd487f93d221fa9c8c4650b8e17ca007c00f05594e3e35f8674a71b2054460538b913a2252990c47526411fae15687eb0f514e263a193878d5a230440a83cca70b1d0c1e6405b83ee026402d8012a707011c9c0c11302714dfe2af856f0ce11efe3df8822a6fb116c063537b8eb61e029bcc019004e030a9bbc5c90bdd4dd600f80c2a6e7006401380c0a6e317242f983992375468e31991a2a2ff011c8bf536f8d4a197a99ec59d00b24cf29b6c20b0ed71dac2f7513b80b244ea9b5c083229216ea9b4c42f224944ee23e840282c7058c09645f588fa17d489d9130a6cf16742dd524d8afa167431185bb249a17ba9b2d13b08794c96992820ea6c715bc131536181de03029afc2e1041d4d7601b83ed20be020a9adc82d0f4d1f362e787cd23754d6600a8216a6af1fcc3ca535582161d6a9a9d16502d14d4621584e8a69f227432f48c987aa23229a6c4f509694d2e02c8084a6931a9461553478ade19ca9a2c03d237e43fa9a0c3bd077e0f049a0822ca68700f48df820ea68300841608569045d4cfe02c815f01094cf643a8083092e16ea99dc3bd0782176405882628ec700d416a8762a67311842f7533790ee16f299ac5c90f554cce2e7843ca66300648a2532d8afe0b5c996532fa26620aa2acc55921fd27a629b80d90391279e4f3833d13d14cb631a931887f310841fc532b8b1208443b59160a653007c06053278b1e00f410893258f6a20841f753238b3a0ffa990c4f5137d4c7e032841aa63b02842e7843ea6370f5c2ce87aaa6331a8c32f53178b2245e298ac6430ce14c4e08e864f05814c460259144a61f46cc2f6530d991e0d0c61b530b8bfe09ec3f0c7e111354c262c98216a60f0ef41e092f0a60b1cd439683c1077618ac14c530386da2efa8d8d1b102594c0609691f70cbd4bfe246841c880b167402c8404a5fb16441fc52fb807204b48b5820ea5f313148ea52f7822604f297ac42507f14bce44e87b2a5e3029c12d52ef8c6a197a966c4d925994bb61da86cf10f54bae92390fe8c93193432452e98d9e1c02973c755241d4b960f891c2a5c7015c01b808525c3417c1f4510583b64afc88252df87fa10aa96ec18f0dce141296dc0db01ba00ba938c74b24e14b660b981a0a5af05d43678370a5ab07cc8cc52d383da1502968c1f10a894b3e343814d0631497e1d6825124bd4b360a5868309814b2e3f987fea46f0e6491b47c7814e08043e352c99c5e058475c52c7868605243428318a58b16dc46b52c382ae1352960c6830d594afe08d811703b52ade2f38ab6a57b07941cf873f068e0f2295dc3bd0306076a93bc0e90c1249da95cc18307054a0e12f860d25054ade30a80eb091d4a6e0a6929aa56b0e241289234a567013c09e52b186e60f2c957c7fd101948e60c191d2a323079c8c887451f1e202c1e6444b8896063c91c8382a55b00fc05f52ab80ae089a954c1bd06e54a9e09381dd033d4a963668700a547055c26952a1862e4a7e3fc889aa53b0f8c1f08502a5371a1c18b444b88960634283529988864a5a0cdd20103354a5e393872b0a0e075424648d191a2068291bc1750d9e48dc0d0515d80ae167c8ae5295808e02fa43bd12d10ed4a4e896881aa52307b492d528f8c12101c247528da2ae04f2945c04122be00ba944d15f01154a1e022870ea50b1e3c40783cca507176424652738e9249ca940c529018949fe3cc81a0a4fb38a4217527b8abe15bc33b52798b26086a91cc25f04b6176491c51a7a236086c00b91a6a4ef102c247527589c212d2939c70b0e6218aa938c5290a8549be0f6852b24b549b61e5926b834249a63cf8812a37f491c1f64ffd8e9646fa3b2c0730855051e05b8ffc828b))) (q (q (ReplayFast.packedGroup 6 0x28c0ed5553809602faaa8c0690831553e2e9825eaa9b02b40ed554b834e031aaa4c1d30655551e2e88eb2aa8b005400f80c6aa87011c06380270271550629692e6aa7f215c4094c1f8bca179c60f553d80920252a9dc42508f154e6101832eaa6f087c96755358a5a1c2a922c5690ade185a0cfc127073a067a432c537248a1b54432419f83ba067c1e4553397b62f5c21a8bde833f203c409878f0f3e067a9a9c1490d0a4d4aa98c347185554be0e684d095ab05d44f44387870e2b4c1c58ba4870f0e741c38ad4aa5b0cac19481531e5151ae1bf946b070154ae0c5825e8ae315c430b540383f6500aa94c4e725a1549e0ff8203065154962e99412833f067c0b455238e621cac384486590ca2202a90c0350cf60fd2a20c6112881547e00e802b018d5476295920eaa37455c09c526ba4d60f22a8cc047027113361f183df0999545e47e88ff0af153d60d580c68e2753d452e46b39ce639d42328e788d5f1acc38986aeaa2b03b40ed55138cb22e4a8e4c719239153ae26994eb09995446055825eaa1f473c284550d8cb229a2a84d5091805542e32c8b3caa1319645f65189a3124a9296fc07325bd45b6083916caa0f22c49525353a6a61ab2a82c027004203b2950c1492541540e0f9950189c2470aa7fc157065d53f60f99270a9f72c340938c28a9df1cac39994eea9eb2b640938baca9c70d74362544da89a538ca7a8f6aa97701642029411a822020a0d2c1a5297553e60938168a9ef019424554f585ae0bac79054f3876e1a1c94f92cea9e3072c2824c4b86aa0cec62554ef89ce1b0a2abc55702d953b627092a2a9d7054425d54e983a60cbaa73c149062d48561ca9214a9cb1a0c26154e3a89a39da0cdc1dd033605a2535c0a50aca158c05b8a6a9187230c92892a4a9c3049c0d1514980b245249b354df8d0a0d0c3584087806a021aa6ec11903b5536e07094daa2cf1a140a49166a2cb45940b654db814a02a4a2594b5091541ae37c86f520d553662858478a9af11941f554d5831e061c25d54d382ae0cb2987d30f0f614f0e2d093c291a30734269466f839a151231cc1e1074a230a0dec17711a24a920b3c12702cd069610286391bb60b4c71241a3834606d40d241b7807243fa0b7c7310e5619ba0b5c16f036e05aa0cfc1bd033d4a4e1759326a38f471c9499180a9a32a2c63383551939490e3a19242a9431174a5054cf86ae2a12a66c06b0465490e0f29242a99711dc38754c9948a049c56254c79992179466648a98bca179c64f47d78fae22a2a62c18f07093d1e7a38f591e96118c7b354c380de3ca2a52c06b294953062f285e716fd52fe02b948ea97b167c112913fa27e16eaa5dc6391be952e60f294b78792502e9c686b08ec3167ca05417d82fa1d82a5ac06d0996106aa59c771010552c639d86590d5952be00b801f012152b6342814922b5035e00a80d6a95739a416b8efca9534b3c0a69356a94f119445a54a5864208caa51c4d9245d52867598f58a93f00cc6f3549d86860d5c58b4ba99766178c5d4549b82220af2a4cd13d114d525e58b8b27068628f28a4d149010552565d68be50cb22f8aa49c027017d3d5634286b09e8f3d547a384671e893d56232846f1ea9523e01b948ea92345a48be548f8106417e82f88b4a91b11d4759548ba7d61ac2a44c8bb1145521e32c83492099521605380c2a6f74dec0975483863a520608a82bca82b5054041547f807e030a5cecb2516f617a45ce547d807618d4891547b84ea0892a3cc59f0b76220c44591151042450c1f754778c6a04141565475a22a08929e5d3cb07dd51cea3087bf044951c65b283ad158551be0829432a8db007c12f546b815a097aa34c5610aba0c6c9d380210581500e1ed9402a6db16249b647cd87b21f329b7c57f26dd44de2be9136a3470ba48d1444b8dce112a46fc2d711bd507e2c1941ea8cf03e49565429807250a2a32c581240d1c1e1de8706a32f15f48cb53918b0e4e4299cc57d267127a61dc89e8a48b05ec9224d638772358aa31c58f28c50fd601a83f4a74709049d152d787324b5a90cc1ed243148b60f0922ca33307bc8cc48a783f2229a439c1f510e545660709158a8c700f41f754618b0222d2a2fc04b08e6484aa2ec58b07d9516e27a8456a5471a5c95154598c8a0bcc33b43178d0a0c5aa2bc523252151560f6853ea8a7174422c54518b461062a27c06903b5120606c860109015136a26903b05d63a92a26c2d505a63bdaa25c0e103b551260f28168a88f07fc1ef85ab0191212e436884aa88b511423784652119511683b846720e5510e5788c0d024e2a0aa20c60d0af14a6628f84432532150c0e581cf0a0e1cc4246454183e61d642a0543f815e13ec22b543d814e0982a1dc7470d8550e60f583d2a86f118423e8cbea66312dc2b0933087f716541fd543580720bac9f254338c6a0aaa1ffc47d07fd50c617982bca85f1914339516d807245b4107542da35a04baa15d2c1116f214c45b542985be083a9f4c59327d1509e2c99424905b20b43da533f80664cfaa10c2e928414da62ca805126d15096021821682c7041c0b153c58fc607ec3d582ad0b864f12a11c31b057a00849d3542183321bdc9f2541f848e083aa0ec03b07da20643f1810505564b1c5a7541ba5e6083aa0cc81d282f46cc2f54763848e1d8aa0ad1150ee1) (ReplayFast.packedGroup 6 0xf2e1d183ca8dc304cc09a80e2823f0e0408f86e70dc212d28d4c0d9235157f63a9835f287157ee1fe84c2abf31a0c26c86b0abef1a2c830c40720c257d60ec848ea9cb052c26c94e4a9d71384203842ea37b03ac30a95d9186510368de958481931b6c36b872f09ca50ec33594eb081a0322af9c407256d57c6198919aabdf18041dc8533101e204c405885513d221ec27784c0abdb1994a1d55eb840e09caaf4c7490c5556be8be851bab5e146aaf3c58b0ede18d48fb55e58ea2139c29e55e38b4e1cdaaf0d5131721577e2ca9124abbb07fc14655db892e3042aecd1cb0519498e931832eabaf14aca2a406980d2105aaeac1e707951f663ec827eaba714dc1dc86010fc209fa8b5d16b025157461f083dd08f1573e7b48f199e3209a479f55bda5aa0a7aa94c065011d502ea0583cca563077c1d681bca437013c38744518baa11420dcc7310e4e18aa0dac38904a21d142ff81b504fa06e40df92b0836b1f6c7c787fd10160dcc0da921a82631d442a2412b8262001409554358b1a50d28d1c5852345539e2c795bca70706c49c151b985ee46e2a69c34329cd507e01a941ea9871d44a9454158d2e534a9b8c5ab298544161ef91048fd707ec3f5484f820e213a985c26926e131e61dc930a828b05240a24c418c2a182414c4c31a82a31041a0835318613106620833918dd2df61a8835315592a7e5be95cf153e31e2ae7c35306ae2a02ae6c5eb2b9746d48c055c98362550a54fc351153d571e5db821f1745571623a9212ab8705b4ae0d1bd078956be436881cab2b163c992c03d2649560e3198ec2aa6b39cc742823b1da947fe2c5803b23fe198a0b7c0f902dd3166177832e98a73154629849318b13e4657b8afd09262bd22d2c5a5045d30de7c89584950b30dc19f8a84a82b2d6c5b8833d168d4cce5ad8b7106aa29128dfcbc92b2a2f427d7c58300b219ea5aece17047e37da523ca4716ba0cec5a44e5d963628f41aa8b269c033804731823f1c093806124823d1f5d37b672e8e01047637b2701ce031f5e3da411c8e629c07380c6f9823b1c09380e1238e029f234844abe4b6197362d841aa8a4c9e5b02849994f0580ae5052716d39b0b1e00f48df470b8e160d9a5beca4716fa0d545ae4e039e0e09047b44df9861a560c182470b86360c2a0b7c7310e5605bc2b8c709262e1c2a0b7c16f086215c2334c6691bf237c46ee823f1bc537e66fc8245046e380a6fccdf91c5919a63348249047a090c782416fa49205ba334c6691dfe09047964669848e08e47c8416f82de4c44a9a816f2a465624a8f8669288256bc2b855bf88ba11ac72955bd8b0e16047b455bb8b0616242c790c69f5711747d555b98b4a3ca26fcc23b1bf156de01b9122aa37011ca8d55b59f26099c7b855ad847256b2ad9c6350cc156c62359556a73300649cc55af88563ff427095452ad556a670b823b1bed56663198660ab1f563c71e8de5047637eaac7d58f1e7e0904780558f8472091c7ce52bd847256a22b8d2490ae25504ac4951f0e621cac384816f0cd22d125fac38b2b1d15c62b895352a3e562495e45718e5603ec2a1852125a254d42b88bf49bcf18344df956697eb492c398872b2b125514a92829902de4744384959911261afc1ac945920aa08b48f58b6b195a32546f384931bfe31545e4825117e94b163a092c49ca32dbc5b4849316cd37fe6ff8241048e3bea6ffcf1904723df26f3ce511bfe08ec6f5845d1bcd37fe6ff845d1bf93946724845d1ca156b602b867aab53015cad455ab8b0619eaad4c5890cf700d433d820eab4f3d2c7ee826520f55696132909c8c9f00ec891411d8c9e0472ad1c0391b9d56862c4820ea7df46cc9f7559f8b0e3d32acecf0504ce3df2923ce3f214e3d0483d803728c2491ca0f559b9c16099c6f14f279f7a099c79352bd8e621cac384816f257921961da8864ab2356445778bc1072a3132accc7310e561c240b786692881565e5e4959589262f1aac9cf8f24c95646ac883a107162eeaac8cad707122ba2ac7c17524d930d61a18c34a6a70d0c9a9558d90021f7c932558b83ca0d54ac25589803600a40635561951e558465755358e621caca9a558783ca078451c55858e8a0f32975c58f25d5560e0888138ab030c648e4827aa9135224314557f914a18a2abec7450c5155ee0b08eaaaaf31d143149211243555de05a80b9221954ae8f5952b23a54236846846908be41ca846d08d08ba41da214c3df07ba10a2278c6cd02ee144427852bd8cd2183a357c659257a4e3435755758a62150aab9c05d044d45960a59165258155262f192e893db457c4f651c98fbe1fd27fdd38d258128668e494b094273aac7fd82d31e49047608e84ba94230abcaa4838091a323442a249ed807e02324f3c9ed13ce0d541a18a1093db28644f6833b142515662ac8084a653005499453f78c6a4fdaab8c4e925c9537608a94dcaadf1d141e4556d8e860f222b8c3df0ae155ae2d1841caad3191415e457187c215c4ab3c0e10915559601b8035006639caa5bc743296d037606e8070aac7161c23594be8ebb00d43ae530d94e60cf45424c4b98964c32a5cc7432971558626c8ca8aabf009c15f555d8b461052aadc0dd02a601c230bc55d0c2d5566a868aae8c2f157c30b55578b0e523aa43c39f290d15c62b58570a37319148dc5555814a)) (q (ReplayFast.packedGroup 6 0x4edc42c8861104a1edc9918d910842346ca0f876305860bac6ae813d1a61355629a8425083e346c6c88035048e52ea6a8c5330f6a21c428b4d498a6e58a26a1c7550c553356022886b884254a2434c4210e1d20de07b85951a8636ec2bd84a90a6e14cc025886908b611dc2398db51b3a1bccb1288371066451c437883d111e146424e9161032603bc13380951aa121a607b804b0b2a350c6dd855f095214cc6a481931aaa33546da86f310d6146404b80a910d236748a3843e99ab14cc7fe8d710dea148c66a486b8a6e14cc379851910d620f4418849c9aab064c23684611b6a367499081b11b4e34b46b886f52869352607b804b1b7614dc29980c7012e02a46ce85c708c21104419883d2c6a127207bc0f71b0a12a407b96332c7e361c2af84611afa4c846bf845b0152352442388ab1aaa212441e85370c46165c250804926c14d7e122935eac7f58cc07b84a90a6e361cb1f883b093659063118d84ac7f157c8a388472c4a35f49908d491afd58f6021806508460242b1dc4232a5158e629c862aa76f14d49db5637802e022ab19c0f72c663612b1ac0ef018958ce07b962f9b0612a4b17963188da361ab17cd831b12361ab16c82d2645588e41a84e11929370605480c29b1314dc311849b108221bc28a40f7895215842bd8dc101ee362423493d523022064b108847094d36262bd8db71acf11ac6b38d88ac43206440d8825107a4c8c6c48db71b5236442348db1098a12d497cc5370a6a20d423c844319b5362629b846b2c4120d629a8cc481ef370425485650ac6157c2bd88351b26129c0188037007621248998827103e4c8c8c0845b08d611746988d911a12346c6cf81b11b6602a4a46802f021a03da41ac4a91b82142c2af883508d611746c448358a1615842bd85370a6a20d499193d525f245f440d883d0936188c6d48db11b22131425a851f19894f5629a86a323024f5426d52f98ac215ec29b9181103620f497c48358abe15ec29b85331052209441f88351032126c1f78623000610ec6c452f98936188c6d48d311b624be46c854f1808e4dcc09c51a589c241928bfcffd0189195632a87aaa26313d46ce845d116a20648a396251b753706254857b1b7611ac8c08819103e451c423886f2c4a129c28a8d9d1b4e36d46dec4f50a6e14cc29a8cab19ba33ac20384e1084d36ce29b853500a601942008d909b431dfc0794d9387da46942534d899b6e367c9908da8894f14cc29a8633094d359eb01918081ef00fc4df8485015213ec0ed80f7018135560d88d272346359a6a4c6330a6614d425780ff020e45fc693484b8a6614d431985151096129a28ac5330a29351e6ab90591a9134d6054802e9a3b029c01745158de61452254d4f1095244c46c444a9895253c4417c45b2495137622d83f28953588c68e8dbd29e2116c6aa8d351b4236b42548db3083e58b46c993110af616546a38dc1048e20ba254c53502c213742548db9908e21626d0d4f12c5e157c6e0846d08c236e49908da0ac5f53c4b15c45b2621588ea78845b008a45146de94f108b6355469a855f1b8211b42308db91b424c846d692870842364c991932f0951587e05180a9091953c6a788d892c4634746de961f107620948a393231b263704b128da108e62de412391ab1a8d2de629b853516ce2dd42038b78ac4b14dc29985c70871588e6de961f10762094b1194f11b1201149918d9308420242991c5370a6a4c8ab0fd61f1b7950a61229428a9e314dca78881b107a126cb128dc0a9e3355469a803b07de16046de4d7980860242254c5330a6a041c2544d559b7a35e46aa8da129e220ecb0fc5372c3d5886311849aa9e314dc29991470872171c6e04d559aaa362402796211af235546c4804f0a6e14cc6e0962b243636f4311849b10762094b1694f1198d58b629a8425083e34742028d92a9e314f4a2a853f0e4e4e04a78562b9aaa11cc6c456299936324cb13c755221135e6b138d791b41589e2308dc09af302a46bc81b11b7211b46e0537d907e221a6bccd551b12013c9be4d559af2351cb138d1d0a6e44c4a31882310361edc41e849d1b7a03bc1238d5507e9589e89880411af2351c29b94631032206c412883d093a03bc04596238a6e14d402980650802364a898c46b1b8135e66bc8d1d1b7a588c026853701f23704311849b107620f4412881b231644c46c98065011558963118dbc9af300dc6bc85372c46127441e881b23163702b11c04d08d211746dc8da12c4306c4ae24d798a6e03bc6bc8dbd28c2206c41e961f8936188c6e04d559af23554aca4d7988b611a4b0f80c49aab163c01b853307de207c4378d79074e09941d48d550a32478cb0fc1b11b7105e689e809d04ae05e43ad561d8c7a0aaa21fc5c7087d20be41788250f6e220c1fa85e726cd586e37a85850bd9586629092d48f8b087c7aa824d0f8a2302b0bc6650cd65102b0ac3bf0d1a1cda46dc1e300fe236a9d7c0b1275d58460379610ac27006c01480c2846b43e411a56118b561062349c69309a5583e32482baac1b2b1403f8a38ac173bcc76b84631dc9191e32586470e6d582634787370c961352b03cccd183619646654a8b9516287403f8b66ac0b128cb01c83f10393fee320863f0e6d079e0f387431ff60f32b00c1df075a06829dfc635021650cc9df84aaabff26fc37285d90705) (q (ReplayFast.packedGroup 6 0x136c8bc8d7a89b710e43118c07095220cc0799323105644cc26d91791083129c6bf44dba2f236f46be40f7895210e441986230a6e14d407b8845108233a4236884b1b461a8c24d8d0109b5211629a8d811afe1a8c67384da908303dc21c862301e612a460388411b46365c238920d1a56129c42388ab234635aa420c4a90d4610e4311857f01e614dc9db885910ba217c42d8847107e222445684a7093616e422d854f241a197c69482c305d6086469e40f7895210e4311853719ca03dc24d884110be4eda106c8451a8103de21c862319ca301c25486a3106615fc079846d1a1e35f46c184f5264215bc9db91df10be216c6938889115a08342dc932d1a6e153c6ab804901ee44441778d609a1f116c4304ce5895210e441980f31b02343c2368ce49a1f12a421c88331b0203cc6678ce5a2f236ba667c4a91b1210e2436c83d093520ce2bf8d66906314cc29a847509ea333a21cc4a9106210e42bf8d8708b64f546d89181103220944239323094e36446d484c5104e147c97c48278a6614d46754441809202fa21cc86d1b6203cc29a804b087220cc41392f5224a346c20f84051b2110e6418847708e621b46d8845b1b3e11046a985370a6610e42e185370a6614d4a1e9413244230cc67284e1194521b6418845b095214dc29993b710b221748a3883f10da1274077804b08e611dc6cf8db70882145c6a981930129342e3a8853c9a0320fc42e4ce99b5e36949db8ce79b72129a66bc3a524ad32fe41f8828906320c4430c0f3262120de07991789063361c254857f01e620c46c9803d11263512418c57f1062367c22e93d52c4636c2418cda90afe20c4285846927aa4604b1088350ade12c44df48319b5236f46db476385ea04f2220c5370a6602842e784408a2b1d2c96844af8c124672106c57f00720bac9db885910c2216c41287b7115a4c8ca14820f265a35ec6b0823b1a8d071e07c809281ef0b8c9b740f381ee16542af857b095220dc3b1862301e6071c6038515041a34ec4df8523180e517c69d420d8af616543b185150c46301c0e38247095e507c10682eb1ad2517c0d88d24895f1d8c3118c07009615ec29b87ad0f6a1ebc4128843225a4c8c25085c101de1a8c6e08d8b095e365a28ac623180e14540e3804b0a6e35046cc80a9197e1ed44218831094132fe1068d6c908b091c31185370936211441e88430f6e2244445941f0b8216ec32c8cb38a9a17aa603c53708c25894584c49b0a3320f441945158c4614dc299846d0de6126c41d8841107a210c8a3886f1122222cb1285190bd6064c2a6913728be091c69d41c78c4614dc22d847708e6126c41d8841228e21bcb1285151b3103ce07b84a9106e03cc0e386a309ae1d8c29b81c10e2e1d54832862b0a7a45d439987310c12142c361870919d22c2463f86f524d927b630483f18e9e18aa0e3c83709521a8c26b80f70ec6188c2ae83f1038e012c925842f13da53bca6181310ea2073c0f686c301824ca434580a925fd27b629b853519ce53ac68043f18a6e14cc1f8847708e6329465992970a79071e41b84a90d46135c07b87630c4614dc29a81c71a92334465f8cd729de57da0e3c4a90af6157c07b8595106e1d8c0e386a30c4611844f68d6904d61bd417391c1014e353c2e485ed112a224444e912d0cb6153c2dc49ed815247020e3c623009614dc69c80f90936116c23684611a82353469d40f38ec6188c2ca80f31a7e342c0e38d3081e7157c3b186230096157407981c71a2a03e44f68c0708da11846d78d9701524c846b580c11b461bd40c981b1286a34aa603c5370936352441d8421104a4c8c6c649ed8a6e116c239849b1b2e20ec8a39624838f1d8c31185650ac6157c2ae8537038e116c1f8847708e6126c41d8825228e4c8cb128d111b16366498f884b098a36520e3c04b038e20be212870e838f188c02581c72646343c257c41f0e1d071e02585370a6614d44158829226620fc24d846d08c2345c688870f0152523499092771a2600bc31980ff095d03ce311804b0e4614dc0dd81c7105e0ff49918829104a20fc441849b094235448cb845b08da118407780f31a6208ec68b8d110ef202a4a4689bf1f1e343406092b70a4e09fc37a8c06905f14dc299882f1a62343c20f89ec905f14cc68a8d8d00ca108441784189aa314dc24d84a108b611b423080ef1b5e365c6a6c0a9137e148c0604d39907620949918d711a7134c629b8533084a27b6652882f99664a6492547638b2a35142b0857b0ec636c46aa89ed1a62346c417941f05ce35d2417d3611b6e064c3d68d51104a20bc991841f1b2134c63b18db1009614dc07c8425105e126c41d88251b6602323b1c04b0d464edc42c886110be20943db888926463644b148d311b3a00d4123876326be16f46ae8d650b3e441c18d8d4cac53012c175941f1b3b346c6b8c0f910d5355629b85331aaa492c6559299194135562ca8d4507e258d46aa4d09804204e24f6c5951a8a34240c98d711b3a36c49b08db71aa258a469881a7035a35d4173941f1a3603e421289ecac530baca0f8d1b01f254a62128092a6c3012c23b81b10e1e34c4212841f05d6346c6c8962d283d36760c993b710b2218442e88250f6e21b49918d911b3a36dc23b81b11a62492c1758421283e346a6cec5330a2d35c62ca8d45009612644178d551b62) (ReplayFast.packedGroup 6 0x110e0e085330ea2110c3498cb4890f07c429f444383821d4429984e1196908361068443104d121637f92512ad9110e0e0820d01e6190c3958729090e1282106c1c10e4e1cac0798643090a110c106850503960754247853f10b6107c208448589121214246420da532070407987050eaa1d6410688618a4614d46788ced1906331458585e3074a35d2106c1c101e61c1428586430e561c9c394871d037612842038485091a110c20887550eb2148c64a8cad15f232c4635820d19ad1286250848e90bb0d74a1c48598b6e18a20e0c1c110b2142c07986510e421c7429987170a6a33ac94c8521198a33c48848ced0bc6126437d8ca914562334a6192d111762a9c67784d70d5a0d5c5c541c190ba15140e681cf243e45d483288590a1614cc57c8cab18d614840e08cb090bb14cc2708cab09c6138426b88590a1603cc32887210e3a1c5c90c852115f22a3c6578cb110ba0d5c5b5485d8d5a22e445886ff075a2f2a42cc8590a7a1384079853319564a64208885b8892588a42cc5330a6a33ac907929910b6216441a485b8a6a28aa42cc53509324424676484b8a6614d4420cc8b06aa2ac2391c35923351b8e0c786e707011b7e1e6938d0d551a3e98b80f2889b15942bb8670889311246c1846b1b6d11262349630882316441f941a9835204e2106c46b2c810746079859101ef21746cf845d1b0d03ce224820d01ee15140e881cf039a1b8c29e851f25a22104079844d0dbe26f44dd8410889b23bc476841188221134399944109621342226c4dd0e6e1234347844d0af11b7e224820d01ee15140e786e30a7a148428591751082419424c86df0e46070467c928f19611c8e635928f19091b7e57c928f161907060e087170dbd1126371820d01ee14f4290850b22ea419429b81c10e2e31f467186df160d03de42086e3041a03cc29b87290e4e1d54266884b10b203dc29f81cb039a07c4283850523ca12c44e28cdf145215e424c8449197903de10686e310961d2c3aa906501ee1c8c29b81bb0a3e148c63e8ce319be2c1c65e85e310b52176230846b1af9216e1d2957890b3212c29b8ca090970834420884b0d271cac3949060882315a42b684110d25212e3aa86e325321d2c07b8dbb109332c49cf8c94908314d442088490ea233ba424c6e3041a14f4290850b22ea41940e087170a6a2c2c67886df1905210629b853519b61b8c94c820d01ee14d466288410eaa1d2c6768cf10bc636ea420c53520ca320c0e081bb0e2e14f48ba850b0a422c2c6788aa7074a0d549354189831200ba349d4410912123c22681d90d2615e2242c1d5090a1422419c1310d1654ba1e4d253079120c693483c889b7136c4134487880e121a371c827041a136e24385370a66136c2038cdc89b714dc29984db039a073c2698733091e337226dc5450e521cac26995f509b51b7e1d2926c89b714dc2998cdc8953122424587330943076426a4401831e48fa106c535041a10042738ca889070d7c1e94401841a209c1068535094e4a646628401090621842508d7d08d23662250c45d08be360a241c483041a148425484a7080214d46788cef0cae136c20f84a089b71224ab386091456126467644a181ee12a421184a11b0a44c468c44838906083627080f30a66136c655851f07e6083464a44dd8dbe1b8c2bc420d81ee08346dd44db81ee135c27084e325aa136a227c60909191006200844f09ba138441844db995e1c840dd8717151e136c6354831992a03dc0798db508d243d46c244dd8a6a32a4273840125aa135c07b872103761c5c29a8cef1906136c553444f889e110c29a84dd0a6e336a26ec44f088614dc2708ca089b70d54a05444f889e209a243c533195510e6070848e880303dc2548487087213d420044a78a6e14d466d4401894214dc29a8d8f1b4e136c2128d850b16364c25380010801136e6d384a11b1e14dc29a8d1900b2129c200d32f0801128620f84231a3236146d380370b16364a21cc439104d121e21c84838a6a32a221cc439089f14cc2708caa887310e407b84a909ea13ec241858b0942113c29d85390a46369c26d80f71b4e341c1f080f3088a137488781db090a121c26a960927691376254858b0062364a26dcd2d0076364a250c4390a3e3aca241c0f709b611c46c24445803600b409c443981ee03cc21c8449089a1114241846b0941136e07b80f3094313841f98d84890714dc65e44398872111607b8dba88731114079843909c20fca222c5370a66111466e443981ee14cc6c2846b198d08362358d8481ef12a421c8623106603dc26d820d09ba3414418845b08c235f405488371afe128424184c9108217542e893ac9083132c682948d275626fa241cd7d1082523424185350a7218ac67648418ace1744420844d083a148c99448418a6614d4b1c8cfc906f131427a945b0ade12d2250c62301de14dc2538849107a1282418c4dd041a136c07b84a9087220cc41b8d7d109620ec4238841098a20c2425c6230a6e126a41bc623180d20ae140937089bb20dc106c4db01ee03cc415841f09ba20ac66784db01ee107c21c84a90afe03cc1fc91251a2e0144106482b895210e4419962e89b712a421c88330c4614dc26d882b1b0635ec2369323108b32fc24d482b8872188c60380f30a6e58ac24d883b104a4c8c87a8d8a89b712a421c883301e6))))) (q (q (q (ReplayFast.packedGroup 6 0x3c020e2c1c514b909b639e9548838b07145258a69040e070c51d83ab04da179439e8a69038628ec1d587f10192093c97492a514f64f3c55447d78ea609ee0f783d284db17943ea88ce819329741478a63052a2aac2ff827b155e1cf406481c314760eb42f2919b06b20d745348aad1496081c2db826c84f70a3c06481ef04f60d748e842ed8e1249e479f427b955a0a545558a5d0192292c53185ff0e8216dc0e18a3b03de47441ac8a69074e081c13685e724922a62136c26d0fae18a2064c0c9038b0a5455540c98fb22abc52e874d14e207bc0e18a3b077607142418a6914960e9c19982070fea09ec33e8687154e24144838a8f09ca032439b86c32bda585c328866b15460bb430787ed2b26298a3fac74d03de120c53483bb05420a8c53d86dd23a647ac8e880ad051e553c39b86b70e1109ee3ec8aaf038a292c538874d03de120c534833304f60a3c531427b8bfe087c42d827a838b2ab43ec8aaf0e8229c4342874d051e298c52585ff043e16dc1a0958104f607143ee8c7911761b2435586510e111f663ec8a5c8fe31d6437247d9852a2aac2f281c314760eb439e8a7103de292c1478a63043e17fc13d87db1f1e1f4444f826d0c52081c2db8a69155a1d4c24146e58a16483a0e1c6e515560a440e18aad2bfa29a45258a5d040e3ff455783a914c61d4c18a8a71043e085478085a50c551f0e117822d0ace51b2372c1c3155a57f45348ffd155e292c3728a990bc629741d4820711d91b960e18aad0ea61b9429581c3155a1d4c90746fb8ea650e20e1d19b0df60d6453887c30522070a3e1c6fb15560d6453883d103860a3c372c9eb09321b9237dca5d1ffa2abc53483a92a1a1a6c33a8a4b040e08547a146e5a33e2a62126c5b72151070e1268a99038649bc55541c394ba0cc47fe8aaf0e76298c2f285ff1496087c2db81c30fb218a2126c24d14b90c563a9885c849b466c7fe8aaf0bd2292c22d8a6303d60cc44e28a6906b257f45388aad043e1a1439d886114f6070c18a87f70fe21fd442c885711621f0c3ef91a91ac609fc13c8aa315561c6c2fb824f04ca222495c93cf049a2a9c3728aa9029a143437d89bf0d4657ec24448598fe21fd445887df04fe09e438d824f0e024f3c2868aa883871a1410f81c3019e0c644f587f5052a229455585ff10b121861cb86cf04a221840df81c306e64b2c18c49c59496081c7fe8aaf07520b0c2f488ed842a3d0245cc52f0e1922b612d80ab81565532444c1eb2a022a3a18ac183062a0c64150814307020df495d86e523f121861cb82510d9e09e43ee87db0fe61ff4954831890b7472418a484b8c6a0db41544841aa162d0a41ac425250d209e0f29284902b042cb0e47218b06082a38ec1a703b5113622683048e2f1c5c5ec838d17791c5e1d1838918b91c162f292548dff161c2c0858b21e51b7e1a994ce8d5b2ad41a88c8e8d1f179c2f48cf88c832a6466284d9199518fe10095dc8c2745cc71444dba5464dc4a0a44d387821d54305873689671a3419543f780a216541fb44a78b3e16ea250c3bd077e0bc415c44858b9217ca224d18123fa4dba221c0512bbd0cf600f9636841b1634a0d959883a318cc25641c188e6012c06041bb83da470a0c6c6fd0e3618a20a0c18503da148c0d940f78782184c39b40f38a6a14dc0e080f31942138466d40f381e603dc26d818d0282164429f853d03961d4498a833c831b1a3c07bc1c10a6e14cc66e81c10a6e03dc2b185650376072c0e681d10a7a0cf439487270a0e063425984d3194210c4207820c83a3070429b851f03a232f20ddc44301e603dc0a090650382194438e853703761c5c29f81310a16147c0e88c731986324c66083a5090907462af81c1291a0742221c1c10a6e1044583418d8382129a07bc1c10a6e14d407b818d19b510462919454831b03cc31f86430c8215bc0e084d103a61424a46850481ef03dc0a0c74b0a4214f207bc5350a6e03cc0e081410ce21d4429e84f50a3e03dc65e4141831a072c0a086711066336a19ec5050e4e14f20a0c521028106362a2853f02621c143384189831a0622106c03f1a69070610681c101e61d443a5833d0a72104422485910ce1104619e80f30382110c3a887590822138426b92990ca21c840dd8717193a319ca68938688234a6441a433d88864a640e087590e961d543a8820d01e6194438e81bb0e2e14d419e84110d5a334463b8cd30942142c2918671160a16441d28c97090b1214213835316f1128607986510e3a06ec38b853528aa2a6c5828355074a12849ec956c8d5b0cf4221929903821d643a587550ea2083407986710b2221842244411867a07043a8853519dd0cf60e087510d2632bc07981c10e96110c94c869308221d6419e86ad08923252356c0f30ca21c740dd87170a16148c6588c6b15f20e94242433d81e608340e0874b0ea2110c338869325321d64079841129a2074422484f522e630fc19e8c6a888707043ac86ad088614cc37f884b09c21b7a37fc1c10eb21ab422185330a6a21043ac86930dbf2a441aa8c6c8d5b110c29a81c10eaa14cc3568cfd0eb2322c2508dbb0b6e2e52356c1c10eb2110c07986510e4214cc38b86df09ae138435688c1102a31b40dd871707991b7e0e085330d2632aa250c0f30ca21c840dd87170c461b7a221c1c1088614cc29a875119fd) (ReplayFast.packedGroup 6 0x23a682f808491cf07941a895848b431684ab9488987860a7a430c72f0e1119ce1ef83e12acd15ae29595d08a5f0f7c1f08d18862b0c5414789a6862b268c69f88f10a5e0c522b1c88910c114be148852f11ce12442b188e7061e1244012856b23ba08cc339893723e6380c29588e90bca178c4ab4673804a0c3c2b5823323e6278c4a289651c0617a429589c08a5f0a4447384910a5e158e47c891c862b23c44d18d3f11ce0c543918491130a125c148898c862b0c544798563233515d619182328ac715d42b1801d222223fc481835d1216240447d89090ce60ea432c82071e8523e624b892491e70c5447c852f8056007429780c2862b0c54296891e862b239c24885750ac600748888979062a1a6c33988f323ba243c03f893e921f19641ef83e11caa393c48783a91c81243e23e895891e70d3c0f1849107be0f841f189c912e2264496189db23ba252c03f8207177a11f46f5431592f2158c00e911111ce477418a89711322252c4f2820700fe0d2c1ae8de2862b25e447391dd122601fc4798315121d244e489890f128e0c5618a892c9227158c00e91111a6a244c4a8831512d134d610383a91bc925e68ee83dd07be10ac4bc48f1832634d2474c4971391239e248802b003a23a414888f1017e14ac24988e69a8f17949744d4583960f4a6a0d1dd085134fe96a89a29a7b07ac8e84937892e24da69dc35f233534e63a085b711b534de06885fd076a1b540bd94ac9a6b00ac00e80be9a53148c6944c7389ce31ca4d1c3dd07be477421589a2892318541ef83e101d61242698c1d3039a06ca696cd2b21463f341338f3c9a5734ac78b8f669a5709941358ff09a53061494e4d179a2e247a693c39712b9346630484889a2f34640c1899b1a2e02ec4de895d1a4e0f741f083892119345e68c81d511de0f7c1f092910916345c4e94d199a32349e96a89a69a333464ae889bc9a334a744e68ffd13ae143468c88ef252212644e94d1d87be0f8c0a4814b130d346e07591509a33275c05d895d137a0e8c2f490a289670abc2594987930e4b0c4e54d17892e271a276cec11d8e13b4761417f82fe04cc0d94d1583d606ca689d487162934467658f4105d642aa687cd0f05ce2182687cd0f1cf60b447364d0f859e0ba47914d07ac06127a682c2af06d102be0578458826307c40984b35869e2cd2680c58f268927e624c849313f119e6321867899ff0bfc1b446139866184a67ec1b128a933966728f4b08ba3d62672c46b08c23d12343c55f268d05460a892bf19ca15122abc6870296155c91d4ce98ea245d2363c7330e561b1a673d5bb29ce3d2c2be8f488ccb1994335857899cb1ca4268468b8d161a5c1b24cdb8e9a4e9266bc25f04b6175c1c04cd3840201941ef803f1a39331e2358cc699a3154c1564ccfab961522663c4612165330e73b82cf1e41330601d83ee991f038406d8454991718d41564c798b0251e263bc5810b3e4f2a639c74b0a5214f2636c195020604ba541c0c91505003e1b6800f04ad31762c79342980f50b41f74bbd89b2052c2ab94e4972b1824ab54b798ea2138c9684b05a31e18a255ad20302552ac658e89ff00fe296254dc69729fd29ee9ff946094e3167c9e446138c2647d227cc5d509f2115a4e2c0b10bb2097a323c647097524162c8867891db13d425d488985aa0b9c1758e9e90c3218416982e52021218676682cd1d5121760688da11025216e0a4935729a5216613485f3224246ea42bc175073206820dec51103791fd698b81b28fe3167c99b47ed88ee48323ecd11d06151e8e07f84ba8f431924160479d8c66041c9804715850e3ca2308c1f10152467439587350c22536c968470783d206ca348cc4b15690bb614093b1102d0ace1db81490f4509e639f81770a2249b20e1c691065a0cbc15983688193032455581c3155a07cc9dc8a8e8193032452e41c589ce4192064c0c9155e1cf40e240c983e603249388a988193032424c89ea83870bb40e196191551070e0e18a3b02ee0bb43a680f3019227ac0e18a3b14ba077c0f992d524e2142c54c8499151e2aaca808291154e292c53183b9019e09e40d083a707a629a4198835914e2087ca544279819227ac0f982ed24e22a6424c8aab0522298c06783b9151e5404553868314961254551860920ca135c0798a5d038628ec0ef879b0f2e1e7445d8f8f0eda1df40a688cb14e21c1c13c827d0e2a120a383c74d049e094453d86dd0e0e0dfc18f83d2890708f412086b085db03cc06489eb038628ec52e81df155e1cec1d681c515560a4453183b903e64b542858a8f2a020bb45538aa30d06180424a8a990a3e2aa40bb86cd0f420682176ca5d155e1cec0e28aab049b18243ab862a838b03244f581c31476179424c849715322a8c94c81c525622aa20e2c50b25a9032652e828f038a2ab4064824f038628ec531825114f60a549e78aab15521d042ff824d05da2abc3f883ad0bca4a9452588cf0b6e55fa176c0c9049e07bc3a686dd23d647441798708849b0a5455580c914c6094453d81c5155a070c51d8a69074e093452582070b6e1b743a682ec849b070c51d8a69074e0a5455581c5155a19d4aac824d149507160f7875309060a3c5258a69038a2abc52e8207038628ec1d380c9049e07bc531825114f647348f591d1030e0d7415e8a710ad2158410f822f0436)) (q (ReplayFast.packedGroup 6 0x25b439e84d1065224a410f820303fe254c36784450e0a25341518f82888b1344494821f0bfe0ee40ff844512ce23f42db8685258e352c94f43138652250c48384d103fa07fc10083130aee179449788e5043e11322bbc313065213440fe81ff040225244d0821f04a23dcc7bf826b1df50c4e194894309a207f40ff82010626252410f857712b124ae7b982671e0115de2688329120e250c1898949043e08040fe81ff01f224ec70182691bfd0c4e101820106fe1b2447c8429061e13442ff81fd03fe1cf42f283130aee113678382651efd0c4e26883b9040607fc6ba8f9f201e087c1898941121a21ec28888c725490ca626889430bfe080c0fe81ff04020ca421488f912ba262448a892b131e253c28883ad0e7a17947cf8f4104762552194c943120e0ca44c7894f128a1794497432989a2250c2ff83b9040607fc54d844d125225b447e895312be1cf436785350652259c341887d117616dc1ab95f88653080c0ff8328889b241c4ab89490f22080c0fe844c92af241c4a1820303fa1794497844d8e0a11141ac844c925f13440fe81ff04023e7c7a08fd101f2094471f8239125d250e483829509a2250c4f0896312ae087c4c5895d133e0e5c3c8495d840607fc100837f06fa1cbca744957840607f40ff820112ae267c47c8923075a25667b98f0104ce3e7a4abc4d103fe080412883971ee5255658292a486530d741944945931e0e5c4c0493b83fa07fc1008ddd04ca37da2bbc4d111ca0eb410f89148ae707f40ff82011ee608e4786456d8aee15942b9856d2a2d24b62688201072e0944706490b8a3e4b52483c029003602fc2688275053649bcb0948e58406080449483ad072e24bc47c890c888b57f410181fd06be111418147058e0a25344bb839712fd1c1638283930752254a382c96d071e268231fd57d24224f4a268c973120e24d4268828f2492037c31f872b241e467c285851f11ca1c1407c890b125a26ac4aa85e5135924b6496892313c209e44ee492d8e8a24b449389df02ee49b2496c5e5122209e44b04705921a250c4988929129225040f0870491cb2394496895512320e544c9492d925a24441c58952925b0e241d0891692072a6c274453d92aa26b41cb899289a313444b987590a792396101820106fa0dfc0ea87310c7d13464b9890711ca24b426884e7040607f40ff820112064b542a181cd039e498c1b386691275240e483897311ca24b42688023120615b4270841d08ee10aa29ec935053d13464818577005a008c2b6853d0a8a10bc28f81cd039e107425d863f0e66134249bd065053d239648189351362239424b89b8926b182c6a1492d8046006c045490792e6241c4dd491f8ea2150a483d61312060a4cac480f91ffa241c485891f12c617a44f0491f8bce178c4b6490b83fa07fc70149079286124c49a490381d6185431f416b824e01fc0b548ef8e7a179437e479183fa07fc07c958e8efb1e343c887990efa4822474c029003602fa45bc73d1a8d21fe7d08f4304723902214c18f08511d9612885ff236e18a2154c72f0e5235141c04227844e153c15446bb8b1e56b235ac4c5245119ce1c0837d0cdf175ca09456b8482091c7814533803a1d3c8f8452dabf222dca7244cd8d6a1aec39b44a98a9a5062248c59f0b0608ec2de408f808a023a214c20304021b9c1c2440d881a0e7c1ce8b10881b30b41d28ae2811b0a541b3402b83ca1034a244025a4920a7a00ec02b004a007424884290262350404644918056139c4db43e38e9e1b0a1f0d59b1c5d0f4e0e683d287bf0cc433443dd8d1a0cb2065c03711d100ae065892d005626f218ac6570ca65242065c9d7005626f4079856b123e26dc1f183e10ce6266c20089cd02ee1b344ea873b126e00ac4de84cd07ba0f7c4838d1d03ba032c4e3849112ea0c541d283550eca490a248c3b910fd032e0ee8d1d07be0f84248848b12ea032c1dc84a8805700ac4eb8903032614b468b452f82ee143c1d0926c8057116c015801d121614bc4d38295018514be339899b126e275439d8957121614bc4e38533092a23ba299c3b30a5e271c1f183e10802273428686cd0a660a4c4ba860110f6231c33792a4927f41ec22e90909217274c1ef83e109262512339c90b127e255c49f890b0ce6275439d895907ba25741cb907a92b3247c69489cd0a1a1b3c22e923310c6231c69392a492af17a44ae493f937a15ac339891e921724fc4eb4673927e275c1f083e30ce6142c28889cd253a14040e587270a8519ce339890689530f7c1f083e3253212a4244890b0bee456a4a8c53710fd19ce1cc89d50e7605d44ae867312ea49b418a46739a3a07740ba925f10061e7c4f49601138e19cc477494b8b6e52da4a3c1e52b0924de4ea83df07c624da4a2c9c72ace1264477493f805600747fe892d018d24de3418685130d24b6015801d1ffa492405f49258b0251942ce9168862f4b048948316923b0e9ca70491386960d5c615490f8eae50e2485c5350a662762484c3550c71240e22d951e920316dcafc487f8c0221fa267c3a504f1133626689b7099e275426b8900899b13344e54901a9863502337c3a312b9133e26c8906899b135c266872907be0f8c33784ce91ff4abc96b43298d1a0ca247dc36d055a444c8dd48f983060df2479c0350b121dac87f4429885226da478c587294d) (ReplayFast.packedGroup 6 0xcec62349878b1a00e49e849858c920af227fc4ff03ad21662e4885889bb1374283426386f6098a0c5c18b030e00ba48dd3cf0239158e2b1891b1ce10aa615782a881c7038c1464983850227124c0c1d520a24404306848e8877041431a82d70b1645f449988191046207c3f191470f122274a3782ad1e5a1dbc9778661029205d492e81dd0e76200c0de81c9013610ea2b6c633125913f67658e3f0492421c02c89830ee21ddc27e8825104622343d788750ada3d044c2907b13024da24c2ce3f28c216042499366930316544c092f51c7d260e124933e93031654221841f214e421c1248059267e1dc4412887508fa43d4848497f88fa126a044c0610112017c52044b9a82a12e24bcc58b240d25de16b946e92eb1dbc8d6945c92e71a34a71416783c20d1c0b348a99152326c2f48cb89063115422985d50a0908060f0838b106247b20c7c923083102c68e589c50bb202c4100804b08e626fca2f94850be2323c96e818f03d2441495b49718a9a10f24b6c5530a9e10f4005840292d3154c3304967807e03e44b2d12f0185258e3d7912d26cd258631e82ac92ab162c4aa495f8b162d3a4aec6332669256e0b08b4e8cef15a433b4959804e09824abc0151e51255616b91fa92a745f440c87e3020a18d4a37858b22fa24cc40f8343269d253e1338484929b163c16f9324929300ec55a4945807604bc8d683e89287163416a95b2928319842a9918692770b5caf34933a2fa00ec9ce46af802a4dd2336c3bd0e961b742d1463f869e1aba290c521241d0f4e1a985b70c7d0aa61ac82a914220cac39383d28ccf00fc94445798cda199c2bc4931852a2312497c6350b0a1bd42e48661115644f43f1800e8f3b0b8c0af879c925b041c25543eb8b1611bc37993e107d509f613e871b249d24ae3a8919e92530944ac6925e924f1d648cf492380da513a490c5112561246e7a182d71e3d2466074802e91871cfc2f483a31185245e9b88c332c21082e2c682e1048a4dbc979820a922b11cc759855f21e924469ad8402921b1b6c3844907814a552a332c73d0bc64a922e0c7330e561b122dfc04f25ed151e2e085470b7d168e2d195e2803b007433244dd803a13720c4c01d0311051e00e8146830300740c046e1803a1b8247ec01d248123de00e957691eb0074a2048e9803a4b6a3e3c01d0f8d183e00e860e91cb007494548e3803a2d12470c01d22e122de00e910c90970074887402f803a00ba2bcc01d0af120ce379854890030b8c44e878523611fde28f91988d8f1b1c1f841458c6e05123efceb7047639ba3e6c7cd0fd11f662c388dc8f9b210c24f4791820a18d43f547059bfe56a46ef46e58a22495235dc1e52b851a26ada8efe83af075c39b457785a2212a2b9c58326bd12ce1ad84b28adb160ca1441c18152070229ec4e3106513ce34495ec8943044425040e3803a09d426880e2889b0edca56414583f60512222cde7087110ce1aa94b8833f0d1c0cf4429848e5482194c53529e509e60fc87cc836b091c7d7402d8b0e17aa00dc02d1ffa006a016c01b11d24924ac440299b421fda00dc4d104ea00b414b801b0a1609e44ad84d125ce00a412889988053256c0148279089a111401682011fa217944cf892313564974957922c805300a4268895b0652094422682011fa206d4b09432984f226620bdc46920f500a6268802d04ea00a200dc279088a256c01684d104ea05ec194801b0bd22654014c0bb052d006e13c832902f6113410181fd005207fc00d84291e82403c7cf90a30362584c8e08ecb01de38fc16986bb12ee1f6483d442982f6113429590a2865305ec226895b09a208041288fd109a200b413a8297036b256c22684d104a211142f480f9017624b42b9893282f709e4226844512b61344014801b02f6245c12880bf01f224b42b9890c82f709e4226844512b600b4268820102f6264c128817524be3f3440188010ff61e7c3ef88c72c0222dc47189ab036a14f20bdc17b089a11144ad84d103fa48b4405880d1f1e1fec3e8925f065210a413395890a3e3cf2214c029003602fc4ad8279089a24ba0dac01b03690ca613c844d12b613441008fcd24ca265c1388279088a256c014801b0bca267c05f81b5ab8a12ba0bdc02d12b6111422682790852134448c8921122e1b3412892b502f606d440188010ff6248c40487df101613cc9328329086612bc48d442984f2111401684291352267439f8bf4885309e4226844512b600b426886cd02ee10a44c9825124be200c40087fb0f3e20243ef88c72c0213cc45b88e3086626ac257853da4ca2692214c177089a111439f926c84f311342228203040210a41be895d030614f42b6898904f224522b6c56d040608041bf87270dca080c100837d0306256c268853d088a1cfc0b8837f0d9211340fe81ff24da15dc486821f125515de92b81e511ed15b6101820106fa060c474453d805a08044ae8983089a256c0fe81ff12b200b4268821f12611136222895b005a080c10083a3075a14f447c8918888b256c0168203040226b422283890742268447c8926888b2524222879111e91116268802d27bd0ca639f95d5245a2382189c73d12a904de341894a805b1344101802d03fe080400d894306520c4c494896d043e1cf422688f906fe244436484450ada25341d58127026e3a0a226c9430626))) (q (q (ReplayFast.packedGroup 6 0x549439a873301de24944b6826908961694adc835b21f236c44d580591126164c2bd8215235641cc6d28453224e0bbc6c9444b84d217244d58d8b01525234759945308b6112c6d082411afa52f26d0cfa11f2a35a47cd4d8b9f3236e4839496d8c320a4c14a91590eaa18ac30280f918fe03ec4d48925042a05bc8d5842b2a4a1cd4077896d2b7243e46d38fc308d626beb02946092db03bc14982950eaa18aca928c7f235603e4449861922b2181407d89a9124a15ec4d58db11ef236e47ea49258b3a0f5c44985930af608548d5842b040a54944b681f90b9209a44d7912705de38c470e8dcd124a39024d7d5250e6617046d0496d81de36a44b68d8b135d36a60b78eb30176267c70649a9a35610aca9289a91fc209a484249a99126164c10a816f2356549439a80ef135256e487c8da71f9e41e485485c91b6a11ac6b4908f291a42824d4c8930b2608540b791ab01de26a42e482691b525234759845b20f242a46b490a09b5336d484749a9a35603bc7be8fdb08d626a47f28eb30176267c7e74c7f8eaa18ac14995251b6e03bc30c80f90eaa18ac149952518fe45643028d9d1b5236c6a4692e69b5326ac6dd8f1298ff186414987550c5603e4a9280ef18fe36c478c4d959e1e09a47994d3588e63aca618c04b29964b9a5b8c03d0b3e2dc200ec01d0e112dc611d899c96b73f8c132908695e70dfc626827320f6429c80790ab1d961f4c01b86350fe6266c57949579ed23fd446ec265214d0d26215805906920854449855d0af6157c46e8b5b12ae34d25adcc31045e414c6d48f9291bb431c83688dd08b6117475990dc8693339c1a48f691e5e36547a5434980b2363c83682430cf62dc41a48b5a9b1b36346f94dbd9b1a38626ddc5831b1d0cae449857b0aba46ac215821503fa03bc6dd8a11189a41c4842904108d6367c1954dbb986208bc82b904f1f1a36e601b899a9b6f36dc133826b1f8936de78882691e6925b61eb8e131b16171c230896c9b63099c2c48db09b270f5c7e390051d82424c6c990729b6b118427d4db386420d9a6d8c26b1b1e3f3a6cecd9d1bbe09a46f24daf922a3c4a229cfbb209a40fc2e4846b09f635a48218453208d36a612089de9b4f267c0c18c4c9b4b11ac46e4da19b42368e8d58de49b4303bc2158e271bca38347188c31042a224c2e4846b1a6a0bdc2af84fb1c8238d46b4948d1c75367e47b8a9e9b3b09ac1338e0c9b1f00d46c74d99806a266e120899a935711844d54d97989a4ae44cf4957855e0bd462684fc86570cc4618832d0656255c8dc82af05ea313471990891d7e1a940af8a949b2b09244ef49578436446c2ae89569b2707e42e489249b2315742b486709b1f091c8a4479d80661e726c6c2651c7d362e709847d1c2136262c78239297d361ead28fec9b0b42341328d2b08d23f726c1cfab1f4d1466adf8e4a89f711f424f85191e59114e054847509f6114a6c0c9911aff22dc1b349a9a7ea11f44d44d7d84a22d4246ed48f11ba35ee1ab835118dd35b622d94a09acf11742e78d669ad73bec1348f009ad3161c37995cc9acf028423e936527e935967bf82651f3d358607c8e1898e3015c11c95b095e75074adb4aed843e30f2573cc7115da2b9c1cb8af29aaf016402b8f969aab175c39b4a9b84b62ad445646978d2e055c19682ef1535354e855907b1d9625548074d4f8aba4d6263dcf9f1c7e09048534c4f877e055c34b81db06f61cda521ca3f14860d245274aed87120e8c57647178e2e313c1cb8c7a98e30e841d6839518a112f626284bc989b353c6388397189935463a487089a9f0e8c1c48c5a9a9b0b9c0da4d4b9ff619241854d498e821ac26a3c58b0b1e567c7b64907808e241a6a2cff71e5a437a0a3c0b3028d1b9e37394c49a8355540634ab5803e2ad269fc447091925ce3a989729a6b224c2ae952c8837248c20d4579a1f208b21adc35b0af21b12694c0b71381349e215843109ca55aa4e9d11b043600544e94d1da3ae08ca68bc3230e6d341e8ab88e4997f0124a424b458ace2d1255bc5e9156d323e2d1841898ff385c1338df0989706242834c478baa1cda5a2c56f0d312c162af943c8d7b1adc35e873695df1a6439b4ab5804e05624f4c649220d279635c86c10e6d276ea09855f11251a9e4ed89e521521a9c84d49e58d4a1aa484f49e3a3ee04ba4f0ce191fba3fd47f189df806e16048a449dda82e221a27ec4fd2095276e82690490d4641124e3cdfb1f2a3e0c74189c71f41276670a84691c1d275e0538cd693ab029405f49cd9eea37dc73e8f811ede3dec01b89cc924b18d449249d38aba08ca4e6c19912e915d62d485749397389cabd904493930294a7a44fd89fa429a4e3c03712e908d698281db116e08d24e0c233030222dc0ed49bd88fa3d624dcc1d5039e06ca4cfc9b9133e2bba4dcc3a307422c024dbc1af0356076a4d8c9b107460e8458849b199120eb4578496d893e20ec412914712da1eaa385c70b06d126b6a3883a107462b424d5c47d275226a665f849e934f341ca3049a5a09a0bac75547cd8f9a50ca4d1ce290855268679b847d1e69267e1d68c70933b16049e5499b80ae167c9b5499985c63d0a4cbd5550185265622e959493270444017499181f603d40ed498f80be53da33cc5910cf1263601084bc931704540ac469198964c34348498998fe) (ReplayFast.packedGroup 6 0x26be987821086772c6c51e833b162d26ae98291d68a674ef433585328837168c20d49a98c564424a29496d89ae4b924abcd7b14fe0d4c54a49318afe266a489ce3104823e52471cf8b0476412246ec1890a051ee679e8e3b048e42823a4c39515c11cd6b0f841c8e5b0de408c82c08e2f41047138f25036a4122362c38907422b7a344c3bf116e00bc0ed8119065d19c606c95d289f738ac83382471e55117e2c093fd0b710f8e3a18bf4869b3fec338432d96ce2bb45f9418f9226063c1a2834d150d063e0c78c2a865701146b8418f86ae0d4c5324023877a076a00ec61901de0a4c14a832b26e20d6c07c80fb065a008c34d874f221218ac39886072a4a00748d5821511260124984818f058605bc2bd86c5224e0bbc1bf83e308be2b9c05d905103561c5c28c8d832c1600cc4cd911f08ba437222fce3f20f613ec6dc8f9e87c7074c449857b042a0b0c0249309235603bc3448193017641440d583e308be09a439a871688bf117c27d8241138d0f8e8d5872d288a0f8a344c2c300922b9c6a0845b07c6181622f84fb04823e547418f8328fa3e8227dd07921524034a3e8ec888bf39047188dcd28fa38721f1c68907c6151c445882128c23e543dc8ebc87c73e74ab19078803b0a4c011874f0c56549430386050e62442419680fb01f20cac9b882950c3203bc00e84fb0e92186414a832b05264dc407c80fb065a008c3a791090c56181ca9287310c0a007427d804b06b603bc701845f135a02ec95c8c4d083e44741f1445f92ae117c2c18f408e931a6c2298d9d0b8215f412085471336222c01a88431b5e118425144fb8e6203bc673818f0e9202ec95c9051034e06ac46e845f09f61c5a46ec4531b3a1704ab2899a8e93339c3a48e03135a117a3a4c4531b3a1704120899b135a00dc01a8f32803b006c00e418f9246349c0c7473593b227341208cc68e5b1c5c2f48b6507122d62344c2c31c7a37ec7208e311c1a167c235899d0b7631e4002803b110609446e687e305ea322c70e45c19e3209ac78c82671f9d15c63a4862b0e6215c222fc957095e3d046cc8e3e865b1cb439a862a80470d6c149832b26e20a54011836706d20cb40fe88930092023434b855d00da35fc20e8b952c3d0cb614a802306d20b0c1b3830f08be03e4149832b26e21864077832d1c060f844ab84af00ae167c9d187bd222a1dd43d688830106507c2dd80330afe39e467f8f6c895f359478343e19b7a37ca196c29500460d9c187845f05260cac9b88619065a0f842be84530482167c89f93a288a735ac133826b1ee50f86196829500460da4161845f05260cac9b880ef2b3a4af478c432d88be03e46ce402388be03e41ad829306564dc430c80ef004607f48d58893009215742bd832d126223744b6432da82a0cb447e806d015212bc20e402388be03e41ad829306564dc414a861901de008c1f08453118913ee6c28f4687c30f8479785c10d11070e2c1899a804703e4149832b26e219a41ad82950046006c4629415065a367c03685e9172a18ac3a48b65173e0d54528402381f20a4c19593710cd2008c22f80ef07c21a2402b95b11e4e107c972402381f20d6c149832b26e2186407784fb002a007c011806d038646ac10a88930af6023447e88e3126225b67c9906d1c5e36e4829408d98b20232471c1c3112615ec27d80152356008c00f845f01f20d6c149832b26e2186407788fd1262237646e88e3124a09a47b88db91f7924967c58db9207d238e7e082692091237670582691c4d070e6a1829511ba0da41ad832b09f601b4149937106ce0cbc17981c30046238c618859691bb13ec011801f002a117c07c835b05260cac9b8861901de23f449883e111ba3cbc7c985c18b8241b246ec0f908be13ec011829306564dc400a835b003e23f449883e10cd2014c07795b118623c9a3dcc033133513eeb1384fa8b83160c6cc44fb865651446a1445f8526504c1ad92f10eaa1ee2229d415065a01b4225cb951a850d6e39493ba86930cb4682832e86570a5414987550c561cc407c952506560d241ad8f4f23560854215816f1b2e421a1add52516b50d2607c832b0eaa18ac149952501f618143989159052a1864077835b040a46ac10a889308560b0c0b7857b0b26112c2298349224e0bbc57943498e6617041a4445381de392c22995bf09f6394a229c16f1d6602ec4cf8e3e889708540b791ab2a4a1cd40778d6113c23fd41208f7f2b7243e46d38fd086b703e419587550c560a4ca9280fb0c0a1cd48ac861901de0d6c0258d35089636342298dbb0b3a3d6423e84fb08be4ea422d8f67104a272498b88831eda15fc2dd8e0321f256e2225c0ef1e3635846dd8ff486b703e419587550c560a4c30291590c3203bc225835b1b763d2c6b689ae86b75494673835b08a723747b4444baa4a339c6c6835b81de3c6c6b08d8f1fe90cae3aa862b0526549407d80f90c0e181439a87310e66456414a861901de31fc0fe91ab042a224c215816f0af6164c4d4844b08a617241348e3320e24224235803728c235a44cd881921063e5c8a3948d0b4a56e483f835b003e008487c931d03560cac27582ef06fe0642229c8930af646aca9287351c223f4c01b899b1eee56e487c8da71f89112e30c8293052a45643aa862b0c0a181c07c80fb18fe26a444985930af608548d5842b03fa)) (q (ReplayFast.packedGroup 6 0x188c2a34a7d8c2a29f219ac3351b0e09ac1338fca866b0cd47b14a7d81d60a3247ec1ab1245097614087c3052e0aa412e88fd04b50e261d1838914f91f0e14087c298631cdc2d18698802b00546844767801a1d9a611c297053e037c1464081806e0202331c6690d2e198c415826904d63c2a550c0370076372a54eca9d0bca2a8260fc48918661692309c613085d30269828bf5aa325004087810d13224a52549ca930bca2a5a5f3c1eb053d2f7ea6e82c097a7029c0634663a0da38bc1238f2e8cbb17f4189454b8cc6152c32e49c7938e47d2490c5e50e7a248253ac0f514e92f368378f2f05d60b5475c949b1ffd2e762f28b9294db029c533c2852a9d0cd678a82691e750cce533833506660d2c5364b478c462dba19aca45066a2d1a533cc0914ce0cfc59b49a5934a3c9241cd4dd057d1036a608b9c8533103441c8c0c852f0a6414b4bc5a39630ca57acc9f18ce0e9457a4647874a191a5d0cba1147b007451e4bb9892612645144bb59906321c26c8a82976720949f3439f98ea33341cf8c1a975f0a5c90b829e8533007414c4ba9843e31122b1cd0f0ac526c64d88be517860e9456c4ba594a23cfa5d0c0f9053d2e569d78c3296cb3104ab54a3d86b606e426982968c1b1d4451e85428a13122c21c860d287d06260c4850892cb00fc4b24b63818e2ad46a046138c264dc25b0d49d067e2ee25adc03b24092cd677a911f207225d487946c386d20d843a8868d0d8523b658e8bd30b6e2f4227fd45b0ade23b2241c4ff09052c5eab486450047046408a8023057517462e8845695e72a3c609812715f10a4e3a682928bab49147fd45d18ba2311a27ac5d10baa279225bc4f5096d2b865a084931675283e28f84b69417283c24c84931415283e5078495184527de5ba8b7b092e27da521c18f14862b84576c3552a612b8659a8b6295bf175c2e986bc868b0d141a58a8295b71c6c92b443388662f0252bc6e3275d1b7e27c873686770dd49b182c0811b023419d46ad96c21b7c356408d811a2ed419f8a56948f2d1439b46db8db6291a569c8f5091d2a56398848e950f2d9c64e85b71935255e4ab93329503332c5bb85b7199129be2db8a31092e3382532c01923b5294652882e5059a3a92528d00d05a63b224a9cad317660e645d24089803e0222058d33b016124be16b895291870b4449746c58a1a230a1cdcc1f17510e1e1c3839b0d8925d601d8974929f16244a746658a1a199251ec04b299528de32294308a431d2c290472d8c9a1cb24ecc4f508e2157c22b80270ac212ea42ec1e310b911262c584488f8b0d043e249518772254242dc3b710b505e60fc8178823f061c08f49cd848252f24e3cc3326e125b617282e71d750d4e1a98e5c8ecf00ec9ce83e88db71d9c36d492582ea4a9a486d38b0bd923f62b3801f1e51238e5c88b5f06aa292a41ccc8907562bc23b1d52711f91b6e540833914dd1aee15a837c8c8f07841e4c73f0791190e486819089074afc32343498692295a026c04d0ec512061178d4f04590efe30585a4871b190c185432f816602dc01742b188c23912046c3510672294a00ec01d011a2c8a14ad37108550a4e36d8736811b00745e58295003a2f0c00e829529860d4c97284e109ae1d54046829305620cbc290838d2c4e2f8c5d18bdb077e2b6c1ce896d175d0efe0f28743079a052c34195ef17bd0e3600e8a5c865f0ac400e829529860d4c97284e109ae023414986bb11c6249419781e5079a203c40588bb1f1e589c5f18bdb17461a0c24191a88563007414a94c306a60ac4149954124de515c07c88e32c4e29740f283cd1026202c41c8f8f17b62e8c8d4821d0cd246ac21583fd2a661202158c01d05622f2a1a4ca61071a2952158c2b103e25402158c9d9056255c2197cadb074a2f9a158c01b052a27641b3836912da4b9c1df80f9138e589c158842b122a11dc4f0917b037214c49cc950e85630a544ec8367077e006c1b492e7138e1d541499371139a147c47b80b506b626441a4832f056206424e6d545172a18aa09ac133026a00ba4e3c0b3016e06ac6c0496d8eaa05bc31549258d76079447183cd101e1e3c0b6814b17b9238e3a1873f17d515ae6f6856b1f5a08e47b046bb94c20e9451b443397aa0e9456b408d938e03e404682930c3203bc35d808d052a007430c80ef178210cc52c835113991aee2199371085646ac34bc6970d763cfc1218e3c8d7709141248de48d2f412479282471c4d10ce33491ab086618163028e3d047a3e72302c249047e37ea219d049207e389c2c08924846f08dc7928f01047e3cfa11bc8e3048a08dc7ce408d93b20a541b482c306ce023407c8331003a2734ac791ab224e1a5c17782fd12da2f343028bc114b21a0c0a58743078e10cc35d880f122616d412087f31f423a0c7c186352839023607c89d9011a10ac8d5958f260a0a546d9842b13224b9c4f0c04b08ee2722046c29301f227649b8958f05264dc414a836706d21a5c4f0808d02a610742ae8892811b0a541b4829326e202324f0c29506ce0a4c9b8801b0c1249dc4f0814f0092587c01749e1852a0da4046c35b0119273614a8293003a08749b89159179229645e089cd17411816161958f2356449c177860493b3530c00e8bca939b07948d48fbf0789271e00e8b2286a70d4c5e2835114bd0d4e1a9835714ad) (q (ReplayFast.packedGroup 6 0x36845b54bc5978a346a4eec57d0c4627748cb4d479a8e3d326f0c2990ac637826f1c1ff00de00ba6f0d1eb070d05ee236817a89f7517c2284243848613ea6efcc951796179c65646778aba19da321ccdb0c85345e1448d1686eb02b41ba93c1107137763228118877b53741de4dbd85ae42a2344d5390d1136e637f8db79b6e43242c290c69b6f15f42bf90ca86770cec1854db58b0a17cc8da917c98b709941358fdc815f02bc23c4ae9ab22474c2194abf963a0e9c5624081806e4b8404046a98d52316c580839715d11aa655f8bd485970b2c1f543bd8d5249141de4cc385c64d225d2ca5119862e92568cad1133936ce914828d14fa55725e7c58b27c12d669828d4096271184796433b83b6537419d4abb978e2f3c2868bd494b71e3c42a922f25be53921c7c38f07522d624d2c9a51575169e2d3841c949f293c52d8b129a7f099c7e147059c061c14134958e85630ac47254d2988de11947704c35818a06bc4cb4c198b024602605c0570445261667d8aaf29ca33c21e4c3a3079120c61d19256877b0ef44c245039062140a569d06517411b0e96a86c284b3173c12c4ad1934a0ea45684695979a546207bc69501ed28261ea83d7215917c630595b888a3107c24542459b9a3b241238e708487090c72f82451bdd10262048ad2810b30745048497183100363ba800d010906a62f88450821f043c0d4433b815a0cea461c26911850a4e1dd829287971cfc1e5428b8ba60a2a4c9c20313252e9e0f48d28938307fc4e0491187ae244218ac3d5062908d60ff8234954713648b2479185ae1e424f3c5f90bf61eaa3a4ca670e91039630a80e51a7d044e089856123a9262616e911921f91a464c489e70d22125c5518355186926264f38691092e262455240e5881603925cac3a707562f924d2c3ab074e2ca24ccd19b053d25b65d68ae3075a30b24accbcd21ed1d264ac873685772e5453e4119857a0aec08c91cc870f0e1c6058749174d0a2e145951085bb25b46d982dd133239c216ec2dd05b639ea4b6c9a512da3cc41748e6e90b7033c42d4db385be0b641708ecc9b63537415c4daf8b6e35c26d4c4e719d13666244848b0e5636626d3cec71e7a0bac852408f80c6023a60fce29183d03a6619937101d1137626c8683029650ac26141138226061426e4da58b02471a072c0e5091d0ef61de82b89a7f00bc0728d3e9b4332b42db8cae8a8b073c2a24d9f8e96483a6ccc1cf0a852ee65dc8a2f092a337a331c6631475365e3418d708a1f3254655850f15f11b0e1b484e70d851b7e29c86de9b2700dc01d8dc281d3122c24480e92b7113768ea81130ad213726c7d0f9064254526c6c4c523e90de618e831f06f2075c0ed4d879b0e0b9c6c5ce6504723ec26c3c2e71b0b091c11d8e06923308ec6e240e581ca24623d0d4dd0f4136062ff85fd166135f67908efd048237826bdcdfd047639226b8c74129123522481c90306cd193632692b886f3076c1bc88389adb2b8c60d850f184d35ae5a08b3b09262ce26b4ccb115f214446554d65aa7e53926b0d3cf023a0dfc1be864b29a91cb60c285028b534d043964483a6e208bc2bc85a50b52074c0ea848309a91cb611785790e5a26aa6aacdf51ed609047844d4f9cee0ba47b546638cc62c3a693cf371e5a3c32011c0230579346e95b8e2914f9344e1ac8ba09237246c989438d823a0e3425d4d0f8b6e42e253bca770bdd090e12182491ec9316e1ca83ad18b525662eb837712b21e82684c019004e4f8c10b4841abc221046154cff88d611848394c7f84ea2732632c5c90b8e3f1a62cc03b006e3732623d4170f612f3600c949296fb13246184a5394a6525a4cfc275163510ce4cf843296bb1bcc5084b27926a2c6e8cd829695d714a49394ae788d63b2a3e2c73b0f892b5e835906f0dee41a255fcad707322eea1f0cd9d07c12a4e2e4876a87d320641f44a89a60e3554a1e4a77a36a0fba11ecb5d049208f47be4a3f95920eb45c4499d962a28fc5a14451a5724f3c22846c785d21b1a254c3ef0952267252dc39518c9293e1d6839715d528fe1d68abe9423161ca0c918a87130e24544839714ed28067178f93048241b24e5d55501811dae2c4876b0421238e5c58a4b09b22e4239ac8e316fa2a0c1ab8c868d8f1bd49f240fd8d8e280407e801b260a272c8d58a1120ca0a5c14f842f0a2a121c06f81f125a2012c98b89e10e56076c491822b184619a43e38b1b164e2ca41868d12845738a411581570e6a22da508c01d0eaa470c0f98bae940303f45e549cb81fa10c45e549ad964a2ca42f18b1e92af280458f807f14b51b1e832875102622eba07ec0fd0ea21b1c96889368d8f1b1c07e48a996de17945b9466389b22c2a0b2c1b1018903f6623919b052e037c0f8801d260a006c29f851502ca02ec67e80b7016606ac0ed88b71096231407e95611152418a07ec4310cc646ac98b917922f6103418680fd25922f3451f4165988e07c42a287270e52145400e919b12ae26b452188c50d5a2a7c50885e715ce42748538e3f049205924d6d19b135a198c4cf88a92095198e218842f2356198a4d6c9ad081a412a4abcc4703e2145429f919b003a4c1423b8bf50862255c218899f2096272c54946a9a9ba0af20b2c6a902ca293a623d19b147a0a7a5b0c6151a3603acaec4a5396c2297c1a08a52988b) (ReplayFast.packedGroup 6 0x157412a81791cb648c413a91390e650956005805304aa09d479441798afa36ac6d683d5006e1f64aab94610492206440e905d0fc646cc449855f054a0854893881721320c141618eed1fd607ec082815d02b609a42e48179001e12143ad93770c6e18ec39e80990c36456a1fccab501550cde3978729135626b2195c6b909d10c5e319865e854b0bbc10a4217865e5002076c2e31265017668991d880630ed40fd82a5258e1a143d587f90da6226a000c2171e4640ec1828f890476167c0008e250b06404401886190b7622343db83f504d640f2018d03b0002389410b8f23060a3e242c1805d139a09d4018405d8ab240ea018c05d0535000681e82171e460c5c01c8ea9007a4084000803100ba006c1828f892076167c11d85831abe188c2dd8883104a44548a1827510d640949fa8403205211ec0548473038203b44c081ad1a0d0c5e1828f892076167c10b8f230476160c81e86230b7622343db93f104d6404202ec0f920760cac81283051f120174077859f042e3c8c11d85831c4a10a401a80832b5a266ca5d87710eee189c88a888d25564e840a68337062d0cae1fc832b20410fe607783051f1240ec10b8f230b06357c07c8e250b7a56b46c482c308d23bec81b432b87f20cac2dec2171e4603bc1828f892076160c71285632b590fe607782171e4640ec2c183051f120fe4712803513361566311903c87f30c147c4903b0b3e085c791823b0b0601941fc84210aba486c20c903d08b611ec31185bb26fa127a214c0ef060a3e2481d859f042e3c8c11d85831c4a00d402b80832b5a1dc43bb82c3222a223495585bd14e20c3c34d836520010c1681d8429042e3c8ca078e25048e3a8c1408fb9042e3c8c808830521fa099458a44299d460a047dc82171e4610a413290108853085c791940f1c4a091c01a858307ea1eb43da87af104a1dd48968957042e3c8ca078e25048e3a8c1408fb904ea0fd43d6913d114e40a458e80a90f6a208401a8583050e357c2d594a5207a172412a800b0ab210a40778a411d520584818841f231640824b1c583048e258c1fa49598586158c53a89589d47085c751856317ea0a5a751d40f1c4a40ec10b8f23283e1ebc89687b50eea1eb44128247006a160c9b88957a67a409210bc2151d46255c00e903d042e400407c8e2b207638947dc82490c462c9413490109d47255c077903d042e40047c491ab204240ec11f80f92ac638924abcefd1d46012481e82171abe224c8d5829f0abe4084a1c81eb20220c1c88181a7287a4a247dc8e2504d2255a77ec217200240ec77e824922a6389277ecea3207a012481d829b1126157414f80bf015240a406b8c330c462e1423e906518de4092751c217164d255e01b89568ecf13144e340818ece020210bc217042925260b08948842f085c71282fb1d5200cc808903d112640ec8d5857b20423a8c077862308d6462c4cd881d1f1246cc7158fb904d24dda751d1ab204240ec02482171c4a0bec7548033202240f44ab82691f72276c715948504ea3e2422d947292af40ec8d59021112615ec024895708b63a8ca3085c910323ee488a89db1c5609d41128f8892af030c054902908ca255a751c45b0e65085e81e8d5f008640447518269042e449c7dc855f014e50f407c844103063b4c0d792889da734545d04ea3a0b640f48d59021207615f4021901105f603e47698ea3103a46cc19e80c31dfe3bf481b4eff88ea4ce48144efd8df2333a769c45b08ca470405490289d4733047544ad3884a2b4a1f9c47307e5333e2c38623199d218639488609b1f11ac5084d2b9b1e15e2231c463211934a66648cbd092e289a62dd60b1a523b4c2338ece93c73a8c2328ea088c73d1c62d8d2b04ca09ac2318fe691c3038c14d43c19bde076a12dc26104b6159c2e983c111c1257635f9458837f06fc0d043799c46387437a8e2480470de401148d18ac21574a1147338c4629da2a2c3db12b9101e399840689df074c0f583bb01f2199a1b7c1b12a3505f6afe829e821318d408289e2813b0d441e6407b83ca13643418355271101d61aa87410d0613642ff80cf03c60ee40a585352b164644407881310161e3c42a81c910f605b4966809d09de04241b7807500f605f2203c4e1080e1a4c2a2848e8e67101c395873309c223425fad2d503620eec5fa4efb836229d2456c1b117e90dee02381ef07764a32056c8ad06f602b42e9946a84af172412b4ee187860a5a47fc8ff2459397e2c287e50fce1f8c8d9855b115617ac72ec5ad0cb5246e29192d28ab300d42ac44b98972246a717c2d728ed38ae140825d234d385e2658dfe943b326c50e8497192503b602f80ec8a0f072c28349ad864608ba206c40d135936de6db90cb216a3b5c80f8fdd07b2173c1b687909c2b175c12f4e1398de10aa336c66d18dd38464eb818325e11836a61860c9c1711dc3864cbb814e4a0a5d5cbb109262eaa65ac6f3196131be20c84e108392bfe57f8c6f196a133c65d4e07809627244c84dff80da05626fbc68f298d2ade18e837503b5039e3a580e70e112a7600e8ab7003a2a72523cab514ce291c12f4def898e4f1a4c6c98d083937b638c86aa957f3cdc2308f40856b564421986dd04c71d2c38441a5834a51341238241295635520ebcabf166d047e15a811e815b02b40eb85d704c5379e2368ccc9b43)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x118423690d908b657242308ee308da436466389e10ff2116c435919d003a4c5c86f8d9b01f603d44c8908f05d20fec7ab826b17560c2c18694dd063a039a435d3172a451fe62308cc708da436498b95232bd23ff4025845b0182587c5dc44a1894227a2089c3db02251f1e98288ac813b079404e477581f210c2306c1f10c19022698280888ebf4c143e3471580ce1c5235dc1870d751d5e1ec8a088e3b011c05f822b835a4c1438e41ff83fe08aa39cc1ff174d12a62be84a88697161c53b414783d2051a0b5c34b02d51cb62378b5c8a130754284472585c6257a374ccab1ad24952348c499092a3292310c75103e255d21cec3b70e761a1439243818156097a1a4cc41233907f6262898c82cf1d2c2708aee81cb07941ce95c102cd024631188f280073bdc0488ed9000639ec3108ef90b0e0e040fe8ddb01f23b34135834904763a2c8a580e4884711ac39943499df2000c73d8ecd04d602446808ed883fb000c73d8ef901223b641238349015f11ac9754003815e024477c83810006376c0fe8e8b1dee09042188b4683fb3be47158e9d0b92000c057862101223b642c380fd06621ba477b40af9df23bdc31184231dce024476c846b09ae0e0405781fd1bb6032c745891701d21d5a057cef70d223be40488ed908d6135c0578ddb01963a2c39c8e7b1c561cb239ccef906921a4677c84231dce171c0488ed908d618842c387331ded18860488ed9007a00dc73d80031bb5108e77b8ef901223b6423585870c42108c6ed88b5103a46cc26b862301963a2c4c18e9d0d224dda211c381084607f2310c7390c42024477c83811dee10ac3118bd08e733be40488ed908d618846ed84d71dee032c74589830e5b1a4474e462187021cb2065c057006e161ca3082410b3e206463b948f019629ec88a862103c64d4c9d1472d815e07f21c4c03521fe1d7c3d684971765024639683891bb6011477b8ef90c461ce40488ee7070201944c78757a8123b7a39cc72d0712376c23992868e5b0e240578dda8d2b104482a46278c4611f4230933910da22421c4c62707123bda313c627235639ec1a48ef88c4f3bdc39c8381048e2c921c0cef907023a742e4872d1db2161c3138ddb006e1864235869487033be43138ddb0c323bdc3ab8e7b070220ac76f834912c51d5e3968ed90c4e376c77b8ef90b0e18647158e8b139a09d44ed472d8e5a1ce68d58e7a8e5b007439c8e9d0096521477c845b0e5a11cc77385c70c4e376c30c834911e51ce63968ef90b92189c6ed801d0c3246ac73d826711e627cc24a962716411cb677b86271bb6091c12482411cf63a2c77c857d0c4e376c8d58e2b1db23a7401b85c90dd30854235914f04d21cca313c01d015e024a0fecef7000639ec77c862306922f420bec0a102f902be0578ed9008a03e431381fd110620940578ed908423b7c9fa93e71dce11ec48a41fd9dee02bc76c804501f2000c73d81fd0476189e61c8e8a83fb3bdc0578ed908423b7c0018e7b084a03e42c181fd26cd02be0578ef883fb186449b40af815e000c1a48e7a81cb11ac3138e9c815f00fc07c80031cf63bdc235808b25d6018c11d8e8a80073bdc77c8623038e010c77c91ab1db203e42358003053609d414f94250abe07f477b8d33281e3a2c3748ebb067a0f3c8e080bf14ca4a2407281ab030a02ba374c23f18f1000e77c91ab1db211aca12855f00063a7400e833d04be0a445d040039df23bdc2be861920b61ba4001872d1d76453c177826900024ddc1b6888f227a095a396c6e91df23bdc2be8619003a0cc4766826926ee223c89e914d04ea0a5c3ab943922a51ba677c8ef70afa18648d58ed90b921a5653b869184d23b32269c03f1b810e263118ef887033a2c120859f1df244dc44687b707ea0d261358ecc864f4c14994806700d626da17ac2ff02763ff49c7417da28e209402c847d12e2100a034d22914fa01a46d941439c2e5552089c1fb26a900ae34a821505f64c140d381ad0056199c07e402b842a0bec01581130267243c14d4113852e00ae10a8133035a069c00d9305064e239410a82fb164e05f400d821505f64c140d381ad008e04cc193802f21f22c9c17a830101861b840ed884b23420e0449188b7028609d426b81b1024213a47fe919b233e4adc2158739122a044c39686910da603cc2698cf900560e241a4402b805632446288a1b191a320461d81e31a6d134e713904d2092412c7c590fb0b0a2732193c01b042a06b498281a70dc2076c0d882f50602029c05488f9064e224c2af85610e1a1ba46f7872c864f029c00d8215035a4c140d386e103b60bec3ba828d11261574a66832709a626623bac0a700360854370813305f6011c14487748f97403c379900a85470a8c70e47758eca50e4487872b11c11d9614f82970c160a32369cad7209a411c379904a8d9f066401d8c0689171224145848a8d73162c33042bf86460cdc14783668317006ca6e82bf0046062c930464988f61272011c64900451a7e2e4919526ed18de00e8b248c4f172439945bd9596049c59e430581e617943a085ff072e1b3c182869f0ec9156629192d48853077456a426d8a2609b2182c6cf0e824bb444f88c70c521a9437e417982f238ac7f58269213105e64498595217a43940bc87cb10425184a078e5a82f338ac7f585c91126165485e90e50af6) (ReplayFast.packedGroup 6 0x3af41ea8d2300060b0c07c833d00ba02fc741859f266a22ac46a8ec7035e06ac944431385f6224c2af855d051646ac02482fd000616141778e911d1a3a4c37a81fb0c6a0f541898dc701f20cf48e0805d017e116c73e88f90b3e0cb474a85c727de21e2196cd13238203e423a89b91da61d940c283d108b226a45e2829a86270bf417d800305de3a3431a81fb1d221bd48d58e931126157414580490b0a0b0c01b831307d609d474b832d06770f542c285e70bba518440c881f0f56227472e432d806e347c4e68e7d294a1c544db95c51d2a171c6c7431385f646ac749803705160f5417e800305de3a3431a81fb0b0a0c4c120859f063e03bc14d861918ee129c2ef8876863f015c12080371336179ca47431385f639f414b835909010a2e76482691d3107be71882691c1d06f66ec8e231cce25d472541b599160ab431e90e4803f036c1e8828f03de0eec00f81b51796419496a92490a5603e40de80f50172546c14585a9090613a41af86bf0ef2304a145c35906364e3c2b18c12837b563c38286a9014e097c5338e150ade1cdc4f280f52a360cac62783130d1506d600f81b5042a0d6410280db051e0074832924909ae1f120dac35f0429007e00e91bf003e00746ef41439ffa3e4200fc0db00360a3c0f7801d0776050c00f8027295e029c1979555014a06f40da8c7b06763e420a1c0db00360cc414781ef003a0eec0a1828b23564fa4893831f054a0854449804913220d642af884b018e06d422a832d0326360c28c824116690cee1ca83ad074e314c8e6837d05de305a18fd15f1af10a2e06d828f03de0eec0dec0f91322380c0dac3210af1050e0a181670286036c14780f92a8a06d49d98e02836b050caa2890701f2036c147801d0e0a08b4794831b0e460d7433b8563181e30542498c1082cf0124063414387a206ac90740db96d6036c8d581ef077603e410a8359085610c40b380270285059e06d88930aba46ac07c8431085601240f783bb02ce031c96a88fd18dd059e0b383d116460a3c06d821506b2007444986170ac246ac07c835f040a0eec05d87750d9203cc29b8d81173a2b2c5c88b93169a0e741d687d482cf036c02481ef1ffa49c406340db836a0f44147801d01b6492472881c502ce1c8c053825f1c2a49ec3844167838a4194270828f03de00741dd8a9b07f2336c36e825f0ace299c2ea816681b74b5483281b5049e2fd400d83d1051e07bc1dd80db037a0d7c1ac828b016e06ac07a866f014e076c4258a468517007418f840d036a0eec0f7828f07a22fd483280db1646271429b828b147e124c5bf83ad158d0c7e0da824f077607bc14783d117ea419496a80db037a0d641af8b2301e627143fb852b172614dc6c0873d063e28fc1d68abd159a2b3c56083b924ca1b3434287e0863f1794145d0911e822e0423e8995210e41ec20f8b6a837b4b54285828f003a2d0457081bd16862cec5958b390e7a49943fb852b0fb62cfc4ce950681b70b0c06d938f0ac5036e00e833b01b60a2c70a89e50e6e0c7c1b2433b956e0ef2189c01b2a4a504c33780a70172159c2af87370d320d34425833a837b2d0c2f28b14836b0324077828f01f22c8c1f0887d11c24b5423b88c7038a1f743fb81ef24e202ec0da8acf173e06f45cc41b5964621f483284e1062606d45c548e1964621f418981c50fba124c5bb47dd96460c4c00e8a4d0fba2e6a463c8c72b62234e6ca826b1a7d0c4e46983131ffa2e22189c8d3051e2cc41dc801d170a360452483310e7a03cc18983a9072e2cec5aa835f06b24ae447c8b8716961b2415092a0862700745c285e511a60a3c6c08b3117ea006c1e881ef01de0eec7e8825116aa4f3c0c188f901ea03e405980b7170626440d994dd054a0c7451b85a91c7e00bc036850b1e8234446ab95ab0625234e1478b31077200745c28d8114922fd456488d3147e2e2407985e50e7a3f447658251024e2d5459d93cf06be0d645c18b871696144436686852311234e1478b3114922fd447088e51fa23b2c128812711a5239600e8b8503de179c9388b7491c30e541d388d396aa2cec66d82f323d521f65b481ef003a29145b7849316ce02ec93887f7158a22a45b98b6d037b07741d6873d03791f760da83d1003a2e5c96884e116dd06d60da8537803a2e3a0dac53710aa53941fe868309b222ec5918335097e1a6c07c83e10662007407783bb1a92445c32892d509d210ac48a804b08ee381c3ee8ffd081a544c0da89bc8fbb07bc00e83bb16c61c8c18e89591ad514de3ee814b0d0614dc591828f003a2e3c5998d810e820ee406c926510fa09443648b5725720e0c565817103ba1e52463c057052a114a3e2ccb11b4230fc5fb87c5195d1dd639b877516fa10aa1bdc01b0222011c474837a910b3e3c3f78884915b2dcc5a88b6912522b12196cc9b19262fcc61e832d192e03646b191c9259d226e7fe86748ef702cc0d388b713211de616181ef07764a342b1427f8292087c067807f11961dec3bc87f31f1e0c6438f827e911b179c2ee849d107e21e2388c7111bd921b644e88d289ff27648a28017003213fa006c039130e4bec00687b481cf1184073486b85d2041431a88fa81cf116c663846d21b24c5c86f908f0dea0fec7ab826b01cd213e0a0927481cf039c5f247f98f6622743da803905d618cc427831681cf)) (q (ReplayFast.packedGroup 6 0x2401986611c963914724889d1186171c707855b0b3e38ac6fe431985fa36e422d832d000a0bbc1618331090a38fc83d90a7212235cc8078d7500660f546608955087607ec08286350c9e20640ad80d5073a1a8434e91150fc61e54377895112ee1fcc1128318890b0bf4285870d08b60cb400282ef05861bcc2428e1d2006401480680330b8e1cb46da91ff0c3216dc45444858de60bf4285870d1b72116c00282c303f618d446a88ab116622bc41091b322fa41e483983d90b8e45843d585eb0c3216bc45442b385662304a6f44278b0a162c83d44238dea16144a043bd918621ac85a43bb8b16041431a9396865b0cb44b3433d81f20cf2032c04300ca0f9a1d8cfdf04d2432a196c0f9012646ac02191531742022c27783bb00be019419689b72a76109a1a6ce0f1c3625d4704431392f2479c717428b93ea12545b44259979e517202ed60d13dd00168d582fd05f6000c02e82ef1d4e18d4002835f1742376434d82c32b6e3b5a002c05d05fa0bec00182ef058600147538ecb1a5e3bd46ec8635009246ac76b88930aba157c2b080bf1de60964772847506260cec12094a51d11096601b857f08ba0fbc40c8823227a44541458777061e0964744824100ae31dc11291af010502fe2bf80be867727244c88c348627376476b80371dea01242bf8ecb1d4e0c4c19d836b0dc626fc772845d07de2a1c40c842b08621f8c9fb8c8b1dd603fc25e433b9dae50f474d836d16a62d44234845d08623bcc77285392b8a48644df431380923b2c753801d037232fc061837f1d3602a41b68ee508ba2d4a12cce2b045e3a6c13a836d01420962145c7e3222a4e8c2bb8e891c563a6a05fc6f7073900168d582fb00ba0014b1e8edd1dae2e841dd8d1323de3a2405f8e9b1ace0cec77240bfa84a157c5d083bb017d001602e82fd05f6000c17782c31dde3a9c7658ef51dae36e431a86a325de448c45580050fc60ab4895836b1d3609e6582889280bb46ac1de804905fa0bec001828b0dea01742c282ef05860c4c1a680e713c607ec31a8279014e32fc44980c7003a157c0c9943d06d648e41d88b2912de2fa440285db27e509e631a86f50b0a0b0c2358ecf1d2644d41b6800f04f2223c4558e5d2c350d361898423077a0bf417d800305161bd402e82ef058614642428483069912167468e95090a3a4a28cc04905de224c4e48bd90abe474ca1e4313884614a418944858c6a1bd42c29391232622521a6c2fd05f6000c14586f500ba0bbc1a68ea489071bd42c285c9090a223c007d13d0fc6003a240c36d10b10c4e22d83bd05fa0bec001828b0dea01742c282ef058612042f9888f112e44f43f1882109063a9476a800f1d3222d4189448380ba0bf417d800305161bd417782c3090618d41a644838b0a17cc44a889d12de25ac3b9865b0b622ca2240c5c30b8e17247718e950c46029ca09943d17d2007490b91030881003e31a800e8847108c1de91ab08f1108e17e83bd05f60a2c02e91ab0e1a000c37a8c5b17b10ef61de842308b302a402482fb1126030c063855f22021c1a22ac0492b89108e17783bd078e02a427c837f08aa012417e82fb00060a2c37a805d08460db444980c7177e157c29389be88470fec2118e9288ab0bec17783bd00ba0fec750842388d62f5a1dec2fd08ea1c3417d800305161bd402e8be4869b333c750428b80ba0bf417d800305de0b0c145834d1d823b241de8ebd0b2a43d21fcc585121a19821e3c5d914ae50f21dece9f0c6a31641f58ec708ea0ef42e185c9137e3a44371943c877b1614211434d85160bf417d800300ba171c2c291ab1d7a3b2462c84650e650a2e17e82fb00060bbc74f863503f601742c28d1305160d3476083d923de3b24741859f0f56223c99c434d85f6348c19dc0f9065b0cf402482fb1742478404583cf1126018402f81db0882157c0c1943d06590a2e17d8d230b86172405f8e90834746ac75e405d85f6068c76482fb03460bf40018d2300ba0cec1458dcc817f02fca1e433b9c563a0c2c289db04ea07de31189cc8347017417e82fb00060bbc16191ab260a38ac0d18e851d42276c449863504ea3b542af8561287a0dac37180bf1b9e08943dd87e7055a4fdc07f84bb1da1068e02e8e2b260a0bf417d80030b0a0bbc0d186351cfe276c44982751d4a157ca1e80bf1b9208943de89cd1042179ca3041a380ba38ac98282fd05f6000c37a858505de0b0c0d18e7f13b6224c0fb82751d4a157ca1e80bf1b920cec4e641a385fa0bec00186f50b0a0b0c0d1834d073b19848fe88c8869b0bf417d80030586068c01b83eb00ba1bd42c288931de2157ca1e836b0cc222ac45987e310424fdca6b8ee926423b8a0d1c05d03460c4e98282fb1bae0a2e07c833d112602fc9f141a387aa0174715930505fa0bec00186f50b0a0bbc1618893014e157c2b0826106d61b8c05f8dc50b3e068c14585c70bbe37449908dd511aa47f460c428b87aa1e8c3f541a38006374c330810b278a22aa05fc2fb01f254f40c18ed3035e199a02ec2fb00920bf4001858505de0b0c19891ab11260a2c2ae831303f209a42e48d251a423af474f8d2307aa18d402e8dcd18b20fac76388c91032207c3d5859f0b3a3a0c75f94a50e2a38a44db8359113a166c31a85850cc24bbc37886ed0d3a16c443d87971016068c1e38ac280bb) (ReplayFast.packedGroup 6 0x392c80f837f8066042215ac2ad056a110c86342b5855a0cb415a84431c910ad600280330b0a0ab40c382ef05860ad408486f5088641e215ac44320390ab60c3845b065a001417782fd05860cc401d86ff055a45f4411881f0f1222743b780f3056a403471090391ab2252437a86610a96127c318862f0e821ac430e93ea856b0bbc00282ad030e116c8be88230f121dbc07982c3007604bc0818101025645dc40f889d1032209417e86ff065a0ad47118d5b205a25240ae902f089e3e1c35a9023080a4ea423f879510aa4b34260862f0cbd0ad615a8005055a116c8be881d2366207c44e82fd0dfe0b0c37a86610aa6188c01642b5800a0ab40c3845b22fa208c3c4876f058600ec40f889d05fa1bfc177900f0c46127c3e5852b15f10ab617e86ff000a061c17782c3000204145ad41fd84d20db40508256832b437c00089db112630cc2ae855f0ac250f41b586e3055a12d40fe854f097e0ffc868418788b6001417782fd0586064c2218db906fe065415a8001215243cc0828cc10332206440e90ef227a1f8c8d9847521be4c2c7fb953d1126276c2af8561051e50f4574836b0dc6061c25d81b4856b065419882c305fa0bbc002832d08860dfc6dc819308b645f440f881d113a46cc1c5900d2072108c1348fb72a7a276c14782b4871745f440f889d10461e2440c87e3020a18d44bb8e2f07764bbc49986b9214e38f439d81dd02c21bcc7aa939310ad065619882c305fa0bbc002832d08860dfc6dc845b032a0c6666088191046207c3f18789113a0c6471f8e670776388a18cccc1103a46cc40f889d10321f8c01d86230632000472081050a310c66311803b093e1bcc1bc895512ee38bc99681dd029205b49008856832b0b0c17e800508860dfc01d8db908b6518440c8823103e20943f18789113a0e2c0798319033206540cb83bb089e12ac177903508ea409c89d9023122e3e1a227d46110461ddc40c91150b3e090402b822527463694971885b01050c6622d844305fa36e41bf82c305f60bbc002838b01e6518440f889d10321f8c411803b07aa113c8078d731aa604144bb8e2f0c6a4bbc0ee815b06d605d435c869d0d424f3491b83190946187c2d691cb22b600c402d8fd0894703cca30881b107a00ec2a8849b094650740689356889f188c227855b803a32b2227c19308860bf4177800506fe116c6dc8623009200eca9e844113aa02a4051837d18ca363c3998cad089e328462b8929126a2fda1c5c44306fe116ca30881b107a0bf400281930716142c0cc8479215602a4311844101de128a1c5c44306fe116ca308819104a0bf4002803b0716429485584750c46424c89d9089122e3e842a8c24118ed0e2e00282ef05fa0004082844306fe116ca3088190fc6209489e8331058600ec6dc81930a6e43c423a90e12276434c1c582ad0c76154432383ad23763fe4a9e8bc1051e276a2a8c2fd05de000400281050586110c1bf845b28c220643f1838b054e0c3c88a88931c52157c7d98241044a2dcc5a882752a550e2e0c9836b072a0e2c1b68ff92a7a4bc41478bc08a6f518440e91b310321f8c31185198a32363c2a48553072a0ab228cc3ad0732334439944ab8c461bd424fc9691b1d111e37a86350cc222ac22388ae865307ec31981070afe22ac45787e3108e1eac8d989771c5e12ac0e8859f0b3617ac36a86f106510dfe0c9845b065a001417782fd1b72094c0cc849f218a43248658e4d08ea188c01990b70a323ea40748917216232940dc8e2b1aa20dfc35445198c46064c4cd859f048203bc89b953d1106221c7ef913d23664c2a24fc0050326094c0cc82fd1b72116c19682ef0a32406c80e8e1f203e11d431186f5202a171c2f5888f112e22444129147108644b489d9013093e11ecb088f850482129a24fcb13093e3ed4077953c8a3300140c9825303320bf417782fb09de146486190c71f4e11d448b90af0b3a38ac6db45198326094c277800503320bf46dc845b0dea14648608fa508ea42cc2408e2b1fb514660c982530dea00140fd863505fa36e422d82c30a3215342a88e5f1c5e0e548c38895113a4e5228cc19304a61bd431a84ef0326094c17e8db908b6146405484750e1a188c65c801d088114660028105058614dc28c83d90eae245c7d145378b8e44d47158fa28a3307ec28c452985fa36e422d832d1c8e392c7248dfd08ea188c37a89171c8a390c3ab85c70b3a14a2277c63503f600140cc82fd1b72116c19684ef1c8e392c72484750c461bd42cf8e4507b2171c294c7ab111e17aa277c635000a04140cc82fd1b72064c17782fb058600cc02b84ef2186431c23a859f048242d46db83d9014e54f49e280ef296513be002819905fa36e422d86f509de430423a90b309023f6c05388930abe09841b588de89df116c2cf824109dd14663f583950ee513be37a8623226e220c44384478fc646cc71783950a91094e17e8db9065a00141778e31200641ec83e90790066188c1298f951226273449884a701de220ca9e87e31f862c741288e2e84a741e483d862305fa41f417790030c6a0014082832d1c6200cc6dc845b0586094c838961109de245c22380ef0881094e31181fb07ae01642ce8e2b1f86172434f87a90fd6094c00944ef9c525844187847b0f9912f62cd92ec890b3ea4a3d89da887707ec49d81090c6a))) (q (q (ReplayFast.packedGroup 6 0x207c44e88230f12206442387e300ee00ec1f2832d05de0b0c1dd8c6d2072388c6ae80ff0332065c81a844f08ea3e1c218842b138e12fc262856d205903fe22d8cc1103e2274411878910321f8c1dd8825007625144a4917701fe40bc81680bf206a283c094c4bf098a101481140bf928a03fc37b80bf036a56ba04fc077065a001417782fd0586027c09491ab1b7241ec725901f0dee06641bf4129a35601dc04f86f30b0a001422d832d05de0b0c0948199030e041431a810911aa00cc724862308fd061e16182ef000a0cb403b809f0a1604a40fb847901521bcc2c2845b203a188c41985eb04d2170c7da825f1c5609d40c341f783321bcc22d889710e214720dac4eb0c5a12ea094d079200618d446a88ab115e1f8c8d98e2f06d61bcc2c2850b08b611e431185eb0b92472c7e1409f80ee017419682ef0586027c2bf812903ee46ac801907703f618d423a8431085641cc31183d90b8e05e483a81b51f2a244c3b041f7a0f611dc8514129a35604a486182ef20360cb47238077013e15fc22d80050586188c2238518825301dc04f857f00ba0cb400282ef05fa0bec1618475086210ac09490b51c96407c1ec8033020a18d40bc90bb036a3e9c277859f025e36dc1ff8780836b271c71484bf061e4efa094c0770dea0174196842b086211d404f845b000a0bbc161833102f204a489a81b503ee405c7da86230c6609a41fc41f787b21bd42bf84811fae188c19491a2836b3f5480a8269090504a6449855f0afe38ac4ed943d04ea0dac0c381291c8a07dc7d141879c3e07dc7c241298b8e0f640fd86351cbe38ba04fc07708b60cb400282ef05fa0b0c04f91ab1b724304863901d08ea1bd485984811fb638ac7d284ef0875027e83c809b88ee428203bc04905fa46ac6dc800505de0004082805d08b60cb416184310856026c03b850b08f202a409493711bc638a4187818719821b3c40c87e305562054316809f2131061e285870d20fa1be47158fdf07621aec981412980ee026c17e91ab1b7200140c382ef0002041422d82c3025200cc36790a9032b094c7d041298a1611e43868db920fa43247d486f90c4609044e68275138a0ec4594407781360bf48d58db9030e116c03b8819111e22d483e90c9218a188c23a90b726720ec471589db18fe3ea203bc09b00ba46ac196842b08620bf46dc818705de000489e911500ee41f486490c508ea42dc1ec85c703fa3f7c09490bd098a271c24241298fc60bbc17e800103f60b0c31e88150f560c3c2cf8e291f5101de3f1805d23560cb42158431009200140c3803305de0bf4000810503f60b0c1ea80770eb6025c0ca812926e238a46f1830f05560a9c40a862d06d6342404f909906da3faa0cac7e3104a44f404d805d23560cb421882fd1b7200141778001020a116c16190a921de11d486f85c703fa3fdc0ca8cc1103a46cc08281b516b60e641ca85f28253026c8d582fd1b7200140c382ef0002116c1618033020a188c2a881291f4105e6262817884a7188c2a8417991264c142b084b5239e149427b811713222f3203bc7e3013646ac17e8db9000a061c01982ef0002041422d82c300ae01dc7d08fb1025314dc4a2407780ba46ac196842b0862001417782fd000204141618e29061e0aac40a807721de439423a876680ef18b402e91ab065a10ac9b8818708b60bf46dc80051982206c896809b086201dc04fc4c51b1a488c25a40778a9e05e403b9136813701748d5832d085610c417e80f31b72061c00282ef0002041422d82c321e6432c8558cc10d9e2064878884708ea026c02b8fb301d236348fa90e7097e18f4496409b88b6041485586cf21e211d48708cc110461e2440c83d5006607ec102875b013e028404d8ff90252064ca9e80ef291e09047158fb2825343c46df8033020a04a40ad815d0eda1f3c137852b15b1061e17e832d1cca399c2be800505de0004082845b05860cc48d58e4d0632251202ec32d05fa0ab4129805d2356393202ec05d055a094c17e84432191017622182fd030e0ab4129838b069a41f486586f90c4643142958afd003a01721c5d523117257a42218afd0c46432a1a6c253055a0bf4221907d17aa2dcc1d882411c563ea2129c44304a50ad60b08a9684a70ab4294838b04a60ad4379852b20ed094e1568252856b0ad4156852905de400c002834d006615fc0c382c3021114a61c586f5055a0d3415a857f030e116c00282ef0586188c28c85290a9217ac13485c31f6a504c7158275139a3e12294c2c3000a061c15a838b069a1bd417e8529112244b444a889d112e1e1c28588d50e1a04ac2a78b01226e02ec03f8a248a53225444e88970f0e223c41282ad05de00141a68033030e0ad42bf82c307161bd49f28519202e406c23a90152276404c095854b02c21a6c80c84c509d11466019857f0dea04221a6c32d055a0ad42bf838b088638c437a862305860bf41778005030e0d3428c888f0a16387c31a81fb08ea14a4722859f07b2501a28cc45b0bd6171c23a8e4488ff22ac45791b30a9217ac0f7854d0aaa0ffe05393c4869b387c31a81050dea116c23c8e470152235408488c3115622bc004834d236632cc9e2438b8886001417782ad203e04141968e4b006641ec1c58187058604bc3c087e31c5e0e5c5e5438b856a15fc1568187065a001417782c30886) (ReplayFast.packedGroup 6 0x224c2af807721124ea423d8eb32276424a03bc05505fa42ac02d805120fa42a40028033032a015417e805b00a241f485488930aba0124a3088190fc635dc02e8031058638a4a52830f0676205422c8767213101568d580771ae635d402e8635000a016c019810503f600c4161907b084e0f54853839d119225d44aa864f0e7620640c9815d02b61a743f180bf1c5e4f347e88175246e0154289915b0b9a166c18a407780620fec03b81930b0a017431a805b00620014161809920f2012404b92130062027c2e48049260a001402d803300ba04140fd907301aa3e542d594a5018a03ec6a0409981e6026204fc0bf1f85025e2c28635006604140fd80f3013241e404b80bf0b923f0a04cc5850c6a00cc12c89790c9e1bc437688191046206c3c48098812f41c402483d700b216743d38769012e031a03bc58500ba18d4002805b006604140fd8031058601dc2e4809f02520fdc83c8623025e05b43c0931b20e104a6196803100ba04a404f85850c6a014483c862302db001402d803300ba041419682c3230a04bc18787831c5244b47ca8913094d04a61fd842a81ab0f64050915c813f01744ba800480ef01740028975000a016c019805d020a0b0c09787810fc638bc1b5805104f23f0a02dc05d00620cb400282fd00b6399c71f80771c320db471787e9104225e41fd8e4a80ef0cb402d803105de0bf417d807707f606f203bc193017d016e01883fb05fa0cb403b8e410b0a0174686800505860cc471889791032208c40f881b0f12227402d40778586001403b805d0c6a1bd408f8031065a027c0c9819907f60354723411f8076096206ac0bf1c1e07bc43584551c89027e03b805d000a25d48d586f50b0a0174018832d000a0bbc16188c31c1e0f1c21d4077800a0174018832d05fa46ac7268587013e064c0cc8e61017e386c2358cc11032207489e91b3261601da05fc04917a5027e7268587020a0b0c5ad407788aa395202ec2ef05fa0004018832d000a0b0c02e870d00ee027c1fd80012036400c37b8de6813f161404f9033017e403204fc03b0b0a0fb440f889d01aa1f2c04f40d5807616141f6881f113a12aa05fc46f02d901de81c900f1c4640d42bf80330332508481683fb203e11a405f405d85de00c402e807707f6407a03bc05d05de0bf40008031065a00142c2807707f64c1480e90030c461bd406a842b023e405423085c70bd622540248893113a0cec2b091a3039a076426593c7202d047e1fd9003078e3ed413485c92c36225444e91a3202e02a441b40d585de0bf4000805d00620fec80186f5203a188c06a8461202a0f1c054804911263ed42af8269137e031c2938bd481ab327c64d95232bd101de02e807705de00c41fd901880ef0bbc02e803100ee0fec801407785de0cb4018805d00ee0fec70f407785de0bf400086f5000a0cb402e80d500a3014403b40d58002407421886230d460ad4a9188612bd250ec65b40778062450202ec2ef05fa0004018832d000a017406a807712f2207c42f90391c4640bc351816109bd035600282ef05fa000402e86ff007600c416180d5020e18cc5ad8259023e064c80783ad08aa409c22e8bc6823f000431981070dfe00ec5ad825903261bd4806846b0c46326c07fc01d0189035602e82ef00620cb403b90391c4640b44648c951032117441290270252224c2b0934c80ef11ac64a405d85de0bf400080050dfe00ec01882c312f22064411881f108e1e2444e807700b9027e311849e80ef041cacc81d1109a45da02ec00505de0bf40008979103220941f2832d085610c4018805d2072388c816812900ee409c4e3845d1f0e09045bb4077896e009c41b405d800a0bbc17e800107ca0cb4218842b007600c417d805d201a3874803846b0c4613142a88cc91f0601bc225405d92f220748d9881f113a00ec16186f523fe1a6c23582c30dea1ae4316855308462844134861900ba188c815405d898a2a048e78fb7022e047c684403186620b0c177800508b6017403b809f05fa1bfc018832d01aa03fc0b6803b0dea330440f889d0d72154c50891a307ca188c218842b206605e4815416d8dea330440f886f0332147207fc33105860014196805d00ee027c17e86ff0062035401d82ef201a03fc2a9863302da188c396416da00e0f94805843102f210aa07fc2ef06620b0c002832d00ba01dc04f82fd0dfe00c406a8e1d08b64034660881f113a2064423803b07ca0fac98c900b201210ac31185511f0611d40bc89c7200e12fc2b640d588b6330440f889d10461e2440c881b01e6016e31a86b90dda4bbc39d87e312ee1a144aa814912ea0774717817507760f5404c8e3d265a016c0b683730f1612f499a409992ea25540ee87e31c5e05d44bb8635020a07ec01d83d511b2016c1b985c90f560154159859b0899015602a80990eb5016e34283b7029204140fd803b07aa1ffc40187fd0fe622ec0e48881283a537c06a859b0c36171413b86028063116c17e809f0dfe001466088190fc601dc17780ff201e38bc1b5803104f23f42018c2c305fa0bbc002832d013e0f9403b80ff201e25d41ea803b08b61bfc66088191aea35cc71f81050fc638bc17d8d5303ba056c40f889d0c6a1ae4977873b104625dc85393cd0d0a05d40fd84a30b5a279c8ad805b006103fe22d805d05fa027c37f80051982)) (q (ReplayFast.packedGroup 6 0x2bc73880631d7a01ac0c3815d08b63b2c0318ebd1d8e11cc76085c7032e000c379806b13ba335475f419780c64bf475e41878476023c741415d80c63af4022882f00c63af402288691d8a3b2c31180631d7a01140578e710b123afc2ce815d0b721a8c88e800282bb16741eb8ecb0c4602bc738858900c63af4441888723660574748826702da4cd4313846d1d823b1c98b84ff2b06000a0aec0631d7a01140359484815f068c031cec91d96188c23580af1b9a05740318587032e39c4a31881d236605b40c34197815e37340ae806b23c1061e1768e9082bb3a0c764859f15ce02bc6e6815d20b6509c19680031d561a9411f8da482bb3a0c7658e711d92032e2358196815f00dc765918b015e39c440d912d1d923b2ca0280d500063aac3528249188902be01b80731d96161c1028ec9048a02bc1338e91030e518440c8823103620943bb912d01963b140ae8ebf10563a0c0cbc62316e1032e764818728c2206c896820500e60914aca82c31d9602bc1338e91006e01ac26b80cb1d060a0440b829b0c3212a42a386eb0d36196434380028197518440d912d103207d42c383d516e2167c06584910bba19520c3cecb015e099c7488ec90b0e11942f38ec11306271463f8e82815f08140398245015e3b2a0b6c26726ed01ae765816d08b61184235846d1d823af476380f909fe4c5c6e68ec3000616140358e831d92188c2cf89cd048216ec13a8883138a1514748406ba60a05b4765846b1d7a1184760845b08da3b1c27f8ec3262e000c2c2801b0152012c70388b7109603e46e6801d130646ac0358e911ce2262c13380350616158c1088bb10f66178c44e959882db061c07c8dcd1ce200d40778ecb1d92091431181c31b763a0c75f863704ce05b20c3c18701f246ac75e8c591d96161c6e6801d01de012476484310856188c4d3899b08f63a0c98491f501aa000c2728eab0d4a33da0c3c0f9030d06562ca9424830f061c00e8ecb1d92188c8d5824516dd061e75e80ef1d963b2431180f91b9a31644d3855108f63a0cb088ebf13be091412480d51d5505e67418ebf02db20ac748415d880a4d2c26c93a082b74c141c0412f85b20b1416d8e6c82531c4437e411f8e7a2b2c1478ad9023e2b742f28629113e04a41d4919b15c60d7c3918b0f110a2b92094cacb023e1cf456c85e50c52228445892d50a16419426b8a3b0e021c640948b0f29862be2094c3571b5d047e2db8af9038a2c3a082c01d161a2c3c56585b714760d5c3a08af103ca027440788bb2bf22c2c08f86b10e3e30dc0828109803a2c3428a81091621047e51d8acb06ae007458685b70e82027440788bb2bf22c2c0f284d725a2145457c869316222c1c2fe8c370213179456c410589c22be206ac005042902fe379854a813f209ca24400d85d6003204bc47109fd01de3ef8e8080bb018c07c91e880b7057c392405580aa09ac1328e9a80ab39e41348e6a80a3234cad34031800a0862008c6451209003e82d800580ba01dc31a8055000a016c01980310586025c2c286f500a2041404f811f001e04243308193115602fc3f188471fb238bc1ca862307f2170c89a89bf0152516c275916f1fad003e37a85850c6a09a41b685c91c5e003c3f2888f11561f242f6865b04ae16b40088790813f0354002805d00aa01dc04b86f50b0a027c46f41058dea16140cc810881ab015403b80970dea017431a80050586047a04fc05100aa01741b5836d04f23f6a04bd1ab00ee017400280970626017403b863500aa0014161811f073225d204bc00500ee017404f8e2f0fc60bf46dc805500b600c41618096813f015402e836b06da09e47ee4097809218d401981050f0222ac0978661032606641d680bf21863f74ae283bc80ef012417e807700aa016c002805d020a07ec01882ef013e43841ec809707f6432c22e80d5032602fc7fc836d014204a44e4837c825300cc5a98a7900f21d6c1f440d585fa01dc01883fb2196027c870845d000a017408282c31289025e17e807700aa001402e810500620b0c8788199012e11a44a2409f81520124018889308b2157cae2852308ad01de028807700aa016c002805d020a00c417782fd058632fc6dc80c5032623e404f8b5b1fbd027e134836d13fa295403f8b1880ef00c41fd82fd1b7203bc002805b006600c4094804900ee4c14864889301f61574311899b1f5252940378d4114d6264203bc2fd1b72001402e8105058601dc0c98b5a80ef0b0c002805d020a015417e8db901aa016c01880bf00ee11647f9809f21b501de0948077009200c444980fb0aba4c149cc95451a8257142658dff083a0d641a441299126084c2ae82fd065a007401882ef260a10ac42495230e1a10e419d89c9003e52948e982791845035623786ce813f23c48c681fc80ef00c417e8077013e0fec85f409f80a20cb42188077000a016c0b0809f00aa00c417782fd14b20ec405f8cbf04f248e454e409f80ee00c417e809787f6432a03bc00500b6017408282fd05860f9403b90ed02c236e45a7407785fa0014018805d00b601541618587006604145ad8b4f07da064c0cc8161103243a489e8049017e3fbc0fe95c521ad015602d800500ba041417e82c300aa42ac028907d0b0e01dc4ad909e80ef014402a82fd215641f4235805505fa42a4028907d00b600c4a308819104a) (q (ReplayFast.packedGroup 6 0x26c400e809f243a20343e8814704e2093c1398205101e22ec0f0954301ea0a5ca6187350e8a16dc09b83d301fa1c7c2fb86ab051a1944385419f87861cd43a2801d15322a0466595f9186e33142fe95f31979051e2f394c6826f135c09b8146816b03e41e194c30e6a02d405d809f1362078490e88130f3e067c26b84e1055e2a9c09b8aac855f138426b921d101a1f4440788bb0f1e07841578cef19f648bc2f284cf04e633d41239299186e17f467042af8e8a16dcafc8146833f07c405c848701fa142c6bf81a101ea05c40de414789ae13844a58cf10e3e17941e941178212027400e806b078613445558c0103ca0d44a61814719ee203c42a819f022e332405d81990a3e483c243872709ae138467692cd094a296c2398500822f00740cf8cf907462aac1a881e5028e20343e888130f3e203c3f980df03e2530c67b868f0d8a57ac1388cf31852093c1578b0d243202cc05b81850a461044393872b037a1414270828d116e045c1248158855f0e8c0f2851303420f8c1e4817118be1b241c282a1055e534c624419f803a530c67b8743078649247fe85211992027c2978cf28213027403583c309a20a5c0848351151d0426084855b033e0794547419f803a561440888a5151e067c65085fd060e49245bc8cb11b421794abe419fab0a20343e8880f0f1e0f0c6548ca10bfa067c9178307249202ec65889b10bca09cc1238c36860f124c64a419f89ae04c4ab04147878a0f2c1d08cf91ffa2c32084c01d195a4adc1fe8615233a1d140848069014e472c2ec8a8f128e203c42a819f0ea2051c57c951d2432115a0cfc01d1b425584274851521d617944c2414783e21d44098854309ae142c0cf8ca91826052c91e84c3187e19f425988f7060d042695b80df082604240f281e1028e28ea084c01d16f2368423d8caf01de04240f884d70a2a14fc658850b0746179456d83d282131d141e68811114a203c45d8d490e3e19fc340957d0bc226d44d9888c813b01ac5d18bcb003a2f843a28a5d1646027440888a510261e7c40788bb03ca0d4406f83c303e2530c5f185b72bf22f74af9811f09c20e2c5ed874b0a7e0d9c2fe850b02ae55f417d823f021226c40b881a084db07a409a80b702ba0ad4017415198c22c3c1368cfa80d701ac1c88b3302a208540a8839117da2e8c103801d18020e647fe8c0487330ea42f28f4080d705441c88bed15062b74093813b00d62e8a1c8c28f02a20e745e18391190e290c00e8c85181a3ff433a8c890cb217941b4906e87233034578813b288601ae1d3806a87030e44492415182a20e041cc839da98631aa1ccc35f0fad05465418151051e0e6426c8bf717fa1d6408f4399851e2e8c00e8c01073217942f38c0529fa2fe21ccc75904f60a3c599801d180216dc3a08359000a022c5f788d7043a380a0a8c4d117e231ac00e8c850e821a6c5418151176a320c341873516be16dc29683fd256e31f45e185fd092635c463a85e5249232220a8c0df07161a6c1b3815703e2047c27094ed0a7e06f43a5815122e607dc20781ab09ee00bc05c8530871703e427080fc8703321c1478c0286ff2e2c2038b80820b4ea402c9410813f530c00e80ef161a28ec5788b0f06aa1d0c0f28105160e101c3318b0b0d06052c4a3809f101e1e3c42a88bb245e130cafc805900664ea42db9410820b007458685fd0209047e27092d0820b124c0828b0329fa047c588407b9716292c03d8b5e86fb162491290fe804b2baca7e8024811703e40454375a2120a6a045cba125aa2e841e7821903aa074c01f808b05f6035a1b9d3050ef5062e982818a86df4c145ef436da60a0dba056d305015902ae98280aa869b4c146954349a60a256219dd305156d008e9828022865b4c14a8d4329a60a0dd218cd3051a2d0c569828db086274c143a4430ba60a272a183d3050dbd0bf698287a085f74c144db42efa60a265a176d30518610b6e9828838858b4c142e842b5a60a53720a3d305028d0ace98284f4855b4c1456f42aba60a352a153d305083509e6982873884ef4c14647426fa60a347212cd3050d79095e98289e484a74c142bc4249a60a43e2122d305138108fe982899084774c144914219a60a199a109d3050b4507f698284cc83f74c14b074151a60a05420fbd3052aa907be9828ffa83b74c14a2541d1a60a44120e6d30522c50726982915683874c1439b41bda60a076a0dad3050781068e98281a7026a06b4491419999e633e464284cf1619065e0938094830f2a640938c1a82f306043fa415d8616001418340b1a56e27142454095812a3b22057c4731b8102560c38ec7015e39c40ae8dcd1d9616240318ebd00d6188c236804b02f20fd4a0f826705863a4405880951d82064c2e381971116221c43891b30bd61bac37980030cf213b428b4197815e39c40ae8dcd02f20fd41228ecb04ce3a443118589232e129c0cb4179815e05741228ecb1ce2061c763846d0c4616243d887af236644b40b69197094e05e20cbcebf10563a0a0c3c187032e3b040318ebd00d6012c6e041979d96188c057815d048a373473880631d7a01ac2e3846111e6099c748804b2909061e03184771d7905760318ebd02ba11dc0cb80631d7a061c2108ebf1d96188c0ae845b232e222c239884312fe3b020cbc0631d7a01140578e7100d608ec61c8e82830f) (ReplayFast.packedGroup 6 0x11cc23b800b281902c603291ab1d59019675c80650c463ada032c0b11d1e0f940328eb6816302c47378195016239bc01e858f1d7211ac2e487331d6d02c610c8dcb1d720f9475b80f923c202c210cc2191d7209a47554219843211ac75c42199d6e1604a30881d23664ddc75c40b19d5a3a040658e6f08d60194a128e8f0b26000c75586f504d2333a032ceb904563ab423586230afa029c7158e8104ca03e444991c1255a157c2c98193287a000c0c1821900ca3aac0d780b10dea3ad423c93dd230213ac28d42659b962a842a8422b9d5a11ac311857d1cde032ca318e81103a46cc0b68e8f13063ac418f933880173ae422d8eb108f2002c75784210455002e31185c708fa0994414887500162c2421e4265907e126a0cac2651d55011675c804507f6372c75b86231cde012c0ca822b1d5d06564b18dbb04ce03bca428e8e808b3ae475b8045084203e475781951cde52142698e8f1d62099c31343338ca20fec75b8eab05ba0c3437a8c2d0ae2188c614431f84d63aaa048c5cf048e099c2308090848b04ec0014227844e4fb2037c5ab00de0912189c3fb061a06c49484307835602dc05988b7047d09f60ba825104f90bb60ee834f29f108ae20f80fc831f49fc1154029819e087c01492ce831b179441841298e7a063445d81290d56233c38f957e831b1cf445188cd0319055620c955102aa063a157c589130e1bcc6234243806a568a106c039130e1ed43c387ad108e0bac106916f0a2245da101c0a72559056e179833b162d0466179864504860f3c147811906ba499c12183cf05e61d34322815b0406007c07c895d0861056e1578243079e0a3c08c831b063a0bcc93c857b0abe056c16dc0f90e0a09e2157c243079e0a3c08c831b063a0d741799279003a191437582af0abe056c591837b17c22f8c2db82ed01c20b6c95d87131dea54d474c8e7708d6518c8da894e85db0bcc12182af079e0a3c3a6801d0c2e03d401142af84860f3c147811906ba5162101c20311ea0384011411985e61914a40811906ca0ab40ad424385e6090c1b4427981de01441f0827326ba015c257427388a60c7c2e0425b88a612ba121c2f30c8a19ac35b8747040609cc18d82970486037cb0a828d0dba557c12d4273857a0464013831284e31324176424d93563ca2121c27509a2183a05ac107016903ce079948a847b03cc976422b81e61e92113c0f30ed90786079887a83a3092411941bf86320d9a0cfc0230ac5063e17d932882a3107c92c4061806a08e487f405f80c2017c115414f880e33120a3c82d283d045e2c687f8822b0c441638226811b03e400d801d066202ec05b80b3022a023445b876307ba1ca4a1c86ad153e0d4c2f38e00811b045405d8331028e1814700808d0fae0a3c52989db04d208f2046c117011a179c36d4147822a0f7a0a1c39b176230742f48c2e822b02ec0f4801b028e04540a78249120e060c07a83310286224c10a856102ba0dbc1148b1a8287050c34b414f816602dc07a8181065e08fc136814f066504560a38331016e03d400d81e9280a1a5c0a18181065e08fc08a81c9029e0c0c1994143817607a400e8193049201bc0c1818503561114121814315764b546264147816e02ec07a801b02a201bc0a3911d0855054605980b703d209e40c0832f0aba16ac0e4842b22f21c1a0a3c0bb03d20cc4124806f0356241c21591ab061a530c96a818e826f4aec16d4117803a2a1400e8351067229ca084d3310969041639884f9091902d601c916b0421027e11d8416810709d4035407b80f62fdc531808317e20d445994083838a020a03dc07b17e2020c0e28bf680f72fdc0358a0714c6078c03d83c5101a22c440988090106139c05a8add013e101c5fd84951a1614f45fc851f094a31cc5ff84f11809027e0358a0714c6078c03d83c510261e7c40583b3013d02d604184e70ea207b47fe892b12364ee46028bf917fe1994600409f94c62ff40a585350106139c0358a0703c633a46858add0a1606fc3b6817717fe147c5fc8499092a30044f68bfa813b13cc299408380d6281c04181e314c5020e5318b330106300c04e809f17fa01ac503807f177a528c3c58863016a2fec770824d17e102d60418ee117e24b540358a07092a11f45fc94fd24de147c6028add244e2ffa04fcee117e246945fb409d94c6300c1ab8b32810701ac14d407b97460e8c1d08c051ffa2b72035c09f16d601ac04f8a4b03ca00745c78745166602741d983c329862e4439a9585101e202c408878f10aa22ec452807b2bf22e2c1bf811f0bfa1d2c5ce957c80f7530c39a8b91149600745c78939127a03bc2d685b3016a2e2c03d88e30a6a052ca7292cd0d0618cc917816900b2041c0198083020a1dc42fe88470f5621ec36884ac816b03e4a6181f101be13841c5848708620d9c4f081570379027e04e806b09a2042408b87450786530c39a80b50a2a3ff46cf852109c2027c28583a1243a49b44078177117633d4554890119d502d61e194c30e6a03e40f8801d016a03d414b8147026e02cc05b81510b6e41b41b38369000a35fc0de81810452380a0a8caad199633ec0f284930d8a338467a92b72432061429181d10e4e141209bc01d028e0f0c14b94c30e8a027c4d881e1243a203c40688bb0fa222c4138824f033e14bc09b8151279e33d209bc0f90786))))) (q (q (q (ReplayFast.packedGroup 6 0x2ac147801f01c232ea055c0f9051e007c07080ab015a1c14106828f003e038405580ad17ea07648ce805503ae517c07441d9841a1cc40ec92b916a20e5c7fe8b7283b308345fa8055051e007c07080ab015a0f440ec80e987c203bc0288ce701d209cca64805718ba3c1a106c28f003e038405580ad2b1e2daa0ecd24b08ee483a074c3e101de03a20ebc0bb2496339c13c40e980a2339c9ae40ada6e2169424740ab81f2006c1ac828f003e4b543e38307015a1c149b880ab01d211d428440ad966e075ca64809481570f441e7832103ee08fc1ba834c80bb1f0c140829700ba1a5c190832306360f441e780ab015a335a0e7c01b23c6029c0d381ad132600bc4eb82830391067e8a58236832b2b4c0e3418b811608da0bfc09514260b7c1648f1e82b303e48f0414385760a0468d413d820a0a9a09bc0e71de9046e01e8d92821300ec01c949e81bb53ec09d8094818f1d0c39f8d028183044417892b28147141c92d408598d2125450b407180e2288c51284cf13dd01c624a8af71946133c65340458096011404280a32a5201940388d31241a1574a5292d503b252143b2407180e2012c0519485008a0bbc0e781eb0ec901c6051808507f60114025911d262201c42ae8715018206b40ae86af274d03060de92bb034e0302051c0f900ca0214025911d008a02cc07d80f500360fec0ca931100e205fc01780a3047e037495d8907018351a40ae40a381f2012c0328045010a02cc00d860d25aa35fa042c3fb008a012c41a911d00e20c4c41a8065010a56f2048c2b90c9a0af2042c0f900ca011405980fb00360fec025911d0e1a01c418681a7026a0dcc12486690c1a4b545c988c50da501161fd804b010a030402284252305021607c8045810a012c88e8044810b012c5e980c501f203ec925806509ce4b542a1872b223a03d407d832d003a37e43858c2280e30194063924b00960654988855f137e01140388085027a1b0c87e4085a52236640ac4071a49601949888561018e157c4df804513721144038929102b101c64dc8d310ac607b409b404582760194063807100964c442af89bf249606543868bd3010a4b5414c8da7008a11b42739607031502166b68d2d175901c69888561021212ec2639373023608fa032c0c7012214e429d924b09ce14c4025821922f245ec88e83fb032a157c4df804b0ae2548c13184890dba0194060830b0146050c0a38a0b0109019613186dd10c2548c2af89bf01ea0194186815d02860bf4a3481f700e21a22032d52301ea051c07782630dba2f4c032827b070e025427e87170e26062c66185c080cb2f4c1b4836516b2019419087051759051e161819f05b902460d880c722f2157c4df857b22f6012c88e83fb24960654273884f1ffa051c0488039006637a46f98df10bea37aa0a3c003012a051c37a820d01ce3332106c6f50c46083473a8dd104ce3b6a106c4611999051e7728e791dea376476e82e7028d02464df804b012208348708f6d2156399c87990d305ca051e0a3913a841b062c10680e708c2188c7ad90cd04ce3952106c20d21be3dac868826b05ca11f410887ad104a451c9fa8d45102e3ec2106c623041a08ac1328f5b219a099e135896284cb171c23e8f5104d60b943b5422b9caa11f4727420d8c46126c41d883d104a224411593a91caa08346fa422ba19a3d44106c26b2671062e84990a921123904230847d0c46211489d4091832626fc048822b03161b1c10682c305d62afcb03420d8d8e319431983db22ee1e043c28787228e1ecc4598317041a07d48b682110f5616c42e0420d957e2684693418b83160832115d4850106504a106cd111c7e3d04853824722d9062e17491770f0220940c58f591ed237cc89d8f4e83170ba48bb87850f66219c8b68ff5048e3862048c20d290a02447af909703163fa44168866812308ac31182650dea422c71b8f3901223f22132ca3319f2333424a8d1919c508ae07390950dea3332106c0ef003a1114106822b0c46039c84a8f5d0dea09ac5ec422b8456422ca1b908084571bd45f48cd904d611847a9420d9ebe425c86790e31a9a39620c5d0d5219e438c89d8e5882b3306c61084931851031e1068523018d050e186815d056a0c7416040c7818a012c10689c9041a0fec025911d04324e6407d801d17a6492c0ca823f018e0924270852102b20c8419283091312466c6f0814309f9031e10680fb22f603d40da823f003a012c5e991790aca44741fd924b2b8a031caa284fb031210042708ab50a7214843988c2323360194391818b0692563c3828952843304e408794f1021a08fa106c20d030a012c0ca93110ac2159410c807701861abc46e922b014606e45f381b48433061407a80fb016606d48858a950a0508360259589018a031caa2945f01ea03ec0528c4b11ba192c0da4045a1563d048538e3f048e428c0228094832b107c92540b185ca0b9c00140af84ce2a4a047c49719c501de02580ae80cb036c13d40459e82083484b400b80ca3ab475c800b08b611b475a93170666000a005c0b11cde3adc75c857d0c46019475681950abe1644001804508e611dc0058eb11d6a171c37985eb112244b403b88171d1e02446e580f9011d01de0588eb71d7215f43118e8100ee129a022c0651d5a012c3878065008a3ab20cac0651d5a4c440328ead1d6e) (ReplayFast.packedGroup 6 0x50c11380cf00f5023600988891a76321203ec01300fa2224642407d97c2249c7fe8b8f00fa30a41038013053633e46fb83a92bd61f4c3e08029002628bc555834500fe092c10e8bb90ab20aea03ecffd00fa00148cd407d802625946fb8b8f145e01f46f9807f155501f65c7820900264de46fb82c3053600a40c98a2f139e27448cd8723155604d4624807f028237641f08cf3071a4ebc1408e591ca63814083843704424dea009c01317c201f40468b8e80fb086400981e9195a03e40cc806b04ea006c7fe92d51bee2e3c03e80e104ca08d406a919a80fb004c7fe8cf904321d6490c8cf30d9a32b407c8b8f038a33dc8d28ced0d061cec83284d725aa142c0cc8df7005201ac1dc8cdf0c0210d4432867101e6317c12081a91ca5004e00981871909004eaf8812509ae031c6428aab161a0774656819900d60ee44e789d125aa13840e2850b19da33dc0a58683028a30a45c78be12a8a078c917816900fa01e4091820118be09440ba8395242a063c3cd879701a621543fd8013259a48d44288371095908065f08b8f00d609d4154919b189208b4002821f04b603d41278cbb2b02180466f41e38f161e343f78799242a317c15495371891051665681c519ee4b542858aab05da1e343cc891d17c1049606389c31909031e55580c719da32b40cc94c319ee03e413f83fd0139031e5868cad033213840f194c3080e1454285853119be33e41d28aab03ba33dc48488130f3e4b644058f8f101e1fcc0358601018e0f0c4e892652352093c10e820318be08041c088ff085208f40928144840733dc55586e70542534c6248d05282907ee07081f106d90686264832a833349245f08199155601ac67c89270fee46648328b0d19e6142c0ee83ad0d9a05dc0fd84e109ce33b467b814b0d061cec5c7895106ae337c07084fb034209a43cd41fb8406066605d819917c22aac64281e500d609d4586924919f20f2c40587fb24be317c0fd89c50a3e48820fdc19900d62f84586924919f2321455581e50796202c3fd925f279e317a0ccc0bb249206620f1c4e1090d068e0d1827500d60b5a0d1cee1032f1c8c6424187878608620b5c6911439053e42082bd0005047e15a8b1c81d304d409d40e58756065a04ec299085d00a664a8b7700520d141618a9901d231d40f2811f144e01fc0728cc9013a332c1b49385030e203c4068ffd252206ec45d88b1199a0e7c28584d7143102764dd84e713da36a404e8cbd1606333442e863881cb01fc24b8cbd080e331469c814b199603946d48b02823f03a463a8b7700520d141618a99003a530c0358cc919962a041b482750e8a239c0c3880f10163ff445d8885199a57e4621863f198a135c26d40e996ee00a41a28a990eb203a4513801d298601ac08f8cc919962a042ff8cc50c821d04afc8d97029622fc16087931ffa0bb458140e996ee00a41a28a9900fe078c0fd81c520ca540c5eb8ccb09ae33140748683245e2c0c3c98ffd117e52c4666402995322ddc0148c75052e0d4413a806b144e0a7c03f860b029e0fc4665414f83ca4e1440788130f1e1dfca518cc52a02101c0f68cbd16060344465402998362a645bb8029029e00741488a2700f63ff43918b0302d6310a0a7c74d15322ddc6648d3b0e46332c540814f18861d04513806b023e087c32088d68053306c0148cc905822f5c54c875903f6289ca61828f00d6047c6658a81034617fc66286411b2d07ee0e2814f81de332454c8b77199634a469c814e8053306c54c8b77003a0a44513807b00fe078c8cd950306620d646628029188503fe5b489f5092e2dba056d4950159024eac7826b1c05024617980fc80470f3c011408981120af409d80ff29fa02544ce8ad1134902265c792d523360d7400e81c5012649bc7fe829103d61d3c0488b3d05de02240fd8a8b16a60a8c5a441fb83d6466c29182b324de0a9a044c08903f50ace93780a905650a9e0e2924b054d0ace22b82b323850bbe1c78b2907262c62048c74f003a060c9bc86730c56549404842d9826a478a15cc40b088909fe0f28d65270905ae19f827e81d301fc1d3816b024e1df2044c2b901d20c52020c04107ce02240e3411182224aca16bc723053d0b466c58d54859337dc5f082c19bee2f942f18bd6857b16f406442b5915a2cb2153ccff127d06ce0f58185026a06ca13dcc33164109e61698e1c846b02dc05981ab046a380a0d1c35706862dfc5bd8b2f16920c141548b52826b33f40d8929104f609e400d81b1034e06b405980f925aa0da409a81a306ce0924aad4299808a10aa13dc6c1036206b42a14279836256f2119cd91046509ce8a38467087d00060008003012a0b44752400184e64034174800084e70b3c6de406588ee01920b6c58902d909962ae8264848709145d04027802e009a063c745018d075601e8242839707540e540e9803a03a2134c4d914b507e60fc869e83ff1d34321406d80da07fa133c5810e6503961a380e484cb15a420441cb83960ca2122c01f012508ae1b7815c8407007c8cd41cf850a098436c81c2830f2c0c09d81870015038e0539552804f009c05380e280c716444ae405f85be0b64031403f807e080c02f81ce8433020c14b420dab7218aa0ecc68d0ec5075e018843081d3182c304950481330b5c04c40ad8e260912055c1ed0a5606ca00fc0d51796)) (q (ReplayFast.packedGroup 6 0xdc85381951c7a3cfc01a80150242563c0238095005e11cc23b80bb211e428456c8713058609740a0932b1f9e1eb428880a104e500be01b81951c7a011454c81612135005679f90a701f603d40308095039200bc2e080570ebe04d400a402f8b1200dc0ca8e3d009603bc00d875d00a6085c01740619e7e162403085c100ce00dc0ca8e3d01de19ecad680591f3a20ac84240618b1200dc0ca8e3d01de021c3ae816100b2426c842841f1639011e79f8037032a013a01bc06920f201cc07790a708d600dc79f8c711f3a017434b812102264c9c0238e2906c210ac00f404781ea03ec18d8321174a08fc02381a70399017679f92eb00ba565201bc03720f211ac54c80d500c24124850815f0f8e025201bc069006e41e40398115214d01a607c8e3c806f00dc07c80691c7900de07c8e3d006e429a034c0730856020c9b8403780e601a483c8e3d01de421402c95b1006e042cac74037a0f211ac0778e3d00b21f64ad88037231620748d9881b107a207c44e88230f6e02e405d80bf21425714847847d093902fe05d907908d6142c23c89831f9e02fc79f85c1129e044c56c939b0276039205fc0d5280a085482490a905860d5c05f406980d2584208ac58708d638f40778f9d18e252fc79f810b8c0a03548244069a0f238f401b918b103620f423580ef0c91018601b846d15320354824815f012a0c0402690a9201a18d4165405d80ce170202bd0a71e7e00fc71e803500ba011c536858900ae205c4c1828101ce4bc41b5806100ce083c09987ad201a38443f1810b27024252030c55f0b86162471e803521fe0df43da86eb104222d483c87ed21421bcc09190a880af3cfc2c4803f1c7a00d402e8f9d01fa015c3e390a108da04540308b1f0f6a1ec441091b3116a41e4239908f1812471403483892109045679f85892092019c10781330f5a403488a87e30622088c08a827506d64bc202ec05d046d04ce79f8589014e011c01f89931c7a04840298035041e1eb488a813301de19ea099c03f0242029c023899323c606b40d3823b049242147ce93c304ea04cc14b4067814e3cfc1618139008e03a482482c705c24034854899303960be40a9823f23c61c747fe91f900ce0764343413985863cfc04a8ba505be0bac0e590492152191409c9483047d04e616f904905d642a410382c30271052e18d87c2827304e48fc82ad24f504e653680a702b60f3c09c866f04be0a7412c95e90d0d04e60ad83cf14da029c2c4827505023e7409c9317035e41e45e692ad08d655a49ed8e3d02961efc45a4139814e4284236813920f2554c2c88ffd27ad04e605383e528c6206488a813908f2472c1bb825906c6052e9e19085061e0adc1118cd300ae38f209cd37928fe55a471e830f1815048634b958f214e1704087c281066e049a086c20520922c9c0cf894c809f563c34b8121009e043408790a924b20bfc90581510b7e11cc3094121a14e41e423580e902270b0c993825d0b81043e71e80352b1e1a5c853810d26e220ac82c82751f9e170480682d5026a0504a2f87ad2932423a086c04f2b1e1a5c08684770e1e4514217855d021e529438a853b037904360ca90a7009e1ee4086842f24b21c3465a90a8821b06543dc8e3d210a016401a8697214e0cc4ac7804f0242135c17a80c10e1a42a480686f3026a00549c081390aea425408684d51622250c5578cf11156052c08981730335053637a8c2c827f00745d7412f85fe03a2068c13f01a21ecc2a9886c801705fc097800b05ca0b3c78e40d184d61bd4068414581f608fc45b825281d73284932806a80d301a406fc1352335027e270844a80d30a5c13a84d100d236a406f81ed034e08ec14b827509a207240d8832f028901a60f681a70476053414b809f00d203ac3af414d834e0a5c13a84d103da138c26581bd01bf1b841b4829701be2c9c14f4145a4b60a7a085c10b12c1050e02784770fda06c42af853102ca4b440fd9383002a1c9c69a8188807f03e401f4127814e049a0a0c5890421049e53682971c2a0f440e1412586360f3c1e885a88247175c9bf82ad03fa03f2084cb2900fe298206ed15501b903ce0ea821081bb4bbc1bc854a80070374079800305ce370a079c2e505d237d206ec09510fe0bac6f240d38276053a01cc039015d03462c489ae819f006c025817880ab015404a40cd81521102063c1091ce50236adf82b080fb0d64115407b80f61d4c8cf807d00261264014407d838a288203dcd3b00f6071457c407b87862a0c03d8127038a304a03dc13b00f60f0c541809500fa2c445ca8c2c80fb02544b680e507522b6203dd4fd22fd004e03e8b0d002630a455580dd074e2f82009c0cd019e33b40a6808d19ee2e3c1a08685076e01ec67c873b0586004c517807d161a077c4e78aab00fe13642ab88db018e528c2ce85b518be1e2c3f7885310c64a6c26082a128061b8c3658cf303c2172c91340cf9556004c4448c8520ca2e3c0098a2f00fe023467b80cd068201ec67c873b00fa2c340ef84d709c236848b340cd802631244448196818f05d41da835700fe1cec0ef868302961364a5188db177a2a8c113878b0b6216d432980cd01a21fec11e89110b9a497203dc08d19ee2e3c5558357034631240a483b700262e3c4448c85145e01fc03e8b0d03be53f4b0c9065005233cc26b8bb902ee) (ReplayFast.packedGroup 6 0xb0c17b8e41000a389c00686a50012003431180951c623164235864f0a9e117a004cda3000f001c004800f06b600cc016800d1c7e188c2c182050096521453680e3006a01dc16c845b08ee0fc40c98e35012a38ec2e380392b1e0a040934039855e39042c893151c6e45b416182d3285e3872007c033005a003400380091c7e188c1028be10096521453680e300ee0b64021845b08ee38d404a958f1c76171c1578e41001e50f401281228067003471f8623040a1a5c5c780fd000e002401680e300ca4a42016c01d001a38fc3118be1003a003471f8623040a00b40218032805b00741028697171d002671f8e31007a001c00682050c46032c235918b1bf6208c40d881d05021edc89691b30012504c2e1802d0dd6010c34b8e27188a56842b9869b05861a1c72040099c6200f400680cb1bf611ac31180070696170c40b4007801a081470680071c6200f471f83e10c461724235834a800f38fc706800d0b0608143118d9d0b92013c2f78053111e226489e87b7000e002434b803b05ea010401c809480771644006803b1c6610bc31383f31c6900ee006858326e2416413a8e1d227200ec10882d30129002600685830c4617bc44c87b7249a06dc0258e33012a054401d4007801a38342e48623040a36740278e41000e00fc9b64007801a160c70682051b3a188c02780530b9217bc4478891225a390400480570b3a38cc3f186971c5241641878e1d008e001c0574057801a188c2dc40098b0617242f788990f6e21cc04a86a51c4e030401f8e1d0e4202bc31a85b1001207e2029c00d0b0617242f78891225a0814ac784a71bf5013e70685c9001a160c10281f508b611b42308e3b1c6a025c98b80451c6e390471c83db0c661a8c1058e27009e563c3f88dfa809f39040068583009e0c3c18d8e1d05aa037440a404f801a38fc10283e11c1a1724029804f1c61014e01e846b04cd013e8d587c307c238fc006862317c20efc6a140478096390416182d505d6387404a81352231010e0878d9c8083065401f8e4105ea018c13c8094807f0b0c0ca82eb05aa02540888e1c807704bc07e40378c32022201acffd24e600749404033ab1e2e3a017c4c90b4d0056147801480433c149d14015852a007a006c00d214d003e0c180aa801b008400a800f032a41e40178f3f001a11ac2e0803f021a0252010c08b001d005600a8041001d00560078015005e3cfc007819520f2017c993846b214d003e853802f001e00cc006804b0042170414f9485124e038a010c00f001a01dc01780212b1e00cc5c7800d006a125c13d829a806b00344f94021801e00bc79f8589006638f401a800d00422e3c8a58fcf0b82172487f87ad227a451c029875d0932125c01d4021809e02540178f3f02421a5c0078589006638f401a800d22963f3c01b82110f5a44f48a380210086116c073846d008a0704850909b0326025c0b080b52129010e006803b9e5a00ea01bc095005e3cfc1618ba505d60c6c46890a91bba4f5a010c00d08f6008484788a708fa09d49b89084804311cc0e080450d29003e0178f3f0b1238f483c846b116a017440c8823103a1a5c090958f227a20943db91b32736044c01b8fcf0b9205b4029800f092e010a007c02f20f2563c34b8047210a100c2cc804f174a003c18d93a72152008451b404f805e013c79f4047805e563c34b8f3f20b2011a029c05904aa16ac8424043801a010c82c842b13fd010e01780e9174900de017907908d60174ac78033001a452a019c02f1e7e38f401a8619214e1624019907908d622d402e881d0242563c8d9834b26ee170c40b8fce80670034853803300a600dc49a804280a700dc8538619005e3cfc71e80351f9e17042e480af11e6011e0278ba48087003470880e2806f00bc85380370b8229b46a14037801a429c0198037007701dc8474037805e3cfc85385890c3238f42e391c511e6223c34b958f029641647e7817d210900ce03b80e6805f46ac853907908d60034015800f280a42a2007c09522fa208c3c483e5001a35bc0078e3d006e00cc01d9049005e057c0818101025602040c981df01e2031406694d9031d00ce1718033209100ee01b83e5006638f201bd17d10461edc2c5803b1e7e0bac9498121041d003e007801581164122007c095001e0b8c198819520f245f440e91b30076429c850819520f200341f586f30aa600b430c8998801f003c1988095032a41e40068f3f2526429c08685c0801f065483c8095125e4034198800d001e425408e80290a4a0564a9e84b8801f005471e819520f2429c2358037001e412201bc037002a38f40ca907922fa207c44e88230f12206488a803b0086041c319800d05c603b44008163062e426c1a181591f3a1684b1d9084806f16148534015820e005483c803300b64122019d0a720f20264152900c805f057c0764015a14e0fec0178033020e18cc171815f025a1e1c45988d50135003601b81951c7a005422d804b214e039c23690a1008a025c88e9095215216140238095001a00c482486a70f390036023809500a600dc853804b002a116c23690a1223a42a42c280e7012e42540ca8e3d1e7e22f4090800c808f005422d8037008a429c23690a10036011a029c01508b600dc022909b032a429c23690a11c7a006c0b08095008f14540a1402f8062412200ac0372356))) (q (q (ReplayFast.packedGroup 6 0x2e3a046c03517c100ee01a803a811300d42064083806a23b2037c03500dd018e01a806280fb00d44244015806a005203bc03518c501ce8328052809f00d40274053806a014a016c08f005901c670186f500cf35546c282d0806b00d419e91c124de519a032c2ab00f900de044828c806b28f4832803700ca0274b13803500ee2d9a01ac037006a2c9c06a8065013a02e4b1387550c56551c1ad8935024e019c03887051c0602345e3407180e617c2033d62703724a4496a80a300ce01c457a4065806e020c0324067800e1ee40bd8066810700dc04f406583721d54b138277042655140419290806f1d54b13926f0c56181c01b806518dd00de05d875506b62c9c49a812724de589c06a81b9017200d4215813f006e1aa4059811e806f0e0c6b081d309aa13a41af80370e0a2f2a05dc755126a49bc032820c817302e49378045037502e602b847725aa28f205bc007048e003204fc069013e027205ac2590d0d026e593809a810b091c7d2407180e2021204cc0b50e8e026205ac03500f502ce0c5958e815f0d5413f40a184e2070a036c06d26e1020e0418414807700ec009409ba0ca014a04cc13f00a5025e7fe805681130c64137408182360754063403b81120204249803a811b3394046824701cd02560168d3919e1002600482d880f7002403d4089801205aa043c00901fd01c60048070810b0024042408380120552040c009143901de004828a80e70024193402b801200aa037c009177101ae0048bcc80d30024357406780122a2a032c00901ad018e00489f680c30024537405f8012275202ec00913f1016e0048ab08037006c0c040598012030a02bc0090189014e004829e809f002414d404d801227aa023c00911d5010e0048a0c80830024501403f8012281201ec009142900ee0048a1e807300245144033801227c2017c00913f500b60048a3280430024518401f801228b200ec0091455005651a80098042530c10c801b002a3ff400f845b00124b541479065234a148c05b80b301aa06ac0228307028a339c1b28033003a194401682db16450076004828f0036005405980b7028a03d400f845b003a09b415c80db20aa01ac00982c909262ea46c1401f802a02ec01440158042530c00f8015249203e40f8954501ea0cb400480d50a2a01143a58597085600bc15f8231288e070a017c0f924921454022842b01ea07c4270800901aa339c3a5802f051e336c97882632a461b5c0a3807d05b62eb2017c521249214543a5801d052e2d9415d8c23004e19b401781ce803f03e400a92492a8a145402285211b3e1d2c00481190d7e1c0c00f828f037e0d9c48182bb01ee384a00fc0152492367c381851500121afc32880f92a8a03d402280d50e960a5c126801f234a10ac1fe821318de32ec0168b91003a2e3c3a080090662032426e8b8a805b03e4004801f08560ff4198801d0e0a380c01c8be0802b002407c8219003e530c8d29065051e4b54198801d01aa1f1c0328ce7002a0d64019802d0ca23644215822f07fa0b6c5f08b231c0600e631280c917c613745ee402d80120d6467384d7051e057409282db005900ce004828f28262d14093402d851e00745f08b2301922f8cae392c5176d005610c800925aa03e483280650f8e007ca6181f10cea0d9405680d301ea002406a80f9002a380c382958f04d60cec6aa81a50299008600e8013004200cc05d8cb1005a2f2c0048af9006600e494c801f004210cc19895872ade202c7c787fb00d603ac65080d904fa093c9e78c5680732be4004801f004210cc01c803b14fe2a44ac386e4807710cc0ee86e918d500e62f28bca8067008400e8039109207c4004801f0052124c0198131123e32840708611020a310412b4033807a00cc0f884e90076486429181850e4e141407a84b1036900ee014802d0042002400f95870076144c57c403d805a00cc2089587090e142c0108009003e00ee21980090662007492b871b1b4230da019c02d0e8a0ecc01081f100120cc4019803d007600fc54c8c99192607944a386cd0bfa202c4068c3703c222c4acb83a3031a23bc285869d123e327201fc021006600f401680090662124c5468ca303ca1b145e4403d994e124c64f403b8042007442440338042007401c8849006500e60108cb08067008401c8033005100e6222861101c207c43a88b79123e18840d5813c806700cc2868caa8067002400f84450c220384016802103e20cc40198039016e01bc15d82968073002400f958715f610cc92a403383260e94267864715fe2db438d83d2805b002400f8c6a8043002400f8ffd0e9614549248d9f0a4200b407081fb0c22011422281050342070c162816f15e6008463381370c463b5c22e8ee4804300b40f885212492002422285150e9603846cf8611020a084ca5a81db02e23ff40d081c302de2bcc07c861526e20b14022816703f6143c26b833101de561cac2880f10261e3c3cf819d160628e409b808d0d6605a431181d5048e05240108e88805b492465084930051003ea1e85d3151100264cf806a800f001c6f291ab000e379406a8e3f1c6211ac0048e1d000e3794713800f27f649e404a892f1c81003e7138e3f1c6211ac00680091c3a001c6f282c3001e0c0472086350891003e00480071bca50140ae4009800e379402680071bca08540038de51c7e) (ReplayFast.packedGroup 6 0x9c011c0610045009e016802b004e00bc0228028805f014c0218359004e0074030815d00d2025c119402b80a600d401582c301d2008a015c02d005600a40218053079e009c00e8bf500ae01a4067815c8057014c1e883cf009e009c045820500360a1c1448bf500ae01a400f802300c6010c04b80cf06b210b402d808300f900a604582051c0600bc2359326804f00741028053004e2fd4005402780a6116c0458bf500520024011804306b200b45e59327004d008e00e8023048e2942014c0a320c9009e4d1802e80470074045800705ca0b346e4401d804e191400e8022804f00740158111003a010c05880330011008e01589050132499a00ec02b0116028c04880530056081401b82f106b20d7c027801f2626017c004802d0146022c102802700ce00a4011856b10e600745f581170d46395a01bc02b0146026a013c04b1c16548c0138058805700ac004802d8036022c10280928057013c045807b005a010c02983cf07a20024019803700560be425082891b0d00ae02182e5016200ac0144037805a010c004803305ca01ec18d80e9005100ce04580b68053022c1028028805b081403d804f05860bcc178805307860f3c1e88359001200b41438289003e018a017c02f04720212017c08b1af500a60148247123100b604582051a8e03cc3d98807113a0204ac78e030046019c1d7836b262638b4068854b2b32343a004c053005a013c0049064805b003c58e40299cee3a1c11c8dd6804701c4ac740218012013a00ac0b11a9d002602984e709c2002400a401d821200fa00ac08d01922f8c5ee80411a722c8a004c009001b0034029401387a2008a006c02d009e138404584d7001a032400a83ad0026007401784991242125c5c08b8d244600a200ec5e50e7616dc1ab8129000e195c329807f00f20074023852d1b2e17f42fc85fb12210056064802501160084047801500fe001c1ca801f00ed0086064800d004a138404a8b92801b00d4012804f001a01340098ab900ba248424b8ab324462a92006c035004200d45c8800d011601fc01a8025006500b6270800d005900ce003801f149d00b601a8acb161e28ec01980131a722c2a007c009009d003601b803b0086013c007801f17ea07ac012802d001a0a0c14280a704c2051c2eb80b4801b00dc016808b003e003c5fa801b001a1c14021802501120e3c9c78d10801b013c045800f07c2006c12d80a300a200dc0218bf50102007c13a802508b6339c38283ef071e2064a3a800c806f0b0c5fa80a3009e003c045808104ea006c67380390e0a014412d83e1006e116c1f795951032445411295ce807357f4027800f003e2fd40128283050a029c130937f009100de027808b003e00dc007801b0e0a00e201dc3d1005900de00d91bc801f035403d4009801e014c00d808714fa0024832400f80a6003c012809d007632c2007c013006e16dc00d8025013a41b40458e0080130024029919b000a446c10d80170abe007c1304009814e0a0c0e3807b00120a1401b869b00a60f4400f8049001e0984397803d06b249ea01ec05307a207bc01b869b003602845b08087007a009404e40378116014c01a8055004a027401b8b9080ab0094658809d00a600d45c8803b80aa022c01d4055848a00f201dc01b000a00ea01ec01b1c0500ee02183a918f500de00d8e01140100ae1438b16803701ec01b805300360d6460f82c300560154a07801f00ca00ec22d8025002632c404e9247072e00f424b8c5480cb01ec029801b06b238a4a0780550855006e03d8053003600d41b2401b80ca01ec02983cf009e0a1c144802b00aa043c01b835d04520c8419181f7037a006c02b82fb08c600a200dc06b017a006a035c01f00d60644149867480170c0c005804280ab0154051940f01f90156015810f01460cd4030805500a6503c1f08161019101960158053009e2fd400f805f85120a1c024c0b907a20f3c031402b80a607cc04580d501fa224c2ae804f00a65014024802b235600dc032806d0356017a036c287051206f40e8806d02ae25cc9a8406588f2016402b80a51a2900de02980b3006d018e0a38065008501865fa8052806f260c029804f05120a1c03d83d10152015c0348575006e0b1427c81b280bb02bc54c402d9a7a2fd437d82150175007e00f818301561564aff804f186600b201cc08f00ba018a016c0ab00dd007e027805725aa11d4619850b121600d4012809f00260304017803300c200b401c801f075a179432e40c1892e2c1c66e8921005902fe03a8562817719d405cc2dd061a010a04fc057009e4b5423a8c33013d02b60128675015902ae0c180df015502be0098499009901d601286748087004c0218075185600d405c8c0c80eb010c24c8029017601d405f9299004a02ba05dc0bb1506309469c8b3c817f125c61040bb892e30842038c12817312640148075004a02e4057cae3185a133c6134075893201d46d4892b181d01d624b8499182600a40c995d709ae13845348c2b004a2bb461281e7015e30b44be897b18420ff403a92b72a1102e694c851f2bca576a012cffd004a015a037c06f0051022e045807a816711d496a40a380a6011423b92d4813f0234020849717b5027665885e5002501f603e8e62805b00b4009407ba336014a01ac03500f5004e01a8012810f00d4043408f806a)) (q (ReplayFast.packedGroup 3 0x4fe4002400180020014161800b0132002400b8003002210c2005c001000a0b0c00480750007002cac780150006019c12082e91cd1005e005958f174a35f4167802280030014161801d0042018429d80530026009c2b180010062274c190835d052a002400d82c3050e06f488d808d15b2005c00c85b703fe297c0728bea804f1afc03a4021800a0b0c09d81d7000a014c01382c3002602fa00ec0210039004e09282870512004a013c35d24f900762a08052800b010c045805306be0014013800f0039009e01080728047370c1208e68803b002c041805b1be1002e0308023003a081400540238012014c011804306be) (q (ReplayFast.packedGroup 1 0x22c00282c30002014c0048001026a035402980050586158c0098002801300d444d400180a600d400282c300020034056400380060022000c1d70002) (ReplayFast.packedGroup 0 0x3d800104860094000800f00a60014658805b003e001c1c98bba8003)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31938 : (runProg 6 (evenMask 217) (s31938,get4 s31938 0) p31938).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1.H1 := by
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
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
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
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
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
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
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
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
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
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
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
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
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
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z745 := (m.upC 14 1 [15, 30] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1031 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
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
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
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
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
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
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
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
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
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
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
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
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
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
  have Z2189 := (m.sepC 42 (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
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
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2519 := (m.upC 48 0 [52, 32] (by decide))
  have Z2521 := (m.upC 48 0 [56, 32] (by decide))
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
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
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
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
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
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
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
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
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
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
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
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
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
  have Z3445 := (m.bitC 12 2 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4021 := (m.poolC true [7, 41] [16] 0 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4225 := (m.poolC true [19, 41] [16] 0 0 (by decide))
  have Z4226 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [19, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4309 := (m.poolC true [21, 61] [16] 0 0 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4311 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4393 := (m.poolC true [25, 41] [16] 0 0 (by decide))
  have Z4395 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4557 := (m.poolC true [35, 38] [16] 0 0 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4561 := (m.poolC true [35, 41] [16] 0 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4611 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4619 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4661 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4663 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5947 := (m.poolC false [53] [30, 46] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5987 := (m.poolC false [3, 29] [46] 0 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6125 := (m.poolC false [9, 29] [30] 0 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6319 := (m.poolC false [20, 36] [46] 0 0 (by decide))
  have Z6339 := (m.poolC false [20, 51] [46] 0 0 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6437 := (m.poolC false [24, 51] [30] 0 0 (by decide))
  have Z6441 := (m.poolC false [24, 53] [30] 0 0 (by decide))
  have Z6443 := (m.poolC false [24, 53] [46] 0 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6515 := (m.poolC false [29, 43] [46] 0 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6521 := (m.poolC false [29, 51] [30] 0 0 (by decide))
  have Z6523 := (m.poolC false [29, 51] [46] 0 0 (by decide))
  have Z6525 := (m.poolC false [29, 53] [30] 0 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6531 := (m.poolC false [29, 57] [46] 0 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6669 := (m.poolC false [40, 57] [30] 0 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6709 := (m.poolC false [53, 57] [30] 0 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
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
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [18, 20, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [20, 29, 40] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [24, 29, 36] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [24, 29, 40] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 40] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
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
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h36 h40 h42 h70 h76 h84 h86 h88 h94 h104 h106 h112 h116 h118
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := (R u70 Z247 70)
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u48 := (R u112 Z2454 112)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u111 := (R u127 (R u112 (R u79 Z2437 79) 112) 127)
  have good : Claims4 f s31938 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3594,Z7577,(R u1 Z3 1)⟩,⟨(R u113 (R u65 Z856 65) 113),(R Z4790 u86 86),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R Z1787 u36 36),(R (R Z5491 u42 42) u106 106),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u63 Z2826 63),Z6774,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R Z163 u36 36),Z3774,(R Z7699 u94 94),(R Z163 u36 36)⟩,⟨(R u88 Z1156 88),(R Z5003 u76 76),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨Z2003,Z5731,Z2003,Z2003⟩,⟨(R u63 Z3023 63),Z7056,(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R u1 Z408 1),(R Z4068 u76 76),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1334,(R Z5156 u36 36),Z1334,Z1334⟩,⟨(R Z2342 u111 111),Z5860,(R Z2342 u111 111),(R Z2342 u111 111)⟩,⟨Z3201,(R Z7177 u94 94),Z3201,Z3201⟩⟩,⟨⟨(R u79 Z646 79),Z4422,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R Z1496 u94 94),(R (R (R Z5285 u42 42) u84 84) u106 106),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u49 Z2544 49),Z6551,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3412,Z7306,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3639,Z7596,(R u65 Z25 65)⟩,⟨Z925,(R (R (R Z4861 u36 36) u42 42) u106 106),Z925,Z925⟩,⟨Z1848,(R (R Z5559 u42 42) u106 106),Z1848,Z1848⟩,⟨Z2870,(R Z6815 u116 116),Z2870,Z2870⟩⟩,⟨⟨(R u1 Z213 1),Z3827,(R (R Z7727 u94 94) u116 116),(R u1 Z213 1)⟩,⟨Z1235,(R Z5028 u76 76),Z1235,Z1235⟩,⟨(R (R u40 (R Z2055 u36 36) 40) u48 48),(R (R (R Z5761 u36 36) u42 42) u106 106),(R (R u40 (R Z2055 u36 36) 40) u48 48),(R (R u40 (R Z2055 u36 36) 40) u48 48)⟩,⟨Z3082,Z7097,Z3082,Z3082⟩⟩,⟨⟨Z459,Z4170,Z459,Z459⟩,⟨Z1375,(R (R Z5200 u84 84) u86 86),Z1375,Z1375⟩,⟨(R u112 Z2377 112),(R Z6125 u94 94),(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨(R u63 Z3242 63),(R Z7224 u116 116),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R Z695 u6 6),Z4510,(R Z695 u6 6),(R Z695 u6 6)⟩,⟨Z1514,(R (R Z5317 u36 36) u86 86),Z1514,Z1514⟩,⟨(R u49 Z2610 49),Z6627,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3458,(R Z7352 u94 94),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3692,(R Z7634 u94 94),(R u65 Z63 65)⟩,⟨Z980,(R (R Z4924 u76 76) u84 84),Z980,Z980⟩,⟨Z1897,(R Z5615 u36 36),Z1897,Z1897⟩,⟨(R u113 Z2943 113),(R Z6838 u94 94),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u70 Z295 70),Z3864,(R Z7763 u116 116),(R u70 Z295 70)⟩,⟨Z1287,(R Z5060 u84 84),Z1287,Z1287⟩,⟨Z2212,Z5794,Z2212,Z2212⟩,⟨Z3116,(R Z7120 u94 94),Z3116,Z3116⟩⟩,⟨⟨(R (R Z511 u76 76) u106 106),(R Z4234 u84 84),(R (R Z511 u76 76) u106 106),(R (R Z511 u76 76) u106 106)⟩,⟨Z1403,(R Z5232 u84 84),Z1403,Z1403⟩,⟨(R u112 (R Z2503 u111 111) 112),Z6219,(R u112 (R Z2503 u111 111) 112),(R u112 (R Z2503 u111 111) 112)⟩,⟨(R u63 Z3269 63),(R (R Z7246 u94 94) u118 118),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u15 Z734 15),Z4612,(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R Z5363 u36 36) u86 86),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R Z2673 u36 36),(R Z6711 u118 118),(R Z2673 u36 36),(R Z2673 u36 36)⟩,⟨Z3510,(R Z7431 u116 116),Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3732,(R Z7679 u116 116),(R u65 Z116 65)⟩,⟨(R Z1074 u86 86),(R (R Z4951 u76 76) u86 86),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R u40 Z1927 40),(R (R Z5691 u42 42) u106 106),(R u40 Z1927 40),(R u40 Z1927 40)⟩,⟨(R Z2990 u42 42),Z6880,(R Z2990 u42 42),(R Z2990 u42 42)⟩⟩,⟨⟨(R u79 Z335 79),Z3978,(R Z7817 u118 118),(R u79 Z335 79)⟩,⟨Z1303,Z5104,Z1303,Z1303⟩,⟨(R u112 Z2273 112),(R (R Z5821 u42 42) u106 106),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨(R u127 Z3163 127),Z7148,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z580,(R Z4294 u86 86),Z580,Z580⟩,⟨(R (R Z1441 u76 76) u84 84),(R Z5265 u84 84),(R (R Z1441 u76 76) u84 84),(R (R Z1441 u76 76) u84 84)⟩,⟨(R u113 Z2527 113),Z6455,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3321,(R Z7284 u116 116),Z3321,Z3321⟩⟩,⟨⟨(R u15 Z761 15),Z4726,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R (R Z5400 u42 42) u86 86) u106 106),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2766,Z6751,Z2766,Z2766⟩,⟨Z3543,(R Z7458 u116 116),Z3543,Z3543⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3613,(R Z7583 u94 94),(R u1 Z7 1)⟩,⟨Z876,Z4817,Z876,Z876⟩,⟨Z1797,(R Z5511 u36 36),Z1797,Z1797⟩,⟨(R u127 Z2840 127),Z6780,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨Z174,Z3797,(R Z7704 u94 94),Z174⟩,⟨(R u88 Z1162 88),(R Z5011 u76 76),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨(R (R Z2024 u104 104) u111 111),(R (R Z5737 u42 42) u106 106),(R (R Z2024 u104 104) u111 111),(R (R Z2024 u104 104) u111 111)⟩,⟨(R u127 Z3045 127),(R Z7066 u118 118),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u1 Z424 1),(R Z4116 u76 76),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1338,Z5170,Z1338,Z1338⟩,⟨(R Z2347 u111 111),(R Z5947 u118 118),(R Z2347 u111 111),(R Z2347 u111 111)⟩,⟨(R (R Z3225 u94 94) u118 118),Z7187,(R (R Z3225 u94 94) u118 118),(R (R Z3225 u94 94) u118 118)⟩⟩,⟨⟨(R u79 Z657 79),Z4450,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1502,(R Z5291 u84 84),Z1502,Z1502⟩,⟨(R u49 Z2548 49),Z6567,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3420,Z7331,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3645,Z7611,(R u65 Z29 65)⟩,⟨Z960,(R (R Z4876 u42 42) u106 106),Z960,Z960⟩,⟨(R Z1866 u104 104),(R (R Z5569 u42 42) u106 106),(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨(R Z2881 u24 24),Z6824,(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨(R u70 (R u65 Z227 65) 70),Z3832,(R (R Z7731 u94 94) u116 116),(R u70 (R u65 Z227 65) 70)⟩,⟨Z1257,(R (R (R Z5037 u42 42) u76 76) u106 106),Z1257,Z1257⟩,⟨(R Z2105 u42 42),(R (R (R Z5768 u36 36) u42 42) u106 106),(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨Z3091,Z7106,Z3091,Z3091⟩⟩,⟨⟨Z480,(R (R Z4190 u84 84) u86 86),Z480,Z480⟩,⟨Z1389,(R (R Z5207 u84 84) u86 86),Z1389,Z1389⟩,⟨(R u112 Z2388 112),Z6147,(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨(R u127 Z3249 127),Z7233,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z704,Z4534,Z704,Z704⟩,⟨Z1518,(R Z5331 u86 86),Z1518,Z1518⟩,⟨(R u113 Z2635 113),(R Z6667 u118 118),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3465,Z7361,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3699,(R (R Z7640 u94 94) u116 116),(R u70 (R u65 Z67 65) 70)⟩,⟨Z990,(R (R Z4929 u76 76) u84 84),Z990,Z990⟩,⟨Z1905,(R (R Z5635 u42 42) u106 106),Z1905,Z1905⟩,⟨(R u113 Z2953 113),(R Z6845 u116 116),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R (R u70 Z299 70) u86 86),Z3874,(R Z7767 u116 116),(R (R u70 Z299 70) u86 86)⟩,⟨Z1291,(R Z5065 u84 84),Z1291,Z1291⟩,⟨Z2223,(R (R Z5799 u42 42) u106 106),Z2223,Z2223⟩,⟨Z3124,(R (R Z7125 u94 94) u116 116),Z3124,Z3124⟩⟩,⟨⟨(R u15 Z518 15),(R Z4250 u84 84),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1407,(R Z5238 u84 84),Z1407,Z1407⟩,⟨(R u49 Z2510 49),Z6255,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u127 Z3292 127),(R Z7254 u116 116),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u15 Z741 15),Z4648,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1629,(R (R Z5374 u36 36) u86 86),Z1629,Z1629⟩,⟨(R u49 Z2707 49),Z6735,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3521,(R Z7438 u94 94),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3742,(R Z7683 u118 118),(R u65 Z127 65)⟩,⟨Z1085,(R (R (R Z4972 u42 42) u76 76) u106 106),Z1085,Z1085⟩,⟨(R u40 Z1935 40),(R Z5709 u36 36),(R u40 Z1935 40),(R u40 Z1935 40)⟩,⟨Z2998,Z7037,Z2998,Z2998⟩⟩,⟨⟨(R u79 Z344 79),Z4020,Z7845,(R u79 Z344 79)⟩,⟨Z1307,(R Z5128 u36 36),Z1307,Z1307⟩,⟨(R (R Z2292 u76 76) u106 106),Z5837,(R (R Z2292 u76 76) u106 106),(R (R Z2292 u76 76) u106 106)⟩,⟨Z3175,(R Z7160 u116 116),Z3175,Z3175⟩⟩,⟨⟨Z588,(R Z4308 u86 86),Z588,Z588⟩,⟨(R (R Z1446 u76 76) u84 84),(R (R Z5269 u36 36) u84 84),(R (R Z1446 u76 76) u84 84),(R (R Z1446 u76 76) u84 84)⟩,⟨(R u113 Z2531 113),(R Z6503 u94 94),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3325,(R (R Z7290 u116 116) u118 118),Z3325,Z3325⟩⟩,⟨⟨(R u79 Z786 79),(R Z4740 u76 76),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R (R Z1734 u36 36) u42 42),(R Z5416 u86 86),(R (R Z1734 u36 36) u42 42),(R (R Z1734 u36 36) u42 42)⟩,⟨Z2773,Z6755,Z2773,Z2773⟩,⟨Z3560,(R Z7477 u118 118),Z3560,Z3560⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3617,(R Z7587 u94 94),(R u1 Z14 1)⟩,⟨Z889,Z4827,Z889,Z889⟩,⟨Z1808,(R Z5543 u36 36),Z1808,Z1808⟩,⟨(R u127 Z2849 127),Z6784,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),Z3811,(R (R Z7710 u94 94) u118 118),(R (R Z191 u76 76) u84 84)⟩,⟨(R u88 Z1217 88),(R (R Z5016 u36 36) u76 76),(R u88 Z1217 88),(R u88 Z1217 88)⟩,⟨(R Z2029 u111 111),Z5752,(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨(R u127 Z3057 127),(R Z7071 u94 94),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4126 u86 86),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1343,(R (R Z5177 u42 42) u106 106),Z1343,Z1343⟩,⟨Z2358,Z5999,Z2358,Z2358⟩,⟨(R u63 Z3232 63),Z7193,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z669,Z4468,Z669,Z669⟩,⟨Z1506,(R (R (R Z5296 u42 42) u84 84) u106 106),Z1506,Z1506⟩,⟨(R u113 Z2575 113),(R Z6595 u118 118),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3436,(R Z7340 u116 116),Z3436,Z3436⟩⟩⟩,⟨⟨⟨Z35,Z3661,Z7626,Z35⟩,⟨(R Z966 u84 84),(R (R Z4887 u42 42) u106 106),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R (R Z1870 u104 104) u116 116),(R Z5598 u36 36),(R (R Z1870 u104 104) u116 116),(R (R Z1870 u104 104) u116 116)⟩,⟨(R u49 Z2917 49),(R Z6829 u94 94),(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨(R u65 Z239 65),Z3847,Z7740,(R u65 Z239 65)⟩,⟨Z1264,(R Z5042 u76 76),Z1264,Z1264⟩,⟨Z2121,(R (R (R Z5773 u36 36) u42 42) u106 106),Z2121,Z2121⟩,⟨Z3096,Z7110,Z3096,Z3096⟩⟩,⟨⟨(R Z485 u42 42),(R Z4210 u84 84),(R Z485 u42 42),(R Z485 u42 42)⟩,⟨Z1394,(R Z5214 u84 84),Z1394,Z1394⟩,⟨(R Z2399 u106 106),(R Z6163 u118 118),(R Z2399 u106 106),(R Z2399 u106 106)⟩,⟨(R u127 Z3254 127),Z7237,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u70 Z715 70),(R Z4558 u36 36),(R u70 Z715 70),(R u70 Z715 70)⟩,⟨Z1525,(R Z5337 u86 86),Z1525,Z1525⟩,⟨Z2656,(R Z6683 u118 118),Z2656,Z2656⟩,⟨Z3491,(R Z7396 u116 116),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3706,Z7647,(R u65 Z71 65)⟩,⟨Z1025,(R (R Z4936 u76 76) u84 84),Z1025,Z1025⟩,⟨Z1918,Z5662,Z1918,Z1918⟩,⟨Z2965,(R Z6860 u116 116),Z2965,Z2965⟩⟩,⟨⟨(R u15 Z309 15),Z3879,(R Z7795 u116 116),(R u15 Z309 15)⟩,⟨Z1295,(R Z5072 u84 84),Z1295,Z1295⟩,⟨(R Z2238 u111 111),Z5804,(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨(R u63 Z3138 63),Z7131,(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩,⟨⟨(R u79 Z551 79),(R Z4264 u86 86),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1411,(R (R Z5248 u36 36) u84 84),Z1411,Z1411⟩,⟨(R u49 Z2516 49),(R Z6339 u116 116),(R u49 Z2516 49),(R u49 Z2516 49)⟩,⟨(R u127 (R u112 Z3296 112) 127),Z7264,(R u127 (R u112 Z3296 112) 127),(R u127 (R u112 Z3296 112) 127)⟩⟩,⟨⟨(R u79 Z745 79),(R (R Z4663 u42 42) u106 106),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u88 Z1650 88),(R (R Z5379 u36 36) u86 86),(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R u113 Z2738 113),Z6740,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3528,(R (R Z7442 u94 94) u118 118),Z3528,Z3528⟩⟩⟩,⟨⟨⟨Z139,Z3747,(R Z7688 u94 94),Z139⟩,⟨(R (R Z1100 u6 6) u24 24),(R (R (R Z4984 u42 42) u76 76) u106 106),(R (R Z1100 u6 6) u24 24),(R (R Z1100 u6 6) u24 24)⟩,⟨Z1955,(R Z5716 u36 36),Z1955,Z1955⟩,⟨(R Z3012 u106 106),(R Z7042 u94 94),(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨(R u40 Z360 40),Z4040,(R Z7851 u118 118),(R u40 Z360 40)⟩,⟨Z1317,(R (R Z5141 u42 42) u106 106),Z1317,Z1317⟩,⟨Z2318,(R (R Z5842 u42 42) u106 106),Z2318,Z2318⟩,⟨Z3188,(R Z7167 u116 116),Z3188,Z3188⟩⟩,⟨⟨Z618,(R Z4312 u86 86),Z618,Z618⟩,⟨Z1470,(R (R Z5275 u36 36) u84 84),Z1470,Z1470⟩,⟨(R u113 Z2535 113),(R (R Z6523 u94 94) u116 116),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3351,Z7295,Z3351,Z3351⟩⟩,⟨⟨(R u112 (R u79 Z793 79) 112),(R (R Z4761 u42 42) u106 106),(R u112 (R u79 Z793 79) 112),(R u112 (R u79 Z793 79) 112)⟩,⟨Z1750,(R (R Z5457 u42 42) u106 106),Z1750,Z1750⟩,⟨Z2777,(R Z6761 u116 116),Z2777,Z2777⟩,⟨Z3574,(R Z7484 u118 118),Z3574,Z3574⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3632,Z7592,(R u65 Z21 65)⟩,⟨(R Z914 u84 84),Z4857,(R Z914 u84 84),(R Z914 u84 84)⟩,⟨Z1814,Z5551,Z1814,Z1814⟩,⟨Z2859,(R Z6791 u118 118),Z2859,Z2859⟩⟩,⟨⟨(R u1 Z206 1),Z3817,(R Z7722 u94 94),(R u1 Z206 1)⟩,⟨(R u88 (R (R Z1230 u84 84) u86 86) 88),(R (R (R Z5022 u42 42) u76 76) u106 106),(R u88 (R (R Z1230 u84 84) u86 86) 88),(R u88 (R (R Z1230 u84 84) u86 86) 88)⟩,⟨(R u40 Z2046 40),(R Z5756 u36 36),(R u40 Z2046 40),(R u40 Z2046 40)⟩,⟨Z3068,(R Z7079 u116 116),Z3068,Z3068⟩⟩,⟨⟨(R u65 Z449 65),Z4146,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1366,(R (R Z5196 u84 84) u86 86),Z1366,Z1366⟩,⟨(R Z2372 u48 48),(R Z6019 u116 116),(R Z2372 u48 48),(R Z2372 u48 48)⟩,⟨(R u63 Z3237 63),(R Z7199 u116 116),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z690,(R (R Z4486 u42 42) u106 106),Z690,Z690⟩,⟨Z1510,(R Z5305 u84 84),Z1510,Z1510⟩,⟨Z2594,Z6615,Z2594,Z2594⟩,⟨Z3452,(R Z7345 u94 94),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3686,(R (R Z7630 u116 116) u118 118),(R u1 Z43 1)⟩,⟨Z973,(R (R Z4911 u36 36) u76 76),Z973,Z973⟩,⟨Z1892,Z5606,Z1892,Z1892⟩,⟨(R u49 Z2929 49),(R Z6834 u94 94),(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R u70 Z286 70),Z3859,(R Z7756 u116 116),(R u70 Z286 70)⟩,⟨Z1282,(R Z5056 u76 76),Z1282,Z1282⟩,⟨(R Z2133 u106 106),(R Z5787 u36 36),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨Z3107,(R Z7116 u118 118),Z3107,Z3107⟩⟩,⟨⟨(R (R Z507 u76 76) u106 106),(R (R (R Z4225 u42 42) u84 84) u106 106),(R (R Z507 u76 76) u106 106),(R (R Z507 u76 76) u106 106)⟩,⟨Z1399,(R Z5226 u84 84),Z1399,Z1399⟩,⟨(R u112 Z2492 112),Z6199,(R u112 Z2492 112),(R u112 Z2492 112)⟩,⟨Z3264,(R Z7242 u94 94),Z3264,Z3264⟩⟩,⟨⟨(R u15 Z728 15),(R Z4578 u36 36),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5350 u86 86),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R Z2668 u36 36),Z6699,(R Z2668 u36 36),(R Z2668 u36 36)⟩,⟨Z3498,Z7422,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3725,Z7662,(R u1 Z92 1)⟩,⟨Z1049,(R (R (R Z4942 u36 36) u76 76) u86 86),Z1049,Z1049⟩,⟨Z1923,(R Z5669 u36 36),Z1923,Z1923⟩,⟨Z2978,(R Z6872 u118 118),Z2978,Z2978⟩⟩,⟨⟨(R u15 Z320 15),Z3883,(R Z7812 u116 116),(R u15 Z320 15)⟩,⟨Z1299,(R (R (R Z5081 u42 42) u86 86) u106 106),Z1299,Z1299⟩,⟨Z2252,Z5815,Z2252,Z2252⟩,⟨(R u127 Z3152 127),Z7136,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R Z562 u76 76),(R Z4284 u86 86),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1421,(R Z5257 u84 84),Z1421,Z1421⟩,⟨(R u49 Z2522 49),(R Z6437 u116 116),(R u49 Z2522 49),(R u49 Z2522 49)⟩,⟨(R u127 (R u112 Z3300 112) 127),(R Z7270 u118 118),(R u127 (R u112 Z3300 112) 127),(R u127 (R u112 Z3300 112) 127)⟩⟩,⟨⟨(R u79 Z751 79),Z4676,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5389 u86 86),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2745 113),(R Z6746 u118 118),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3536,Z7449,Z3536,Z3536⟩⟩⟩,⟨⟨⟨Z149,Z3767,(R (R Z7694 u94 94) u116 116),Z149⟩,⟨(R Z1150 u24 24),(R Z4993 u76 76),(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨(R (R Z1971 u104 104) u118 118),Z5723,(R (R Z1971 u104 104) u118 118),(R (R Z1971 u104 104) u118 118)⟩,⟨(R Z3016 u106 106),(R Z7051 u118 118),(R Z3016 u106 106),(R Z3016 u106 106)⟩⟩,⟨⟨(R u88 (R u70 Z391 70) 88),(R Z4052 u76 76),(R u88 (R u70 Z391 70) 88),(R u88 (R u70 Z391 70) 88)⟩,⟨Z1324,(R (R (R Z5150 u36 36) u42 42) u106 106),Z1324,Z1324⟩,⟨Z2329,(R (R Z5851 u42 42) u106 106),Z2329,Z2329⟩,⟨Z3197,(R Z7172 u118 118),Z3197,Z3197⟩⟩,⟨⟨(R u15 Z630 15),(R Z4384 u36 36),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨Z1492,(R Z5279 u84 84),Z1492,Z1492⟩,⟨(R u113 Z2540 113),(R Z6531 u94 94),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3392,Z7299,Z3392,Z3392⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z4776 u84 84),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R Z1762 u106 106),(R (R Z5474 u42 42) u106 106),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u63 Z2808 63),Z6767,(R u63 Z2808 63),(R u63 Z2808 63)⟩,⟨Z3579,(R Z7488 u118 118),Z3579,Z3579⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3595,(R Z7578 u94 94),(R u1 Z4 1)⟩,⟨(R u113 (R u65 Z857 65) 113),(R (R (R Z4792 u42 42) u86 86) u106 106),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R Z1788 u36 36),(R (R Z5492 u42 42) u106 106),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2829,(R Z6776 u116 116),Z2829,Z2829⟩⟩,⟨⟨(R Z164 u36 36),Z3793,(R Z7701 u94 94),(R Z164 u36 36)⟩,⟨(R u88 Z1158 88),(R (R (R Z5005 u42 42) u76 76) u106 106),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z2015,(R (R Z5732 u42 42) u106 106),Z2015,Z2015⟩,⟨(R u63 Z3024 63),(R Z7057 u94 94),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u1 Z411 1),(R Z4072 u76 76),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R Z1335 u94 94),(R (R Z5158 u42 42) u106 106),(R Z1335 u94 94),(R Z1335 u94 94)⟩,⟨(R Z2343 u111 111),Z5872,(R Z2343 u111 111),(R Z2343 u111 111)⟩,⟨Z3209,Z7183,Z3209,Z3209⟩⟩,⟨⟨(R u79 Z647 79),Z4426,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R Z1497 u94 94),(R Z5287 u84 84),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u49 Z2545 49),Z6555,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3413,(R Z7321 u94 94),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3641,(R Z7603 u118 118),(R u65 Z26 65)⟩,⟨Z938,(R Z4863 u36 36),Z938,Z938⟩,⟨Z1853,Z5563,Z1853,Z1853⟩,⟨(R u40 Z2871 40),(R Z6816 u118 118),(R u40 Z2871 40),(R u40 Z2871 40)⟩⟩,⟨⟨(R u70 (R u65 Z221 65) 70),Z3828,(R (R Z7728 u94 94) u118 118),(R u70 (R u65 Z221 65) 70)⟩,⟨Z1236,(R (R (R Z5029 u42 42) u76 76) u106 106),Z1236,Z1236⟩,⟨(R (R u40 (R Z2056 u36 36) 40) u48 48),(R Z5763 u36 36),(R (R u40 (R Z2056 u36 36) 40) u48 48),(R (R u40 (R Z2056 u36 36) 40) u48 48)⟩,⟨Z3085,Z7099,Z3085,Z3085⟩⟩,⟨⟨Z460,Z4178,Z460,Z460⟩,⟨Z1376,(R (R (R (R Z5201 u42 42) u84 84) u86 86) u106 106),Z1376,Z1376⟩,⟨(R u112 Z2378 112),(R Z6126 u94 94),(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨(R u63 Z3244 63),Z7226,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R Z696 u6 6),(R Z4516 u36 36),(R Z696 u6 6),(R Z696 u6 6)⟩,⟨Z1515,(R (R (R Z5320 u42 42) u86 86) u106 106),Z1515,Z1515⟩,⟨(R u113 Z2632 113),Z6655,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3460,Z7354,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3694,(R Z7635 u94 94),(R u65 Z64 65)⟩,⟨Z984,(R (R Z4926 u76 76) u84 84),Z984,Z984⟩,⟨Z1899,(R (R Z5618 u42 42) u106 106),Z1899,Z1899⟩,⟨(R u113 Z2946 113),Z6839,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R (R u70 Z296 70) u86 86),Z3866,(R Z7764 u118 118),(R (R u70 Z296 70) u86 86)⟩,⟨Z1288,(R Z5062 u84 84),Z1288,Z1288⟩,⟨Z2214,Z5795,Z2214,Z2214⟩,⟨(R Z3118 u116 116),(R Z7122 u94 94),(R Z3118 u116 116),(R Z3118 u116 116)⟩⟩,⟨⟨Z512,(R Z4242 u84 84),Z512,Z512⟩,⟨Z1404,(R Z5234 u84 84),Z1404,Z1404⟩,⟨(R u112 (R (R Z2504 u104 104) u111 111) 112),(R Z6223 u116 116),(R u112 (R (R Z2504 u104 104) u111 111) 112),(R u112 (R (R Z2504 u104 104) u111 111) 112)⟩,⟨(R u63 Z3271 63),(R Z7247 u94 94),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u15 Z735 15),Z4619,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1606,(R (R (R Z5366 u42 42) u86 86) u106 106),Z1606,Z1606⟩,⟨Z2700,Z6731,Z2700,Z2700⟩,⟨Z3512,(R Z7434 u94 94),Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3733,(R Z7680 u118 118),(R u65 Z117 65)⟩,⟨Z1075,(R (R (R Z4959 u42 42) u76 76) u106 106),Z1075,Z1075⟩,⟨Z1929,Z5706,Z1929,Z1929⟩,⟨(R Z2991 u42 42),(R (R Z6881 u116 116) u118 118),(R Z2991 u42 42),(R Z2991 u42 42)⟩⟩,⟨⟨(R u79 Z340 79),Z4006,(R (R Z7840 u116 116) u118 118),(R u79 Z340 79)⟩,⟨Z1304,(R (R Z5108 u42 42) u106 106),Z1304,Z1304⟩,⟨(R u112 Z2274 112),(R (R Z5822 u42 42) u106 106),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨(R u127 Z3164 127),(R Z7149 u116 116),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z581,(R Z4302 u86 86),Z581,Z581⟩,⟨(R Z1443 u76 76),(R Z5266 u84 84),(R Z1443 u76 76),(R Z1443 u76 76)⟩,⟨(R u113 Z2528 113),Z6474,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3322,(R Z7285 u118 118),Z3322,Z3322⟩⟩,⟨⟨(R u15 Z763 15),Z4728,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R (R Z5401 u42 42) u86 86) u106 106),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2767,Z6752,Z2767,Z2767⟩,⟨Z3553,(R Z7459 u118 118),Z3553,Z3553⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3614,(R Z7584 u94 94),(R u1 Z8 1)⟩,⟨Z886,Z4818,Z886,Z886⟩,⟨Z1798,Z5521,Z1798,Z1798⟩,⟨(R u127 Z2841 127),Z6781,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R (R Z188 u76 76) u84 84),Z3799,(R Z7706 u94 94),(R (R Z188 u76 76) u84 84)⟩,⟨Z1171,(R (R Z5012 u36 36) u76 76),Z1171,Z1171⟩,⟨(R (R Z2025 u104 104) u111 111),Z5738,(R (R Z2025 u104 104) u111 111),(R (R Z2025 u104 104) u111 111)⟩,⟨(R u127 Z3050 127),Z7067,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u1 Z426 1),(R Z4120 u76 76),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R Z1339 u94 94),(R (R Z5172 u42 42) u106 106),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2348,Z5963,Z2348,Z2348⟩,⟨(R (R Z3227 u94 94) u118 118),Z7190,(R (R Z3227 u94 94) u118 118),(R (R Z3227 u94 94) u118 118)⟩⟩,⟨⟨(R u79 Z658 79),Z4458,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1503,(R (R (R Z5292 u42 42) u84 84) u106 106),Z1503,Z1503⟩,⟨(R u49 Z2549 49),Z6571,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3432,(R Z7332 u94 94),Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3647,(R Z7620 u116 116),(R u65 Z30 65)⟩,⟨Z961,(R (R Z4883 u42 42) u106 106),Z961,Z961⟩,⟨(R (R Z1867 u104 104) u116 116),(R (R Z5570 u42 42) u106 106),(R (R Z1867 u104 104) u116 116),(R (R Z1867 u104 104) u116 116)⟩,⟨(R (R (R Z2906 u104 104) u116 116) u118 118),Z6825,(R (R (R Z2906 u104 104) u116 116) u118 118),(R (R (R Z2906 u104 104) u116 116) u118 118)⟩⟩,⟨⟨(R u65 Z232 65),Z3842,(R (R Z7732 u94 94) u118 118),(R u65 Z232 65)⟩,⟨Z1259,(R (R (R Z5039 u42 42) u76 76) u106 106),Z1259,Z1259⟩,⟨(R Z2107 u42 42),(R (R (R Z5769 u36 36) u42 42) u106 106),(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨Z3093,(R Z7107 u94 94),Z3093,Z3093⟩⟩,⟨⟨(R Z482 u42 42),(R Z4202 u84 84),(R Z482 u42 42),(R Z482 u42 42)⟩,⟨Z1390,(R Z5208 u84 84),Z1390,Z1390⟩,⟨(R u112 Z2389 112),Z6151,(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨(R u127 Z3250 127),Z7234,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u70 Z706 70),Z4542,(R u70 Z706 70),(R u70 Z706 70)⟩,⟨Z1519,(R Z5332 u86 86),Z1519,Z1519⟩,⟨(R u113 Z2636 113),Z6669,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3467,(R Z7375 u118 118),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3701,(R (R Z7641 u94 94) u118 118),(R u70 (R u65 Z68 65) 70)⟩,⟨(R Z991 u24 24),(R (R (R (R Z4930 u42 42) u76 76) u84 84) u106 106),(R Z991 u24 24),(R Z991 u24 24)⟩,⟨Z1906,Z5650,Z1906,Z1906⟩,⟨(R u113 Z2955 113),(R Z6846 u118 118),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z300,Z3875,(R Z7768 u118 118),Z300⟩,⟨Z1292,(R (R (R Z5066 u42 42) u84 84) u106 106),Z1292,Z1292⟩,⟨Z2224,(R (R Z5800 u42 42) u106 106),Z2224,Z2224⟩,⟨(R u63 Z3126 63),(R (R Z7126 u94 94) u118 118),(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R u15 Z519 15),(R Z4252 u84 84),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1408,(R Z5239 u84 84),Z1408,Z1408⟩,⟨(R u49 Z2511 49),(R Z6283 u116 116),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u127 (R u112 Z3293 112) 127),(R Z7255 u118 118),(R u127 (R u112 Z3293 112) 127),(R u127 (R u112 Z3293 112) 127)⟩⟩,⟨⟨(R u79 Z742 79),(R (R Z4652 u42 42) u106 106),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R Z1630 u24 24),(R (R (R (R Z5375 u36 36) u42 42) u86 86) u106 106),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u49 Z2712 49),Z6736,(R u49 Z2712 49),(R u49 Z2712 49)⟩,⟨Z3524,(R Z7439 u94 94),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3743,Z7684,(R u65 Z128 65)⟩,⟨Z1094,(R Z4980 u76 76),Z1094,Z1094⟩,⟨(R u40 Z1936 40),(R (R (R Z5710 u36 36) u42 42) u106 106),(R u40 Z1936 40),(R u40 Z1936 40)⟩,⟨Z3002,Z7038,Z3002,Z3002⟩⟩,⟨⟨(R u79 Z346 79),(R (R Z4021 u42 42) u106 106),(R (R Z7846 u116 116) u118 118),(R u79 Z346 79)⟩,⟨Z1308,Z5136,Z1308,Z1308⟩,⟨Z2295,(R (R Z5838 u42 42) u106 106),Z2295,Z2295⟩,⟨Z3177,(R Z7161 u118 118),Z3177,Z3177⟩⟩,⟨⟨Z589,(R Z4309 u86 86),Z589,Z589⟩,⟨Z1447,(R (R (R (R Z5270 u36 36) u42 42) u84 84) u106 106),Z1447,Z1447⟩,⟨(R u113 Z2532 113),(R Z6515 u94 94),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3326,(R Z7291 u116 116),Z3326,Z3326⟩⟩,⟨⟨(R u79 Z787 79),(R (R (R Z4744 u42 42) u76 76) u106 106),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R Z1735 u36 36),(R Z5417 u86 86),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨Z2774,Z6756,Z2774,Z2774⟩,⟨Z3561,Z7478,Z3561,Z3561⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3618,Z7588,(R u1 Z18 1)⟩,⟨Z910,Z4836,Z910,Z910⟩,⟨Z1809,(R (R (R Z5544 u36 36) u42 42) u106 106),Z1809,Z1809⟩,⟨(R u127 Z2850 127),Z6785,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R (R Z192 u76 76) u84 84),Z3813,(R Z7711 u94 94),(R (R Z192 u76 76) u84 84)⟩,⟨(R u88 Z1218 88),(R (R Z5018 u36 36) u76 76),(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨(R u40 Z2033 40),(R Z5753 u36 36),(R u40 Z2033 40),(R u40 Z2033 40)⟩,⟨(R u127 Z3061 127),Z7072,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4128 u86 86),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1356,Z5192,Z1356,Z1356⟩,⟨Z2368,Z6007,Z2368,Z2368⟩,⟨(R u63 Z3233 63),Z7194,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z671,Z4470,Z671,Z671⟩,⟨Z1507,(R (R (R Z5297 u42 42) u84 84) u106 106),Z1507,Z1507⟩,⟨(R u113 Z2576 113),Z6599,(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨Z3437,(R Z7341 u118 118),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3663,(R Z7627 u116 116),(R u1 Z37 1)⟩,⟨(R Z967 u84 84),(R (R Z4888 u42 42) u106 106),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1871,Z5599,Z1871,Z1871⟩,⟨(R u49 Z2920 49),(R Z6830 u94 94),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u70 Z275 70),Z3848,(R Z7745 u116 116),(R u70 Z275 70)⟩,⟨Z1265,(R Z5049 u76 76),Z1265,Z1265⟩,⟨Z2122,(R Z5780 u36 36),Z2122,Z2122⟩,⟨Z3097,Z7113,Z3097,Z3097⟩⟩,⟨⟨Z491,(R Z4218 u84 84),Z491,Z491⟩,⟨Z1396,(R (R (R Z5215 u42 42) u84 84) u106 106),Z1396,Z1396⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6166,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3257 127),(R Z7238 u94 94),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R Z720 u94 94),(R (R (R Z4561 u36 36) u42 42) u106 106),(R Z720 u94 94),(R Z720 u94 94)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5339 u86 86),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨Z2658,Z6687,Z2658,Z2658⟩,⟨Z3493,(R Z7397 u118 118),Z3493,Z3493⟩⟩⟩,⟨⟨⟨Z88,Z3716,(R Z7650 u118 118),Z88⟩,⟨Z1031,(R (R Z4939 u76 76) u86 86),Z1031,Z1031⟩,⟨Z1919,(R Z5663 u36 36),Z1919,Z1919⟩,⟨Z2966,(R Z6861 u118 118),Z2966,Z2966⟩⟩,⟨⟨(R u15 Z314 15),Z3880,(R Z7796 u118 118),(R u15 Z314 15)⟩,⟨Z1296,(R Z5074 u86 86),Z1296,Z1296⟩,⟨(R Z2240 u111 111),Z5806,(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨(R u63 Z3139 63),Z7133,(R u63 Z3139 63),(R u63 Z3139 63)⟩⟩,⟨⟨(R u79 Z555 79),(R Z4266 u86 86),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1412,(R Z5249 u84 84),Z1412,Z1412⟩,⟨(R u49 Z2518 49),(R Z6343 u118 118),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u127 Z3297 127),Z7266,(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨(R u79 Z747 79),(R (R Z4664 u42 42) u106 106),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R Z1655 u94 94),(R (R Z5380 u36 36) u86 86),(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R u113 Z2739 113),Z6742,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3530,Z7444,Z3530,Z3530⟩⟩⟩,⟨⟨⟨Z141,Z3756,(R Z7689 u94 94),Z141⟩,⟨(R (R Z1102 u6 6) u24 24),(R Z4988 u76 76),(R (R Z1102 u6 6) u24 24),(R (R Z1102 u6 6) u24 24)⟩,⟨(R u70 Z1957 70),Z5717,(R u70 Z1957 70),(R u70 Z1957 70)⟩,⟨Z3013,Z7043,Z3013,Z3013⟩⟩,⟨⟨(R (R Z374 u6 6) u24 24),Z4044,(R (R Z7852 u116 116) u118 118),(R (R Z374 u6 6) u24 24)⟩,⟨Z1318,Z5147,Z1318,Z1318⟩,⟨Z2319,(R (R Z5844 u42 42) u106 106),Z2319,Z2319⟩,⟨Z3194,(R Z7168 u118 118),Z3194,Z3194⟩⟩,⟨⟨(R u15 Z620 15),(R (R Z4342 u42 42) u106 106),(R u15 Z620 15),(R u15 Z620 15)⟩,⟨Z1471,(R (R Z5276 u36 36) u84 84),Z1471,Z1471⟩,⟨(R u113 Z2536 113),(R (R Z6525 u94 94) u118 118),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3352,(R Z7296 u94 94),Z3352,Z3352⟩⟩,⟨⟨(R u112 (R u79 Z794 79) 112),(R (R Z4768 u84 84) u86 86),(R u112 (R u79 Z794 79) 112),(R u112 (R u79 Z794 79) 112)⟩,⟨(R Z1759 u106 106),(R Z5464 u36 36),(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨Z2778,(R Z6762 u118 118),Z2778,Z2778⟩,⟨Z3575,Z7485,Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3633,Z7593,(R u65 Z22 65)⟩,⟨(R Z915 u86 86),Z4858,(R Z915 u86 86),(R Z915 u86 86)⟩,⟨Z1815,(R (R Z5552 u42 42) u106 106),Z1815,Z1815⟩,⟨Z2860,Z6792,Z2860,Z2860⟩⟩,⟨⟨(R u1 Z207 1),Z3820,(R (R Z7724 u94 94) u116 116),(R u1 Z207 1)⟩,⟨(R u88 (R (R Z1231 u84 84) u86 86) 88),(R Z5023 u76 76),(R u88 (R (R Z1231 u84 84) u86 86) 88),(R u88 (R (R Z1231 u84 84) u86 86) 88)⟩,⟨(R (R u40 (R Z2051 u36 36) 40) u48 48),(R Z5758 u36 36),(R (R u40 (R Z2051 u36 36) 40) u48 48),(R (R u40 (R Z2051 u36 36) 40) u48 48)⟩,⟨Z3071,(R Z7080 u118 118),Z3071,Z3071⟩⟩,⟨⟨(R u65 Z450 65),Z4158,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1369,(R (R Z5197 u84 84) u86 86),Z1369,Z1369⟩,⟨(R Z2373 u42 42),(R Z6023 u118 118),(R Z2373 u42 42),(R Z2373 u42 42)⟩,⟨(R u63 Z3238 63),(R Z7200 u118 118),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R Z692 u6 6),(R (R Z4488 u42 42) u106 106),(R Z692 u6 6),(R Z692 u6 6)⟩,⟨Z1511,(R Z5310 u84 84),Z1511,Z1511⟩,⟨(R u49 Z2595 49),(R Z6618 u116 116),(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3454,(R Z7349 u94 94),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3689,(R Z7631 u116 116),(R u1 Z44 1)⟩,⟨Z974,(R (R (R Z4914 u42 42) u76 76) u106 106),Z974,Z974⟩,⟨Z1893,Z5607,Z1893,Z1893⟩,⟨(R u49 Z2930 49),(R Z6835 u94 94),(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u70 Z288 70),Z3860,(R Z7757 u118 118),(R u70 Z288 70)⟩,⟨Z1283,(R (R Z5057 u84 84) u86 86),Z1283,Z1283⟩,⟨(R Z2134 u106 106),(R Z5788 u36 36),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨Z3109,Z7117,Z3109,Z3109⟩⟩,⟨⟨(R (R Z508 u76 76) u106 106),(R (R (R Z4226 u42 42) u84 84) u106 106),(R (R Z508 u76 76) u106 106),(R (R Z508 u76 76) u106 106)⟩,⟨Z1400,(R Z5227 u84 84),Z1400,Z1400⟩,⟨(R u112 Z2493 112),Z6203,(R u112 Z2493 112),(R u112 Z2493 112)⟩,⟨(R u63 Z3265 63),(R Z7243 u94 94),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u15 Z730 15),(R (R Z4594 u42 42) u106 106),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R (R Z5353 u36 36) u86 86),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R Z2670 u36 36),(R (R Z6703 u116 116) u118 118),(R Z2670 u36 36),(R Z2670 u36 36)⟩,⟨Z3503,(R Z7423 u94 94),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3726,Z7673,(R u1 Z100 1)⟩,⟨(R Z1070 u86 86),(R (R Z4943 u76 76) u86 86),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z1924,(R Z5671 u36 36),Z1924,Z1924⟩,⟨Z2987,Z6873,Z2987,Z2987⟩⟩,⟨⟨(R u79 Z328 79),Z3884,Z7814,(R u79 Z328 79)⟩,⟨Z1300,(R Z5082 u86 86),Z1300,Z1300⟩,⟨(R (R (R Z2263 u36 36) u42 42) u48 48),(R (R Z5817 u42 42) u106 106),(R (R (R Z2263 u36 36) u42 42) u48 48),(R (R (R Z2263 u36 36) u42 42) u48 48)⟩,⟨(R u127 Z3153 127),Z7137,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z567,(R (R (R Z4286 u42 42) u86 86) u106 106),Z567,Z567⟩,⟨Z1424,(R (R Z5258 u36 36) u84 84),Z1424,Z1424⟩,⟨(R u49 Z2524 49),(R Z6441 u118 118),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3317,Z7271,Z3317,Z3317⟩⟩,⟨⟨(R (R u79 Z757 79) u111 111),Z4692,(R (R u79 Z757 79) u111 111),(R (R u79 Z757 79) u111 111)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R (R Z5390 u42 42) u86 86) u106 106),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2756,Z6747,Z2756,Z2756⟩,⟨Z3538,(R Z7450 u116 116),Z3538,Z3538⟩⟩⟩,⟨⟨⟨Z152,Z3769,(R (R Z7695 u94 94) u118 118),Z152⟩,⟨(R Z1151 u24 24),(R (R (R Z4995 u42 42) u76 76) u106 106),(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨Z1977,Z5724,Z1977,Z1977⟩,⟨(R Z3017 u106 106),Z7052,(R Z3017 u106 106),(R Z3017 u106 106)⟩⟩,⟨⟨(R u88 (R u70 Z393 70) 88),(R (R Z4056 u76 76) u84 84),(R u88 (R u70 Z393 70) 88),(R u88 (R u70 Z393 70) 88)⟩,⟨Z1328,(R Z5152 u36 36),Z1328,Z1328⟩,⟨Z2330,(R (R Z5852 u42 42) u106 106),Z2330,Z2330⟩,⟨Z3198,Z7173,Z3198,Z3198⟩⟩,⟨⟨(R u15 Z634 15),(R (R Z4393 u42 42) u106 106),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1493,(R Z5282 u84 84),Z1493,Z1493⟩,⟨Z2541,Z6535,Z2541,Z2541⟩,⟨Z3394,Z7303,Z3394,Z3394⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R (R (R Z4777 u42 42) u84 84) u106 106),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R Z1763 u106 106),(R (R Z5481 u42 42) u106 106),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u63 Z2811 63),(R Z6768 u94 94),(R u63 Z2811 63),(R u63 Z2811 63)⟩,⟨Z3589,(R Z7567 u94 94),Z3589,Z3589⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3598,(R Z7580 u94 94),(R u1 Z5 1)⟩,⟨Z864,(R Z4798 u86 86),Z864,Z864⟩,⟨(R Z1789 u36 36),(R (R Z5493 u42 42) u106 106),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u127 Z2834 127),(R Z6777 u118 118),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R Z165 u36 36),Z3794,(R (R Z7702 u94 94) u116 116),(R Z165 u36 36)⟩,⟨(R u88 Z1159 88),(R Z5009 u76 76),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨Z2016,(R (R Z5735 u42 42) u106 106),Z2016,Z2016⟩,⟨(R u63 Z3025 63),Z7058,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u1 Z414 1),(R (R (R Z4094 u42 42) u76 76) u106 106),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R Z1336 u94 94),Z5159,(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨(R Z2344 u111 111),Z5915,(R Z2344 u111 111),(R Z2344 u111 111)⟩,⟨Z3215,(R Z7185 u116 116),Z3215,Z3215⟩⟩,⟨⟨(R u79 Z648 79),Z4440,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1499,(R Z5289 u84 84),Z1499,Z1499⟩,⟨(R u49 Z2546 49),(R Z6559 u116 116),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3417,Z7322,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3642,Z7604,(R u65 Z27 65)⟩,⟨Z940,(R Z4867 u36 36),Z940,Z940⟩,⟨Z1859,(R (R Z5566 u42 42) u106 106),Z1859,Z1859⟩,⟨(R u40 Z2873 40),Z6817,(R u40 Z2873 40),(R u40 Z2873 40)⟩⟩,⟨⟨(R u70 (R u65 Z225 65) 70),Z3829,(R Z7729 u94 94),(R u70 (R u65 Z225 65) 70)⟩,⟨Z1248,(R Z5034 u76 76),Z1248,Z1248⟩,⟨Z2083,(R Z5765 u36 36),Z2083,Z2083⟩,⟨Z3086,(R Z7104 u116 116),Z3086,Z3086⟩⟩,⟨⟨Z470,Z4180,Z470,Z470⟩,⟨Z1381,(R (R Z5205 u84 84) u86 86),Z1381,Z1381⟩,⟨Z2383,(R Z6127 u94 94),Z2383,Z2383⟩,⟨(R u63 Z3247 63),(R Z7227 u94 94),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R Z697 u6 6),Z4522,(R Z697 u6 6),(R Z697 u6 6)⟩,⟨Z1516,(R Z5328 u86 86),Z1516,Z1516⟩,⟨(R u113 Z2633 113),Z6659,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3462,(R Z7359 u116 116),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3696,(R Z7638 u94 94),(R u65 Z65 65)⟩,⟨Z985,(R (R (R Z4927 u36 36) u76 76) u84 84),Z985,Z985⟩,⟨Z1900,(R (R Z5625 u42 42) u106 106),Z1900,Z1900⟩,⟨(R u113 Z2947 113),Z6840,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R (R u70 Z297 70) u86 86),Z3868,Z7765,(R (R u70 Z297 70) u86 86)⟩,⟨Z1289,(R (R Z5063 u36 36) u84 84),Z1289,Z1289⟩,⟨Z2217,(R (R Z5796 u42 42) u106 106),Z2217,Z2217⟩,⟨(R Z3119 u116 116),(R Z7123 u94 94),(R Z3119 u116 116),(R Z3119 u116 116)⟩⟩,⟨⟨(R u15 Z513 15),(R Z4244 u84 84),(R u15 Z513 15),(R u15 Z513 15)⟩,⟨Z1405,(R Z5236 u84 84),Z1405,Z1405⟩,⟨(R u112 (R (R Z2505 u104 104) u111 111) 112),(R Z6227 u118 118),(R u112 (R (R Z2505 u104 104) u111 111) 112),(R u112 (R (R Z2505 u104 104) u111 111) 112)⟩,⟨(R u63 Z3273 63),Z7249,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u15 Z737 15),(R (R Z4622 u42 42) u106 106),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R Z1627 u24 24),(R Z5371 u86 86),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u49 Z2701 49),Z6732,(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3515,(R Z7435 u94 94),Z3515,Z3515⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3735,Z7681,(R u65 Z118 65)⟩,⟨Z1081,(R Z4968 u76 76),Z1081,Z1081⟩,⟨Z1930,Z5707,Z1930,Z1930⟩,⟨Z2992,(R Z6882 u116 116),Z2992,Z2992⟩⟩,⟨⟨(R u79 Z341 79),(R Z4010 u36 36),(R Z7841 u116 116),(R u79 Z341 79)⟩,⟨Z1305,(R (R Z5120 u42 42) u106 106),Z1305,Z1305⟩,⟨Z2276,Z5823,Z2276,Z2276⟩,⟨(R u127 Z3165 127),(R Z7150 u118 118),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z585,(R Z4304 u86 86),Z585,Z585⟩,⟨(R (R Z1444 u76 76) u84 84),(R Z5267 u84 84),(R (R Z1444 u76 76) u84 84),(R (R Z1444 u76 76) u84 84)⟩,⟨(R u113 Z2529 113),(R Z6487 u118 118),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3323,(R Z7287 u116 116),Z3323,Z3323⟩⟩,⟨⟨(R u15 Z764 15),Z4732,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z1712,(R (R (R Z5402 u42 42) u86 86) u106 106),Z1712,Z1712⟩,⟨Z2768,(R Z6753 u94 94),Z2768,Z2768⟩,⟨Z3557,(R Z7465 u116 116),Z3557,Z3557⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3615,(R (R Z7585 u94 94) u116 116),(R u1 Z9 1)⟩,⟨Z887,(R (R Z4819 u42 42) u106 106),Z887,Z887⟩,⟨Z1799,(R (R Z5535 u42 42) u106 106),Z1799,Z1799⟩,⟨(R u127 Z2846 127),(R Z6782 u94 94),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R Z189 u76 76),Z3800,(R Z7708 u94 94),(R Z189 u76 76)⟩,⟨Z1181,(R (R Z5013 u36 36) u76 76),Z1181,Z1181⟩,⟨(R (R Z2027 u104 104) u111 111),Z5746,(R (R Z2027 u104 104) u111 111),(R (R Z2027 u104 104) u111 111)⟩,⟨(R u127 Z3051 127),Z7069,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4122 u84 84),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R Z1340 u94 94),(R (R Z5175 u42 42) u106 106),(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨Z2356,(R Z5987 u94 94),Z2356,Z2356⟩,⟨(R (R Z3228 u94 94) u118 118),(R Z7191 u94 94),(R (R Z3228 u94 94) u118 118),(R (R Z3228 u94 94) u118 118)⟩⟩,⟨⟨(R u79 Z659 79),Z4460,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1504,(R (R (R Z5293 u42 42) u84 84) u106 106),Z1504,Z1504⟩,⟨(R u49 Z2550 49),Z6583,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3433,Z7334,Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3649,(R Z7621 u118 118),(R u65 Z31 65)⟩,⟨(R Z964 u84 84),(R (R Z4884 u42 42) u106 106),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R Z1868 u116 116),(R (R Z5571 u42 42) u106 106),(R Z1868 u116 116),(R Z1868 u116 116)⟩,⟨Z2912,(R Z6826 u116 116),Z2912,Z2912⟩⟩,⟨⟨(R u65 Z237 65),Z3843,Z7733,(R u65 Z237 65)⟩,⟨Z1260,(R (R (R Z5040 u42 42) u76 76) u106 106),Z1260,Z1260⟩,⟨(R Z2108 u42 42),(R (R (R Z5771 u36 36) u42 42) u106 106),(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨Z3094,Z7108,Z3094,Z3094⟩⟩,⟨⟨(R Z483 u42 42),(R Z4204 u84 84),(R Z483 u42 42),(R Z483 u42 42)⟩,⟨Z1392,(R (R Z5212 u36 36) u84 84),Z1392,Z1392⟩,⟨(R u112 Z2390 112),(R Z6159 u116 116),(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨(R u127 Z3252 127),(R Z7235 u116 116),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u70 Z708 70),Z4550,(R u70 Z708 70),(R u70 Z708 70)⟩,⟨Z1520,(R (R (R Z5333 u42 42) u86 86) u106 106),Z1520,Z1520⟩,⟨Z2652,Z6671,Z2652,Z2652⟩,⟨Z3488,(R Z7389 u116 116),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3703,(R Z7642 u94 94),(R u65 Z69 65)⟩,⟨(R Z992 u24 24),(R (R Z4934 u76 76) u84 84),(R Z992 u24 24),(R Z992 u24 24)⟩,⟨Z1911,(R Z5653 u36 36),Z1911,Z1911⟩,⟨(R u113 Z2956 113),Z6847,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u15 Z305 15),Z3876,Z7775,(R u15 Z305 15)⟩,⟨Z1293,(R Z5068 u84 84),Z1293,Z1293⟩,⟨(R Z2236 u111 111),(R (R Z5801 u42 42) u106 106),(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨(R u63 Z3127 63),(R Z7127 u94 94),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u15 Z531 15),(R Z4258 u86 86),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1409,(R (R (R Z5240 u42 42) u84 84) u106 106),Z1409,Z1409⟩,⟨(R u49 Z2514 49),(R Z6287 u118 118),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u127 Z3294 127),Z7256,(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R u79 Z743 79),(R (R Z4656 u42 42) u106 106),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R Z1631 u24 24),(R (R Z5376 u36 36) u86 86),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u49 Z2713 49),(R Z6737 u94 94),(R u49 Z2713 49),(R u49 Z2713 49)⟩,⟨Z3525,(R Z7440 u94 94),Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3745,(R (R Z7685 u116 116) u118 118),(R u65 Z129 65)⟩,⟨(R Z1098 u24 24),(R (R Z4981 u36 36) u76 76),(R Z1098 u24 24),(R Z1098 u24 24)⟩,⟨(R u40 Z1938 40),(R Z5712 u36 36),(R u40 Z1938 40),(R u40 Z1938 40)⟩,⟨Z3006,Z7040,Z3006,Z3006⟩⟩,⟨⟨Z349,(R (R Z4022 u42 42) u106 106),(R Z7848 u118 118),Z349⟩,⟨Z1310,Z5137,Z1310,Z1310⟩,⟨Z2300,(R (R Z5840 u42 42) u106 106),Z2300,Z2300⟩,⟨Z3182,Z7162,Z3182,Z3182⟩⟩,⟨⟨Z590,(R Z4310 u86 86),Z590,Z590⟩,⟨Z1452,(R (R Z5272 u36 36) u84 84),Z1452,Z1452⟩,⟨(R u113 Z2533 113),(R Z6519 u94 94),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3327,(R Z7292 u118 118),Z3327,Z3327⟩⟩,⟨⟨(R u112 (R u79 Z788 79) 112),(R Z4749 u76 76),(R u112 (R u79 Z788 79) 112),(R u112 (R u79 Z788 79) 112)⟩,⟨(R (R Z1736 u36 36) u42 42),(R (R Z5424 u42 42) u106 106),(R (R Z1736 u36 36) u42 42),(R (R Z1736 u36 36) u42 42)⟩,⟨Z2775,Z6759,Z2775,Z2775⟩,⟨Z3563,(R Z7481 u118 118),Z3563,Z3563⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3619,Z7589,(R u65 Z19 65)⟩,⟨(R (R Z911 u84 84) u86 86),(R Z4839 u36 36),(R (R Z911 u84 84) u86 86),(R (R Z911 u84 84) u86 86)⟩,⟨Z1812,(R Z5548 u36 36),Z1812,Z1812⟩,⟨(R u127 Z2852 127),Z6789,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R (R Z193 u76 76) u84 84),Z3814,(R (R Z7720 u94 94) u116 116),(R (R Z193 u76 76) u84 84)⟩,⟨(R u88 Z1228 88),(R (R Z5019 u36 36) u76 76),(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨(R u40 Z2034 40),(R (R (R Z5754 u36 36) u42 42) u106 106),(R u40 Z2034 40),(R u40 Z2034 40)⟩,⟨(R u127 Z3062 127),Z7074,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u65 Z446 65),Z4138,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1363,(R (R Z5194 u84 84) u86 86),Z1363,Z1363⟩,⟨(R (R Z2369 u42 42) u48 48),Z6011,(R (R Z2369 u42 42) u48 48),(R (R Z2369 u42 42) u48 48)⟩,⟨(R u63 Z3234 63),Z7197,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z677,Z4478,Z677,Z677⟩,⟨Z1508,(R Z5298 u84 84),Z1508,Z1508⟩,⟨(R u113 Z2577 113),Z6607,(R u113 Z2577 113),(R u113 Z2577 113)⟩,⟨Z3445,(R Z7343 u94 94),Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3665,(R Z7628 u118 118),(R u1 Z38 1)⟩,⟨Z969,Z4902,Z969,Z969⟩,⟨Z1873,Z5600,Z1873,Z1873⟩,⟨(R u49 Z2921 49),(R Z6831 u94 94),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u70 Z277 70),Z3854,(R Z7746 u118 118),(R u70 Z277 70)⟩,⟨Z1267,(R Z5054 u76 76),Z1267,Z1267⟩,⟨(R Z2130 u106 106),(R Z5781 u36 36),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨Z3100,Z7114,Z3100,Z3100⟩⟩,⟨⟨Z502,(R Z4222 u84 84),Z502,Z502⟩,⟨Z1397,(R Z5224 u84 84),Z1397,Z1397⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6167,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3261 127),(R Z7239 u94 94),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u15 Z726 15),(R (R (R Z4563 u36 36) u42 42) u106 106),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5341 u86 86),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2662,(R Z6691 u116 116),Z2662,Z2662⟩,⟨Z3495,Z7413,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3719,Z7655,(R u1 Z89 1)⟩,⟨Z1046,(R (R Z4940 u76 76) u86 86),Z1046,Z1046⟩,⟨Z1920,(R Z5664 u36 36),Z1920,Z1920⟩,⟨Z2969,Z6862,Z2969,Z2969⟩⟩,⟨⟨(R u15 Z315 15),Z3881,(R Z7806 u118 118),(R u15 Z315 15)⟩,⟨Z1297,(R Z5076 u86 86),Z1297,Z1297⟩,⟨(R Z2241 u111 111),Z5810,(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨(R u63 Z3140 63),(R Z7134 u116 116),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u79 Z556 79),(R Z4270 u86 86),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1413,(R Z5250 u84 84),Z1413,Z1413⟩,⟨(R u49 Z2519 49),Z6347,(R u49 Z2519 49),(R u49 Z2519 49)⟩,⟨(R u127 (R u112 Z3298 112) 127),Z7268,(R u127 (R u112 Z3298 112) 127),(R u127 (R u112 Z3298 112) 127)⟩⟩,⟨⟨(R u79 Z748 79),(R (R Z4668 u42 42) u106 106),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5381 u36 36) u86 86),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2743 113),Z6744,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3531,Z7445,Z3531,Z3531⟩⟩⟩,⟨⟨⟨Z146,Z3763,(R Z7691 u94 94),Z146⟩,⟨Z1129,(R Z4989 u76 76),Z1129,Z1129⟩,⟨(R u70 Z1959 70),(R (R Z5718 u42 42) u106 106),(R u70 Z1959 70),(R u70 Z1959 70)⟩,⟨(R Z3014 u106 106),Z7045,(R Z3014 u106 106),(R Z3014 u106 106)⟩⟩,⟨⟨(R u88 (R u70 Z382 70) 88),Z4046,(R u88 (R u70 Z382 70) 88),(R u88 (R u70 Z382 70) 88)⟩,⟨Z1322,(R Z5148 u36 36),Z1322,Z1322⟩,⟨Z2326,(R (R Z5845 u42 42) u106 106),Z2326,Z2326⟩,⟨Z3195,(R (R Z7170 u116 116) u118 118),Z3195,Z3195⟩⟩,⟨⟨(R u15 Z621 15),(R (R Z4344 u42 42) u106 106),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1490,(R Z5277 u84 84),Z1490,Z1490⟩,⟨(R u113 Z2537 113),(R (R Z6527 u94 94) u118 118),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3357,Z7297,Z3357,Z3357⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R (R Z4774 u36 36) u84 84),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R Z1760 u106 106),(R Z5465 u36 36),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2779,Z6763,Z2779,Z2779⟩,⟨Z3577,(R (R Z7486 u116 116) u118 118),Z3577,Z3577⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3635,(R Z7594 u116 116),(R u65 Z23 65)⟩,⟨Z917,(R Z4859 u36 36),Z917,Z917⟩,⟨Z1817,Z5556,Z1817,Z1817⟩,⟨(R u40 Z2862 40),(R Z6807 u94 94),(R u40 Z2862 40),(R u40 Z2862 40)⟩⟩,⟨⟨(R u1 Z211 1),Z3823,(R (R Z7725 u94 94) u118 118),(R u1 Z211 1)⟩,⟨(R u88 (R Z1232 u86 86) 88),(R Z5026 u76 76),(R u88 (R Z1232 u86 86) 88),(R u88 (R Z1232 u86 86) 88)⟩,⟨(R (R u40 (R Z2052 u36 36) 40) u48 48),(R Z5759 u36 36),(R (R u40 (R Z2052 u36 36) 40) u48 48),(R (R u40 (R Z2052 u36 36) 40) u48 48)⟩,⟨Z3073,Z7081,Z3073,Z3073⟩⟩,⟨⟨(R u65 Z452 65),Z4160,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1370,(R (R (R Z5198 u36 36) u84 84) u86 86),Z1370,Z1370⟩,⟨(R (R Z2374 u42 42) u48 48),Z6027,(R (R Z2374 u42 42) u48 48),(R (R Z2374 u42 42) u48 48)⟩,⟨(R u63 Z3239 63),Z7215,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R Z693 u6 6),Z4494,(R Z693 u6 6),(R Z693 u6 6)⟩,⟨Z1512,(R Z5311 u84 84),Z1512,Z1512⟩,⟨(R u49 Z2597 49),(R Z6619 u116 116),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3455,(R (R Z7350 u94 94) u116 116),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3690,(R Z7632 u118 118),(R u1 Z45 1)⟩,⟨Z978,(R (R (R Z4921 u76 76) u84 84) u86 86),Z978,Z978⟩,⟨Z1894,(R Z5608 u36 36),Z1894,Z1894⟩,⟨(R u49 Z2932 49),(R (R Z6836 u94 94) u116 116),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u70 Z291 70),Z3861,Z7758,(R u70 Z291 70)⟩,⟨Z1285,(R Z5058 u84 84),Z1285,Z1285⟩,⟨Z2135,(R (R Z5789 u42 42) u106 106),Z2135,Z2135⟩,⟨Z3110,(R Z7118 u94 94),Z3110,Z3110⟩⟩,⟨⟨(R (R Z509 u76 76) u106 106),(R (R (R Z4227 u42 42) u84 84) u106 106),(R (R Z509 u76 76) u106 106),(R (R Z509 u76 76) u106 106)⟩,⟨Z1401,(R (R (R Z5228 u42 42) u84 84) u106 106),Z1401,Z1401⟩,⟨(R u112 (R (R Z2501 u104 104) u111 111) 112),Z6211,(R u112 (R (R Z2501 u104 104) u111 111) 112),(R u112 (R (R Z2501 u104 104) u111 111) 112)⟩,⟨(R u63 Z3266 63),(R Z7244 u94 94),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u15 Z731 15),(R (R Z4596 u42 42) u106 106),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5354 u86 86),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R Z2671 u36 36),(R Z6707 u116 116),(R Z2671 u36 36),(R Z2671 u36 36)⟩,⟨Z3505,Z7424,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3727,Z7677,(R u1 Z104 1)⟩,⟨(R Z1071 u86 86),(R (R (R (R Z4945 u42 42) u76 76) u86 86) u106 106),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨(R u40 Z1925 40),Z5679,(R u40 Z1925 40),(R u40 Z1925 40)⟩,⟨(R Z2988 u42 42),(R Z6875 u116 116),(R Z2988 u42 42),(R Z2988 u42 42)⟩⟩,⟨⟨(R u79 Z331 79),Z3885,(R (R Z7815 u116 116) u118 118),(R u79 Z331 79)⟩,⟨Z1301,(R (R Z5095 u42 42) u106 106),Z1301,Z1301⟩,⟨(R (R (R Z2264 u36 36) u42 42) u48 48),(R (R Z5818 u42 42) u106 106),(R (R (R Z2264 u36 36) u42 42) u48 48),(R (R (R Z2264 u36 36) u42 42) u48 48)⟩,⟨(R u127 Z3154 127),(R Z7143 u118 118),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z576,(R (R (R Z4288 u42 42) u86 86) u106 106),Z576,Z576⟩,⟨Z1427,(R Z5259 u84 84),Z1427,Z1427⟩,⟨(R u113 Z2525 113),(R Z6443 u118 118),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3318,(R Z7280 u116 116),Z3318,Z3318⟩⟩,⟨⟨(R u15 Z759 15),Z4698,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R (R Z5397 u42 42) u86 86) u106 106),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2757,Z6748,Z2757,Z2757⟩,⟨Z3539,(R Z7451 u118 118),Z3539,Z3539⟩⟩⟩,⟨⟨⟨Z155,Z3771,(R Z7696 u94 94),Z155⟩,⟨(R Z1153 u24 24),(R Z5001 u76 76),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R u40 Z1978 40),(R (R Z5725 u42 42) u106 106),(R u40 Z1978 40),(R u40 Z1978 40)⟩,⟨Z3018,Z7053,Z3018,Z3018⟩⟩,⟨⟨(R u88 Z396 88),(R (R Z4058 u76 76) u86 86),(R u88 Z396 88),(R u88 Z396 88)⟩,⟨Z1329,(R Z5154 u36 36),Z1329,Z1329⟩,⟨Z2338,Z5854,Z2338,Z2338⟩,⟨Z3199,Z7175,Z3199,Z3199⟩⟩,⟨⟨Z643,(R (R Z4395 u42 42) u106 106),Z643,Z643⟩,⟨(R Z1494 u94 94),(R Z5283 u84 84),(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨(R u49 Z2542 49),Z6539,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3395,(R Z7304 u116 116),Z3395,Z3395⟩⟩,⟨⟨(R u113 (R u65 Z847 65) 113),(R Z4787 u86 86),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨Z1765,(R (R Z5488 u42 42) u106 106),Z1765,Z1765⟩,⟨(R u63 Z2814 63),Z6769,(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3591,Z7573,Z3591,Z3591⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3602,(R Z7582 u94 94),(R u1 Z6 1)⟩,⟨Z875,(R (R Z4806 u42 42) u106 106),Z875,Z875⟩,⟨Z1796,Z5507,Z1796,Z1796⟩,⟨(R u127 Z2837 127),Z6778,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R Z167 u36 36),Z3795,(R (R Z7703 u94 94) u118 118),(R Z167 u36 36)⟩,⟨(R u88 Z1161 88),(R Z5010 u76 76),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z2019,(R (R Z5736 u42 42) u106 106),Z2019,Z2019⟩,⟨(R u63 Z3037 63),(R Z7065 u116 116),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u1 Z415 1),(R (R (R Z4096 u42 42) u76 76) u106 106),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R Z1337 u94 94),(R (R Z5165 u42 42) u106 106),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨(R Z2345 u111 111),(R Z5943 u116 116),(R Z2345 u111 111),(R Z2345 u111 111)⟩,⟨(R Z3224 u118 118),(R Z7186 u118 118),(R Z3224 u118 118),(R Z3224 u118 118)⟩⟩,⟨⟨(R u79 Z656 79),(R (R Z4444 u42 42) u106 106),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1501,(R Z5290 u84 84),Z1501,Z1501⟩,⟨(R u49 Z2547 49),(R Z6563 u118 118),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3418,(R Z7330 u118 118),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3644,(R Z7610 u118 118),(R u65 Z28 65)⟩,⟨Z941,(R (R Z4869 u42 42) u106 106),Z941,Z941⟩,⟨(R (R Z1865 u104 104) u116 116),(R (R Z5567 u42 42) u106 106),(R (R Z1865 u104 104) u116 116),(R (R Z1865 u104 104) u116 116)⟩,⟨(R u40 Z2876 40),(R Z6818 u94 94),(R u40 Z2876 40),(R u40 Z2876 40)⟩⟩,⟨⟨(R u70 (R u65 Z226 65) 70),Z3830,(R (R (R Z7730 u94 94) u116 116) u118 118),(R u70 (R u65 Z226 65) 70)⟩,⟨Z1256,(R (R (R Z5036 u42 42) u76 76) u106 106),Z1256,Z1256⟩,⟨(R Z2104 u42 42),(R Z5767 u36 36),(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨Z3087,(R Z7105 u118 118),Z3087,Z3087⟩⟩,⟨⟨Z471,Z4186,Z471,Z471⟩,⟨Z1387,(R (R Z5206 u84 84) u86 86),Z1387,Z1387⟩,⟨Z2384,Z6131,Z2384,Z2384⟩,⟨(R u127 Z3248 127),Z7228,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u70 Z702 70),(R (R Z4528 u42 42) u106 106),(R u70 Z702 70),(R u70 Z702 70)⟩,⟨Z1517,(R Z5329 u86 86),Z1517,Z1517⟩,⟨(R u113 Z2634 113),(R Z6663 u116 116),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3463,(R Z7360 u118 118),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3697,(R Z7639 u94 94),(R u70 (R u65 Z66 65) 70)⟩,⟨Z986,(R (R Z4928 u76 76) u84 84),Z986,Z986⟩,⟨Z1901,Z5630,Z1901,Z1901⟩,⟨(R u113 Z2952 113),Z6844,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R (R u70 Z298 70) u86 86),Z3873,(R (R Z7766 u116 116) u118 118),(R (R u70 Z298 70) u86 86)⟩,⟨Z1290,(R Z5064 u84 84),Z1290,Z1290⟩,⟨Z2219,(R (R Z5797 u42 42) u106 106),Z2219,Z2219⟩,⟨(R Z3122 u116 116),(R Z7124 u94 94),(R Z3122 u116 116),(R Z3122 u116 116)⟩⟩,⟨⟨(R u15 Z517 15),(R Z4248 u84 84),(R u15 Z517 15),(R u15 Z517 15)⟩,⟨Z1406,(R (R Z5237 u36 36) u84 84),Z1406,Z1406⟩,⟨(R u49 Z2509 49),Z6231,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3291 127),Z7253,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u15 Z739 15),(R (R Z4624 u42 42) u106 106),(R u15 Z739 15),(R u15 Z739 15)⟩,⟨(R Z1628 u24 24),(R (R Z5373 u36 36) u86 86),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u49 Z2706 49),Z6733,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3517,(R Z7436 u94 94),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3739,(R Z7682 u116 116),(R u65 Z126 65)⟩,⟨Z1083,(R (R Z4969 u36 36) u76 76),Z1083,Z1083⟩,⟨Z1932,(R Z5708 u36 36),Z1932,Z1932⟩,⟨Z2995,(R Z6883 u118 118),Z2995,Z2995⟩⟩,⟨⟨(R u79 Z343 79),Z4016,(R Z7842 u118 118),(R u79 Z343 79)⟩,⟨Z1306,Z5127,Z1306,Z1306⟩,⟨(R u112 Z2285 112),Z5835,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨(R u127 Z3166 127),Z7151,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z586,(R Z4306 u86 86),Z586,Z586⟩,⟨(R (R Z1445 u76 76) u84 84),(R (R Z5268 u36 36) u84 84),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨(R u113 Z2530 113),(R Z6495 u94 94),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3324,(R Z7288 u118 118),Z3324,Z3324⟩⟩,⟨⟨(R u15 Z766 15),(R Z4738 u76 76),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R (R Z1733 u36 36) u42 42),(R Z5407 u86 86),(R (R Z1733 u36 36) u42 42),(R (R Z1733 u36 36) u42 42)⟩,⟨Z2769,Z6754,Z2769,Z2769⟩,⟨Z3559,(R Z7466 u118 118),Z3559,Z3559⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3616,(R (R Z7586 u94 94) u118 118),(R u1 Z12 1)⟩,⟨Z888,Z4823,Z888,Z888⟩,⟨Z1800,(R Z5542 u36 36),Z1800,Z1800⟩,⟨(R u127 Z2847 127),Z6783,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R Z190 u84 84),Z3810,(R (R Z7709 u94 94) u116 116),(R Z190 u84 84)⟩,⟨(R u88 Z1216 88),(R (R (R (R Z5014 u36 36) u42 42) u76 76) u106 106),(R u88 Z1216 88),(R u88 Z1216 88)⟩,⟨(R (R Z2028 u104 104) u111 111),Z5750,(R (R Z2028 u104 104) u111 111),(R (R Z2028 u104 104) u111 111)⟩,⟨(R u127 Z3056 127),Z7070,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4124 u84 84),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1341,(R (R Z5176 u42 42) u106 106),Z1341,Z1341⟩,⟨Z2357,Z5995,Z2357,Z2357⟩,⟨(R (R Z3229 u94 94) u118 118),Z7192,(R (R Z3229 u94 94) u118 118),(R (R Z3229 u94 94) u118 118)⟩⟩,⟨⟨(R u79 Z660 79),Z4466,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1505,(R (R (R Z5295 u42 42) u84 84) u106 106),Z1505,Z1505⟩,⟨(R u49 Z2551 49),(R Z6591 u116 116),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3434,Z7338,Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3651,(R Z7625 u118 118),(R u65 Z34 65)⟩,⟨(R Z965 u84 84),(R (R Z4886 u42 42) u106 106),(R Z965 u84 84),(R Z965 u84 84)⟩,⟨(R (R Z1869 u104 104) u116 116),Z5585,(R (R Z1869 u104 104) u116 116),(R (R Z1869 u104 104) u116 116)⟩,⟨(R u49 Z2914 49),(R Z6827 u118 118),(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨(R u65 Z238 65),Z3845,(R Z7739 u118 118),(R u65 Z238 65)⟩,⟨Z1262,(R (R (R Z5041 u42 42) u76 76) u106 106),Z1262,Z1262⟩,⟨Z2109,(R (R (R Z5772 u36 36) u42 42) u106 106),Z2109,Z2109⟩,⟨Z3095,Z7109,Z3095,Z3095⟩⟩,⟨⟨(R Z484 u42 42),(R Z4206 u84 84),(R Z484 u42 42),(R Z484 u42 42)⟩,⟨Z1393,(R Z5213 u84 84),Z1393,Z1393⟩,⟨Z2394,(R Z6162 u118 118),Z2394,Z2394⟩,⟨(R u127 Z3253 127),(R Z7236 u118 118),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u70 Z712 70),(R Z4557 u36 36),(R u70 Z712 70),(R u70 Z712 70)⟩,⟨Z1522,(R Z5334 u86 86),Z1522,Z1522⟩,⟨Z2654,Z6675,Z2654,Z2654⟩,⟨Z3489,(R (R Z7395 u116 116) u118 118),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3704,Z7643,(R u65 Z70 65)⟩,⟨Z1023,(R (R Z4935 u76 76) u84 84),Z1023,Z1023⟩,⟨Z1912,Z5654,Z1912,Z1912⟩,⟨(R u113 Z2958 113),Z6855,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u15 Z308 15),Z3877,(R Z7785 u118 118),(R u15 Z308 15)⟩,⟨Z1294,(R Z5071 u84 84),Z1294,Z1294⟩,⟨(R Z2237 u111 111),Z5802,(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨(R u63 Z3128 63),Z7129,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u79 Z550 79),(R Z4262 u86 86),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1410,(R Z5245 u84 84),Z1410,Z1410⟩,⟨(R u49 Z2515 49),Z6319,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u127 Z3295 127),(R Z7263 u118 118),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u79 Z744 79),(R (R Z4661 u42 42) u106 106),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u88 Z1649 88),(R (R Z5377 u36 36) u86 86),(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨(R u49 Z2719 49),Z6738,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3527,(R (R Z7441 u94 94) u116 116),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3746,(R Z7687 u118 118),(R u65 Z130 65)⟩,⟨(R (R Z1099 u6 6) u24 24),(R Z4982 u76 76),(R (R Z1099 u6 6) u24 24),(R (R Z1099 u6 6) u24 24)⟩,⟨Z1941,(R Z5715 u36 36),Z1941,Z1941⟩,⟨Z3009,Z7041,Z3009,Z3009⟩⟩,⟨⟨Z353,(R (R Z4024 u42 42) u106 106),(R Z7850 u116 116),Z353⟩,⟨Z1316,(R Z5138 u36 36),Z1316,Z1316⟩,⟨Z2314,(R (R Z5841 u42 42) u106 106),Z2314,Z2314⟩,⟨Z3183,(R Z7165 u118 118),Z3183,Z3183⟩⟩,⟨⟨Z591,(R Z4311 u86 86),Z591,Z591⟩,⟨Z1467,(R (R Z5274 u36 36) u84 84),Z1467,Z1467⟩,⟨(R u113 Z2534 113),(R (R Z6521 u94 94) u116 116),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3328,Z7294,Z3328,Z3328⟩⟩,⟨⟨(R u79 Z792 79),(R Z4758 u36 36),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R Z1737 u42 42),(R (R Z5436 u42 42) u106 106),(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨Z2776,Z6760,Z2776,Z2776⟩,⟨Z3572,Z7482,Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3620,Z7591,(R u65 Z20 65)⟩,⟨(R (R Z913 u84 84) u86 86),(R Z4849 u36 36),(R (R Z913 u84 84) u86 86),(R (R Z913 u84 84) u86 86)⟩,⟨Z1813,(R Z5550 u36 36),Z1813,Z1813⟩,⟨Z2855,(R Z6790 u116 116),Z2855,Z2855⟩⟩,⟨⟨Z194,Z3816,(R (R Z7721 u94 94) u118 118),Z194⟩,⟨(R u88 (R (R Z1229 u84 84) u86 86) 88),(R (R Z5020 u36 36) u76 76),(R u88 (R (R Z1229 u84 84) u86 86) 88),(R u88 (R (R Z1229 u84 84) u86 86) 88)⟩,⟨(R u40 Z2040 40),(R Z5755 u36 36),(R u40 Z2040 40),(R u40 Z2040 40)⟩,⟨(R u127 Z3063 127),Z7078,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u65 Z447 65),Z4142,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1364,(R (R Z5195 u84 84) u86 86),Z1364,Z1364⟩,⟨(R (R Z2370 u42 42) u48 48),Z6015,(R (R Z2370 u42 42) u48 48),(R (R Z2370 u42 42) u48 48)⟩,⟨(R u63 Z3235 63),Z7198,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨Z683,Z4482,Z683,Z683⟩,⟨Z1509,(R Z5300 u84 84),Z1509,Z1509⟩,⟨(R (R Z2593 u116 116) u118 118),Z6611,(R (R Z2593 u116 116) u118 118),(R (R Z2593 u116 116) u118 118)⟩,⟨Z3451,(R Z7344 u94 94),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3666,Z7629,(R u1 Z39 1)⟩,⟨Z972,(R (R Z4905 u76 76) u86 86),Z972,Z972⟩,⟨Z1880,Z5605,Z1880,Z1880⟩,⟨(R u49 Z2927 49),(R Z6833 u94 94),(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u70 Z284 70),Z3858,Z7747,(R u70 Z284 70)⟩,⟨Z1273,(R Z5055 u76 76),Z1273,Z1273⟩,⟨(R Z2131 u106 106),(R Z5786 u36 36),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨Z3101,(R Z7115 u116 116),Z3101,Z3101⟩⟩,⟨⟨(R Z506 u76 76),(R Z4224 u84 84),(R Z506 u76 76),(R Z506 u76 76)⟩,⟨Z1398,(R (R Z5225 u36 36) u84 84),Z1398,Z1398⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6195,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 (R Z3263 u111 111) 127),(R Z7240 u94 94),(R u127 (R Z3263 u111 111) 127),(R u127 (R Z3263 u111 111) 127)⟩⟩,⟨⟨(R u15 Z727 15),(R (R (R Z4564 u36 36) u42 42) u106 106),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R (R Z5345 u42 42) u86 86) u106 106),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2665,(R Z6695 u118 118),Z2665,Z2665⟩,⟨Z3496,(R Z7420 u116 116),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3722,(R Z7657 u116 116),(R u1 Z91 1)⟩,⟨Z1048,(R (R Z4941 u76 76) u86 86),Z1048,Z1048⟩,⟨Z1922,(R (R (R Z5665 u36 36) u42 42) u106 106),Z1922,Z1922⟩,⟨Z2976,(R Z6871 u116 116),Z2976,Z2976⟩⟩,⟨⟨(R u15 Z318 15),Z3882,Z7811,(R u15 Z318 15)⟩,⟨Z1298,(R (R Z5078 u36 36) u86 86),Z1298,Z1298⟩,⟨Z2242,Z5814,Z2242,Z2242⟩,⟨(R u127 Z3151 127),(R Z7135 u118 118),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u79 Z557 79),(R Z4280 u86 86),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1414,(R (R (R Z5251 u42 42) u84 84) u106 106),Z1414,Z1414⟩,⟨(R u49 Z2521 49),Z6411,(R u49 Z2521 49),(R u49 Z2521 49)⟩,⟨(R u127 Z3299 127),(R Z7269 u116 116),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨(R u79 Z749 79),(R (R Z4672 u42 42) u106 106),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R (R Z5383 u42 42) u86 86) u106 106),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2744 113),(R Z6745 u116 116),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3534,Z7447,Z3534,Z3534⟩⟩⟩,⟨⟨⟨Z147,Z3765,(R Z7693 u94 94),Z147⟩,⟨Z1148,(R Z4991 u76 76),Z1148,Z1148⟩,⟨(R u70 Z1968 70),Z5719,(R u70 Z1968 70),(R u70 Z1968 70)⟩,⟨(R Z3015 u106 106),(R Z7050 u116 116),(R Z3015 u106 106),(R Z3015 u106 106)⟩⟩,⟨⟨(R u70 Z390 70),(R Z4050 u76 76),(R u70 Z390 70),(R u70 Z390 70)⟩,⟨Z1323,(R Z5149 u36 36),Z1323,Z1323⟩,⟨Z2328,(R (R Z5850 u42 42) u106 106),Z2328,Z2328⟩,⟨Z3196,(R Z7171 u116 116),Z3196,Z3196⟩⟩,⟨⟨(R u15 Z622 15),Z4374,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1491,(R (R (R Z5278 u42 42) u84 84) u106 106),Z1491,Z1491⟩,⟨(R u113 Z2538 113),(R Z6530 u94 94),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3359,Z7298,Z3359,Z3359⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z4775 u84 84),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1761,(R (R (R Z5466 u36 36) u42 42) u106 106),Z1761,Z1761⟩,⟨Z2806,Z6764,Z2806,Z2806⟩,⟨Z3578,(R Z7487 u116 116),Z3578,Z3578⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3637,(R Z7595 u118 118),(R u65 Z24 65)⟩,⟨Z922,(R Z4860 u36 36),Z922,Z922⟩,⟨Z1846,Z5558,Z1846,Z1846⟩,⟨(R u40 Z2865 40),Z6808,(R u40 Z2865 40),(R u40 Z2865 40)⟩⟩,⟨⟨(R u1 Z212 1),Z3826,(R Z7726 u94 94),(R u1 Z212 1)⟩,⟨(R u88 (R (R Z1234 u84 84) u86 86) 88),(R Z5027 u76 76),(R u88 (R (R Z1234 u84 84) u86 86) 88),(R u88 (R (R Z1234 u84 84) u86 86) 88)⟩,⟨(R u40 (R Z2053 u36 36) 40),(R Z5760 u36 36),(R u40 (R Z2053 u36 36) 40),(R u40 (R Z2053 u36 36) 40)⟩,⟨Z3080,(R Z7096 u94 94),Z3080,Z3080⟩⟩,⟨⟨Z455,(R (R Z4164 u42 42) u106 106),Z455,Z455⟩,⟨Z1371,(R (R Z5199 u84 84) u86 86),Z1371,Z1371⟩,⟨(R u112 Z2376 112),Z6110,(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨(R u63 Z3241 63),(R Z7216 u94 94),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z694,Z4502,Z694,Z694⟩,⟨Z1513,(R Z5312 u84 84),Z1513,Z1513⟩,⟨(R u49 Z2598 49),(R Z6623 u118 118),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3456,(R (R Z7351 u94 94) u118 118),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3691,(R Z7633 u94 94),(R u70 (R u65 Z62 65) 70)⟩,⟨Z979,(R (R Z4923 u76 76) u84 84),Z979,Z979⟩,⟨Z1896,(R (R (R Z5610 u36 36) u42 42) u106 106),Z1896,Z1896⟩,⟨(R u113 Z2940 113),(R (R Z6837 u94 94) u118 118),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R (R u70 Z294 70) u86 86),Z3863,Z7762,(R (R u70 Z294 70) u86 86)⟩,⟨Z1286,(R Z5059 u84 84),Z1286,Z1286⟩,⟨Z2189,Z5793,Z2189,Z2189⟩,⟨Z3113,(R Z7119 u94 94),Z3113,Z3113⟩⟩,⟨⟨(R Z510 u106 106),(R (R (R Z4228 u42 42) u84 84) u106 106),(R Z510 u106 106),(R Z510 u106 106)⟩,⟨Z1402,(R Z5230 u84 84),Z1402,Z1402⟩,⟨(R u112 (R (R Z2502 u104 104) u111 111) 112),Z6215,(R u112 (R (R Z2502 u104 104) u111 111) 112),(R u112 (R (R Z2502 u104 104) u111 111) 112)⟩,⟨(R u63 Z3268 63),(R (R Z7245 u94 94) u116 116),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u15 Z732 15),Z4611,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5362 u86 86),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R Z2672 u36 36),(R Z6709 u118 118),(R Z2672 u36 36),(R Z2672 u36 36)⟩,⟨Z3506,Z7429,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3729,Z7678,(R u65 Z115 65)⟩,⟨(R Z1072 u86 86),(R (R Z4950 u76 76) u86 86),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R u40 Z1926 40),(R (R Z5690 u42 42) u106 106),(R u40 Z1926 40),(R u40 Z1926 40)⟩,⟨(R Z2989 u42 42),(R Z6878 u116 116),(R Z2989 u42 42),(R Z2989 u42 42)⟩⟩,⟨⟨(R u79 Z334 79),Z3886,(R Z7816 u116 116),(R u79 Z334 79)⟩,⟨Z1302,Z5103,Z1302,Z1302⟩,⟨(R (R (R Z2268 u36 36) u42 42) u48 48),(R (R Z5820 u42 42) u106 106),(R (R (R Z2268 u36 36) u42 42) u48 48),(R (R (R Z2268 u36 36) u42 42) u48 48)⟩,⟨(R u127 Z3162 127),Z7144,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z579,(R Z4290 u86 86),Z579,Z579⟩,⟨Z1433,(R (R (R Z5261 u42 42) u84 84) u106 106),Z1433,Z1433⟩,⟨(R u113 Z2526 113),Z6446,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3320,(R Z7281 u118 118),Z3320,Z3320⟩⟩,⟨⟨(R u15 Z760 15),Z4706,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R (R Z5398 u42 42) u86 86) u106 106),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2763,Z6749,Z2763,Z2763⟩,⟨Z3540,Z7452,Z3540,Z3540⟩⟩⟩,⟨⟨⟨Z158,Z3773,(R Z7697 u94 94),Z158⟩,⟨(R Z1154 u24 24),(R (R Z5002 u36 36) u76 76),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R u40 Z1984 40),Z5730,(R u40 Z1984 40),(R u40 Z1984 40)⟩,⟨(R u63 Z3019 63),Z7055,(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨Z406,(R (R Z4060 u76 76) u86 86),Z406,Z406⟩,⟨Z1330,(R Z5155 u36 36),Z1330,Z1330⟩,⟨Z2340,Z5855,Z2340,Z2340⟩,⟨Z3200,Z7176,Z3200,Z3200⟩⟩,⟨⟨(R u79 Z645 79),Z4418,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R Z1495 u94 94),(R Z5284 u84 84),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u49 Z2543 49),Z6547,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3397,(R Z7305 u118 118),Z3397,Z3397⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R (R Z4789 u36 36) u86 86),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R Z1786 u36 36),(R (R Z5489 u42 42) u106 106),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u63 Z2815 63),Z6771,(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3593,(R Z7576 u118 118),Z3593,Z3593⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31938 ok31938)
