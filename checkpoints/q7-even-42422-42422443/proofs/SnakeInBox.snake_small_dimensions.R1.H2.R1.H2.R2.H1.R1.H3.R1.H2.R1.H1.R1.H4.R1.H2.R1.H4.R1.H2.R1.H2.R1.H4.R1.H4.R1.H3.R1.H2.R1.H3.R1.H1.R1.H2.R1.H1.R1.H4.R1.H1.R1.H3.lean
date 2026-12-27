import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1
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
private def s33782 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3490065) (lf 909804095912099852) (lf 57349)) (node (lf 1826971) (lf 1008923977362178134) (lf 990902975944425546) (lf 1826971)) (node (lf 12027664488512300269574) (lf 131955220676686) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 7852630117) (lf 882810540257738772) (lf 7852630117) (lf 7852630117))) (node (node (lf 1122439) (lf 3260743) (lf 945837291111841812) (lf 1122439)) (node (lf 129205167055019) (lf 7896125277042280857616) (lf 129205167055019) (lf 129205167055019)) (node (lf 990904631520952460) (lf 1135024765922148438) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 16040911023) (lf 1099000916571226162) (lf 16040911023) (lf 16040911023))) (node (node (lf 9731956877) (lf 3424633) (lf 9002839863767970807850) (lf 9731956877)) (node (lf 1098981675319574676) (lf 8265060165114212745244) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 51132995510293) (lf 9298086866831360507980) (lf 51132995510293) (lf 51132995510293)) (node (lf 16577880279) (lf 14966161488) (lf 16577880279) (lf 16577880279))) (node (node (lf 6107144219) (lf 1335380) (lf 882808886426894396) (lf 6107144219)) (node (lf 68723570860061) (lf 136347495596072) (lf 68723570860061) (lf 68723570860061)) (node (lf 68725718491165) (lf 9298276029010826690656) (lf 68725718491165) (lf 68725718491165)) (node (lf 1056863) (lf 7748515291257270468616) (lf 1056863) (lf 1056863)))) (node (node (node (lf 1597575) (lf 3178789) (lf 1098955282677858316) (lf 1597575)) (node (lf 12953329821) (lf 7084252365015470014480) (lf 120953527566424) (lf 12953329821)) (node (lf 50033081294923) (lf 131956428636256) (lf 50033081294923) (lf 50033081294923)) (node (lf 1892519) (lf 990873288258060308) (lf 1892519) (lf 1892519))) (node (node (lf 11476885643) (lf 3195219) (lf 765703201487142950) (lf 11476885643)) (node (lf 16040452263) (lf 8855401004873196158992) (lf 16040452263) (lf 16040452263)) (node (lf 1071978770998018190) (lf 981884780365381686) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 7852679219) (lf 1004413780731969604) (lf 7852679219) (lf 7852679219))) (node (node (lf 12013723795) (lf 13087408144) (lf 846774591849726002) (lf 12013723795)) (node (lf 7010591510958326464662) (lf 8265123215508996046876) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1108007568553951430) (lf 9150666036628746534988) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 13872528070710125068344) (lf 12818677848) (lf 13872528070710125068344) (lf 13872528070710125068344))) (node (node (lf 51129237020685) (lf 112163273736268) (lf 9002956967253887303740) (lf 51129237020685)) (node (lf 864795044787683484) (lf 136351119769646) (lf 864795044787683484) (lf 864795044787683484)) (node (lf 1135030266232520860) (lf 860290892048072712) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 2023663) (lf 1098953083654438920) (lf 2023663) (lf 2023663)))) (node (node (node (lf 4630683653) (lf 3506479) (lf 7231925398996240449556) (lf 4630683653)) (node (lf 1368103) (lf 102264245534736) (lf 1368103) (lf 1368103)) (node (lf 129207314768011) (lf 1116988373153251374) (lf 129207314768011) (lf 129207314768011)) (node (lf 7449960523) (lf 105014501179430) (lf 7449960523) (lf 7449960523))) (node (node (lf 112710479093893) (lf 3178845) (lf 846767994779959334) (lf 112710479093893)) (node (lf 63225878470707) (lf 1134992876326158364) (lf 63225878470707) (lf 63225878470707)) (node (lf 47834460741651) (lf 8265123232001670463546) (lf 47834460741651) (lf 47834460741651)) (node (lf 66528306159701) (lf 1098986074036666436) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 12147990677) (lf 89620667334684) (lf 9002956961756329164850) (lf 12147990677)) (node (lf 12953526455) (lf 16107044904) (lf 12953526455) (lf 12953526455)) (node (lf 104576584825608357357895706) (lf 9150593980134220103758) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 16846315707) (lf 630578720528236552) (lf 16846315707) (lf 16846315707))) (node (node (lf 103914654638229) (lf 105564055699520) (lf 9002920942854914785348) (lf 103914654638229)) (node (lf 11806208975238779568160) (lf 112162400469046) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 106390194929471084095471648) (lf 860268902083624972) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 8657838145) (lf 747674511205515276) (lf 8657838145) (lf 8657838145)))) (node (node (node (lf 11208302727) (lf 3375425) (lf 846758099712180244) (lf 11208302727)) (node (lf 1035927981531652258) (lf 1008905282241953808) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 59928551710733) (lf 927853685504589900) (lf 59928551710733) (lf 59928551710733)) (node (lf 1957999) (lf 93464864358442) (lf 1957999) (lf 1957999))) (node (node (lf 11745222795) (lf 3342691) (lf 7748542329347709157414) (lf 11745222795)) (node (lf 8929061900174174208146) (lf 7527055294175667142684) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 48933972369477) (lf 1080969471202066496) (lf 48933972369477) (lf 48933972369477)) (node (lf 1135043461982863588) (lf 111057050468426) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 14429905047) (lf 131952334995496) (lf 909828285167910968) (lf 14429905047)) (node (lf 103916399648923) (lf 927847081589604392) (lf 103916399648923) (lf 103916399648923)) (node (lf 68725987057755) (lf 1135030259721961556) (lf 68725987057755) (lf 68725987057755)) (node (lf 139105067245789) (lf 747672312182259720) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 270359) (lf 981897979403911246) (lf 909835983628353606) (lf 270359)) (node (lf 1630403) (lf 117660629778496) (lf 1630403) (lf 1630403)) (node (lf 1925349) (lf 76972190007308) (lf 1925349) (lf 1925349)) (node (lf 3293443) (lf 7748479264659274694668) (lf 3293443) (lf 3293443))))) (node (node (node (node (lf 90119) (lf 3277077) (lf 909804097791148044) (lf 90119)) (node (lf 1564815) (lf 1008926174237950042) (lf 1098993765584617552) (lf 1564815)) (node (lf 14430101703) (lf 14630469716) (lf 14430101703) (lf 14430101703)) (node (lf 958565) (lf 1004411578487455764) (lf 958565) (lf 958565))) (node (node (lf 1138699) (lf 3195211) (lf 1098959680724140052) (lf 1138699)) (node (lf 1053937981793255562) (lf 927820693713305616) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 120960037978252) (lf 1135030263480287328) (lf 120960037978252) (lf 120960037978252)) (node (lf 62129856946257) (lf 105015709204536) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 720655664502898824) (lf 3187075) (lf 882798991359115306) (lf 720655664502898824)) (node (lf 30239992635415) (lf 8043708243428550230044) (lf 30239992635415) (lf 30239992635415)) (node (lf 1761367) (lf 1080976068271833164) (lf 1761367) (lf 1761367)) (node (lf 16577650871) (lf 115455096979538) (lf 16577650871) (lf 16577650871))) (node (node (lf 12550643867) (lf 14631067738) (lf 882808888305942588) (lf 12550643867)) (node (lf 1423205656064114716) (lf 1008926169741606952) (lf 1423205656064114716) (lf 1423205656064114716)) (node (lf 123709890977997) (lf 105015977697340) (lf 123709890977997) (lf 123709890977997)) (node (lf 974943) (lf 891787498379329544) (lf 974943) (lf 974943)))) (node (node (node (lf 1335443) (lf 3309861) (lf 7748380189865518874644) (lf 1335443)) (node (lf 1843361) (lf 9150287701274697891856) (lf 1843361) (lf 1843361)) (node (lf 99740291179273090748661770) (lf 138554572243056) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 15503777959) (lf 1098983322371915796) (lf 15503777959) (lf 15503777959))) (node (node (lf 1155085) (lf 3342675) (lf 801731998506172454) (lf 1155085)) (node (lf 12953444497) (lf 9150566924451595370512) (lf 12953444497) (lf 12953444497)) (node (lf 44535523155985) (lf 8043744286519220420662) (lf 44535523155985) (lf 44535523155985)) (node (lf 16577896691) (lf 945863686705791044) (lf 16577896691) (lf 16577896691))) (node (node (lf 14161436819) (lf 107212048072720) (lf 7748515314347014651954) (lf 14161436819)) (node (lf 9076653868811560468630) (lf 9298167905236374257692) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 9076798001593970114710) (lf 1080977167783460942) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16712114361) (lf 134148203995224) (lf 16712114361) (lf 16712114361))) (node (node (lf 85837127537679366701088780) (lf 138551552802940) (lf 990895279363031100) (lf 85837127537679366701088780)) (node (lf 1135011022429913244) (lf 12886376512) (lf 1135011022429913244) (lf 1135011022429913244)) (node (lf 794719) (lf 945860934235734024) (lf 794719) (lf 794719)) (node (lf 1958079) (lf 6124985642184786214924) (lf 1958079) (lf 1958079)))) (node (node (node (lf 13221568645) (lf 3309875) (lf 6936804515414115024916) (lf 13221568645)) (node (lf 30239321546759) (lf 9664364560) (lf 30239321546759) (lf 30239321546759)) (node (lf 8634058123378647646346) (lf 837769598329110582) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 16040943787) (lf 122606687289382) (lf 16040943787) (lf 16040943787))) (node (node (lf 918820095555379338) (lf 3318163) (lf 846767996659007526) (lf 918820095555379338)) (node (lf 1378164162030886930) (lf 102265050841116) (lf 1378164162030886930) (lf 1378164162030886930)) (node (lf 102158438020455122562727954) (lf 7896125303430559924288) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 13724936103172250681444) (lf 1004418178912763974) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 5838659603) (lf 1008895937198424092) (lf 7231970454783723536440) (lf 5838659603)) (node (lf 136902151184565) (lf 105565196386344) (lf 136902151184565) (lf 136902151184565)) (node (lf 121510733439131) (lf 9298276019115222040654) (lf 121510733439131) (lf 121510733439131)) (node (lf 9298289549712696230074) (lf 7231790284410349322248) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 121508719763613) (lf 927853684363739212) (lf 107759387934788) (lf 121508719763613)) (node (lf 11806492703664705568800) (lf 136351656640566) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 123709958095008) (lf 860280996711710732) (lf 123709958095008) (lf 123709958095008)) (node (lf 17249050817) (lf 8117369110137863028748) (lf 17249050817) (lf 17249050817)))) (node (node (node (lf 11208417415) (lf 3506497) (lf 7305793440084505690132) (lf 11208417415)) (node (lf 3825541159) (lf 7527091316375616405520) (lf 3825541159) (lf 3825541159)) (node (lf 59929625501773) (lf 113261777944654) (lf 59929625501773) (lf 59929625501773)) (node (lf 7584210991) (lf 1098983323848310826) (lf 7584210991) (lf 7584210991))) (node (node (lf 13892968591) (lf 3342701) (lf 91266713518118) (lf 13892968591)) (node (lf 134702591025331) (lf 864790094971142172) (lf 134702591025331) (lf 134702591025331)) (node (lf 64327672045651) (lf 8265105220901695832128) (lf 64327672045651) (lf 64327672045651)) (node (lf 1135041812513980596) (lf 111057922941002) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 10805747849) (lf 1474723) (lf 101162318168120) (lf 10805747849)) (node (lf 138001394393243) (lf 112155823800360) (lf 138001394393243) (lf 138001394393243)) (node (lf 51133398294557) (lf 8265123247394833252438) (lf 51133398294557) (lf 51133398294557)) (node (lf 141304224719037) (lf 8117333079141820743688) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 221199) (lf 117660831105108) (lf 8117513257211776352326) (lf 221199)) (node (lf 11953940565911115702338) (lf 138551351017536) (lf 11953940565911115702338) (lf 11953940565911115702338)) (node (lf 1925351) (lf 76973062479884) (lf 1925351) (lf 1925351)) (node (lf 3178761) (lf 7305793435686459179020) (lf 3178761) (lf 3178761))))) (node (node (node (node (lf 1106053) (lf 3375389) (lf 76973062357004) (lf 1106053)) (node (lf 2214830097) (lf 1080987068958376032) (lf 120953527566416) (lf 2214830097)) (node (lf 14430036103) (lf 16912449620) (lf 14430036103) (lf 14430036103)) (node (lf 16443547845) (lf 81370236452884) (lf 16443547845) (lf 16443547845))) (node (node (lf 5033517067) (lf 3359055) (lf 990873288056700948) (lf 5033517067)) (node (lf 25841409253391) (lf 9150512881256066826256) (lf 25841409253391) (lf 25841409253391)) (node (lf 100949364644900102929465358) (lf 864791189650931766) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 13577380161132323242064) (lf 882808887433527356) (lf 13577380161132323242064) (lf 13577380161132323242064))) (node (node (lf 5570207763) (lf 3506557) (lf 93464394596394) (lf 5570207763)) (node (lf 101717107957927) (lf 981870486714220572) (lf 101717107957927) (lf 101717107957927)) (node (lf 48934106488855) (lf 8855401037858544992332) (lf 48934106488855) (lf 48934106488855)) (node (lf 66528440393785) (lf 115455969452114) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 12550627467) (lf 16107044931) (lf 7748542341442337062972) (lf 12550627467)) (node (lf 139101174472891) (lf 12081020974) (lf 139101174472891) (lf 139101174472891)) (node (lf 121510733389981) (lf 12818677855) (lf 121510733389981) (lf 121510733389981)) (node (lf 2105591) (lf 945830694042075144) (lf 2105591) (lf 2105591)))) (node (node (node (lf 872488965) (lf 3309863) (lf 6567806583544469602324) (lf 872488965)) (node (lf 1368227) (lf 864770297587630096) (lf 1368227) (lf 1368227)) (node (lf 129206509478091) (lf 837765193840148526) (lf 129206509478091) (lf 129206509478091)) (node (lf 16712081637) (lf 860285396503117862) (lf 16712081637) (lf 16712081637))) (node (node (lf 9887797105876965343236) (lf 3424599) (lf 7453313359374526644262) (lf 9887797105876965343236)) (node (lf 12886327440) (lf 10469310492) (lf 12886327440) (lf 12886327440)) (node (lf 62128917192781) (lf 8265006138411358617658) (lf 62128917192781) (lf 62128917192781)) (node (lf 16577880275) (lf 107758515585092) (lf 16577880275) (lf 16577880275))) (node (node (lf 1243008891726479364) (lf 10940022812) (lf 9002902918560800620594) (lf 1243008891726479364)) (node (lf 66524279136297) (lf 12482723880) (lf 66524279136297) (lf 66524279136297)) (node (lf 66526963769429) (lf 8265105228598277226574) (lf 66526963769429) (lf 66526963769429)) (node (lf 8389615707) (lf 1098999263142862940) (lf 8389615707) (lf 8389615707))) (node (node (lf 85837127663781805736230924) (lf 1008913531129298998) (lf 891820484265033796) (lf 85837127663781805736230924)) (node (lf 516155) (lf 14362771542) (lf 516155) (lf 516155)) (node (lf 1843423) (lf 122604674023432) (lf 1843423) (lf 1843423)) (node (lf 8658067569) (lf 666609716033650700) (lf 8658067569) (lf 8658067569)))) (node (node (node (lf 882786900221427845) (lf 3277113) (lf 8117396136133673811988) (lf 882786900221427845)) (node (lf 56628540137479) (lf 138548129792016) (lf 56628540137479) (lf 56628540137479)) (node (lf 51132727140427) (lf 102266661666874) (lf 51132727140427) (lf 51132727140427)) (node (lf 1126030764498567338) (lf 1098983323579875366) (lf 1126030764498567338) (lf 1126030764498567338))) (node (node (lf 3154255887) (lf 3473761) (lf 7748515307749944885286) (lf 3154255887)) (node (lf 133602945179827) (lf 10469670940) (lf 133602945179827) (lf 133602945179827)) (node (lf 133605092909203) (lf 7896134310629814681664) (lf 133605092909203) (lf 133605092909203)) (node (lf 13724936103172250566740) (lf 1004423676470984774) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 1237139) (lf 1335336) (lf 9002857885863061717048) (lf 1237139)) (node (lf 1531963) (lf 123157382692904) (lf 1531963) (lf 1531963)) (node (lf 9224371956933029675210) (lf 1117010363385823316) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 70926889558125) (lf 666607518889443336) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 121508719730829) (lf 981896882039767116) (lf 945863681135755332) (lf 121508719730829)) (node (lf 12953526433) (lf 119859250413626) (lf 12953526433) (lf 12953526433)) (node (lf 843877) (lf 882782499154460684) (lf 843877) (lf 843877)) (node (lf 17248952545) (lf 828739302619283468) (lf 17248952545) (lf 17248952545)))) (node (node (node (lf 1122313) (lf 3195205) (lf 882786896731209748) (lf 1122313)) (node (lf 1400875) (lf 9150422809263519252496) (lf 1400875) (lf 1400875)) (node (lf 51132458639373) (lf 1080977172347093070) (lf 51132458639373) (lf 51132458639373)) (node (lf 7449731119) (lf 882803389875388466) (lf 7449731119) (lf 7449731119))) (node (node (lf 44531361882121) (lf 3482023) (lf 91266713583654) (lf 44531361882121)) (node (lf 103916265447573) (lf 7527091322972686172188) (lf 103916265447573) (lf 103916265447573)) (node (lf 64327135158293) (lf 9150593972437638709312) (lf 64327135158293) (lf 64327135158293)) (node (lf 8121147479) (lf 115455096930384) (lf 8121147479) (lf 8121147479))) (node (node (lf 828750302433935496) (lf 12214362166) (lf 9002956965054864048184) (lf 828750302433935496)) (node (lf 7010609527555859234970) (lf 1135019264605519912) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 68725987057749) (lf 9150593984532266614870) (lf 68725987057749) (lf 68725987057749)) (node (lf 1153060609606975676) (lf 7231952413996934955016) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 1319067) (lf 123151745450051) (lf 111056580640842) (lf 1319067)) (node (lf 97926681115943859833552900) (lf 119860458373196) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1990891) (lf 1099000914021089292) (lf 1990891) (lf 1990891)) (node (lf 3457291) (lf 882782498684698636) (lf 3457291) (lf 3457291))))) (node (node (node (node (lf 1597573) (lf 3522845) (lf 990868890010189836) (lf 1597573)) (node (lf 6509830161) (lf 1135043458626453624) (lf 115455969394770) (lf 6509830161)) (node (lf 1630345) (lf 138552827412566) (lf 1630345) (lf 1630345)) (node (lf 6912794663) (lf 105013293285396) (lf 6912794663) (lf 6912794663))) (node (node (lf 11476770955) (lf 3178833) (lf 9003001981259928535060) (lf 11476770955)) (node (lf 11745452199) (lf 1080943082922999824) (lf 11745452199) (lf 11745452199)) (node (lf 113813078204559) (lf 8855355989767643299894) (lf 113813078204559) (lf 113813078204559)) (node (lf 2105585) (lf 105015977803836) (lf 2105585) (lf 2105585))) (node (node (lf 10134659219) (lf 3408255) (lf 990885382684606506) (lf 10134659219)) (node (lf 135802102669479) (lf 1134992876326518812) (lf 135802102669479) (lf 135802102669479)) (node (lf 103367511432038389123694614) (lf 9298140910026889052236) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 13872528070710259515448) (lf 1099000918718709842) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 1286173) (lf 16912769148) (lf 103361341423676) (lf 1286173)) (node (lf 106115557138589) (lf 113261375242286) (lf 106115557138589) (lf 106115557138589)) (node (lf 139103322218653) (lf 666607518017028104) (lf 139103322218653) (lf 139103322218653)) (node (lf 2056439) (lf 1098953083654373384) (lf 2056439) (lf 2056439)))) (node (node (node (lf 1409392645) (lf 3326251) (lf 8117333085738890510356) (lf 1409392645)) (node (lf 19596607528) (lf 1008885487810969616) (lf 19596607528) (lf 19596607528)) (node (lf 129206375243915) (lf 927837186387722286) (lf 129206375243915) (lf 129206375243915)) (node (lf 136355549855972) (lf 882796792805621798) (lf 136355549855972) (lf 136355549855972))) (node (node (lf 112710479093899) (lf 3293529) (lf 828753598149492774) (lf 112710479093899)) (node (lf 131954281660560) (lf 85767544438812) (lf 131954281660560) (lf 131954281660560)) (node (lf 12396716473473078771788) (lf 1008908577555513402) (lf 12396716473473078771788) (lf 12396716473473078771788)) (node (lf 16309182643) (lf 1004423676336767044) (lf 16309182643) (lf 16309182643))) (node (node (lf 1243039678521843716) (lf 878304192388087836) (lf 97862441107506) (lf 1243039678521843716)) (node (lf 1405189058732695592) (lf 688168) (lf 1405189058732695592) (lf 1405189058732695592)) (node (lf 51133398278219) (lf 8265123242996786741326) (lf 51133398278219) (lf 51133398278219)) (node (lf 16980599019) (lf 5460866824533992112136) (lf 16980599019) (lf 16980599019))) (node (node (lf 103914386186381) (lf 1008913531397734458) (lf 7748542345840383574084) (lf 103914386186381)) (node (lf 1564859) (lf 16644472952) (lf 1564859) (lf 1564859)) (node (lf 1843297) (lf 122604674187272) (lf 1843297) (lf 1843297)) (node (lf 8658034785) (lf 6936723446222775697420) (lf 8658034785) (lf 8658034785)))) (node (node (node (lf 2617434119) (lf 3506491) (lf 7305757411287486660628) (lf 2617434119)) (node (lf 100617059360903) (lf 927840488949137424) (lf 100617059360903) (lf 100617059360903)) (node (lf 59928551710789) (lf 105565196550208) (lf 59928551710789) (lf 59928551710789)) (node (lf 13429734148749317144652) (lf 860288695306485802) (lf 13429734148749317144652) (lf 13429734148749317144652))) (node (node (lf 9731956875) (lf 3162467) (lf 7453376409769309945894) (lf 9731956875)) (node (lf 133603213598867) (lf 131951865233436) (lf 133603213598867) (lf 133603213598867)) (node (lf 1089988771729391762) (lf 9298086860234290741312) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 139104933028069) (lf 111057050402890) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 12282159251) (lf 10939433000) (lf 8117450199120411656248) (lf 12282159251)) (node (lf 67623924949035) (lf 864793387331960872) (lf 67623924949035) (lf 67623924949035)) (node (lf 9224371956382669815962) (lf 1117012562409111636) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 68727329235005) (lf 747672310303211528) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 8117414157133615939724) (lf 1080976073842098252) (lf 1098986069003272260) (lf 8117414157133615939724)) (node (lf 581699) (lf 138550948364346) (lf 581699) (lf 581699)) (node (lf 942183) (lf 945860934504169484) (lf 942183) (lf 942183)) (node (lf 3187075) (lf 9002839847275296391180) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1188972292462395396) (lf 3342661) (lf 7748524305053594992660) (lf 1188972292462395396)) (node (lf 1342130966965370923) (lf 8265006115321614434320) (lf 1342130966965370923) (lf 1342130966965370923)) (node (lf 112713566560397) (lf 123157382692948) (lf 112713566560397) (lf 112713566560397)) (node (lf 16175194287) (lf 105015306551346) (lf 16175194287) (lf 16175194287))) (node (node (lf 10035389073414974177288) (lf 3309941) (lf 801734197529428010) (lf 10035389073414974177288)) (node (lf 846777897163571348) (lf 9150449837458353291292) (lf 846777897163571348) (lf 846777897163571348)) (node (lf 64327403610181) (lf 8043708269816829296716) (lf 64327403610181) (lf 64327403610181)) (node (lf 16712130803) (lf 14965997648) (lf 16712130803) (lf 16712130803))) (node (node (lf 101165808402568) (lf 13691543628) (lf 9003002001051137835064) (lf 101165808402568)) (node (lf 9224227823600260169882) (lf 1117005965339246632) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 68725987057693) (lf 9298276023513268551766) (lf 68725987057693) (lf 68725987057693)) (node (lf 1153060609204125884) (lf 846751502105542664) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 1826977) (lf 136352529055828) (lf 945866979670638666) (lf 1826977)) (node (lf 1630279) (lf 138552156323916) (lf 1630279) (lf 1630279)) (node (lf 1990819) (lf 1004396185324437524) (lf 1990819) (lf 1990819)) (node (lf 3293453) (lf 7453376395475658784780) (lf 3293453) (lf 3293453)))))) (node (node (node (node (node (lf 90117) (lf 3522833) (lf 7748542315054057996300) (lf 90117)) (node (lf 1237135) (lf 1080981571400237142) (lf 115454627168336) (lf 1237135)) (node (lf 12027736546106338197510) (lf 136353267253326) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 7315693637) (lf 882786897200971796) (lf 7315693637) (lf 7315693637))) (node (node (lf 9731907717) (lf 3293511) (lf 81369766690836) (lf 9731907717)) (node (lf 129204361715851) (lf 8265060158517142978576) (lf 129204361715851) (lf 129204361715851)) (node (lf 112713499443340) (lf 1008926175378800730) (lf 112713499443340) (lf 112713499443340)) (node (lf 16040714415) (lf 882810542673657912) (lf 16040714415) (lf 16040714415))) (node (node (lf 88520417976457) (lf 3449251) (lf 846770193803214890) (lf 88520417976457)) (node (lf 1098981675520925844) (lf 9298077833243826683932) (lf 1098981675520925844) (lf 1098981675520925844)) (node (lf 64327672045589) (lf 963882476215369804) (lf 64327672045589) (lf 64327672045589)) (node (lf 16577880247) (lf 134148203995216) (lf 16577880247) (lf 16577880247))) (node (node (lf 6107389979) (lf 1597524) (lf 7748515319844572790844) (lf 6107389979)) (node (lf 68723839311901) (lf 138546787287080) (lf 68723839311901) (lf 68723839311901)) (node (lf 105181121531399715726983244) (lf 105012756471820) (lf 105181121531399715726983244) (lf 105181121531399715726983244)) (node (lf 1007727) (lf 882780299661443080) (lf 1007727) (lf 1007727)))) (node (node (node (lf 1204363) (lf 3195173) (lf 6936723450620822208532) (lf 1204363)) (node (lf 15100813469) (lf 702640712344371216) (lf 1098999263142838360) (lf 15100813469)) (node (lf 58829040082955) (lf 136354475212896) (lf 58829040082955) (lf 58829040082955)) (node (lf 16040911047) (lf 1004423673115541524) (lf 16040911047) (lf 16040911047))) (node (node (lf 13624369291) (lf 3227987) (lf 9002776811174164250662) (lf 13624369291)) (node (lf 16040452239) (lf 9150548910053085855760) (lf 16040452239) (lf 16040452239)) (node (lf 8781650092016033906830) (lf 1008906378532257846) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 7986896947) (lf 107757508788287) (lf 7986896947) (lf 7986896947))) (node (node (lf 14161207443) (lf 918841536031588368) (lf 7748479285549995622450) (lf 14161207443)) (node (lf 9076653869361651925158) (lf 9150566931048665137180) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 999917328870719638) (lf 963883575726997582) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 16712130805) (lf 7248535640) (lf 16712130805) (lf 16712130805))) (node (node (lf 51131384569877) (lf 13087703124) (lf 990895278289256508) (lf 51131384569877)) (node (lf 1135012671898730676) (lf 138550143057966) (lf 1135012671898730676) (lf 1135012671898730676)) (node (lf 1135028616763637916) (lf 882810539452432392) (lf 1135028616763637916) (lf 1135028616763637916)) (node (lf 2023647) (lf 990866692060708872) (lf 2023647) (lf 2023647)))) (node (node (node (lf 565253) (lf 3522863) (lf 801722102901522452) (lf 565253)) (node (lf 30239724216359) (lf 105562780467216) (lf 30239724216359) (lf 30239724216359)) (node (lf 8634058124478226456770) (lf 1135002771931168814) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 8255266891) (lf 945860936248999974) (lf 8255266891) (lf 8255266891))) (node (node (lf 702640716170477700) (lf 3195229) (lf 7748479278952925855782) (lf 702640716170477700)) (node (lf 1378133375436873746) (lf 95667980976156) (lf 1378133375436873746) (lf 1378133375436873746)) (node (lf 102158438020456222141603906) (lf 9150593969139103825978) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 68727329415253) (lf 1098986069003329604) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 12147925125) (lf 107212853379100) (lf 1098976173398622258) (lf 12147925125)) (node (lf 136902151184567) (lf 16643981352) (lf 136902151184567) (lf 136902151184567)) (node (lf 104576584825607806998102042) (lf 9298167932724164952142) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 16846250203) (lf 9002641686692668473352) (lf 16846250203) (lf 16846250203))) (node (node (lf 121506840682645) (lf 1008911880586788928) (lf 945863679390908484) (lf 121506840682645)) (node (lf 11806492703664705601592) (lf 12214501430) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 106390194929471083827036192) (lf 666609717040283660) (lf 106390194929471083827036192) (lf 106390194929471083827036192)) (node (lf 17249050873) (lf 9002758782482003574796) (lf 17249050873) (lf 17249050873)))) (node (node (node (lf 13355786375) (lf 3408193) (lf 8117414150532183326740) (lf 13355786375)) (node (lf 1035923583015338118) (lf 1080962876280012816) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 51132727140421) (lf 1008918478797406284) (lf 51132727140421) (lf 51132727140421)) (node (lf 7584211051) (lf 1004418177033715754) (lf 7584211051) (lf 7584211051))) (node (node (lf 13892706443) (lf 3178861) (lf 945847186716491814) (lf 13892706443)) (node (lf 8929061901273685835922) (lf 783712102706954268) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 64327403610195) (lf 1116998268757901376) (lf 64327403610195) (lf 64327403610195)) (node (lf 9298276040563618513076) (lf 122609103208522) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 10134659209) (lf 136350381572136) (lf 909828287046959160) (lf 10134659209)) (node (lf 138001394393267) (lf 105558753935400) (lf 138001394393267) (lf 138001394393267)) (node (lf 53332555816989) (lf 1117024657037197396) (lf 53332555816989) (lf 53332555816989)) (node (lf 139105067245757) (lf 6936741458422261956616) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 270351) (lf 1008919577168183374) (lf 108858899562566) (lf 270351)) (node (lf 1663171) (lf 123158187999296) (lf 1663171) (lf 1663171)) (node (lf 1990885) (lf 122604942458892) (lf 1990885) (lf 1990885)) (node (lf 3318163) (lf 846753701665669132) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 155655) (lf 3293461) (lf 945832893065330700) (lf 155655)) (node (lf 1826959) (lf 1008926176385433690) (lf 120952453791824) (lf 1826959)) (node (lf 15503843527) (lf 15033172052) (lf 15503843527) (lf 15503843527)) (node (lf 827461) (lf 909832138022010900) (lf 827461) (lf 827461))) (node (node (lf 2885787659) (lf 3244363) (lf 945837291514511380) (lf 2885787659)) (node (lf 1053944578863022218) (lf 7896134284241535614992) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 44535523139655) (lf 837769591886659638) (lf 44535523139655) (lf 44535523139655)) (node (lf 70926084186193) (lf 122607895248952) (lf 70926084186193) (lf 70926084186193))) (node (node (lf 1204243) (lf 3219847) (lf 8117450191423830261802) (lf 1204243)) (node (lf 65424633258023) (lf 8265069172313467502620) (lf 65424633258023) (lf 65424633258023)) (node (lf 48934106587207) (lf 1117004865827668044) (lf 48934106587207) (lf 48934106587207)) (node (lf 9150697582724241866934) (lf 122609640079442) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 14698127515) (lf 15033720928) (lf 9002893916859104002108) (lf 14698127515)) (node (lf 1423205656265465884) (lf 1080987063388209192) (lf 1423205656265465884) (lf 1423205656265465884)) (node (lf 139103322218715) (lf 107764958093380) (lf 139103322218715) (lf 139103322218715)) (node (lf 909407) (lf 909801896888844296) (lf 909407) (lf 909407)))) (node (node (node (lf 1597587) (lf 3326245) (lf 747678907909849108) (lf 1597587)) (node (lf 12953329809) (lf 9664004112) (lf 12953329809) (lf 12953329809)) (node (lf 99740291233316286277107722) (lf 138555109113976) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 16712081639) (lf 1098959680724262932) (lf 16712081639) (lf 16712081639))) (node (node (lf 15944059559941) (lf 3424597) (lf 9002812839971183280166) (lf 15944059559941)) (node (lf 16174817455) (lf 9298140877041540218896) (lf 16174817455) (lf 16174817455)) (node (lf 62128917192783) (lf 8265105215404137693238) (lf 62128917192783) (lf 62128917192783)) (node (lf 16846332147) (lf 945863680263340100) (lf 16846332147) (lf 16846332147))) (node (node (lf 7748434236364146507923) (lf 1008895936393117712) (lf 882803389405626418) (lf 7748434236364146507923)) (node (lf 1515577) (lf 11677319208) (lf 1515577) (lf 1515577)) (node (lf 53332287348821) (lf 1117005965339295822) (lf 53332287348821) (lf 53332287348821)) (node (lf 17249018041) (lf 134155384815704) (lf 17249018041) (lf 17249018041))) (node (node (lf 85837127663781805736280084) (lf 918841538581725238) (lf 9003002003250161090620) (lf 85837127663781805736280084)) (node (lf 1135012671898681500) (lf 13691682892) (lf 1135012671898681500) (lf 1135012671898681500)) (node (lf 778331) (lf 945830694914506760) (lf 778331) (lf 778331)) (node (lf 9445859000902036996286) (lf 6789068428839538032652) (lf 9445859000902036996286) (lf 9445859000902036996286)))) (node (node (node (lf 10000375941) (lf 3359031) (lf 7231952420594004721684) (lf 10000375941)) (node (lf 56628540153895) (lf 123154966773776) (lf 56628540153895) (lf 56628540153895)) (node (lf 8634058124478159274122) (lf 864791196093382710) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16846250187) (lf 990896932522786854) (lf 16846250187) (lf 16846250187))) (node (node (lf 918820095354028164) (lf 3375457) (lf 9002857875967457067046) (lf 918820095354028164)) (node (lf 11289920815357227327506) (lf 105563585773596) (lf 11289920815357227327506) (lf 11289920815357227327506)) (node (lf 102158438020456222074355730) (lf 8265060184905422045248) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 13724936103172250681428) (lf 108858027212870) (lf 13724936103172250681428) (lf 13724936103172250681428))) (node (node (lf 5838659591) (lf 1008913529384468508) (lf 846777890384609336) (lf 5838659591)) (node (lf 16711622837) (lf 112162266251304) (lf 16711622837) (lf 16711622837)) (node (lf 138003542139083) (lf 981902372551442516) (lf 138003542139083) (lf 138003542139083)) (node (lf 2072701) (lf 7453151213295266594824) (lf 2072701) (lf 2072701))) (node (node (lf 103914386137229) (lf 927853686511222860) (lf 1098986069003206724) (lf 103914386137229)) (node (lf 12953559225) (lf 138550679928886) (lf 12953559225) (lf 12953559225)) (node (lf 1153045214564941984) (lf 860285394758287372) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 17249018097) (lf 9002812825677532119052) (lf 17249018097) (lf 17249018097)))) (node (node (node (lf 13355901063) (lf 3522881) (lf 7453367392674450538516) (lf 13355901063)) (node (lf 2751782921) (lf 9150404794865009737744) (lf 2751782921) (lf 2751782921)) (node (lf 51132727140365) (lf 963883582035247182) (lf 51132727140365) (lf 51132727140365)) (node (lf 7449960527) (lf 1099000916034355242) (lf 7449960527) (lf 7449960527))) (node (node (lf 7600842263877932630150) (lf 3285391) (lf 1098969576328790054) (lf 7600842263877932630150)) (node (lf 103915996995733) (lf 918833290499686428) (lf 103915996995733) (lf 103915996995733)) (node (lf 51132995624981) (lf 8855401031261475225664) (lf 51132995624981) (lf 51132995624981)) (node (lf 1135043461982748852) (lf 122609103372362) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 12416458901) (lf 1474627) (lf 1098979471933440056) (lf 12416458901)) (node (lf 102816351084699) (lf 1008918473160097832) (lf 102816351084699) (lf 102816351084699)) (node (lf 51133398229021) (lf 9150566962934502342742) (lf 51133398229021) (lf 51133398229021)) (node (lf 141304224522429) (lf 801715505831755784) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 778267) (lf 119857706909780) (lf 9002956972751445442630) (lf 778267)) (node (lf 11953868503918561476612) (lf 113263388508236) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 1990887) (lf 122604942622732) (lf 1990887) (lf 1990887)) (node (lf 3211529) (lf 7453367388276404027404) (lf 3211529) (lf 3211529))))) (node (node (node (node (lf 1138821) (lf 3391773) (lf 1098955282677628940) (lf 1138821)) (node (lf 4362346525) (lf 1117015863829921888) (lf 1098999263142838352) (lf 4362346525)) (node (lf 8486466157489704943750) (lf 123159664394326) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1892455) (lf 945860935041040404) (lf 1892455) (lf 1892455))) (node (node (lf 80396297311661228071944203) (lf 3408207) (lf 81371108933652) (lf 80396297311661228071944203)) (node (lf 61026049810471) (lf 963849490866536464) (lf 61026049810471) (lf 61026049810471)) (node (lf 100949364644900102929432590) (lf 7600977392753112088630) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 1657395039200723024) (lf 105015977574460) (lf 1657395039200723024) (lf 1657395039200723024))) (node (node (lf 3422740499) (lf 3539325) (lf 990885382684540970) (lf 3422740499)) (node (lf 101717107957911) (lf 1008892084881096732) (lf 101717107957911) (lf 101717107957911)) (node (lf 103367511432038939215151174) (lf 9150548943038434689100) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 70926621122617) (lf 122609640243282) (lf 70926621122617) (lf 70926621122617))) (node (node (lf 14698111115) (lf 16107724912) (lf 8117477222917199183932) (lf 14698111115)) (node (lf 103916399665309) (lf 100067235512366) (lf 103916399665309) (lf 103916399665309)) (node (lf 139103053766813) (lf 134153237332063) (lf 139103053766813) (lf 139103053766813)) (node (lf 2105583) (lf 74772696924168) (lf 2105583) (lf 2105583)))) (node (node (node (lf 1409359877) (lf 3162411) (lf 6936741465019331723284) (lf 1409359877)) (node (lf 1400995) (lf 918813493921382416) (lf 1400995) (lf 1400995)) (node (lf 113813212455051) (lf 9297996778346138517550) (lf 113813212455051) (lf 113813212455051)) (node (lf 1974501) (lf 860288695038050342) (lf 1974501) (lf 1974501))) (node (node (lf 9887797112474035109892) (lf 3178841) (lf 828753596270444582) (lf 9887797112474035109892)) (node (lf 16107700398) (lf 98966515810332) (lf 16107700398) (lf 16107700398)) (node (lf 53331750395921) (lf 9150449853951027707962) (lf 53331750395921) (lf 53331750395921)) (node (lf 16577880243) (lf 122608700555332) (lf 16577880243) (lf 16577880243))) (node (node (lf 1243039678521843730) (lf 10469531676) (lf 909824986633027634) (lf 1243039678521843730)) (node (lf 66524816023593) (lf 12885426216) (lf 66524816023593) (lf 66524816023593)) (node (lf 1549291054346977364) (lf 8855401038958056620110) (lf 1549291054346977364) (lf 1549291054346977364)) (node (lf 8389615675) (lf 1099000919389798492) (lf 8389615675) (lf 8389615675))) (node (node (lf 86322065875085) (lf 864793393975787578) (lf 891820485607211076) (lf 86322065875085)) (node (lf 516151) (lf 14631207002) (lf 516151) (lf 516151)) (node (lf 1827035) (lf 990866691188293640) (lf 1827035) (lf 1827035)) (node (lf 8658067553) (lf 666609716570521612) (lf 8658067553) (lf 8658067553)))) (node (node (node (lf 1105927) (lf 3326265) (lf 828743702544842772) (lf 1105927)) (node (lf 10847144907794660253702) (lf 783705505637187600) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 59928820162635) (lf 1135009372759359546) (lf 59928820162635) (lf 59928820162635)) (node (lf 68727060930637) (lf 1098969576328912934) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 5301739535) (lf 3490145) (lf 882796792335859750) (lf 5301739535)) (node (lf 102816485367955) (lf 117658213859356) (lf 102816485367955) (lf 102816485367955)) (node (lf 133605361344659) (lf 8043708263219759530048) (lf 133605361344659) (lf 133605361344659)) (node (lf 139104933028083) (lf 108858899685446) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 1237127) (lf 548904) (lf 882806687403638840) (lf 1237127)) (node (lf 33539064487979) (lf 138550545711144) (lf 33539064487979) (lf 33539064487979)) (node (lf 8191345281055680184474) (lf 1135024762163740756) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 70926889558109) (lf 9002677715489687502856) (lf 70926889558109) (lf 70926889558109))) (node (node (lf 6936696433977169445004) (lf 1008918477656555596) (lf 9002956971651933814852) (lf 6936696433977169445004)) (node (lf 17248559289) (lf 123157785346106) (lf 17248559289) (lf 17248559289)) (node (lf 876645) (lf 1004410478438940684) (lf 876645) (lf 876645)) (node (lf 17248952513) (lf 828739303156154380) (lf 17248952513) (lf 17248952513)))) (node (node (node (lf 9740061023700435124228) (lf 3227973) (lf 8117450179329202356244) (lf 9740061023700435124228)) (node (lf 32438747488267) (lf 7527136352371890192400) (lf 32438747488267) (lf 32438747488267)) (node (lf 59928551661581) (lf 1135020367875637326) (lf 59928551661581) (lf 59928551661581)) (node (lf 16175194347) (lf 1004410480989077554) (lf 16175194347) (lf 16175194347))) (node (node (lf 44532435656717) (lf 3539313) (lf 1098969576328855590) (lf 44532435656717)) (node (lf 134702859493557) (lf 837755298235498524) (lf 134702859493557) (lf 134702859493557)) (node (lf 51133264076869) (lf 9298167925027583557696) (lf 51133264076869) (lf 51133264076869)) (node (lf 8121147447) (lf 122609640030288) (lf 8121147447) (lf 8121147447))) (node (node (lf 87970997764232) (lf 12483584058) (lf 101162318233656) (lf 87970997764232)) (node (lf 9224227824150620029098) (lf 113255335444520) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 53332555767837) (lf 9298167937122211463254) (lf 53332555767837) (lf 53332555767837)) (node (lf 9445872513900345000124) (lf 828737103596027912) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 1319063) (lf 123158389325908) (lf 990902974870585418) (lf 1319063)) (node (lf 15369609413) (lf 123158993305676) (lf 15369609413) (lf 15369609413)) (node (lf 1925315) (lf 860278798225293332) (lf 1925315) (lf 1925315)) (node (lf 3178765) (lf 8117450174931155845132) (lf 3178765) (lf 3178765))))) (node (node (node (node (lf 1138823) (lf 3359007) (lf 76973062422540) (lf 1138823)) (node (lf 6510092321) (lf 702640709391581200) (lf 1098993765584666706) (lf 6510092321)) (node (lf 1613961) (lf 123159932829786) (lf 1613961) (lf 1613961)) (node (lf 1958119) (lf 81370236518420) (lf 1958119) (lf 1958119))) (node (node (lf 13624254603) (lf 3211601) (lf 1098959680724369428) (lf 13624254603)) (node (lf 11745452175) (lf 1116971880478834704) (lf 11745452175) (lf 11745452175)) (node (lf 1071978770998051014) (lf 9150503894947532996662) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 1990771) (lf 1004411581708681284) (lf 1990771) (lf 1990771))) (node (node (lf 10403094675) (lf 3506559) (lf 1098971775352274986) (lf 10403094675)) (node (lf 100617327796375) (lf 8043744272225569259548) (lf 100617327796375) (lf 100617327796375)) (node (lf 135804116164807) (lf 8855446073854818779212) (lf 135804116164807) (lf 135804116164807)) (node (lf 113643749955258445950812216) (lf 120959097602136) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 33537051025429) (lf 16913031292) (lf 1098981670956695612) (lf 33537051025429)) (node (lf 139101174472885) (lf 11677630510) (lf 139101174472885) (lf 139101174472885)) (node (lf 139103053652125) (lf 860278797419986952) (lf 139103053652125) (lf 139103053652125)) (node (lf 2056431) (lf 945830694444744712) (lf 2056431) (lf 2056431)))) (node (node (node (lf 106501) (lf 3359023) (lf 765693307761541140) (lf 106501)) (node (lf 160535408869380) (lf 1080943082922639376) (lf 160535408869380) (lf 160535408869380)) (node (lf 129207314800843) (lf 963865983540953134) (lf 129207314800843) (lf 129207314800843)) (node (lf 1925227) (lf 1004410480183771174) (lf 1925227) (lf 1925227))) (node (node (lf 86321394720901) (lf 3359067) (lf 9002839861568947552294) (lf 86321394720901)) (node (lf 16107700368) (lf 963856087935942684) (lf 16107700368) (lf 16107700368)) (node (lf 12396644407632502292496) (lf 1135009369000935482) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 9224480056519836713138) (lf 107764958199876) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 10537312403) (lf 864780749122306076) (lf 990889780731052082) (lf 10537312403)) (node (lf 106115288719541) (lf 14362001448) (lf 106115288719541) (lf 106115288719541)) (node (lf 104576584825608357357961290) (lf 9150566958536455831630) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 16980599003) (lf 6124949611188743929864) (lf 16980599003) (lf 16980599003))) (node (node (lf 121506572230797) (lf 1135009371618508858) (lf 909834882774548548) (lf 121506572230797)) (node (lf 1564855) (lf 16912908412) (lf 1564855) (lf 1564855)) (node (lf 53332555800657) (lf 1098983321566609416) (lf 53332555800657) (lf 53332555800657)) (node (lf 8658034753) (lf 7231871351402665394188) (lf 8658034753) (lf 8658034753)))) (node (node (node (lf 4765048839) (lf 3178813) (lf 7453331363877431509012) (lf 4765048839)) (node (lf 127005875364007) (lf 98965710864400) (lf 127005875364007) (lf 127005875364007)) (node (lf 42336231399437) (lf 1008911881727639616) (lf 42336231399437) (lf 42336231399437)) (node (lf 13429788193594314408012) (lf 882810541734133802) (lf 13429788193594314408012) (lf 13429788193594314408012))) (node (node (lf 9731956871) (lf 3195235) (lf 891803991053746214) (lf 9731956871)) (node (lf 6863008549520194945170) (lf 136349911810076) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 1089990970752647314) (lf 963875879145603136) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 139104933028021) (lf 122609103142986) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 14429642899) (lf 13086916648) (lf 882806689282687032) (lf 14429642899)) (node (lf 94905178124558541550665754) (lf 102260219002920) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1810525) (lf 1135026961187029076) (lf 1810525) (lf 1810525)) (node (lf 68726792364093) (lf 7748380183268449107976) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 8117414155484147122316) (lf 1117004870861127756) (lf 990899677409542212) (lf 8117414155484147122316)) (node (lf 614467) (lf 112163071557696) (lf 614467) (lf 614467)) (node (lf 942187) (lf 945832893937762316) (lf 942187) (lf 942187)) (node (lf 3219847) (lf 7231970430594467725324) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1188972292932182020) (lf 3162439) (lf 891794095985967124) (lf 1188972292932182020)) (node (lf 1342130966160039946) (lf 9150449830861283524624) (lf 1342130966160039946) (lf 1342130966160039946)) (node (lf 121509793849485) (lf 131953475846228) (lf 121509793849485) (lf 121509793849485)) (node (lf 16040943823) (lf 1004423675128807474) (lf 16040943823) (lf 16040943823))) (node (node (lf 10035389081661512728588) (lf 3342709) (lf 801734199408476202) (lf 10035389081661512728588)) (node (lf 1098981675520925874) (lf 918820091528314908) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 48933972254741) (lf 8265069198701746569292) (lf 48933972254741) (lf 48933972254741)) (node (lf 16712130791) (lf 120952655151184) (lf 16712130791) (lf 16712130791))) (node (node (lf 101165808386184) (lf 13691805772) (lf 1098979471933669432) (lf 101165808386184)) (node (lf 1548349) (lf 1135020364117164072) (lf 1548349) (lf 1548349)) (node (lf 68725718556749) (lf 8855446081551400173658) (lf 68725718556749) (lf 68725718556749)) (node (lf 1056891) (lf 846751502642413576) (lf 1056891) (lf 1056891))) (node (node (lf 1269911) (lf 138551552344148) (lf 9002956974950468698186) (lf 1269911)) (node (lf 56630687948871) (lf 13825114190) (lf 56630687948871) (lf 56630687948871)) (node (lf 1597603) (lf 860285395295158292) (lf 1597603) (lf 1597603)) (node (lf 3326221) (lf 891789697402585100) (lf 3326221) (lf 3326221)))))) (node (node (node (node (node (lf 155653) (lf 3178773) (lf 909804096448970764) (lf 155653)) (node (lf 1564823) (lf 1117010368419266646) (lf 990907372917112912) (lf 1564823)) (node (lf 12027736550504384708614) (lf 138552290541646) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 893029) (lf 1004410478975811604) (lf 893029) (lf 893029))) (node (node (lf 1122437) (lf 3342663) (lf 990873288056635412) (lf 1122437)) (node (lf 837765199679471754) (lf 8855355968876922372112) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 120960038027404) (lf 1135026964945403994) (lf 120960038027404) (lf 120960038027404)) (node (lf 8855513644349823500462) (lf 1004410481391730744) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 9731940489) (lf 3473785) (lf 8117414162626811232298) (lf 9731940489)) (node (lf 1499191) (lf 927827290783072284) (lf 1499191) (lf 1499191)) (node (lf 64327135043605) (lf 981896874993287244) (lf 64327135043605) (lf 64327135043605)) (node (lf 16577781975) (lf 134155384815696) (lf 16577781975) (lf 16577781975))) (node (node (lf 10537361555) (lf 14362632278) (lf 882808886963765308) (lf 10537361555)) (node (lf 1423172670715281436) (lf 1008923970718318632) (lf 1423172670715281436) (lf 1423172670715281436)) (node (lf 105180088500219139439820828) (lf 105013293342740) (lf 105180088500219139439820828) (lf 105180088500219139439820828)) (node (lf 1007711) (lf 9002893888271801679880) (lf 1007711) (lf 1007711)))) (node (node (node (lf 1335435) (lf 3227941) (lf 7231871355800711905300) (lf 1335435)) (node (lf 1319057) (lf 8043483056850111528976) (lf 134148204101720) (lf 1319057)) (node (lf 99740291233317385855918146) (lf 138553498501216) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 16040911015) (lf 105013293449236) (lf 16040911015) (lf 16040911015))) (node (node (lf 13624500363) (lf 3277139) (lf 6789203551122010554406) (lf 13624500363)) (node (lf 131403384971407) (lf 9298122862643030704144) (lf 131403384971407) (lf 131403384971407)) (node (lf 53331750412365) (lf 1116992771199762486) (lf 53331750412365) (lf 53331750412365)) (node (lf 8255332403) (lf 107758515519556) (lf 8255332403) (lf 8255332403))) (node (node (lf 12013756563) (lf 927831143100301328) (lf 9002857882564526833714) (lf 12013756563)) (node (lf 9076653869361651925142) (lf 9298140883638609985564) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1108007568553951382) (lf 981897974504915022) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 16712130745) (lf 14966161496) (lf 16712130745) (lf 16712130745))) (node (node (lf 51131384569869) (lf 117660831875158) (lf 103361341489212) (lf 51131384569869)) (node (lf 9298023808194401697948) (lf 12215287862) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 1135030266232406172) (lf 1004410478170505224) (lf 1135030266232406172) (lf 1135030266232406172)) (node (lf 2023615) (lf 9003001974662858768392) (lf 2023615) (lf 2023615)))) (node (node (node (lf 9463472261) (lf 3162419) (lf 7748434233061047418900) (lf 9463472261)) (node (lf 25841275035655) (lf 112159850332176) (lf 25841275035655) (lf 25841275035655)) (node (lf 8043708269824413548682) (lf 8265105211006091182126) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 7181262891) (lf 105014501244966) (lf 7181262891) (lf 7181262891))) (node (node (lf 7526974222789667537028) (lf 3277149) (lf 846767995316830246) (lf 7526974222789667537028)) (node (lf 1378164162030911539) (lf 12080873500) (lf 1378164162030911539) (lf 1378164162030911539)) (node (lf 102157552558725185994768402) (lf 7600977398250670227520) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 68727597867093) (lf 1099000917779185732) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 810733704834072708) (lf 963877533110681628) (lf 9003001997752602951730) (lf 810733704834072708)) (node (lf 16711622839) (lf 16912449576) (lf 16711622839) (lf 16711622839)) (node (lf 121510733439179) (lf 9150666037728258162766) (lf 121510733439179) (lf 121510733439179)) (node (lf 16846250171) (lf 6789068426640514777096) (lf 16846250171) (lf 16846250171))) (node (node (lf 103914654638221) (lf 1080969474624847936) (lf 107758045757508) (lf 103914654638221)) (node (lf 96718788228421268288241696) (lf 123157516910646) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 141302345474209) (lf 1004384090159480844) (lf 141302345474209) (lf 141302345474209)) (node (lf 17249050865) (lf 765688907835981836) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 11208351879) (lf 3440961) (lf 846758101054357524) (lf 11208351879)) (node (lf 1035927981061849222) (lf 1135006071808557072) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 59928820162629) (lf 1080976072835465292) (lf 59928820162629) (lf 59928820162629)) (node (lf 7584211047) (lf 105014769680426) (lf 7584211047) (lf 7584211047))) (node (node (lf 11745222791) (lf 3244397) (lf 91265371340838) (lf 11745222791)) (node (lf 103916265447603) (lf 819754098697355292) (lf 103916265447603) (lf 103916265447603)) (node (lf 48933972369429) (lf 1135012667535818816) (lf 48933972369429) (lf 48933972369429)) (node (lf 1135043461982863540) (lf 990902975072010314) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 12416376981) (lf 11678277678) (lf 101160975990840) (lf 12416376981)) (node (lf 103916399583387) (lf 1008911876090232872) (lf 103916399583387) (lf 103916399583387)) (node (lf 51133398294605) (lf 1135039055815114836) (lf 51133398294605) (lf 51133398294605)) (node (lf 139105067049149) (lf 765686708812726280) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 778273) (lf 1008919579315667022) (lf 1098987168514834502) (lf 778273)) (node (lf 1728707) (lf 131954281152576) (lf 1728707) (lf 1728707)) (node (lf 1876163) (lf 1004423672578670604) (lf 1876163) (lf 1876163)) (node (lf 3326211) (lf 8117414146134136815628) (lf 3326211) (lf 3326211))))) (node (node (node (node (lf 155659) (lf 3326229) (lf 76971720179724) (lf 155659)) (node (lf 8191210140627507527822) (lf 1117012567442522202) (lf 7248478288) (lf 8191210140627507527822)) (node (lf 13893165191) (lf 16107044948) (lf 13893165191) (lf 13893165191)) (node (lf 2007269) (lf 909808494965243924) (lf 2007269) (lf 2007269))) (node (node (lf 5033271307) (lf 3293515) (lf 8117513229723985657876) (lf 5033271307)) (node (lf 8633913991695749628042) (lf 8265069165716397735952) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 61028331806795) (lf 7527136373262611120182) (lf 61028331806795) (lf 61028331806795)) (node (lf 1657395039200723052) (lf 1098983324787834936) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 1543675923) (lf 3391869) (lf 882798992701292586) (lf 1543675923)) (node (lf 93696104730989123407855638) (lf 9150512887853136592924) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 48934106587159) (lf 1135019264605585484) (lf 48934106587159) (lf 48934106587159)) (node (lf 2039929) (lf 990907373118521426) (lf 2039929) (lf 2039929))) (node (node (lf 12550627475) (lf 15033983072) (lf 7453376421863937851452) (lf 12550627475)) (node (lf 106115557187765) (lf 1117015860944044072) (lf 106115557187765) (lf 106115557187765)) (node (lf 123709890977949) (lf 12818571352) (lf 123709890977949) (lf 123709890977949)) (node (lf 115457138689183988937637950) (lf 7748542312855034740744) (lf 115457138689183988937637950) (lf 115457138689183988937637950)))) (node (node (node (lf 7158066364012550996100) (lf 3162407) (lf 8117315071340380995604) (lf 7158066364012550996100)) (node (lf 15100813457) (lf 98965710503952) (lf 15100813457) (lf 15100813457)) (node (lf 99740291233317385788735498) (lf 918833291707645998) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1974503) (lf 1099000914557960212) (lf 1974503) (lf 1974503))) (node (node (lf 42333143965709) (lf 3359063) (lf 6936804525309719674918) (lf 42333143965709)) (node (lf 16174669969) (lf 8855446040869469945872) (lf 16174669969) (lf 16174669969)) (node (lf 53331750412305) (lf 8265123229802647207990) (lf 53331750412305) (lf 53331750412305)) (node (lf 16443662547) (lf 1004418178778546244) (lf 16443662547) (lf 16443662547))) (node (node (lf 1220629) (lf 1008913528579162128) (lf 882803390747803698) (lf 1220629)) (node (lf 35737953558569) (lf 1474600) (lf 35737953558569) (lf 35737953558569)) (node (lf 66526426882133) (lf 1135020364117213262) (lf 66526426882133) (lf 66526426882133)) (node (lf 1153058410315284664) (lf 120953527591004) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 85837127663781805736280076) (lf 107214598209590) (lf 7453376426261984362564) (lf 85837127663781805736280076)) (node (lf 1564735) (lf 13825900622) (lf 1564735) (lf 1564735)) (node (lf 778327) (lf 1004418174752014344) (lf 778327) (lf 778327)) (node (lf 2105473) (lf 6936642381429482881036) (lf 2105473) (lf 2105473)))) (node (node (node (lf 13221601413) (lf 3424567) (lf 828743700665794580) (lf 13221601413)) (node (lf 30239724199943) (lf 131951059927056) (lf 30239724199943) (lf 30239724199943)) (node (lf 1679437) (lf 100067638411318) (lf 1679437) (lf 1679437)) (node (lf 16846250155) (lf 1004423674323501094) (lf 16846250155) (lf 16846250155))) (node (node (lf 918820095555379332) (lf 3408225) (lf 7453367402570055188518) (lf 918820095555379332)) (node (lf 102816619602099) (lf 112160655638556) (lf 102816619602099) (lf 102816619602099)) (node (lf 133605361377491) (lf 9150503900445091135552) (lf 133605361377491) (lf 133605361377491)) (node (lf 13724918087124272316500) (lf 122608834773062) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 5838921751) (lf 1116999920441557020) (lf 8117414170323392626744) (lf 5838921751)) (node (lf 16711688377) (lf 113261777895464) (lf 16711688377) (lf 16711688377)) (node (lf 121510733373595) (lf 1008923970718318676) (lf 121510733373595) (lf 121510733373595)) (node (lf 68727732084845) (lf 666607517010395144) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 121506572181645) (lf 112163272949836) (lf 945863679793578052) (lf 121506572181645)) (node (lf 12953559201) (lf 105565599039546) (lf 12953559201) (lf 12953559201)) (node (lf 1153045214564941984) (lf 860288693293219852) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 17249018081) (lf 6936804511016068513804) (lf 17249018081) (lf 17249018081)))) (node (node (node (lf 13356032135) (lf 3547567) (lf 882786896194338836) (lf 13356032135)) (node (lf 31338833174537) (lf 837748701165731856) (lf 31338833174537) (lf 31338833174537)) (node (lf 59928820162573) (lf 981897980544761934) (lf 59928820162573) (lf 59928820162573)) (node (lf 7449927759) (lf 860288695843356722) (lf 7449927759) (lf 7449927759))) (node (node (lf 1187857) (lf 3375473) (lf 945847187119161382) (lf 1187857)) (node (lf 134702859460787) (lf 98966516170780) (lf 134702859460787) (lf 134702859460787)) (node (lf 64327135158341) (lf 8265123235300205346880) (lf 64327135158341) (lf 64327135158341)) (node (lf 2023543) (lf 1098989367538212938) (lf 2023543) (lf 2023543))) (node (node (lf 12416360585) (lf 1597620) (lf 945857082723811384) (lf 12416360585)) (node (lf 138001260109995) (lf 1080976068271767592) (lf 138001260109995) (lf 138001260109995)) (node (lf 68725718605853) (lf 9298140915524447191126) (lf 68725718605853) (lf 68725718605853)) (node (lf 139104664395965) (lf 9002812823478508863496) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 188431) (lf 119859854393428) (lf 1098987168514900038) (lf 188431)) (node (lf 11953940561512599404548) (lf 13690896460) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 1892547) (lf 1098983321835044876) (lf 1892547) (lf 1892547)) (node (lf 3293449) (lf 882782498147827724) (lf 3293449) (lf 3293449))))) (node (node (node (node (lf 1204357) (lf 3473693) (lf 945832894810177548) (lf 1204357)) (node (lf 6509830173) (lf 1117015865977405536) (lf 134148204101712) (lf 6509830173)) (node (lf 1630405) (lf 131955757547606) (lf 1630405) (lf 1630405)) (node (lf 7449927719) (lf 945837291984273428) (lf 7449927719) (lf 7449927719))) (node (node (lf 9597722763) (lf 3457359) (lf 1098959680724205588) (lf 9597722763)) (node (lf 11142328850567594852366) (lf 981863889644453904) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 100949364644899552838074382) (lf 918834385179476022) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 1657395039200706640) (lf 103360469008444) (lf 1657395039200706640) (lf 1657395039200706640))) (node (node (lf 5570224147) (lf 3359103) (lf 93465736773674) (lf 5570224147)) (node (lf 135802102669491) (lf 1080949679992766492) (lf 135802102669491) (lf 135802102669491)) (node (lf 103367511432038939215151126) (lf 9298122895628379537484) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 66528305946681) (lf 1098993770618060882) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 14698373275) (lf 16644333688) (lf 103359999246396) (lf 14698373275)) (node (lf 139100906021045) (lf 102266258800686) (lf 139100906021045) (lf 139100906021045)) (node (lf 139103322218701) (lf 1004379691844468744) (lf 139103322218701) (lf 139103322218701)) (node (lf 2105567) (lf 990866690986868744) (lf 2105567) (lf 2105567)))) (node (node (node (lf 73733) (lf 3195179) (lf 7231889370199221420052) (lf 73733)) (node (lf 1466531) (lf 927820693310341136) (lf 1466531) (lf 1466531)) (node (lf 129207314784459) (lf 864786791604420654) (lf 129207314784459) (lf 129207314784459)) (node (lf 2040037) (lf 860290894061338662) (lf 2040037) (lf 2040037))) (node (node (lf 86321394720907) (lf 3211609) (lf 828753596807315494) (lf 86321394720907)) (node (lf 16107552912) (lf 837755296490520604) (lf 16107552912) (lf 16107552912)) (node (lf 62127843418129) (lf 9150512904345811009594) (lf 62127843418129) (lf 62127843418129)) (node (lf 16846315731) (lf 990899682979577924) (lf 16846315731) (lf 16846315731))) (node (node (lf 1243039678052057092) (lf 13087506460) (lf 9002920932959310135346) (lf 1243039678052057092)) (node (lf 1405189058732695606) (lf 13690830888) (lf 1405189058732695606) (lf 1405189058732695606)) (node (lf 1549304248956297302) (lf 9150548944137946316878) (lf 1549304248956297302) (lf 1549304248956297302)) (node (lf 8255135803) (lf 134148204101727) (lf 8255135803) (lf 8255135803))) (node (node (lf 103914386186389) (lf 918841538850160698) (lf 9002902928456405270596) (lf 103914386186389)) (node (lf 516143) (lf 15033860192) (lf 516143) (lf 516143)) (node (lf 1827031) (lf 1004423672310235144) (lf 1827031) (lf 1827031)) (node (lf 8658067521) (lf 9002677717688710758412) (lf 8658067521) (lf 8658067521)))) (node (node (node (lf 2617319431) (lf 3359035) (lf 9002839851673342902292) (lf 2617319431)) (node (lf 10847144912192706764806) (lf 864790094165835792) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 44535388921869) (lf 918839889180065856) (lf 44535388921869) (lf 44535388921869)) (node (lf 110016824881924623630630988) (lf 1099000915765919782) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 3154239499) (lf 3514795) (lf 882796793678037030) (lf 3154239499)) (node (lf 133603213615283) (lf 119857237147676) (lf 133603213615283) (lf 133603213615283)) (node (lf 1089990970954113218) (lf 8265069192104676802624) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 136905641320629) (lf 1098987168514957382) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 1499287) (lf 13087703080) (lf 7748515317645549535288) (lf 1499287)) (node (lf 67624059232299) (lf 918834384642424872) (lf 67624059232299) (lf 67624059232299)) (node (lf 9224371956933029675162) (lf 1008926169741606996) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 68727329366109) (lf 6936723444023752441864) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 8117288054694580748428) (lf 1008918479804039244) (lf 990899676335767620) (lf 8117288054694580748428)) (node (lf 9445602264933595545760) (lf 131953878499386) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 942181) (lf 909832137485139980) (lf 942181) (lf 942181)) (node (lf 17248821441) (lf 8117396131735627300876) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 1188959098322862084) (lf 3260741) (lf 882786898073387028) (lf 1188959098322862084)) (node (lf 58827831894059) (lf 7600923328666862616592) (lf 58827831894059) (lf 58827831894059)) (node (lf 59929625468941) (lf 117659824472148) (lf 59929625468941) (lf 59929625468941)) (node (lf 16175194343) (lf 105015306485810) (lf 16175194343) (lf 16175194343))) (node (node (lf 10035172900632860393480) (lf 3178869) (lf 9003001991155533185062) (lf 10035172900632860393480)) (node (lf 134702591025301) (lf 864776895999770652) (lf 134702591025301) (lf 134702591025301)) (node (lf 64327672078421) (lf 927853679062138956) (lf 64327672078421) (lf 64327672078421)) (node (lf 7986798647) (lf 12818514000) (lf 7986798647) (lf 7986798647))) (node (node (lf 101165808402580) (lf 12886237248) (lf 1098979471933505592) (lf 101165808402580)) (node (lf 9224227824150620029082) (lf 1008919572671741992) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 68725987057741) (lf 9150666042126304673878) (lf 68725987057741) (lf 68725987057741)) (node (lf 1153060609606779068) (lf 828737104132898824) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 1319055) (lf 131952334995540) (lf 111057922818122) (lf 1319055)) (node (lf 13758931077) (lf 131955086458956) (lf 13758931077) (lf 13758931077)) (node (lf 1925283) (lf 1004393986301149204) (lf 1925283) (lf 1925283)) (node (lf 3244301) (lf 882782500026875916) (lf 3244301) (lf 3244301))))) (node (node (node (node (lf 1204359) (lf 3473695) (lf 990868891083964428) (lf 1204359)) (node (lf 1319069) (lf 85771570872336) (lf 9003002015344788996178) (lf 1319069)) (node (lf 13289160840) (lf 131956025983066) (lf 13289160840) (lf 13289160840)) (node (lf 2023655) (lf 122605479329812) (lf 2023655) (lf 2023655))) (node (node (lf 11476787339) (lf 3244369) (lf 6789167522324991524902) (lf 11476787339)) (node (lf 16040452267) (lf 1134986279256752144) (lf 16040452267) (lf 16040452267)) (node (lf 999912930287337614) (lf 7896134305132256542774) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 7986913395) (lf 909834889686761540) (lf 7986913395) (lf 7986913395))) (node (node (lf 12013707411) (lf 3539327) (lf 9002839868166017318962) (lf 12013707411)) (node (lf 135801968418983) (lf 8265105201110486532124) (lf 135801968418983) (lf 135801968418983)) (node (lf 118211661586583) (lf 9150593979034708475980) (lf 118211661586583) (lf 118211661586583)) (node (lf 13872496543863466033208) (lf 120952655151192) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 33537319477269) (lf 918841538044854318) (lf 945859281747066940) (lf 33537319477269)) (node (lf 139101174472861) (lf 123156980039726) (lf 139101174472861) (lf 139101174472861)) (node (lf 1135030266232520908) (lf 860285394489851912) (lf 1135030266232520908) (lf 1135030266232520908)) (node (lf 2056415) (lf 9002956938666584981512) (lf 2056415) (lf 2056415)))) (node (node (node (lf 4630618117) (lf 3408175) (lf 9002776801278559600660) (lf 4630618117)) (node (lf 160535408869380) (lf 1116971880478474256) (lf 160535408869380) (lf 160535408869380)) (node (lf 120410416439435) (lf 981880382318870574) (lf 120410416439435) (lf 120410416439435)) (node (lf 7315742795) (lf 891817740720455718) (lf 7315742795) (lf 7315742795))) (node (node (lf 112709673787525) (lf 3391835) (lf 7231970444888118886438) (lf 112709673787525)) (node (lf 1466419) (lf 981870486713860124) (lf 1466419) (lf 1466419)) (node (lf 1728595) (lf 8043744288718243676218) (lf 1728595) (lf 1728595)) (node (lf 2007157) (lf 107759388057668) (lf 2007157) (lf 2007157))) (node (node (lf 12147925139) (lf 918841536836894748) (lf 97863783284786) (lf 12147925139)) (node (lf 12416639157) (lf 14630469672) (lf 12416639157) (lf 12416639157)) (node (lf 104575551798932480008470554) (lf 9298140911126400680014) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 16980598971) (lf 6789032397843495747592) (lf 16980598971) (lf 16980598971))) (node (node (lf 121508719730843) (lf 918839888039215168) (lf 8117477227315245695044) (lf 121508719730843)) (node (lf 1564847) (lf 102266795671606) (lf 1564847) (lf 1564847)) (node (lf 70925010280529) (lf 1098953083654496264) (lf 70925010280529) (lf 70925010280529)) (node (lf 8657969249) (lf 747674509326467084) (lf 8657969249) (lf 8657969249)))) (node (node (node (lf 9597689991) (lf 3277117) (lf 846758099175309332) (lf 9597689991)) (node (lf 127005338427527) (lf 963869285968166928) (lf 127005338427527) (lf 127005338427527)) (node (lf 59929625469003) (lf 1080969475765698624) (lf 59929625469003) (lf 59929625469003)) (node (lf 13429788191944845590604) (lf 882798991828877354) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 11745239183) (lf 3260771) (lf 891803991590617126) (lf 11745239183)) (node (lf 8929061901273753084066) (lf 138548935098396) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 8929206034056095482002) (lf 981890277923520576) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 136905641205941) (lf 1004418179181199434) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 12282159239) (lf 123156241842216) (lf 9002893914660080746552) (lf 12282159239)) (node (lf 94905178124558541550600218) (lf 1008908577555300392) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 53332555817045) (lf 1080987063388209236) (lf 53332555817045) (lf 53332555817045)) (node (lf 114852675792889672658288700) (lf 747672310840082440) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 8117414157133615890572) (lf 1135019269370642508) (lf 9003002007648207601732) (lf 8117414157133615890572)) (node (lf 680003) (lf 113262583201856) (lf 680003) (lf 680003)) (node (lf 13060808272824844976194) (lf 1004418175020449804) (lf 13060808272824844976194) (lf 13060808272824844976194)) (node (lf 3227907) (lf 7305757406889440149516) (lf 3227907) (lf 3227907)))) (node (node (node (lf 9731907719) (lf 3211591) (lf 9002902902068126203924) (lf 9731907719)) (node (lf 1342130966965346314) (lf 7600977371862391160848) (lf 1342130966965346314) (lf 1342130966965346314)) (node (lf 121509793800333) (lf 138550545711188) (lf 121509793800333) (lf 121509793800333)) (node (lf 16040943791) (lf 105015306715186) (lf 16040943791) (lf 16040943791))) (node (node (lf 10035389081661512728584) (lf 3252619) (lf 9002812842170206535722) (lf 10035389081661512728584)) (node (lf 9002857885867424759956) (lf 7896125283639350624284) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 64327403610133) (lf 8855365009061525962828) (lf 64327403610133) (lf 64327403610133)) (node (lf 16712130775) (lf 122610311200848) (lf 16712130775) (lf 16712130775))) (node (node (lf 1269787) (lf 13825761358) (lf 7305793462074738245692) (lf 1269787)) (node (lf 35738222026781) (lf 117653516222504) (lf 35738222026781) (lf 35738222026781)) (node (lf 51132995575837) (lf 9150593986731289870426) (lf 51132995575837) (lf 51132995575837)) (node (lf 1056887) (lf 9002857859474782650376) (lf 1056887) (lf 1056887))) (node (node (lf 1269903) (lf 981902379597906006) (lf 990902974870650954) (lf 1269903)) (node (lf 47834057990151) (lf 117661569302606) (lf 47834057990151) (lf 47834057990151)) (node (lf 8929278100447367282850) (lf 860288693830090772) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3375377) (lf 891789697939456012) (lf 3375377) (lf 3375377)))))) (node (node (node (node (node (lf 548869) (lf 3227925) (lf 8117477196528920117260) (lf 548869)) (node (lf 1826967) (lf 1135024766928781398) (lf 115455969345616) (lf 1826967)) (node (lf 98531217821735768159698950) (lf 14362001492) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7852564549) (lf 891794096455729172) (lf 7852564549) (lf 7852564549))) (node (node (lf 1187977) (lf 3162443) (lf 81371108868116) (lf 1187977)) (node (lf 1053944579064422562) (lf 9150503874056812068880) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 990904631520952460) (lf 1080987067951743072) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 1974385) (lf 945860937456959544) (lf 1974385) (lf 1974385))) (node (node (lf 10805715085) (lf 3539321) (lf 882798990822244394) (lf 10805715085)) (node (lf 31339772796967) (lf 7896134290838605381660) (lf 31339772796967) (lf 31339772796967)) (node (lf 102762974726248130400632852) (lf 1008918473160163404) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16577781943) (lf 115461539430482) (lf 16577781943) (lf 16577781943))) (node (node (lf 10537361547) (lf 14362894422) (lf 8117450201319434911804) (lf 10537361547)) (node (lf 1423205656265465914) (lf 1117010363385823272) (lf 1423205656265465914) (lf 1423205656265465914)) (node (lf 105181121531399715726917660) (lf 105014769737770) (lf 105181121531399715726917660) (lf 105181121531399715726917660)) (node (lf 974959) (lf 7453376393276635529224) (lf 974959) (lf 974959)))) (node (node (node (lf 1597579) (lf 3260709) (lf 747678907372978196) (lf 1597579)) (node (lf 1581217) (lf 8264843985735028801552) (lf 1581217) (lf 1581217)) (node (lf 99739700883462732043010058) (lf 136355548954736) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 16577781927) (lf 81371108990996) (lf 16577781927) (lf 16577781927))) (node (node (lf 7453250302387237781643) (lf 3293523) (lf 6936777503711955402790) (lf 7453250302387237781643)) (node (lf 8781505959233624260750) (lf 8265123208911926280208) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 62127843434573) (lf 1135007169977679926) (lf 62127843434573) (lf 62127843434573)) (node (lf 7718199347) (lf 122608700489796) (lf 7718199347) (lf 7718199347))) (node (node (lf 14161240211) (lf 79170474893328) (lf 882803388868755506) (lf 14161240211)) (node (lf 9076653869361651826838) (lf 9150593952646429409308) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1108007568553853078) (lf 1008919572671791182) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 17249018101) (lf 134153237332056) (lf 17249018101) (lf 17249018101))) (node (node (lf 85835946946058649289785356) (lf 123158390014048) (lf 1098981670956761148) (lf 85835946946058649289785356)) (node (lf 1135012671898730652) (lf 12483723322) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 1826911) (lf 74773166686216) (lf 1826911) (lf 1826911)) (node (lf 1958111) (lf 1098953083654602760) (lf 1958111) (lf 1958111)))) (node (node (node (lf 10000343173) (lf 3277107) (lf 9002812830075578630164) (lf 10000343173)) (node (lf 56628003282983) (lf 113259361976336) (lf 56628003282983) (lf 56628003282983)) (node (lf 8634004080183119200394) (lf 8265123225404600696878) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16040943819) (lf 91265841168422) (lf 16040943819) (lf 16040943819))) (node (node (lf 918813498284261508) (lf 3342685) (lf 8117414160427787976742) (lf 918813498284261508)) (node (lf 1378164161762451474) (lf 100066027552796) (lf 1378164161762451474) (lf 1378164161762451474)) (node (lf 102158438002440724053245970) (lf 918839882737614912) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 66528306045013) (lf 108858027147334) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 1237015) (lf 981874339434151964) (lf 1098976173398786098) (lf 1237015)) (node (lf 12953526453) (lf 100067638165544) (lf 12953526453) (lf 12953526453)) (node (lf 138003542139091) (lf 9298239990318203011150) (lf 138003542139091) (lf 138003542139091)) (node (lf 16846119099) (lf 6936642379230459625480) (lf 16846119099) (lf 16846119099))) (node (node (lf 121506840682637) (lf 1135012670153392192) (lf 990899676335702084) (lf 121506840682637)) (node (lf 11806492703664705601568) (lf 131953610063926) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 140752589668572) (lf 860278797688422412) (lf 140752589668572) (lf 140752589668572)) (node (lf 17249050849) (lf 801717704855011340) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 13355835527) (lf 3473729) (lf 9002857866071852417044) (lf 13355835527)) (node (lf 8486322024707295297670) (lf 7084369458605781860368) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 44535388872717) (lf 1135019268364009548) (lf 44535388872717) (lf 44535388872717)) (node (lf 7584211023) (lf 1004423674591936554) (lf 7584211023) (lf 7584211023))) (node (node (lf 13892706439) (lf 3309933) (lf 990883183661285414) (lf 13892706439)) (node (lf 101716973740181) (lf 837768497206870044) (lf 101716973740181) (lf 101716973740181)) (node (lf 51132995625029) (lf 8043744292016778559552) (lf 51132995625029) (lf 51132995625029)) (node (lf 1117027414004498612) (lf 1004423676739420234) (lf 1117027414004498612) (lf 1117027414004498612))) (node (node (lf 12416376969) (lf 11677491246) (lf 990893079265935416) (lf 12416376969)) (node (lf 138001394393259) (lf 927853678659469352) (lf 138001394393259) (lf 138001394393259)) (node (lf 68725718605909) (lf 1135043453861691476) (lf 68725718605909) (lf 68725718605909)) (node (lf 141304224719069) (lf 765686709349597192) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 221207) (lf 1080977171206242382) (lf 945864779305205830) (lf 221207)) (node (lf 1613893) (lf 136352327729216) (lf 1613893) (lf 1613893)) (node (lf 1876131) (lf 105012756578316) (lf 1876131) (lf 1876131)) (node (lf 3350935) (lf 846753703007846412) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 9518817189505810874372) (lf 3227927) (lf 990868890010124300) (lf 9518817189505810874372)) (node (lf 1318945) (lf 1080987066810892384) (lf 134148203937872) (lf 1318945)) (node (lf 15503909063) (lf 16643981396) (lf 15503909063) (lf 15503909063)) (node (lf 1876165) (lf 1004413777510744084) (lf 1876165) (lf 1876165))) (node (node (lf 2885902347) (lf 3342667) (lf 9002956945263654748180) (lf 2885902347)) (node (lf 1433647) (lf 8855364976076177129488) (lf 1433647) (lf 1433647)) (node (lf 61028331806791) (lf 7600923349557583544374) (lf 61028331806791) (lf 61028331806791)) (node (lf 1657386792662171728) (lf 882810542942093372) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 3422724115) (lf 3416479) (lf 9002893906963499352106) (lf 3422724115)) (node (lf 93696104730989123407757334) (lf 963856087936303132) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 65426915254343) (lf 8265105227498765598796) (lf 65426915254343) (lf 65426915254343)) (node (lf 66528440393817) (lf 1004423677276291154) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 14698111123) (lf 16107462768) (lf 891816085681651772) (lf 14698111123)) (node (lf 106115557187741) (lf 1135030259721961512) (lf 106115557187741) (lf 106115557187741)) (node (lf 139103053766861) (lf 122610311200831) (lf 139103053766861) (lf 139103053766861)) (node (lf 2105595) (lf 909801897425715208) (lf 2105595) (lf 2105595)))) (node (node (node (lf 1089541) (lf 3211559) (lf 9002758786880050085908) (lf 1089541)) (node (lf 15101075617) (lf 819734300642836496) (lf 15101075617) (lf 15101075617)) (node (lf 120410416455883) (lf 98967724130350) (lf 120410416455883) (lf 120410416455883)) (node (lf 2040039) (lf 860280998456541222) (lf 2040039) (lf 2040039))) (node (node (lf 9887580933094851559428) (lf 3408215) (lf 7231952430489609371686) (lf 9887580933094851559428)) (node (lf 16174817425) (lf 9150593946049359642640) (lf 16174817425) (lf 16174817425)) (node (lf 62127843434513) (lf 864793388674187322) (lf 62127843434513) (lf 62127843434513)) (node (lf 16443662515) (lf 107764958036036) (lf 16443662515) (lf 16443662515))) (node (node (lf 46731190509573) (lf 89620666974236) (lf 9002893911361545863218) (lf 46731190509573)) (node (lf 66524816023607) (lf 12214255656) (lf 66524816023607) (lf 66524816023607)) (node (lf 66526963769431) (lf 8043744299713359953998) (lf 66526963769431) (lf 66526963769431)) (node (lf 2056315) (lf 122610311331932) (lf 2056315) (lf 2056315))) (node (node (lf 85837127663780156267462668) (lf 1008906383028650038) (lf 891820483728162884) (lf 85837127663780156267462668)) (node (lf 532543) (lf 1474644) (lf 532543) (lf 532543)) (node (lf 778319) (lf 74773166751752) (lf 778319) (lf 778319)) (node (lf 8658067577) (lf 7231790286609372577804) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 13221666949) (lf 3522871) (lf 7748461254658811691028) (lf 13221666949)) (node (lf 56628540203047) (lf 136349106503696) (lf 56628540203047) (lf 56628540203047)) (node (lf 44535388921925) (lf 864793395116638266) (lf 44535388921925) (lf 44535388921925)) (node (lf 15772246187) (lf 105014501408806) (lf 15772246187) (lf 15772246187))) (node (node (lf 1171471) (lf 3440993) (lf 882796791798988838) (lf 1171471)) (node (lf 100617462112403) (lf 113260167282716) (lf 100617462112403) (lf 100617462112403)) (node (lf 120410953375891) (lf 927847081992372288) (lf 120410953375891) (lf 120410953375891)) (node (lf 13724936101522781798484) (lf 990900776048754758) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 10256777044238822162438) (lf 1134996726765027356) (lf 846777892263657528) (lf 10256777044238822162438)) (node (lf 1116998273120780468) (lf 12080283688) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 138003407855819) (lf 1080981565829988436) (lf 138003407855819) (lf 138003407855819)) (node (lf 68727732019261) (lf 7748299118475156291592) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 121508719730837) (lf 963882483530252364) (lf 8117513256112264724548) (lf 121508719730837)) (node (lf 17248559293) (lf 12482936890) (lf 17248559293) (lf 17248559293)) (node (lf 140752589668512) (lf 882810539720867852) (lf 140752589668512) (lf 140752589668512)) (node (lf 17249018049) (lf 7231952416195958210572) (lf 17249018049) (lf 17249018049)))) (node (node (node (lf 7305658333200028598407) (lf 3178821) (lf 7748515297854340235284) (lf 7305658333200028598407)) (node (lf 3825541129) (lf 8264979093723850162192) (lf 3825541129) (lf 3825541129)) (node (lf 59929625468997) (lf 1008919578309034062) (lf 59929625468997) (lf 59929625468997)) (node (lf 7449927727) (lf 882810542271004722) (lf 7449927727) (lf 7449927727))) (node (node (lf 44531361898509) (lf 3457393) (lf 9002956955159259398182) (lf 44531361898509)) (node (lf 134702322573461) (lf 1135006072613863452) (lf 134702322573461) (lf 134702322573461)) (node (lf 46734814781461) (lf 9150566950839874437184) (lf 46734814781461) (lf 46734814781461)) (node (lf 8121147495) (lf 1099000918181838922) (lf 8121147495) (lf 8121147495))) (node (node (lf 12416458889) (lf 12215148598) (lf 8117513249515194957880) (lf 12416458889)) (node (lf 138001260044443) (lf 1117004865827602472) (lf 138001260044443) (lf 138001260044443)) (node (lf 53332555767885) (lf 8855446079352376918102) (lf 53332555767885) (lf 53332555767885)) (node (lf 1153060609606975708) (lf 6936804508817045258248) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 86441664369572614215221262) (lf 123156241842260) (lf 1098987168515063878) (lf 86441664369572614215221262)) (node (lf 11953940565910645915652) (lf 117661435084876) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1892515) (lf 1098955282677751820) (lf 1892515) (lf 1892515)) (node (lf 3326217) (lf 7748515293456293724172) (lf 3326217) (lf 3326217))))) (node (node (node (node (lf 1335429) (lf 3490077) (lf 9002956940865608237068) (lf 1335429)) (node (lf 4362346513) (lf 1135030264486920288) (lf 990907372917162066) (lf 4362346513)) (node (lf 13356277897) (lf 136353804124246) (lf 13356277897) (lf 13356277897)) (node (lf 7986798631) (lf 1004418175557320724) (lf 7986798631) (lf 7986798631))) (node (node (lf 10403029131) (lf 3490127) (lf 990873289130475540) (lf 10403029131)) (node (lf 11142328850567594819598) (lf 1008885487811330064) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 131405532717255) (lf 8265060179407863906358) (lf 131405532717255) (lf 131405532717255)) (node (lf 1974511) (lf 105015977639996) (lf 1974511) (lf 1974511))) (node (node (lf 5570453523) (lf 3383707) (lf 1098971775352045610) (lf 5570453523)) (node (lf 101717107859607) (lf 1116978477548601372) (lf 101717107859607) (lf 101717107859607)) (node (lf 103367511432038939215052822) (lf 8265123241897275113548) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 13872528070710259515480) (lf 1098993765584724050) (lf 13872528070710259515480) (lf 13872528070710259515480))) (node (node (lf 8043618171440365453450) (lf 16644595832) (lf 990895278289190972) (lf 8043618171440365453450)) (node (lf 139100906021021) (lf 105564793733166) (lf 139100906021021) (lf 139100906021021)) (node (lf 123709890863261) (lf 860268901815189512) (lf 123709890863261) (lf 123709890863261)) (node (lf 2105535) (lf 74774039101448) (lf 2105535) (lf 2105535)))) (node (node (node (lf 4630585349) (lf 3309867) (lf 765693305882492948) (lf 4630585349)) (node (lf 19596115972) (lf 79170474672144) (lf 19596115972) (lf 19596115972)) (node (lf 120410282221707) (lf 918829987132964910) (lf 120410282221707) (lf 120410282221707)) (node (lf 2040049) (lf 882810541465698342) (lf 2040049) (lf 2040049))) (node (node (lf 112709673787531) (lf 3277145) (lf 8117396146029278461990) (lf 112709673787531)) (node (lf 131954281660560) (lf 918820090991149084) (lf 131954281660560) (lf 131954281660560)) (node (lf 62128917192721) (lf 981886979388637242) (lf 62128917192721) (lf 62128917192721)) (node (lf 16846315699) (lf 990899676537126980) (lf 16846315699) (lf 16846315699))) (node (node (lf 10182981046450943836164) (lf 837759151358033948) (lf 945853783786258482) (lf 10182981046450943836164)) (node (lf 1405189058262908968) (lf 13825065000) (lf 1405189058262908968) (lf 1405189058262908968)) (node (lf 1794139) (lf 9298122896727891165262) (lf 1794139) (lf 1794139)) (node (lf 16980599027) (lf 134155384815724) (lf 16980599027) (lf 16980599027))) (node (node (lf 121506572230805) (lf 107214866645050) (lf 909834882237677636) (lf 121506572230805)) (node (lf 1581247) (lf 16107602032) (lf 1581247) (lf 1581247)) (node (lf 1827023) (lf 74774039224328) (lf 1827023) (lf 1827023)) (node (lf 8658034801) (lf 6789149493632830849036) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 4764803079) (lf 3391803) (lf 7231970434992514236436) (lf 4764803079)) (node (lf 10847144912193109417990) (lf 918833289694380048) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 51132458688581) (lf 927847088434823232) (lf 51132458688581) (lf 51132458688581)) (node (lf 13429788193594314408036) (lf 860285396771553322) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 5301985295) (lf 3539297) (lf 9002893904764476096550) (lf 5301985295)) (node (lf 102816619585683) (lf 123155772080156) (lf 102816619585683) (lf 102816619585683)) (node (lf 981902380672499858) (lf 9150512907644345892928) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 139104664576181) (lf 1099000917913403462) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 1761431) (lf 113260637044776) (lf 882806687940509752) (lf 1761431)) (node (lf 32439015923739) (lf 927841584031383592) (lf 32439015923739) (lf 32439015923739)) (node (lf 9224371956933029609626) (lf 1080983764853276756) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 68727329366077) (lf 7231871349203642138632) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 8117414157133615939732) (lf 1080976071694614604) (lf 107759388000324) (lf 8117414157133615939732)) (node (lf 565315) (lf 136351925076026) (lf 565315) (lf 565315)) (node (lf 876647) (lf 76972189941772) (lf 876647) (lf 876647)) (node (lf 3162371) (lf 828739304498331660) (lf 3162371) (lf 3162371)))) (node (node (node (lf 9740061023700435124228) (lf 3293509) (lf 9002893894868871446548) (lf 9740061023700435124228)) (node (lf 1342104577880973322) (lf 864770298930003984) (lf 1342104577880973322) (lf 1342104577880973322)) (node (lf 121509793849541) (lf 119858847760468) (lf 121509793849541) (lf 121509793849541)) (node (lf 16175194319) (lf 97862910869554) (lf 16175194319) (lf 16175194319))) (node (node (lf 82209907356971112272592904) (lf 3277173) (lf 1098969576329019430) (lf 82209907356971112272592904)) (node (lf 134702859460757) (lf 8265006121918684200988) (lf 134702859460757) (lf 134702859460757)) (node (lf 51133264076821) (lf 7896134317226884448332) (lf 51133264076821) (lf 51133264076821)) (node (lf 7986667575) (lf 6376063056) (lf 7986667575) (lf 7986667575))) (node (node (lf 101165137297544) (lf 13087801408) (lf 990893080339775544) (lf 101165137297544)) (node (lf 9224227824150619963546) (lf 1080977167783411752) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 53332555702301) (lf 9298239994716249522262) (lf 53332555702301) (lf 53332555702301)) (node (lf 1139548161054572732) (lf 828737105475076104) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 1564833) (lf 131954482479188) (lf 1098989367538090058) (lf 1564833)) (node (lf 1026932878448541828) (lf 136353133035596) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1990851) (lf 860280997248581652) (lf 1990851) (lf 1990851)) (node (lf 3260685) (lf 9002893890470824935436) (lf 3260685) (lf 3260685))))) (node (node (node (node (lf 1335431) (lf 3490079) (lf 9003001976861882023948) (lf 1335431)) (node (lf 10805813393) (lf 810733704497561616) (lf 1098993765584830546) (lf 10805813393)) (node (lf 1663051) (lf 138553095848026) (lf 1663051) (lf 1663051)) (node (lf 1892551) (lf 990896931314827284) (lf 1892551) (lf 1892551))) (node (node (lf 13624270987) (lf 3162451) (lf 6936741474914936373286) (lf 13624270987)) (node (lf 11745419407) (lf 8265105194513416765456) (lf 11745419407) (lf 11745419407)) (node (lf 1071978770998050958) (lf 9150512902146787754038) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 7852679251) (lf 909834883244310596) (lf 7852679251) (lf 7852679251))) (node (node (lf 14161191059) (lf 10939924496) (lf 7231970451485188653106) (lf 14161191059)) (node (lf 135801968418967) (lf 8855401011470265925660) (lf 135801968418967) (lf 135801968418967)) (node (lf 135804116164759) (lf 9298167931624653324364) (lf 135804116164759) (lf 135804116164759)) (node (lf 13872528070710259286072) (lf 122610311200856) (lf 13872528070710259286072) (lf 13872528070710259286072))) (node (node (lf 33537050976269) (lf 1008913530592428078) (lf 8117513251714218213436) (lf 33537050976269)) (node (lf 139100905971869) (lf 131953073193006) (lf 139100905971869) (lf 139100905971869)) (node (lf 1008927827197264028) (lf 860288693024784392) (lf 1008927827197264028) (lf 1008927827197264028)) (node (lf 2056383) (lf 74774039166984) (lf 2056383) (lf 2056383)))) (node (node (node (lf 172037) (lf 3440943) (lf 6936777493816350752788) (lf 172037)) (node (lf 19596607492) (lf 12080775184) (lf 19596607492) (lf 19596607492)) (node (lf 129206509461643) (lf 1008901980485746734) (lf 129206509461643) (lf 129206509461643)) (node (lf 7315742763) (lf 909832139229970470) (lf 7315742763) (lf 7315742763))) (node (node (lf 112710479126669) (lf 3490139) (lf 7453331373773036159014) (lf 112710479126669)) (node (lf 32439284424723) (lf 1008892084880736284) (lf 32439284424723) (lf 32439284424723)) (node (lf 50033618231379) (lf 8265105217603160948794) (lf 50033618231379) (lf 50033618231379)) (node (lf 68727597867123) (lf 122608700719172) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 10537312389) (lf 927831143905607708) (lf 1098976173398556722) (lf 10537312389)) (node (lf 136901614297269) (lf 15033172008) (lf 136901614297269) (lf 136901614297269)) (node (lf 104576584825608357357961242) (lf 8855446074954330406990) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 16846315739) (lf 630578719991365640) (lf 16846315739) (lf 16846315739))) (node (node (lf 88521223348365) (lf 927847087293972544) (lf 909834884116725828) (lf 88521223348365)) (node (lf 1581121) (lf 105565330604086) (lf 1581121) (lf 1581121)) (node (lf 106390194929471084095537184) (lf 1099000913752653832) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 8657969217) (lf 747674509863337996) (lf 8657969217) (lf 8657969217)))) (node (node (node (lf 10134560903) (lf 3350935) (lf 7748479269057321205780) (lf 10134560903)) (node (lf 819750800901554310) (lf 981883684477681680) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 51132458688525) (lf 1135012671294242880) (lf 51132458688525) (lf 51132458688525)) (node (lf 13429788193594314358860) (lf 1004410480452206634) (lf 13429788193594314358860) (lf 13429788193594314358860))) (node (node (lf 13892722831) (lf 3309923) (lf 909818389563260966) (lf 13892722831)) (node (lf 8929043885775664726162) (lf 810743600907665436) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 51133264076883) (lf 1008911876090396736) (lf 51133264076883) (lf 51133264076883)) (node (lf 139104664461493) (lf 111063492919370) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 14429642887) (lf 123158389325864) (lf 8117459206319666413624) (lf 14429642887)) (node (lf 103916399648939) (lf 918839882200645672) (lf 103916399648939) (lf 103916399648939)) (node (lf 53332555817037) (lf 1117015860944044116) (lf 53332555817037) (lf 53332555817037)) (node (lf 114852675792889672121417788) (lf 8117315064743311228936) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 270363) (lf 113260637093966) (lf 1098986069003436100) (lf 270363)) (node (lf 1614019) (lf 12885590080) (lf 1614019) (lf 1614019)) (node (lf 1892581) (lf 105012756414476) (lf 1892581) (lf 1892581)) (node (lf 3285391) (lf 846753701128798220) (lf 3285391) (lf 3285391)))) (node (node (node (lf 9731907719) (lf 3227975) (lf 9002920916466635718676) (lf 9731907719)) (node (lf 102816082649227) (lf 918813494458548240) (lf 102816082649227) (lf 102816082649227)) (node (lf 120960038027460) (lf 1008923976355545174) (lf 120960038027460) (lf 120960038027460)) (node (lf 16040911055) (lf 1098983324385181746) (lf 16040911055) (lf 16040911055))) (node (node (lf 10035389081661512712200) (lf 3375481) (lf 828755795830571050) (lf 10035389081661512712200)) (node (lf 1098979476296319124) (lf 8043699236229295472668) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 64327672045637) (lf 9150512914241415659596) (lf 64327672045637) (lf 64327672045637)) (node (lf 16712130743) (lf 7248535632) (lf 16712130743) (lf 16712130743))) (node (node (lf 3959660571) (lf 13826023502) (lf 7453367414664683094076) (lf 3959660571)) (node (lf 68723839311931) (lf 123151745450024) (lf 68723839311931) (lf 68723839311931)) (node (lf 68725718556701) (lf 9298167939321234718810) (lf 68725718556701) (lf 68725718556701)) (node (lf 1056879) (lf 882780299124572168) (lf 1056879) (lf 1056879))) (node (node (lf 1564827) (lf 1008923975214694486) (lf 111057922883658) (lf 1564827)) (node (lf 12027736550504854511682) (lf 123159127523406) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 1876069) (lf 860290892853379092) (lf 1876069) (lf 1876069)) (node (lf 3457297) (lf 891789699281633292) (lf 3457297) (lf 3457297)))))))
set_option maxRecDepth 524288 in
private def p33782 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x40bc87784ef21ad4eae114817489b304a426c53a98ad215cc6be53a78b521f042df92e7078d4e961f1864f0bf94e8e5f3837d17ad4e860259280804317b401082648b9716c411487c70b954a4e026929286eb0ee41ba539f83e207ec0b8539d89b613540ad85269073217c41c43f788ee0fda9cdd38d273308740fd81d6a72f047c26d53958f261dd29c9c06104c94e462d985b509a94e3e31386250f554e3610e8170a7170f9408f84d8a7131cf41ba52d98f8a4b629c3c7c907a94e161f284d88fdb23243f65383844a05e29c0c155064d4dfe8da91c10916472a9bec2310c4209829bdc3b7044e0e6c1ea48ed8d2620ee476883aa6f3034414b437787720dda9bbc3b90e7a0dda9bac18903b14dce32780a505151a06340867d0bf90fae1eb83eaa6e3022c13e45cf8fa2173a803d00726e23fcc22c901ca6e3401c9b884571fe94dc622e9007a012401c2378feaa6df18fc045926504fa4db693487f2a6d71ec43ae536982ae14929b3c3b90d561abc1bc525f87b6191492f936288bf117c22d91daa6cb07c40fd8172a6c7024413e53618c060fc243bc8c910ed4d7e0f881fb02f14d76088803f09e24a3c9add28502694d66464880aa6af1a6434b87aaa6ab1db4372535390f2203642f880ca6a317a42f58748a48b18a4922425d8f3e1e6c12e82a6a69f14c42df449f8b62037c24f534d876e1f5411783d4a6971f542e65349896e1ef4334934791a24d1647888ef0d254d0e33483b501a20a529a0c7b507894cfe2d487bd096e170299ec3d708ca180c1f6526581164aea472c6010eae1972419c60511c6239448488fd10662094932823ea677181431f808b256209ec99cd26910414cde09a82c7108a201299ad3070f861eaa999c3e10b6e16d420953298faa4ca2998c7250e561eaa997c4fd02694cb6048827a908b2424422532b97e6194c61253298b6208bc2e75327844a4c9606f8108a15f09bc13590aea647182430291de82f705ec8e48607242905ee3008603239505de0bb81f302f5137609484dc861b0ecc18653218fd621c2971c3af25c54c7e01b83eca63b0f8403380e908254c6e8e2846f24154c668e2847320194c5e04d8444a62b12dc2558a7ca6272184988c91710754c3e0fb8209021106a62d485c103524c364668813921e204a985c2272613055c0bc53078e721cdc2fe40cd8ac62fc2064c0c900260332131c23104c54c1604d8446a48b08c49225303a602472497b91b6a6034c0422d845920214c068fa847320014bfe30687290c714bf60f480faa5f71cec2c98774a5f306042a052f788c211647f652f58cd21a4a979c66904860a5a931c5b701d2498a978c09b08914bbe7bf8f9708e63cfa976d2ed239211c480852ed88de11d47f652eba01e484423991c6a5d316a410d92e30b824b9e43488d391aa234a972c3b3065a4b8e10d83c8a5c3012c08c802ca5bf0554113834102f14b7639a818306b54b6e1dc874525b319cc3d552d78b660ee43a387aa83bb1ae409482de83b7076c0f881dca56b177495a865ca5ab186402d8404a5a7089408452d184d64b3e11d8077259b208c3f5c90b0fd520b602581cb02891f663ec882d04a54b2e02b8078a5930a3c963c0ed05694b1639e87aaa5871f143b752c1a53e209295fc46522e54af63aa84750cb94aee018846d01e202c295cc87b10dd4ade2ee92b591c6242446c52b38eaa140c36752b1807608fa957c63d0cb14ab602292ab820a031a954c63f0cb14a9e10e8174a54b030c0d981bf04194a8e1f6865d254321cc94fc8fd11c9040e0e2810301854a763ab86cea5334a6441947df8fbe23dc367529b8e1205841924887910e4a66484886ea52f05a40b1820ca52b181c020850507e14a4e23e83f6a52313c40888136a51f182411f528d8e120584292528b842a07bc2df881b122e232a944c3dd0d3e04442645287826e4a16413880991d62022941c88712121fca47fc7230e4e1eaa425c71f1096245c47f52818132030a93cc5b10b9d197e1f19278862f188418b806904c9196e32f85d30cb549fe0b5927d82ca083293dc63d08ba197293cc64f014a111a93bc74506e5046e04c82990511046608d81190419498e341849e8ef316dc34184a28eef1ddc3c78778a47b08d4177923c800f001c0019262a4eb1a84163527382aa0cf40b852718b6e127a441c8c9110549be3c68693122a23b648b88eca4db2424443526b87be0fda43dc7d910f5495e1ef9256a4d3242441952678fb62222932c003114b18fc13d485382ae08323f3c7e710a521f63ef88a4908f1f7c42347db8fb621f2931c63d0851498644588fd1145497e21487e3106d497632e925b910e242447152598f621a4a417c90b105d495e30883f6911b04740a247e38fc6223241ac82f121620d292ac9091059494e08f8144a4a303fc927c8d10fff23c43ff524d82b6057c016524b82ba0564016524982a6054401652478e76062c2aa524580da0992921c5b3085e127a1e3c3af078d1bae173811d05bd1b9637585e30dc9490654d8a970a5e2a4a91fc46f1f2948f608e86af05bd48ee10e815502f148e60c3818b089148de3cb8795036e070c106523583ea07f40ec52338f2e1e3c0c48374a4530134914523180960512917c4e109e64232916c3d709f60faa915c035007e00ec79c522988f20fda913c21b0789) (ReplayFast.packedGroup 6 0x200c34953f98ffe20529fbc87d10e94fd6398853ea7e7238446e53e9840605e29f2c75f27bf238446653cfa67e493c07e53c9845249e29e0c22324f14efe2448483085e168202fc05d00be0832407c7e1101d494625b9251267d4ece0f788daa73b03ec3488803900623ca9c0c67709414de630393e4a6c31024293534f81a603f29a5c7b30af216fa9a0c8eb0d214cbe09486b905c14cb6008801d02894c7e3ae86010ebd4a9602592a4a5f30f949ce528b8b524a2a951c3d725454bde11893e883c31bc40f052ed8a624efa975c3bb270106a610a81a8a5a300d496852e984624f7a972c53127814b6686893b2a57b00cc99752b38f724d3a92fc601256548b6304929ca44f180495e491d875e4ba248dd2ed25d524662d593ce922f0ef49e4445f88c2117a48ac73925b1243e048925e87ef0f8c1fb490d876a4de2485c5b1269524261d7934092070f5c9b048fd87ae4c7a47bc645265923c62d592f891df00fc94748d58f824b92464c45325ed040e0228102823708cc08d43c9875e0f2214ac3b5052910b61ed842c8b8316a42e043ff87b20ffa202c3d908090c3e1d9830e852f0ed414b442987b610a245fc3af244d0f161d783c487870ebc1e143c1875e0f021f6c3d707d921b6020922c87d30f5c1f443f187ae0fc2263c3dd098d10061ec840088070f64201440787b2101a261c3dd0985132e1ee84ca898b0f74262453d8b5614f22a0c5ab0a8112462d784908a7716ac29d486b90da21aa427c86d109d210e4368842900721b440141ef91aa07ba40bc8d5102d225e46a889690bf235445f480191aa2002007c85f001d20ae42f882a8ff7217c3fd47ef90be1fba3f0c8c90fc122e646488b88ff323243fc48a79192229a049c8f1012523ae47888ee912b23c444a48ab920622aa458c90311612386487890c917b243c45e4857921e215a46cc91711b11f9648b87e49177245c45d48ad922e22b2448c9171121215648b885491bf23ac47b48c591d6231245bc8eb116d2176475885c90a323ac428489d91fa2272445c8fd11151fd647e87f4916b242c45a489b9216226a40ec90910391f5e48487d6913f242444f478d923a1e3246ec9190f19236e48d878c91b324543c645dd91ba177240fc8db0bb9207646c85dc903723842ee480f91be17720f7c81f03dd1fc640e81ee8fcb206c0f7414f901e053a049c7f10125003e3f2800e8fc31f8400747dd8fba003a3ebc7d7001d4fc6300823ea7df013c935435b87620d6a1aec3b106b9150e2d585428a7f16ac29f45138b5a144a28ac5ad0a2914662d685188a2f16b428b44958b5e1252249c5af0925109e1ed842688570f6c215442587b61092264c3dd099116fe2d485bea45f13ec91753e384664f8a9ebc21b27ad4f2e1dc93ca8b9f16c42e75387876e4e1a9cac79b27294e4e1189392a5270f7c94953698b6a4da29d2c23327494e261dc9388a72f0f949cb537b868e4dea99fc219267d4b8e3e092e2a6c719149b1425d81ca097298bc3e3262d137635c84dca5e30f8c978529587ae4a529f6c60525614b761d892dca60b0f8c98252d587b24b5293bc3b924ed491e2c99246854f0ef415344a38b6e128a142c23305090a261198288850f08cc143522987c648a22a8c5b30aa1112e1f1844a888b0f8c222444387c6110a375c2350dd512762db849c893716dc24d44a18b6e1282191c3bb06450c9e1dd832686530eec19444d587ca13521bcc3b906f10dce1dc837286e30ee41b8426584620992130c23104c1099e1188266851708cc14542db846a0b6a16fc23505bd135e1f284d684bf08c412f45298b6a14a2293c5b50a4d14962da852486430eec190432587760c92171c23505c50b7611a82dc85c308d4170428d84660a32209c3e10825111e1f1844688930f8c22444db87ca136a290c5b50a41148e2da852287ab0edc1ea53dd8cee490a2acc5b30ab115562d985548aa716cc2a945578b66155a91cc3e3247117262d885c88b8f16c42e345cd8b6217329ecc3e127b94e461a293d8a6e70f949c845fb84664dca010c5fb00414a362da928c83bb08d40ee529b87764a6a18bc231062d4fae0279256a7d31884132480b9192202c09a53e78c1a18e42f586e2909b240c42653e58d9a0fbc43b88f8a1df043c9d75029a05243ba9f1c29b013a0a229f0d35911f14f7e03293db04c54f76036862908254f6e07280e100590fbe1eb83eea7b30eec37f815506494f5e2d487c10b7d4c562589314a1a3434427184fd09f241ba8e6c37d27ad434686884f109da41c2868d08b0a0a473226cc3e509b140ae86890d30a0a40aa868c4fd09f24092814d3d92052141486853d989e213b481253d78ae64e9a9eac15727594f4e109837d27a305fc0d541e18f7216b49e784bf117622f448b890f119622bc9a781e10a2920664368818a74f086c9d353cf83061cd425f853ea79b08940b853cb8e7a0dca9e4c28106e5170e2d485c2a78f14c42968b848ceb40ac862819f1f7d19ce33a86730bf94f161dd815506414f0e0c2802ca78308542b993bf8b521ee49a78717277b233c480c90312014eee2d482150ae616fa9dcc6210c714ede2fe8639260e4b629dac2a10d2e0aca9d9d07723b213948e953b18f221e643b753af87ae010409a935307dd136635c84d8a7474e8c56d53ad8b6a1c142078526a1df)) (q (ReplayFast.packedGroup 6 0x1914215407b9c622d2401f956d10524d6409887ed2af6391427d8e372ae6371c0cf8e3505e638cc20d8d9b04de01eaabdce31007e4d6cab64cbb86fa0e0c65d556d807e55b411f557988de393aabbc1d107720edcabac76d074d558e0cc9562aae718449494bcd87022f32ab8c82711be1b22ab7c20503ee05c2ab6c6051c9d390e35686e09c6304440878e432ace38c2ab5c03f026955a627e8e44aacf0ee41dd956582521ae417155638e960e9aab0c60f2a9f01349354e2f8c7e553c717555fa53e195aaaec5450b45556e08282b0aab30ee41de9548aaaf0cb455853378d42043c99b833127c304d49f086ccaaab072c1d055538d5e0b72629c37d18a5554604580b2aa9f0ee41de863b0c7a0a340528e3eaa9b0d4caa5c63f26e12bbe3fa882495d30734918407b80f603c47204ae795d22b9c1bf8aeeaa9302641425547807e4a1609a9285047955163538117098d550e11f95418d9a54fe46f882696930eec5a48ba4aa7b1a843664b49876e2d241de8637056554ee356939696930eec1db8bb9069e38cc1978331169154e6030825eaa6f0ec439988d8a8ab085ca2a44d189a214a2a3dc6b728f554d601f8236a80f1f44a035533845a173aa98d4f5089554be0fd8558a8ff035ca3f552d82ae05caa95c09f012a120a248c21901a612442e15529817e087c0ec552780f24b3411e5525832a1d1c2aa54db8f66536aa91c0d901b600b2a90c7cd2809020e0c38185010601f4016549b84521f1ca4d551fa8360f22a8ec17f0e660d6a117c22f1215546e3838328aa3308b493c5491843212b4a4855178dee053418755158af206b2a89c60b07dd5446925802d059e0c92970c09904664b82995d32b18413ece0d181a51f65543ea878c1f0ac62b72a87c5610af22b52a86c1610a514f9639893e4aa171bc438d5201830a074a8ded00708be46f42399200aa13049c091820caa0f51640aa82eb02e954162ba85770ade2c62a81c1890726074a548d503155e12945485503896612a46a055018772062410654a581ce19dca5254ff83120ddaa7ec18b086a155aa7dcd2b095a2a6aa7cc4ad19ad53de69d84ad155152d6144867b296953d634180e9094153560a694d4a9e7215c4315377872e4ddaa0bc21b282d514639a9450a8bb163ca2e54f183124e229a0c6af0dcd21661ae885903594bf62c086530f620854258946f26824f92400c2111002205c97e54ef815a0844259946f29db493c07d548ba91603eaa75c045018553a6326828aa9cf1cc43af54e590b206aa9efc57127bd12462488895912a2342a71c3210e060b82a70c11d05b5537e0b08526a7bf4dac9ef933ea9bb055c29354db8b7e4f7c3ae484f909e1e329f2c7b327c953661f283e30aa5535e0c481d6a9ab1bdc18654cf885e533aa69c14d0dee4ecaa68c15502e201c407e54cf8f1e1e4ca66c557299707f49384859902e21629a0c8d10f064d02a64c04b0185531e0ab9360a98b217c42c54c3830214faa60c1fd0aad01fe0ed923503b201fc08453c38b6e1284106840d278551a6111946880ff011c03f948ea97f037c33b94bd88121282a3ec3b928f952ee023805f005952e6204849aa96f469c8308505230952d63279270a9671f442e354b184d64322a57c15502e952b63e393c8a95717842f886e6a95308740eb54a79162233aa52c40d0941528e39c828aa9431f143ba549f8c1a1b9aa4ec55b0b95526e2ca85cca93322f446654978446165ca345495878e06b4a49c81710d1524606980faa63f4c7c1f754198f8e5062a35c17f28d5523e0c28187005951ae1c0946aa91b1ab49c5548b8ffe1fc2449c8bd11254dde0c49376a9131e443cc8774a90f02cc32e94858ff623a2a41c7010f555206210947f8ce21242a3ec74106ea51ee35987aaa8f319c414a537584424dd2a3bc74506ed51d63eb8821047d51ce0bf837d035951161c19444a8e30844a37866f870219baa37c57928db1ecc2e0546b8e660d72a34c7d10b99214e2da8852a8cf1ed4a32c3c728c71d7ca30c8e110c5513e09f944ea8bf225c46d545d8e7650d60c59434a82b086ca0a531f905621e22a0c7350842150237ac7470ab1145e37b814d0a2d19be399817f076215e43d982150b52232c4668855102623841ae835b035606b43af875d263e022c31f86a1021e02b432c88e324d2211440e827b058e1bd433788d8a8b712dca0a545982aa0c92a2bc04b018951561e3941b01f50b663a0818d05b20de240cc8191225514e0c1873506b94fe60d693f901f551460c18540a89f04ec016544d83ea080c0b9544b8c4251260308262a7cb4f942e052fda5fa06b2a23c62104c551163da83c6a8871f449e454418316155aa1fc597287b088c2e4543b83fa0422a1cc1810ada50de3988540a86b10bc2ab5327810e4c9aa19c60528634fb4a17d2c10cb950b62179262a85701c4a14c3f90839509e21781950e8e155aa12c40909391dfe20484a10d2b1e84293468f8d2a1dfc3475423842650863df83c6a83f16342e6541d810e0422a0dc80110d150662cc9404a82f1f041e354158f8250441e3541382ee05541a75411a5ce1702a07c7ff01f9503604d80caa81706b498685c091e721ac47954098fae21baa03c22d0b99501611185cca80706043989401897e14fa9ffc6670d254ff63388296a7f718849c9480381fa) (q (ReplayFast.packedGroup 6 0x1322047c08f1d1e010c305823f105221dc74c80d50126240a06acdff09f63a5a049c4651d25023e03980931b9e372c6e080430c1608fc4108829104e20949ac8877253e379c42292691b06023c06a8dd4833b116431e865c833701ec1dc83bd049e093440d87d70c760224146409380e6024c700803f1cde362c75d8605047e20844148827104a49a44229359253e066c047c85d021e01ec1a9863f011e0b0c13c82430fe1066eaac8e5a811f043c03d83ad06a618fc13c827d05920e1c1c482c30cae0a4c148808f0d461a943df819d06124eca049c0430c1608fc4148877012637ec94e83f11cea39f2049c0430c1608fc412929f104e2174410884524d220ac049819b1e2a0d4c185827904ee176c00682c886170d4c1eb8e250c7e0c2c13e800d05850c2e03d824f06160c24148829306a636141d6863f04fa206c04786a5070a195c1c383890f7e084c9d9438580f6090c1a98423070a1ed403d824f06160a4c1a993631c1636141dc83ad0c7e1d6c3a7827d1036387c46d808f0d4e217c70985430a8a2f42211c3b9076e2d620cdc0430c1608fc410884524d2043c0cd835305860b242ed842304f11fc61dc83b716b204c2211c07b04860ee4598419baab213ec73240d588b20fb2049c60b0086322c618823f021e0f5c03d83ad07760ef41db882110524d6443b813707e206740cd8b5b06fa324461a83090582093c126881d0fae18ec21180d51c7e024c6c387f096b701ec1dc83bb077a2d6a618c07b07720eec1de8c30991701ec1dc83bb077a55646fb8c3186a62d6e6458c3104862d6a94ec4fb1cf139d62328e74a50b0dfc5d44f15aab237da483c86b120d38ce23d8e329d0f1eec38d890710d60f22736c7bb079139065de8b95972a090c5984bd987062f626fec1990741376617b83a498970ee41db83a6989317842f886e095cb0ee41dd83b71892312c1be8ae4995f0e046574dbb90f2203640681349b531134065407380e6182c3028eba80e701ccac14da3802a008c0634d978036031a5acc38316b101ce73680731b8203b403d81051b2e367e02a92d080e701ec6cf826901da368c0219567047a20a49ac87ed00e636ec6ec8dfd09de04146d44dfd9bfa01ec0218269250937f608595909bb3559c28281052b1236a26ddc07b008609a411e882926b2559c6ec811109de04d26cfcda3008639b4ab38e411b3e37646e08dcd253a56ac6f64d9f81da010cab38dfd010e367c6dd85051c9d36eead580ed2ace01ec78a958d1b75367e03d8e871b3e5636277958ca53b4a7411e4dfdaace384c6fe95ab1c5213b4076807b020a365cac6c0552b19390603d826b1c8237040828d969c83010cab38e411bb23734ad58ded253a23baad5c3b9077656b2720c07b04d6390408295aaab5b1abc17482dcab570eec1db8d9f1b761ca4174834e9c8301ec13580432ace08fc082929d1b51368e736956700f6373c7548e01007e560c720929d047a09ac6d1529d89e204449ad4e4181da0af401f807b1c823b041748e8304d208f441487ed00e6368e0828da280e70154039528f89e21a7c94e4e6d80f60ee41dd923d2af253842f882e705d639b46e78e831c7e09a472d8239105220943f6929f2ab6368c01a95ab1d1e3b041de83b7056e1a1c9478ebaab5701ec02a95a981da01caad3c24f04ea2072947c7570c7e195a736c3bb07725384173923d2ace0af4ad38e6d00864c7c9474e6d808601ec73682691c9d38fe1dc83bd1c7d569ead38f1509c23c9aad3c4f909da3c1aad2c07b04d209ac6cf539d8ca64e72aadc3bd076e556aad1c3bd076e0ae2ad0c63f244d567e4158238a5834b0432c48ed81162084414882524d21fe494f827b01624aec32c865d0cd21ec4476890c9bab372471b8dd4ab3b499c214559b906e56663fc9550ab2f1ab49c25589822204d2746c63d2b1139b61dd8e8d247a39b2acad56d0479564e0e580caab2304441dc83bb2ace0b8c3578f14ab1f022c0468e5b1c6e3a72ac6c03707de4c8403b558b90f21fbc03c55898d0e1962ac2c1170fad55e61dc83bb24f704741714ca5865a329292ec54509a9394628290ee9c9f4c7c11e4e4b85ba0b6c2f5801d04cd39061dc83bb1d82554c7374e3f81320a3271ec08b016138de1dc83bd1693193c052828c80f72d2403d4e358c8a10a2717c7d7104208f26f9c01124d5371e304823c9b371f844144b4987760ef49be407b80f637ccabc8e371692013c93595790c1e38da5a4c44d1c9e18147178b4924ba55e471b8e350076371c7278e2f08f238fc01a8d9b0006113472084290916105c71e4e359c9e1134abc8e371ca2392cac28dc708f238fc5a48605047e4b0493d4b499ca2392c03d8df316921d5471a55859c5e18147288e4b00f637cc5a493ed104a4a7c32e92271c6b1d6c71a5583877a0edc15855799ca2392cabc957c9ca3561471b860b008608fc41488772b060fb271ace3505ee3942ac1d5851c6e560c720807b1be6119c2278dc71c7e561e02581cd28195616ac1807b1c8a37caac1ce41089a55fc71b847708fa393c71f8dc70c0a38bc01d93ed011a56064108829104a49b43fc929f085202c42578658aaff1134abec60b008655ee11f956d905221dc1f65569a92606aa722c60f27dd38ce2a292f080f755ec03d95691ca101eeabd807b1c9613dc7224e318122) (ReplayFast.packedGroup 6 0x26ec1be894e926f0dfc1c18936936726cc4e383811275592e1d183ab03120de2b24c04d08f25032b23c60b0a020e12b22cb67095a2daa452c08b1149590e27d83eeac83181c1f7563f8a8a1122b1ec5f90bee493401684110a4d58ee08c814480ff087c03f56398866038c24e54df8e12537ab1bc61b0c3a1eaab1ac6af05d21b9a6e6c6211b991c6e298871aac671634a3448958b822254249563183161552b17c1fb03e60752b16c647089558ae033820cac53035c3388494ac4f087c06d820c91db18fc47656259eca3cfc99d8f96ac470b9c17281d6ac4351ec170550b8a5e542ab0fd61f08de11648c9561fa30e11748bf4d718b5216b46b8561d8cf617f2b0dc589085e533c2e681f103ea155c3cd9270923b1f0448e561981461534224438580860e12b0bc099051558563c9879b0edd584e39e82cd072a0dd40fd8320ac23087c05f9324ac1f08841ea560d8cce4a72b05c34b02e957e627284fd09f657e476256078302581ab04c2150355581e10a81aca8e7084ca39550b8f72542ab02c8d710d64b8a735ceef292a39aab01c4a517f95806797846d1df957fe98b8ee2abfb18ec31e95d11dc555162859544abf70d040ba4b7d96fa14bc5bf55f99d323ab2afbc1cb274157d66948d5d095a2a62af9c00107dd55deab99576abe323bc99c88f6abdf0f2c1a755ed894e2dd2af5c883105157a627b84eb1e15579e3b885a0ab6b16d42db95b4abcb0c441a755e383f2081c0b955e183965322aefc5b10b6e357c04394faabbb13c43664e25908a2074164863b1c49576e92a87e89c9f010c72755d981320a22aebcd250ae234f2aeac0552a4d574e18882dcaba316cc2db809b0895573e2d985b708f24c5aae6c4e31aa1494610c9250ab970b7c1bc55c9895a3012ae3c56d0af23552ae2d2a107d9570e245958cab831dc4adfc1410b4156f61e582f1075556ee1838e3aab73086c3e083c925ce4f5aadbc3cb0575517ea2f8492ab6b38ec9ec8e9aab673a4c7564e498b6a16dc72493d91d9956c608e82e0ab5f39349ec8ed0ab5b1abc08e82ef05c1564623d9316ab1b016c30c8402ab131f744458c8aab074ef438f558188b218f4451887d111621d42158003120555de3ce87950b6216cc23e859d0b3e07443b855758c7a117429c84248fbf1f7c43a556388b60fc2aadc5b10b662c646ad85631ac154363ab8bbaa92b16cc2db9479814a193c225546588ee4b42a1dc01b01854b462d985b7088a110c00985e124d513762da85b309b94a461af83a0a50f035ca3c4d338b6a16dc94392911a664b442568aa0a83b08549a385c0a6b714cc45a8870a68b12b454953418b6216d42db9341153e2a042528a8aa68316d42db9341095a12cc67b53418b6216d42db8d310952343a968c20b03f25072962d0ef07914a763de84b7268e4cfa948c20b0b6a07e42db84ab096e50745455287841616c42da81f90b6e34c46b784af283a2a7a877d34510cd3c56a30875c9d6b13846ee8e938b6a16cc7494e998d5a4dca749c11f09ad13761f284dc9cfb021c15d4e758ac22c42734c747032a0dda72cc7b50e62519238dc5a90ae21b1495993bd0e35395e1ca93889c7f1f149624e2f83e250ea712c3510515387e02d82529c2718846c24e0b811a18f4ac04dff90121fda6fdc5f10515229e45388489bef1cec2a84ded833e4a1c11f4de78bd2098a6eac64f0891373614c82629b97023423080b09b9316740c585a49b83062c2ac4d9d801601e2645c08d0c7a322a6c3d28f033e23e49ac92909b0b0c441324d838e7a1dc2645c4610851314618882de901b20344544c31a6b64fb25adc1570a45236e3cc8791105f1b7c3b847f18e125432139c117059209cc11f474f85de4d02352c82f104509de17b83b9076e073c13b45438d5a092e2a2939681ab1f042e0408f811e03541258eae85871824350823d058e09ce42288208497373c0398e6f1c02043c13982c30496150c1de8b9a8a871a9403d82430a861fc47604543807e182446d823c858738041dc83b709fa13dc1618ec084e738041dc83b70d423b0413984f705871d3c75a42738d423b041dc83bb04960bcc62682c118a1092e10281f702e903560478073040a07dc1618dc102ea2d6c0398dcb01aa3724087860b00860f5c03d83b907760ef41258ded05e631346288c2f0582090c11e88211056066a125c0731b9603546e48e371baa043c305804307ae01ec1dc83bb077a1a8446d823d050a0a1c044863b1bce092c22c84831929092e124824b101d03560878b5b04e603546e682f30a8637b25e8d4450fca2182139c07b07720eec1de8c4d18a209cc6174b5b89f6377a161c2c317a214045ad4bd185862f4427d8f1b0a0a13ecabb8f2697a3387cabb8e2909f238625adc4f31c312d6610994948e9f0744aba42c3aab21d3c6fb95591cae043c305804301aa39641618e690d4223bc46dc3b9076e20a4413935911be04dcab186ce81ab01ec1dd80d485870eec1db82f305851d3e305804300f61d3caad8d9d04d6393a2a1c0430a8623ba3a7c6a500f60ee41de8bcf17360afc139c2730e9d1fc61798bae8e9f182c02183d70486093471746a587762f0a351c60b21dd150e087935a8127045c04944238c160e1e021823e870b0fc443c830b905608fa161c729069d09de3b683a481ab0c1c5e140938d4e)))) (q (q (ReplayFast.packedGroup 6 0xbd40b950b59eea09ac85a576d8dbe5db2bb7c79b0f261dc4417976d8dae19caba5c37d2e955dae1a5872caed33e4c13590e4a1675d948595767967e4e9c599576584de5d92859d0b304d63dcabb2c2691eb15d8e01482352796065abb0c0552ebf1814967575da49205e2badc4e109f23e7290cd21923ae477c27191d0a433486427084f9243d486691284ed24315d6631e9430aeaf1a7c364572d8d725cb2baac2f90eda0bfaba9c60326455d4602b805521b55d3e3de9346a1df1efc8779422ae9b06aca499420ae9705fc5ac471d8f761c741e45749aa12135aba3c6f12cfd5a7eb4f8ad8ae8b005c01280caae87542435d57418f7e0f22b89c6f12e25557e305955e8d231efc348573fa6220a5ab9ec21b0f82170c9739416ae77596c56b468d8f7e1a32b9cc6db0e595bae3df868d11e65082b4fc37d17a9596e1be8bd2a7134f2cb759388a32707cc10181088a271bc4289517fa326118c228917ea327464c2279186aa170f841ef841ca9b71cc40c0856d0a7d206640c875e8c47188cb4f540b8f7214bcb2d950aa37b0864a0550078d8a14c42b894da88bf401c8de845f08ea11c48df540b815a15dca05471d920e1c72b9bc55b0aa9095602d8254ae6b4eb42fe571f8f765c7ab99c04501895cc62548d3eae5f086c2e140f781ee1702b30c7b90de214bcb30572d8252136ab95c14127195c16166970506e95ca6379832f2cfd22563d98894ae4f29941c18a1eae475c8c8e25725a38a4834b91c45923e15c863ad8388ae3f1ebc679571d8f760f12b8dc62308254f9632993e4ae331abc16f571781be1272ac1d5830b7d59fe3dd967eae2b036c03752cf806a4b3ab6bc0692e0d437602b805521b95b26b6b96c8ae271bcc65557078f521e6c3d387932e0d5c3e3238446ac8b025c04a820c946b5914b878a34ae230134061570f894a28ca1b0c12506c20b6ab86c64905115c2e2bb8b68ae1302841065707a71e099ab79d2492de600b2b80c52f029a5c02b82c1fb06495c0e008801b01955b560b096d5065116662cc940699831cc466057018ac6060494556ff843259eab7ec649050d5bee3729224adf31e6c3c98770acb30e4c16a9658ab071bc4ac156f788261072b7ac11d15d15bce09e817085a30cf4168417d82fa0de25ccc0d117315bc62f585f10d095bbe0f98524addb0c94191815d04c55bae0c88288ad7f15fcb5f56e9846208d419156e78f361e4c1cf8770adcb16b4a01873111bb22f446e56e38c3618e2a72d46f070205fca72561d8cfe5872b70c2d506e95b7e56c838318515b7600c802701955b6e1788770adb32f9c2978be0adaf0f941f08520adab08d41f286b90bf9265e4ca89970bf926364c5898d0bf95b4e0dd80caada305541a2938285a30b44a2c56cf8f261e8436a96cd867e1cb2b65c735030614fab64d24d0a4d5b1e266859e8e430af435d471d8e421df438e56c583160752b61c0eb0419288610a8a20ad4f163c2ab54818a4e5a9c2904893813a0a222a0c54111265202b60c73103025afe3ae8819903206aab5ec38315ad51062c99440ad771ee42e156b98046007407556b7859a4a6ab5ac16106515ace1cd882eac8b16e42599644ad63053428a56af896e12ac52356ad871a0b8c17f566facde387a427c3b30dee213ca8b56ab8f6615c42df56a98af20e0cb3256a782b6136ab52c2cd1cad5a8e0fd8328a823155c2a8818f270922fe3e09411117d5a863de85c2861f213418742d385fe0b4c1d3569f88121a12b4ec75b0eae45e2b4dc60d0c1e3e12b4cc10f1b355a5e0ca818d09b55a560b083268fb31f644105595872e1dd2aafc0432b29493eaaf882481ef493c07b4e1f8c32387a425c84b2a2d59de09296769213084c1c18908ad2722f443146c38d862072b48c4ab167d06c62528b6c835f06bc0ef81b0905f1e6c3c9882ead1f14141c2400180020fb2643cc7114c612b46434a3b947628d4b46c4ab14715a2e1c980caad1301a41325671812e59c2b43c47f018d5a169978328ad07163c3b756819a4214bc688480f821e203a556c06d04c52a3e5478aad094a2a12b3fc3c52cfb241c38f567b8de61c6ab3cc19503160ea2b3bc36105c150ee008943aaceb491420e5673802259b2b38c1b9018520d622c88fc84a720d4129566f9062220c96a566d812e06e4065566b90f61012b34c11d05bd599e0e880c8accb4f5c97388beacc7008c0615661ab06170ab2fc6f30e3d59762568c00acb74ef42e1565983120dd2b2bc099018d595602280c6aca71a8408782c8aca3043c93a564f968a2ac41c18b32a6e7006c1444d858bc6177c1888d85003a0b8a139c6a704e530c601d8c309c17114c70552f9a6e64be2951c603254558f6380963c9bdb00ec6f6471b8f5e1c6a6c3c6011b0d4f962b093e4892312b42485515842a5452a83c33d2a0d078629781e0ac8313e4b2043858c160e12b03c5632c0d593608294eaaac700ec11d551d807e08f2a7ec03d2ac538fe1dc8e3e833b180c0ce548181ae52022a0c1830a81516e10c945aa80715a4a0152b38b524aca979c3b525e5253e305894e89a31c04268546f87025472a0fc223283d51162c894fca86b084ca22537b842a51ba923c5912869245e3a28916921708ac48548bf8f8222fa4e3c0df270126ee3e4937a936716cc923494f80860fb249bc9b3126e) (ReplayFast.packedGroup 6 0x15c200489b9b52226c7764da988a63cd244dcd93113637ba6c9c46d1e69226e04d889b039a3cc42348f34913721c4761804f1b5121c62d785ad0c16364c6de88711daa015c200887b10de5f6c47e4871afb63ca46c98dbd2fae394c03683e1046216bc2d585a9129e21bc438926d113e226c25d80f11bde012c974802d0112026c2138eeca5d316ac2d6810b023e3c5c27084c49b275f6c0238d930b5e169c2d685a9129e21bc43a887b116e058c0b48f290a6613842798f171e620f9408f84191daa5f4496a83ff041a394c30992e8afb7119479a57d98d4e132abebc05504d65f5407680f11bde5f6422684632fae0322becc60b2b1700dcac583ecafaf073479857d58c16367abe9c6a7058d5f462a484db09ae1c04a6e407d80fa4e0abe7c63d08555f3620a84772e2d5f2e333857309565072be4c7bd0b81195e3ab86010cad51fe06b947eaf8f12dc2578c6e917f086c45f57c581da1a1c41e57c387761bfc3d54dd5814a3752be0c2290b9118ae318862b0bf95efe00b8025018d5ef699c823eaf771c1429354e986ce53a2bdcd47b05b9550e3049542935326a44d197b78d8a2ee2bdac6b50d621eaabd9c7010f561ad429457b18d561aa43d5535585e61ca49aa53fd8e7a0de2745cd7306fe32fa636c0d727f931ae2da85b30b6e31ac63684bf18d13a267458e8904195ebe338824312191bee37d86f90bf95e863e783492f3d45d610b97a0a2db45b48ba84ed22ad5eb610b80d30f7e5eae33384af10055ea61a292eaaf4f1bf4bd2c40926c25e8e10184a0a507372c9418c8aaf43547c07e579f8732583a97ac62f25e94f0e3de93c2a5eb18d498352f3881253d241dc7b701a24bd441d92f28e2f1edc25b93c3119e234448088eb0e2e1e1c34953c3843212dc2e152f1804a112291cc0df138e0f8433b92710b6e1f1410f84090816106431b84150212584405a80bb2f3e5e8491c85f10bea1c2c92593c2a47348e4978820d13661ac40aa870aaf431f1448a87ab0e764bc2bcfc0a90f3e023c0e681cb0ee95e7637e8526af371f342e35799a6ca0752bcbc7cd0b995e5609f813b077a4f6c1068187289d5e4e11882a6ae3f085c1e3547f8ce251fcb8f8296af23159c25f921caf1f547c07d417182aa05c2bc6c877129d5e2e10b871caf130f8c1ef847ea50b2e9c9428bbaacfb59f41e457878c96110ab42c399068e583a42bc62d0c664c1a0b0c16129be4a345569684907b0efc15c435d8c6218ac98341df907a4c4442b886106ba077ca10571f912e2102b4ac22902731f3493c4133827200140994d9b9b3608daa0ec7bd2839020e11281410106074ab21c0332c854a3e300928e9b0f00e46c341e18aba0782b2cc7b92e3d590601b9640aac71814ab154f18f9a5462168c70305a151163a09658a8831ceca2053038e125a52556c629155913460ad84d0a2b71d0ca224c9b872e53c2405c11110153236341867705652d565aa8c9b191a333264dc32d0666326a646c33119194026ba796a09faf4c0c464c8c920113f3e7eb915b08ca11b47e7515b9fa211cc8a94fd7a2d2456c2338fd6af0b1ee42df5783831654a2bc0c4f921dd5dfe5e182431735503623d940caec312c425389e2a37f2fac5f984ab17e94026804845508ce46fa804cff5089e4022b6ad6d525195d0e0b3820c905f021c417573b8c361a12b6dd2d921a213ec270908eabdb13d427991caa18b0184bbe456b8ad615dc6aa4feb9fd62d0212bc05b04ad06c60d8973b096257b2417c82f23264e0c4179193218a08940b950c58f361e4c17a96da8c4b1894130468d8d1a5d027bdd0c504d63dea7bbc2cd27952f0681590f296df2f6c1968bc096bf2ccc5a1832f165d2d565b78b5f065e2d527b0cf7704de09a47b04f779eee09ac85c5691a1d209ac7cb50f19f3e09ac87841b196ee06c45c54febad222cda464c8c908da11947f5573b96d612ac5b356dd88da114c802536da4ca4db445248f3ae762f8a346c8f30d191a463489420ad9b2f7cadc8c0a8d2323cc3484e35812238d2b63c4e509ee4872846c4fd09ea138c8464f4989fa3d22b4fd69f17c92f3e5ef8ad106fa2f3ab3acc0d181612ac5fd531f84d640a2966d249279943be211860b00864c7a417c82f0f521e6c3d387a126ad413e825905509da413a7cec33306622efa4fac11109de4eba4efc03500ea4b3411f482f905e5dfc4ef882f0f361e4c949876e93bf1e4c417879b2d9a20bcbbf839b073e0e541bd882f2cea1e4ca8c879b0f421dbc30d86390e5a0b94178950b083a5b1c05b80bd0b1e0acc3c9879b0ede03b4330868301ba041c7ce96dd005217e426d89df24323d3cbb0902893bf25044ef89c113ea27bc25590eeadbb1ea43cd87a70f4200b4ba18680ad8f5d14b8196dd083a0acc3cd87a10d061a04b8d96c70d755b36bbf8770aceb59d4b66977f8db65b8ab66c6250f261e84b668638aefb189413156e78c4a0a84131482f8c1e20bab59d6b30a0a13bc8b856b3a2ba13c48aa482f8f261e6c36f876f2d660acc3418107020220bc1ca96e7083a3e74b8d952d05e24c22bbdc04325453e763d487a7003600740359703041a163c0cb4f4f9f3a3d247a784ed1ea53e76bbd850509de3e72bbdcf8509e23e02bbcd58101255dde35086ceaeeb1a7c3674887910e10a2bb0c26b2ec15dce0ca8e56aee3)) (q (ReplayFast.packedGroup 6 0x187c2d68d310822349c4f189e50e7e380c2ac8193031e164e016814318dd056e29a806302be106c2d785a913ca278c2d68d310b4e349c20c88c90b26148c2908e0303f607cc102815b1b32156422094ba8b2702142d785a91a4e16b469881570b2523262d785a913ca278c39d873f1a8618bc6bd45938a6a018c0af841b0b5a16a42d78d3113ca278c293979d0f221e643d08d991a821b146a18d9319f638e42a28593010e232494086509c7316bc2d485351a821b143b78d429b2710d4bef4d7b8d8a3502656d61d0936128421d82032f7617f2380d52f0a4912660fe84990ab1057e2d785ab0b5a16a40af87011ad234e444c8c478a46148410187a109411c062d585ad0e023cd42d685ab295a1c046b68e390a691c06a56815f0a6a1c046568c470812364a623c1390dfa5bba380d4ad02be14d438085250a4207cc09c8c46878b518c1e24c478812311a380c5af0b561e443d0927903ea1c049388d248e03057c3c8927903e6148c1f085c727821c1437e8701295a018c6bd8534a5e3524c1e24e47a5e217f26bdc5ab188e168c4f597e882bf16ac2d6815f1af6391ca568d6c9c8f057c2d685ab1af614d49e487cd1ad638e63628d4a9af7057c29a8cad081235ecb4a8c469af752b40af4cad845204e493c87910f261f1c29397a3188d320e1c180ad16b1311e2d785ab1b2634920afc5a90b5635542d485ab0b5e34e444c94f5188e16b46b494df195a018c29a815f1a2e320c6bd84b5154e5c5c06f84a10f42191c29384492dae004c9358b890486391c27c8e38990722642d785ab0b5234e42d68d690cee4e0424d97a70406027c2248d7d26c2192c36287911afe320c9d88771073e167a0afc5a90b5616bc69c889929ea311c2d68d6929be32b450483e52c725fac101924d02be12841fa9707083a011c5c497ed848640aabf5d7bb26c21e84380849b2fd310c42fe4e039c063aac2828e149c0713b470157e7840614a2bf2c49b093a1e6c0fe8558afc716b42d48d6f0b5a16a4b8b94c12fc32a7c2c784b51a1d5f7e2c7847e9c0713c470154c1893612743cd94c0a99715442a9879b29951bd60ca86f4afb70e6c1ea4ed38b5e16b476957d7952612d46a7563d9a2634543628d029b2716bc2d58d928e7f1cfc3a185fca7ef19dc93852e98c1213a43ac97749ddb3bb475b84651e593bb62318eeca51f037c2504f35ad2a35aa769cd231a6a1b1469b4e91954a1b145514de990de227c2828def1e2136f62338de89b33187438085fc9a0334043628cfe9b2734ec3628d3c884f16bc2d5842691eb36bc27e8d989187388427e8f1c917313d42818e1a885b16bc2d580910c8a10b244cc5af0b5616b42d48d69081234e2444c7c72a3120e60e782eb028912ee3f788890b0512e604d92ac80c7183c2f0853500c6230c25c8ebd08da114c6e88e9f1c663aac6c988a9113e20ac47a8dbd11de380c025940c8973230c03185350b5e16a475e88b91e6a208444c88e3097612e40768687251e11ec74f863d11ca3a440e887ef111e20e44778e032742397476988f6a51f03b479a88f511c64a3c74f863d2cce2394748528f81da17847198eab1b7a032279ac5e124da227c3f78e9f1c66364c75548b980c622e46e84f3190564fb245cc0631d7a230c29a93ed1d623cc42d685a9105222e42994f318076178c2ff84fd09c6380c75593970a8a3a7c794ce0b27d9230e29a80631d6e3af423485ad0b523ac427a858311863c5e45a85329ddb11a475e4e2b8136031a213c87f10f6222c437842700060fb2460c5af0b562302031c53500c636447154ed5839a5322729c6a1058938ae2ff8ed5006e23f4729933d1c553b566db80432679018e03185349da70a3c15a45838b5616a42c1406380c63b0e232957c9b2321e4415842280c717fc0218e531c56253c437887924da20ac43d8f1100c636444778e269b2336442f385e50b5e16ac2d38047023e00b404484271d863ba2031c5af0b5a014c03184011da53b0e051809f252d38ae2318e2a9ca713b47294e2b88ce113c7154e5387de4fdc6f74e2b8bc23cb46f48ee91c663c426f7c5ab0b5a1a7c2614dbd839a0744701928f1d21364e34f85ab0b5a130c2718eb090e316ac2d684ed0d3e21c448145838eaa160a438d3f7098514d629a88712fb63b0a438c8711c56364c78b8f29113716b42d484e50a66226c44f88b29b2714d46c985e11e6a11b423484531bde3cc47198eec9b2714d42268d932a9e37ba6c9cd930a692276415951c90db025404d92708fdf16bc2d5863d084914d64368ec30c1e21c4715963d1b7a00cc2d785a925d22214440887f0fde22dc44e853509721a1c9dc84151ca63b5413592caa5d358f46de886d1d8616bc2d692e88a6b16b42d4870d0a6a3ca2b1ec86d08363b0a436c8711c563ca42d685a909f64d6c43648c1811a109a44dc5ab0b5a04442624889a4da2302438cf3510e23b0cb1e8eed113616bc2d585ad0c7a109444487db2fad4ba620a92e8ac7b21c4761963d08ee3912b1ec8711d86013cb1e97dd8c1e49aab9ac11f005958f679888711d86013c1ef85af0b5a16a4b1e8437086a10bcbe089e31a4e34c49268f2909be3c5c26683df07e65cd2b1ed7c11e6221c476185af0b5616b42d48d691a723554219804f1e52137c78b811f2c7a4e5abebc41b082a36f4974ced51b53) (q (ReplayFast.packedGroup 6 0x4da2489d7e7094123d62048c4691731aac35696308e43065437a84d90e411e2e9358fd68f130654390c74706e91a361a6822707a9147628e854f922621ac1e3415ba792056c266451d93fe28043ae857b1a1e10bc923849b08161cfa266c5ad0b52304a0adc51d03ea080c0ad84cd24f216ac2d48d7d0a531bf49b044cd82b6147410181f500c61af43c485ab03ca1e042d4870d099a10243069361188e1aa4a9d86e10dce05d44dd832b117233b2266c51d03ea49e20adc51d03ea49e428e815b0e4214a43c5854f0936151421d87050dfa1c2410485a700c65ec42d4868d0c1a1332346c0630d7a1e240f287810b521a342f38a130b2626bc37389bb13860cbc45cc3c91033241c38c468d87c6018c3468cac8f53018c78e846308d63ac46f0861124511e2e0ad851d0a52311c2a7c7990a361262294c2090406169c3d584090a52153c24d472182b610bca5c468d8c223bb22c9c5e70bf21b822a4c60d0dc114d635693688a3b056ca5e44cd87c61ab42a285fd0b8e274a24fcebd1e4613842798f110a8a3cb20afc51d1dd2113c75e415b8f42531a031c15b2792056cbe0815f02b6018c3e387d126521e2c2d781e50b1216342668ccf1a5a34a45828cf50ca6127a266c15f02b6162403187c70fa21f3429a85af1a0215242668653180913362d7853502b61f343e380630fa2152499484cd19b235245bd878b03ca0ccc34644cd8b5e14d40ad87cd0f8e018c0af85891a021f442a4858d265213322a4cd470d8a351228ec45308ca3a7a266c78b0b5e0794362865319ae2c3424fc3832dd5018e03184258f261e44bd2406382b6057c29a85af0b5a018c21287930f9a1f443e38d351af235d4b0d8d13096a194c551822d093e17242a28f112b9a3c8a212d3c902b5018e0ad815f00c614d42d785ad099a147436284250b8e49e42c581f51a6e152493844258a6a147436284cd02b6057c03185af0b5a1f443e38d372c363454212849f0a9322e42c9451d8b5e16b4691815f02b6586c26693290a6a1e140f581e50f0216b466d8d0327921f443e38d4f1aa612d43298a9301be08b424f84a10b9215142ad858d1e462c3c20a841907063af46db88191bd25902266c70d02b6057c29a85ad0f26171ca8c85890b1658f476986772fae109638686c51d2212d46bb415b8b5a16a40ad84250812304a212c51d07ca056c29a815f084a13342c9926300c6169c2d685a9083a530424d849d0a921e843d4867703ea080c07193612fc627fc6228d732c3a1b142698d7118fe52ecb678b8527f65fb4655451d8a6a057c21284cd0b26056cbf2853502be1094266859302b6532c2ad8e03025a018c2d685a907c21024206840b083227fc39f84990ab237049388193031e2c7433b802d0e4235bc0258d731c5e5f82266c15b0b5a16a428e84cc8e4316b42d489ff03ca1bd49388cbf0f42587439094e4899b13340ad85ad0b5223d2266c15b02be018c2d685a907ca13340ad85ad0b521472212c15b02be018c2d685a9084a31bc28e83df0b5a16a4266cd4d099a27bc6564c6f8b5a16a40ad8425082a23d66238d4c8a3b10246a644258a3a106c212451d8a6a018c0af815b11720f7c20a849b2e2e12743d0851d0406038c073936102b619dc1ef815f00c616b42d489ff2c3a35bc269802d096a0fd468748c38812531c3d0849a8a3b16b42d4892b153e10242668cac884b14d4031815f02b622e42d685a90a3a532c94993ef084a23d427188c31b5523d60ad85ad0b5236bc461c4152f9a03c46238a9e917310bc935804f1172230c2a2851d8a3a13f42788f088a3b386c2718e14884b376c2718de082b7350428e84150b5e16a4031815f0b5a34c44f189e502b631bc2d5873f1b1213342fe863b11ea3b2c6d78ee100ae100443f888b084a114c79148f58b5e16a4031815f0a6a14740ad8d2709ea364c47a8d431b65364e2d785a900c6057c2d68d3113c6279428e8c6f1a4e14d427e84f50e7e362426685fd0c7610542d58d931dca3b3c46180570802013c43f926b111611342124d938b5e018c2d6815f0a6a1474637815b082a4a4c6a18dc31c0e383422a88c100ae499c2004d438b5216bc9f7858f1c72350a6c4c55903f610542914c6f8b5e16a46378d269a7f063c0164c6f80c614742d785a913ca278c2d68d3102be14d469f84cd1a8217f463784351be535062d685a90b5e4f546984d3f8a3a10542d785a90b5a2d6c6984c6f899e13342a285fd088200b402788b9118514762d485af02be14d4693851d0b27164c27c84f509c63adc2a28eaa8b273ac427684ff1e12151478e451d8b5e16a429a815b1a4e164c28e8d430d8a350463788c9869605da28ec5930b5e16a4031815f02b6107430f85ad1a6227944f188c9099a17f428d851d0b4e364c67d817303ee089469f45938b5e16a44f2815b083a187c4f180630b5a34c40af88c9099a17f428d851d099e14d439f85a70b26004c0c985571c72350ca208d931616051467d89bb19aa3cd4a31833d0dd60bc49db8e572cb63622a31c5af0b4e16a40bc938303ee34fe5468915096a34fa79ac7c32ed538e62ad812d0b5e16a469385ad1a6207ac0f286c51a8231bc31b8d3f02820d2c585930b19aa0e0cba645938b5e16a44f2815b083a278c2d68d3102be232426784110b2523262d785a90a6a018c0af815b083a) (ReplayFast.packedGroup 6 0x1b223ecc3bb076e2efc1be8141158d1e161dd83b92aca3aa408880731d5e13946188eba8f031e0403d83b9077a2e523c0c3b907762ef23bec039033e02ca3bdc3b90bf6556474e84611b9d1c061dc83bb05ce0b6a345c3e71236119c231901c8c87011cb1d81b7252d190636d8f348ba718fc32e45a795f634342bc8d068a77022c3eb41359bfe04d21bbc4b117fd03ce1bb8eb9082a3b441bb8eb901e63bf4ae78ee70b6a16dc2458bfd01e60ddc75c95cf1dce3bf424585b10b6e2ffc1bb8eb901e63bf4ae78ee7091616dc78f852b17f50dde07983770a763bf21bbc3771b6a182c6c888fc8a7716cc2db844d089e4c5c773437781e6041477e85b708323b44038860b008603cc6c785b10b6a169c2d983771dce5254ae893171cce18ec2f485e1089a3cbc95183ed10de21cc43d929f25521a1c34586890c723c7c2e9864109562a7c553850b0a1e1cc446e853a8c8316dc20c8ed10b6a56345458e4d0a164fec78784dd2721174e07980a90b6216dc9288511895e2ffa1bbcefd08321c0476840f39b1e16c42d385b30b6e379401d83771b6a1064768877b1d72182c2e983ef1dfa3c7c43c84670ff61df407680f301de1e047738481011a122c9a080b30d5233e467d850f0a22190432181810b7a4eca3c0cde500763bf43bd8eb908ce182c2e983ef10f21fec3be8873253e525473380ed1d72379477e84670b6216dc797848925524c542578cfa8efb02c471e808d1cce5254773477b86ee106c6da45d7896e2dd22e9c5d31e663a6478784e11e3d174e28284ed0bae388a1bbcde506ee3ccc30485d31dce1dec01d823b10521fe4a4a8e671e5e499477e477ba92a399c304803b04d639343bd844d1e5e23b49f6477b8c42525473385b30b6e1114797801b04c60a3c9b68efc8ba70ddc79986091bca16d42db85d304d639349ec8ed100e2379410585b10b6a07e42db877b1dfa042478f848b151a2a2c2958a888ba7174c01d823b10521fb43bd807686ef0ddc2e9c5b50b6e015402b95ae86ef3794b008de50f3a08043c28ee7292a399c04587811d72184474c8f0f07ba1df408585d3022e0ddc71147859bca02343c087851d710dde73d804f2b5a1abc177814506ee0e5c374477d80761f743fa877c8f0b01c46f2820b03f216dc20a8efd02123b44078848b148d1e0601d860b11fa21e43fd877d81621dee0788efc8e03113c245894f10de21ec936958d1c9a188403082631c6a0a6473346a9889e221c4a745d79d263c3a2e9c111021e39ec26e8f0e8b8b12c4be444c9822213c434f84c88a6b11e402680c484a7022c29a85d30ba2094c13d45358476127c41085d724d209ea24fc7d90475088e11185ce878f4f0c97397408693159c48c41eb8ad2530a0afc77d0ef612fc28a853f117a22ba0adc3492fb504e617b82f302e9018e1e3806302be04e40f2858902b507962c586110b92171c0f887cd1c8627fa0adc3c702722c6c2c5806302be1844994815b0f0a16bc0f287810b5a07ac6688b07154a284a0f5c06302be18441e3813924d6004c0ad8aa124f2244c3c8878f0be21ab4223870082730f1ca56815f00c6184458f85ab0b5e056c1e385ad1a5e04e4935804927d614742d141398b2a08a493c81390f2214d4370415f878e4ca40ad80630d7a1e142d785ab03d607943c085ad0d5234bc6698b1f0ab6171469e8229027234ec692815f0b2e2c241c196bf093e04b419581572755057e0ad85af0b56057a2e2c3c702b616bc2d5859502bf33e40af93170b892c7ebe083c68d53018c30686a8954308a41e346a9878e2c6c2c5932902b6018c3c285af03ca1e042d68aa10d5233445528b0696371634a1e4aa59a6e348c35e857f07065a543728d3505a2127c1978c9c8d53018c354853495430f1c0318a138452244a2c5c7c70b16171a4ffc5550f1e171a489d2790b9204e43b386e08b8b17146de8ebc8327064c69f47a98dfa53722e2c46d08ca374228ec157099b08740b943c782b616bc2d48bfe82b7056c21284cd02b61f1c3e683c70a92018a24cc33317110f1e0ad84990faa1f1c3e683c700c61abc3c886bd0f0a16ac0f287810b5a27fc6b68ce71ad65f042ad851d093e0cac1979459195114762d585ad06f60e0c1bf8b1b246632f224fc75d28c25c7224cc5a9078e16ac0ad87910f26018c35685ad1ad2102448943c780c61ab40ad87930f1e1e442d685a9093210bc1e385552c6207ec24f851d0a4a1ea46a68b1d0afa3c3427284e11c424fac75b451d893e056c3c7879300c61ab424c842f078e15540fe84a10b5a16a42048d0e893f056c3c780630d5a0f1c2aa81f10b910f1e0ad80630ece1e3c3c986ad093210bc3c281e50f0216b42d489ff078e169424f8d731a9a178c3c986bd0f961f4c3728ce9288a3a2c28e449989361264938449f8b5a16a46b78d731a9a1ab46878dc90ca6127c2ac43c793fe056c03187670ab61ab43c981eb0f0216b43e887d52c3616342e2849b0942037c50983c719d6344458f8c8315410f1e03186bd0f0a07943c085ad154a2bf46648383078e51849b54aa580c616b425a8653093e2a4a509caa51aee12d468a45c582b6018c3b387d10f9a1b942e286ad0bf217dc2f587970f261e3c2d3849924e2153421e820d2492050c04292ff02ed127e24f8f231e224fac2728e2693ff056c03186ad0f22))))) (q (q (q (ReplayFast.packedGroup 6 0x3c1c0478f1b09d6067474b81a3022201ec102820903ee07fc01f813710124d6441388f925d23c9cad58e8904d254d20cec1ff026239e4ab3808f1e3607dc783807b040a082417682eb05ca3c9c70c8e890c1213a408882692a8d023e0988e79040a07dc0ce8e9705d6023a0cec19d1e4e04c473c95671e0e01cc08982c11e421d5c16282731c310b16abc85e3049109ce34f84f104e50b066ef8f21033a3c9c0988e792ace3c1c03981130eae18046c38e19009e55e42f193ef07ee1134bac8ede833b04c473c807302260ee41dd95730c221abc6ef82e3002a0fdc790819d1dbd09ce304803f0d9e54fc11f424988fa4fba098c3b9077a04c47328b492ab23c8476f8ddf033b1e1477a413182623a5c03d83b907760ef41a98e40826301ec102820903ee07fc0ce82f10261067679082491bbe386401f807b07720ef49f68605104209cc7328b49050e0a1476f863b01120f6c0ce825105e63c9a139c2491bbe4fb441088450c0a3864087803f00f6022c99d863f033a0bcc7938251058249d2124ce19007e06741798f2711de1824410882711be3c8435095591cca01cc089804d00f6497c31f8f1b03a211f4a0680cb1dbe02241ed8250833b01ec102820903ee07fc098c3bb1d120c1c124407380e63c82047c2e502e901ce1f383b9033a3c9c0478e792ace01ccad68f0708e638642778384811f023c93488210c060e1a047c2c5015204c4732860307ce010c047823f104e217413981990396073474b8f1b06a65c82139c1311cca180c021823f104a4a7c16280a907ce023c0ce8f2704e62ef42e942738e960eb474b83530eb609cc9b18f1b1e0e150c76f43ad87720edc6ec42c59bbe09de01e84730c0655b49f6424faa9a091e934882127d904c6098803d2ab2377a098c2471d2e0ef41dc8b491dbe11640ce8f270c0604c4aac8ddf049b023431e93ed28622084414926d0ff210ac0598537070254ec1398f068263091c74b83bd07722d2476f8e19021e556422c8ddf011a067c0984247877a0ee45a48edf08b20674793860307ce0f5c03d83bb2ab2377c01e808d048e3864087824f18961db42438f1b034214045708af129fa0934a04424f877a0ee45a48edf2ab2377c1238e190332043c046803d08b204c605987f7101204c2123cedf033a3c9c3cf81ff04ee155c78d953b1e0e14e42739778833b180c1eb807b1b1a0ee41d683bd188a13b478395671cf21a84021819d1cca2d24aac8edf1bbe18f422c808d0f0a4fb4a18882110521d343a8926d103a1fe464586190c2e185405880d328bd06760ce8e97008631142828e1909fe3c6c2768f07023e559c73c86a10c060f5c03d863f047e20849348845103a093c93a800d04f6091c1dd8b2e849f01ec102820903ee07fc1278307114a3a246ef82f115d106760218c4509da3c1cab38e790d421af430183d700f61e7c1dc8797077a0dec3ab93f10ee220844128845253e067476f8e371cca18fc1a982c5103a093c6194251908a1a84087881d0fae094493a4c45977a0e125fec0411b752ef62328ef4972b16d4a414b93a8f60b8a5c2c7b127392dee34f811127c1078e14f82628237011cb9a40ff8532379c08d40f981f2078c07f4b1f89624f9258dc1f7040a05ca583c7b5030215b45ac4aa78f725c02552c7412dc12a862ad822e951712cc8de4a1384c2097c2f4937293ff07ec0e94971850a0274b84496786664b8a162c6a106a60b12489c7bd278612dc9a348ed8a8e13523c2c6050f092376b59904e8feb1fd48108ff708ca404a45ed17f2c3e4662457c3df1fad11ae23584691fe9221e08b97d28587045c16147f58fea119c23992148feb477c23691ca8b27164c17d468b88ca1a2a3eec4e109f2405a057c03b047e2bbc05747d9a63211b42328ff08f0b00ec79447818f025b748f8846120191e06906901b08aa47fa3bdc5e90bc218e215fc5ed0bca18e2148c5ef0bce18e2122c2332f2508de946924483bf1bfc19241a7859e0c820cdd48f03a5044e3c081130336563c01d81df1c02069c3c28e6e834f01ec1dd81a683bf066c01d958f02261e0403d83b90776538473781a7834e2e9415f8243049a25ac6cd41a7877a2e420cdc1130f020ee41db8dcf00e6023caac8e6f1cb60d4caaa8e8e82271e046c5807b075a0eec1de83b7046e39bc0cd8b93177e077c6e7808f2ab204b472d835306ae0a4474782f105ee072c7418ec1158e09a430486a1042608e40d38821102221143f28113058d077e0ef93ed1d75077eac783b70776066c5df83bd172608dc737878107722084412926d253e09140878e010fb2396c2fd82871d3a3aec31d877b0c0a322ca1897cf0cb24a1c1bf873103bd1f661dd819b046e39bc3c0807b06a63a3c1788e83049309a45974245904200ecac783bb033625c41de8b9300f61f5c1228b2e833708dc737878100f60ef415f83071d06066c74782f105e638040478ec1007e563c47788210492259c160c24312a5092603d83bd0fae09341248b2a83371e0416082bf07720ef41db83531cb617ecaac82871d3a3aec6e7863b07b61dec30293ed007650c4410882b06fe066c5cb42378f0201ec1dc83bb077a0edcab280731d5200ec1ee87851c020b9c175957905de3a0c747869b0be23b0413482870c1208dc72d8821104e237c3ec87dd2b4e2e5a3eec37f065e) (ReplayFast.packedGroup 6 0x21c20e4ddf87c20f8c1f2918d0a1646426edc213030206aa6ecc7310f6a1d7241cc9830bee17941f28dd909c213ec41c876d0dd20bdc17690449073376427c84e100560f7c00c83e52db620e48a04dd980560f7c00c83e51bb25b6c41c83df07ca44a4271912e9bb317dc2f283df07ca1db437482f705da410427291289b2308043d544cb8b5a16ac2654d7187c60f944f68d9b29b236242a889fb03e21e3c2e68d8e986730cc8ab4c539ae2314a578c5f70bca1ba24bfd3290b412486abe91d48847248401380192a160f8c211882910ee253c22692ab15e124861ef83e323760f848d891c5091625fc2518d9112420ad2129c03b04a5374601a8605258208ea41ac6031069373e33486671397267425189ca9b874ae41f74dbd8f321e3c3964db78f865ce212ac61904a936ce1df82ba9b5f4254277921a9b271e643b845418abe15026c8c3e107c65c5a5c2c21901f5266e0688955843253b42e049358af208543d9852b280652642df492187c20f8c6c1402180420aa44bb402192ee008449082ab126a009c00c8d910b2e031c4aa499387be0f8c241497b8f6e034cbd5496d86320992490c97712da24840cc80270032030c1ef83e3132602b44bd4993894625fc069899b04220f7c1f182ab132612bc3338b8512f7120c4bd496d92ee0084155896d1b232484251855b1b22264cb06897e9b2317dc2f285f30bda26324b6c199004e00642ca80c50b2a25561ef83e31fae25ea457c3e3115d23760f883d4804325dc6c98d890bee00ac2f285f307be0f941558db31b6a25b41c78399079e1d2437482e1057e057401089831b222374814826912a936461ef83e3039636424b6cdaf028225b26dac221073a4e1a6d9c2ab069a0afa6d7c02707be00641f1968703b536ae22c91f29b27009c00c80c31b25366e1f183e51bed364e1ef83e31b23121c22f897a9b1f363c2bf857913e5363e4a18571129513062c68d8882931f5c0a484c10a2936361f083e516b5362e056925089471a0c1f083e301d2128a6c4c18b29b1360e33b849a8ef303a43bc4323843a05040eb41df859a077a0aec3430dfe0eec1928323040e0574b7387aa9af308841cc81d69aef0d14a574d75843a54026b8c38315cd314e6298ae69adf0874b624d6d8afe2c026b5c183286d353e1bf90069a93055cb054d47acf20da49a84d4586824f126a1d29703a935068e2920f0a0a420a69fc55f0aee15bc5884d3d8b1e112a69dc0a3089534de2ba856f170534beb2296c29a2b1c24b6a4d018d5a1ba267cc5450b4133ae931823697172934b2e8c2096ef2ddc2568b8a99d304a49464ce788b245823e6c7cd27812ba627d8ae899b31ab426d4cd3813a027c328443f81c610fa668c6d30db217f2664c21d2f2a05d265fd4b7197b32f482b84f920cd32f627d84fd231532b61de80e1014608325c3c5310a562e1a655c7c91b0532a68aa84e322b9327683b84f520e53216642909309f2426a642c4fb0a0a4892641c64d06e931be052848287db119c01e83ec989711b47dd48a7914e0b22623c4a919a931162548b7498674afc8b24c318d420b225dec44f08b24832578cbbd15e128be518832f145d2ef6227845b20192bc68f884672009202e272880a887f10fc9384ae98c16393a572c0df27ed2b860ab86fd0a492b7e3108808956709bc7bc48e984325aea404c1552d111fde38496b48d9f1514b96468dab36552a327c409251d1856113817084db01541364237846e4f62136c26d00f10e1e239846d070e449a2a5c64b0a9611222a1c0a50c9e0a22263d7b509b50eb62a59786870f0e1c236844d1c8a410a007c3dd00ae142c00788a9098d0e1e2268387002a5f721c3c3ad08da0e1c89b842b822230c21c3c42b070e11b42308542885711b423a913a875b0eb41c3846d08c211d4272842b2276150e1629132885711b489b4387889a11b423084750be2178c9358013075a0e1c272913b226658fc89b43ad88da44e21c3c44d0bc649ac00985f1070e01c4096846d08c211d4302913b226658fc89b811126ba37b489f817726aa44821c3c46d08363daa185c6ad058b151426d42c18dfe5ea2139c52d0e3d09362b9891c833b506c07c413186fa508a089c17f070206b2047c7cf0d1901ce0ce8f1b1e4201cc74b81311bbe55647328605011e0ee41db8ef508d2044c0e58e19007e0e8c3a585d3061623a20cec1311bbe01cc74b81d1022504c679081311cca022c0ce803b049a20a43fc80b308da3bd2126d3ed1e4104c6790803b0c0a04c40ce80731d2e023c1dc83bd076e2d2476f83a3011a11843a59486833b01cc74b808f07720edc6fe413187720ef431f863d1cca2d2476f4113811e0edc1dc807307423a5a039c073022607dc0ff837b033a38640988273049a067c0d18ddf2ae63c6a139c1d72ae6074a126c08f15ca01ec1de8adf04862aca0cec3b9011e0eeca708e7900e6044c02781310c224fac226819d1e3655cc1fb8f211bbe3b7c302803b04990676039811302621844047879f0f2e07dc0ff855b0b9a09cc0ce875b1e4109ce1bd879f0f2e1dd20cec55b0dd231f464486ad0aba155464241319e4e023c1bd879f0f2e3c843b8950c811f01ec102820903ee07fc0988e792ace3c1c0478f1b033a3a5c1398e1905ce0bbc7448f2704d24ba4304959f11f509ce0988e792ace)) (q (ReplayFast.packedGroup 6 0x68482e4943842a084c1088a78927308d4119874706f124b607480df056124a62ac85530e76169241ccc7d07062bb23b9cb7f15722d8cb548b828deb1efc96245f7869a0aca2f9d31f1e9d17b61a682ba8bcb1ffc43383c087c31f041f043e58dee0f922e6c60b2645172e3e787cb056d15461bd94168a0f12fc2834541875e06045e8450f8f6616fa260c38f2c1d128e11383410f920e441ea445b8ae256e20f3c51503ce4fd2211c7330436353a1f2c4bf2d61006600c842287c712942a043e1ac0a5cba1efc66928390ec61e59066857f0cccb54402b8fa65e7a013c39329ad00861c093d08033363401385cd2f36172c15f89f30032285c6c7802b1422128c1f087b103e20084a6c8a0a805718dc2e640198b96009c2e6979b13e60afc4a5845b00560f7c00c83e51b36282c25f8569239e0ec427c81450db648721f0c0270b9a5e6c2e584a313e60afc4a5845b005600641f183e51b1e13043d883b1028a0d2c0108a0b29b215440fd8dbd027237a4270919e8043172c01385cd2f36008415f894b08b60f841f284bf2dca143c8f445cd804e5f044ce45cb88b614ac29789f908b614ac15f894308b614ac2dc80270b960dec260808f12ee0df42e687c3134626dc36d873d0ee517364fd845a8b97172c2b185cd042a116c29585b9004e27ec31b89f7163e5e244e645cd88b614ac01383e107ca256c2e6834b1b6e26ec37f8977135a0cb48b7850b22bd173622d852b1345172e2e5845b0a56009c1f183e513da15446de834b1345172e22d852b004e172c5788d9b13d9172e22d852b0b72009c4f68d7129b207c40fd81390be5116e4f482bf128a009c2fb85e507c60f9422d8a01045e08a42e689772f2e1eb43c787c7042628142a88a070dc227f41c1857f0d8a5b1cb60445b857e2514013802b07be00641f2845b0ae60ec40a285cb239e13e490e82f705de24e48cf45cb80320afc01589450ae60ec40a2845b004e0f7c27084e323ba0bdc1778939230d0ec601383df07ca17b215fc02707be0f946c482bf2a420ec44fe89e9140215742e585eda45e41cc27291ce8b970afc1d8814113490ec60139521076205044c1852b134d0ec601395211b120f7c1f289830a5648bc50584bf20de13dc8e742bf804e0afc37a83b10b965f044f945cb8dea009c2fb85e507be0f9429696db142a172c37043b18dea009c6c485f70bca0f940a086e7130614b450a8a0d0b9628644d49790857f009c2fb85e507be0f9422d89e91402172ca1f9443140e1b8441c4027857e36344c383b1133e24a450885ed004e00644af898d125a030c25180210b5a0f8c1f281d10376253404789b112ee1bdc3df8217065a0f244328861109a2364a6a872f057a37041ba8a0b0e6a26e2494c99f1b1a261c29589f71b1a261c29583b10152156c1ef83e1083a01c404392511251267e31b82bf1b1a26764c385ed1b1a1bd44c342bfa8865a5415f499387062c1a4a6c1cd038e35da49ecca909f213848b84923843a074c457c1fb02e91bd6295852f13f1116e4f4853114090ec64e7845b076117b66f38a1489830dec1c18df280430ebc1da8021133d128e333866913ca128c4cf43b193260ec44e789d50a5627321d8c9cf1326116c4ce89cf1326116c4e694ad139e264ca21845b13ba17b415e898d124627646e787b10762274439885ad0ab614b42d188af129a4e444d089ab06f61bdc9f9936a8763272c2d683e307ca1bd426089b5139a24f41d8817f0e6614b410889db2722534c4d549cb81a603444e5445b87be0f841f2845b13fe377c2308de11fdd116e1f083e5140637f422d90150a163ffa6f0c50b1fd1377e1ef83e107c60f946f649ff88e611644ff4a0387be0f841f291d10a1646ca4cec3af076a00844ce49ff87c20f8c1f28ff90a16400a457c8af13b5273e6c68986931b0f7c1f08de092730dec04789770706281c4d286db06960bea2f6cd8d0bda261a41cca03139e194c90c47dda34213848c545ed931a20e43ee85ec8be724e42f949fb942e14ac4fd49398a5e27ca3eed4ad0fba27ec296969514311f761ef83e30fba14b44a185971fae27323eec7dd2d2a24e24d0c2290b2e26841a5814113fe4eaa4a6c3df07ca43440a089a0927325342cb89da8fbb17dc2f283df07ca24e44a689f90dc25b6c3ee8e0d1c2a0504bdb49399bbe11341f183e50f9a168c04786f512ee0dfc49c4dfd87c20f8c1f291f90a1647824c6c98d1bfa1c34a2182be931b37f44c6852f1bcf14b44f94ddf9bbe379c22d8de8931b37f46c68839131a280429889e8931b2634a568a06931b06644f4898d07064ca44bb4dfd9b1a37f44c34df3811e25da4c6c02b07be00641f28df3131a460c88f905709c60514177918a9bfb37f441c8dff1c0208a4b4a8e069c2b0f7c1f183e523f6116c8e94e0d87be0f8427084e30a1646d23eec3df07ca1f747f784e31fed381e4bb838314321f1c93c4e0390c25d02700d34d011e0d1c5dc4dff9bfa20e40cc8de9131a5a544fc498d805600641f2898c9bfb36342f68986931b37cc27084f92246417c8d082ef028917ce1ef83e113f227cc0478977083a18dc04389f728b624a22f6c9830bee17942f985ed0a5626326f9c3df07ca139427d91829bdb46e428591ac9bd30f7c1f083e52306142c8be4de787c20f947ee850b1fc13796ab4971e9bc3) (q (ReplayFast.packedGroup 6 0x90c4d7475d8b2608d4119829327960914147897512a20ac44f287d5010e3d8a348c869078111560318e9488430b044cb429392a2272421089650b260a4c0cc8937133226e44ba897313861ed4a1a82130e6605fca03886910c6156c2c4881710be23844c0875d03562624278853e852726644b28593139610844e487d1083e25942c98245051e25d44b982b312621ed457294970d2225f4430867101ae0a4cb9f442188aa1f4420f8593048a0a3c4e482b312f22624572842112f9272e4f689749393164c4e2c245051e0ac222ac59308aa25d22c6c231218209ac7bc841b233211648c044558b26091414782b30fa2107c4b28593048a0a3c4cc895112e60ac44bc87b506fe2b944be89c508a2115422984a52e9646a44c5858d126127161189199218211841358fdf020a3de23e8c9c9138a25942c98975133224c44b9837f046a08c412289511396090c4b787f7130a0a3c15980190bf200a42f385f50bde1f44a4b941f1302136c7238989097e46424e5c019048a0a3c2fc85e70bea08c42f790bf0566525cb198e46939327144b28593048a0a3c118897513322544498897313161ed41bf941710c24c444dc82b1052631b44be89c7218208c404396111eaa25e420a89c913950a4e988824504660a4c3ea92871ec625f420c89c6852708d41188245048625bc4c585a9052654dc37689cf82aa0ca24e5c23129611a4611a82310786505c195869112b927164b28593033224dc4cc89c51385272623290bc938708d44ba897313161ed4a1a873302fe15e44348863102e23844e19608938b26642c98965033224dc122828f046a25d44b987b5286a1ccc4348863102e23844dc82b1280e156c9e989c38eba04b435e830112d1270637888d8937f09141188243058225ba4dcc245051e0aca4b2c999046a08cc1b881891262164c4b2838312e925961228965137226f61218950937308c411a8233213e0dc40c483730e5e24e41a8859312ea25444c48931065a15b41098b0712be396401d86092f7a552a4b2c96512dd26be492896e92cb08d4118823306e60dc43cc96a2928f07cc1ea4925846a08c46a247d5846208cc135909e8b27023c2c989688f7f089c9c34691865a4f144d74593846a0d1c4dd859286470cf411a8231278909164a887d51316251c3488231046625941228679054e033c10c89bd0f820c8c48e85c12eca2344038940e86470c8c498878b8ae62602191c55b046208cc33c82a70f820aac4dc8323133215c44c04323819e080c0fe85e7004a17d400b832328aa02a491a839f0f7e111c3c547bf8462249420d90b30c6e1efa191c37b064625a24dec965048a0aac4ba49b79f2a09ac873494792ca251c122469192ca09143488947855a247a4a0c5312d5524fe1cf8322924b00942fa84831a7a12223dfc5f9046a179c11886e7136e0d3a348c9650faa26e4348898a8f4f4ff41d04691895a25f2122c7d512ca1e9c49287bf127e262c1bd85f51372009422385ef137e0aa406e82451282198434881052e8a251c0e892ff2c2a273a348c98f12ea505410d89bd0d2126fe2fa89b9004a111c11897bf05763f5c1e5841b216526f622e8475200124fe3d38978924b1f544b289b9124a274c4e484ab13ad24963ea8965137224944f384a5141d24963ea896513725d823c5c78b12f11efe3d385f512ca26e401284470f7e250419580dd048a1e6c3c982a90faa17bc97f8771127e251c99589cf139224944eb494784625a424a0c231216624fe082841b1fae25e2495c0d322e91efe3df82ba924b1bd44de47a7924a1e9c3dfc5e70bde023c31c47a78f4e263c3df8925079624fa3dfc7d512ca26e44a087bf125525063ea8965137212dc25789e2927f1f544b289b9046242cc038891f12fa262c49dc0d30cce200e3de8219100524963d382ba8f7f12ac49247a78f7e24fc4c78965055225043ea89b90f4e25f44ba89311332262c255857928291e9e4b280dd048a1e9c1de893a92830dec4ee85912f0524ee05f821f0b2224ea49fc7bf0b1e259406e8245105e24e43cd87a70f260aa41de8775074202fc10f893b8316350c08447bf92ca0aa43ea89b913de02a405f89dd127e1efc4df89c51276270cbe589c0927f24fc50489cb129124fe49f89470aba250249fc5630ae627aa3dfc98f0faa25944dc87bf13d2505ca0a88690956205c49f960713c127a650489e9129127be4b280dd25a625941548e7c93db0dfc4b949cb8ad227ba3eac96513961f524f4c18116b127761bd89dd12ea2796498837d12e5276610b97408fab4f244b287d513b1277611a823306e20dcc0fe879b048927664ec82ba93b74ca415d49d9846208cc33c82a703ea173a4eacfb704d63cf24e8c37f2e3d272e06e89cb0489273e4c789cd8ca626624e5c7932a3126e60748683048926de9d88328936b21aca1a49b18ada37624d6c23502820e6417c49aba19609ac7be4939832a24e24d4c67d054d269e00c8225027e513ca9180b5021123763cc8791071a23741ba42d785ae0de24d2c7b92cbd020e00c81050105268e341970e8deb086c25586670de9268614c82b2933f07344cec09b28ad26369e38b7c930f31e425b8a5a930712dc2588a4492ef434496c96db1b5d257e3da8f150785256e00c87410e8a18aa4a6c5690afe15cc6bf494b8702317a4a2cfdf232e) (ReplayFast.packedGroup 6 0x1fe00c807e923f0064a91491180325442485c019289d210e00c92e08d030064340482f803252ea339c0190ce51ec600c93348f1b0064983464f8032492a311c019249117f600c924c805b006401645f9803217f2212c42527910f8e35095428647118423990cc82b7056c1f1899482b7056c48f89690306091414782b1073224c4108839b13320ad419183312886262cb3d898087c7056c122828f03d718dc15a415b92d20c8c4b7807b03060dec12283b501da24e44b981eb06560cc4196899512ea089449b815b079e0abc4988999131e1ccc33487b107c617d44c285ad0dee1e344218c6d12fa54642fc898b0f424bf44bc842f01bd17e60c1872d05ee021c0bb45f58dfa352417b872c87c726644c787b1048a19a4498828f0bf217d44c4874907c626142da86fd0f52188c3d543e3848a0ed437b96e5130107ae4b78969030608c40f5839b07960e64157899912620a441f189890ada42dca7885a087c707ac157829112d2060c1cd8999131e1ec4191896f01da24e44b98733048a19a41f189850dfa08c41e590b9139a25e4119909d046a42941ab839912620f3c1bd882f131615e4327891126d61af4396482f8b12242a327c81711a608c40c1837b26f65454255878512fa10bc85841eb92de25a407689390646060c1bd8245051e0acc4ba81eb135e24c4417821307822194430884d2622545c63689850c9e25f249cc18306f609141c9839512720e344988999131225d410994350ada264c72c818110d2218440b885f262206aca1c8c6d00724a0a191c32312d126be0c181eb055e0e9a4b7c969048a090c191c32312dd0a4e1498482935b07fc6c849978f6a27424b2c38313610efe1df8c5282bb1f3c0ae43c784360f1a49bc34713590b5e0c682d683bf0cfc0ef49258f825cba476c6b511d923c639d96a68c2b0d0430a407d82a601f20adc7cf02b514d604d8534834f05640d3467b872a3dda21fc67b087d1c0608e8700909f018c708484180c63a923eac0631b4d1f460318efa8ebb018c6eb467180c63bfa2f3c0631db116660318ef08b27018c781458d80c63b1a2b5c0631ded108600c828f048a4f6a07bc21901ed0f8e2d6884e861f15f42b5430989fa5b1a149c4890b22112a115d0a104d63d920f5c1eb0032060c2fc85e70bea17bc00b898b292e51a4b19897903a249ac3ae41eb83060dec0f58293282e08aa149c245046a08c43fb896f048621849888c6d297e25f20f5c1eb03060dec122898512de090c0a686f70456505c196830f10c907ae0f5822b855e25d20f5c5b903d6060c1bd941710d2234c184821b13325aac4c041eb83060dec12285f9046a00a401285f504620e741498599247225d44c5897d0436505c3e0867101ae21a411588d3048625bc3fb8309274e170c2ad84a503d625e2184c23504621fdc4c2898b0bf2179c2fa85ef0a5e10820f5c0bf03d61212149c183073a271213ac637293d07ae4cb844a8307254400c82930b2607ac13a9239123e50644c5818312f212cc3e289650bf2179c2fa85ef25f6391c2c6829303d6164c13a923912ca08c449b90be84eb0a4c0f585f50306009422394410faa09144bc897d13120f8c47841838b261f544b281eb052609141da82350462166c4928841291216ac0c189af123e034410c89b9015209d44be8671095a5244a4587fd028e4c4442a8329121a4b74184896e84eb26e40f585930526166c3e287750f361f4413a8479082a126a3e8c9af12a2091414782b112ca08c411987d1213d09d614989af12a2091414782b10faa11344b2874b046209d43e890c92ef642f23e8c7d1048926e614981eb0b36164c3e287750f364bec01285f5246a26e422584a1082a12224dcc29303d6166c24249af8526164c3e281eb25f6166c01285f5247202fc2258484932f4e144d945938b2626e24b2c9c903d625944bc80bf139207ac1498965132e25e24b2c1eb05262594a0c898b139212c4252898f247225f24b2c9c903d60a4c4b280bf132f166ca9480871c5d25964bc823504660a4c9e58973139203b4012823112ca0d4c854913d0c0a0e1c7e392ad1b3e3daa4b2c9790bce08cc00b911512ca3f14239926b220d25961198231214200949568f6504d6254206fc0df24e1249614987c503d64bec4c448f1a832262a420c1eb292e262a3eac293046a08cc9e589728f1726ec15c475d9c8e3f5a0f5c293295a07aa2e2c0631cc116fe0318e768457505c989829683d707ac11a823305264f2c4b489e5137625d20f5c98b1262085411a823305264f2c4b9875d048a009411887d5124a429c1ac88f1055e08ac4c786690f16431c0f58841052e033c2df9763131201ec2fc80290462260426d90c3097e214c4c245bf8526179c11880170b1e5d144bc926b1f72432423990bc83d7217c40b88d30f7a085411a823305264f2c4b9817f0462171486381ab0b7e25e42c78981131213940f548f1926209141188975282e21a4430885f262231b44be80df13722b9420f90c111e226249ee974512f23ee423690c891e3158c4784925848a259411a82310fee26144cb89251371265e157897512a209a44df89950a5e5d1a3eac23504660a4c9e589730eba091413a87d5126f091449b8965937a25ba49bc245051e249415847d5802e0094061891f12620a4c3a582311f7202b4a1990c88fa3)))) (q (q (ReplayFast.packedGroup 6 0x82c20c8e9b0a1618dc6998ea695ff080407985b10b661b6cadf442b95de3afc5778eb32bf23a642158eac95df106c105479d9d323b2229ccba92cca2ed2222c20101e616cc2db95908417082c29c8eb31df236c401a820101e616cc2db879d15fe378c0788b871dc611dc2228f25011202c457793ec970f1e147924aff8a723acc100957701e51e7610080f30f3a55dc6f1479d88da3c9229ccef91b620f9c305841d07f239241358d9f2abe03c46f185b30b6e113422795fe841714e4105879d1b7e1ca410381f92ee22fc23cec20703f205cc30486bd1d2636b434f84e30f3a1b3447d882b15fe080407995771b2a4fb46dc4aff9b4a010c57f479d840203cc7498dad09c61af43ce87950b6216cc5c38bd085931a9c164420b8a72082c5f8820101e61e7410387950b6207e42d9817302820bc417a95e697e32ee45e885b10b6a14c42968c7e97a316c42da8c790a5e31d25c3c2f12b812df62f1863884170d2c38687290c6e18d401a820b16c62df430490ef13f61b3447d882b047a09aca1495b496fb43bc7624b63abf22d8c7628e2d09c23a4c78c4b63abf213e427195b31c09082e10080f3041607e42db841516c63b5c78294652aee3bbc6f88109091603c452c4b63840e07e45be8b6302e52df610080f309c65194abb95e31d263bcc7898edd0f0a37725b1c20101e6082c2d881f90b6e092463c8c6918f60424b068a5a96b314bc5dc4b25806a09acaea4b1f8c0e3942583c5eb0dcd2bfe6d293791b7d2bc61eb83d91d3501e601a9513264201e2576c0611c2501e601a805504d601e226ec4dd1d012b96011828a95572e1c5c64a199d0a081c3d183251ce64fecadd8886942f0c1c4434a158c3e104a508c39d057504de020813726a60faa507c50b25a915865d98bb50ac22eea4f6c6092eed25365fe929488a30ccc65242018f3a25343ca855b0eea11441008539840e07e40bc4451941e183439489ed05e61b9a100c55b08a214e4100848908fe026cb2649ed8a7211442ad8a188a73081c0fc8539083605ca2b1c9ed1a4d14e620d804f141e18445088e990402081c2d885b503f216cc2db817905ea05140118a15142e1b9c2f8844b0a72158c5898b0f0a5e2c5a2b1ca15142216c42b18c0a942f1ca45074a158402013c507820703f205e417a8145003a008c1958611142216c42d98d551622085439485b30b6e34942da8d4b0b62355435e86e71ab217ac2f8852f28164ccc2258ecd09163b8a508ca0f129a08042ad879d0f2a28443ba8a1709d6137c55584150836081c0fc85b30b6e387476682f7142a008c0bc87291df2527c24585f108963b8a555ca1709ce137c7594a198be21224ae8847e942f283c74c8a171d5a13cc7854a178836283c74c894d0402284450b879d0f2a156c3ba8e1705ee013c0a28023040e07e40bc8a19082a3b2250cce991de616cc2db848b1dba1ca4a55844a942f283c74c95e8942b106c10381f9009e051417a8178941f25342ad879d0f2a1dba4a6c201129a283caad494d8b6216cc4a68a150aba159c5944a158b6616c44a68b250ae22c82508ca110ad216c42d985b7161215cc69c4a118b6216cc2db8b0b0aba2c22507c2010b6216cc5078e751625283e2d885b32b8d282e2568cce940f02040164a0182120aea100c2010b6228045058a070ace283c1cf8c24941f282c2d88bb4940f281c505ca01040216cc2ae8bb3073e280a500c5b3181228045058c10941b14bc6b34a0b84020e7c5d74a018b62158460542018b6628041008a03140b30442b08c08940715c42ae8c1e840308042d885b50b66304c60d84bf18150806501855b03f208040eb8e931de5280e500855b04021144a9485b11406281c5028c0a940f16c42d98c1a940b16c42b38c24940716dc501855d0ac234b42568a9c940716cc2db8a03095a575a501ca950ae22aaa500c55b0f3a1e543ba44518b6211445008bf28a733b8c29c8f0a940316cc2288bed0aba2fc24ffc9ff0ae2157468c49ff9a1a158468240cd819a2bfc2ae8afa93fb00446cb49fb8d3e1a84238cead09ba39ca228c47108a211a422e8eda88a33bac2288f0088e316cc2db931725a211c475f84751ba511c623784711bd527e654b9405144527de29893ba93e70d1416086212892098c0bb923b2659251e37b96b091bb0cec46e9705064a1e3c4a349ef814205bcba149ed895a12bc6ae46dd8dba1b542fc49eb876e1f4cbda49039a2a2ab4a6f47df8c0e13fc23787550fbe240a176c2e305be0bb473449e988f6599a4f3c73b2d05279637e872c937f15b44df495182b625424f1c62302e51ba630686e893c301acb1549dd8c6a18bc2fc49d7815a20024e9c1950e8e549426c837483ab26040ea49d186321c2a4e6c0e70059272e19e94ae9393086480349c5843a07ec0e989c3816a02ec31149bf83024fd4b498908937b12dc10c93ce937312bcb4649b188f24c142f09228935f17bc310861f00de00b24d3c3690749266639d8770932b04ec4d3498f816e04224c5c03300f1006600c8cc893130064668411b8032046a39fc0190e7d261600c8d98832700640c9419b8032066a4c0c019291d25f600c92f486bb00641ae46fb80321bea4bcc0192f29215e00c88568c570064315497580325d724b9c019259925be00c976c92d30064bb7493980325bca49bc0192c39) (ReplayFast.packedGroup 6 0xc641f54b958e8217e2382cb950e0a17e271bca2314ee2a5cb548a9c998b12b46624e2d85b20de43a285f89c4f089c48a4e09851617a47044e25951212ac54b4e23952238863d193849c3b1dac1f54cf98b4a33e42414e1b8a0a140c8ea4e1989f613f427b91dc8e0f1c1c38185f886cb0a3c12283bd04fe0d94311820c8aaf1cfc0c985569c2f0a2c2f882e29c234c547084e158c960faa708c4b3151d383e14085f89c1b32148eb4e098be21c2a5c3c21d170d381e5f8812a9c0b0fac1bc87fb0e1538063fd86ea9bff146c26a4dfd86ca0e826fcc365041937d61de86231a5d37ce10e81d29be3197c7eb4ded811238926f5c097018537a60c18de78f8a215c3b8496d8c4e25b26f1c0972da5378636d8ddf8f861dc26eec1fd03ea075a6ebc1c7037608324c3c98718f5374e0b781671555373e0b781670419031e55580c69b9726041064dc5823a00b2083c10702020832289c52b2566529c2894d018c2234026e0c439014d36fe3c6876e9b771cfc6cc4db98c464a9a6dbcba517520cbc5dc4db18eb61d6490a4daf8c1254726d6c6050c12426a6d3c5fd0a451e5e3d287970e593696051809f11fd366e379884a8a7738f429d87f285bf1fec16f4d998c96112a6cbc217144d365639f85569b2318f41ed86010d3e4adc9574d8f8e76065a6c6c3b912b60faa09ac039026a372a6c4cbbb158a2ea45da82bf165935fe1a68d758f9e1cb26b8cfbd04d23f426aec1911aab06340164cc98e5a1be416f40c58096058c0b48aab199203140d9805e9a9f115c23184ff23ed351638697b70a6215c49114b4796a22d3cb7f8b469097090c198884a9a87247c084421f843e05cc4e281d1232534f61dd8155041927ce1a286ff0f861cb431786351312137433e89f29a6739a4b964d31827a050c2104d2f844a03741064d19930a5b2268ac33d2e552376166838d11b933469d2848299932544555804b12160312656d77102f132a630583e8994b10841534c7f80d201941064c5182521ae46284c7d89f64622635d30309b10dde253837698bf2454629c1b30419307e074938097fb028410648fb844e1bfca83808e913b182401f953d266e227447d49eb8c0a08e2020c04113d5278602089e093df01044f74bf180825ee25e8c04119592e4e0208d2e970f01046a144c78082131a5c0c0411ae90066020801892e301044b84b6380822e4a321c0410c852bfe020974895e30104bd94aef808258824bcc04112f12aae020964495230104bda4a1980825ec24fdc0412f852456020963a91ff010494b48498082589a421c0412c6d20be0209356901f010471f47fb808251ea3d8c0412a011eae02088428f470104a84479d808220ba354c04128f9017e020805e8b6f010495245b5808224522d9c041271d16c6020933089bb01043d84471808223fa222c04125b510ae020927e8853010493e4119808204621f5c0410f550836020820c858f2aac5c0420b84260df497893d284030ccc29895b883f31bec39640ffa4c652d2058c00d000a02c2079c6e71cae1b82020c1f90c1610ac0208467007a55ea020c04103f20b1c0798dc51d6a378a079c041085607e41058445083203cc7078e09089e122c4a7886f10f649b4ae18e351bea37e403080fe81e7080407985b30b6207342cf844d0b421d2c0fc804307d63c94afe92a287d7080407981cd041604149d08e930832111421581f909c211c47898edd1cc6122c31e80910d510b1e87781f8808307e402082c7022213bc21485b707d510a60fc842b085211942278eea885307e402082c7022213bc1f5cdbb07d5100e2458400858f1e74105841903f2010421583e70f46100c301933d10de49b43fd82c71d323b2476e848b0c7a10a400685b52bf24eba163c7fb03f201042158403267a21bc3ce87a31dde3c6416384dc8ff707e4020842b08064cf4439929f10f21fec43792690c061e743d1841f088a203c7358df101164aa44528687259202c2407c44503f201042158403267a21e44158e9927da3772201c79d10923cda163c10f08561e7410584191dae122c43d884524da570c2018e55101e0b1a424ce991e25100e2ed85d90805203e18293fa8f4710ac0fc8465089e16dc79b8e991db9100e214800908051e760fc86078c0e010428283ef10f21e5641588ee8b6f07e4215846708ca11146f545b59e563a64785442b88563be2238c1f907ce2d8c270879c885707e487781f907ce2d8c2708e991de50ff65488cff150e12b468e41f995de07e2057c19f015d07e60fc8eb2840f0744b2641f99d4e082c20c820703f10fee30c881c83f307e45b18ec504161e543d18e850e5a1c54aef420783f23b1474d8b63040e122c7508ebf0c0211146e994951cbe022c31f820b0b6216d40b68e05010e00e41fd93451a990fee74d8af103f23b144fd850b07f60ff44078470840f082c3ca85b10b6a1e8c2db8c691a46349c297976b2bbd07e610582070b6216d40fc85b71d322bbc756842b1ba61114750884908323a6c50c850b02ea3a9c2458c6b1a4634c457f85311a6928665778eb290932bbc1058eb302da3814afc8e991d5a0444ab58805113e106430687291d365514b1a8e72885702a474c8aef1d5a082c10387a31d6610ac70284190c1a3a6c5c3874f02da2864192884927f6220c5078e3a970f2bbc7598e991d5a)) (q (ReplayFast.packedGroup 6 0x36c04380bd055a3dbc13590ad00fa511a0cbc26f04d23d5206dc0870c6e02f44a882af055a1a5c34c86330c5a1b844e385fd04824df4a23807b0632004400d801d01b620bc73788570e7e3bb411294431a7a53740848197017e06ec45f926b117a2fcc4ff8eee98273d1c135902293631eec1e145fd817a021c37086372a663dec2fe8709a9be22fa2fec2af083a271c31686330d2e2544768804d136217f438494dd16371e647354709aa6622fa370d5330c6e0ab4556862d0c661a6404380bd0e123dec370833d1207240c45f46e1817a1a5c34c8415044a54cc4a882af069e38bc31686330dc205940a1813d155600b420888bf917e2c6c611852d18252c6e58d852b182d1b86a9688bf197e286437085f91d5216d245fcc0f117e302a717c225232638bc084817313c203646d0c143027a00b26c4cd89177125ce232846d1fb51c2603d826b1b4102f638480bd16591dbe1129533167e14bc59d80872611087e1568ec1165502f6384821f12a2021cad28ec712e61dbc7668225020202f448a4ecf82aa4e0a763c21f0e12021cad286990d2e18dc4a882af1d9a3ba41d583a12e06203c39e861d020208949af817726121eac7634ecda3264e0a3d3c7a707551dbe11280bf039e04ec3b74ec184822ab463689c7166d39d67ce8be7065a2f22686c2691ead1c2610f89511a1a106c3848d0d083618cc10f8177028649aa686c0870c5a1a5c10f8951044a4c2420e807d270605dc0358e5510da24e2603d0af1ee12f5e5d08c6d18052f0e4c08ecc972f3f6423a91789097493c11f470980fa08949c18177232602dc49c45bd84de09a47ae45b38482098413ac07b0b65087ea99821f1a1a0cac4a882af1cea16f41d0834f07721cf4417870910964ec4381827496b32ed45ac8bb09097156c4258538963714c445fc52f180d212e5d88bb90a5a2eba3b7c1091d9e12222dec2af12a2343410f8e7506560bc4179833d072a0894a9987c512a20abc15680870c5a215c58d81732a5a20bc3b791930dda3aa42ad80a90d622f0c035841d08fa2f5c2de966517c22efc5f38b33172e1ee442545bd8b7a22fcb6c4bd797c62b5c6118ee117a516f62de8bd70a5e580c5f74bd797ce2b6cba58bd69787021c112952d2a660ab44e3841512ee303c6058c0717862ce45cd87b90a5e212a73ac34b1cca0e82424d5b91845087e4a88087043e072c0da899502ca4c3c42444458bd217c43858444843f08940b9821f138658ba732c7cb0d2e1c946c64d0d9da618dc043822512a20abc68683f51cca0eacade833d02e63b047684e65817e4c3c05f8e2f23263bca686c951055e0ab434b86990c6618b420a8d0d069e3b4477a804d2cda39d41d38ef11cc9343611283bb02aa3434b8a8ee69deb08941a78ed105e2270c0b945678ace306a769c951055e3b4c1d583a30772062431b834f010e0554779c8491dcd3b6639f882e9da718b431986990d2e021c1788951055e0ab420e82252a5a2c6c72a817302023b644e18ed3074e3bc63cc8e6e9ddf2fcc9d38bda9ddb098c00d8dba845b08b4084440f881e10442ab4eeb89b225da4b9c97323264f32774c1b91386041a773c225270605cc4ca95bc9cab38bc98793251ca93b961d583a71c830b347204d3f819a345c68385691601033669f80cc9dc73b8c55b856f15713b8e2b9970a96bb2d945c68b5d157e3b863dd974a9a1b098c0088d0d18fd1b8650c86e09a1b59b47174cc795e25eec2fc4b578cf2431257dcb57065e2d823b9cd0d0ee6331c57d8d0b057e341a76fc6fb1b193b761dc820c9db7012c48a4ed9813257646fc94b50bd201aa727c1cb1c9e0eaa035c06b02ae104a768d193069e08940b98ed102113b5e23c93049da707ec4e18e649da304f4767c04f123d393e1758e4e9d9b35741d34ecb8bbe17ac3704ec98146064c2254e839d0625d26aac1950b3d17f634c8697055a08ccaac80992bb255242f88e6f0bfa041cb8a8d548bfb17f43278ea89d8f041c1bc831f1c093b1605e8ec1816e188a322c6450122122cace95c29d7f09bcbaf4ebd85ca59da75dc623005a04640ba4b1fa07643ec8868b1f2235240e3848903088a058275cc3bb0bf21c1c3fd96ec9d6f19341f54eb584de3e7a759c26f1f2d3ac611981650232013c106806f014200b2757c59f13321692756c1570e153aa630e870a9d4f1f143b84ea594321fec1804ea18d6e0bea74ecaab2bc13a6e38394589d33080c0fa81749d2f0c5c0b94e958e0e0ca2749d39f02e239224a6c227076e4b7c9af8e488a0b14144a64e918ca217e2732c3ab1cca0e9a747c0a105153a2e20a96492e2d3a263a2874113b93a1642192fe9d07012c0bb4e818f6e1c7a4b9c0bd016e25ca73dce19213124e60a189389cf30b341d34e778136194273ac0992d165522739c7a10f261cb2674cce9253539be1dc83eb172b11145ca4e6b8ca22612733c74106f1398e3cc8e629bf337e44b84e6585ca0de21b3c64d06cd398e32887069cc3048416f4e5f864a27ea72dcaab019539564f0841286cf0d9c1434e5195224e12727c379074d3936219927085af0b5c1d142c7931a0b1a724cc7f04bd38763cc836306511d963b28e1c9beb1c1c1f543258f320d8c19240bb851e09140dc80bb1be9391e3e189fa9c830cf4a2c4e3f842a084451c4e3b87d616cc38382649c73) (q (ReplayFast.packedGroup 6 0x2f7c48e8c0a98ab17a49c989a88c8b40cc81190590c8a416a575cc5515d60e0c63342b380fe0aca780d4f328a53bfe27c84e323053bf66088bdf07062b4277dc6832e3537566ea9262991b3234b8d4eef830214f2776c7890b4139862568bdc839307ec73041bd839206f41064e2d832615620c6c18d1c5906c6065886d0361071639f8554837307140dc820c99d733ac5564c6d8f42398a600c4a5180104860908c6c9dbb321c22142c5ac7e17c41624125ae321abc09281211dba0b72224cc8708913856323864b0b621dea67ed6f11431321e3238e1494c7298c7764c718a8a135a531d315150a12b467e4a5994c612d42538a5894c7298c2548c7094c3321cbe38a5909562982663d15322d65a3c82646958d2a331a6fac0431ddd0eee1dd8df49df3465c807819f21093bdea7a8df09deb0b34bb94ef3a032067c8484ef18bd217842f88cd09cf30c0c73c82fe9ddf00ec01f8fae9ddb2a0c67d84af1a35260e5fa898317e53ba6841900d033e46525bec5eb16f92dde6838a7f096e3422579d57d23090dfe5798b1906fe2bd251dca772b722a5a4dcd57d2389175e51d8b77147626e42eb4bfb981629242568bfa87032b145dd8381174d39860f981d2929b512c4a64d8d8f9636324f9c3bb13e517d61a585f48a83084c2a0419b8306066a4bcc21d12f1305e2bb8c169c3713f470d40bb840a398205ac0b50175271630285d285db1abc176498f8306271206cc0d9131d0b563a082d483bf1adc0ef4ee7842a4d2a4fbc7b913ed3b4e0219512933f11ec4cf4ed18a8a11dc2f084490046178c26d4275848209d2767c62707d53b362d694d29bcb08446f245418b5615025bdc4f116f53b1e3db93fe954f0ecc5534ec1824e5f42662c21d2f312446b74891092d3060c4b44a7394e633146654e91946a2daa594c57b165139ee5818c17162537c62268df08fb31f648eb901b08ce4832735d2a12551339e735846519cd39ae8b1844f22d1353e2798d4e9c33341c67a84ad14fd32767358e19193939ae8ea91d90a0641c272bd02b21ad2f264a88bc888a31144648833119c527be04e89ee9b130cf49754d4f89f239ea5decd55177a43bc6a791fc9aab475c8e2846923a934be2f4801b04c53456548852498db049410642d585aa0dca627c52f1a0d247e0c1891e8323008c0c895ca983304f40ba47a582ae53743d28cc6982f15f42c08d60878b084c3da83c493331ddc4cc859e9297252c6274bd98be2193475483ea843f087c9b44bc98ce63a425d0c35d1d4d2c0e2dc95050b4e15c42b98b0297371ea40ab841902f11c1638283ea92070d742d848ab97762e845d4483f8f8a0e5439e8ea70eea0ba46aa8e568edf2eec1bf8ba68a0f20241128c7f1a5e098a22dd0c104d63de2157cb9b17c50ab6025959284e7012c0a080ca843f1e6438241df86c60b720cacc7f04c5058631985f881b71d5c7cc40bd84862e92041cbc504862e7203fc2ad055e01fc1bd80db166602f4112816102aa2d143e2808315620df45988b2d0e7a0b34b52890303be0cf49e281950bd22d0c3b796b7043e512459e8ea70eea2cec41f92730d7a156c455812d0a0e2ce2041c37b12a2020c59640bd81b602f4a998b3e817b036c03f82af166605845a28b2f06f609cc558837d16622cb439e8de116860cbc3e092e310d2234c05e427381b601fc1bd8c1716590586112837b12a20e0c1bf8b2d15622cc40a083b90312271463640dbaa660abc06d8ba9055e036c31b816117c601fc1bd8be70f7225445e48acb08b6233c480827302aa0cf4043938288b71ee49dd8bde810705540418d1484e72f9c73a965f177d058615780db17c618dc5f3853117bd036e03f8951055a18dc34b869901b609cc22d88571c5e0dec3ba8ea70ab656e45ce8161138f2864a4f445b84e6036c31b82af08b63622481c2cd271109ce06d8637044a01fc1bd8951010e09cc42b8ea70dae01cc656882f02aa055c754427381b618dc03f845b04e62e6a06dc63701b61a6411282af055a021c319862d12064c2445f490392060d3a06dc637044a01fc1bd8951010e036c42b8ea7195a22f60ab88be81b7021c4a8807f06f62f2431b8225055a1b845cd8bd904360ccc29783c9117a21a44309309297e234c98880da84e71b8403f8bd90666086c1e48861262221a446995b9055e0ab44e38273297e036e19e80da88b718dc60c845b1c5f0ccc5dc4c6d820e540a60cc07f06f6305e4a88bc897b32b6c1c18c2a97af0df45ec4bc9844a020c0a089c502e52e861c18ac4938f086c60b445b97762ed422d8bae92831cf4753427380fe0abc1568273297e036cb5b89c681b72e844a080da97432e845e4824317ad305e3e092e32b7221a4469827297375af461249ff86fe2f4a4e3cbcf274625064fb894115b922f6569838318311b863dd87b5185509ce2ad837b2a1e274c5e793bb2d562b720b0c3bb00f6090c5e240db97362fecbbf8c6c817f1bc43dd83c3120e09ca05ec9f7167101fe0b080db0c6e2d0c3b782af16661eec05e89512a662cfcbb394170ab621a44698b3913ee15bc5588b35017e01fa0b0c32b055e036c5998637168626c443289010f761a6434b8951055a54cc319862d167e1b8438f89a50dda1bc45978e6f16760cf40b046e1968617f62988b3881b70abc06d8637010e17f47678e748bfb) (ReplayFast.packedGroup 6 0x51e0fa93e88083139c34c803d02ee4d7c11392df26160f540bc8147167e2d0c0208ab12d0a36d40e786e5168a351459c404196862cec297807f14560aac59580d1076a1ee459786330c5a254434b869905662a9c59e873f1c0a20bc5988ea902fe0104b9b928a8a0f28bc51e44e780fe254401e81770c5a18cc28382b105362cfc5a18b330a4e055491d92eb2606139c9d08703167601bc9d2852f082a1e046688b348a4f2d0c3dc807f1456086459786f3065e0f2443289010bfa1c7a283c6970d320acc0bb822725be4c2c15583d517b23e741448893071a0e3c0098e2688830bac948443f8e7e131a072c2af274614c45e7403d807a0acc0bb935f01ca16f40ad82b1053e4ed414c8621051e141c40482bb02f218cc31b8699043a149c12c865f014e087c191ce2f1751029e0a1813d05a20c8c01685f924d6029c21f8441083a131c11b465f82ee056c2de93b502f2087434c86330d0e18842db809b0192398c226882f1cde516442b873f0d6e1d2431d865f1d6a09bc3028f671066196232fd17321fe181441992a88a4f0ac414785bd05324bdca1d8e75043f3dd48b9916521fe4db47e940e5807a0acc9af80e50c42141c78280e50c424d7c1598507007a0aec10f863301ca188440482b300da007400d8011046200f415893b505321a6420e88bf24d6369c2938af10d2a136c21a8b1a843f0394310935f0566141c01e8f0501ca18849af82b30a0e00f415d80e525ee087c20a8708864704f4168802d1b8217e210fc0e50c664bdc159841d117e065e3108ce91db24a32072c03d0562065c0a9807d01ca01bc15d84110c6e22fa0cbc03d02ee0ac40ad82b309ce087c31b82bb2706089406e8151032e013c8c9802d0f5602dc79693eb1ce5065e01e815b09ce087c31b82bb2706055c158862f26be22f47b080a5264e1bd45b783230cbe3c3c79689dd1ce61b4c9b386d526560e8c5d781970a561dbc5f0432384d209bc1918f3a8deb1bd460340a5a706055c06e8225014a3a0a37ad32713aa11cc5fa8beb17b61bd45f948bda706055c1128e5501b23a0a273c2b102ee055497593c5270605e43d08703023a0aec0fa8633054e1c1c7dc8281005a050cad8421f807a05dc15882b3043e183c27382bb2dc64e0c11280dd23261eac79644e7917a05dc34b8699043e105401e82b1009e183c0ad82b302f207d445f8b5b0d2a047c7dc802c843f22f401e81770562056c1599383003205e415d81f50d0e18b431986990d2e3d8415390b32742139cba98c6f180e3dbc4ea83ed10e64a7c32c863b0bf22a4410f88be98df36dc7958143027a2d54637802c89cf28642fc8fb91b421b9a01ec22725be05e40a9803d25ee16f201ecfb702b61f3c113817902a64b7c15981770c6e4bdc31a803d009e25d42738939840636f4739872d0df63ee415a91930f5639da273d0b3082a18dc047822705ee4fac06c963914c100f61598fb702b624dc31a822702f2054c96f92f70c5e18dc01e8fc502b61f3c047822702f2054c0a8820326164b7c0bb935f09ce39cc3968e510df63ee41378939175e5d6c68644e782b63d8c91e948d1e161e6c340829d06f21b4c1d481cf175e09bc1348f571ebe139c7ad49378c6a089c0bc815325be4bdc31786370f9e023c0a88203261605dc3d58e8303963eec15a89370df21cb417b9230807b089c0bc815325be4bdc7b08fb70c6e056c1598c0719ce275401e8fc5a3260ad201ec473007a18d43e7808f044e05e40a9820302ee3f14739872d054e1bec140863b1f724a8c48589390e960ea27e2c22702f218bc1018f631eed339e113817902a64b7c97b8637011e080c98581770f563a0c04d8fbb056a03646738bf317de14ac5f64fbb8396054410182a724620bdc7394937813624dcb7b4f77844e05e43e7862f0c6a054c101930b083a3bec03582a71e16498c7bb872c9f730a0c1534fb7a61622fa052c41d0c3e104c77d9263014a0a9a7cecbd9050d3df63378ee69ef755f48ab4f778df24e9278ccc231e32293a7b8c4a101ce511a6bac2b3056a0aec7b18d749edf42cc7b0846d13a93c9e793904b09fa45727b1c6dd1e4226a22ebd4f50bad3d7642185f88b7b16f485a4e559caa10727aac1cb01913cf630793b89e6f1a0c07482a69e6b51dc2fc4d2f8532284c15888dd050e34bc1424f33854e0ac276cc6970d322544263851b1db1284e14c8a129e5f373414c93729e5b0ac415d80dd054d3cae236846504d23eea794d4f505693c3e1588f0f05753c9e27c84fb20a93c9630686389e470ac415d8101054d3c86324864d08e131ae63595649e3f04841714f1d955a107278dc09b08fd1b46b4485268d971b442ea86ca9e3312b46014f159b6a0aea789c28105613c4614e970c9e1f03744d44937926e037a786cc7f288d3c2e39387231e15148e0da8c7e8a434a3492285210a46189cb444f0b89ba286437442b3876e0aca784c7cf0f960aea6a7c7d32c1d32be09082e0988f24dc24d483988ce46221dec83918b10ace1de82b185660ac261fcd4f1939246e2fd926286ff311c1bf8caf19c91a2e6939629187d11ae48d868b08d532ee25a9730988f32ec1bf4a75988e12cc2528a74988f311c53c446b88d6476c2368ff29e0f46943c291949e0b18dc15d4a0b94ee282c66f430f861e2c4a4dfc9bf17113c0e54889dc98cf)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xee44d34c4daae208e2321c64303a5269e10689a707d531168da92d521ad30de1a59230985f2614a6e4b53834606947d844ed89da434c8ec8f830c12367a276cb532faa3e842768f9a96a743cc27690ec95cf5a0468d406f80de00b226ac4d512ed2b0612c834e8fbb3bfc3ee4a8f85ce1e22546c4d915820c02531cd0b189e340a187c3111c9503360668b53061d274638389ce81cf127424d80e72ef9129e5318e11094d148e0fe81f503a501ee120825f00f6148c996494b8a4227421dfc3bf12962b9a253ccbb151a129c54749cd9f4a09ac87a40e381c62732603cf9904d643aa5ccc12116c5273e4e7834e969f2d3c63a8c2f18f62e646264bfd82e62f3e0e181b704192ef6867826b1efd2e663db8d9a972729dc54e838314452e167c6826b21c12dde3049571047d2dc66618cf106fa2c9a572c30115ca25da5b7c3d707ba470a5afcb2520512bee35b94fe8c9f193c1944ac195224e2a55bcab70afe15f45b84ab7958215ec55b430f819a0c3c69f46b595c24a341a7452582ae14943c88afa86e739a4b96837306e21ad4b4b4b539a7e15942be8b208b4f39ec2d34b479f0a09ac86b4afb8f321e84382483b96ee20ea578d4f5248a3cda572cd332ac920ee61b8a7f192a342c684883b16d128366a98a0d1ac128a6538837d14510c8e1918b2c9547090403d81c7037631fc5514aa7837e031a551c1c703762e4a54fd5c50cb129ce13082750e7a29ca53ac5df0bd217acad88e9a94e7090403d826104be392413a801b003a363a522c1b5273d28d61c6808e945f19341b68ae516c5280639f855893ab108415849c395f62de24cacb031ada347a4b0cbe318460cbc5e2495d8f1a1dc2037c62300dd256638392ea92af02745fe494d8d523cd249ec0152cc524e65968bb906622e9249bc0c10172188a497caab299122f608e8aee91732fa41f08c248eb35a748bd875922ed087e1b6821e90672cfc1f08b328f8f2b5c50e84ad159d14e694285610a71186e750861a8f5718fc34a47458e8a2cfa3c0d72714a91dbeaac8eb72c2d1d266aa846308ca48823a2c4ad166d1d0e0788a2a85fb1fec50c82fc87db4a641f6471f97e62fac2568a448e132e14a488b98892f125c74846f583fa01ba36ac93d22d91b469d685f9130a345234ac605258208fa342ca9109a9147e920851f153e14b4557465fa34e4614276919c8c370bec93d83028b9f29d453945bda9be1b42293c51f09cf12b427385310a5634d228fc5310a562a8a273d4fb095a14bc6914497946a311451c4291895a31e2116c951077239bc3cc8bc90ff60dca0a3ce7516bd02de5a08b450ca62cd201ec03d016e051c9949443045a0aea10fc64d0e9107de13a81948363147c71040b7836200f499482b1051e09149af8177016e4f243c787c71c9d06c60c1803d269a0ac49af81f7007a08a40a3820d02a634f497b81b1054e02dc2e78a0083631e4c9e4417996a62d1c51640d9809e245205bc14702ee029c04c82251d05029611387d307a901f633b807f10da5322020c15729be5eec132403d81b206c40a3803d02f2089408481b101b200f40bc938302ee032c0d880d9007a05e402096d100fa4bdc0fb8e8b016e5d140528937056102de0d880d9007a05e411280b712a23a0a0bcc14705760ad4113868302f22b7c153403d843e051c1128109043e4e0c0bb803d0197072c0c189c2807b087c0bb804b00fa4e0c0ab8a1500825b4497b822501b206c40fb803d0c6a1074148974501964fac49c8e730f9e3c8a148c225016e3a0c4b0895912ba24bcbe58956843f03640d8804102ee051c01e935f12a20aec15a822725be023c0bc815325ee26a415387a10f3639cc30d8d75247a26244ee83790752073c45c8b3f168228ac59b8b39140658320a1c415090503660fb814702ee050c03e822501b108161198f210dba3c2a0a1c1b10576089c0bc81530082023c15a829d05321f3c11981f7028e05dc31a82050e5a1bec7dc890b0285081631a862f04660bdc78541438f9e089c0fb8177040a050c0278f76840b05dc0bc862f0c6a054c0a381f7023225d40a28f63127107de0fb820502f106c631b8040814f08cc02580992ab2188c2db4041828e010405382b1057601f49c1815502ae4bdc0d882a72dc63234307841c8363010405382bb044a01f41598177028e03663d58108814f0104148877b056605dc0a3803d044e4c2c0bc811902a6029c30d96e30c1a183c06c82a9117a1a149928995083a125c1639231137616945de8b3481b3010405382b52dc6183c985822702f2054c77d841c814f010496f822702f2054c97b80a7028e0a9c15a80ed02ee4c2c148803d021226540258e8301b206c416390e522ca3e4c90680551d7d065e1e7836707d5029e11382b302ee05e40a981470f564b7c97b8041261600f40848b3f168628ac59d8b410a5e12dc38b90e51f2648343008b248083139c34b814700820ac41538621101205e410e828f00fe254434c82b3007a05dc9af8633043e09640cb8b3f16862ccc59d8ab10a5e2cb40a1813d05a2029c0168b390bf2026c8e686510e8a2cc20cbc19729bd087e310880902f208744a8803d25ee4914008801d287610742938b3f16862ccc5978b3b065e14bc10f45278a422bc43d284db0e86194421a926a80830aac4a6804089cf139c14c894d0561) (ReplayFast.packedGroup 6 0x18cca8784310bf21f1450c8dbe87e7156c33b89311b5610bc24094cd08160fcc39f4dab95aa15745684d4380d6089c50e82191b562b643e98d6d15ba350c1ea832b06822b1cb3d8ad09b5701ac67e8add1adb26ec5624d5585562b0c06880fd1a8b01c401e4d43958a287410c837b071a2b24399900715a133f650e85750f6632ec10c85c111a223ac329868e997712c42598ad900fe2872657c7b90f6630aa637c28907d502f65c880bd1659312e8678c4b21a93136a748d44986f25f46ef4c099ce65b8a5f8c2b11cb636d25e6c8bb28a12d4e3048c4c969f18f4472475f8f6a1d7a22ed1c9236e11748e34ac188de36aa1d8c3b120a92a3e98d920c93bf10643d449af819e12824c7c3eb062a2fc2091d3852716048c0ba491f85d62232444c0352a4d20b60358e4e8f4b0bc4547474780ba03aa374c31904c119363268e8e8bff166c3bb42898c9a0a22194cc6d065113b62768fb31de513b68308fe30342468a208c47d0eed0f7e5a98cba820f01346f18106878b2b5cb9e8aca85530c4c657820c844b2b642be8c0c843f5b7c5f241538ff6087c1f54109979a2fa2035c2b300d504060da842881972df4a4f4087a7ce1ba43938cfc80d7021c03540b595820ac2036c2b106820982035c06b044a01b4035822502ee05cc4c79193016a396a036c141027e04ec08080cb00d9040611289511a8501b662f882d123d01ae15980870202089401e80dd021202a4154828f048a01fc076806b0232012c0b28c371c5a2aac5be877b089a00b44d785f900a6183c20e806d08224e2c0a988892f821624604860f0bfe55f44ef969b1d1631ba0a9c101044a00f406e810900d63b6c03f8119186e2df4147824500960594555802d135e1dec2fc860f083a10449c5806d1c5a35b422682f501da054c45f96751371054e45f84ec80d704041478245044a05cc035860f07bd01ae03f8101044a00f4147824501ba04240b98ec5062e05540a9952d06560aa420e861f1df601ac97f891b13061d1c2d88b7d1c4225dca92855b0f4a222477e8bdf17da2b446068c110426194c1e287832dd51e962ad803d065612ae45f96cc8203021c01e807f1d220404307841505620f4c72d834d2652060c5be877b2dc61e94a4f928f117e12ac6aa43dfa3263b14aa74101883a187c112807f05624bfc1a0834d26522df45a7816507be040462f43df80fe089430f92ff05624ca45569325165a0f7c1bb84890957156c25543dfaed20f7caf68bae969f51345a74c1982a23062749ceeb05fd3a461a382b09907224c6418970969f54b47108bb916b225dc5a74e8b89c63e02740d3bd1d0124a626789289237246c5784b07af6e2eea4d6cb070ae615c456e436f935a0dbc3b74c0998222f7c604899315a13a0eb568302901b20349444e1792a2064a036c23100da00b2583cc250afe2b5a2efc5df160d0dae39d941081430284090836b1c2d12ae25583df958a2edc5c883df176938e64a28ac49bf70a8471c4caf81420dac6fd8cae89572eb45da84ab176d0b5693b82d49cf339e41d54e7b851e091272dc3cb056138b61598e5a9aeb34747638cfa9aab1ddc5dd8d552442488c3ab91a285ab0b542fc4c0188a638d21bbd1bf06ee3004610479f8f3e1dc237ad50f1ae915662ac86f51c5939de73788bc9cd3512c78e436585360d92731d2d7062a1e225dfc699190d020e0418b3e8b871ecc2e14973977e56e45e2483992e620e47f34e61acb259f272acc252b9229426cdc0c9038e031a637cf83164a434a634c409188d2d464a8802d1b36030a16fcc6f05bd2a9e064804b154d2d3633982b4945b28b45a684ad16a10a46634829114b5393e1a382ba8e0b0acc3824e4d9cc22f8a211ca411496290c5288423149d392e008801d0819389e04089e295032a0c2978a809c4b0bcc39493e681ef034c07b4cc18e66330207ac2172a3e03d2312c2610c4a4d447674a979c4a2a5c2548d269c4b12942598a88942b285420e4da783ea080c69881749b3b1fb46ce4d639a562a6c2578d629b37260409546318c62369a0c6d44b1b3500a6014818c9c230e3c9ba4e0581c23ee2655c39119550a9632482a49b8b08d46e24dd582da3ac26e0c3b91c0936de10893f896371e8458d4bd98c922f626d3c7cb1dbd366eab78e9298bf012c62f4d8f89f64eba6c5c3b31d9920763318665103935d66128c1b0ada2b5a2b1d5f50ac638926b6c683189e10362068c74971715e4605451197165abc2888a4a83472bec0d281a31f55158e25b85629ac326040ec4d5597762b142bc8bb49a8b3c441f54945928a3be257dd049229a06847e642db823a59a457d82da9a7f26ec15d43c795962b5c56c83c7143934d66d180c926ee0b8a517ca2f07d5260e6ea8f36896b260c25a84b309622932699c0e9056d2d7e5af8f4e854b0a944494d1f85460ada25aca4b096a308268ac5e90e15343e0428a069a1b43bc8e54d0b8aee362a681d0ef2291288610c8a2094cf0ccc1988a6699d3048416d467fa63a4f64153440b881619fc24d4ce78a6214b46874c9593ae21a25a9cc950a0613a484040e7a4c62ab4073494596a62512668c22902e532ee64a920509e2421264ad089241213ac9094c8da122488c278921698f7182459249d193a20d3a63cc127005931d607184a098df0ee416d4c4f805a038c72649a7874a)) (q (ReplayFast.packedGroup 6 0x9ee03690ab04d6106c7b6406d86760a6487e829f051e39fc15691470c0a01b47b6841b112a44fc8978fcb07da2292036d14704f601b479e8779225d01b613d8e7f06760ab48a3806d1f9600d4038829921fa18fc18b829f0d0e01fc89f873b225e013420a914305f6537c45f94b308fa366a17dc31725ee006ca1d85b7099909ee31b8e7f06760ab48a3829921fa0a3c13d8e15226a23dc41b88770fc620d48978415227e44c42458c0084f718d415691431cfe0cec15085b10e561c941188621228e0a6487e863f062e0a3c2fc873f0da21d04548914105f620dc47b827b226a02246cc939112350bee0368fcb06760a8414f888310ee0bec89a927127b244c402b850b080644fa17dce7f0136240c22442ad86760a6487e828f11aa3f2c3978f6d228e447413782fb006a181431f823b104220a4934887711ee09ec89a808912060ab44494903806a11e489f933d225d1cbe46a8fcb228e106c897872f2af9235619d829921fa0a3c0368f6d083644bc8a388a5070e5e3441b42fb85f62cb244ac06104620114082816d02ce05bc6e98b5118f20832449c2ff1659224672d82fe8fe7367441447c780d604ec49e433b9cfe18841309447003601a403287c71f961fcc158833b05fe01ac2db47f38fe61ff23bcc7792af91ff603582b48fe71f1c7e5944700ca01a400e8011155a08c473f807f0f3e0ac4a1d8221154606e4a348f0d228a1ddc0c585608fe30d0c158415d82ba0ac23e3d44b1eda01b68a386050f8e511c0368053223a09bc89f80f1259d1f1e8a3828f053243f49b6913e80db1884036479f8d2e31d23bcc465227d1cee3018465153d1cbe2268459255a026c89a46f7883644ba346c0452ce2578404a88fe8d0b072c0b58165125d19061a787f1265e1fda2facc7f25ed170e071942489db1ddc5e792370f3d128e3c88d928927060c61b44918ece1d8436d88430c7112063b3876114323d72205c7bb0e310fcea4084d487c3254400a801d1b4607521e3c73d2b290f1665282b487671a14703435daaa252142e940ef83d203bc0d6435b808e05d2192c1b10419090e0b189788293076c276803081fb254439289031b1a0e8a06fc181280100c6568803115ae037ca218ad881bf037c34380fb80d60aea06fcad100624ca456b40b385d64f12018c06b143a16e401880df096e2b62018c06b143a08642dc80310a6214ac56d8ad30f52055c29483f9159e034c0598add135a2254333863715b102ce37e8641158900c60358a1d04320c9456c803115ba170c4659311016603ec0358a1d15862b1c55882432f5e2b3ca52825f21c903ee1928ad901f60aac56540fb81662b1c0358a1d043200c456e85c311ae21ac46a8ab0816701ac50e821900622b742e188d710d616e405980fd15b61bfc07d83c481fb02cc565806b143a08640188add0b86235c4358967156102ce0358a1d043200c456e85c311a21ffc1928ad906823552018c32515b201ac50e8219006224c4558835b02922b2c4dd84a306820aac56180d101662b6c47488d10ffe03f40388615265a29d413190b282930d6c558892507c2232c19988bb02922b6a1adcab1158e2b144dd8acb065a0f82192c35b064a2b6c0358a1d04325a8446b886b1562259c6b68aca86b72b741928adb00d6287438b86c515a10c960358a1d04325a8446b886b11a21ffc46588bb10aa1a1c2dc8325158e0d6c5659557078d0d6e6b6806b143a0864b5088cb10aa22ec46887ff11ae21ac1928ac7119e22c456e835d15921ccc1ad435d946a2b121adc06b15ba33f456687cf011e089c1d988bb0f7a16a456483a90bea2b4c37b851711b20fe4334866715862b3c3bc841f085e2b54a878d6a864b1ef40358a1d043200c40aa834527221bfc15e814906ba089c04787cf06f627ec397832515920ea41ad82eb03d253421aec06b143a2b2c07d971e82934e440188e470e7a1cec5688ac915aa5cb42ae891915c22b4a07dcacb00d6287456e88ab132e390456440df80fe2b5c01889311976102c3e38acd07ea037ca528c4f127a0fca059c35d1c8d00c607d8ad9006218dc56d4031816601ac07d8ad928861f1c56b8acf0062287207dc79301f64f2456b40fb8d0e05240598acf00d62874257803181a60864240803101f5052656d8ad915a25a540358a1d156219843d0893115ae086425b929d201226b429584f30c822b4c4f994dd248a106420a8bbc816719dc34192c70d1900c63fe821909024d3c06987b90cc223a424888cb1122124c1fc805711d2233c458808d00621e8449994dd15a62b443788893016605243f948938ade350c565820115611ff62988ad08903034c33087a10ffa1ffc44888d1092623a41fc852f29ba2b4a06fcad701be12042058ad9096e1a360358a1c890332ec566842f15aa10c420f847708f232ec568806b143a086425b8ad90c6e2b6c298978520324884465841511761284a2893e3223200ec34640df95ae037c24d8a1d096e2b6420a840b95ae01fc3e3867700fe287410c8cbb159a102c31b8adb09021064b1c849b083e10bc2188ad50cee01fc50e8219126218dc316863315b617e42408085083231d468c84a1183e2b4c449852f05b25e145648bcd119512063dc841d007a10241958ad30a5e560a205c67700fe24c42ad85bb07e601cc43694c929d65134316924327ee) (q (ReplayFast.packedGroup 6 0x3b4156415da1121e4c7a9815d20ee00dc84d933d10f220ac30181070475057608387931ea601fc0ae8fb50e8642220aec07f02ba40f4026965721361134083847920fe18f43c98f530d0e37420aed089020e426c31f87931ea601fc3438dd11456114c23684b320fe3ed459f82230a69041e3c98f53001f003c1379054801f1e4c7a9800f04d640ba007c7931ea6003c1478299207a422484d936d1f6a00d40838278801f426c3108261062201b4a23801b1cb6419c1d8800f08d205741a985e1051a40f21d8c62104c20c440368305288e007437482310f263d4c71486970d3220bc84480350c0a08fc4108829108a21dc443933d211e41dc307843e801f426c13c94470036057423485e1051a40f41d88fb5001e4222234c62104c21fc431c415d8c4209841888aad08d21e6c3f1815d0c711f8e83e860f0f2650ac7a944698f263d4c556907d1c5211a4307942a88d3188411886391d1216c21d8c7930fc63d4a13cc299207a0a3c3c98f53006a426c6d6863f047e4ce413c41078c7e0c5c310832b1c520d443f482a1053e1fac036835320ce0ec40dc844d08d211940649099020e41da3f5c3111c26361400e8b630e561a649dc43b18c0a38a483383b103720e9c3a5942f047d1fa6130831100da0d4c72d90668fc74dbc8444091977e3852007c00f1e7a426c7619076801f188400787f104c1003e11889dd0d361cac31a87931ea600d4310903d1c520a842d88f030ff61cfc847806d022e003c04d844b068a2bc2007d08f212a3d4c83f8ceb012241f420e800f09be4a4c84c47cd8b6200f23e5d443117d1e7615583412a711e4e20d907721121e4c20d957d20ed1e5e0228e2a8f27119484d4779928a00c23acc35321451c7ea44939509b91be6318960f1a9e1e4c1e2463185760ac433c82a68bdb1d648a8914d0eaa453a2b3ca030ace30922e5c21d02ea05dc32189228983585c74781d2876708744a88df32402343c9b24209843a25440eb81db26ca025c0c28045140d02ee660895e80e702ec394817700d6254410e8175010a188c3e68d770e4e277c04382bb056a5e7c48d851100d62ebc5d88bb50a5601ca05dc06b017617b40bb40bb817618bc31a821d1aee4fec104806b12a21e5c10e8081010a3aec73e8d7f0df21b0415a420980d625440428081130208740b395a3041902ee0358e99069a34cc10e81fd0412513402f806b12a202140438d771d320d2c1a680bb005a080c20c979d0e5618bc31a80eb054616c439f83b28177038415c4087843a021c05d8175069a12a631b80fa8177021c4a880bb02ee399404380bb04fe05da05dc71f010e080c260821d1aee0624035816727f636f473984a906f20a9c2e580ba8953021c26081671b7a12a41c78e7300d6254415d8f130c6112a60b3806b12a2248c25494fe8e3f1304043839306960c0a260c0870e5205dc39384c10c6e39f2321c06b12a212a602289372cad129614d8e5a87731c7c1dc8a4b094a291a1dcc4a909662ffa1b8c29b05610a262cd8da284ff0d3407d4087827604fc043834d02ca27545c04191813a0a9414485b0810f04fc09d8189077208744a882b7003600f4121808728960b02043c3b9031200f447f827f043a04ec09f82b7012a48d4708806b12a2038c00d824306e24ddc0a081911b7a256c04341918322592c35786b30b961cb21b8c21d0772062409d813f056e09fc04c809d170e00f215bc9510f3a25d213fc141027606244a881cf011e1f2c3bc82db056e07340e7813f028204ec0c483b9043a2544210827f0c8625d215bc06b056d0b6e0c482db06e11f2e09f813b03120874160923b1a7a1084a2547798f96256c1ba923d19911d0624d82a5093913061a684c08e770a74b9d41ff83f607fc6fc472f879600f20c9c19309b51c1e01d8e3c8def01fc5a046d184ca17ac78f46c791b61c1a360c5f90d0238122ebc7990f2209d437443158f220c5416f45b784d643da29cc0a50569118e34f95dc889f1b0436392b488071eec199967c87db060c36d8ba086771b6c3e1899885f7080c55380c7008a513213dc3fd0b9e0ccc24b4073802601cc20d89b9241a09ec3ec4073803600f403982fb25ee0d0415d40738c6618b4a2182fb007a0cac012801b00e625b4a2392f70cf20cf41a0882f0d321cfc3c68e6f0a710bee872920d1f260b0e3028b24855b0aec15a93290bad09ee2268e2b2e4509b618282c28493067c01840798c1200d4137823c80ef0cf49c9406d80d601b417d913080db01b485582ad1eda01541358035227e09ec897860f00f201dc3f487eb10f6208cae191352452451cab18fca80f309ec897860f055a3db489f803500da42ac0788fcb00f2447413687e910f6570c914913480f3183c03c82ad1eda44fc0788fcb0492451c8a2806d21560ab47b6826b00f239fc34291250eee1d6c5a2427b855a3db403690ab00aa09ac13d807885f701b485582ad1eda01541358079082a44bc13dc60b04f6562a156c6f700f201b485582ad04d205b488e42ad80f201acaaf827ba27e118c2278467228a44d44cf8fca80f3411c03c827b1eda106c89784fb228509ee03690ab04d60154156407984f60bec7b68079082a44ba03cc06d00f242aa17dc41904f743bc897827b2262106c7b6806d2156016c156d04713161fac41182ad0c0a451a156d51d208d) (ReplayFast.packedGroup 6 0x7fe15989571d7507be159821d1b9506b60aa8018833711bc1c2417d89f213ec007414f843a066a09ac40d23ea115c90840e7a9ea150c3a040b18cee53d47b840ab826a415c055905d029e416c05886210c1e106c20a906120b2122c073817d08fa418c2dd81ad29665e6c9dc41ad8306349c9b282091b2a2c2c2b48d3882fb04d482b80ab029e02c482e906520b6114c20d8f4701ce105482c848b009a18140358b672cae09bc819904918020c5c668926d094e238c746414f826a415c055860f245102c609a90570156013403580b1029711e471540b1826a415c20d8c1301564174026906500d6416c229841520c24164322848b2cae4a043a0847d287e418c2dd8b74815704d482b8fad0156106c7a340aba0ca4fb40389065007604d482b860f0c0a208441488450ff2417423680f11c164aec93280b120b6002481992cf182602ac3108299274a4df45a4869b060a0c441a882cb207d04d68328ec320b904561598dcd0532006c2eb8c6e82230acc4e340ef901e1dba06bc4ff001d02ae0388176811b0acc499406385660a641b382b1079a0f3c0ff81f680b3510c99480ab00b25a54a4d943f011a2c5c58a8af516321ebc2578217160a5f04979961b0ab62c3c58886f100c60f241998ab880c72c643988af5075e018c43088d90d123bf4a33408da9363044046943517bd0236055821100b22544b4a822900c61134432886910c222c44268817011a035c257811129ea586c931868307f233746ac84332f824bcc72583af0706156c6a580ef0de231dc6d089cb19420cbc0a6830d0fca14643538093022e05fc4534111821a349206bc10d1aad023643188e110d2217c40b88612d2a01ac03181810e6215b4a1b94db083e498c6b187af011a338469483af0706259424694e711b21bbc6c8408d897a15b410884af199e4f241c18ddb0f22264c72c80ef007204449b48541011a052c69140aba93650fc0358a23153a043454a932914ee2e4c055806b153a035c511410d8b125f0206bc06b12e902ae2b687310302084c4348863102e217c4708ddb035a50dc29f875f022204d202cd49b287e01ac22680ab14462a7454c892714a6261433480d726525f0453b8b930ab61624a1a8a9510d221842a08993102e4c446ed8295052e00e408680590a7502aeb4a949b287e018c22693292f824f242ad85890f5a04540558b17162a2bd45718b19162212bc10b86690e622c142128b0f0de22ae446c83331c0502ae08a93c90f221eb4b4a8063042202ac6728d651886359c6ad84af029e508c1e4837f077a0cbc7208ca6829f34b42128d530de2060433480d1042221a4430885f03de4c4446c93430e6a243c7778b830a1a100a055c211022a4f243c787910f5a5a5403180ab1aae337461e8d59095e50d406886691a4a21944308425109a4c446a593430de209c4a9b8c77196e3904650832f029a0c343f282bd02f902ae1088115030202ac6708383132650d472c886910be1e14a1b4115875e0ed461a40ab895e1cc410893c90f221eb4b4a80630156310461c8c35084a0e0ca1a8e591876218434489c081571cc40c0821101a219a4055837f077a0e0c7208ccf192210946c58cda815703440c08211022a34ac67184252846264c72c8de50a82354443480ab021a052c42f808d286d045633480d10e6206041088229022a204443081ab286a04b46678c59084a272c66d8d8b1921045633480d10e624c4445d87e511b24d0c48694370a7e1bc43798e3500b20454445814e930b526c0358a89153a586c54a8731130a1094549498580d62a645298669076a526c54e969515361ebca1f8a2300c61bc446c8861265225d6a1a8a7686bb00ec302835c92cf576c12a495f85660a9463747f38c121fca4aec1a1026502361ed808d2b110b1623b82c4893b2ad455e8abb03c22afa071c0e309391df6230863d011a2394a42877c901b0444406495b8b421212476c8ed12ed0c2611081d2820f041c184850309d6486a4a6c2131cd9252e64e8e1b187e140491149339ba64ab2498c16f24f124be035928087f70f641fd4197adfa065a349c7b70d250b462f582d104c924963c687749237237c91642c59da249ac009801505890ee6302823e86ef0ddc03f83b89207027c071844691ef0c14b2847f3807e36bc3f9954691ab0c1413348a989c65dd2405c10f28e91e5603580c8899313243ca88a88e7720a401f880a8e030acc62f46c18e023802012c0250d810f761ee958483ff07f40ff46498c921cea342c2b30d09037e2b480de881b1194560401f803e10320d8c1f30361029e03580a6818b0acc06243158f420c520f1c06503c5230e33e8e04912b012c06181bf0566314a449c21b00d62882441c60d1e1520de0b58dd4906b189c4a544e781da139a1dbc1831299065e1db8196881b00442064823856624ba3f8c2b31d3917be2f78a748fd7060c4ae41b1840606c2102c60d04091fa646194c7086218cc4c247e380d628aa3c9c5f9086a2f223a1c1e915151ba601d86948a6b060c10e8d6088d354b450a443f809e494a1d8d32901f5068e0d18afb1faa067c828428d806226b45c58c1083ab08740ea4279883253d2111c035007e3d320aec9950b4d041e1848c8c801f42243c98f532136041c83b8465001e557a083c1070f263d4c20a907d00ae42240ae8dad259e)))) (q (q (ReplayFast.packedGroup 6 0x16641628d010bce19c4a20859b2832118468b43838706106c3ea43838ab601c466240938eba024c20a8840834b16b42d4843f034a166445084df1e2d024e2c680931081069602783f10b5616b421f8383028a16642df810b2fb1024e1f893eb089a013c2d5841b0ad61f544e0888110fe21f4462888b118219c42f384770fa2069422a82f70b06066421f83830b3216fc26f80928b070fc42d585a90b0a161c26f874b1a0216620d2c5ab0b5206943ad858689971a9c08b84ca89eb222c3f7442d8136026421644bb8b5e16b42d48533116622dc43d8875138d0fc62c983f10976210427c856a8993132442043f187e2210425dc4bb116a1d74264c47d2ac10fc625d85930ce2180445a875d0b56010c264859909ea0fc4437926d133e179c23d89de89eb13242cc84590bce151471985f1272e181c42744c9808616ac6f788712b02113426485e72b0e213a25dc5930ce21f4427a84bb108211bc2c188c510ea32a225dc8b50eba1f4427a86710b26183c026926b2452113425d85e689eb164c27a856a916b164c33888b50fa215ac27a89d51e62231a45ac5930ce222d413b8840916b22d42cc82c50bce16bc4ed48b58ad6138c6f788a1116a27862d685a90a65277e2a28d0493b7322c798888e93ab11d42c1442d9cba10b474f49c7abe610024e0c5af0b5a36a24cfc4590fdd0a1e2328c4a832f0a1c0cb864d0bd217c40aa8eac93330214040890b1b710b2e712876905952656af282a108ad264e3aa84f513d9263e49386e48da31b4431843e1843a01ac09d83e0931706241c781d68807085c2014985a82613324b8c0110036389a4b2c2172f1d255e10e806b099a020404280c7029d0ece6f98187076524ce035944313b5229e70488a68fcb1e449e4435b82ae08740f7835b26111d9e46c811a81e71ca430784150836526c499855b0b361db42c784770ec21d9c0c1850d0fca360c4ab86d712de2f241e486ed01e52536a7d8d5e9033288c58284ad16251c7644992ec89d31eec40c894c81e709c417a86d700fe58d435e832b1a5e00c427488bf26ca26ec5ad80f3097a1c744b2897125ca25d65fd8c6692e34e8c5a18c03095a116a4b2cc1b17a623cca2994c52d951c765258a4925ca293a274c03100fe0cac7748e91055613a438e88499c9a290a38ec71d109124ce3948415293624cc179895f8196255e34b8926926752243949395124e0bd44868148924f032c48ac7c502212436a6e88be91ff0d7c44644678c0a50bc11d41a3834600c2083c467020e423400744e98062084c1088a4288cf041c646800f09d2422a232c46508ce11cc87444659f8211947de42b38566373a47dc2b31e3d1b4615986d0856f0acc15b40918566024238fc2b30e3d23861598dd291b30acc6d2468d85661a32192c2b3064922f6159895685f70acc17d448185661202248c2b3092103f615980fc914f0acc626488d8566263a441c2b319050406159810081430acc05040d985660362431c2b31bf5214e1598d9a832b0acc0ca4843856639da41bc2b3145d18961598624905f0acc54647fb85662f3a292c2b30a491fde1598b988fcb0acc74247cd856622f23d7c2b31bad031e15980c685fb0acc17e41b1856606c23d6c2b311051e8e1598e50840b0acc102444985661122090c2b3024106f615981bc8ecb0acc70a41b9856606e23afc2b3190d1d061598edc8e630acc5ec4703856637e237fc2b31d491bbe1598eba8dd70acc3b246c185663922354c2b313c11a2615989ee898f0acc263464d856625c2322c2b316c518561598afe8beb0acc57745b585662aaa2d8c2b3152115b61598a188a830acc48a453f8566214a29dc2b311fd1436159884289ff0acc41744dd85661fea257c2b30f45017e159805e88e30acc2da4457856616c2215c2b309b910a61598470881b0acc21543eb856610a208cc2b302310f2615983ea841b0acc10643bd854243121dac2b31c450ebe1598e3a87070bbc446437fad2a16821b3d55f23b509d62bc821526f64c3408940d78a02035a0fbc1f7011e12a20fbc36705820e0c3e7837f13f609d40fb82a128921854996977c86ff089c3e7815527220d143cd837f1aed07de15982270f9e0b041a289fb04ea0a84a248a4503ed0e0e1b386ff12a20e0c04389f31dc90e0e1b3895113e60e8a1bfc2b31cbe22f21b3c8fb0951096e12d82b086870acc10e8aab029d0c4e018810997ae0422186c2b30f990aa63cc8b9482a719e435486330c5a383c1db40ff8566374cb9940a785660ac414d823300d605ac0b282bb041a029c2d88e650c99029e159806b05760ac414d816b02ca029c14c816d02a60aa407f87b117fa17ec242845f175503fe15982a9069e273c38181652a361fdc0b589570c664e9407f932d14290aa61598415106d064615983cb05e212940c8816b2bde04046fe8d3c83230acc17883cb01fa03ea0a9c2b3023a0b9c18a82a90e56064408a8a2f0b6222f40a983131c390646154829d0321054e159872b05ce16c445e873d05660b9c08e83150d8222f4731815285530b9c08e831502d60aa4186432f9e8609ac7e1430d85ce0c341e9834e85530acc18982a912ae4f8c14d895f0d321dea0c8c2b305ce08cc158819106860f440358ce91cca0ad2186c6eb0d821a5c5be42cb85663a143b18e24852f0acc97b96730be9) (ReplayFast.packedGroup 6 0xa0c2d244558d42010c9bc426184c21b046a385b2885b1c8c3af8004884f48443ab9212881f09a487242958f060a52203c227069a2e6a200c0d312c90ffe0f888ae87e3298c6738d130a5634721f6c047020a5784b3883d7812a14ea0eec4d9260607721e3c1411c2217ba18fc22702aa57ea17ec63d07b608ec23386c310410bbe17282de84af186412b42dd98425cf45f242d392a2313a167d66117c10a261eb83d923610a16954865b221e1d548854283a7ba168212ec5ed177507964a882a91b81071e7cc87551f2d04d609a845c830b245437240eb813253aa02ec0eb02ee37a44b4805d0c3a1f1417e89bb0c1a060c0428081005a056601282b080bb25a402e40eb81d6128c75389411b12186a075c3ed12d2060c30686d700ba5224240861d05de4f143858183007a1e6420c808102d22d6c6d08ec119a60c9202ec7c50306215c1e440158d5e01741ce8763073e1da41cb95ad05c20b74011801d02b200540dc80eb111a3a62075c2a301d6347a092c29b0509005602e83972b5a1abc1cf876d05c2005400e823503a90176357805d0dbe049417081852b5a08746f9828903ad03ae33b80ea824b06249bb805d0dbe178410e93e31a7a049202ec1bf00ba1d3c29181c9170206fc35781e50f8a01740e386e7046a19cc3b083c92c6a1d3c12d825d05c60eec6da852305620a9c14182cf005a020401e42cf83920214b95425d802a00740a7425b863a189c132801d0c89071e1e395ad03b5017635781e50f8a01741e381c72aa60ba416941c780ba07943e283c72b5a4e6435782352912249412e81bf0dce0ba412d832680bb1abc11a81e50ce61f140df8761038e58d437383c907e20c7c16787af0b6a00f402e804500590fc62cd803d008a595c69a425d837e08843e4963507a907960df96351e2907660ec82b4837f1b4c36c81bf04ba07921c1c9510ce507960df87630f861b6c0f2425d97e2076614782450d01070e14e96fc837f021c39481bf124606fc39481830da61b643e181c300d604fc0ec876107921a045a641d9843a36d40c187c30eea1c7c29a81d90e723a3c12e82b083871ca40c186d90f321e8437d9489038606dc09d813f056e334c19187fa837f1ca40c18383037e06cc6da803d00be090c15843838c6e01ca191c16502c600f2169c141043a0e7ca4493991bba009c9cd85b511f601144888061064d09de59a8bed17ee2f6c1008bf2849705944bc4229878e1dba000c00124dd07ee000953683e71da43b183c883cb10a408841a5a7f63a5a0d0cb2d17520c8c19681f7174905c625b868e823f05c40aa804510a5024e0aa81ee80cf30fc64e894b01ae4242024c2d3075500e649b84cc802f05940b5870080170f2c04740058c1a15b42fc40018ad6000400284fb001500164208001002e0fc42d685a92ae6184402687d109ee14cc459926b245249b422686710fde179a000c84f000a005c000803903e206fc02482291082005c04d83f12ae64fac3e8889911e20a32024c01703ea07cc035889480730014000801712a200e402481b30d52242a024c00512a2005c02580390c460004024884107e2105c3e88cad0349012626480168073005c1f880950136025c69e853f247a52340249573085a3aac01c8e70809316ac2d685a90aa617246b4400180021632002c005109e019c024816902d600f2033c01712a2047c0258001012a00b4033858c8093005c035804903f6025c44a404987e21ab429f938a800b010c0028598801716b42d4935b1da500162d685a909c214cc2d585ad116622dc44f88750126130a000c0050016005c420856b0ce2180c00085e708f61f4427984ba800b19c4002800b108200042f384b9002d0016005800507e221042b585990faa180c00086ad1382179c43d886f11fa590c237884f04961f42000c5af0b5a180c22c899f084e49b4200886f0001002e20d8017009a0fc430887d51382495c914887f0ce2113427a85e6800b15ac00284df09ca213c0f284cb0341001600288410016228c44583f1002e55cc3e886110b5e48a4024867083cb228c4458005002e0fc42d788412ae6184433887d124520126aba85e6801716bc2d585ad098a130c00585d9080e220445b89e0800b16bc2d585ad0ad613840f284c50986001402441e58b5e16b4450887d0fb621d41ff84010ba257ca0d0c01707e216fc3e882ef2de9024e2ea83ee8093002c2ea8dc3080100e693084ca802f1d74338827701261d74420884f0072005c3ae87d1034201241f885af0b560e0c20781e51611103e3ae87d1034216b4212845515f90e0e0d085a908aa2c02024c3f10c2216bc2d585ad0b520fd40248b0b12922c8458e842f081e5302024c7d107e218442d785ad2f36526c721859909d62c142128b0e802f005c22684770bce2304447882b27da19c200bc3f10c22213c92b8015002e01242b5889b0b321ab41628cd92b2e179c63483830b1634044648e42870716bc2d48cfb08c219c201cc3f1109e00e41c19257002a01242b5889b0b321474acb438387e218442d785ab0b5a16a423b85910b2e0fd45048d391ad222642e184d118d100e61c181990eba213c01c87d103b60e4c22a84750eba19c424293ed0bf620a4acc85c488eb16bc2d685a917e62fac2128bee88ab11d433843838ad6213c3ae83f10b5616a41c187d11136)) (q (ReplayFast.packedGroup 6 0x19c0678933033201ac15882bb01d21a1c099804301ea04dc5fd906c826f39ac1f440f5a10e424c84b8699129a16ec50589f92cb203d2021c6bd206240e481a8b1f0d42010c3ef41338d0e1af42e68933033201ac2828133100e4d6494f88f9050a475c8e491db225a1a644f685bb141627e43a980f4824b03bc0358951014e087408081d5130235e44998199024a003c09d81ef018e16d4226802d021604fc0a58067026e0ac48e580e917f504fe20d847e82770494077806b12a2087408080a7130207546bc8027139604e610181670c861b4417f4125841203bc0358951014e087408081d5130235e44e581390406190c49b82970c6103be10e89cb02ee06940358951014e087408081d513c602644c0944d1af218c2053c21d0202272c03580850a3a51340bb8347014e009c662804d25ee18c40e185fb24e22852053c0850a3a05dc10e834711924d9400989cb014e540c0e981a5289a01ac15d86310d32229a053c08502ee0d1c28e821d11924d94a2680130202272c03581d125ee03bc4a882b1057618c40538aa505020582053c28b014e312418040ef85620aec3188679024a1f1414580ef0dfe3452080c95112e102d600b806b073e08a43e28969127e52246ee81db06de18c2053c2e511f617c426040838c822d6203dcfa1244a0b0c8794017827604fc191801700f62e0421082b1071e14d203dc14102760c8c00b8101027e087405a820d0842029c1d1807b032a072c0e7864d126606640db81bf0dca14e45d7910122f642ec8bc8fd9172e020c2b8835c837f04ec191813f043a02d4106842100d607aa0dbc14102760c8c00b8101027e087405a820d0842029c1d1807b032a01ac15a81b58c6e24e20cad4e325d50406191821d027604fc05a820d0842005c30d40b5802e04fc10e8951036a260405a853507aa1e44080825925d504060538141036a02d404786e5002e06dc49c825c816b062c0da81b7014e005c0a08933250a0684265914c814f005c1918141027604fc10e806b1b6a0ac415d84210cf208343fd81b50eee06fc4934017802e0f2c053834d0646050405a87fb020213b205ac01702820f2c1e980a7069a04ec09f8951084202d43fe4101a72a249a05acde72956177c2c540a7802e0f4c1a0834d079605b41918141027604fc096821d0dca029c0fe84210d8202d416d8539165a17544d58ba7017a1d6205ac1fd054a0b7c24040a7802e0d340a086e507a60d04191813b1266087420687b10ff6062c05384b90542132c29c84c7244614845ac40a7881a062c19187fb0282005c1a686e502da24cc2658539139a2cb200bc141027604fc035895105620aec210824b0cf2005c05a80a6802f04ec09f82b1084204041918017037e13b200bc323043a04ec09f82b108421ec40a081f7081a062c3fd801702020a3c4999285032a284c26591a91fca4cec8824195828204ec09f82b1084201ac15d8679014f029c318407b836a072c0e78141043a01ec1e381948c3714d415846118dca14e426591aa8c0717c4754875e8bf310f42ce40ef8f8a03ba116c12500fe032440788db0e7a528475387c512a211ec286832505620a0411642d38cee0b4a12dc79104b5170e0a08072872f181495442a98f1e0aa207fc10501fd0bee03582fa824b0e5c2e1409d813a04922f6c6970c9102860fe80a0803f007400f405f80fe017a0d8c6b1036117ae4a887928bcf08d4421403380662dea0c7c18f12511206441820c8307060c36342fb83ea0bea192c60d0901090e4a8824285ab060c16a41f18d620c92080c16b020102860f880a086c70eac1d3836305fd0de617f8a2c84cb08c42f582650be21abc74d426194e609821b2c95109ee02141b283788bb313d451f45d580da538400745d189ee4d7a2e4c07f147a2e342568b7912c61fa416345c58f9232aca5187708b87326c03f8015128116fe03f883f1282005464d44a79e52129a2d9ca81150d16be0ed8e3889f7076c3bc44678c12181490a422985761f241ce9489272a076c6ee8229054d0ade08280c8836713ac27d8466817302e46dc821d03661f1c15b45a7982e2ca42d345ad8426085c50f45ab8e1e00022d4cf0107811666538853114dd058631681608b2f3c9c27545939c1a321483a84fd23bd163632282fe8b171a5c0024587808600ec7f6458591b23682274c6ed09d1160e3a48a8e8af754ac051820c8ad708143964567952e3862081c86910be5b2a02fc6790cee5ae2008c01b0022040c082967100bd154e29b8e308a9f2f9403f8a428a7f1ed42a78dd88a732c1c5d7453580d614e2299c08f1cf9148e2188c468a0f0cc4b3040c580d6031203cc6090e2a550403c44f7810202146ae44f5815a00c2279c89312862bda275cd451eea13ac20d915689d70f9c61983e71ef5138631082310f5a263a0e0c1b50382083226fc37b06022ee21e4c3c906c617d2268cd37171e15ec5bf44cb8ace281460544758a0e299c23a403980d6106c4a8860f2a9e00e402692812e2250ec01e8095068e0cf497b86308073050401c44c98d8a488a0a5c04d029513168cc8755232d130e49e9281194912ee007817d0d4512e6360818b0c4911d651e8a7b065a29aa239cfb120da11cc843446788ce4132237c41b0079119e6a28f4508ce106c82544679d86414a230c06b1e111176110898a8507) (q (ReplayFast.packedGroup 6 0x4e460a8c0d021a00c44998c210a5601ac526808f184e1bc447488cf119622c445d811f17ea060c2c88c1d030e166c6144187897e14ac2b881e68307023c61389331842005c6068139182a11740e18bd50316078460e411f827230540478c270de201ac52689331842086400b8c0d089a075c614811f0e364e640e181db06564e340c39654821b30340358a4d027230540cc810d17ea075410f8c2103be08a4614811f126a060c13a8c1d06f6274c5ea421f80d629340868bf503320894a569329185206645f2821f192a50d2086c10d1852526c114cc0d03ae077e09c8c15184214ac0cc8be505ba077c126410d821a30841258229184d092e9bd88d710d650d45f28139182a3034295806b149a07cc0474229827230546068c210afe01ac52682110de21b14976410d981a04e460a932917ca50d4434885f2806043460e41fd976e0e640f98030827304e40f5c933184104e609c80fb03af26ec5db4139985204e42b88c0c82733034614813903d600c40fe8c270a62075a0fecc29027216e40ab806b080e14a45f2821f0a2250520ebcbb7065601ac52689911dce3df446b8bd510d65adca1a8bc717ca101c0eb8c2683d700c46148c0d03fa2f942038c270a6213ac1a38bb6827301ac526821902720cac0f58be5069a0d046138bc72cf63032101c5710aba30a4a2e8c1c83fb15e40f541f393222edc7be838d17a907aeadc81eb182a14ac60641ebab7207ac6138531181907ae2dc86fd00d6531c288891c83bf2f945db969f043e077c19589510ba1077eb528bc7065a2d0208fcc290b7216946e4811f184e5e845db411f802e08640768221176e0d1c1cc8df3023e2f1cb3d81d786622d020eac4f517e9074e2ec8baa81fb0a840e980630f4e0e8415d83690d3203f4431834e83a70c440ef899526f9072603181c90c1223bc01f81d31042209c42288df03aa07cc0eb913d18a257940f5920683e73f1c62895e5201607ae386846283af018c0eb82b926fa1a1c18890f9070e1eaa0ebc28f267643e418881df13290756b289653060a0d44af7937d074a1c9415086ea83a723bc41493591042211493481d303aa444c807863f26e222941a8828f061e4df447b913a83ab23bc412929f104e237c281875524be1b2c4f685db0e1a489caf28fc683a74044908850312b907260ea8697039213fc22b8319069d07260ea86990d2e1e640e981c9222d074e306856d0e5207cc37141c98d2e18840f183172026119c90a81d3038207244719269114a0a3c996944683a7022c01d800f03a64df4a238aad0622014c8f2806d07b2202a0eac2cb222e0b2c90a90130572074e147933a839307041e589510f321e3c0e4816b134d07263a5878d0ba6183c3fa41bfaafa47220dbc013004605140db8baf037e02643bc41bf86e616bc20889ad0702465a0dbc013004605141ef8bae828f2c0c2d3815c8263156c09881b7037e0e740a39419167a157c59f41bf837e2ce20e1c017295106fe09881b72832156c2b78565171201ac22694411366062c00b821d1ade075c04d8bf1255a268c15d83e10a3a1f143d141b7836e04c4268806b0ab651a415d41b7954213420a3c2210316005c0eb4131889a04c455b8ab90b022e0a098c131028e15f4a4e8b7e828f04c4a4e8abe826311347714113a86a5a4ca1c40218ab62cfc0988021028e2cd42c787e3022602a459f8147166a12dc3a28b41085e360c20a93be82272d1459c8b3f028e2cd4018821500d628ac25b8745168210bc6c183f908122cec295850f119e233446b88b1102621ac28b8113286a2cbc5988b3311ba2cb20a3c4b309621bdc5154021826200c459f855b00422ccca0a891d06fa0decb2781a11662163c77a833b028d00860db80211659060e3d9874329dd008659c8031167e2d149bd88cd1026232c42a88cf116201ac515821512a6089c010812d03060dec1c68b310e6619bca37900727be0af45a184fd09e24e446a48b2f128e2cea0c1c347014a023c0c14021868e08542ad802116620e3451a80a503072d0c5a086c50a621c5a098c7e30b4200c459f855b03862d0499f88d710d607241bd81bf1666276409881a116621cf49a48de11656051c72082cd122e060a0e4c215284206dc59941c39672167c2d08b3f0ab606fc59981c3282a4e9c29886370b91070e599803106f60df45968b310e7a37845a185312b720cac0a382b12c260a6433d41bf8b4206de4dd8b2c832b10545ad414180d605ac0b28822827f123c0fd413b8fd607446df4139802e08740ab8174826f24cc5f1413385ce047418a85e6824b13148cd410198da193a07ac1c912ad03be0778027014e03d41cc8027014e03bc07a83931d32087403589cb05620aec33c81010d321fda080c06b0576029c4a88db9056219e410e80ef0202230c17f86371d961a64002410193964fea07ac21d183205d44e5893312a207242e5830305f202e4176859c81df009c053821d139601ac4dd839f0b360ac415d895703920becb2b86790f8a059c9bb87f72ea9010e10e8c191d3201ac1cc85cb0df1009e077806b12a2087408080a7130207546bc80271396049435e813901de01ac4a880a7043a04040ea80c7027e087408080a700d625440ea85b5005a042c0ba80ef018e11340f789812c460d2c195812500e202a449f8d79004e052c2fd86bd0b9a) (ReplayFast.packedGroup 6 0x10d4292407b9bd2510c21f819500f5055605e944305560f2c3e9834706820d34113937d0d2e04446f4952d00f714e445f807a824702f41e5801702464d941844123802e02f41138951126e05ca05ec2ab079601ac4a8816d02ce020404280bd03de0d0c4ab814f041200b43a3847b00be106424d41218a72407a05ec06b02be1e740b683cb068e0d0409082ab288600c45d780bd176a14c433a4121868e0d345dc40ff9d0e084c6cb40c797be303c1998b38808725440b04019963631b475440158762006402281d7002a106c03580fb2cae0324110808d13fa1e5c06382b504865c940aa815701c24fec0218b5880330054035841b1fae106400c802301fe1dec09040ff80d6106c00a8fd708d6106400c80230a960ad477b89a308ae038200cc0ff00310486794844681ff106c00a846b1fae17c4b0c8b7d12a2020409080731f9e03fc134828727f60b444f985a481ff106c00a802108d5006620d81d70b0e00547eb806b12a200649fd828701fe1c3431a862f13ba4e943b2864b0c8e3f3c214826902f608ec4138851010a0ce4652883c81ff005420d87d903ae1dec2358fd72c322544042812112063f3c29d826908e62d0c57495350e2a472c8d78821061621ec50791c28033106c0eb8587002a11ac7eb80ff0c42512ca7a83ad077a00643bd8f25088e110c3fa88d90a6e15142398977101a181c8e14019a896018420d846b12a20d1472381550032169207fc2c1002a106c2358fd712a21decb0c80ff0243021448182b281ff1dec20d8015050e1f644a88fcf04d22d0c38a89590c1a1fd2071cfc7070e44f200ac06b03aa038c20c806b0242048c00a815d29ea20ea00acf250c3a1834b7193b90ef601ac4a88155064e362474a816d05964f9c00a8325006203fc4a2415d81c6183403589510832048c3bd8c2f0d7a106c038815d038626e457385b303c20cc43db86f30e3224144758ec71aea08640ef41e19a3a24ec67f41df99ee141c67f41c396d62db4519893b16cd05760f38a688243038c306841912a20484091877b185e0fc2091c1df01c6106c36d85c30b4a0574abe91c68243038c09080cb0e5213ac0e18b4a8243106c8e280e30c1a106409090830a0213bc90592030922390c35685a50e521ea410e81228243106c8e280e305ea13ac0e1955e81c7106403580710242078400b803101c613ac0e18b6b16da28cc71f8b691dc64024be589bd0cc226bc5b340e38242077c042841900d607ac0408121002e00c40ef813d010a106403589510b0a038c0f68a7d15065f2c54241ed8242058c0b4895103be368445e8085083204f42c280e3083657b400b803103c201c410881ed1a3633ec4bd97ad1a3a332c31a8e731b7a1f3c32881f883db14ac29881ed2c1a34443d48d2083db33dc3d48cfe83d704f44a880711a0e342453f893b010233d42c280e283cf326464b893b192504860ef882d00d60aec74c81df06060bfc1e783cd02420c7c181838d05fe3a0c32285e31811078641681df883201ac03881e118c253d46318c6514ae30b433481de83c301ac0388c6318ca24ec52b41df81a2200a0e1c1c303af01ac0eac419094d070e0e18085083647144a8840f1b9a18849fd944b2222078c049828f056e253c806886f24d2229490641c380c2103a0c9c4790935062e4008868830f1f94a6e40df85ce037a0c1caad0161057e47094ea828b005c2664139802e532208fc7dd0cbd038601e8081010a07dc4a893fb0c5e18d431b8f372d2a03847398dbd194a0a9c796815103ea3a646d3808f00463c2400c8dc506ca0ea44a88dbf0ab6021c51f8bb52c1a2eb2070c62f007a07dc4a880e11b4e315436e40e18c6e01cc31a862f007a07dc9fd8951023e008c07088c3004a5c6431889890d56089c04783650751047e31b80730c5e00f4040808512a200b408f89dd13120b641d48532823f19f43d64073802e01ca086c20d095e064a062c0c522f605b4912841b23be043425d90f715da01b2062c0c50102003c20c841b244a164c2e691df15d2363c35189f504d2042c036921f21ee1ae40209384818b106c8ef80c52af9030e00b816902c6011c03585b50185031622680c50fe904364a8816702da05bc0408085244a106c8ef859309763b4c036886f10f6106408691ef0b6a283c0168129243d043620d85cd0fea477c4a7887910564ac481040df823a005c0a2408783d60434606806b149a04e460a85b9043214ac25a811f18525aac46588d7117621ac06f8031010e2f541a48997183a2f942c881fd0305021e06f8031181a01ac526821902723054295811f18525aac46588bb119e22c408685b90a2212d40438c270de2061c60e8591284d037e606806b149a086409c8c150a56047c61496ab11ae21ac08685b90a2212d44c880df286a30745f2842f0cde2f540f98720823f01ac08685b90a2212d409c811f0062037c60e858f085e533c1b58df70d5a279a06fcc0d0ae601ac08685b90a22293425684b30272305429582190302037c61381f7178e05341f2815f115a232c9dd40df830204e460a84bf0ae614ac4fb86f103c2144c46788cb07f222c498888bb29ea145429e80df173e07b44878294823f01ac08685b90a2212d409c8c15181a14ac10e820328ba1ff42cd8c1d01d212fc30a9216821b01ac15d810d0062047c1cc8bb6823f))))) (q (q (q (ReplayFast.packedGroup 6 0x471c0bf915302b22dbc8e1881b07ba285c443861300a62354867417f839e181411f882711be3a8c17883cb074a47143a582030d9219a43db85aa82b3093c8c080af20da00ec302823f104a4a7cad091c7039e00c441487f906ae02a40ac81ab041e0844383844d1fae15142d1859f0ed649e20acc03b0c0a08fc412929f26761a84054863f102a23ac0ac874b02fe1964226955d1fad05fe334925882b3181411f882711be080c0f086c8815f181431f803b01164cec0a8828f015e46044778825253e56848e3882124da02a40ac912702bb1b3cb9691b71fae154a0acc8ef105620a4410812d0d7a0af40ac889112d50566422810f24ea0c1435087e110360944029861304ce433a0a8d35d238502be4778825253e209c42e86050eae02bc0cf86572f8a0e2a09ec0a9027a12242358bf8827b3094195855b123a2fa41e5807b010e4cfc467890118220cac047834118562f2c29889a4825f0d7c63540ff92a203a40ff8f3681e735040bd91cb09fa41b2070cf791e9a092479f40cda1823ef4874902721c6361c87540cb83b6068a063cf391e961e147a840bd993e0cb466b405da0d24b548124005800a02d42374005800a031c06589bb12bd0016063800500d602d406680bd01c204f4079805d057503ce4a886d7016a183431093b90f1a39a414c803d179202042c240e1818e257c06640bd800a0bdc06687690ec6143406380bd1e49033606380cb92a207d2063c0b50c5e18dc393872300d60ad4070829d0ad500164a880b50c1a05dc040841b000a18bc31b87270e4601cc00a80c727f65b9c4fd842d085611fc39f837e818f02d40bb80050c6e005431780850832020474c806b12a23c1411381750dde0544b1c80c70bda03843fe40c7840a0f12002c0b502ee021420c841b01023a6403589510c1a07d4a5680c701e6032c34c86970c5a4e0442b856d000a06149d284ff137605644cc802d2502069c6f88ef11d522fb45aa818f019a06cc2cf9158819701ac4a881f51a7e032a079c0b502ee020420d8419010a031c035895103ea3a6430680f32dc6032c153878a81e702d40bb80810836106404280c712a207d474c8697030a0a9c4dd82b0818f01ac4a881f5295a02d474c860d0c4220249dc92f72dce13846e6804104ca02c40ae878d03de0c7c33d847104b65d5445f84eb0b0626e4063892104f621242f581f2816b1ca405a806b16fa393ca4f40b5816a25440fe40b584120cf417a82f300f625444b780f3043a069415880b50b360c9405389571186188a079c2090dae25444b782e905e601ec306862d288605840f380ff0b7e0b540eb80f31de103fe394862d04121b5c19e806b12a20584238870b05e6079c2ad944305ea01ec195860d0d7a03fc0c08cf114f62be4659817f025e167c6668201096602b466b80d3274636da097c07b0d7a1834195872904120bcc17a86d700d625440b0862d067a11c438580ff03022be4659817f19c6510c27981e70ab618ec3a58687089a163c0798cef0e6a4e8c097418180d601eca2186bd0c1a0cac394820905e60bd436b895102c218b419e84710e1603fc27986ed03ce156c31d874b0416086c2cf844d0fd203cc0c0871d1416084a0c0c68715ee32c46768cdf03021cd4479812f815604bc10f8c7d234903ceab980f2843f50cc3d58858843713cc23886ed0ab625442c782010b9e084c57b8ccb19aa32c405680d302fe23cc6db42138f721c649de85c0841729dc38e8a7881ff11c437681e70ab6510c035895101fe163c100820b09d2040c4498d9684170ff448e8b271a3a2abc5b8894313ae1a42100c43b18d103fe376855b288601ac4a8859f0fd203fc10b8103041621a4469881710be08049eb8b27198635f45b894731e0e5142105d2e316e20f02100c81710be082c6af8b27198635f410093d284171f0448e94f7129a12b45868cb50416080627296ca8207102c4838e6c81ff1bb407f810309d2288c51382011435040e5148a9b155e29c455480ab282e139408140ffab7203fc55740a399a622f41f580a30651083610b821b14950826394862d12a252ac0ae42038c0a212a0fec72903eb18347658c4902ba18e20f9c1f303ea2c9c2ae8b2283eb0ccc24e41f3a75215a42b9849883db192c34c84ff063a180a0f5d23f1f2d079ea44847083c319a434941dfa832526c06441d7872a08b20eac57712a9071e00b83b2838701ac508414f802e053a0dbc017123d064e00b843e82f705f46a04141802e05020bcc4f7056505ce03d82b082bb1a642c541558bea574c01194e90c610526b4a856282474bcc1584111838e3e5207ac151025502f634b811080f70aac3e9834706820d3403580bd00f603d406489fd1b46005c28e825f2ac21a5c08887a30b9a2d7c5d740f581ea01ec72280f5002e0d1c03d944307961f4c1a6869702223abc2358baa81eb01ec1e580f500f602f4a2183cb0fa60d1c1a682270d2e0444757952d117e052203dc0bd05560f2c3e9834706820d34113832b024601ec0a0806b2876097c49e94430d2e04446f48bb902f2055420a847d03265c44a9681b70f46041c148415580d624f44a8815d0fd21e8c0aa415d80d650ec23441558be62eba03dc123017a510c15583cb0fa60d1c1a0834d12a20554996937d0c5a18cc34b81111bd201ec20e848909064efc209897f19f2) (ReplayFast.packedGroup 6 0x40dc843933b1f61022e04589850391022e233822305ca08fcb12808b104220a4412926926b24a7c071810f257a483480688a5222104be03f8adf053e00e40dc80fc81bf0a3c03f80af0d0e23bc414882526b24a7c95e810b021e037c07183110c8a0bbc076c28f048a4d940a940e381c644f41cb90f881bf00e45d740af9eca5894af8814b1f15014e00280528117088c90a8f99222e4794809806d01160f6402b969927d9026634b86990791012e7a6826b204d0036025800d007901e6559914a80ab3acc8b440539f3209bc8b5404b88360002006c1730ff9002605282b08007050401e4001a39200348a98003220e002402a8053219e09a400291cb0c12000402585db0d421a7c89391c313d6209494f80790eae04bc8c04079813219742268c6b03ba0d7c139830280a7018c04789a0809700148e5800d22a60024386804b16a607dc029404b8006441c04c800d22a600148e586090eae1d548c091c700c60744867964d238a3dfc03c8d9f01e603b4afb400180aa021c8e48005239600348a980090e1a000c8838ea31fda161c9f68821108a012c3ab87510e9a194c8c08063219e09a40579543000246dc2fd835106be449c1838e52800318241ed82fd103a185c00040af800a472c9f6882124da000c8838ea30d421a74893800106be199c2fd8c8b236d012e8e4800523963fb49f6882711be161c004870d0c122ddcbab85db0d361a848e19433224e04a402584da80ab18dc004400d801218dc13f8009800a472c001910723920024038806b001a471402a91530d1224cc05780fb08320f2c2e280e723021d5c0438c2514a224ec60240af81be00248e28933083202bca6f8b5881bf00148e5800d238a01548a9833d015f037c00486970006441c34c8005239600348e2805522a6045486786870d1247243048419015e46bc31d873107b2016c30c8509080a221443f87db10564a7c40f93ed0d7e3fb432a844d0119037e00486970006441c34c8005239600348e2805522a60454867806b0d1247243048bb9067a10648d783d900b61864057863b0e62142420288850fb620ac40f93ed0d421a7c7f69127238603ac046915b2e5902be11993e302f20a2a02ac003220e1c541348bb91a5e433a006cb43000a472c0a8800900d6472400291cb0006441c344800d23021d5c5a28de90b8a0aea006c003220e1a2478891c5000a472c304819107961294a74906d01e603ec1598daf0e76551c27f91c3021e1ac475e9126801300148e586091efe00d400685e90c26187c3109751219e2ef4004828f093d012e7eb854508d500367bf91c9001a1a5c34c804b00aa0b0c86740558006441c6978b2c80973dfc001910704de2ef408a9152801b3dfc00191070c72178479790cf000a31ec8e540098006441c2a195d909063f5c59a4003a392012c00680091efe037c8c080af020a015431f86050eae0564934827d0006022411f8827104a217494f838911ca0664226945682b31d5c42d88e3071223940cc844d056d02be02580ae81bf012c06f80af815e3fb206fc0091efe0fb40064009801a012c31f8605006a037c7f6815922a609bc11d8821105249a43f6827d001202240ae91812b5257820aec04b006a18140ac915304de08ec410926926c646dc31f827d0012003406f8fed000a454c01a860504de08ec412929f104e21748e5875711ca0e24226819902ba26720acc00d01be05047f640df809602be123954a801b41b401f804b0c7e181411f8821105249a49ac827d001a0014079956a80970d440ac800501be454c02580af23861ae4ab2812902fe09bc1348f7f219e0c7420c94dd270905fe18291cb20da23bc413885122a60cdc8e581518302454a057d1cb26ba41b2025c0052396037c8a9815906a218fc3028ea3023a012ca70956505c60bac5b7869b23020d543ab805313d62d4c4108825253e02bc32b405384de09a47bf93fb219d012e0ac811d00a63fb402580df22a608d40a8826f04d23dfc867806102d20c6c2da802c82a30c1400291cb01be454c4f5882710a2471438a833681bf05640298fed02a2012c06f4151800a472c0ac835120da23bc0a8833d238a4cbc39d91c282a355940a84159800a449c0bf906d007e181411f8825253e209c46f80531fda0d4c8c0835906a218fc75191cb0d42497c8e381d102b2454c1e583a70e962714226879482b30cac17f83a102b20ea20bfc0531fda0d4c8c0817f006a0fb47bf417f80a63fb41a9918103960d440bf83a707421d2c17882f722a6472c3508b7703031c548e2417f80a63fb41a99181039600c4025812d06b218fc3028ea30796454c11f8821104e49b446f800523961a840ac91c52652264c38a91c7035e1b34a06881109c646dc45d85a52d96113471841598c0a08fc410874b0736080c5bb896b015f20740bf405380a6015600291ca80a70d4430280af20da014c893811d02b20b9c18a82e129c21adc18890cf02da3dfc5de805504a60a3c27f82b502bb03b4967415980a6449c057906d007602a41a8863f0c0a3a8c8a9823f267620844138825051e49b446f929f2b42471c0ac918106aa1d5c32b866902fe5d5c0ae91c282ff1c44389800082b3047417582e129c21acc73492ea80a702bc836808b00760d4431f8605049e0d64350823f26764604410882510560a3c422929f2b42)) (q (ReplayFast.packedGroup 6 0x1804027823916a620942ed929f11ca1134bee40ab806a3fb4005800d202218047ef900d0472209c41288df253e22a4805819305ce3f1c4c9900f058a3914800844d169d0226807850303364042041c86d2ca901de74c835a80c32dfc5b984ad146d016e1bd928505520dd201fd32d26c900be017800f20f213f48f5400f89ca138c007402fa0f647b427891e6800f001c033806b005e05f420c8bc10c424feca25807700b60d14030896d007e0052017c4191cae00bc02dc06700c218844b693fb289616f4476869910c500be035897700ce0054017902b00c218844b693fb289601dc1a2803f96fa53d407983f30b122982017c01521ae4764030862112da4fec03b85bd068a2d645be858925f1001e120826b0156165c2c9815b015e001c007803f005e106402d95eb0771016e8da897700ce0904622958d0a124dfc4768088805f003c01f806b23b2164c4bb80670d0e1a5c34c85b101e6106431b81610c7600bc02d8cbf09be0ee4296882110f6311202dcec10566129488787ab089a599c3fa402f92ee003c01f859300ce1b3c8e084530d29001e120826b015e056c2c9897700ce173402d9071000e03cc01786970d3216c4343806b02c218ec02e8cbd02de059c0408085021a129481a87ab089a11b4b338fae80bb1d5c101402f8d2e1a642d8815b005e37d420c88e10c6e18b4319807b1262188c0b78081021a00b41b881290052020c1038300800f41c42c980670b9a0054226805d1bea106423d906901e641ac24580cd24b6001a02ec59320e201ac4bb806707722084413882510f6237c94f80cd20d61b3c82086a12b6e32fc3ab86c90a5a106402e40cd802a1134035863d11ca56dc65e40898a8a4974638876516fa008c2fb84570d06112a02dc59312ee019c27e803f01b2136420c912b051246c408786a100b6033441088450fae0fecb2980890c7618fc31e8351221246ec5a485452a61036606c84192361036630c805b0a120334b358820819b4fc42c940af9f063d245a340ab81e63b0c2c940a3915606249424037806e0fba050c9ff1849026655f89bf16c901b626b810680d30004005800d0eee013cbee85ff29360082032c017014a593a01ac0010016003401a4057822e0b2201ac03500ae001420a918f0eae479202bc41523c500d601a841b1f2e015c002921480af015c3048888806b00d4002841b006500d602b8605111100666d88426801b0004005800d083600f400c806900ca0704178932c8033006420d8f93006a11bc17880b51c26064c97b920f227209b4901401980da02643868231009e183c20a97dd16b630bca6e85f1272e10d403180188133183c036870d2772510c4c6406d80da0bc400b932d16860d1497b406d88362d0c0028e731b7a0c32006c00b001a000201dc1050d09003600682f105ee0bac01c841b00da105404c8f731eb23dac7c48f3f060e00ec12a86a51b8d026601a8609047a20a43f68c7b2596436a036c41b22d63e64875806d006a0c1c20a91e512ce4b2a006c46f001a1c94025c9510141003603581930c1e254405080990146005c055400b80020034237860f00160bc40c9804b02b602843928099002e01ac05180ab85e202841e584571d1225f41d240a3816a1e6c34b86bb03b10266392872b05e20474035809907920ad415182f1081a0d141b040a187960bc405a860f009e57bc03580170142047418a844101325b8c1e240a185e20f2c0b2801702d6013c4e789d10f321e8405183ab27620fdc06c84a50201012e23783170c420bc402781e3038205ac2a0400b801a0004237800b009605ac00b8621009e022e0f185408097005c31080b50c1e106c02782e700720cf41a583472fba4df479e844d051e1a1c6f482990062589416a8109006a46643d5910280170034000846f016a106c603804b0326106c2379769016a002c25194ad26d2124c5ac400b883611bcb48845b0eae012c0c997690116002c994841516b62ee4640852f1911022e025841b08b6005c455404b883611bcbb4845b016a0b9c00b834b068e012c07d94431bd23bb4072404baed2116c3bb97c101ca1e2437a89b680673e5c06d8f78801b000420d817700020034045804b000a088c050870d0e561c94bb480ab053a115c019826b1f3223bc27e873b07c63e440578f6a80671c342338f5921d600cc27e90e307c642a4057c83702520db419f85f481575a441478f37045602ac13590eb019a57c406e933b21be26a476b8fbc81573cdc1478f99015e57c4b1280dd1f1626a476b40a18002003404596910096001414780df01f601fc050822b019a09ac05540cda1d657c499d90df02963ef2050c28f000a022c07d807f0d3219e40258223053602847ac90eb11de20a49ac80cd01c242a408792bd2ed10336875969108b603343ab80391bd22eea070c4dd05ca0d7c0aa88fe819b3ef487596910096116c27d80cd0efa0b1486f40a1882a119c1358f991f1223bc1ec861900b6208492a8257060a0d3c01c80e31ed60b940508df301c1038e08786a11bda1f5a06fc00d00021054045860f05560f441e9863924f25da430e890c8117183c04582ab0796023c9dc408b81f618dc04540ab815e3e62045c29905422b7c34c86210c1e001404587eb01da051418980ab2336465427e80de8117105414c807f0d0e0014147812f0116) (q (ReplayFast.packedGroup 6 0x73403e400d80fe2944155808f174632bc4cd400980fe00442ad805d14a2006405085b90042002c1f3800d006e04f400440198022156c02e80a10042002c03f8019055600cc5288ba301a202242ad80a912aa18dc6574033802200642ad80a100fe00cc01d80a903a200c413a8a41071a28fa01dc0210112002a019c0110ab602843d9802100160864a3688d10ffe022400c82ab0022156c050807f015227a44aa8709019e4fda00cc0110ab602841bd941500ba01fc34382b117d2153c01b87b3015227a44aa926301a62f72008c00512a202cc00c807100221a6431b85c7185600f4612832b00f6304429888b8803300440028019065600ec3bb807b0042002c04480a900fe294407c87ff10ce0ac45f4821725c60f046129695006500ee00c832b0042002c04480a9002201fc1bd83cb005629445f480f9042e1792015c00512a202ca00cc02100160224008807f00560064064803b17f20e7c5d5403b87ce01fc09a879703d500ae01580210016022405480110d32001403f877714a22eec5f480f90606085c3ff88d10b8e005c612828d01a900ae010800b01120294008807f003203241ce802b17750066010800b07ce006403f8951089a11fc04d803b008a02e4a75403b9f2a591c7a6401980fe578478d8f548023008400583e70d32001403f874b003201a403285b9015604440278419002202a431b803b011a089c06683230fe103361f3817b01b62ebcbcf828c811b1ecc010800b07ce00144a88687056253d406685750af200c400b81ad1cea331a01dc6330c5a18dc03f80452ce2004420c89511cb602341e5803b02be238415994f508fe009c016829b1b760b5caf740ab80ca0014034802100160364158803701ae050406d857101ba02ac90a40dd87ce1d5468640dba426181c84240d780e2035a06cc0710e5d035e02980550eaa09bc8b3406980320492032c0a1000a008400586990e96171c1468c0b002e035a010c69900ca00842e38b3e80430014010806900ca254c03f8a2b0d321a1c06c80db09f60f2c596839b2f3e0e345a2803128e22cc2034c0690069036e010800100722cb206cc021000201fc51582b1166600dc3e080a9029600e493181a108022cda032c0210002156c050806505622ccc01b891d00720682032c021000201ec237402180ca03642dc807b01b600840158b2c81b718dc5a1806501b21ee403f8a2b05562cac06883e701b62cd4098846b0152255206dc06500f60f9c34c848908fe026c01e8b2d2f3e593206cc0a115422cfa032c6370d2e0ac401b807f14562ccc0548b430f7601944b280d3166e21b41f38139000a05ec59c406596662d0c3dd82b1006e02a403f8a2b000a0cac0d080d901f21ffc433971f06f60c0c6f4806481b30cac6a2405d8f8a01fc4a880050d2e01741588cab00f618dc316863308de215c6f48dbf00020f341cd80d91272065c75c865113d2022202ec637000a254402e80b390ae4b0a02ec037000a01fc02e844d2cce37a202ec037055602842dc805d0b3609da02ec74b00fe1a1c01080c9001611f402e894e814302cc050807f056200dc00281df01521f1403f895117c62cfc525820d0c6e18b43198de9184604ec1bd83332e3a062c01840b3814201ec9948b3f00160014059916701b237a2050c0a100f602840029329167e309400580b322d245ac3ab914b22ce036604483e7000a01fcb33844d198e1a3401e40b3a6522cfc00583e705562e743e9807f01665d9475982410306511c5ff8bb528fe5e7c20f84592876120c5f940b3a6522cfc155944b0c6e308c1988bc5176a0294059831e81430ac405080d928862cfc199832d184607dc5e240a181420366a218be2814300dc054867900fe254405089331496309410687b50782259406d886901a601c44008bff006221b431b8017043a278c053898480671b841bd800500fe24cc61280d904f200ca050c69927920dec34c8005006e254461282af014200640dd815281b72f8c525819d078503665f18a4b12562ffa066d4150a9e03dc5ee4035806a2d12055c607210d0226abe80890c160f9c02792ef260202ac5928464815711ac22680370306175c1d684fe811300f4027c41b009d00dea21804f08de0cac31b83e700162d0c155803680bb21cc94f865b037d013e002804f2afa0002027c0010fb25e043fa4037967e17f4419400d801a0014809400d809e3cfc006860b00ba02244148877006d0226006860b07ce161c11f405d801a13e4806404f81564044343800d07ce161c80684f9009e01747ef404f81123f44006816d009d02260448fb1201a1c5400684f9015618dc5dc82eb08aa3f1a044d00d0e2a0cac00684f90156022444e8fc70c6e2d0c5dc8d7128964fec5ab831d05560a7c18d82cd0dd602be0de83a680bb4fc402e88270bb6246a055c7fd000a00340558fb10c0e404a055c005001a02ac1f3841d001a40340558ffb202613e476988790fce0a3c057816d1fa201ac9fd8715060a36cc19a40afa01a3ef4057826b1ae205b479f40af801a387cb3788310a12142c43b900b1da6523427c9012815702ac20c803c8157106413f900d001a3cfc3058b251f7a18a479297812025013e3038fb0801b40340068fb1000a404c27e800b1fda106c3f98f3e801b0014809800d1fbe02ac7e8900d0e2a00d47f6800b2022) (ReplayFast.packedGroup 6 0xbe7c390d905864782007c933002e00bc0688933002e04ec163800f026e02fc5c280bb091635ea058c6990d2e008400b80990a3a02d4499821d01620ed44bb8153001102c600b944d0133025419e80b51266005c040808502ce106c0008027030a03ec343802101321134a958173053602c40e88df5052618ec0a986950b2502c65728152812b02d44998017012a106c00080fb0042054c195800702b10266195815f000e04ba04ac0170952261203fc1550042041a03bc21d002e0cf43fb830080e712dc043406981e6224c04a819e80cf06a402dc1e912a9014609c85a0809318dc0394041a9ea3faa000c005083600040048015089a05ec1c2402d8d0e0cbc0348076805301845a1853101322e3a008c011288618cc316863700420024237803d010a020420c801900822d6ca6e94df02a21e8400282b1031e230c03580ed024e04a402481af19f20bfc02d80cb197e1142008c1570c66008415580a5044e4c2c0ba8011010210645ad94dd031a0442010c029005a00840ab81230efe01ec74c402d805219dc00f802b00a61f1403284ff056200149d884a3183e498c0748419082a00f49b2807f12da01444c18f37087a151407080e5025600b2010c0e70042510c0148637007a0cac03d80b5289a4e049fb841501620a0c2c180670ee610bc06a40218052008420c8e99270100860428677003e01ec07e82b1183e03a420b82b30042065c086831315e503f60b3892d0309039e31b87ca816326140a280a7004e039421985f881471a6426e407da44201a480c404f8d0e3e8c3d58f6880531a6433b807d0052011c01e8017014500a633b80050c6618b400f807d002e028c01e8419036e360c07394f502fe069c01482b1009e0ea2051c2f103220f2c72d80fd1e6d01f633b801f064601f401e80a5008e10640b482b1016203fa03ec01700fa0c8c9e48677000a37a400f800902d601ec1588123183e498c074841517a2103408c818101461e8c9df8839023e2fb203fc677022616c426e801f02860f2c72d8c1f24c6105420c843300a20b4c03f93650255050e33b81130b6217c4319862d0c6e37a437f88f5006e045c075807b2792071c4558b590ac216848d141138c66010c0d184310285035637a84aa81a306e40a9819b03761b14bc5815c819b035406880cd0226033a0dec6b109fd022e310808a817f33cc6c080bf1ae5025610b809480d72544687405d80d6017201dc06b007500460358010837701ac78c405b92a2016a0dcc06b1ca901860358060836b25440e240e180d603820a4c06b029106ce035897481fb01ac07e41af80d60de2037c95100dd06b603585ac835701ac2cc40b992a202e20d3c9510b09068e4a88522833f01ac279419d92a207e20cdc06b1091065e4a884f6832701ac0e9418f80d6130a0c6c9510ecd062e035894c831301ac40c418592a207ba0c1c06b0c6106064a88da082ff25443cf417d92a218aa0bcc06b055905ce035874682c325446df415f80d6159a0aec06b0845056e4a8855882b301ac516415580d60a420a9c06b17f505464a88c2e82972544292414180d6208a09ec06b08e904ee035852682732544500413580d61e02098c9511d9104be0358496824b01aca1d411d80d6282a08dc06b14b1045e4a883ba8223254458d410f92a21c12086c951178504264a88dba820f01ac4c3410592a23652080c9510aad03e60358e3681ef25444f140f380d6250a077c06b0a2103b64a8811a81d7254439f40e592a2188a071c06b14b5037e0358a6481bb01ac52a40db80d62972016c951005903660358a3081af01ac51f40d580d6288a068c06b1539033e0358a94819b01ac53b40c980d629b205ec06b0a3d02ce0358a38815701ac51240a980d6295a050c06b143d02560358a26812701ac53c408d80d629ea044c06b14bd020e0358aa880ff188c73d82b080f309ac7d440778b6e3e9a034c46d0d2901964a8885680ab01ec01e4053800a013e1558cab0f8a01ec0528227137636d40298261009e0632029c07b0c6e26ec994869719561f1402987cd278a24e42758bb9176a14c45d7405380f64ca4113831f02ea24e40ab8b5909d5013e99685ef04c500ae029802b02e600f2015c053009e01fc01587c50192163c23e847b0b2a24f42ad8679000a131c02a405d80c2253450584031475015693182ab00fe00f4195814112ee25d2029c6330c5a013c03f802b12a2215c064858f08fa11ec2ca893d28761f1402280eb29d610641698deb1792025429d85f1185e135c0298679075e3292029c07f00120014158897713760a42027c02b03a200146f4403780f60d3a00cc019006e06d40428081002e254474c8092806f0064a218951006e13ac31b8b588077322463984ad14c900de00b808100ed00ce4e180bd06620ccc6474021889a01fc33b80832702105c3ec4019802e03ba008c8bd0e8e1c0a006c7c513cd002603f80050042004400c8009007602a40198037001a28fc0228303039a3b546f583d6806f00ec05480330022156c050807f0656247403d8a42806700442ad800901420864a3688d10ffe0064010949101f201c4006832b00f600442ad80a1123a0ac45ee863725e60b3c5f3400d80f2014c3ab805480130064008855b00ba0284002807f14a20024054800d17d21f0448e8955065606840698303180a)))) (q (q (ReplayFast.packedGroup 6 0x12e01986ed001a003ca21801900f601a41958637009606ac02983c100a221a427e885f02065b2c0414053803201eca218637001200840468531012501461e08869102e217c9e996cb0155012e006800f2886006403d806906560024010811d019216a406740398c5a006405a86990c6605842ad801b008600cc3cc8011005611dc5e48de91cb60a0437684150046000c915874b06f6018c01b80392886002401080f1065e01e401dc4fd02a500e600c807b288618dc0078009004201845a1853100de02ca01bc00f2886006403d8069065618dc008800900421134028803700722d0cb3f8b6101b212b45b2403980221134343865b21e100de86e80090006238c473887b0fda01d407890051f7e570c7fe402b8066003400d841d1bfe006400880030036010c7788023006601ec31b944d106a060a011c033001a006c00c807b002202d4a21800f0042000c9cb8023091216846f482f1265a00aa019c00d0036010c00880192886003c001809108e2256a011c01b003202d40069397032a01eca218637001e20d4754804b067a37a42d088ab0c21003600d8043003218dc31686330022000c075843509fe120c1fa8415083600340b28023106a056a011c62d003218cc00d83830d320034099801100ba06443c4816b0006010c21a8483082a121407584ff1d8202740f8400d8022000c00d8043086a120c20d841507ea18cc31680eb09fe1bb402e8485003202d400686990706003ca21807b00d218dca269365006606c415880b506560a040578025099e20bc5dc80bb16b2398200dc0190022008400185f1003605b420d808102ce02140b78483026215ec159803b0896134c02f80a301e9006e2f8801900f602d419594430c6e18b431980090042006c075800d004610540a880390d321a5c08b80370f4a22fc0684039803618cc011862d01d600449b281bd006703ac2aa84770271008e00c80b5003600342f8869b00f6004419594430c6e18b4319800f0012008400184830912107467c841f0a9a0fe40a58a150d5205ac2e680c1023a06240c58039141a242405e84e710ca21a44308d4d13e2349c458884d112e215437880d30d16125403f86790cfe19b4335833d04e21774651946b108e53540a680570a31006e2f88011003202d4a218633001e000c00d84850906156c2d084151bd205441bd800f2886006403d8069065618dc0048021033606ec06588bf2e520cf44b9401b8be2006400880b50c5a18cc010844b0036008c3e2806502c211dc50a8697021d008e00c80211a76112c04f840d004601ec00880b50656510c319800f0006168437a8489082a06cc0a8806c803311bc01980110006122424186370c5a18cc34c8697007a10640408085003213743678043274a2d6c0f684390306371474c4019802200f404280810832001401980030912156c24194430c6e003c029816902c606340d3808b06422d6c00c86d50955014e0028033288618dc004802105fe0564058859700fd00ce00880030912120ca21862d0c66003c3e980530556025411385430b421a5c21b805d0a9a137473383a9007a30640354019a88618dc004802112c204f42568032801f006403d800e8033006401e406f81e22d72006c00d002101561bd80a715d5014600186871f3e3d047c7863d0dd10136001868700f9009608a82b1004a01ba008c021002100fe1bd80c4807702fc035402b8d6a2852008c00928860dda001c6370022025400180090c5a18cc20d803b0032510c010804500561a5c0028699125e00fc1ff8303076e02ec0ac83bf1c5e32fc681403f8186000a008c03b0056000c008862d0c6600640228697000a1a64b26892f0046025c061803f063e07942c683a8807f0d8c73c8dc1074d00ee00188e100f6003cb26400380aa000a01cc18b00c2062408e80f908061bc46a982bf1a99000ea21803f007600e43168633004200ac20e800326ca5134026823700a211fc0da809b2c5a51e4799405188f60142026c039288600fc010802b009a16842a380d5142a00740de938481ab00fc0159443007201342d0854701aa1072026c03b0072107401f862d0c66008423f809b0212013406ac51b09fd01360928a14807f003c01e403b81aa00f201cc03d001e1e5401e8039001e5924a21804d0c5a18cc015847d00761bd4080803f020900ee23e803d016a18dc01c9443082a00dca6f8021001200ac03f8bb900762d6426440d5801e1e52058ce2f0161023667894f90119032e03481bb0336054c736886911a64acc5da40c5814e22aa060c0b512ed02fe04f82b280b715dc056805b151502ee05880fa8173244cb5087871d0102c6a218c5b0012037425684b718ae008462e4073976a01cc06b40a7811e00146ef87390e6e05f407d40a5818202e204cc0c51f4d025603d80a480ef0e743e492fa80bb03ac2f5402f8e8a1f8a013c2e511fd003e07d86990d2e005c04c851d012a0cf425480b5001e1bfc0218445289a01da007c2b1012a002434c86970c66008431680170132147419e84a9016a0cac499821d06f60e7c1c980b1082a009c05381a526ca513407b855b054e00942fd85b10272003c017811d031601749d39712805f02ec017811d031602f450689b10f76139c4308d2719725c4c24681fa817704740c580bd141a26c43dd84e710c2349c65c9713027d) (ReplayFast.packedGroup 5 0x9419580bb005a2ee45da8021000615cc0cc87bd005e516c02a80ad1a16019c038812d02ed00be05d802d17722ed410a8021000615ccbe488d710d600bc06f8551014d00be05d8bb5042a008400185732f9226d446b402586562ed410a8021000615ccbe488d710d62e44012802f017600dc05d802d17722ed40108573033200fca2d4037a86a037a017c32b004a00b45dc8bb5042a008400185732f92232c45d80d71776101c5d894032c1a2ecca168bac804b00b45dc8bb5042a008400185732f92232c45d80a70f86001401289e5005e0e445d98bb112322e9a017c02d1772029c1bd8bb5042a008400185732f92235c4359417017500b6016844d176a14c410a8021000615ccbe488d111d6035c4b581710d261c5c33286630d8a113a016c007005e00dc1958bb500421ef400180d717561efc016837b0e8500de5da8531042a00ce0108003176a02e406b402f83322ed42b9870d0b4a1b940c98795024100b605681d48027004ca204025800a279a00cc32b0f7d000e00c8bb92d2a000a00cc02d004a006406d8003295a037c054865301c61c34bdb852d2df500660018025005a02a42128018805b009400194ad01be1c3407197b7287e4ca40508135017615fc0d697c10b1214fc0444025926612dc5da401f9ce6106400084a10049004e003839d0f9201dc00285ff09465be43a08449003e004c04d814e805753d40044029868e001a001c00300e5009e0018040804b000c0a4401580060052011c003038500860018086803b000c0bc401b800602da00cc003023500460018b7c801f000c077400d800639f2004c0030ff9001e07d80038022000c006841b0912156c00c816d00f602d41959443001200840d98007005d0036019800d0d32006c021863b0c660e0c00c807b002202d419594430c6e18b400780090042000c011802b245600942d086f5090a01349d28027006e0cf47548195097a131c014801d12da00b43048039164a40b201cc0030022002400c80b5001a510c00780250dea006c021863b0b420cac015802324560134010807b0c6e00cc01b833d1d52065425e80290d3218cc1c184c7003a25b4016810b2e5a18b424293a5004e107c27e92bd023a06240c580cd100a03c44228fc91dc230c201bc019001e0034a2180250dea01ec1958637001200840654027800648ac008844d009d00960118003003200ac9159365289a105400883f500661e6437686990c66006c1c1804300f602d4a21862d001200843a581611bd2156c23b837b179209c401380631cb6009414080f5097a00dc0258039018e00ec00d80430c76006405a8011089a000c04c94331e85)) (q (ReplayFast.packedGroup 3 0x120c0528045125e1944230819c803f007c04081a6803f001420c80190f523a64749801e803311bc0038347000724cc0014013800a36f2001cbaf00422ed400980d7267e235c4358003017606844ec4003976a035c10c80210006008c5dc85310e2e00cc00c85388047023c001cbb501ae000c018837b00460e3c5dd8ba70e6627240248bb880272ed42ae8571000600c45dd80131765000e5da8573004a0084334821500065d3cbe44025976a085401080030ae65f2446b886b004a00b497180ba805b00940168bb9176a101c1a68bb10a5613aa012c02d17722ed401087bd00060094017808f06f6035c02d8baa805f) (q (ReplayFast.packedGroup 2 0x58c0b480170282011c0038081001200340d38d31137614ec70b897f045e121c22f814700360d9a000c007002a00640008419000a00240088027295a5f0402c81870b12152426a400586960012003c007003e004c0059329001d007eabf8014802710640154005807a000c0028e730026005431a8019003e) (ReplayFast.packedGroup 0 0x18029007a000c00283e70002001c20b800d003a26ec01a40058002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33782 : (runProg 6 (evenMask 217) (s33782,get4 s33782 0) p33782).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1.H3 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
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
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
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
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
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
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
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
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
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
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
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
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z923 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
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
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1261 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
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
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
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
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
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
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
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
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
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
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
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
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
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
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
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
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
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
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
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
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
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
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2496 := (m.upC 47 1 [45, 63, 15] (by decide))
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
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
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
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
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
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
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
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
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
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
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
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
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
  have Z3074 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3084 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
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
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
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
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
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
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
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
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4127 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4191 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4200 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4226 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4255 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4259 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4263 := (m.poolC true [21, 26] [32] 0 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4303 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4659 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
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
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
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
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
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
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [30, 46] 1 0 (by decide))
  have Z5883 := (m.poolC false [9] [30, 46] 1 0 (by decide))
  have Z5895 := (m.poolC false [20] [30, 46] 1 0 (by decide))
  have Z5911 := (m.poolC false [29] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5935 := (m.poolC false [43] [30, 46] 1 0 (by decide))
  have Z5938 := (m.poolC false [45] [30, 46] 0 1 (by decide))
  have Z5947 := (m.poolC false [53] [30, 46] 1 0 (by decide))
  have Z5951 := (m.poolC false [57] [30, 46] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [18, 34] [30] 1 0 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6275 := (m.poolC false [18, 43] [46] 0 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6506 := (m.poolC false [29, 39] [30] 1 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 39] [30] 0 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 43] [30] 1 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6634 := (m.poolC false [39, 43] [30] 1 0 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 24, 45] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [18, 29, 40] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [18, 39, 40] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [18, 40, 43] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [24, 29, 40] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [24, 36, 39] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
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
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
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
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  intro h18 h22 h26 h76 h82 h84 h86 h88 h100 h104 h106 h108 h116 h118
  have u18 := posOk (f:=f) (i:=18) ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mpr h18)
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u36 := (R u100 Z1818 100)
  have u49 := Z2507
  have u113 := Z2508
  have u52 := (R u116 Z2647 116)
  have u63 := Z3230
  have u127 := Z3231
  have u17 := (R u49 (R u18 (R u1 Z821 1) 18) 49)
  have good : Claims4 f s33782 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3397,(R Z7009 u104 104),(R u1 Z3 1)⟩,⟨(R u79 Z750 79),Z4680,(R Z7813 u118 118),(R u79 Z750 79)⟩,⟨(R Z1787 u36 36),(R (R Z5394 u22 22) u86 86),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u49 Z2546 49),Z6130,(R u49 Z2546 49),(R u49 Z2546 49)⟩⟩,⟨⟨(R u100 (R u76 Z176 76) 100),Z3647,(R Z7152 u104 104),(R u100 (R u76 Z176 76) 100)⟩,⟨Z1064,Z4870,Z1064,Z1064⟩,⟨(R Z1972 u104 104),(R Z5576 u26 26),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u127 Z2850 127),Z6448,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u88 Z382 88),Z3860,Z7433,(R u88 Z382 88)⟩,⟨(R Z1339 u82 82),Z5161,(R Z1339 u82 82),(R Z1339 u82 82)⟩,⟨Z2154,Z5795,Z2154,Z2154⟩,⟨(R u127 Z3056 127),(R (R Z6648 u104 104) u118 118),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u15 Z622 15),(R (R (R Z4286 u22 22) u86 86) u106 106),(R Z7690 u104 104),(R u15 Z622 15)⟩,⟨Z1510,(R (R Z5296 u84 84) u106 106),Z1510,Z1510⟩,⟨Z2368,Z5871,Z2368,Z2368⟩,⟨(R u63 Z3235 63),Z6842,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3488,(R Z7036 u118 118),(R u65 Z27 65)⟩,⟨(R u79 Z787 79),Z4757,(R (R Z7844 u108 108) u118 118),(R u79 Z787 79)⟩,⟨Z1873,(R (R Z5412 u22 22) u86 86),Z1873,Z1873⟩,⟨(R u116 (R u113 Z2624 113) 116),Z6155,(R u116 (R u113 Z2624 113) 116),(R u116 (R u113 Z2624 113) 116)⟩⟩,⟨⟨(R u65 Z237 65),Z3699,(R Z7300 u104 104),(R u65 Z237 65)⟩,⟨(R u88 Z1162 88),Z4891,(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨(R Z2028 u104 104),(R Z5633 u106 106),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u49 Z2921 49),Z6540,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z3988 u22 22) u86 86),(R Z7581 u104 104),(R u65 Z446 65)⟩,⟨Z1388,Z5183,Z1388,Z1388⟩,⟨(R Z2236 u108 108),Z5814,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R Z3097 u52 52),(R (R Z6682 u108 108) u118 118),(R Z3097 u52 52),(R Z3097 u52 52)⟩⟩,⟨⟨Z689,(R Z4388 u26 26),Z7722,Z689⟩,⟨(R Z1547 u86 86),(R (R Z5325 u22 22) u86 86),(R Z1547 u86 86),(R Z1547 u86 86)⟩,⟨(R Z2397 u106 106),Z5986,(R Z2397 u106 106),(R Z2397 u106 106)⟩,⟨(R u127 Z3257 127),(R Z6877 u108 108),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3542,Z7097,(R u1 Z44 1)⟩,⟨Z917,(R (R Z4787 u22 22) u86 86),Z917,Z917⟩,⟨Z1917,(R Z5492 u106 106),Z1917,Z1917⟩,⟨(R u49 Z2712 49),(R Z6266 u104 104),(R u49 Z2712 49),(R u49 Z2712 49)⟩⟩,⟨⟨Z291,Z3742,(R Z7346 u104 104),Z291⟩,⟨Z1248,(R Z5072 u84 84),Z1248,Z1248⟩,⟨Z2087,Z5698,Z2087,Z2087⟩,⟨Z2968,Z6566,Z2968,Z2968⟩⟩,⟨⟨(R u76 Z497 76),(R Z4162 u106 106),Z7622,(R u76 Z497 76)⟩,⟨(R u76 Z1426 76),(R (R (R Z5205 u22 22) u84 84) u86 86),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨Z2319,Z5833,Z2319,Z2319⟩,⟨(R u127 Z3163 127),(R Z6726 u108 108),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z709,(R Z4526 u106 106),Z7747,Z709⟩,⟨(R Z1627 u24 24),(R (R Z5343 u22 22) u86 86),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨Z2478,Z6030,Z2478,Z2478⟩,⟨(R u63 Z3274 63),(R Z6930 u118 118),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3614,(R Z7123 u108 108),(R u65 Z117 65)⟩,⟨(R Z965 u84 84),(R Z4822 u26 26),(R Z965 u84 84),(R Z965 u84 84)⟩,⟨Z1934,(R Z5551 u26 26),Z1934,Z1934⟩,⟨Z2806,(R Z6323 u104 104),Z2806,Z2806⟩⟩,⟨⟨(R u79 Z340 79),Z3774,Z7371,(R u79 Z340 79)⟩,⟨Z1286,Z5093,Z1286,Z1286⟩,⟨Z2138,(R Z5735 u106 106),Z2138,Z2138⟩,⟨(R Z3012 u106 106),(R Z6611 u108 108),(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨(R u79 Z557 79),(R Z4242 u84 84),(R Z7660 u104 104),(R u79 Z557 79)⟩,⟨Z1479,(R Z5260 u84 84),Z1479,Z1479⟩,⟨Z2351,(R Z5849 u106 106),Z2351,Z2351⟩,⟨Z3209,(R Z6777 u118 118),Z3209,Z3209⟩⟩,⟨⟨(R u15 Z727 15),Z4630,(R Z7774 u118 118),(R u15 Z727 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5367 u22 22) u86 86),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2526 113),(R Z6083 u108 108),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3325,Z6986,Z3325,Z3325⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3417,(R Z7014 u118 118),(R u1 Z8 1)⟩,⟨(R u79 Z754 79),Z4694,(R Z7822 u104 104),(R u79 Z754 79)⟩,⟨(R u100 Z1796 100),(R (R (R Z5398 u22 22) u86 86) u106 106),(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R u49 (R u18 Z2550 18) 49),Z6136,(R u49 (R u18 Z2550 18) 49),(R u49 (R u18 Z2550 18) 49)⟩⟩,⟨⟨Z194,Z3663,(R Z7157 u104 104),Z194⟩,⟨(R Z1072 u86 86),(R Z4876 u106 106),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R (R Z1976 u104 104) u118 118),(R Z5583 u26 26),(R (R Z1976 u104 104) u118 118),(R (R Z1976 u104 104) u118 118)⟩,⟨Z2862,(R Z6474 u108 108),Z2862,Z2862⟩⟩,⟨⟨(R Z401 u104 104),Z3866,(R Z7448 u108 108),(R Z401 u104 104)⟩,⟨Z1355,Z5167,Z1355,Z1355⟩,⟨Z2189,(R Z5799 u106 106),Z2189,Z2189⟩,⟨(R u127 Z3063 127),(R Z6655 u108 108),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u79 Z647 79),(R (R Z4294 u22 22) u86 86),(R Z7695 u118 118),(R u79 Z647 79)⟩,⟨(R (R Z1525 u22 22) u26 26),(R Z5303 u84 84),(R (R Z1525 u22 22) u26 26),(R (R Z1525 u22 22) u26 26)⟩,⟨Z2376,Z5911,Z2376,Z2376⟩,⟨(R u63 Z3242 63),(R Z6849 u104 104),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3495,Z7062,(R u65 Z31 65)⟩,⟨(R u79 (R u76 Z791 76) 79),Z4766,(R u79 (R u76 Z791 76) 79),(R u79 (R u76 Z791 76) 79)⟩,⟨Z1894,(R (R Z5416 u22 22) u86 86),Z1894,Z1894⟩,⟨(R u113 Z2636 113),Z6166,(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨Z247,Z3706,(R Z7325 u104 104),Z247⟩,⟨(R u88 Z1216 88),Z4896,(R u88 Z1216 88),(R u88 Z1216 88)⟩,⟨Z2034,Z5638,Z2034,Z2034⟩,⟨(R u113 Z2940 113),Z6546,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u65 Z452 65),(R Z4024 u106 106),Z7591,(R u65 Z452 65)⟩,⟨Z1393,Z5189,Z1393,Z1393⟩,⟨Z2241,(R Z5820 u106 106),Z2241,Z2241⟩,⟨(R u116 Z3112 116),(R Z6687 u108 108),(R u116 Z3112 116),(R u116 Z3112 116)⟩⟩,⟨⟨Z693,(R Z4420 u26 26),(R Z7728 u118 118),Z693⟩,⟨(R Z1551 u86 86),(R (R (R Z5329 u22 22) u26 26) u86 86),(R Z1551 u86 86),(R Z1551 u86 86)⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6006,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3261 127),Z6885,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3560,Z7107,(R u65 Z65 65)⟩,⟨Z925,(R (R (R Z4792 u22 22) u86 86) u106 106),Z925,Z925⟩,⟨Z1922,(R Z5509 u26 26),Z1922,Z1922⟩,⟨(R u113 Z2739 113),(R Z6276 u108 108),(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R Z297 u86 86),Z3756,(R Z7351 u118 118),(R Z297 u86 86)⟩,⟨(R (R Z1260 u17 17) u26 26),(R (R Z5076 u22 22) u86 86),(R (R Z1260 u17 17) u26 26),(R (R Z1260 u17 17) u26 26)⟩,⟨Z2108,Z5719,Z2108,Z2108⟩,⟨(R Z2987 u26 26),Z6580,(R Z2987 u26 26),(R Z2987 u26 26)⟩⟩,⟨⟨(R u15 Z525 15),Z4174,Z7633,(R u15 Z525 15)⟩,⟨Z1433,(R (R Z5224 u26 26) u84 84),Z1433,Z1433⟩,⟨Z2328,Z5837,Z2328,Z2328⟩,⟨Z3175,Z6738,Z3175,Z3175⟩⟩,⟨⟨Z713,Z4590,(R (R Z7752 u104 104) u118 118),Z713⟩,⟨(R Z1631 u24 24),(R (R Z5350 u22 22) u86 86),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R (R Z2502 u104 104) u108 108),Z6042,(R (R Z2502 u104 104) u108 108),(R (R Z2502 u104 104) u108 108)⟩,⟨(R u127 Z3294 127),Z6967,(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3618,Z7128,(R u65 Z128 65)⟩,⟨(R u18 Z972 18),Z4829,(R u18 Z972 18),(R u18 Z972 18)⟩,⟨Z1938,(R (R Z5559 u26 26) u106 106),Z1938,Z1938⟩,⟨(R u63 Z2815 63),Z6346,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u79 Z346 79),Z3817,(R (R Z7381 u104 104) u118 118),(R u79 Z346 79)⟩,⟨Z1318,(R Z5104 u26 26),Z1318,Z1318⟩,⟨Z2142,Z5739,Z2142,Z2142⟩,⟨(R Z3016 u106 106),(R Z6623 u118 118),(R Z3016 u106 106),(R Z3016 u106 106)⟩⟩,⟨⟨(R u76 Z602 76),(R (R (R Z4258 u22 22) u26 26) u86 86),(R (R Z7671 u104 104) u118 118),(R u76 Z602 76)⟩,⟨Z1483,(R (R Z5278 u84 84) u106 106),Z1483,Z1483⟩,⟨Z2355,Z5853,Z2355,Z2355⟩,⟨Z3216,Z6789,Z3216,Z3216⟩⟩,⟨⟨(R u15 Z732 15),(R Z4652 u106 106),Z7783,(R u15 Z732 15)⟩,⟨(R Z1733 u36 36),(R (R Z5372 u22 22) u86 86),(R Z1733 u36 36),(R Z1733 u36 36)⟩,⟨(R u113 Z2530 113),(R Z6095 u118 118),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3351,Z6992,Z3351,Z3351⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3451,(R (R Z7020 u104 104) u118 118),(R u65 Z19 65)⟩,⟨(R u15 Z760 15),Z4712,(R (R Z7828 u104 104) u118 118),(R u15 Z760 15)⟩,⟨(R u100 Z1800 100),(R (R (R Z5402 u22 22) u86 86) u106 106),(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨(R u113 Z2575 113),(R Z6143 u104 104),(R u113 Z2575 113),(R u113 Z2575 113)⟩⟩,⟨⟨(R u1 Z213 1),Z3680,(R Z7163 u108 108),(R u1 Z213 1)⟩,⟨Z1141,Z4881,Z1141,Z1141⟩,⟨Z2001,(R Z5601 u106 106),Z2001,Z2001⟩,⟨(R Z2883 u24 24),Z6495,(R Z2883 u24 24),(R Z2883 u24 24)⟩⟩,⟨⟨(R u1 Z415 1),Z3878,(R (R Z7469 u104 104) u108 108),(R u1 Z415 1)⟩,⟨Z1369,(R Z5173 u106 106),Z1369,Z1369⟩,⟨Z2198,Z5804,Z2198,Z2198⟩,⟨Z3075,(R Z6667 u118 118),Z3075,Z3075⟩⟩,⟨⟨(R u79 Z658 79),(R (R Z4303 u22 22) u86 86),Z7706,(R u79 Z658 79)⟩,⟨Z1530,(R (R (R Z5313 u22 22) u26 26) u86 86),Z1530,Z1530⟩,⟨Z2383,(R Z5947 u118 118),Z2383,Z2383⟩,⟨(R u127 Z3249 127),(R Z6863 u104 104),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3505,Z7069,(R u1 Z36 1)⟩,⟨(R u113 (R u65 Z853 65) 113),(R Z4773 u84 84),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1900,(R Z5447 u106 106),Z1900,Z1900⟩,⟨(R u116 Z2684 116),Z6242,(R u116 Z2684 116),(R u116 Z2684 116)⟩⟩,⟨⟨(R Z270 u22 22),Z3719,Z7335,(R Z270 u22 22)⟩,⟨(R u88 (R (R Z1229 u84 84) u86 86) 88),(R (R (R Z5057 u22 22) u84 84) u86 86),(R u88 (R (R Z1229 u84 84) u86 86) 88),(R u88 (R (R Z1229 u84 84) u86 86) 88)⟩,⟨Z2044,Z5659,Z2044,Z2044⟩,⟨(R u113 Z2952 113),(R Z6551 u108 108),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R (R Z480 u12 12) u26 26),(R (R Z4126 u22 22) u86 86),Z7604,(R (R Z480 u12 12) u26 26)⟩,⟨Z1403,(R (R (R Z5196 u22 22) u84 84) u86 86),Z1403,Z1403⟩,⟨Z2254,Z5824,Z2254,Z2254⟩,⟨(R u63 Z3127 63),Z6699,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z697,Z4456,(R Z7736 u108 108),Z697⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R (R Z5334 u22 22) u26 26) u86 86),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z6012 u108 108),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u63 Z3266 63),(R Z6894 u104 104),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3585,Z7114,(R Z87 u82 82)⟩,⟨Z937,(R (R Z4798 u22 22) u86 86),Z937,Z937⟩,⟨Z1926,(R (R Z5525 u26 26) u106 106),Z1926,Z1926⟩,⟨(R Z2750 u118 118),Z6290,(R Z2750 u118 118),(R Z2750 u118 118)⟩⟩,⟨⟨(R u15 Z308 15),Z3761,Z7356,(R u15 Z308 15)⟩,⟨Z1265,(R (R (R Z5081 u22 22) u86 86) u106 106),Z1265,Z1265⟩,⟨Z2125,Z5726,Z2125,Z2125⟩,⟨(R Z2991 u26 26),Z6588,(R Z2991 u26 26),(R Z2991 u26 26)⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),(R (R (R Z4190 u22 22) u84 84) u86 86),Z7642,(R u79 (R u76 Z539 76) 79)⟩,⟨Z1447,(R (R Z5231 u26 26) u84 84),Z1447,Z1447⟩,⟨Z2342,(R Z5841 u106 106),Z2342,Z2342⟩,⟨Z3188,(R Z6746 u118 118),Z3188,Z3188⟩⟩,⟨⟨Z717,Z4604,(R Z7757 u118 118),Z717⟩,⟨(R u88 Z1649 88),(R (R Z5358 u22 22) u86 86),(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨(R u49 Z2509 49),Z6063,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3298 127),(R Z6975 u104 104),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩⟩,⟨⟨⟨Z141,Z3633,(R Z7132 u108 108),Z141⟩,⟨Z1023,Z4847,Z1023,Z1023⟩,⟨Z1942,(R Z5563 u26 26),Z1942,Z1942⟩,⟨(R u63 Z2826 63),Z6411,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨Z366,Z3830,(R (R Z7390 u108 108) u118 118),Z366⟩,⟨Z1326,Z5118,Z1326,Z1326⟩,⟨Z2146,Z5748,Z2146,Z2146⟩,⟨(R u63 Z3024 63),(R Z6631 u104 104),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u76 Z612 76),(R (R Z4263 u22 22) u86 86),Z7677,(R u76 Z612 76)⟩,⟨Z1494,(R Z5284 u84 84),Z1494,Z1494⟩,⟨Z2360,Z5858,Z2360,Z2360⟩,⟨(R Z3225 u118 118),Z6819,(R Z3225 u118 118),(R Z3225 u118 118)⟩⟩,⟨⟨(R u79 Z742 79),(R Z4659 u106 106),(R (R Z7798 u104 104) u108 108),(R u79 Z742 79)⟩,⟨Z1737,(R (R Z5385 u22 22) u86 86),Z1737,Z1737⟩,⟨(R u113 Z2534 113),Z6100,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3366,(R Z6996 u108 108),Z3366,Z3366⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3458,(R Z7027 u108 108),(R u65 Z23 65)⟩,⟨(R u15 Z767 15),Z4732,(R (R Z7835 u108 108) u118 118),(R u15 Z767 15)⟩,⟨(R u116 (R u100 Z1854 100) 116),(R (R Z5407 u22 22) u86 86),(R u116 (R u100 Z1854 100) 116),(R u116 (R u100 Z1854 100) 116)⟩,⟨(R u49 Z2610 49),(R Z6150 u108 108),(R u49 Z2610 49),(R u49 Z2610 49)⟩⟩,⟨⟨(R u65 Z226 65),Z3689,Z7169,(R u65 Z226 65)⟩,⟨(R u88 Z1156 88),(R Z4886 u106 106),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨Z2016,Z5622,Z2016,Z2016⟩,⟨(R u116 (R u88 Z2903 88) 116),(R Z6526 u118 118),(R u116 (R u88 Z2903 88) 116),(R u116 (R u88 Z2903 88) 116)⟩⟩,⟨⟨(R u65 Z434 65),Z3882,(R Z7479 u108 108),(R u65 Z434 65)⟩,⟨Z1376,(R Z5177 u106 106),Z1376,Z1376⟩,⟨Z2215,Z5810,Z2215,Z2215⟩,⟨(R Z3093 u52 52),Z6672,(R Z3093 u52 52),(R Z3093 u52 52)⟩⟩,⟨⟨Z671,(R (R Z4310 u22 22) u86 86),(R (R Z7716 u104 104) u118 118),Z671⟩,⟨Z1538,(R (R Z5319 u22 22) u86 86),Z1538,Z1538⟩,⟨Z2390,Z5959,Z2390,Z2390⟩,⟨(R u127 Z3253 127),(R Z6868 u104 104),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3525,Z7078,(R u1 Z40 1)⟩,⟨(R (R (R u18 (R Z886 u17 17) 18) u22 22) u26 26),(R Z4780 u84 84),(R (R (R u18 (R Z886 u17 17) 18) u22 22) u26 26),(R (R (R u18 (R Z886 u17 17) 18) u22 22) u26 26)⟩,⟨Z1907,(R Z5481 u106 106),Z1907,Z1907⟩,⟨(R u116 (R Z2695 u84 84) 116),Z6255,(R u116 (R Z2695 u84 84) 116),(R u116 (R Z2695 u84 84) 116)⟩⟩,⟨⟨Z282,Z3730,(R Z7341 u118 118),Z282⟩,⟨(R u88 (R Z1233 u84 84) 88),(R (R Z5066 u84 84) u106 106),(R u88 (R Z1233 u84 84) 88),(R u88 (R Z1233 u84 84) 88)⟩,⟨(R Z2051 u36 36),(R Z5689 u106 106),(R Z2051 u36 36),(R Z2051 u36 36)⟩,⟨(R u113 Z2958 113),Z6556,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R (R Z485 u12 12) u26 26),Z4144,(R (R Z7613 u104 104) u108 108),(R (R Z485 u12 12) u26 26)⟩,⟨(R (R Z1420 u12 12) u26 26),(R (R (R (R Z5201 u22 22) u84 84) u86 86) u106 106),(R (R Z1420 u12 12) u26 26),(R (R Z1420 u12 12) u26 26)⟩,⟨Z2300,Z5828,Z2300,Z2300⟩,⟨(R u127 Z3152 127),Z6713,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z705,Z4500,Z7742,Z705⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R (R Z5338 u22 22) u26 26) u86 86),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2454,(R Z6024 u118 118),Z2454,Z2454⟩,⟨(R u63 Z3270 63),Z6921,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3595,Z7119,(R u1 Z102 1)⟩,⟨Z960,(R Z4818 u26 26),Z960,Z960⟩,⟨Z1930,(R (R Z5535 u26 26) u106 106),Z1930,Z1930⟩,⟨(R Z2776 u22 22),Z6302,(R Z2776 u22 22),(R Z2776 u22 22)⟩⟩,⟨⟨(R u79 Z328 79),Z3765,Z7362,(R u79 Z328 79)⟩,⟨Z1280,(R (R Z5085 u22 22) u86 86),Z1280,Z1280⟩,⟨(R Z2133 u106 106),Z5731,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨Z3002,(R Z6603 u104 104),Z3002,Z3002⟩⟩,⟨⟨(R u79 Z550 79),(R (R Z4226 u84 84) u106 106),Z7648,(R u79 Z550 79)⟩,⟨Z1465,(R Z5247 u84 84),Z1465,Z1465⟩,⟨Z2347,(R Z5845 u106 106),Z2347,Z2347⟩,⟨Z3196,(R Z6772 u104 104),Z3196,Z3196⟩⟩,⟨⟨Z721,Z4612,(R Z7762 u108 108),Z721⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5362 u22 22) u86 86),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2515 49),Z6078,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3318,Z6981,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u36 36),Z3641,Z7139,(R (R Z165 u12 12) u36 36)⟩,⟨(R (R Z1045 u17 17) u22 22),Z4855,(R (R Z1045 u17 17) u22 22),(R (R Z1045 u17 17) u22 22)⟩,⟨Z1957,(R (R Z5568 u26 26) u106 106),Z1957,Z1957⟩,⟨(R u127 Z2841 127),(R Z6430 u108 108),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R Z376 u24 24),Z3848,(R Z7416 u104 104),(R Z376 u24 24)⟩,⟨(R Z1335 u82 82),Z5146,(R Z1335 u82 82),(R Z1335 u82 82)⟩,⟨Z2150,Z5791,Z2150,Z2150⟩,⟨(R u127 Z3045 127),(R (R Z6636 u104 104) u108 108),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R (R u76 Z616 76) u108 108),(R (R Z4278 u22 22) u86 86),Z7684,(R (R u76 Z616 76) u108 108)⟩,⟨Z1499,(R Z5290 u84 84),Z1499,Z1499⟩,⟨Z2364,Z5862,Z2364,Z2364⟩,⟨(R Z3229 u118 118),(R Z6832 u104 104),(R Z3229 u118 118),(R Z3229 u118 118)⟩⟩,⟨⟨(R u79 Z746 79),(R Z4668 u106 106),(R Z7806 u118 118),(R u79 Z746 79)⟩,⟨Z1765,(R (R Z5389 u22 22) u86 86),Z1765,Z1765⟩,⟨(R u113 Z2538 113),Z6112,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3378,Z7001,Z3378,Z3378⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3399,Z7010,(R u1 Z4 1)⟩,⟨(R u79 Z751 79),Z4684,(R (R Z7818 u104 104) u108 108),(R u79 Z751 79)⟩,⟨(R Z1788 u36 36),(R (R Z5395 u22 22) u86 86),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u49 Z2547 49),Z6131,(R u49 Z2547 49),(R u49 Z2547 49)⟩⟩,⟨⟨(R u76 Z178 76),Z3649,(R (R Z7153 u104 104) u108 108),(R u76 Z178 76)⟩,⟨Z1065,Z4872,Z1065,Z1065⟩,⟨(R (R Z1973 u104 104) u118 118),(R Z5577 u26 26),(R (R Z1973 u104 104) u118 118),(R (R Z1973 u104 104) u118 118)⟩,⟨(R u127 Z2852 127),Z6454,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨Z390,Z3861,(R Z7437 u104 104),Z390⟩,⟨(R Z1340 u82 82),Z5164,(R Z1340 u82 82),(R Z1340 u82 82)⟩,⟨Z2155,(R Z5796 u106 106),Z2155,Z2155⟩,⟨(R u127 Z3057 127),(R Z6651 u104 104),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u15 Z634 15),(R (R (R Z4288 u22 22) u86 86) u106 106),Z7691,(R u15 Z634 15)⟩,⟨Z1516,(R (R Z5297 u84 84) u106 106),Z1516,Z1516⟩,⟨Z2369,Z5879,Z2369,Z2369⟩,⟨(R u63 Z3238 63),(R Z6843 u108 108),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3489,Z7057,(R u65 Z28 65)⟩,⟨(R u79 Z788 79),(R Z4761 u106 106),(R Z7845 u108 108),(R u79 Z788 79)⟩,⟨Z1881,(R (R Z5413 u22 22) u86 86),Z1881,Z1881⟩,⟨(R u113 Z2632 113),Z6156,(R u113 Z2632 113),(R u113 Z2632 113)⟩⟩,⟨⟨(R u65 Z238 65),Z3701,Z7306,(R u65 Z238 65)⟩,⟨(R u88 Z1165 88),Z4892,(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨Z2029,(R Z5634 u106 106),Z2029,Z2029⟩,⟨(R u49 Z2927 49),(R Z6541 u104 104),(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u65 Z447 65),Z4016,Z7582,(R u65 Z447 65)⟩,⟨Z1389,Z5185,Z1389,Z1389⟩,⟨(R Z2237 u108 108),(R Z5817 u106 106),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u116 Z3099 116),(R (R Z6683 u108 108) u118 118),(R u116 Z3099 116),(R u116 Z3099 116)⟩⟩,⟨⟨Z690,(R (R Z4396 u26 26) u106 106),(R Z7723 u108 108),Z690⟩,⟨(R Z1548 u86 86),(R (R Z5326 u22 22) u86 86),(R Z1548 u86 86),(R Z1548 u86 86)⟩,⟨(R Z2399 u106 106),Z5990,(R Z2399 u106 106),(R Z2399 u106 106)⟩,⟨(R u127 Z3258 127),(R Z6879 u118 118),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z45 1) 18),Z3543,(R Z7100 u104 104),(R u18 (R u1 Z45 1) 18)⟩,⟨Z922,(R (R Z4788 u22 22) u86 86),Z922,Z922⟩,⟨Z1918,(R Z5493 u106 106),Z1918,Z1918⟩,⟨(R u49 Z2717 49),Z6270,(R u49 Z2717 49),(R u49 Z2717 49)⟩⟩,⟨⟨(R Z294 u86 86),Z3743,Z7347,(R Z294 u86 86)⟩,⟨(R (R Z1256 u17 17) u26 26),(R (R Z5073 u22 22) u86 86),(R (R Z1256 u17 17) u26 26),(R (R Z1256 u17 17) u26 26)⟩,⟨Z2104,Z5703,Z2104,Z2104⟩,⟨Z2971,Z6567,Z2971,Z2971⟩⟩,⟨⟨(R u76 Z499 76),(R Z4164 u106 106),(R Z7626 u108 108),(R u76 Z499 76)⟩,⟨Z1427,(R (R (R Z5206 u22 22) u84 84) u86 86),Z1427,Z1427⟩,⟨Z2321,Z5834,Z2321,Z2321⟩,⟨(R u127 Z3164 127),Z6730,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z710,Z4538,(R Z7748 u104 104),Z710⟩,⟨(R Z1628 u24 24),(R (R (R Z5345 u22 22) u86 86) u106 106),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨Z2479,Z6031,Z2479,Z2479⟩,⟨(R u127 Z3291 127),Z6931,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3615,Z7124,(R u65 Z118 65)⟩,⟨(R Z966 u84 84),(R Z4823 u26 26),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1935,(R Z5555 u26 26),Z1935,Z1935⟩,⟨(R u63 Z2808 63),Z6328,(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨(R u79 Z341 79),Z3810,(R Z7377 u104 104),(R u79 Z341 79)⟩,⟨Z1287,(R Z5095 u106 106),Z1287,Z1287⟩,⟨Z2139,(R Z5736 u106 106),Z2139,Z2139⟩,⟨Z3013,(R Z6612 u108 108),Z3013,Z3013⟩⟩,⟨⟨(R u76 Z593 76),(R Z4246 u84 84),(R Z7665 u118 118),(R u76 Z593 76)⟩,⟨Z1480,(R (R Z5261 u84 84) u106 106),Z1480,Z1480⟩,⟨Z2352,(R Z5850 u106 106),Z2352,Z2352⟩,⟨Z3210,Z6782,Z3210,Z3210⟩⟩,⟨⟨(R u15 Z728 15),Z4634,(R (R Z7780 u104 104) u118 118),(R u15 Z728 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5369 u22 22) u86 86),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2527 113),(R Z6084 u108 108),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3326,(R Z6987 u108 108),Z3326,Z3326⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3418,(R Z7016 u104 104),(R u1 Z9 1)⟩,⟨(R u79 Z755 79),Z4696,(R (R Z7823 u104 104) u108 108),(R u79 Z755 79)⟩,⟨(R u100 Z1797 100),(R (R (R Z5399 u22 22) u86 86) u106 106),(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R u49 (R u18 Z2551 18) 49),Z6138,(R u49 (R u18 Z2551 18) 49),(R u49 (R u18 Z2551 18) 49)⟩⟩,⟨⟨(R u1 Z200 1),Z3665,(R Z7158 u108 108),(R u1 Z200 1)⟩,⟨(R Z1074 u86 86),Z4877,(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z1978,(R Z5591 u106 106),Z1978,Z1978⟩,⟨Z2873,(R Z6476 u108 108),Z2873,Z2873⟩⟩,⟨⟨Z406,Z3868,Z7449,Z406⟩,⟨Z1356,Z5168,Z1356,Z1356⟩,⟨Z2191,(R Z5800 u106 106),Z2191,Z2191⟩,⟨Z3068,(R Z6656 u108 108),Z3068,Z3068⟩⟩,⟨⟨(R u79 Z648 79),(R (R Z4298 u22 22) u86 86),Z7696,(R u79 Z648 79)⟩,⟨(R (R Z1526 u22 22) u26 26),(R Z5307 u84 84),(R (R Z1526 u22 22) u26 26),(R (R Z1526 u22 22) u26 26)⟩,⟨Z2377,Z5915,Z2377,Z2377⟩,⟨(R u63 Z3244 63),(R Z6856 u104 104),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3496,(R Z7063 u108 108),(R u65 Z32 65)⟩,⟨(R u79 Z792 79),(R (R (R Z4768 u22 22) u84 84) u86 86),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z1896,(R (R Z5417 u22 22) u86 86),Z1896,Z1896⟩,⟨(R u116 Z2678 116),Z6167,(R u116 Z2678 116),(R u116 Z2678 116)⟩⟩,⟨⟨Z258,Z3710,Z7331,Z258⟩,⟨(R u88 Z1217 88),Z4897,(R u88 Z1217 88),(R u88 Z1217 88)⟩,⟨Z2038,Z5639,Z2038,Z2038⟩,⟨(R u113 Z2943 113),Z6547,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨Z455,Z4034,(R Z7592 u108 108),Z455⟩,⟨Z1394,(R (R (R Z5193 u22 22) u84 84) u86 86),Z1394,Z1394⟩,⟨Z2243,(R Z5821 u106 106),Z2243,Z2243⟩,⟨(R u116 Z3115 116),(R Z6688 u108 108),(R u116 Z3115 116),(R u116 Z3115 116)⟩⟩,⟨⟨Z694,Z4436,Z7729,Z694⟩,⟨(R Z1552 u86 86),(R (R (R Z5331 u22 22) u26 26) u86 86),(R Z1552 u86 86),(R Z1552 u86 86)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6007,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3263 127),Z6889,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3572,Z7108,(R u65 Z66 65)⟩,⟨Z926,(R (R Z4795 u22 22) u86 86),Z926,Z926⟩,⟨Z1923,(R Z5510 u26 26),Z1923,Z1923⟩,⟨(R u113 Z2743 113),Z6278,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R Z298 u86 86),Z3758,Z7352,(R Z298 u86 86)⟩,⟨(R Z1261 u17 17),(R (R Z5077 u22 22) u86 86),(R Z1261 u17 17),(R Z1261 u17 17)⟩,⟨Z2109,Z5721,Z2109,Z2109⟩,⟨(R Z2988 u26 26),(R Z6583 u108 108),(R Z2988 u26 26),(R Z2988 u26 26)⟩⟩,⟨⟨(R u15 Z530 15),Z4176,(R Z7636 u104 104),(R u15 Z530 15)⟩,⟨(R u76 Z1436 76),(R (R Z5226 u26 26) u84 84),(R u76 Z1436 76),(R u76 Z1436 76)⟩,⟨Z2329,(R Z5838 u106 106),Z2329,Z2329⟩,⟨Z3177,Z6740,Z3177,Z3177⟩⟩,⟨⟨Z714,Z4592,(R Z7753 u104 104),Z714⟩,⟨(R u88 Z1643 88),(R (R Z5351 u22 22) u86 86),(R u88 Z1643 88),(R u88 Z1643 88)⟩,⟨(R Z2503 u108 108),Z6050,(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨(R u127 Z3295 127),Z6970,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3619,Z7129,(R u65 Z129 65)⟩,⟨(R u18 Z973 18),Z4836,(R u18 Z973 18),(R u18 Z973 18)⟩,⟨Z1939,(R Z5560 u26 26),Z1939,Z1939⟩,⟨(R u63 Z2820 63),Z6348,(R u63 Z2820 63),(R u63 Z2820 63)⟩⟩,⟨⟨Z349,Z3823,(R Z7382 u104 104),Z349⟩,⟨Z1320,(R Z5106 u26 26),Z1320,Z1320⟩,⟨Z2143,Z5740,Z2143,Z2143⟩,⟨(R Z3017 u106 106),(R Z6624 u118 118),(R Z3017 u106 106),(R Z3017 u106 106)⟩⟩,⟨⟨(R u76 Z603 76),(R (R (R Z4259 u22 22) u26 26) u86 86),(R Z7672 u104 104),(R u76 Z603 76)⟩,⟨Z1490,(R Z5281 u84 84),Z1490,Z1490⟩,⟨Z2357,Z5855,Z2357,Z2357⟩,⟨Z3219,(R Z6811 u104 104),Z3219,Z3219⟩⟩,⟨⟨(R u15 Z734 15),(R Z4654 u106 106),Z7786,(R u15 Z734 15)⟩,⟨(R Z1734 u36 36),(R (R Z5382 u22 22) u86 86),(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R u113 Z2531 113),(R Z6096 u118 118),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3352,Z6993,Z3352,Z3352⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3452,(R Z7021 u104 104),(R u65 Z20 65)⟩,⟨(R u15 Z761 15),Z4714,(R Z7829 u104 104),(R u15 Z761 15)⟩,⟨Z1817,(R (R Z5404 u22 22) u86 86),Z1817,Z1817⟩,⟨Z2594,Z6146,Z2594,Z2594⟩⟩,⟨⟨Z218,Z3682,(R (R Z7165 u108 108) u118 118),Z218⟩,⟨Z1142,(R Z4883 u106 106),Z1142,Z1142⟩,⟨Z2002,Z5617,Z2002,Z2002⟩,⟨(R (R Z2884 u24 24) u52 52),(R Z6506 u104 104),(R (R Z2884 u24 24) u52 52),(R (R Z2884 u24 24) u52 52)⟩⟩,⟨⟨(R u1 Z420 1),Z3879,(R Z7470 u104 104),(R u1 Z420 1)⟩,⟨Z1370,(R Z5174 u106 106),Z1370,Z1370⟩,⟨Z2210,Z5805,Z2210,Z2210⟩,⟨Z3084,(R Z6668 u118 118),Z3084,Z3084⟩⟩,⟨⟨(R u79 Z659 79),(R (R Z4304 u22 22) u86 86),Z7708,(R u79 Z659 79)⟩,⟨Z1532,(R (R Z5314 u22 22) u86 86),Z1532,Z1532⟩,⟨Z2384,Z5951,Z2384,Z2384⟩,⟨(R u127 Z3250 127),(R (R Z6864 u104 104) u108 108),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3517,Z7071,(R u1 Z37 1)⟩,⟨(R u113 (R u65 Z856 65) 113),(R Z4775 u84 84),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1901,Z5453,Z1901,Z1901⟩,⟨(R u116 (R u100 Z2685 100) 116),Z6246,(R u116 (R u100 Z2685 100) 116),(R u116 (R u100 Z2685 100) 116)⟩⟩,⟨⟨(R Z272 u22 22),Z3725,(R Z7336 u104 104),(R Z272 u22 22)⟩,⟨(R u88 (R (R Z1230 u84 84) u86 86) 88),(R (R Z5059 u26 26) u84 84),(R u88 (R (R Z1230 u84 84) u86 86) 88),(R u88 (R (R Z1230 u84 84) u86 86) 88)⟩,⟨Z2045,Z5661,Z2045,Z2045⟩,⟨(R u113 Z2953 113),(R Z6552 u108 108),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R (R Z482 u12 12) u26 26),(R (R Z4127 u22 22) u86 86),(R Z7605 u104 104),(R (R Z482 u12 12) u26 26)⟩,⟨Z1412,(R (R (R Z5197 u22 22) u84 84) u86 86),Z1412,Z1412⟩,⟨(R (R Z2264 u12 12) u36 36),Z5825,(R (R Z2264 u12 12) u36 36),(R (R Z2264 u12 12) u36 36)⟩,⟨(R u63 Z3128 63),Z6700,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z702,Z4470,(R Z7739 u118 118),Z702⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R (R Z5335 u22 22) u26 26) u86 86),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6015,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u63 Z3267 63),(R Z6896 u108 108),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩⟩,⟨⟨⟨Z88,Z3587,(R Z7116 u118 118),Z88⟩,⟨(R Z940 u17 17),(R Z4806 u106 106),(R Z940 u17 17),(R Z940 u17 17)⟩,⟨Z1927,(R Z5531 u26 26),Z1927,Z1927⟩,⟨Z2767,Z6291,Z2767,Z2767⟩⟩,⟨⟨(R u15 Z309 15),Z3762,(R Z7357 u108 108),(R u15 Z309 15)⟩,⟨Z1267,(R (R Z5082 u22 22) u86 86),Z1267,Z1267⟩,⟨Z2128,Z5727,Z2128,Z2128⟩,⟨Z2992,(R Z6595 u118 118),Z2992,Z2992⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),(R (R (R Z4191 u22 22) u84 84) u86 86),(R Z7645 u104 104),(R u79 (R u76 Z543 76) 79)⟩,⟨Z1452,(R (R Z5234 u26 26) u84 84),Z1452,Z1452⟩,⟨Z2343,(R Z5842 u106 106),Z2343,Z2343⟩,⟨Z3189,Z6747,Z3189,Z3189⟩⟩,⟨⟨Z718,Z4606,Z7758,Z718⟩,⟨(R u88 Z1650 88),(R (R Z5359 u22 22) u86 86),(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R u49 Z2510 49),Z6064,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u127 Z3299 127),(R Z6977 u108 108),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3635,Z7133,(R Z162 u12 12)⟩,⟨Z1037,Z4850,Z1037,Z1037⟩,⟨Z1943,(R Z5565 u26 26),Z1943,Z1943⟩,⟨(R u127 Z2834 127),Z6412,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨Z368,Z3832,(R Z7391 u108 108),Z368⟩,⟨Z1327,(R Z5131 u106 106),Z1327,Z1327⟩,⟨Z2147,Z5749,Z2147,Z2147⟩,⟨(R u63 Z3025 63),(R Z6632 u104 104),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R (R u76 Z613 76) u108 108),(R (R Z4266 u22 22) u86 86),(R (R Z7680 u108 108) u118 118),(R (R u76 Z613 76) u108 108)⟩,⟨Z1495,(R (R Z5285 u84 84) u106 106),Z1495,Z1495⟩,⟨Z2361,Z5859,Z2361,Z2361⟩,⟨Z3226,(R Z6822 u104 104),Z3226,Z3226⟩⟩,⟨⟨(R u79 Z743 79),(R Z4660 u106 106),(R Z7799 u104 104),(R u79 Z743 79)⟩,⟨(R u100 Z1750 100),(R (R Z5386 u22 22) u86 86),(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨(R u113 Z2535 113),Z6106,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3372,Z6997,Z3372,Z3372⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3460,(R (R Z7029 u108 108) u118 118),(R u65 Z24 65)⟩,⟨(R u15 Z768 15),(R Z4751 u84 84),(R Z7836 u108 108),(R u15 Z768 15)⟩,⟨(R u116 (R u100 Z1860 100) 116),(R (R Z5408 u22 22) u86 86),(R u116 (R u100 Z1860 100) 116),(R u116 (R u100 Z1860 100) 116)⟩,⟨(R u116 (R u113 Z2621 113) 116),(R Z6151 u108 108),(R u116 (R u113 Z2621 113) 116),(R u116 (R u113 Z2621 113) 116)⟩⟩,⟨⟨(R u65 Z227 65),Z3690,(R Z7172 u118 118),(R u65 Z227 65)⟩,⟨(R u88 Z1158 88),(R Z4887 u106 106),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨(R Z2024 u104 104),Z5623,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨Z2912,Z6536,Z2912,Z2912⟩⟩,⟨⟨(R u65 Z437 65),Z3885,(R Z7488 u118 118),(R u65 Z437 65)⟩,⟨Z1381,Z5178,Z1381,Z1381⟩,⟨Z2229,Z5811,Z2229,Z2229⟩,⟨Z3094,(R Z6674 u108 108),Z3094,Z3094⟩⟩,⟨⟨Z677,(R (R Z4312 u22 22) u86 86),(R Z7717 u104 104),Z677⟩,⟨Z1539,(R (R (R Z5320 u22 22) u86 86) u106 106),Z1539,Z1539⟩,⟨Z2394,Z5966,Z2394,Z2394⟩,⟨(R u127 Z3254 127),(R Z6869 u108 108),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z41 1) 18),Z3536,(R Z7080 u118 118),(R u18 (R u1 Z41 1) 18)⟩,⟨(R (R u18 (R Z887 u17 17) 18) u22 22),(R Z4781 u84 84),(R (R u18 (R Z887 u17 17) 18) u22 22),(R (R u18 (R Z887 u17 17) 18) u22 22)⟩,⟨Z1911,(R Z5488 u106 106),Z1911,Z1911⟩,⟨Z2700,Z6256,Z2700,Z2700⟩⟩,⟨⟨Z284,Z3733,Z7342,Z284⟩,⟨(R u88 (R (R Z1234 u84 84) u86 86) 88),(R Z5067 u84 84),(R u88 (R (R Z1234 u84 84) u86 86) 88),(R u88 (R (R Z1234 u84 84) u86 86) 88)⟩,⟨(R Z2052 u36 36),(R Z5692 u106 106),(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨Z2961,(R Z6562 u118 118),Z2961,Z2961⟩⟩,⟨⟨(R u76 Z486 76),Z4146,(R Z7614 u104 104),(R u76 Z486 76)⟩,⟨Z1421,(R (R (R Z5202 u22 22) u84 84) u86 86),Z1421,Z1421⟩,⟨Z2316,Z5830,Z2316,Z2316⟩,⟨(R u127 Z3153 127),Z6715,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z706,Z4510,(R Z7743 u108 108),Z706⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R (R Z5339 u22 22) u26 26) u86 86),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2465,Z6026,Z2465,Z2465⟩,⟨(R u63 Z3271 63),Z6922,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3598,Z7120,(R u1 Z104 1)⟩,⟨Z961,(R (R Z4819 u26 26) u106 106),Z961,Z961⟩,⟨Z1931,(R Z5538 u26 26),Z1931,Z1931⟩,⟨(R Z2777 u22 22),Z6310,(R Z2777 u22 22),(R Z2777 u22 22)⟩⟩,⟨⟨(R u79 Z331 79),Z3767,(R Z7363 u104 104),(R u79 Z331 79)⟩,⟨Z1282,(R (R Z5086 u22 22) u86 86),Z1282,Z1282⟩,⟨(R Z2134 u106 106),(R Z5732 u106 106),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨Z3004,(R Z6604 u104 104),Z3004,Z3004⟩⟩,⟨⟨(R u79 Z551 79),(R (R Z4228 u84 84) u106 106),(R Z7650 u118 118),(R u79 Z551 79)⟩,⟨Z1470,(R (R Z5251 u84 84) u106 106),Z1470,Z1470⟩,⟨Z2348,(R Z5846 u106 106),Z2348,Z2348⟩,⟨Z3197,Z6773,Z3197,Z3197⟩⟩,⟨⟨Z722,Z4616,(R Z7764 u118 118),Z722⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5364 u22 22) u86 86),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2518 49),Z6079,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3320,Z6982,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R (R Z167 u12 12) u36 36),Z3642,(R Z7140 u108 108),(R (R Z167 u12 12) u36 36)⟩,⟨(R (R Z1046 u17 17) u22 22),Z4857,(R (R Z1046 u17 17) u22 22),(R (R Z1046 u17 17) u22 22)⟩,⟨Z1959,(R (R Z5569 u26 26) u106 106),Z1959,Z1959⟩,⟨(R u127 Z2846 127),Z6436,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R Z377 u24 24),Z3849,(R Z7421 u118 118),(R Z377 u24 24)⟩,⟨(R Z1336 u82 82),(R Z5158 u106 106),(R Z1336 u82 82),(R Z1336 u82 82)⟩,⟨Z2151,Z5792,Z2151,Z2151⟩,⟨(R u127 Z3049 127),(R Z6639 u104 104),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R (R u76 Z617 76) u108 108),(R (R Z4280 u22 22) u86 86),(R Z7687 u118 118),(R (R u76 Z617 76) u108 108)⟩,⟨Z1500,(R Z5291 u84 84),Z1500,Z1500⟩,⟨Z2365,Z5863,Z2365,Z2365⟩,⟨(R u63 Z3232 63),(R Z6834 u108 108),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u79 Z747 79),(R Z4672 u106 106),Z7807,(R u79 Z747 79)⟩,⟨Z1782,(R (R (R Z5390 u22 22) u86 86) u106 106),Z1782,Z1782⟩,⟨(R u113 Z2539 113),Z6118,(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨Z3380,(R Z7002 u104 104),Z3380,Z3380⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3412,(R Z7011 u108 108),(R u1 Z5 1)⟩,⟨(R u79 Z752 79),Z4688,(R Z7819 u104 104),(R u79 Z752 79)⟩,⟨(R Z1789 u36 36),(R (R Z5396 u22 22) u86 86),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u49 (R u18 Z2548 18) 49),Z6132,(R u49 (R u18 Z2548 18) 49),(R u49 (R u18 Z2548 18) 49)⟩⟩,⟨⟨(R u100 (R u76 Z182 76) 100),Z3651,(R Z7154 u104 104),(R u100 (R u76 Z182 76) 100)⟩,⟨(R Z1070 u86 86),Z4873,(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R (R Z1974 u104 104) u118 118),(R Z5580 u26 26),(R (R Z1974 u104 104) u118 118),(R (R Z1974 u104 104) u118 118)⟩,⟨Z2855,Z6456,Z2855,Z2855⟩⟩,⟨⟨(R u88 Z391 88),Z3862,Z7440,(R u88 Z391 88)⟩,⟨Z1341,(R Z5165 u106 106),Z1341,Z1341⟩,⟨Z2156,(R Z5797 u106 106),Z2156,Z2156⟩,⟨(R u127 Z3061 127),(R Z6652 u104 104),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u79 Z645 79),(R (R Z4290 u22 22) u86 86),(R Z7692 u108 108),(R u79 Z645 79)⟩,⟨(R (R Z1521 u22 22) u26 26),(R Z5299 u84 84),(R (R Z1521 u22 22) u26 26),(R (R Z1521 u22 22) u26 26)⟩,⟨Z2370,Z5883,Z2370,Z2370⟩,⟨(R u63 Z3239 63),Z6847,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3491,Z7058,(R u65 Z29 65)⟩,⟨(R u79 (R u76 Z789 76) 79),Z4763,(R (R Z7848 u108 108) u118 118),(R u79 (R u76 Z789 76) 79)⟩,⟨Z1892,(R (R Z5414 u22 22) u86 86),Z1892,Z1892⟩,⟨(R u113 Z2633 113),(R Z6162 u118 118),(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3703,Z7320,(R u65 Z239 65)⟩,⟨Z1171,Z4893,Z1171,Z1171⟩,⟨Z2032,(R Z5636 u106 106),Z2032,Z2032⟩,⟨(R u49 Z2930 49),(R Z6543 u104 104),(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u65 Z449 65),Z4018,Z7587,(R u65 Z449 65)⟩,⟨Z1390,Z5186,Z1390,Z1390⟩,⟨(R Z2238 u108 108),(R Z5818 u106 106),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u116 Z3106 116),(R (R Z6684 u108 108) u118 118),(R u116 Z3106 116),(R u116 Z3106 116)⟩⟩,⟨⟨Z691,(R Z4400 u26 26),(R (R Z7725 u108 108) u118 118),Z691⟩,⟨Z1549,(R (R (R Z5327 u22 22) u26 26) u86 86),Z1549,Z1549⟩,⟨(R Z2400 u106 106),Z5992,(R Z2400 u106 106),(R Z2400 u106 106)⟩,⟨(R u127 Z3259 127),Z6880,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3553,Z7101,(R u65 Z62 65)⟩,⟨Z923,(R (R Z4790 u22 22) u86 86),Z923,Z923⟩,⟨Z1919,Z5495,Z1919,Z1919⟩,⟨(R u49 Z2719 49),(R Z6274 u108 108),(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨Z295,Z3746,(R Z7348 u108 108),Z295⟩,⟨(R (R Z1257 u17 17) u26 26),(R (R (R Z5074 u22 22) u26 26) u86 86),(R (R Z1257 u17 17) u26 26),(R (R Z1257 u17 17) u26 26)⟩,⟨Z2105,Z5717,Z2105,Z2105⟩,⟨Z2977,Z6568,Z2977,Z2977⟩⟩,⟨⟨(R Z510 u106 106),Z4168,Z7629,(R Z510 u106 106)⟩,⟨(R u76 Z1430 76),(R (R (R Z5207 u22 22) u84 84) u86 86),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2326,Z5835,Z2326,Z2326⟩,⟨(R u127 Z3165 127),Z6736,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z711,Z4542,(R (R Z7749 u104 104) u108 108),Z711⟩,⟨Z1629,(R (R Z5348 u22 22) u86 86),Z1629,Z1629⟩,⟨Z2496,Z6032,Z2496,Z2496⟩,⟨(R u127 Z3292 127),(R Z6939 u104 104),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3616,(R Z7126 u118 118),(R u65 Z126 65)⟩,⟨(R Z967 u84 84),(R Z4825 u26 26),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1936,(R Z5556 u26 26),Z1936,Z1936⟩,⟨(R u63 Z2811 63),(R Z6330 u108 108),(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨(R u79 Z343 79),Z3813,(R (R Z7378 u104 104) u108 108),(R u79 Z343 79)⟩,⟨Z1315,(R Z5102 u26 26),Z1315,Z1315⟩,⟨Z2140,(R Z5737 u106 106),Z2140,Z2140⟩,⟨(R Z3014 u106 106),Z6615,(R Z3014 u106 106),(R Z3014 u106 106)⟩⟩,⟨⟨(R u76 Z594 76),(R (R Z4254 u22 22) u86 86),(R (R Z7668 u104 104) u108 108),(R u76 Z594 76)⟩,⟨Z1481,(R Z5264 u84 84),Z1481,Z1481⟩,⟨Z2353,(R Z5851 u106 106),Z2353,Z2353⟩,⟨Z3213,(R Z6786 u104 104),Z3213,Z3213⟩⟩,⟨⟨(R u15 Z730 15),Z4636,(R Z7781 u104 104),(R u15 Z730 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5370 u22 22) u86 86),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2528 113),Z6088,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3327,Z6988,Z3327,Z3327⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3420,(R (R Z7017 u104 104) u108 108),(R u1 Z12 1)⟩,⟨(R u79 Z757 79),Z4704,(R (R (R Z7825 u104 104) u108 108) u118 118),(R u79 Z757 79)⟩,⟨(R u100 Z1798 100),(R (R (R Z5400 u22 22) u86 86) u106 106),(R u100 Z1798 100),(R u100 Z1798 100)⟩,⟨(R u116 (R u113 Z2569 113) 116),Z6139,(R u116 (R u113 Z2569 113) 116),(R u116 (R u113 Z2569 113) 116)⟩⟩,⟨⟨(R u1 Z201 1),Z3668,Z7159,(R u1 Z201 1)⟩,⟨Z1075,Z4879,Z1075,Z1075⟩,⟨Z1980,Z5599,Z1980,Z1980⟩,⟨(R (R Z2881 u24 24) u52 52),Z6490,(R (R Z2881 u24 24) u52 52),(R (R Z2881 u24 24) u52 52)⟩⟩,⟨⟨(R u1 Z408 1),Z3874,(R Z7451 u118 118),(R u1 Z408 1)⟩,⟨Z1364,Z5170,Z1364,Z1364⟩,⟨Z2193,(R Z5801 u106 106),Z2193,Z2193⟩,⟨Z3071,Z6659,Z3071,Z3071⟩⟩,⟨⟨(R u79 Z656 79),(R (R Z4300 u22 22) u86 86),Z7697,(R u79 Z656 79)⟩,⟨Z1527,(R Z5308 u84 84),Z1527,Z1527⟩,⟨Z2378,(R Z5935 u108 108),Z2378,Z2378⟩,⟨(R u63 Z3247 63),Z6857,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3498,Z7064,(R u65 Z34 65)⟩,⟨(R u79 Z793 79),(R (R Z4770 u26 26) u84 84),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z1897,(R Z5422 u26 26),Z1897,Z1897⟩,⟨(R u116 (R u100 Z2679 100) 116),Z6168,(R u116 (R u100 Z2679 100) 116),(R u116 (R u100 Z2679 100) 116)⟩⟩,⟨⟨Z262,Z3716,Z7332,Z262⟩,⟨(R u88 Z1218 88),Z4898,(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨Z2039,Z5643,Z2039,Z2039⟩,⟨(R u113 Z2946 113),Z6548,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨Z459,Z4036,(R Z7595 u118 118),Z459⟩,⟨Z1399,(R (R (R (R Z5194 u22 22) u26 26) u84 84) u86 86),Z1399,Z1399⟩,⟨Z2245,(R Z5822 u106 106),Z2245,Z2245⟩,⟨(R Z3120 u108 108),(R Z6695 u118 118),(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨Z695,(R Z4444 u106 106),Z7733,Z695⟩,⟨Z1553,(R (R (R Z5332 u22 22) u26 26) u86 86),Z1553,Z1553⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6008,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3264,Z6890,Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3575,(R Z7111 u104 104),(R u65 Z68 65)⟩,⟨Z934,(R (R Z4796 u22 22) u86 86),Z934,Z934⟩,⟨Z1924,(R (R Z5514 u26 26) u106 106),Z1924,Z1924⟩,⟨(R u113 Z2744 113),Z6280,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R Z299 u86 86),Z3759,Z7354,(R Z299 u86 86)⟩,⟨Z1262,(R (R Z5079 u22 22) u86 86),Z1262,Z1262⟩,⟨Z2121,Z5723,Z2121,Z2121⟩,⟨(R Z2989 u26 26),(R Z6584 u108 108),(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨(R u15 Z531 15),Z4184,Z7639,(R u15 Z531 15)⟩,⟨(R u76 Z1439 76),(R (R Z5227 u26 26) u84 84),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨Z2330,(R Z5839 u106 106),Z2330,Z2330⟩,⟨Z3182,(R Z6741 u104 104),Z3182,Z3182⟩⟩,⟨⟨Z715,(R Z4596 u106 106),(R Z7754 u108 108),Z715⟩,⟨(R u88 Z1646 88),(R (R Z5352 u22 22) u86 86),(R u88 Z1646 88),(R u88 Z1646 88)⟩,⟨(R Z2504 u104 104),Z6054,(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨(R u127 Z3296 127),Z6971,(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3620,(R Z7130 u104 104),(R u65 Z130 65)⟩,⟨Z978,(R Z4842 u106 106),Z978,Z978⟩,⟨Z1940,(R Z5561 u26 26),Z1940,Z1940⟩,⟨(R u63 Z2823 63),Z6402,(R u63 Z2823 63),(R u63 Z2823 63)⟩⟩,⟨⟨Z353,Z3826,(R Z7383 u108 108),Z353⟩,⟨Z1321,(R (R Z5108 u26 26) u106 106),Z1321,Z1321⟩,⟨Z2144,Z5743,Z2144,Z2144⟩,⟨Z3018,Z6627,Z3018,Z3018⟩⟩,⟨⟨(R u76 Z605 76),(R (R (R Z4260 u22 22) u26 26) u86 86),(R Z7673 u108 108),(R u76 Z605 76)⟩,⟨Z1491,(R Z5282 u84 84),Z1491,Z1491⟩,⟨Z2358,Z5856,Z2358,Z2358⟩,⟨Z3222,Z6817,Z3222,Z3222⟩⟩,⟨⟨(R u15 Z735 15),(R Z4656 u106 106),(R Z7790 u108 108),(R u15 Z735 15)⟩,⟨(R Z1735 u36 36),(R (R (R Z5383 u22 22) u86 86) u106 106),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u113 Z2532 113),Z6098,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3357,(R Z6994 u104 104),Z3357,Z3357⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3455,(R Z7025 u118 118),(R u65 Z21 65)⟩,⟨(R u15 Z762 15),Z4716,(R (R Z7832 u104 104) u118 118),(R u15 Z762 15)⟩,⟨(R u116 (R u100 Z1847 100) 116),(R (R Z5405 u22 22) u86 86),(R u116 (R u100 Z1847 100) 116),(R u116 (R u100 Z1847 100) 116)⟩,⟨(R u49 Z2607 49),Z6147,(R u49 Z2607 49),(R u49 Z2607 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3684,(R Z7166 u108 108),(R u65 Z221 65)⟩,⟨(R Z1153 u24 24),(R Z4884 u106 106),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2003,(R Z5618 u106 106),Z2003,Z2003⟩,⟨(R (R Z2885 u24 24) u52 52),(R Z6507 u104 104),(R (R Z2885 u24 24) u52 52),(R (R Z2885 u24 24) u52 52)⟩⟩,⟨⟨(R u1 Z421 1),Z3880,(R (R Z7472 u104 104) u118 118),(R u1 Z421 1)⟩,⟨Z1371,(R Z5175 u106 106),Z1371,Z1371⟩,⟨Z2212,Z5806,Z2212,Z2212⟩,⟨Z3087,Z6670,Z3087,Z3087⟩⟩,⟨⟨(R u79 Z660 79),(R (R Z4306 u22 22) u86 86),(R (R Z7713 u104 104) u108 108),(R u79 Z660 79)⟩,⟨Z1533,(R (R Z5315 u22 22) u86 86),Z1533,Z1533⟩,⟨Z2388,Z5956,Z2388,Z2388⟩,⟨(R u127 Z3251 127),(R Z6865 u104 104),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z38 1) 18),Z3519,Z7072,(R u18 (R u1 Z38 1) 18)⟩,⟨(R u113 (R u65 Z857 65) 113),(R Z4776 u84 84),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1905,(R Z5457 u106 106),Z1905,Z1905⟩,⟨(R u116 (R u100 Z2687 100) 116),Z6250,(R u116 (R u100 Z2687 100) 116),(R u116 (R u100 Z2687 100) 116)⟩⟩,⟨⟨Z275,Z3726,(R Z7338 u108 108),Z275⟩,⟨(R u88 (R (R Z1231 u84 84) u86 86) 88),(R Z5061 u84 84),(R u88 (R (R Z1231 u84 84) u86 86) 88),(R u88 (R (R Z1231 u84 84) u86 86) 88)⟩,⟨Z2046,Z5685,Z2046,Z2046⟩,⟨(R u113 Z2955 113),Z6554,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R (R Z483 u12 12) u26 26),(R (R Z4128 u22 22) u86 86),Z7611,(R (R Z483 u12 12) u26 26)⟩,⟨(R (R Z1417 u12 12) u26 26),(R (R (R Z5199 u22 22) u84 84) u86 86),(R (R Z1417 u12 12) u26 26),(R (R Z1417 u12 12) u26 26)⟩,⟨(R (R Z2267 u12 12) u36 36),Z5826,(R (R Z2267 u12 12) u36 36),(R (R Z2267 u12 12) u36 36)⟩,⟨(R u63 Z3140 63),(R Z6711 u118 118),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z703,Z4480,Z7740,Z703⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R (R Z5336 u22 22) u26 26) u86 86),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6016,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u63 Z3268 63),Z6900,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3589,Z7117,(R u1 Z91 1)⟩,⟨(R Z941 u17 17),(R Z4815 u26 26),(R Z941 u17 17),(R Z941 u17 17)⟩,⟨Z1928,(R Z5533 u26 26),Z1928,Z1928⟩,⟨Z2774,Z6292,Z2774,Z2774⟩⟩,⟨⟨(R u15 Z314 15),Z3763,(R Z7360 u118 118),(R u15 Z314 15)⟩,⟨Z1268,(R (R Z5083 u22 22) u86 86),Z1268,Z1268⟩,⟨(R Z2130 u106 106),Z5728,(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨Z2995,Z6599,Z2995,Z2995⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),(R (R Z4200 u26 26) u84 84),Z7646,(R u79 (R u76 Z544 76) 79)⟩,⟨Z1456,(R Z5238 u84 84),Z1456,Z1456⟩,⟨Z2344,(R Z5843 u106 106),Z2344,Z2344⟩,⟨Z3194,Z6768,Z3194,Z3194⟩⟩,⟨⟨Z719,Z4608,(R Z7759 u108 108),Z719⟩,⟨Z1655,(R (R Z5360 u22 22) u86 86),Z1655,Z1655⟩,⟨(R u49 Z2511 49),Z6070,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u127 Z3300 127),Z6978,(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),Z3637,(R Z7135 u118 118),(R (R Z163 u12 12) u36 36)⟩,⟨Z1038,Z4851,Z1038,Z1038⟩,⟨Z1944,(R (R Z5566 u26 26) u106 106),Z1944,Z1944⟩,⟨(R u127 Z2837 127),(R Z6422 u104 104),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R Z374 u24 24),Z3842,Z7394,(R Z374 u24 24)⟩,⟨Z1330,(R Z5141 u106 106),Z1330,Z1330⟩,⟨Z2148,(R Z5789 u106 106),Z2148,Z2148⟩,⟨(R u63 Z3036 63),(R (R Z6634 u104 104) u108 108),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R (R u76 Z614 76) u108 108),(R (R Z4270 u22 22) u86 86),(R Z7681 u108 108),(R (R u76 Z614 76) u108 108)⟩,⟨Z1496,(R Z5288 u84 84),Z1496,Z1496⟩,⟨Z2362,Z5860,Z2362,Z2362⟩,⟨(R Z3227 u118 118),(R Z6824 u108 108),(R Z3227 u118 118),(R Z3227 u118 118)⟩⟩,⟨⟨(R u79 Z744 79),(R Z4662 u106 106),(R (R Z7801 u104 104) u118 118),(R u79 Z744 79)⟩,⟨(R u100 Z1751 100),(R (R Z5387 u22 22) u86 86),(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨(R u113 Z2536 113),Z6108,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3375,(R Z6999 u118 118),Z3375,Z3375⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3464,(R Z7032 u118 118),(R u65 Z25 65)⟩,⟨(R u79 (R u76 Z785 76) 79),(R (R Z4752 u22 22) u86 86),Z7839,(R u79 (R u76 Z785 76) 79)⟩,⟨(R (R (R u100 Z1866 100) u104 104) u108 108),(R (R Z5409 u22 22) u86 86),(R (R (R u100 Z1866 100) u104 104) u108 108),(R (R (R u100 Z1866 100) u104 104) u108 108)⟩,⟨(R u116 (R u113 Z2622 113) 116),(R Z6152 u108 108),(R u116 (R u113 Z2622 113) 116),(R u116 (R u113 Z2622 113) 116)⟩⟩,⟨⟨(R u65 Z232 65),Z3691,Z7295,(R u65 Z232 65)⟩,⟨(R u88 Z1159 88),(R Z4888 u106 106),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨(R Z2025 u104 104),Z5626,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u49 Z2914 49),Z6538,(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨(R u65 Z440 65),Z3886,Z7577,(R u65 Z440 65)⟩,⟨Z1382,Z5179,Z1382,Z1382⟩,⟨Z2230,Z5812,Z2230,Z2230⟩,⟨(R Z3095 u52 52),(R Z6675 u108 108),(R Z3095 u52 52),(R Z3095 u52 52)⟩⟩,⟨⟨Z683,Z4336,(R Z7718 u108 108),Z683⟩,⟨Z1542,(R (R Z5323 u22 22) u86 86),Z1542,Z1542⟩,⟨(R Z2395 u106 106),Z5978,(R Z2395 u106 106),(R Z2395 u106 106)⟩,⟨(R u127 Z3255 127),Z6873,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3538,Z7081,(R u1 Z42 1)⟩,⟨(R (R u18 (R Z888 u17 17) 18) u26 26),(R Z4782 u84 84),(R (R u18 (R Z888 u17 17) 18) u26 26),(R (R u18 (R Z888 u17 17) 18) u26 26)⟩,⟨Z1912,(R Z5489 u106 106),Z1912,Z1912⟩,⟨(R u49 Z2706 49),Z6258,(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨Z286,Z3735,Z7343,Z286⟩,⟨Z1235,(R Z5068 u84 84),Z1235,Z1235⟩,⟨Z2083,Z5693,Z2083,Z2083⟩,⟨Z2965,(R Z6563 u118 118),Z2965,Z2965⟩⟩,⟨⟨(R u76 Z488 76),Z4156,(R (R Z7616 u104 104) u118 118),(R u76 Z488 76)⟩,⟨(R u76 Z1423 76),(R (R (R Z5203 u22 22) u84 84) u86 86),(R u76 Z1423 76),(R u76 Z1423 76)⟩,⟨Z2317,Z5831,Z2317,Z2317⟩,⟨(R u127 Z3154 127),Z6719,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z707,Z4518,Z7744,Z707⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R Z5340 u22 22) u86 86),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z2471,Z6027,Z2471,Z2471⟩,⟨(R u63 Z3272 63),(R Z6925 u104 104),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3602,(R Z7121 u104 104),(R u65 Z115 65)⟩,⟨Z962,(R Z4820 u26 26),Z962,Z962⟩,⟨Z1932,(R Z5539 u26 26),Z1932,Z1932⟩,⟨(R Z2778 u22 22),Z6311,(R Z2778 u22 22),(R Z2778 u22 22)⟩⟩,⟨⟨(R u79 Z334 79),Z3771,(R Z7365 u108 108),(R u79 Z334 79)⟩,⟨Z1283,(R (R Z5087 u22 22) u86 86),Z1283,Z1283⟩,⟨Z2135,(R Z5733 u106 106),Z2135,Z2135⟩,⟨Z3006,Z6608,Z3006,Z3006⟩⟩,⟨⟨(R u79 Z555 79),(R Z4238 u84 84),Z7651,(R u79 Z555 79)⟩,⟨Z1471,(R Z5254 u84 84),Z1471,Z1471⟩,⟨Z2349,(R Z5847 u106 106),Z2349,Z2349⟩,⟨Z3200,(R Z6774 u108 108),Z3200,Z3200⟩⟩,⟨⟨Z723,Z4620,Z7765,Z723⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5365 u22 22) u86 86),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 (R Z2524 u17 17) 49),Z6080,(R u49 (R Z2524 u17 17) 49),(R u49 (R Z2524 u17 17) 49)⟩,⟨Z3321,Z6983,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u76 Z172 76),Z3644,Z7144,(R u76 Z172 76)⟩,⟨(R (R Z1048 u17 17) u22 22),Z4868,(R (R Z1048 u17 17) u22 22),(R (R Z1048 u17 17) u22 22)⟩,⟨Z1968,(R (R Z5571 u26 26) u106 106),Z1968,Z1968⟩,⟨(R u127 Z2847 127),(R Z6442 u118 118),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R Z378 u24 24),Z3854,Z7422,(R Z378 u24 24)⟩,⟨Z1337,Z5159,Z1337,Z1337⟩,⟨Z2152,Z5793,Z2152,Z2152⟩,⟨(R u127 Z3050 127),(R Z6640 u104 104),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z618,(R (R Z4282 u22 22) u86 86),Z7688,Z618⟩,⟨Z1503,(R (R Z5292 u84 84) u106 106),Z1503,Z1503⟩,⟨Z2366,Z5864,Z2366,Z2366⟩,⟨(R u63 Z3233 63),Z6838,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u79 Z748 79),Z4676,(R Z7808 u108 108),(R u79 Z748 79)⟩,⟨Z1783,(R (R Z5391 u22 22) u86 86),Z1783,Z1783⟩,⟨(R u113 Z2540 113),Z6122,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3392,(R Z7004 u108 108),Z3392,Z3392⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3415,Z7012,(R u1 Z7 1)⟩,⟨(R u79 Z753 79),Z4692,(R (R Z7821 u104 104) u118 118),(R u79 Z753 79)⟩,⟨Z1791,(R (R (R Z5397 u22 22) u86 86) u106 106),Z1791,Z1791⟩,⟨(R u49 Z2549 49),Z6135,(R u49 Z2549 49),(R u49 Z2549 49)⟩⟩,⟨⟨(R u100 (R u76 Z185 76) 100),Z3661,(R (R Z7156 u104 104) u118 118),(R u100 (R u76 Z185 76) 100)⟩,⟨(R Z1071 u86 86),Z4874,(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨(R Z1975 u118 118),(R Z5581 u26 26),(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨Z2859,Z6470,Z2859,Z2859⟩⟩,⟨⟨(R u88 Z393 88),Z3864,(R Z7446 u104 104),(R u88 Z393 88)⟩,⟨Z1343,Z5166,Z1343,Z1343⟩,⟨Z2159,(R Z5798 u106 106),Z2159,Z2159⟩,⟨(R u127 Z3062 127),(R Z6654 u108 108),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u79 Z646 79),(R (R Z4292 u22 22) u86 86),Z7693,(R u79 Z646 79)⟩,⟨(R (R Z1522 u22 22) u26 26),(R Z5301 u84 84),(R (R Z1522 u22 22) u26 26),(R (R Z1522 u22 22) u26 26)⟩,⟨Z2372,Z5895,Z2372,Z2372⟩,⟨(R u63 Z3241 63),Z6848,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3493,(R Z7061 u104 104),(R u65 Z30 65)⟩,⟨(R u79 (R u76 Z790 76) 79),Z4764,(R u79 (R u76 Z790 76) 79),(R u79 (R u76 Z790 76) 79)⟩,⟨Z1893,(R (R Z5415 u22 22) u86 86),Z1893,Z1893⟩,⟨(R u113 Z2635 113),(R Z6163 u118 118),(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨Z244,Z3704,Z7321,Z244⟩,⟨Z1181,Z4894,Z1181,Z1181⟩,⟨Z2033,(R Z5637 u106 106),Z2033,Z2033⟩,⟨(R u49 Z2932 49),(R Z6544 u104 104),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u65 Z450 65),(R Z4023 u106 106),(R Z7590 u104 104),(R u65 Z450 65)⟩,⟨Z1392,Z5188,Z1392,Z1392⟩,⟨(R Z2240 u108 108),(R Z5819 u106 106),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u116 Z3108 116),(R Z6686 u108 108),(R u116 Z3108 116),(R u116 Z3108 116)⟩⟩,⟨⟨Z692,(R Z4408 u26 26),(R Z7726 u108 108),Z692⟩,⟨(R Z1550 u86 86),(R (R (R Z5328 u22 22) u26 26) u86 86),(R Z1550 u86 86),(R Z1550 u86 86)⟩,⟨Z2401,(R Z6003 u104 104),Z2401,Z2401⟩,⟨(R u127 Z3260 127),(R Z6883 u118 118),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3559,Z7106,(R u65 Z63 65)⟩,⟨Z924,(R (R Z4791 u22 22) u86 86),Z924,Z924⟩,⟨Z1920,Z5499,Z1920,Z1920⟩,⟨(R u113 Z2738 113),(R Z6275 u108 108),(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R Z296 u86 86),Z3749,Z7349,(R Z296 u86 86)⟩,⟨(R (R Z1259 u17 17) u26 26),(R (R Z5075 u22 22) u86 86),(R (R Z1259 u17 17) u26 26),(R (R Z1259 u17 17) u26 26)⟩,⟨Z2107,(R Z5718 u106 106),Z2107,Z2107⟩,⟨Z2979,(R Z6575 u104 104),Z2979,Z2979⟩⟩,⟨⟨Z512,Z4170,(R Z7632 u118 118),Z512⟩,⟨(R u76 Z1432 76),(R (R Z5222 u26 26) u84 84),(R u76 Z1432 76),(R u76 Z1432 76)⟩,⟨Z2327,Z5836,Z2327,Z2327⟩,⟨(R u127 Z3166 127),Z6737,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z712,Z4550,(R Z7750 u104 104),Z712⟩,⟨(R Z1630 u24 24),(R (R Z5349 u22 22) u86 86),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R (R Z2501 u104 104) u108 108),Z6038,(R (R Z2501 u104 104) u108 108),(R (R Z2501 u104 104) u108 108)⟩,⟨(R u127 Z3293 127),(R Z6964 u104 104),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3617,Z7127,(R u65 Z127 65)⟩,⟨Z969,Z4827,Z969,Z969⟩,⟨Z1937,(R Z5558 u26 26),Z1937,Z1937⟩,⟨(R u63 Z2814 63),Z6336,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u79 Z344 79),Z3816,(R Z7379 u104 104),(R u79 Z344 79)⟩,⟨Z1317,(R Z5103 u26 26),Z1317,Z1317⟩,⟨Z2141,Z5738,Z2141,Z2141⟩,⟨(R Z3015 u106 106),Z6616,(R Z3015 u106 106),(R Z3015 u106 106)⟩⟩,⟨⟨(R u76 Z599 76),(R (R Z4255 u22 22) u86 86),(R Z7669 u104 104),(R u76 Z599 76)⟩,⟨Z1482,(R Z5277 u84 84),Z1482,Z1482⟩,⟨Z2354,(R Z5852 u106 106),Z2354,Z2354⟩,⟨Z3215,(R Z6788 u108 108),Z3215,Z3215⟩⟩,⟨⟨(R u15 Z731 15),Z4638,(R Z7782 u108 108),(R u15 Z731 15)⟩,⟨Z1712,(R (R Z5371 u22 22) u86 86),Z1712,Z1712⟩,⟨(R u113 Z2529 113),(R Z6094 u118 118),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3328,(R Z6990 u118 118),Z3328,Z3328⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u17 17),Z3425,(R Z7018 u104 104),(R (R u1 Z18 1) u17 17)⟩,⟨Z758,Z4710,(R (R Z7826 u104 104) u108 108),Z758⟩,⟨(R u100 Z1799 100),(R (R (R Z5401 u22 22) u86 86) u106 106),(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u116 (R u113 Z2570 113) 116),Z6140,(R u116 (R u113 Z2570 113) 116),(R u116 (R u113 Z2570 113) 116)⟩⟩,⟨⟨(R u1 Z211 1),Z3670,Z7162,(R u1 Z211 1)⟩,⟨Z1129,Z4880,Z1129,Z1129⟩,⟨Z1983,Z5600,Z1983,Z1983⟩,⟨(R (R Z2882 u24 24) u52 52),Z6494,(R (R Z2882 u24 24) u52 52),(R (R Z2882 u24 24) u52 52)⟩⟩,⟨⟨(R u1 Z414 1),Z3875,Z7452,(R u1 Z414 1)⟩,⟨Z1366,(R Z5172 u106 106),Z1366,Z1366⟩,⟨Z2197,Z5803,Z2197,Z2197⟩,⟨Z3074,Z6660,Z3074,Z3074⟩⟩,⟨⟨(R u79 Z657 79),(R (R Z4302 u22 22) u86 86),(R Z7698 u104 104),(R u79 Z657 79)⟩,⟨Z1529,(R Z5309 u84 84),Z1529,Z1529⟩,⟨Z2382,Z5938,Z2382,Z2382⟩,⟨(R u127 Z3248 127),(R Z6858 u108 108),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩⟩,⟨⟨⟨Z35,Z3500,Z7067,Z35⟩,⟨(R u79 Z794 79),(R Z4771 u84 84),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨Z1899,(R (R Z5424 u26 26) u106 106),Z1899,Z1899⟩,⟨(R u116 (R u100 Z2681 100) 116),Z6234,(R u116 (R u100 Z2681 100) 116),(R u116 (R u100 Z2681 100) 116)⟩⟩,⟨⟨(R Z268 u22 22),Z3718,Z7333,(R Z268 u22 22)⟩,⟨(R u88 Z1228 88),Z4899,(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨Z2040,(R Z5656 u106 106),Z2040,Z2040⟩,⟨(R u113 Z2947 113),(R Z6550 u108 108),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨Z477,(R Z4122 u84 84),Z7596,Z477⟩,⟨Z1401,(R (R (R Z5195 u22 22) u84 84) u86 86),Z1401,Z1401⟩,⟨Z2248,Z5823,Z2248,Z2248⟩,⟨Z3124,(R Z6696 u118 118),Z3124,Z3124⟩⟩,⟨⟨Z696,Z4454,(R Z7734 u104 104),Z696⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R (R (R Z5333 u22 22) u26 26) u86 86) u106 106),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6011 u108 108),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u63 Z3265 63),Z6891,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3579,Z7112,(R u65 Z70 65)⟩,⟨Z935,(R (R Z4797 u22 22) u86 86),Z935,Z935⟩,⟨Z1925,(R Z5521 u26 26),Z1925,Z1925⟩,⟨(R u113 Z2745 113),(R Z6286 u118 118),(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨Z300,Z3760,(R Z7355 u104 104),Z300⟩,⟨Z1264,(R (R Z5080 u22 22) u86 86),Z1264,Z1264⟩,⟨Z2122,(R Z5725 u106 106),Z2122,Z2122⟩,⟨(R Z2990 u26 26),Z6587,(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨(R Z536 u12 12),Z4186,(R Z7641 u118 118),(R Z536 u12 12)⟩,⟨(R Z1442 u84 84),(R (R (R Z5228 u26 26) u84 84) u106 106),(R Z1442 u84 84),(R Z1442 u84 84)⟩,⟨Z2338,(R Z5840 u106 106),Z2338,Z2338⟩,⟨Z3186,Z6742,Z3186,Z3186⟩⟩,⟨⟨Z716,Z4600,Z7755,Z716⟩,⟨(R u88 Z1647 88),(R (R (R Z5356 u22 22) u86 86) u106 106),(R u88 Z1647 88),(R u88 Z1647 88)⟩,⟨(R (R Z2505 u104 104) u108 108),Z6062,(R (R Z2505 u104 104) u108 108),(R (R Z2505 u104 104) u108 108)⟩,⟨(R u127 Z3297 127),Z6972,(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩⟩,⟨⟨⟨Z139,Z3632,Z7131,Z139⟩,⟨(R u18 Z984 18),Z4845,(R u18 Z984 18),(R u18 Z984 18)⟩,⟨Z1941,(R Z5562 u26 26),Z1941,Z1941⟩,⟨(R u63 Z2824 63),Z6410,(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨Z357,Z3829,Z7387,Z357⟩,⟨Z1324,(R Z5114 u26 26),Z1324,Z1324⟩,⟨Z2145,Z5745,Z2145,Z2145⟩,⟨(R u63 Z3023 63),Z6628,(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R u76 Z608 76),(R (R Z4262 u22 22) u86 86),Z7674,(R u76 Z608 76)⟩,⟨Z1493,(R Z5283 u84 84),Z1493,Z1493⟩,⟨Z2359,Z5857,Z2359,Z2359⟩,⟨(R Z3224 u118 118),Z6818,(R Z3224 u118 118),(R Z3224 u118 118)⟩⟩,⟨⟨(R u15 Z741 15),(R Z4658 u106 106),(R Z7796 u118 118),(R u15 Z741 15)⟩,⟨(R Z1736 u36 36),(R (R Z5384 u22 22) u86 86),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u113 Z2533 113),Z6099,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3359,Z6995,Z3359,Z3359⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3456,Z7026,(R u65 Z22 65)⟩,⟨(R u15 Z766 15),Z4720,(R Z7833 u108 108),(R u15 Z766 15)⟩,⟨(R u100 Z1848 100),(R (R Z5406 u22 22) u86 86),(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R u49 Z2609 49),Z6148,(R u49 Z2609 49),(R u49 Z2609 49)⟩⟩,⟨⟨(R u65 Z225 65),Z3686,(R Z7168 u118 118),(R u65 Z225 65)⟩,⟨(R Z1154 u24 24),(R Z4885 u106 106),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2015,Z5621,Z2015,Z2015⟩,⟨(R u116 (R u88 Z2892 88) 116),(R Z6514 u108 108),(R u116 (R u88 Z2892 88) 116),(R u116 (R u88 Z2892 88) 116)⟩⟩,⟨⟨(R u1 Z426 1),Z3881,(R Z7473 u104 104),(R u1 Z426 1)⟩,⟨Z1375,(R Z5176 u106 106),Z1375,Z1375⟩,⟨Z2214,Z5807,Z2214,Z2214⟩,⟨(R Z3092 u52 52),Z6671,(R Z3092 u52 52),(R Z3092 u52 52)⟩⟩,⟨⟨Z669,(R (R Z4308 u22 22) u86 86),(R Z7714 u104 104),Z669⟩,⟨Z1536,(R (R Z5316 u22 22) u86 86),Z1536,Z1536⟩,⟨Z2389,Z5958,Z2389,Z2389⟩,⟨(R u127 Z3252 127),(R (R Z6867 u104 104) u118 118),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3524,(R Z7075 u104 104),(R u1 Z39 1)⟩,⟨(R (R (R u18 (R Z885 u17 17) 18) u22 22) u26 26),(R (R Z4777 u84 84) u106 106),(R (R (R u18 (R Z885 u17 17) 18) u22 22) u26 26),(R (R (R u18 (R Z885 u17 17) 18) u22 22) u26 26)⟩,⟨Z1906,(R Z5474 u106 106),Z1906,Z1906⟩,⟨(R u116 (R u100 Z2690 100) 116),Z6254,(R u116 (R u100 Z2690 100) 116),(R u116 (R u100 Z2690 100) 116)⟩⟩,⟨⟨Z277,Z3729,Z7339,Z277⟩,⟨(R u88 (R Z1232 u86 86) 88),(R Z5064 u84 84),(R u88 (R Z1232 u86 86) 88),(R u88 (R Z1232 u86 86) 88)⟩,⟨Z2050,(R Z5688 u106 106),Z2050,Z2050⟩,⟨(R u113 Z2956 113),Z6555,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R Z484 u26 26),Z4142,(R Z7612 u104 104),(R Z484 u26 26)⟩,⟨(R (R Z1418 u12 12) u26 26),(R (R (R Z5200 u22 22) u84 84) u86 86),(R (R Z1418 u12 12) u26 26),(R (R Z1418 u12 12) u26 26)⟩,⟨Z2295,Z5827,Z2295,Z2295⟩,⟨(R u127 Z3151 127),(R Z6712 u118 118),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z704,(R Z4488 u106 106),(R Z7741 u104 104),Z704⟩,⟨(R u127 (R u79 Z1589 79) 127),(R (R (R Z5337 u22 22) u26 26) u86 86),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6023 u118 118),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u63 Z3269 63),Z6920,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3591,Z7118,(R u1 Z92 1)⟩,⟨(R Z943 u17 17),(R Z4817 u26 26),(R Z943 u17 17),(R Z943 u17 17)⟩,⟨Z1929,(R Z5534 u26 26),Z1929,Z1929⟩,⟨(R Z2775 u22 22),Z6298,(R Z2775 u22 22),(R Z2775 u22 22)⟩⟩,⟨⟨(R u15 Z320 15),Z3764,Z7361,(R u15 Z320 15)⟩,⟨Z1273,(R (R Z5084 u22 22) u86 86),Z1273,Z1273⟩,⟨(R Z2131 u106 106),Z5730,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨Z2998,Z6600,Z2998,Z2998⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),(R Z4222 u84 84),(R Z7647 u108 108),(R u79 (R u76 Z545 76) 79)⟩,⟨Z1464,(R Z5239 u84 84),Z1464,Z1464⟩,⟨Z2345,(R Z5844 u106 106),Z2345,Z2345⟩,⟨Z3195,Z6769,Z3195,Z3195⟩⟩,⟨⟨Z720,Z4610,(R (R Z7761 u108 108) u118 118),Z720⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5361 u22 22) u86 86),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2514 49),(R Z6075 u104 104),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3317,(R Z6980 u118 118),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3639,Z7136,(R Z164 u36 36)⟩,⟨(R (R Z1044 u17 17) u22 22),(R Z4852 u106 106),(R (R Z1044 u17 17) u22 22),(R (R Z1044 u17 17) u22 22)⟩,⟨Z1955,(R (R Z5567 u26 26) u106 106),Z1955,Z1955⟩,⟨(R u127 Z2840 127),(R Z6423 u104 104),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨Z375,Z3847,(R Z7397 u118 118),Z375⟩,⟨Z1333,Z5144,Z1333,Z1333⟩,⟨Z2149,Z5790,Z2149,Z2149⟩,⟨(R u63 Z3037 63),(R (R Z6635 u104 104) u108 108),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R (R u76 Z615 76) u108 108),(R (R Z4272 u22 22) u86 86),(R Z7683 u118 118),(R (R u76 Z615 76) u108 108)⟩,⟨Z1497,(R Z5289 u84 84),Z1497,Z1497⟩,⟨Z2363,Z5861,Z2363,Z2363⟩,⟨(R Z3228 u118 118),(R Z6827 u118 118),(R Z3228 u118 118),(R Z3228 u118 118)⟩⟩,⟨⟨(R u79 Z745 79),(R Z4664 u106 106),(R Z7802 u104 104),(R u79 Z745 79)⟩,⟨(R Z1763 u106 106),(R (R Z5388 u22 22) u86 86),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u113 Z2537 113),Z6110,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3376,Z7000,Z3376,Z3376⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3465,Z7033,(R u65 Z26 65)⟩,⟨(R u79 Z786 79),(R Z4754 u26 26),(R Z7842 u118 118),(R u79 Z786 79)⟩,⟨Z1871,(R (R Z5411 u22 22) u86 86),Z1871,Z1871⟩,⟨(R u116 (R u113 Z2623 113) 116),Z6154,(R u116 (R u113 Z2623 113) 116),(R u116 (R u113 Z2623 113) 116)⟩⟩,⟨⟨(R u65 Z233 65),Z3697,Z7296,(R u65 Z233 65)⟩,⟨(R u88 Z1161 88),Z4890,(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨(R Z2027 u104 104),Z5630,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u49 Z2920 49),Z6539,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z3986 u22 22) u86 86),Z7578,(R u65 Z441 65)⟩,⟨Z1383,Z5180,Z1383,Z1383⟩,⟨Z2231,Z5813,Z2231,Z2231⟩,⟨(R Z3096 u52 52),(R Z6676 u108 108),(R Z3096 u52 52),(R Z3096 u52 52)⟩⟩,⟨⟨Z688,Z4356,Z7719,Z688⟩,⟨Z1545,(R (R Z5324 u22 22) u86 86),Z1545,Z1545⟩,⟨(R Z2396 u106 106),Z5982,(R Z2396 u106 106),(R Z2396 u106 106)⟩,⟨(R u127 Z3256 127),(R (R Z6876 u108 108) u118 118),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z43 1) 18),Z3539,Z7096,(R u18 (R u1 Z43 1) 18)⟩,⟨(R (R (R u18 (R Z889 u17 17) 18) u22 22) u26 26),(R (R (R Z4785 u22 22) u26 26) u86 86),(R (R (R u18 (R Z889 u17 17) 18) u22 22) u26 26),(R (R (R u18 (R Z889 u17 17) 18) u22 22) u26 26)⟩,⟨Z1913,(R Z5490 u106 106),Z1913,Z1913⟩,⟨(R u49 Z2707 49),Z6262,(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨Z288,Z3739,Z7345,Z288⟩,⟨Z1247,(R Z5069 u84 84),Z1247,Z1247⟩,⟨Z2084,Z5694,Z2084,Z2084⟩,⟨Z2966,(R Z6564 u118 118),Z2966,Z2966⟩⟩,⟨⟨(R u76 Z496 76),Z4158,(R Z7617 u104 104),(R u76 Z496 76)⟩,⟨Z1424,(R (R (R Z5204 u22 22) u84 84) u86 86),Z1424,Z1424⟩,⟨Z2318,Z5832,Z2318,Z2318⟩,⟨(R u127 Z3162 127),(R Z6724 u104 104),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z708,Z4522,(R Z7746 u118 118),Z708⟩,⟨Z1606,(R (R Z5341 u22 22) u86 86),Z1606,Z1606⟩,⟨Z2477,Z6028,Z2477,Z2477⟩,⟨(R u63 Z3273 63),(R Z6927 u108 108),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3613,Z7122,(R u65 Z116 65)⟩,⟨(R Z964 u84 84),(R Z4821 u26 26),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1933,(R Z5541 u26 26),Z1933,Z1933⟩,⟨(R Z2779 u22 22),Z6312,(R Z2779 u22 22),(R Z2779 u22 22)⟩⟩,⟨⟨(R u79 Z335 79),Z3773,(R Z7370 u104 104),(R u79 Z335 79)⟩,⟨Z1285,(R Z5088 u26 26),Z1285,Z1285⟩,⟨Z2137,(R Z5734 u106 106),Z2137,Z2137⟩,⟨Z3009,(R Z6610 u108 108),Z3009,Z3009⟩⟩,⟨⟨(R u79 Z556 79),(R Z4240 u84 84),Z7656,(R u79 Z556 79)⟩,⟨Z1478,(R Z5259 u84 84),Z1478,Z1478⟩,⟨Z2350,(R Z5848 u106 106),Z2350,Z2350⟩,⟨Z3201,Z6775,Z3201,Z3201⟩⟩,⟨⟨(R u15 Z726 15),(R Z4622 u106 106),(R Z7768 u118 118),(R u15 Z726 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R (R Z5366 u22 22) u86 86) u106 106),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2525 113),(R Z6082 u108 108),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3324,(R Z6985 u104 104),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u100 Z174 100),Z3645,Z7151,(R u100 Z174 100)⟩,⟨Z1063,(R Z4869 u106 106),Z1063,Z1063⟩,⟨(R (R Z1971 u104 104) u118 118),(R Z5573 u26 26),(R (R Z1971 u104 104) u118 118),(R (R Z1971 u104 104) u118 118)⟩,⟨(R u127 Z2849 127),Z6446,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R Z379 u24 24),Z3858,(R Z7429 u108 108),(R Z379 u24 24)⟩,⟨(R Z1338 u82 82),Z5160,(R Z1338 u82 82),(R Z1338 u82 82)⟩,⟨Z2153,Z5794,Z2153,Z2153⟩,⟨(R u127 Z3051 127),(R (R Z6647 u104 104) u118 118),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u15 Z621 15),(R (R Z4284 u22 22) u86 86),Z7689,(R u15 Z621 15)⟩,⟨Z1504,(R (R Z5294 u84 84) u106 106),Z1504,Z1504⟩,⟨Z2367,Z5865,Z2367,Z2367⟩,⟨(R u63 Z3234 63),(R Z6841 u104 104),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u79 Z749 79),Z4678,(R (R Z7810 u108 108) u118 118),(R u79 Z749 79)⟩,⟨(R Z1786 u36 36),(R (R Z5393 u22 22) u86 86),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨Z2541,Z6126,Z2541,Z2541⟩,⟨Z3395,(R Z7007 u118 118),Z3395,Z3395⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33782 ok33782)
